import Mathlib.Tactic
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
namespace PorsOctopus
def join (B cut left right : ℕ) :=
  (left*right+B*(left+right)) % cut
def readCount (B X k m p : ℕ) :=
  ((p / X^k) % B^(m+1)) % (B-1)
inductive Shape
  | leaf
  | fork (left right : Shape)
def choices : Shape → List (ℕ×ℕ)
  | .leaf => [(1,0)]
  | .fork L R =>
    let ls := choices L
    let rs := choices R
    ls.map (fun x ↦ (x.1,x.2+1)) ++ rs.map (fun x ↦ (x.1,x.2+1)) ++
      ls.flatMap (fun x ↦ rs.map (fun y ↦ (x.1+y.1,x.2+y.2)))
def eval (X B : ℕ) (l : List (ℕ×ℕ)) :=
  (l.map (fun x ↦ X^x.1*B^x.2)).sum
private theorem single (X B : ℕ) (l : List (ℕ×ℕ)) :
    eval X B (l.map fun x ↦ (x.1,x.2+1)) = B*eval X B l := by
  induction l with
  | nil => simp [eval]
  | cons x l ih =>
    simp only [eval,List.map_cons,List.sum_cons] at *
    rw [ih,Nat.mul_add,pow_succ]
    ring
private theorem shift (X B : ℕ) (x : ℕ×ℕ) (l : List (ℕ×ℕ)) :
    eval X B (l.map fun y ↦ (x.1+y.1,x.2+y.2)) = (X^x.1*B^x.2)*eval X B l := by
  induction l with
  | nil => simp [eval]
  | cons y l ih =>
    simp only [eval,List.map_cons,List.sum_cons] at *
    rw [ih,Nat.mul_add,pow_add,pow_add]
    ring
private theorem append_eval (X B : ℕ) (l r : List (ℕ×ℕ)) :
    eval X B (l++r)=eval X B l+eval X B r := by simp [eval]
private theorem both (X B : ℕ) (l r : List (ℕ×ℕ)) :
    eval X B (l.flatMap fun x ↦ r.map fun y ↦ (x.1+y.1,x.2+y.2)) =
       eval X B l*eval X B r := by
  induction l with
  | nil => simp [eval]
  | cons x l ih =>
    rw [List.flatMap_cons,append_eval,shift,ih]
    unfold eval
    simp only [List.map_cons,List.sum_cons]
    ring
def pack (B X cut : ℕ) : Shape → ℕ
  | .leaf => X%cut
  | .fork L R => join B cut (pack B X cut L) (pack B X cut R)
theorem packing_semantics (B X cut : ℕ) (T : Shape) :
    pack B X cut T = (eval X B (choices T))%cut := by
  induction T with
  | leaf => simp [pack,choices,eval]
  | fork L R hl hr =>
    rw [pack,choices,append_eval,append_eval,single,single,both,hl,hr,join]
    generalize eval X B (choices L)=l
    generalize eval X B (choices R)=r
    have el : l%cut ≡ l [MOD cut] := Nat.mod_modEq .. 
    have er : r%cut ≡ r [MOD cut] := Nat.mod_modEq .. 
    calc
      _ = (l*r+B*(l+r))%cut := (el.mul er).add ((Nat.ModEq.refl B).mul (el.add er))
      _ = _ := by congr 1; ring
def full : ℕ → Shape
  | 0 => .leaf
  | n+1 => .fork (full n) (full n)
end PorsOctopus
namespace PorsDecode
def value (B : ℕ) (xs : List ℕ) := (xs.map (B^·)).sum
def bucket (L U : ℕ) (xs : List ℕ) := xs.filter (fun e ↦ decide (L≤e ∧ e<L+U))
def segment (B L U : ℕ) (xs : List ℕ) :=
  ((bucket L U xs).map fun e ↦ B^(e-L)).sum
private theorem bound {B : ℕ} (hB : 1<B) (L U : ℕ) (xs : List ℕ)
    (hc : (bucket L U xs).length<B) :
    segment B L U xs < B^U := by
  by_cases hU : U=0
  · have hf : (fun e : ℕ ↦ decide (L≤e ∧ e<L+0)) = fun _ ↦ false := by
      funext e
      exact decide_eq_false (by omega)
    rw [hU]
    unfold segment bucket
    rw [hf]
    simp
  have h : segment B L U xs ≤ (bucket L U xs).length*B^(U-1) := by
    clear hc
    induction xs with
    | nil => simp [segment,bucket]
    | cons x xs ih =>
      by_cases hx : L≤x ∧ x<L+U
      · simp [segment,bucket,hx] at ih ⊢
        have xpow : B^(x-L) ≤ B^(U-1) := Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
      · simpa [segment,bucket,hx] using ih
  apply lt_of_le_of_lt h
  have he : B^(U-1)*B=B^U := by rw [←pow_succ]; congr 1;omega
  rw [←he,Nat.mul_comm (B^(U-1)) B]
  exact Nat.mul_lt_mul_of_pos_right hc (by positivity)
private theorem split_mod (B L U : ℕ) (xs : List ℕ) :
    value B xs ≡ (segment B 0 L xs+B^L*segment B L U xs) [MOD B^(L+U)] := by
  induction xs with
  | nil => simp [value,segment,bucket,Nat.ModEq]
  | cons x xs ih =>
    by_cases h1 : x<L
    · have h2 : ¬(L≤x ∧ x<L+U) := by omega
      have eq := (Nat.ModEq.refl (B^x)).add ih
      simpa [value,segment,bucket,h1,h2,Nat.add_assoc] using eq
    · by_cases h2 : x<L+U
      · have hin : L≤x ∧ x<L+U := by omega
        have he : B^x = B^L*B^(x-L) := by rw [←pow_add];congr 1;omega
        have eq := (Nat.ModEq.refl (B^x)).add ih
        simp only [value,List.map_cons,List.sum_cons]
        calc
          _ ≡ B^x+(segment B 0 L xs+B^L*segment B L U xs) [MOD B^(L+U)] := eq
          _ = _ := by simp [segment,bucket,h1,hin,he,Nat.mul_add,Nat.add_left_comm]
      · have hin : ¬(L≤x ∧ x<L+U) := by omega
        have he : B^x ≡ 0 [MOD B^(L+U)] :=
          Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow B (by omega))
        simpa [value,segment,bucket,h1,hin] using he.add ih
private theorem sum_digits {B : ℕ} (hB : 1<B) (L U : ℕ) (xs : List ℕ) :
    segment B L U xs ≡ (bucket L U xs).length [MOD B-1] := by
  have hb : B ≡ 1 [MOD B-1] := by
    have h := (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (B-1))).add (Nat.ModEq.refl 1)
    simpa [Nat.sub_add_cancel (show 1≤B by omega)] using h
  induction xs with
  | nil => simp [segment,bucket,Nat.ModEq]
  | cons x xs ih =>
    by_cases hx : L≤x ∧ x<L+U
    · simpa [segment,bucket,hx,Nat.add_comm] using (hb.pow (x-L)).add ih
    · simpa [segment,bucket,hx] using ih
theorem decode {B L U cut : ℕ} (hB : 1<B) (xs : List ℕ)
    (hc : B^(L+U) ∣ cut)
    (hl : (bucket 0 L xs).length < B)
    (hm : (bucket L U xs).length < B-1) :
    ((value B xs%cut/B^L)%B^U)%(B-1) = (bucket L U xs).length := by
  let low := segment B 0 L xs
  let mid := segment B L U xs
  have ll : low<B^L := bound hB 0 L xs hl
  have ml : mid<B^U := bound hB L U xs (by omega)
  have mx : low+B^L*mid < B^(L+U) := by
    rw [pow_add]
    calc
      _ < B^L+B^L*mid := Nat.add_lt_add_right ll _
      _ = B^L*(mid+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ml
  have he : value B xs%B^(L+U) = low+B^L*mid :=
    Eq.trans (split_mod B L U xs) (Nat.mod_eq_of_lt mx)
  rw [←Nat.mod_mul_right_div_self,←pow_add,Nat.mod_mod_of_dvd _ hc,he,
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt ll,Nat.zero_add]
  exact Eq.trans (sum_digits hB L U xs) (Nat.mod_eq_of_lt hm)
end PorsDecode
open PorsOctopus
namespace PorsCapacity
def leaves : Shape → ℕ
  | .leaf => 1
  | .fork l r => leaves l+leaves r
def height : Shape → ℕ
  | .leaf => 0
  | .fork l r => max (height l) (height r)+1
theorem leaves_pos (t : Shape) : 0<leaves t := by
  induction t with
  | leaf => decide
  | fork l r hl hr => simp [leaves];omega
private def score (x : ℚ) (xs : List (ℕ×ℕ)) := (xs.map fun z ↦ x^z.1).sum
private theorem lifted (x : ℚ) (xs : List (ℕ×ℕ)) :
    score x (xs.map fun z ↦ (z.1,z.2+1))=score x xs := by simp [score,List.map_map,Function.comp_def]
private theorem shifted (x : ℚ) (z : ℕ×ℕ) (xs : List (ℕ×ℕ)) :
    score x (xs.map fun v ↦ (z.1+v.1,z.2+v.2))=x^z.1*score x xs := by
  induction xs with
  | nil => simp [score]
  | cons w xs ih =>
    simp only [score,List.map_cons,List.sum_cons] at *
    rw [ih,pow_add,mul_add]
private theorem add_score (x : ℚ) (l r : List (ℕ×ℕ)) :
    score x (l++r) = score x l+score x r := by simp [score]
private theorem pairs (x : ℚ) (l r : List (ℕ×ℕ)) :
    score x (l.flatMap fun u ↦ r.map fun v ↦ (u.1+v.1,u.2+v.2)) =
      score x l*score x r := by
  induction l with
  | nil => simp [score]
  | cons z l ih =>
    rw [List.flatMap_cons,add_score,shifted,ih]
    simp [score,add_mul]
private theorem mass (t : Shape) (x : ℚ) : score x (choices t)+1 = (1+x)^(leaves t) := by
  induction t with
  | leaf => simp [choices,score,leaves,add_comm]
  | fork l r hl hr =>
    rw [choices,add_score,add_score,lifted,lifted,pairs,leaves,pow_add,←hl,←hr]
    ring
private theorem geometric (i : ℕ) (x : ℚ) (hx : 0≤x) :
    (1+x)^i*(1-i*x)≤1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : (1+x)*(1-(i+1:ℕ)*x) ≤ 1-i*x := by
      push_cast
      nlinarith [mul_nonneg (show 0≤(i:ℚ)+1 by positivity) (sq_nonneg x)]
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left e (by positivity)).trans ih
def small (k : ℕ) (xs : List (ℕ×ℕ)) := xs.filter (fun z ↦ decide (z.1≤k))
private theorem small_score (k : ℕ) (xs : List (ℕ×ℕ)) (x : ℚ) (hx : 0≤x) (hx' : x≤1) :
    ((small k xs).length:ℚ)*x^k ≤ score x xs := by
  induction xs with
  | nil => simp [small,score]
  | cons z xs ih =>
    by_cases hz : z.1≤k
    · have d : x^k≤x^z.1 := pow_le_pow_of_le_one hx hx' hz
      simp [small,score,hz] at ih ⊢
      linarith
    · simp [small,score,hz] at ih ⊢
      linarith [pow_nonneg hx z.1]
theorem few (t : Shape) (k : ℕ) : (small k (choices t)).length ≤ (2*leaves t)^k := by
  let n : ℚ := leaves t
  let x : ℚ := 1/(2*n)
  have hn : 0<n := by dsimp [n]; exact_mod_cast leaves_pos t
  have hn1 : 1≤n := by dsimp [n]; exact_mod_cast leaves_pos t
  have hx : 0≤x := by dsimp [x]; positivity
  have hx' : x≤1 := by dsimp [x]; rw [div_le_iff₀ (by positivity)];linarith
  have eq : n*x=1/2 := by dsimp [x];field_simp
  have g : (1+x)^(leaves t)*(1-n*x)≤1 := geometric (leaves t) x hx
  rw [eq] at g
  have sc : score x (choices t)≤1 := by linarith [mass t x]
  have h := (small_score k (choices t) x hx hx').trans sc
  dsimp [x] at h
  rw [div_pow,one_pow,mul_one_div,div_le_iff₀ (by positivity),one_mul] at h
  dsimp [n] at h
  exact_mod_cast h
theorem support (t : Shape) (z : ℕ×ℕ) (hz : z∈choices t) :
    1≤z.1 ∧ z.2≤z.1*height t := by
  induction t generalizing z with
  | leaf => simp [choices] at hz;subst z; simp [height]
  | fork l r hl hr =>
    simp only [choices,List.mem_append,List.mem_map,List.mem_flatMap] at hz
    rcases hz with ((⟨x,hx,rfl⟩|⟨y,hy,rfl⟩)|⟨x,hx,y,hy,rfl⟩)
    · obtain ⟨p,b⟩ := hl x hx
      have := Nat.mul_le_mul_left x.1 (le_max_left (height l) (height r))
      exact ⟨p,by dsimp [height]; rw [Nat.mul_succ];omega⟩
    · obtain ⟨p,b⟩ := hr y hy
      have := Nat.mul_le_mul_left y.1 (le_max_right (height l) (height r))
      exact ⟨p,by dsimp [height]; rw [Nat.mul_succ];omega⟩
    · obtain ⟨px,bx⟩ := hl x hx
      obtain ⟨py,byy⟩ := hr y hy
      have lx := Nat.mul_le_mul_left x.1 (le_max_left (height l) (height r))
      have ly := Nat.mul_le_mul_left y.1 (le_max_right (height l) (height r))
      exact ⟨by omega,by dsimp [height]; rw [Nat.mul_succ,Nat.add_mul];omega⟩
end PorsCapacity
open PorsOctopus PorsDecode PorsCapacity
namespace PorsCdf
def entries (xs : List (ℕ×ℕ)) (s : ℕ) := xs.map (fun z ↦ z.1*s+z.2)
def count (T : Shape) (k M : ℕ) :=
  ((choices T).filter (fun z ↦ decide (z.1=k ∧ z.2≤M))).length
private theorem eval_entries (B s : ℕ) (xs : List (ℕ×ℕ)) :
    value B (entries xs s) = eval (B^s) B xs := by
  induction xs with
  | nil => simp [value,entries,eval]
  | cons z xs ih =>
    simp only [value,entries,eval,List.map_cons,List.sum_cons] at *
    rw [ih,pow_add,show z.1*s=s*z.1 by ac_rfl,pow_mul]
private theorem limited (xs : List (ℕ×ℕ)) (s L U k : ℕ)
    (h : ∀ z ∈ xs, L≤z.1*s+z.2 → z.1*s+z.2<L+U → z.1≤k) :
    (bucket L U (entries xs s)).length ≤ (small k xs).length := by
  induction xs with
  | nil => simp [bucket,entries,small]
  | cons x xs ih =>
    have it := ih (fun z hz ↦ h z (by simp [hz]))
    by_cases inside : L≤x.1*s+x.2 ∧ x.1*s+x.2<L+U
    · have keep:=h x (by simp) inside.1 inside.2
      simpa [bucket,entries,small,inside,keep] using it
    · by_cases keep : x.1≤k <;> simp [bucket,entries,small,inside,keep] at it ⊢ <;> omega
private theorem equals_count (xs : List (ℕ×ℕ)) (s L U k M : ℕ)
    (h : ∀ z ∈ xs, (L≤z.1*s+z.2 ∧ z.1*s+z.2<L+U) ↔ (z.1=k ∧ z.2≤M)) :
    (bucket L U (entries xs s)).length =
      (xs.filter (fun z ↦ decide (z.1=k ∧ z.2≤M))).length := by
  induction xs with
  | nil => simp [bucket,entries]
  | cons x xs ih =>
    have it := ih (fun z hz ↦ h z (by simp [hz]))
    have eq := h x (by simp)
    by_cases hin : L≤x.1*s+x.2 ∧ x.1*s+x.2<L+U
    · have hx := eq.mp hin
      simp only [bucket,entries,List.map_cons,List.filter_cons,decide_eq_true hin,
        decide_eq_true hx,ite_true,List.length_cons,Nat.add_right_cancel_iff] at it ⊢
      exact it
    · have hx : ¬(x.1=k ∧ x.2≤M) := fun e ↦ hin (eq.mpr e)
      simpa [bucket,entries,hin,hx] using it
theorem correct (T : Shape) (k M s B : ℕ) (hs : k*height T<s) (hm : M<s)
    (hB : (2*leaves T)^k<B-1) :
    readCount B (B^s) k M (pack B (B^s) ((B^s)^(k+1)) T) = count T k M := by
  let L := k*s
  let U := M+1
  let xs := choices T
  have hb : 1<B := by
    have := leaves_pos T
    have : 0<(2*leaves T)^k := by positivity
    omega
  have enough (z : ℕ×ℕ) (h : z.1*s+z.2<L+U) : z.1≤k := by
    by_contra bad
    have e := Nat.mul_le_mul_right s (show k+1≤z.1 by omega)
    rw [Nat.add_mul,Nat.one_mul] at e
    dsimp [L,U] at h
    omega
  have lo := limited xs s 0 L k (fun z _ _ bound ↦ enough z (by dsimp [L,U] at *; omega))
  have mid := limited xs s L U k (fun z _ _ bound ↦ enough z bound)
  have smallN := few T k
  have lowCount : (bucket 0 L (entries xs s)).length<B := lt_trans (lo.trans_lt (smallN.trans_lt hB)) (by omega)
  have midCount := mid.trans_lt (smallN.trans_lt hB)
  have dvd : B^(L+U) ∣ (B^s)^(k+1) := by
    rw [←pow_mul]
    apply pow_dvd_pow
    dsimp [L,U]
    rw [Nat.mul_succ,Nat.mul_comm s k]
    omega
  have he := decode hb (entries xs s) dvd lowCount midCount
  have e : (B^s)^k=B^L := by rw [←pow_mul,Nat.mul_comm s k]
  rw [readCount,packing_semantics,←eval_entries,e]
  apply he.trans
  apply equals_count
  intro z hz
  have hz' := (support T z hz).2
  constructor
  · rintro ⟨left,right⟩
    have upper := enough z right
    have equal : z.1=k := by
      by_contra bad
      have p := Nat.mul_le_mul_right s (show z.1+1≤k by omega)
      rw [Nat.add_mul,Nat.one_mul] at p
      have b := Nat.mul_le_mul_right (height T) upper
      dsimp [L] at left
      omega
    exact ⟨equal,by dsimp [L,U] at right;rw [equal] at right;omega⟩
  · rintro ⟨eq,le⟩
    dsimp [L,U]
    rw [eq]
    omega
theorem full_height (h : ℕ) : height (full h)=h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [full,height,ih]
end PorsCdf
open PorsOctopus PorsCdf PorsCapacity
namespace PorsBaseAux
def binom (t k : ℕ) := t.descFactorial k / k.factorial
end PorsBaseAux
open PorsBaseAux
namespace PorsModel
def grow (a : ℕ) : ℕ → ℕ → Shape
  | 0,e => if e=0 then full a else full (a+1)
  | n+1,e => if e=0 then full (a+(n+1)) else
    if 2^(n+1)≤e then full (a+(n+2)) else
    Shape.fork (grow a n (min e (2^n))) (grow a n (e-2^n))
def tree (k a : ℕ) := grow a k.log2 (k-2^k.log2)
def cost (T : Shape) (k a m : ℕ) :=
  let c := count T k m
  (binom (k*2^a) k+c-1)/c
end PorsModel
open PorsOctopus PorsCdf PorsCapacity PorsBaseAux PorsModel
namespace FastOctopus
open PorsOctopus
def low (n bits : ℕ) := n &&& (2^bits-1)
theorem low_eq (n bits : ℕ) : low n bits=n % 2^bits :=
  Nat.and_two_pow_sub_one_eq_mod n bits
def join (b bits x y : ℕ) := low (x*y+b*(x+y)) bits
def perfect (b x bits : ℕ) : ℕ → ℕ
  | 0 => low x bits
  | h+1 => let y := perfect b x bits h; join b bits y y
def pack (b x bits : ℕ) : Shape → ℕ
  | .leaf => low x bits
  | .fork L R => join b bits (pack b x bits L) (pack b x bits R)
theorem pack_eq (b x bits : ℕ) (t : Shape) : pack b x bits t=PorsOctopus.pack b x (2^bits) t := by
  induction t with
  | leaf => simp only [pack,PorsOctopus.pack,low_eq]
  | fork L R hl hr => simp only [pack,PorsOctopus.pack,hl,hr,join,PorsOctopus.join,low_eq]
theorem full_eq (b x bits h : ℕ) : pack b x bits (full h)=perfect b x bits h := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [full,pack,perfect,ih]
def decoded (bits stride k first last : ℕ) (t : Shape) :=
  let b := 2^bits
  let z := pack b (b^stride) (bits*stride*(k+1)) t >>> (bits*stride*k)
  (low z (bits*(first+1)) % (b-1),low (z >>> (bits*(first+1))) (bits*(last-first)))
theorem decoded_eq (bits stride k first last : ℕ) (t : Shape) :
    decoded bits stride k first last t =
      let b := 2^bits
      let x := b^stride
      let z := PorsOctopus.pack b x (x^(k+1)) t / x^k
      (z % b^(first+1) % (b-1),z / b^(first+1) % b^(last-first)) := by
  simp only [decoded,pack_eq,Nat.shiftRight_eq_div_pow,low_eq,←pow_mul]
end FastOctopus

namespace Single16Counts

theorem project (B z l u m : ℕ) (hB : 1<B) (h1 : l≤m) (h2 : m≤u) :
    (z % B^(m+1)) % (B-1) =
      ((z % B^(l+1)) % (B-1) + (z / B^(l+1) % B^(u-l)) % B^(m-l)) % (B-1) := by
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow B (by omega : m-l≤u-l))]
  rw [show m+1=l+1+(m-l) by omega,pow_add,Nat.mod_mul]
  have base : B ≡ 1 [MOD B-1] := by
    have t := (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (B-1))).add (Nat.ModEq.refl 1)
    simpa [Nat.sub_add_cancel (show 1≤B by omega)] using t
  let x := z % B^(l+1)
  let y := z / B^(l+1) % B^(m-l)
  have hi : B^(l+1)*y ≡ y [MOD B-1] := by
    simpa using (base.pow (l+1)).mul (Nat.ModEq.refl y)
  exact (Nat.mod_modEq x (B-1)).symm.add hi


private theorem fromPacked {b s k lo hi c v m : ℕ} {T : Shape}
    (hs : k*height T<s) (ht : hi<s) (hb : 1<2^b)
    (small : (2*leaves T)^k<2^b-1)
    (l : lo≤m) (u : m≤hi) (packed : FastOctopus.decoded b s k lo hi T=(c,v)) :
    count T k m=(c+v%(2^b)^(m-lo))%(2^b-1) := by
  rw [←correct T k m s (2^b) hs (by omega) small,readCount,project _ _ lo hi m hb l u]
  have values := Prod.mk.inj ((FastOctopus.decoded_eq b s k lo hi T).symm.trans packed)
  exact congrArg₂ (fun x y : ℕ ↦ (x+y%(2^b)^(m-lo))%(2^b-1)) values.1 values.2

def g9_17 : Shape := (Shape.fork (Shape.fork (Shape.fork (full 18) (full 17)) (full 18)) (full 19))
private def window_g9_17 : ℕ := 0x324d8dc80000000000000000000000000000000000000000001d8607100000000000000000000000000000000000000000001137ceba00000000000000000000000000000000000000000009fb06a200000000000000000000000000000000000000000005c0234d000000000000000000000000000000000000000000034b545e40000000000000000000000000000000000000000001e059e0c0000000000000000000000000000
def tries_g9_17 (m : ℕ) : ℕ := [3622583, 2038349, 1153053, 655829, 375097, 215764, 124837, 72663][m-114]?.getD 0
private theorem packed_g9_17 :
    FastOctopus.decoded 200 190 9 114 121 g9_17 = (3364940236800263238778741881208277261484032,window_g9_17) := by
  simp only [FastOctopus.decoded,g9_17,FastOctopus.pack,FastOctopus.full_eq]
  decide +kernel
theorem cdf_g9_17 (m : ℕ) (lo : 114≤m) (hi : m≤121) :
    count (tree 9 17) 9 m =
      (3364940236800263238778741881208277261484032 + window_g9_17 % (2^200)^(m-114)) % (2^200-1) := by
  exact fromPacked (T:=g9_17) (by simp [g9_17,height,full_height])
    (by decide) (by decide) (by decide +kernel) lo hi packed_g9_17
theorem cost_g9_17 (m : ℕ) (lo : 114≤m) (hi : m≤121) :
    cost (tree 9 17) 9 17 m = tries_g9_17 m := by
  unfold cost
  rw [cdf_g9_17 m lo hi]
  interval_cases m <;> decide +kernel

def g10_16 : Shape := (Shape.fork (Shape.fork (full 18) (full 17)) (full 18))
private def window_g10_16 : ℕ := 0x20be6cc4000000000000000000000000000000000000000000000133e91748000000000000000000000000000000000000000000000b3d931f0000000000000000000000000000000
def tries_g10_16 (m : ℕ) : ℕ := [738518, 425537, 246608, 143759][m-122]?.getD 0
private theorem packed_g10_16 :
    FastOctopus.decoded 212 201 10 122 125 g10_16 = (5453124361475206400421020086208498295556210688,window_g10_16) := by
  simp only [FastOctopus.decoded,g10_16,FastOctopus.pack,FastOctopus.full_eq]
  decide +kernel
theorem cdf_g10_16 (m : ℕ) (lo : 122≤m) (hi : m≤125) :
    count (tree 10 16) 10 m =
      (5453124361475206400421020086208498295556210688 + window_g10_16 % (2^212)^(m-122)) % (2^212-1) := by
  exact fromPacked (T:=g10_16) (by simp [g10_16,height,full_height])
    (by decide) (by decide) (by decide +kernel) lo hi packed_g10_16
theorem cost_g10_16 (m : ℕ) (lo : 122≤m) (hi : m≤125) :
    cost (tree 10 16) 10 16 m = tries_g10_16 m := by
  unfold cost
  rw [cdf_g10_16 m lo hi]
  interval_cases m <;> decide +kernel

def g10_17 : Shape := (Shape.fork (Shape.fork (full 19) (full 18)) (full 19))
private def window_g10_17 : ℕ := 0xbdfef614000000000000000000000000000000000000000000000001bbd9c54000000000000000000000000000000000
def tries_g10_17 (m : ℕ) : ℕ := [1194641, 688941, 399430][m-131]?.getD 0
private theorem packed_g10_17 :
    FastOctopus.decoded 222 211 10 131 133 g10_17 = (3452104433883850980224771290747296360094175723520,window_g10_17) := by
  simp only [FastOctopus.decoded,g10_17,FastOctopus.pack,FastOctopus.full_eq]
  decide +kernel
theorem cdf_g10_17 (m : ℕ) (lo : 131≤m) (hi : m≤133) :
    count (tree 10 17) 10 m =
      (3452104433883850980224771290747296360094175723520 + window_g10_17 % (2^222)^(m-131)) % (2^222-1) := by
  exact fromPacked (T:=g10_17) (by simp [g10_17,height,full_height])
    (by decide) (by decide) (by decide +kernel) lo hi packed_g10_17
theorem cost_g10_17 (m : ℕ) (lo : 131≤m) (hi : m≤133) :
    cost (tree 10 17) 10 17 m = tries_g10_17 m := by
  unfold cost
  rw [cdf_g10_17 m lo hi]
  interval_cases m <;> decide +kernel

def g11_16 : Shape := (Shape.fork (Shape.fork (full 18) (Shape.fork (full 17) (full 16))) (full 18))
private def window_g11_16 : ℕ := 0x0
def tries_g11_16 (m : ℕ) : ℕ := [272292][m-138]?.getD 0
private theorem packed_g11_16 :
    FastOctopus.decoded 233 221 11 138 138 g11_16 = (2514062771158769956682633054183478567026163284246528,window_g11_16) := by
  simp only [FastOctopus.decoded,g11_16,FastOctopus.pack,FastOctopus.full_eq]
  decide +kernel
theorem cdf_g11_16 (m : ℕ) (lo : 138≤m) (hi : m≤138) :
    count (tree 11 16) 11 m =
      (2514062771158769956682633054183478567026163284246528 + window_g11_16 % (2^233)^(m-138)) % (2^233-1) := by
  exact fromPacked (T:=g11_16) (by simp [g11_16,height,full_height])
    (by decide) (by decide) (by decide +kernel) lo hi packed_g11_16
theorem cost_g11_16 (m : ℕ) (lo : 138≤m) (hi : m≤138) :
    cost (tree 11 16) 11 16 m = tries_g11_16 m := by
  unfold cost
  rw [cdf_g11_16 m lo hi]
  obtain rfl : m=138 := by omega
  decide +kernel

end Single16Counts

namespace Single16Terminal

open Single16Counts
set_option maxRecDepth 65536
set_option maxHeartbeats 0

structure Row where
  h : ℕ
  k : ℕ
  a : ℕ
  l : ℕ
  w : ℕ
  lo : ℕ
  hi : ℕ
deriving DecidableEq

def packedRows : ℕ := 0x7a7a0c25100a0e7b7a0c24100a0e7c7a0d23100a0e7d7a0e22100a0e7272072e11090e7372082d11090e7472082c11090e7572082b11090e7672092a11090e7772092911090e79720a2711090e8383161d110a0d8483181c110a0d85831b1b110a0d8a8a3916100b0c
def field (i j : ℕ) : ℕ := packedRows / 256^(7*i+j) % 256
def rows : List Row := (List.range 15).map fun i =>
  ⟨field i 0,field i 1,field i 2,field i 3,field i 4,field i 5,field i 6⟩

def start (r : Row) := (r.k-1)*r.a-22
def bytes (r : Row) (m : ℕ) := 36+16*(r.h+r.k+m+r.l)
def raw (r : Row) (m v : ℕ) := 1+r.k+m+2+r.h+v
def few (r : Row) := 3*(r.k*2^r.a)-1
def treeWork (r : Row) (w : ℕ) := 2^r.h*(r.l*w+2)-1
def hGas (l : ℕ) := 30+6*((28+16*l+31)/32)
def shift (r : Row) := (hGas r.l-42)*2^r.h
def refGas (r : Row) := 42*(r.k-1)*(3*2^r.a-1)+hGas (r.k-1)+96*2^r.a
def selectedTree (r : Row) : Shape :=
  if r.k=9 then g9_17 else if r.k=11 then g11_16
  else if r.a=16 then g10_16 else g10_17

noncomputable def choicesDirect (T : Shape) : List (ℕ × ℕ) :=
  Shape.rec [(1,0)] (fun _ _ ls rs =>
    ls.map (fun x ↦ (x.1,x.2+1)) ++ rs.map (fun x ↦ (x.1,x.2+1)) ++
      ls.flatMap (fun x ↦ rs.map (fun y ↦ (x.1+y.1,x.2+y.2)))) T

private theorem choicesDirect_eq (T : Shape) : choicesDirect T=choices T := by
  induction T with
  | leaf => rfl
  | fork L R hl hr =>
    show (choicesDirect L).map _ ++ (choicesDirect R).map _ ++
      (choicesDirect L).flatMap (fun x ↦ (choicesDirect R).map (fun y ↦ (x.1+y.1,x.2+y.2))) =
        choices (.fork L R)
    rw [hl,hr,choices]

noncomputable def countDirect (T : Shape) (k m : ℕ) :=
  ((choicesDirect T).filter (fun z ↦ decide (z.1=k ∧ z.2≤m))).length

theorem countDirect_eq (T : Shape) (k m : ℕ) : countDirect T k m=count T k m := by
  unfold countDirect count
  rw [choicesDirect_eq]

noncomputable def costDirect (T : Shape) (k a m : ℕ) :=
  let c := countDirect T k m
  (binom (k*2^a) k+c-1)/c

theorem costDirect_eq (T : Shape) (k a m : ℕ) : costDirect T k a m=cost T k a m := by
  unfold costDirect cost
  rw [countDirect_eq]

noncomputable def trials (r : Row) (m : ℕ)  := costDirect (selectedTree r) r.k r.a m

def accepts (r : Row) (work m : ℕ) : Prop :=
  0<countDirect (selectedTree r) r.k m ∧
    100*(42*few r+96*trials r m)<111*refGas r+11*(42*work+shift r)

def chosen (r : Row) (work m : ℕ) : Prop :=
  start r≤m ∧ m≤start r+19 ∧
    (accepts r work m ∨ m=start r+19) ∧ (∀ j, start r≤j → j<m → ¬accepts r work j)

def value (r : Row) (m : ℕ) : ℕ :=
  match r.k,r.a with
  | 9,17 => tries_g9_17 m
  | 10,16 => tries_g10_16 m
  | 10,17 => tries_g10_17 m
  | 11,16 => tries_g11_16 m
  | _,_ => 0

def ranges (r : Row) : Prop :=
  0<r.l ∧ r.lo=start r ∧ r.h+r.k+r.l+r.hi=183 ∧
  ((r.k=9 ∧ r.a=17 ∧ 114≤r.lo ∧ r.hi≤121) ∨
   (r.k=10 ∧ r.a=16 ∧ 122≤r.lo ∧ r.hi≤125) ∨
   (r.k=10 ∧ r.a=17 ∧ 131≤r.lo ∧ r.hi≤133) ∨ (r.k=11 ∧ r.a=16 ∧ 138≤r.lo ∧ r.hi≤138))

instance (r : Row) : Decidable (ranges r) := by unfold ranges; infer_instance
private theorem allRanges : (rows.all fun r => decide (ranges r))=true := by decide +kernel

theorem tree_eq (r : Row) (band : ranges r) : selectedTree r = tree r.k r.a := by
  rcases band.2.2.2 with ⟨hk,ha,_,_⟩ | ⟨hk,ha,_,_⟩ | ⟨hk,ha,_,_⟩ | ⟨hk,ha,_,_⟩
  all_goals simp only [selectedTree,hk,ha]; rfl

theorem tree_eq_of_mem (r : Row) (listed : r ∈ rows) : selectedTree r = tree r.k r.a :=
  tree_eq r (of_decide_eq_true (List.all_eq_true.mp allRanges r listed))

private theorem value_le (r : Row) (band : ranges r) (m : ℕ) (lo : r.lo≤m) (hi : m≤r.hi) :
    value r m≤trials r m := by
  unfold trials
  rw [costDirect_eq,tree_eq r band]
  rcases band.2.2.2 with ⟨hk,ha,lb,ub⟩ | ⟨hk,ha,lb,ub⟩ | ⟨hk,ha,lb,ub⟩ | ⟨hk,ha,lb,ub⟩
  · simp only [value,hk,ha,cost_g9_17 m (lb.trans lo) (hi.trans ub),le_refl]
  · simp only [value,hk,ha,cost_g10_16 m (lb.trans lo) (hi.trans ub),le_refl]
  · simp only [value,hk,ha,cost_g10_17 m (lb.trans lo) (hi.trans ub),le_refl]
  · simp only [value,hk,ha,cost_g11_16 m (lb.trans lo) (hi.trans ub),le_refl]

private def cameEarlier (r : Row) (m : ℕ) : Prop :=
  r.k=10 ∧ r.a=16 ∧ 123<m ∧
    100*(42*few r+96*425537)<111*refGas r+11*(42*treeWork r r.w+shift r)

private instance (r : Row) (m : ℕ) : Decidable (cameEarlier r m) := by
  unfold cameEarlier
  infer_instance

private def check (r : Row) (m : ℕ) : Bool :=
  let L := value r m
  let B := 10000000-few r-2*L
  let D := 450-raw r m 0
  decide (cameEarlier r m ∨ B<treeWork r r.w ∨
    (B-treeWork r r.w)*((r.l+D-1).descFactorial (r.l-1)/(r.l-1).factorial)<r.w^r.l ∨
    (m≠start r+19 ∧ 111*refGas r+11*(42*B+shift r)≤100*(42*few r+96*L)))

private theorem exhaustive :
    (rows.all fun r => (List.range (r.hi+1-r.lo)).all fun i => check r (r.lo+i))=true := by
  decide +kernel

private theorem at123 : 0<count (tree 10 16) 10 123 := by
  rw [cdf_g10_16 123 (by decide) (by decide)]
  decide +kernel


theorem exclusion (r : Row) (m w v g : ℕ) (listed : r∈rows) (radix : r.w≤w)
    (volume : w^r.l≤g*(r.l+v-1).choose (r.l-1))
    (signer : treeWork r w+g+few r+2*trials r m≤10000000)
    (verify : raw r m v≤450) (choice : chosen r (treeWork r w+g) m)
    (size : bytes r m<2980) : False := by
  have bounds := of_decide_eq_true (List.all_eq_true.mp allRanges r listed)
  have lo : r.lo≤m := bounds.2.1.trans_le choice.1
  have hi : m≤r.hi := by
    unfold bytes at size
    have := bounds.2.2.1
    omega
  have blocked := List.all_eq_true.mp (List.all_eq_true.mp exhaustive r listed)
    (m-r.lo) (List.mem_range.mpr (by omega))
  rw [show r.lo+(m-r.lo)=m by omega] at blocked
  have vl := value_le r bounds m lo hi
  have tw : treeWork r r.w≤treeWork r w := by
    unfold treeWork
    exact Nat.sub_le_sub_right
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ radix) _)) _
  have work : treeWork r w+g≤10000000-few r-2*value r m := by omega
  have room : g≤10000000-few r-2*value r m-treeWork r r.w := by omega
  have dep : v≤450-raw r m 0 := by unfold raw at *; omega
  simp only [check,decide_eq_true_eq] at blocked
  rcases blocked with early | treeTooBig | word | ⟨notLast,ratio⟩
  · obtain ⟨hk,ha,hm,pass⟩ := early
    have st : start r≤123 := by unfold start; rw [hk,ha]; decide
    apply choice.2.2.2 123 st hm
    constructor
    · rw [countDirect_eq,tree_eq r bounds,hk,ha]
      exact at123
    · have eq : trials r 123=425537 := by
        unfold trials
        rw [costDirect_eq,tree_eq r bounds,hk,ha,cost_g10_16 123 (by decide) (by decide)]
        decide +kernel
      rw [eq]
      omega
  · omega
  · rw [← Nat.choose_eq_descFactorial_div_factorial] at word
    have card := Nat.choose_le_choose (r.l-1) (show r.l+v-1≤r.l+(450-raw r m 0)-1 by omega)
    exact not_lt_of_ge (((Nat.pow_le_pow_left radix r.l).trans volume).trans (Nat.mul_le_mul room card)) word
  · have pass := (choice.2.2.1.resolve_right notLast).2
    omega

#print axioms exclusion
end Single16Terminal
