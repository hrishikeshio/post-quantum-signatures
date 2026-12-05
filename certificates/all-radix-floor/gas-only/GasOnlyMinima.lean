import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Sym.Card
import Mathlib.Tactic

section
namespace CalibratedFloor

def price (b n : ℕ) := max (40*b)
  (16*b+(361175811518324500+1942041884816754*n+5000000000000)/10000000000000)

theorem affine_le_price (b n : ℕ) : 16*b+36117+194*n≤price b n := by
  unfold price
  apply le_trans _ (le_max_right _ _)
  have r : 36117+194*n ≤
      (361175811518324500+1942041884816754*n+5000000000000)/10000000000000 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<10000000000000)).2
    omega
  omega

/-- A tree height can be characterized without rounded floating-point logs. -/
def heightOf (k a t : ℕ) : Prop :=
  k*2^a≤2^t ∧ (t=0 ∨ 2^(t-1)<k*2^a)

theorem height_bound {k a t : ℕ} (hk : 0<k) (valid : heightOf k a t) : a≤t := by
  have pow : (2:ℕ)^a≤2^t :=
    (by simpa using Nat.mul_le_mul_right (2^a) (show 1≤k by omega) : 2^a≤k*2^a).trans valid.1
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp pow

theorem calibrated_dominates (b raw m k a t : ℕ) (hk : 0<k) (height : heightOf k a t) :
    16*b+36117+194*(raw+m+5*a+26)≤price b (raw+m+5*t+26) := by
  have le := height_bound hk height
  have ops := Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 5 le) (raw+m)) 26
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left 194 ops) (16*b+36117)).trans
    (affine_le_price b (raw+m+5*t+26))

end CalibratedFloor

end
section
namespace TerminalCheck
open Finset

namespace PorsRadix

abbrev layer (w l s : ℕ) := {x : Fin l → Fin w // ∑ i, (x i).val = s}

private def marks {w l : ℕ} (x : Fin l → Fin w) : Multiset (Fin l) :=
  ∑ i, Multiset.replicate (w - 1 - (x i).val) i

private theorem marked {w l : ℕ} (x : Fin l → Fin w) (i : Fin l) :
    (marks x).count i = w - 1 - (x i).val := by
  simp [marks, Multiset.count_sum', Multiset.count_replicate]

private theorem count_marks {w l s : ℕ} (x : layer w l s) :
    (marks x.val).card = (w-1)*l - s := by
  have he (i : Fin l) : w - 1 - (x.val i).val + (x.val i).val = w - 1 := by
    have := (x.val i).isLt
    omega
  have h : (marks x.val).card + (∑ i, (x.val i).val) = (w-1)*l := by
    rw [marks, Multiset.card_sum, ← sum_add_distrib]
    simp [he, Nat.mul_comm]
  have hs := x.property
  omega

theorem layer_bound (w l s : ℕ) (hl : 0 < l) :
    Fintype.card (layer w l s) ≤ (l + ((w-1)*l-s) - 1).choose (l-1) := by
  classical
  let v := (w-1)*l-s
  let enc (x : layer w l s) : Sym (Fin l) v := ⟨marks x.val, count_marks x⟩
  have hinj : Function.Injective enc := by
    intro x y h
    apply Subtype.ext
    funext i
    apply Fin.ext
    have e := congrArg (fun a : Sym (Fin l) v ↦ a.val.count i) h
    change (marks x.val).count i = (marks y.val).count i at e
    rw [marked, marked] at e
    have := (x.val i).isLt
    have := (y.val i).isLt
    omega
  have h := Fintype.card_le_of_injective enc hinj
  rw [Sym.card_sym_eq_choose, Fintype.card_fin] at h
  have hsym := Nat.choose_symm (n := l+v-1) (k := v) (by omega)
  have e : l+v-1-v = l-1 := by omega
  rw [e] at hsym
  exact h.trans_eq hsym.symm


def attempts (w l s : ℕ) := (w^l+Fintype.card (layer w l s)-1)/Fintype.card (layer w l s)
end PorsRadix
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

/-- Decode the number of terms in a consecutive range of exponents,
    when the lower and selected ranges have too few terms to carry. -/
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
open PorsDecode

namespace PorsWords

/-- Enumerates sums of length-l words of radix w, with multiplicities. -/
def sums (w : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | l+1 => (List.range w).flatMap fun d ↦ (sums w l).map (d+·)

def target (w l s : ℕ) := (bucket s 1 (sums w l)).length

private theorem len (w l : ℕ) : (sums w l).length=w^l := by
  induction l with
  | zero => simp [sums]
  | succ l ih =>
    rw [sums,List.length_flatMap]
    simp [ih,pow_succ,Nat.mul_comm]

private theorem shift (B d : ℕ) (xs : List ℕ) :
    value B (xs.map (d+·))=B^d*value B xs := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    simp only [value,List.map_cons,List.sum_cons] at *
    rw [ih,pow_add,Nat.mul_add]

private theorem concat_value (B : ℕ) (xs ds : List ℕ) :
    value B (ds.flatMap fun d ↦ xs.map (d+·))=value B ds*value B xs := by
  induction ds with
  | nil => simp [value]
  | cons d ds ih =>
    rw [List.flatMap_cons]
    have add (a b : List ℕ) : value B (a++b) = value B a+value B b := by simp [value]
    rw [add,shift,ih]
    simp [value,Nat.add_mul]

private theorem evaluated (B w l : ℕ) : value B (sums w l)=(value B (List.range w))^l := by
  induction l with
  | zero => simp [sums,value]
  | succ l ih => rw [sums,concat_value,ih,pow_succ,Nat.mul_comm]

theorem coeff (B w l s : ℕ) (hs : w^l<B-1) (hb : 1<B) :
    target w l s = ((value B (List.range w))^l / B^s % B) % (B-1) := by
  have less (L U : ℕ) : (bucket L U (sums w l)).length ≤ w^l := by
    rw [← len]
    exact List.length_filter_le ..
  have eq := decode (B:=B) (L:=s) (U:=1) (cut:=0) hb (sums w l)
    (dvd_zero _) (by have := less 0 s;omega) ((less s 1).trans_lt hs)
  simpa [target,evaluated] using eq.symm


end PorsWords
namespace PorsWords
open Finset

private theorem mapped_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]

private theorem flatten_sum (L : List ℕ) (g : ℕ → List ℕ) :
    (L.flatMap g).sum = (L.map (fun x ↦ (g x).sum)).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem word_sum (w l : ℕ) (f : ℕ → ℕ) :
    (∑ x : Fin l → Fin w, f (∑ i, (x i).val)) = ((sums w l).map f).sum := by
  induction l generalizing f with
  | zero => simp [sums]
  | succ l ih =>
    let e := Fin.consEquiv (fun _ : Fin (l+1) ↦ Fin w)
    rw [← e.sum_comp (fun x ↦ f (∑ i, (x i).val)), Fintype.sum_prod_type]
    simp only [e, Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [sums, List.map_flatMap, flatten_sum, mapped_range, Finset.sum_range]
    apply Finset.sum_congr rfl
    intro d _
    simpa only [List.map_map, Function.comp_def] using ih (fun s ↦ f (d.val+s))

private theorem count_indicator (xs : List ℕ) (s : ℕ) :
    (xs.map (fun x ↦ if x=s then 1 else 0)).sum =
      (PorsDecode.bucket s 1 xs).length := by
  unfold PorsDecode.bucket
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x=s
    · subst x; simp [ih,Nat.add_comm]
    · by_cases h1 : s≤x
      · have h2 : ¬x≤s := by omega
        simp [h,h1,h2,ih]
      · simp [h,h1,ih]

theorem actual_card (w l s : ℕ) :
    Fintype.card {x : Fin l → Fin w // ∑ i, (x i).val = s} = target w l s := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter]
  exact (word_sum w l (fun v ↦ if v=s then 1 else 0)).trans (count_indicator _ s)


end PorsWords
namespace PorsRadix

private theorem fixed_sum_bound (w n s : ℕ) :
    Fintype.card (layer w (n+1) s) ≤ w^n := by
  let drop (f : layer w (n+1) s) : Fin n → Fin w := fun i ↦ f.val i.castSucc
  have hinj : Function.Injective drop := by
    intro x y h
    have hp (i : Fin n) : x.val i.castSucc = y.val i.castSucc := congrFun h i
    have hx := x.property
    have hy := y.property
    rw [Fin.sum_univ_castSucc] at hx hy
    simp_rw [hp] at hx
    have he : x.val (Fin.last n) = y.val (Fin.last n) := Fin.ext (by omega)
    apply Subtype.ext
    funext i
    exact Fin.lastCases he hp i
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective drop hinj

theorem radix_le_attempts (w l s : ℕ) (hw : 0 < w) (hl : 0 < l)
    (live : 0 < Fintype.card (layer w l s)) : w ≤ attempts w l s := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  let G := attempts w (n+1) s
  have HG : attempts w (n+1) s ≤ G := le_rfl
  rw [attempts, ← Nat.ceilDiv_eq_add_pred_div] at HG
  have a := (ceilDiv_le_iff_le_mul live).mp HG
  have b := a.trans (Nat.mul_le_mul_right G (fixed_sum_bound w n s))
  rw [pow_succ] at b
  exact Nat.le_of_mul_le_mul_left b (Nat.pow_pos hw)

end PorsRadix
open PorsRadix
namespace HeadTerminal

structure Row where
  d : ℕ
  u : ℕ
  k : ℕ
  a : ℕ
  l : ℕ
  w : ℕ
  v : ℕ
  lo : ℕ
  hi : ℕ

def f (r : Row) := 3*(r.k*2^r.a)-1
def th (n : ℕ) := 30+6*((28+16*n+31)/32)
def adjustment (r : Row) := (th r.l-42)*(r.d*2^r.u)
def reference (r : Row) := 42*(r.k-1)*(3*2^r.a-1)+th (r.k-1)+96*2^r.a
def treeWork (r : Row) (w : ℕ) := r.d*(2^r.u*(r.l*w+2)-1)
def hyper (r : Row) (w s : ℕ) := treeWork r w+r.d*attempts w r.l s
def badRatio (r : Row) (m L h : ℕ) : Prop :=
  m≠(r.k-1)*r.a-22+19 ∧ 111*reference r+11*(42*h+adjustment r)≤100*(42*f r+96*L)
instance (r : Row) (m L h : ℕ) : Decidable (badRatio r m L h) := by unfold badRatio; infer_instance
def invalid (r : Row) (m L h : ℕ) : Bool :=
  decide (10000000<h+f r+2*L ∨ badRatio r m L h)

def size (r : Row) (m : ℕ) := 32+16*(r.k+m)+r.d*((r.l+r.u)*16+4)
def raw (r : Row) (m v : ℕ) := 1+r.k+m+r.d*(v+2)+r.d*r.u
def price := CalibratedFloor.price
def height (r : Row) := (if r.k≤1 then 0 else (r.k-1).log2+1)+r.a
def ops (r : Row) (m v : ℕ) := raw r m v+m+5*height r+26
def limit (G b : ℕ) := ((G-1-16*b+1)*10000000000000-1-361175811518324500-5000000000000)/1942041884816754
def capV (G : ℕ) (r : Row) (m : ℕ) :=
  min r.v (min (450-raw r m 0) (limit G (size r m)-ops r m 0)/r.d)
def base := 2^160
def wordPoly (r : Row) := PorsDecode.value base (List.range r.w)^r.l
def ceil (n c : ℕ) := (n+c-1)/c
def capH (r : Row) (L : ℕ) := 10000000-f r-2*L
def capA (r : Row) (L : ℕ) := (capH r L-treeWork r r.w)/r.d

def digitTest (r : Row) (m L c : ℕ) : Bool :=
  decide (c=0) || invalid r m L (treeWork r r.w+r.d*ceil (r.w^r.l) c)

def digits (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0,_ => true
  | n+1,x => test ((x%base)%(base-1)) && digits test n (x/base)

private theorem atDigit {test : ℕ → Bool} {n x j : ℕ} (ok : digits test n x=true) (idx : j<n) :
    test (((x/base^j)%base)%(base-1))=true := by
  induction n generalizing x j with
  | zero => omega
  | succ n ih =>
    simp only [digits,Bool.and_eq_true] at ok
    cases j with
    | zero => simpa using ok.1
    | succ j =>
      have bound := ih ok.2 (by omega : j<n)
      simpa only [Nat.div_div_eq_div_mul,pow_succ',Nat.mul_comm (base^j) base] using bound

def test (G : ℕ) (r : Row) (m L : ℕ) : Bool :=
  let V := capV G r m
  let start := (r.w-1)*r.l-V
  decide (capH r L<treeWork r r.w ∨ badRatio r m L (capH r L)) ||
    (decide (0<r.d ∧ 0<r.l ∧ r.w^r.l<base-1 ∧
       (r.v≤V ∨ G≤price (size r m) (ops r m (V+1)) ∨ 450<raw r m (V+1)) ∧
       capA r L*((r.l+V-1).descFactorial (r.l-1)/(r.l-1).factorial)<(r.w+1)^r.l) &&
     (decide (capA r L*((r.l+V-1).descFactorial (r.l-1)/(r.l-1).factorial)<r.w^r.l) ||
       digits (digitTest r m L) (V+1) (wordPoly r/base^start)))

theorem mPrice {b v v' : ℕ} (le : v≤v') : price b v≤price b v' := by
  unfold price CalibratedFloor.price
  omega

theorem sound {G : ℕ} {r : Row} {m L w s : ℕ} (ok : test G r m L=true)
    (hw : r.w≤w) (live : 0<Fintype.card (layer w r.l s))
    (hv : (w-1)*r.l-s≤r.v) (budget : hyper r w s+f r+2*L≤10000000)
    (choose : ¬badRatio r m L (hyper r w s)) (ve : raw r m ((w-1)*r.l-s)≤450)
    (cheap : price (size r m) (ops r m ((w-1)*r.l-s))<G) : False := by
  let v := (w-1)*r.l-s
  let V := capV G r m
  have ht : treeWork r r.w≤treeWork r w := by
    apply Nat.mul_le_mul_left
    apply Nat.sub_le_sub_right
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left r.l hw) 2)
  have hh : hyper r w s≤capH r L := by unfold capH; omega
  have hbase : treeWork r r.w≤hyper r w s := ht.trans (by unfold hyper; omega)
  simp only [test,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with (no|ratio)|⟨⟨hd,hl,small,vc,num⟩,scan⟩
  · omega
  · apply choose
    exact ⟨ratio.1,by have := ratio.2; omega⟩
  have bound : v≤V := by
    by_contra! fail
    have le : raw r m (V+1)≤raw r m v := by
      unfold raw
      have mul := Nat.mul_le_mul_left r.d (by omega : V+1+2≤v+2)
      omega
    rcases vc with x|x|x
    · exact (not_lt_of_ge (hv.trans x)) fail
    · exact (not_lt_of_ge (x.trans (mPrice (by unfold ops; dsimp [V,v] at le; omega)))) cheap
    · exact (not_lt_of_ge (le.trans ve)) x
  have attemptsMax : attempts w r.l s≤capA r L := by
    apply (Nat.le_div_iff_mul_le hd).2
    rw [Nat.mul_comm]
    unfold hyper at hh
    omega
  have vol : w^r.l ≤ capA r L*Fintype.card (layer w r.l s) := by
    rw [attempts,← Nat.ceilDiv_eq_add_pred_div] at attemptsMax
    simpa only [Nat.mul_comm] using (ceilDiv_le_iff_le_mul live).mp attemptsMax
  have cb := layer_bound w r.l s hl
  have cc := Nat.choose_le_choose (r.l-1) (by omega : r.l+v-1≤r.l+V-1)
  have upper := vol.trans (Nat.mul_le_mul_left (capA r L) (cb.trans cc))
  have aw : w=r.w := by
    by_contra ne
    rw [← Nat.choose_eq_descFactorial_div_factorial] at num
    have pw := Nat.pow_le_pow_left (by omega : r.w+1≤w) r.l
    exact (not_lt_of_ge (pw.trans upper)) num
  subst w
  rcases scan with impossible|scan
  · rw [← Nat.choose_eq_descFactorial_div_factorial] at impossible
    exact (not_lt_of_ge upper) impossible
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp live
  have hs : s≤(r.w-1)*r.l := by
    rw [← x.property]
    calc
      _ ≤ ∑ i : Fin r.l, (r.w-1) :=
        Finset.sum_le_sum fun i _ ↦ by have := (x.val i).isLt; omega
      _ = _ := by simp [Nat.mul_comm]
  let first := (r.w-1)*r.l-V
  have startle : first≤s := by dsimp [first,v,V] at *; omega
  have idx : s-first<V+1 := by dsimp [first]; omega
  have atS := atDigit scan idx
  change digitTest r m L ((((wordPoly r/base^first)/base^(s-first))%base)%(base-1))=true at atS
  rw [Nat.div_div_eq_div_mul,←pow_add,show first+(s-first)=s by omega] at atS
  have cardEq : Fintype.card (layer r.w r.l s) = (wordPoly r/base^s%base)%(base-1) :=
    (PorsWords.actual_card ..).trans (PorsWords.coeff base _ _ _ small (by decide))
  rw [←cardEq] at atS
  simp only [digitTest,invalid,Bool.or_eq_true,decide_eq_true_eq] at atS
  rcases atS with dead|tooMuch|fails
  · omega
  · exact (not_lt_of_ge budget) tooMuch
  · exact choose fails

end HeadTerminal

namespace HeadTerminal
abbrev Entry := Row × List (ℕ × ℕ)
def offset (e : Entry) (m : ℕ) := e.2[m-e.1.lo]?.getD (0,0)
def skip (r : Row) (m P : ℕ) := r.lo<m ∧
  100*(42*f r+96*P)<111*reference r+11*(42*treeWork r r.w+adjustment r)
instance (r : Row) (m P : ℕ) : Decidable (skip r m P) := by unfold skip; infer_instance
def cellTest (r : Row) (m P L : ℕ) := if P=0 then test 189169 r m L else decide (skip r m P)
def rowTest (e : Entry) := (List.range e.2.length).all fun j ↦
    let m := e.1.lo+j; let z := offset e m; cellTest e.1 m z.1 z.2
def cell16_0 : Entry := (⟨1,14,9,17,39,10,188,114,121⟩,[(0,3622583),(0,2038349),(0,1153053),(0,655829),(0,375097),(0,215764),(0,124837),(0,72663)])
private theorem pass_cell16_0 : rowTest cell16_0=true := by decide +kernel
def cell16_1 : Entry := (⟨1,14,9,17,41,9,186,114,119⟩,[(0,3622583),(0,2038349),(0,1153053),(0,655829),(0,375097),(0,215764)])
private theorem pass_cell16_1 : rowTest cell16_1=true := by decide +kernel
def cell16_2 : Entry := (⟨1,14,9,17,42,9,184,114,118⟩,[(0,3622583),(0,2038349),(0,1153053),(0,655829),(0,375097)])
private theorem pass_cell16_2 : rowTest cell16_2=true := by decide +kernel
def cell16_3 : Entry := (⟨1,14,9,17,43,8,183,114,117⟩,[(0,3622583),(0,2038349),(0,1153053),(0,655829)])
private theorem pass_cell16_3 : rowTest cell16_3=true := by decide +kernel
def cell16_4 : Entry := (⟨1,14,9,17,44,8,182,114,116⟩,[(0,3622583),(0,2038349),(0,1153053)])
private theorem pass_cell16_4 : rowTest cell16_4=true := by decide +kernel
def cell16_5 : Entry := (⟨1,14,9,17,45,8,180,114,115⟩,[(0,3622583),(0,2038349)])
private theorem pass_cell16_5 : rowTest cell16_5=true := by decide +kernel
def cell16_6 : Entry := (⟨1,14,9,17,46,7,179,114,114⟩,[(0,3622583)])
private theorem pass_cell16_6 : rowTest cell16_6=true := by decide +kernel
def cell16_7 : Entry := (⟨1,14,10,16,34,14,171,122,125⟩,[(0,738518),(0,425537),(0,246608),(0,143759)])
private theorem pass_cell16_7 : rowTest cell16_7=true := by decide +kernel
def cell16_8 : Entry := (⟨1,14,10,16,35,13,170,122,124⟩,[(0,738518),(0,425537),(425537,246608)])
private theorem pass_cell16_8 : rowTest cell16_8=true := by decide +kernel
def cell16_9 : Entry := (⟨1,14,10,16,36,12,168,122,123⟩,[(0,738518),(0,425537)])
private theorem pass_cell16_9 : rowTest cell16_9=true := by decide +kernel
def cell16_10 : Entry := (⟨1,14,10,16,37,12,167,122,122⟩,[(0,738518)])
private theorem pass_cell16_10 : rowTest cell16_10=true := by decide +kernel
def cell16_11 : Entry := (⟨2,10,7,18,34,14,113,86,88⟩,[(0,0),(0,0),(0,0)])
private theorem pass_cell16_11 : rowTest cell16_11=true := by decide +kernel
def cell16_12 : Entry := (⟨2,10,7,18,35,13,112,86,86⟩,[(0,0)])
private theorem pass_cell16_12 : rowTest cell16_12=true := by decide +kernel
def cell16_13 : Entry := (⟨2,12,7,17,32,16,123,80,88⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell16_13 : rowTest cell16_13=true := by decide +kernel
def cell16_14 : Entry := (⟨2,12,7,17,33,15,122,80,86⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell16_14 : rowTest cell16_14=true := by decide +kernel
def cell16_15 : Entry := (⟨2,12,7,17,34,14,121,80,84⟩,[(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell16_15 : rowTest cell16_15=true := by decide +kernel
def cell16_16 : Entry := (⟨2,12,7,17,35,13,119,80,82⟩,[(0,51539556),(0,0),(0,0)])
private theorem pass_cell16_16 : rowTest cell16_16=true := by decide +kernel
def cell16_17 : Entry := (⟨2,12,7,17,36,12,118,80,80⟩,[(0,51539556)])
private theorem pass_cell16_17 : rowTest cell16_17=true := by decide +kernel
def cell16_18 : Entry := (⟨2,12,8,15,32,16,122,83,87⟩,[(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell16_18 : rowTest cell16_18=true := by decide +kernel
def cell16_19 : Entry := (⟨2,12,8,15,33,15,121,83,85⟩,[(0,0),(0,0),(0,0)])
private theorem pass_cell16_19 : rowTest cell16_19=true := by decide +kernel
def cell16_20 : Entry := (⟨2,12,8,15,34,14,120,83,83⟩,[(0,0)])
private theorem pass_cell16_20 : rowTest cell16_20=true := by decide +kernel
def cell16_21 : Entry := (⟨2,12,9,13,32,16,128,82,86⟩,[(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell16_21 : rowTest cell16_21=true := by decide +kernel
def cell16_22 : Entry := (⟨2,12,9,13,33,15,126,82,84⟩,[(0,0),(0,0),(0,0)])
private theorem pass_cell16_22 : rowTest cell16_22=true := by decide +kernel
def cell16_23 : Entry := (⟨2,12,9,13,34,14,125,82,82⟩,[(0,584218)])
private theorem pass_cell16_23 : rowTest cell16_23=true := by decide +kernel
def cell16_24 : Entry := (⟨2,13,9,13,33,15,124,82,82⟩,[(0,0)])
private theorem pass_cell16_24 : rowTest cell16_24=true := by decide +kernel
def cells16 : List Entry := [cell16_0,cell16_1,cell16_2,cell16_3,cell16_4,cell16_5,cell16_6,cell16_7,cell16_8,cell16_9,cell16_10,cell16_11,cell16_12,cell16_13,cell16_14,cell16_15,cell16_16,cell16_17,cell16_18,cell16_19,cell16_20,cell16_21,cell16_22,cell16_23,cell16_24]
theorem cells16_pass : cells16.all rowTest=true := by simp [cells16,pass_cell16_0,pass_cell16_1,pass_cell16_2,pass_cell16_3,pass_cell16_4,pass_cell16_5,pass_cell16_6,pass_cell16_7,pass_cell16_8,pass_cell16_9,pass_cell16_10,pass_cell16_11,pass_cell16_12,pass_cell16_13,pass_cell16_14,pass_cell16_15,pass_cell16_16,pass_cell16_17,pass_cell16_18,pass_cell16_19,pass_cell16_20,pass_cell16_21,pass_cell16_22,pass_cell16_23,pass_cell16_24]
def cell20_0 : Entry := (⟨2,11,8,17,41,9,84,97,106⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_0 : rowTest cell20_0=true := by decide +kernel
def cell20_1 : Entry := (⟨2,11,8,17,43,8,82,97,102⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_1 : rowTest cell20_1=true := by decide +kernel
def cell20_2 : Entry := (⟨2,11,8,17,44,8,80,97,100⟩,[(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_2 : rowTest cell20_2=true := by decide +kernel
def cell20_3 : Entry := (⟨2,11,9,15,39,10,89,98,109⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_3 : rowTest cell20_3=true := by decide +kernel
def cell20_4 : Entry := (⟨2,11,9,15,41,9,87,98,105⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_4 : rowTest cell20_4=true := by decide +kernel
def cell20_5 : Entry := (⟨2,11,9,15,43,8,84,98,101⟩,[(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_5 : rowTest cell20_5=true := by decide +kernel
def cell20_6 : Entry := (⟨2,11,9,15,44,8,83,98,99⟩,[(0,0),(0,0)])
private theorem pass_cell20_6 : rowTest cell20_6=true := by decide +kernel
def cell20_7 : Entry := (⟨2,12,7,18,36,12,106,86,115⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_7 : rowTest cell20_7=true := by decide +kernel
def cell20_8 : Entry := (⟨2,12,7,18,38,11,103,86,111⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_8 : rowTest cell20_8=true := by decide +kernel
def cell20_9 : Entry := (⟨2,12,7,18,39,10,102,86,109⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_9 : rowTest cell20_9=true := by decide +kernel
def cell20_10 : Entry := (⟨2,12,7,18,40,10,100,86,107⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_10 : rowTest cell20_10=true := by decide +kernel
def cell20_11 : Entry := (⟨2,12,7,18,41,9,99,86,105⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_11 : rowTest cell20_11=true := by decide +kernel
def cell20_12 : Entry := (⟨2,12,7,18,42,9,98,86,103⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_12 : rowTest cell20_12=true := by decide +kernel
def cell20_13 : Entry := (⟨2,12,7,18,43,8,96,86,101⟩,[(0,85489469),(0,45392016),(0,24228902),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_13 : rowTest cell20_13=true := by decide +kernel
def cell20_14 : Entry := (⟨2,12,7,18,44,8,95,86,99⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_14 : rowTest cell20_14=true := by decide +kernel
def cell20_15 : Entry := (⟨2,12,7,18,45,8,94,86,97⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_15 : rowTest cell20_15=true := by decide +kernel
def cell20_16 : Entry := (⟨2,12,7,18,46,7,92,86,95⟩,[(0,85489469),(0,45392016),(0,24228902),(0,13001473),(0,7014394),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_16 : rowTest cell20_16=true := by decide +kernel
def cell20_17 : Entry := (⟨2,12,7,18,47,7,91,86,93⟩,[(0,85489469),(0,45392016),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_17 : rowTest cell20_17=true := by decide +kernel
def cell20_18 : Entry := (⟨2,12,7,18,48,7,90,86,91⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_18 : rowTest cell20_18=true := by decide +kernel
def cell20_19 : Entry := (⟨2,12,7,18,49,7,88,86,89⟩,[(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_19 : rowTest cell20_19=true := by decide +kernel
def cell20_20 : Entry := (⟨2,12,7,18,50,6,87,86,87⟩,[(0,85489469),(0,45392016)])
private theorem pass_cell20_20 : rowTest cell20_20=true := by decide +kernel
def cell20_21 : Entry := (⟨2,12,8,16,36,12,103,90,114⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_21 : rowTest cell20_21=true := by decide +kernel
def cell20_22 : Entry := (⟨2,12,8,16,38,11,100,90,110⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_22 : rowTest cell20_22=true := by decide +kernel
def cell20_23 : Entry := (⟨2,12,8,16,39,10,99,90,108⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_23 : rowTest cell20_23=true := by decide +kernel
def cell20_24 : Entry := (⟨2,12,8,16,40,10,98,90,106⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_24 : rowTest cell20_24=true := by decide +kernel
def cell20_25 : Entry := (⟨2,12,8,16,41,9,96,90,104⟩,[(0,7533519),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_25 : rowTest cell20_25=true := by decide +kernel
def cell20_26 : Entry := (⟨2,12,8,16,42,9,95,90,102⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_26 : rowTest cell20_26=true := by decide +kernel
def cell20_27 : Entry := (⟨2,12,8,16,43,8,94,90,100⟩,[(0,7533519),(0,4103416),(0,2248734),(0,1239612),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_27 : rowTest cell20_27=true := by decide +kernel
def cell20_28 : Entry := (⟨2,12,8,16,44,8,92,90,98⟩,[(0,7533519),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_28 : rowTest cell20_28=true := by decide +kernel
def cell20_29 : Entry := (⟨2,12,8,16,45,8,91,90,96⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_29 : rowTest cell20_29=true := by decide +kernel
def cell20_30 : Entry := (⟨2,12,8,16,46,7,90,90,94⟩,[(0,7533519),(0,4103416),(0,2248734),(0,1239612),(0,687682)])
private theorem pass_cell20_30 : rowTest cell20_30=true := by decide +kernel
def cell20_31 : Entry := (⟨2,12,8,16,47,7,88,90,92⟩,[(0,7533519),(0,4103416),(0,2248734)])
private theorem pass_cell20_31 : rowTest cell20_31=true := by decide +kernel
def cell20_32 : Entry := (⟨2,12,8,16,48,7,87,90,90⟩,[(0,0)])
private theorem pass_cell20_32 : rowTest cell20_32=true := by decide +kernel
def cell20_33 : Entry := (⟨2,12,8,17,43,8,79,97,100⟩,[(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_33 : rowTest cell20_33=true := by decide +kernel
def cell20_34 : Entry := (⟨2,12,9,15,41,9,84,98,103⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_34 : rowTest cell20_34=true := by decide +kernel
def cell20_35 : Entry := (⟨2,12,9,15,43,8,82,98,99⟩,[(0,0),(0,0)])
private theorem pass_cell20_35 : rowTest cell20_35=true := by decide +kernel
def cell20_36 : Entry := (⟨2,12,10,13,36,12,100,95,112⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_36 : rowTest cell20_36=true := by decide +kernel
def cell20_37 : Entry := (⟨2,12,10,13,38,11,97,95,108⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_37 : rowTest cell20_37=true := by decide +kernel
def cell20_38 : Entry := (⟨2,12,10,13,39,10,96,95,106⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_38 : rowTest cell20_38=true := by decide +kernel
def cell20_39 : Entry := (⟨2,12,10,13,40,10,94,95,104⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_39 : rowTest cell20_39=true := by decide +kernel
def cell20_40 : Entry := (⟨2,12,10,13,41,9,93,95,102⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_40 : rowTest cell20_40=true := by decide +kernel
def cell20_41 : Entry := (⟨2,12,10,13,42,9,92,95,100⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_41 : rowTest cell20_41=true := by decide +kernel
def cell20_42 : Entry := (⟨2,12,10,13,43,8,90,95,98⟩,[(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_42 : rowTest cell20_42=true := by decide +kernel
def cell20_43 : Entry := (⟨2,12,10,13,44,8,89,95,96⟩,[(0,0),(0,0)])
private theorem pass_cell20_43 : rowTest cell20_43=true := by decide +kernel
def cell20_44 : Entry := (⟨2,12,11,12,39,10,92,98,105⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_44 : rowTest cell20_44=true := by decide +kernel
def cell20_45 : Entry := (⟨2,12,11,12,41,9,89,98,101⟩,[(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_45 : rowTest cell20_45=true := by decide +kernel
def cell20_46 : Entry := (⟨2,12,11,12,42,9,88,98,99⟩,[(0,0),(0,0)])
private theorem pass_cell20_46 : rowTest cell20_46=true := by decide +kernel
def cell20_47 : Entry := (⟨2,12,12,11,39,10,92,99,104⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_47 : rowTest cell20_47=true := by decide +kernel
def cell20_48 : Entry := (⟨2,12,12,11,41,9,89,99,100⟩,[(0,0),(0,0)])
private theorem pass_cell20_48 : rowTest cell20_48=true := by decide +kernel
def cell20_49 : Entry := (⟨2,13,8,16,39,10,97,90,106⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_49 : rowTest cell20_49=true := by decide +kernel
def cell20_50 : Entry := (⟨2,13,8,16,41,9,94,90,102⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_50 : rowTest cell20_50=true := by decide +kernel
def cell20_51 : Entry := (⟨2,13,8,16,42,9,93,90,100⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_51 : rowTest cell20_51=true := by decide +kernel
def cell20_52 : Entry := (⟨2,13,8,16,43,8,91,90,98⟩,[(0,7533519),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_52 : rowTest cell20_52=true := by decide +kernel
def cell20_53 : Entry := (⟨2,13,8,16,44,8,90,90,96⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_53 : rowTest cell20_53=true := by decide +kernel
def cell20_54 : Entry := (⟨2,13,8,16,45,8,89,90,94⟩,[(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_54 : rowTest cell20_54=true := by decide +kernel
def cell20_55 : Entry := (⟨2,13,8,16,46,7,87,90,92⟩,[(0,7533519),(0,4103416),(0,0)])
private theorem pass_cell20_55 : rowTest cell20_55=true := by decide +kernel
def cell20_56 : Entry := (⟨2,13,8,16,47,7,86,90,90⟩,[(0,0)])
private theorem pass_cell20_56 : rowTest cell20_56=true := by decide +kernel
def cell20_57 : Entry := (⟨2,13,9,14,36,12,104,90,111⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_57 : rowTest cell20_57=true := by decide +kernel
def cell20_58 : Entry := (⟨2,13,9,14,38,11,102,90,107⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_58 : rowTest cell20_58=true := by decide +kernel
def cell20_59 : Entry := (⟨2,13,9,14,39,10,100,90,105⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_59 : rowTest cell20_59=true := by decide +kernel
def cell20_60 : Entry := (⟨2,13,9,14,40,10,99,90,103⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_60 : rowTest cell20_60=true := by decide +kernel
def cell20_61 : Entry := (⟨2,13,9,14,41,9,98,90,101⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_61 : rowTest cell20_61=true := by decide +kernel
def cell20_62 : Entry := (⟨2,13,9,14,42,9,96,90,99⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_62 : rowTest cell20_62=true := by decide +kernel
def cell20_63 : Entry := (⟨2,13,9,14,43,8,95,90,97⟩,[(0,889064),(0,495270),(0,277832),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_63 : rowTest cell20_63=true := by decide +kernel
def cell20_64 : Entry := (⟨2,13,9,14,44,8,94,90,95⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_64 : rowTest cell20_64=true := by decide +kernel
def cell20_65 : Entry := (⟨2,13,9,14,45,8,92,90,93⟩,[(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_65 : rowTest cell20_65=true := by decide +kernel
def cell20_66 : Entry := (⟨2,13,9,14,46,7,91,90,91⟩,[(0,889064),(0,495270)])
private theorem pass_cell20_66 : rowTest cell20_66=true := by decide +kernel
def cell20_67 : Entry := (⟨2,13,10,13,39,10,93,95,104⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_67 : rowTest cell20_67=true := by decide +kernel
def cell20_68 : Entry := (⟨2,13,10,13,41,9,91,95,100⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_68 : rowTest cell20_68=true := by decide +kernel
def cell20_69 : Entry := (⟨2,13,10,13,42,9,89,95,98⟩,[(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_69 : rowTest cell20_69=true := by decide +kernel
def cell20_70 : Entry := (⟨2,13,10,13,43,8,88,95,96⟩,[(0,0),(0,0)])
private theorem pass_cell20_70 : rowTest cell20_70=true := by decide +kernel
def cell20_71 : Entry := (⟨2,13,11,12,41,9,87,98,99⟩,[(0,0),(0,0)])
private theorem pass_cell20_71 : rowTest cell20_71=true := by decide +kernel
def cell20_72 : Entry := (⟨2,13,13,10,39,10,92,98,101⟩,[(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_72 : rowTest cell20_72=true := by decide +kernel
def cells20 : List Entry := [cell20_0,cell20_1,cell20_2,cell20_3,cell20_4,cell20_5,cell20_6,cell20_7,cell20_8,cell20_9,cell20_10,cell20_11,cell20_12,cell20_13,cell20_14,cell20_15,cell20_16,cell20_17,cell20_18,cell20_19,cell20_20,cell20_21,cell20_22,cell20_23,cell20_24,cell20_25,cell20_26,cell20_27,cell20_28,cell20_29,cell20_30,cell20_31,cell20_32,cell20_33,cell20_34,cell20_35,cell20_36,cell20_37,cell20_38,cell20_39,cell20_40,cell20_41,cell20_42,cell20_43,cell20_44,cell20_45,cell20_46,cell20_47,cell20_48,cell20_49,cell20_50,cell20_51,cell20_52,cell20_53,cell20_54,cell20_55,cell20_56,cell20_57,cell20_58,cell20_59,cell20_60,cell20_61,cell20_62,cell20_63,cell20_64,cell20_65,cell20_66,cell20_67,cell20_68,cell20_69,cell20_70,cell20_71,cell20_72]
theorem cells20_pass : cells20.all rowTest=true := by simp [cells20,pass_cell20_0,pass_cell20_1,pass_cell20_2,pass_cell20_3,pass_cell20_4,pass_cell20_5,pass_cell20_6,pass_cell20_7,pass_cell20_8,pass_cell20_9,pass_cell20_10,pass_cell20_11,pass_cell20_12,pass_cell20_13,pass_cell20_14,pass_cell20_15,pass_cell20_16,pass_cell20_17,pass_cell20_18,pass_cell20_19,pass_cell20_20,pass_cell20_21,pass_cell20_22,pass_cell20_23,pass_cell20_24,pass_cell20_25,pass_cell20_26,pass_cell20_27,pass_cell20_28,pass_cell20_29,pass_cell20_30,pass_cell20_31,pass_cell20_32,pass_cell20_33,pass_cell20_34,pass_cell20_35,pass_cell20_36,pass_cell20_37,pass_cell20_38,pass_cell20_39,pass_cell20_40,pass_cell20_41,pass_cell20_42,pass_cell20_43,pass_cell20_44,pass_cell20_45,pass_cell20_46,pass_cell20_47,pass_cell20_48,pass_cell20_49,pass_cell20_50,pass_cell20_51,pass_cell20_52,pass_cell20_53,pass_cell20_54,pass_cell20_55,pass_cell20_56,pass_cell20_57,pass_cell20_58,pass_cell20_59,pass_cell20_60,pass_cell20_61,pass_cell20_62,pass_cell20_63,pass_cell20_64,pass_cell20_65,pass_cell20_66,pass_cell20_67,pass_cell20_68,pass_cell20_69,pass_cell20_70,pass_cell20_71,pass_cell20_72]
def cellMulti_0 : Entry := (⟨2,10,7,18,34,14,113,86,90⟩,[(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cellMulti_0 : rowTest cellMulti_0=true := by decide +kernel
def cellMulti_1 : Entry := (⟨2,10,7,18,35,13,112,86,88⟩,[(0,0),(0,0),(0,0)])
private theorem pass_cellMulti_1 : rowTest cellMulti_1=true := by decide +kernel
def cellMulti_2 : Entry := (⟨2,10,7,18,36,12,110,86,86⟩,[(0,0)])
private theorem pass_cellMulti_2 : rowTest cellMulti_2=true := by decide +kernel
def cellMulti_3 : Entry := (⟨2,11,7,18,35,13,109,86,86⟩,[(0,0)])
private theorem pass_cellMulti_3 : rowTest cellMulti_3=true := by decide +kernel
def cellMulti_4 : Entry := (⟨2,12,7,17,32,16,123,80,90⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cellMulti_4 : rowTest cellMulti_4=true := by decide +kernel
def cellMulti_5 : Entry := (⟨2,12,7,17,33,15,122,80,88⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cellMulti_5 : rowTest cellMulti_5=true := by decide +kernel
def cellMulti_6 : Entry := (⟨2,12,7,17,34,14,121,80,86⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cellMulti_6 : rowTest cellMulti_6=true := by decide +kernel
def cellMulti_7 : Entry := (⟨2,12,7,17,35,13,119,80,84⟩,[(0,51539556),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cellMulti_7 : rowTest cellMulti_7=true := by decide +kernel
def cellMulti_8 : Entry := (⟨2,12,7,17,36,12,118,80,82⟩,[(0,51539556),(0,27239622),(0,14480890)])
private theorem pass_cellMulti_8 : rowTest cellMulti_8=true := by decide +kernel
def cellMulti_9 : Entry := (⟨2,12,7,17,37,12,117,80,80⟩,[(0,0)])
private theorem pass_cellMulti_9 : rowTest cellMulti_9=true := by decide +kernel
def cellMulti_10 : Entry := (⟨2,12,8,15,32,16,122,83,89⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cellMulti_10 : rowTest cellMulti_10=true := by decide +kernel
def cellMulti_11 : Entry := (⟨2,12,8,15,33,15,121,83,87⟩,[(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cellMulti_11 : rowTest cellMulti_11=true := by decide +kernel
def cellMulti_12 : Entry := (⟨2,12,8,15,34,14,120,83,85⟩,[(0,0),(0,0),(0,0)])
private theorem pass_cellMulti_12 : rowTest cellMulti_12=true := by decide +kernel
def cellMulti_13 : Entry := (⟨2,12,8,15,35,13,118,83,83⟩,[(0,4707910)])
private theorem pass_cellMulti_13 : rowTest cellMulti_13=true := by decide +kernel
def cellMulti_14 : Entry := (⟨2,12,9,13,32,16,128,82,88⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cellMulti_14 : rowTest cellMulti_14=true := by decide +kernel
def cellMulti_15 : Entry := (⟨2,12,9,13,33,15,126,82,86⟩,[(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cellMulti_15 : rowTest cellMulti_15=true := by decide +kernel
def cellMulti_16 : Entry := (⟨2,12,9,13,34,14,125,82,84⟩,[(0,584218),(0,0),(0,0)])
private theorem pass_cellMulti_16 : rowTest cellMulti_16=true := by decide +kernel
def cellMulti_17 : Entry := (⟨2,12,9,13,35,13,124,82,82⟩,[(0,584218)])
private theorem pass_cellMulti_17 : rowTest cellMulti_17=true := by decide +kernel
def cellMulti_18 : Entry := (⟨2,12,10,12,32,16,122,86,87⟩,[(0,0),(0,0)])
private theorem pass_cellMulti_18 : rowTest cellMulti_18=true := by decide +kernel
def cellMulti_19 : Entry := (⟨2,13,7,17,36,12,116,80,80⟩,[(0,0)])
private theorem pass_cellMulti_19 : rowTest cellMulti_19=true := by decide +kernel
def cellMulti_20 : Entry := (⟨2,13,8,15,34,14,117,83,83⟩,[(0,0)])
private theorem pass_cellMulti_20 : rowTest cellMulti_20=true := by decide +kernel
def cellMulti_21 : Entry := (⟨2,13,9,13,33,15,124,82,84⟩,[(0,0),(0,0),(0,0)])
private theorem pass_cellMulti_21 : rowTest cellMulti_21=true := by decide +kernel
def cellMulti_22 : Entry := (⟨2,13,9,13,34,14,123,82,82⟩,[(0,0)])
private theorem pass_cellMulti_22 : rowTest cellMulti_22=true := by decide +kernel
def cellsMulti : List Entry := [cellMulti_0,cellMulti_1,cellMulti_2,cellMulti_3,cellMulti_4,cellMulti_5,cellMulti_6,cellMulti_7,cellMulti_8,cellMulti_9,cellMulti_10,cellMulti_11,cellMulti_12,cellMulti_13,cellMulti_14,cellMulti_15,cellMulti_16,cellMulti_17,cellMulti_18,cellMulti_19,cellMulti_20,cellMulti_21,cellMulti_22]
theorem cellsMulti_pass : cellsMulti.all rowTest=true := by simp [cellsMulti,pass_cellMulti_0,pass_cellMulti_1,pass_cellMulti_2,pass_cellMulti_3,pass_cellMulti_4,pass_cellMulti_5,pass_cellMulti_6,pass_cellMulti_7,pass_cellMulti_8,pass_cellMulti_9,pass_cellMulti_10,pass_cellMulti_11,pass_cellMulti_12,pass_cellMulti_13,pass_cellMulti_14,pass_cellMulti_15,pass_cellMulti_16,pass_cellMulti_17,pass_cellMulti_18,pass_cellMulti_19,pass_cellMulti_20,pass_cellMulti_21,pass_cellMulti_22]
end HeadTerminal
end TerminalCheck
end
section

open Finset

namespace PorsRadix

abbrev layer (w l s : ℕ) := {x : Fin l → Fin w // ∑ i, (x i).val = s}

private def marks {w l : ℕ} (x : Fin l → Fin w) : Multiset (Fin l) :=
  ∑ i, Multiset.replicate (w - 1 - (x i).val) i

private theorem marked {w l : ℕ} (x : Fin l → Fin w) (i : Fin l) :
    (marks x).count i = w - 1 - (x i).val := by
  simp [marks, Multiset.count_sum', Multiset.count_replicate]

private theorem count_marks {w l s : ℕ} (x : layer w l s) :
    (marks x.val).card = (w-1)*l - s := by
  have he (i : Fin l) : w - 1 - (x.val i).val + (x.val i).val = w - 1 := by
    have := (x.val i).isLt
    omega
  have h : (marks x.val).card + (∑ i, (x.val i).val) = (w-1)*l := by
    rw [marks, Multiset.card_sum, ← sum_add_distrib]
    simp [he, Nat.mul_comm]
  have hs := x.property
  omega

theorem layer_bound (w l s : ℕ) (hl : 0 < l) :
    Fintype.card (layer w l s) ≤ (l + ((w-1)*l-s) - 1).choose (l-1) := by
  classical
  let v := (w-1)*l-s
  let enc (x : layer w l s) : Sym (Fin l) v := ⟨marks x.val, count_marks x⟩
  have hinj : Function.Injective enc := by
    intro x y h
    apply Subtype.ext
    funext i
    apply Fin.ext
    have e := congrArg (fun a : Sym (Fin l) v ↦ a.val.count i) h
    change (marks x.val).count i = (marks y.val).count i at e
    rw [marked, marked] at e
    have := (x.val i).isLt
    have := (y.val i).isLt
    omega
  have h := Fintype.card_le_of_injective enc hinj
  rw [Sym.card_sym_eq_choose, Fintype.card_fin] at h
  have hsym := Nat.choose_symm (n := l+v-1) (k := v) (by omega)
  have e : l+v-1-v = l-1 := by omega
  rw [e] at hsym
  exact h.trans_eq hsym.symm

def attempts (w l s : ℕ) :=
  (w^l + Fintype.card (layer w l s) - 1) / Fintype.card (layer w l s)

def signer (d u k a w l s o : ℕ) :=
  d * (2^u*(l*w+2)-1 + attempts w l s) + (3*(k*2^a)-1) + 2*o

def verifier (d u k m w l s : ℕ) :=
  1 + k + m + d*((w-1)*l-s+2) + d*u

def bytes (d u k m l : ℕ) := 32 + 16*(k+m) + d*((l+u)*16+4)

end PorsRadix
namespace PorsRadix

private theorem fixed_sum_bound (w n s : ℕ) :
    Fintype.card (layer w (n+1) s) ≤ w^n := by
  let drop (f : layer w (n+1) s) : Fin n → Fin w := fun i ↦ f.val i.castSucc
  have hinj : Function.Injective drop := by
    intro x y h
    have hp (i : Fin n) : x.val i.castSucc = y.val i.castSucc := congrFun h i
    have hx := x.property
    have hy := y.property
    rw [Fin.sum_univ_castSucc] at hx hy
    simp_rw [hp] at hx
    have he : x.val (Fin.last n) = y.val (Fin.last n) := Fin.ext (by omega)
    apply Subtype.ext
    funext i
    exact Fin.lastCases he hp i
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective drop hinj

theorem radix_le_attempts (w l s : ℕ) (hw : 0 < w) (hl : 0 < l)
    (live : 0 < Fintype.card (layer w l s)) : w ≤ attempts w l s := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  let G := attempts w (n+1) s
  have HG : attempts w (n+1) s ≤ G := le_rfl
  rw [attempts, ← Nat.ceilDiv_eq_add_pred_div] at HG
  have a := (ceilDiv_le_iff_le_mul live).mp HG
  have b := a.trans (Nat.mul_le_mul_right G (fixed_sum_bound w n s))
  rw [pow_succ] at b
  exact Nat.le_of_mul_le_mul_left b (Nat.pow_pos hw)

end PorsRadix
open PorsRadix
namespace HeadContour

def start (K A : ℕ) := (K-1)*A-22
def size (D H K M l : ℕ) := 32+4*D+16*(H+K+M+D*l)
def raw0 (D H K M : ℕ) := 1+H+K+M+2*D
def affine (b v m a : ℕ) := 16*b+36117+194*(v+m+5*a+26)
def maxD (_ D H K A l : ℕ) :=
  let m := start K A
  let base := raw0 D H K m
  min (450-base) ((189168-16*size D H K m l-36117)/194-(base+m+5*A+26))/D
def maxM (G D H K l : ℕ) := (G-1-(32+4*D))/16-H-K-D*l
def fixed (D U K A l W : ℕ) := D*(2^U*(l*W+2)-1)+(3*(K*2^A)-1)
def gate (G D U H K A Z l W : ℕ) : Bool :=
  let F:=fixed D U K A l W
  let V:=maxD G D H K A l
  let b:=size D H K (start K A) l
  decide (Z≤1 ∧ b<G ∧ F+D*W≤10000000 ∧ 40*b≤189168 ∧
    affine b (raw0 D H K (start K A)) (start K A) A≤189168 ∧
    W^l≤((10000000-F)/D)*((V+(l-1)).descFactorial (l-1)/(l-1).factorial))

private theorem fit {G d u k a m o w l s D U H K A Z W : ℕ}
    (hd : 0<D) (lowD : D≤d) (lowU : U≤u) (lowH : H≤d*u) (lowK : K≤k)
    (lowA : A≤a) (lowZ : Z≤1) (lowW : W≤w) (hl : 0<l) (hw : 0<w)
    (live : 0<Fintype.card (layer w l s)) (sg : signer d u k a w l s o≤10000000)
    (hz : start k a≤m) (ve : verifier d u k m w l s≤450)
    (sm : size d (d*u) k m l<G) (cd : 40*size d (d*u) k m l≤189168)
    (gas : affine (size d (d*u) k m l) (verifier d u k m w l s) m a≤189168) :
    gate G D U H K A Z l W = true ∧ (w-1)*l-s≤maxD G D H K A l := by
  let v:=(w-1)*l-s
  let g:=attempts w l s
  let f:=fixed D U K A l W
  let b:=size D H K (start K A) l
  let r:=raw0 D H K (start K A)
  have ne : start K A≤m := by
    have c:=Nat.mul_le_mul (by omega : K-1≤k-1) lowA
    unfold start at *; omega
  have sz : b≤size d (d*u) k m l := by
    have dl := Nat.mul_le_mul_right l lowD
    dsimp [b,size]; omega
  have raw : r+D*v≤verifier d u k m w l s := by
    have dl := Nat.mul_le_mul_right v lowD
    change _≤1+k+m+d*(v+2)+d*u
    rw [Nat.mul_add]
    dsimp [r,raw0]; omega
  have ops : r+D*v+start K A+5*A+26≤verifier d u k m w l s+m+5*a+26 := by omega
  have sg0 : affine b (r+D*v) (start K A) A≤189168 :=
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 16 sz) 36117)
      (Nat.mul_le_mul_left 194 ops)).trans gas
  have gasOk : affine b r (start K A) A≤189168 := by
    apply le_trans _ sg0
    unfold affine; omega
  have hv : v≤maxD G D H K A l := by
    apply (Nat.le_div_iff_mul_le hd).2
    change v*D≤min (450-r) ((189168-16*b-36117)/194-(r+start K A+5*A+26))
    rw [Nat.mul_comm v D]
    apply le_min (by omega)
    have room : r+D*v+start K A+5*A+26≤(189168-16*b-36117)/194 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0<194)).2
      unfold affine at sg0; omega
    omega
  have t : D*(2^U*(l*W+2)-1)≤d*(2^u*(l*w+2)-1) := by
    apply Nat.mul_le_mul lowD
    have raw := Nat.mul_le_mul (Nat.pow_le_pow_right (show 0<2 by decide) lowU)
      (Nat.add_le_add_right (Nat.mul_le_mul_left l lowW) 2)
    omega
  have pp:=Nat.mul_le_mul lowK (Nat.pow_le_pow_right (by decide : 0<2) lowA)
  have fg : f+D*g≤10000000 := by
    change d*(2^u*(l*w+2)-1+g)+(3*(k*2^a)-1)+2*o≤10000000 at sg
    rw [Nat.mul_add] at sg
    have mul:=Nat.mul_le_mul_right g lowD
    dsimp [f,fixed]; omega
  have wl := lowW.trans (radix_le_attempts w l s hw hl live)
  have floor : D*W ≤ D*g := Nat.mul_le_mul_left D wl
  have gg : g≤(10000000-f)/D := by
    apply (Nat.le_div_iff_mul_le hd).2
    rw [Nat.mul_comm g D];omega
  have mass : w^l≤g*Fintype.card (layer w l s) := by
    have h : attempts w l s≤g := le_rfl
    rw [attempts,←Nat.ceilDiv_eq_add_pred_div] at h
    simpa [Nat.mul_comm] using (ceilDiv_le_iff_le_mul live).mp h
  have c:=layer_bound w l s hl
  rw [show l+((w-1)*l-s)-1=v+(l-1) by dsimp [v];omega] at c
  have cc := c.trans (Nat.choose_le_choose (l-1) (Nat.add_le_add_right hv _))
  rw [Nat.choose_eq_descFactorial_div_factorial] at cc
  have vol := (Nat.pow_le_pow_left lowW l).trans (mass.trans (Nat.mul_le_mul gg cc))
  exact ⟨decide_eq_true ⟨lowZ,sz.trans_lt sm,by omega,by omega,gasOk,vol⟩,hv⟩

end HeadContour

namespace HeadContour
def roots : ℕ := 0x400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000c0000180000300000600000c0000180000300000600000c0000180000300000600000c0000180000300000600000c0000180000300000600000c0000180000300000600000c0000180000300000600000c0000180000300000600000c0000180000300000600000c0000180000300000600000c0000180000300000600000c00001800003000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000140000280000500000a0000140000280000500000a0000180000300000600000c0000180000300000700000e00001c00003800008000010000020000048000090000140000280000580000c0000180000340000700000f0000200000480000a00001600003000006c0000f8000230000520000c00001c8000450000aa0001ac000458000b90002000005cc0011b000399000cb40031c000dee004aa9020000138119428a34c4b41989683312d06625a0cc4b41
def boxes16 : ℕ := 0x23480b024450c024848c023c58d024050d0224a0f024448d0219110023460e023858e023c50e020e99c022c70f024048f024840e023458f023850f023c4160240412021899c022461c022859a022c51a023049a023841a024039a0224696023051602344960244396022c5940228612023849202483920220790023c39c024c316023860b0238a86023068f022880e021c81a022071a02542a1024831a024860602383a40214d1a02186a7021d20e0210ca4022452702502a7020ada7
def neg16 : ℕ := 0x2040a8020c725022832502540a2020cd1d021471d021c59d023c31d0210d1b0214a1b021c69b022841b024031b022469702305170234497023c4170244397024c317022c59502286130238493024041302483930210d910218a110220791021c890022081002247100228690022c61002305900234510023c490021118f021ca8f022878f023460f023858f023c50f024440f023c58e024050e024448e024450d024848d022c78c023070c023468c023860c0220a8702288870238687023c607024058702485070206e01020ea0102112810220b01023c681024c381025030102580810404081
def rows16 : ℕ := 0x52291f01e21068241a0229148fa0e11034120c01150a47e078841a0906008ac5240040400d048300453299e01c220782018022a94cf20f1083c100c0115ca67a080801e0806008a0503b0304811038300452281dc1a230881c18022a140f20e110440e0c01158a07a07884220706008b0503d84040110383004562b1c01a230901c14022c158e20e110480e0a011e8f4a706094200a07004f67a54030481005038027c3d2a81a23080281c013e9e9560e11040140e009c8e4b3038b8220907004e6725a0205a11048380274392d8102c088241c013a9c96e0815844120e009d8e4b8048a8220907004ee725d0245211048380279392f01427088241c01
def boxes20 : ℕ := 0x24458e024060e023098f023c68f0221410023870f0240510020f42102155160218b1c022c69402444140238512022079c022081a022471a023c41a02286980238498022c6160230596023451602404160224794023c494020cf270210d270220627022469c022859c022c51c023841c024c31c022861a022c59a023051a023449a024439a024839602383a702502a7023049c024039c0248410022ca0e024850d023878c024858c02446090240a88021c91c0214e9a0218724022c4a7025412c020b5ac023c3300214830
def neg20 : ℕ := 0x2040b102048ad02400ad020c8a802183a802401a802186a5020cfa2021489d021879d021c69d022451d023041d023c39d024031d0210d9b0214b9b022081b022471b022861b022c59b023051b023449b023c41b024439b022869902384990210f17022c61702305970234517024041702483970224795022c695023c495024441502385130218b91021c9910220891023c5110240491024841102248100228710023061002345900224a0f024058f024448f024848e023478d024858d024460a0224a890230a090234809023c70902406890207601020f481021158102194810224b0102446810248601024c3810250301025418102580810404081
def rows20 : ℕ := 0x65311701427050341a0231988ae0914830160d01180be58040ac1a0a06808c45f2c824540d0503404642f96c1229068281a023417cba0a13834140d0116cb45b038b81c0906808ba5a2e0205a0e04834045f2d178102c070241a0230968be0815838120d0118cb460048a81c0906808ca5a31024520e0483404672d18c1428070241a0234968c80a13838120d011acb466058981c0906808de5a34030480e04834045a2d1580e2f080201a022e168ae0717040100d01178b459040b4200806808c05a2d02058100403404622d16c102b080201a0232168ba0915040100d01198b45e048a4200806808d45a308284e100403404643196412290583018023418cb80a1382c180c0118cc458048a8180b06008ca622c824520c0583004693117014270602c18023017cb20816034140c01188be5a040ac1a0a06008c85f2e024540d0503004662f97412290682818023417cbc0a14034140c011a8be600509c1a0a06008d85f3082c4c0d0503004702f990182406828180231988a4081583c120c0119cc454048a41e0906008c86127820561104030045a2d15c0e300802018022e168b00717840100c01178b45a038b8200806008c05a2d8205a100403004622d170102c08020180232168bc0815840100c01198b45f048a8200806008d05a30024521004030046a2d188142808020180236168c60a13840100c011b8b46405898200806008e45a3383048100403004572b15c0c320901c18022c958b007188480e0c0116cac5a038c0240706008ba562d81c5e1203830045f2b1700e2e0901c180230958bc08168480e0c0118cac5f040b0240706008ca563002056120383004672b188122a0901c180234958c609148480e0c011acac64050a0240706008da56330284e1203830046f2b19c16260901c180239958d40c120480e0c0118cc453040b01e0905808ca622a020560f0482c04693115c122907824160236988b20a1383c120b01190c250040b0220805808cc612902056110402c046a309501229088201602
def boxesSingle : ℕ := 0x24458e024060e023098f023c68f0221410023870f0240510020f42102155160218b1c022c6940244414022079c023c41a0238498023059602345160240416023c494020cf270210d270220627021c89c022469c022859c022c51c023841c024c31c022861a022c59a023051a023449a024439a0224716024839602383a702502a702540a4023049c024039c0248410024850d023878c024858c02446090240a88022ca0f0213d8f
def negSingle : ℕ := 0x2040a802540a50204fa2021469d022441d023c31d022861b022c59b023051b023449b023c41b024439b02384990210d970214b97022471702305970234517024041702483970228695022c615023c49502444150218b91021c9110220811023851102404910248411020749002115900224790022871002306100234590024058f024448f024848e023478d024858d024460a0224a890230a090234809023c70902406890207e01021558102194810224b0102446810248601024c3810250301025410102580810404081
def rowsSingle : ℕ := 0x0
def boxesMulti : ℕ := 0x23480b024848c024050c0224a0f024448d0219110023858e023c50e020e99c022c70f024048f024840e023060f023458f023850f023c41602384940240412021899c022461c021c79a022859a022c51a023049a023841a024039a0224696022c59602305160234496024439602286140220792024839202403240220621023c39c024c3160238a860244606022071a021c89802542a1024831e0214d1a02093a702186a70210ca402284a702502a7
def negMulti : ℕ := 0x2040a8020c725022c325021c52202540a2024431f020541d020cd1d021471d022451d022c39d0210d1b0214a1b021c69b022851b022c41b024039b021c8190224697022c59702305170234497023c4170244397024c317022861502384950220793024041302483930210d910218a11021c910022081002247100228690022c61002305900234510023c490023858f023c50f024440f024448e024050d024848d022878c023068c023460c021ca8702288870238607023c58702445070206a010211181021cb01023c6810248501024c381025030102580810404081
def rowsMulti : ℕ := 0x148a47b070881a0906808a8523e03c420d048340453299d41c22078201a0228140e80c120440e0d0115cac7a08080180a06008a4523e034460d048300454291f41c220682418022b148fc0f10834120c01160a480080801a0906008a6533b034460f040300455299e01c220782018022b94cf20f1083c100c01164a67a080801e0806008a0503a8304a11038300452281d818240881c18022a140ee0d118440e0c01158a07907088220706008b0503d03c421103830045a281ec20200881c18022b158da0d118480e0b01158ac6e06090240705008b05638034461203828045a2b1c41c220901c1402
@[ext] structure Pt where
  h : ℕ
  k : ℕ
  a : ℕ
  z : ℕ

def dom (p x : Pt) := p.h≤x.h ∧ p.k≤x.k ∧ p.a≤x.a ∧ p.z≤x.z
instance (p x : Pt) : Decidable (dom p x) := by unfold dom;infer_instance
def coord (b i j : ℕ) := b / (128^(4*i+j)) % 128
def point (b i : ℕ) : Pt := ⟨coord b i 0,coord b i 1,coord b i 2,coord b i 3⟩
def covers (b n : ℕ) (x : Pt) : Prop := ∃ i<n, dom x (point b i)
def outside (b n : ℕ) (x : Pt) : Prop := ∃ i<n, dom (point b i) x

private theorem trans {p q x : Pt} (pq : dom p q) (qx : dom q x) : dom p x :=
  ⟨pq.1.trans qx.1,pq.2.1.trans qx.2.1,pq.2.2.1.trans qx.2.2.1,pq.2.2.2.trans qx.2.2.2⟩

def partition (b count neg nneg : ℕ) : ℕ → Pt → Bool
  | 0,p => (List.range nneg).any (fun i ↦ decide (dom (point neg i) p))
  | n+1,p =>
    let e:=point b (count-(n+1))
    if dom p e then
      partition b count neg nneg n {p with h:=e.h+1} &&
      partition b count neg nneg n {p with k:=e.k+1} &&
      partition b count neg nneg n {p with a:=e.a+1} &&
      partition b count neg nneg n {p with z:=e.z+1}
    else partition b count neg nneg n p

private theorem partition_ok {b count neg nneg : ℕ} (x : Pt) (n : ℕ) (hn : n≤count)
    (p : Pt) (inside : dom p x) (cert : partition b count neg nneg n p=true) :
    covers b count x ∨ outside neg nneg x := by
  induction n generalizing p with
  | zero =>
    obtain ⟨i,hi,hit⟩ := List.any_eq_true.mp cert
    exact Or.inr ⟨i,List.mem_range.mp hi,trans (of_decide_eq_true hit) inside⟩
  | succ n ih =>
    let e:=point b (count-(n+1))
    have next:=ih (by omega)
    change (if dom p e then _ else _)=true at cert
    split at cert
    · simp only [Bool.and_eq_true] at cert
      rcases cert with ⟨⟨⟨h,k⟩,a⟩,z⟩
      by_cases hh : x.h≤e.h
      · by_cases hk : x.k≤e.k
        · by_cases ha : x.a≤e.a
          · by_cases hz : x.z≤e.z
            · exact Or.inl ⟨count-(n+1),by omega,hh,hk,ha,hz⟩
            · apply next _ _ z
              exact ⟨inside.1,inside.2.1,inside.2.2.1,Nat.lt_of_not_ge hz⟩
          · apply next _ _ a
            exact ⟨inside.1,inside.2.1,Nat.lt_of_not_ge ha,inside.2.2.2⟩
        · apply next _ _ k
          exact ⟨inside.1,Nat.lt_of_not_ge hk,inside.2.2.1,inside.2.2.2⟩
      · apply next _ _ h
        exact ⟨Nat.lt_of_not_ge hh,inside.2.1,inside.2.2.1,inside.2.2.2⟩
    · exact next p inside cert

def heightStep (D : ℕ) (p : Pt) := if D<5 then (p.h+D-1)/D else 1
def adjust (D : ℕ) (p : Pt) : Pt := ⟨max p.h (D*heightStep D p),p.k,p.a,p.z⟩
def field (rows i j : ℕ) := rows / (512^(9*i+j)) % 512
def row (G rows i D l : ℕ) (x : Pt) (W V : ℕ) :=
  D<5 ∧ D=field rows i 0 ∧ x.h=D*field rows i 1 ∧ x.k=field rows i 2 ∧
  x.a=field rows i 3 ∧ l=field rows i 4 ∧ field rows i 5≤W ∧ V≤field rows i 6 ∧
  field rows i 7=start x.k x.a ∧ field rows i 8=maxM G D x.h x.k l
instance (G r i D l : ℕ) (x : Pt) (w v : ℕ) : Decidable (row G r i D l x w v) := by
  unfold row;infer_instance
def low (l : ℕ) := roots/(8388608^(l-1))%8388608
private theorem root_test : (List.range 296).all
    (fun i ↦ decide ((low (i+1)-1)^(i+1)<2^128))=true := by decide +kernel
private theorem minw {l w : ℕ} (hl : 0<l) (bl : l≤296) (cap : 2^128≤w^l) : low l≤w := by
  by_contra! wrong
  have hm := List.all_eq_true.mp root_test (l-1) (List.mem_range.mpr (by omega))
  rw [show l-1+1=l by omega] at hm
  exact (not_lt_of_ge cap) (lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : w≤low l-1) _) (of_decide_eq_true hm))

def testGate (G D l : ℕ) (p : Pt) := gate G D (heightStep D p) p.h p.k p.a p.z l (low l)
def inRows (G D l rows nr : ℕ) (p : Pt) :=
 (List.range nr).any (fun i ↦ decide (row G rows i D l p (low l) (maxD G D p.h p.k p.a l)))

def last (G D l rows nr : ℕ) : ℕ → Pt → Bool
  | 0,p => !(testGate G D l (adjust D p))
  | n+1,p =>
    let c:=adjust D p
    if testGate G D l c then
      inRows G D l rows nr c &&
      last G D l rows nr n {c with h:=c.h+1} &&
      last G D l rows nr n {c with k:=c.k+1} &&
      last G D l rows nr n {c with a:=c.a+1} &&
      last G D l rows nr n {c with z:=c.z+1}
    else true

private theorem last_ok {G D l rows nr : ℕ} (x : Pt)
    (close : ∀ p, dom p x → dom (adjust D p) x)
    (real : ∀ p, dom p x → testGate G D l p=true)
    (n : ℕ) (p : Pt) (inside : dom p x) (yes : last G D l rows nr n p=true) :
    ∃ i<nr, row G rows i D l x (low l) (maxD G D x.h x.k x.a l) := by
  induction n generalizing p with
  | zero => simp [last,real _ (close p inside)] at yes
  | succ n ih =>
    let c:=adjust D p
    have ci := close p inside
    change dom c x at ci
    have hit := real c ci
    change (if testGate G D l c then _ else _)=true at yes
    simp only [hit,ite_true,Bool.and_eq_true] at yes
    obtain ⟨⟨⟨⟨r,h⟩,k⟩,a⟩,z⟩ := yes
    obtain ⟨hh,hk,ha,hz⟩ := ci
    rcases hh.eq_or_lt with e1|gt
    · rcases hk.eq_or_lt with e2|gt
      · rcases ha.eq_or_lt with e3|gt
        · rcases hz.eq_or_lt with e4|gt
          · obtain ⟨i,hi,ok⟩ := List.any_eq_true.mp r
            have eq : c=x := Pt.ext e1 e2 e3 e4
            refine ⟨i,List.mem_range.mp hi,?_⟩
            have actual : row G rows i D l c (low l) (maxD G D c.h c.k c.a l) :=
              of_decide_eq_true ok
            simpa only [eq] using actual
          · apply ih _ _ z
            exact ⟨hh,hk,ha,gt⟩
        · apply ih _ _ a
          exact ⟨hh,hk,gt,hz⟩
      · apply ih _ _ k
        exact ⟨hh,gt,ha,hz⟩
    · apply ih _ _ h
      exact ⟨gt,hk,ha,hz⟩

def checkCost (G D neg nneg rows nr : ℕ) :=
  (List.range nneg).all (fun i ↦ (List.range (G/(16*D))).all
    (fun j ↦ last G D (j+1) rows nr 8 (point neg i)))


def covered (r i d u k a m w l s : ℕ) := d=field r i 0 ∧ u=field r i 1 ∧ k=field r i 2 ∧ a=field r i 3 ∧ l=field r i 4 ∧ field r i 5≤w ∧ (w-1)*l-s≤field r i 6 ∧ field r i 7≤m ∧ m≤field r i 8

private theorem useTables {G pos nr neg nn rows rn : ℕ}
    (bounds : G≤4730) (part : partition pos nr neg nn nr ⟨1,1,1,1⟩=true)
    (cost : ∀ D, 0<D → D≤5 → checkCost G D neg nn rows rn=true)
    (d u k a m o w l s : ℕ) (hd : 0<d) (hu : 0<u) (hk : 0<k) (ha : 0<a)
    (hz : start k a≤m) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l)
    (live : 0<Fintype.card (layer w l s)) (sg : signer d u k a w l s o≤10000000)
    (ve : verifier d u k m w l s≤450) (sm : size d (d*u) k m l<G) (cd : 40*size d (d*u) k m l≤189168)
    (gas : affine (size d (d*u) k m l) (verifier d u k m w l s) m a≤189168) :
    covers pos nr ⟨d*u,k,a,1⟩ ∨ ∃ i<rn, covered rows i d u k a m w l s := by
  let D:=min d 5
  have dpos : 0<D := by dsimp [D];omega
  have dlow : D≤d := min_le_left _ _
  have dhigh : D≤5 := min_le_right _ _
  have smallD (h : D<5) : D=d := by dsimp [D] at *;omega
  let x : Pt := ⟨d*u,k,a,1⟩
  have in0 : dom ⟨1,1,1,1⟩ x := ⟨Nat.mul_pos hd hu,hk,ha,le_rfl⟩
  rcases partition_ok x nr le_rfl _ in0 part with ok|⟨i,hi,ins⟩
  · exact Or.inl ok
  have B : 32+4*d+16*(d*u+k+m+d*l)<G := sm
  have dl := Nat.mul_le_mul_right l dlow
  have ll : l≤G/(16*D) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).2
    rw [show l*(16*D)=16*(D*l) by ring]
    omega
  have ll' : l≤296 := by
    have : 1*l≤d*l := Nat.mul_le_mul_right l hd
    omega
  have wmin:=minw hl ll' cap
  have hh (p : Pt) (pp : dom p x) : heightStep D p≤u := by
    by_cases lt : D<5
    · have press : p.h≤D*u := by simpa only [smallD lt,x] using pp.1
      simp only [heightStep,if_pos lt]
      apply Nat.lt_succ_iff.mp
      apply (Nat.div_lt_iff_lt_mul dpos).2
      rw [Nat.succ_mul,Nat.mul_comm u D]
      omega
    · simp only [heightStep,if_neg lt];omega
  have cl (p : Pt) (pp : dom p x) : dom (adjust D p) x := by
    exact ⟨max_le pp.1 (Nat.mul_le_mul dlow (hh p pp)),pp.2.1,pp.2.2.1,
      pp.2.2.2⟩
  have ff (p : Pt) (pp : dom p x) :=
    fit dpos dlow (hh p pp) pp.1 pp.2.1 pp.2.2.1 pp.2.2.2 wmin hl hw live sg hz ve sm cd gas
  have ct:=List.all_eq_true.mp (cost D dpos dhigh) i (List.mem_range.mpr hi)
  have yes:=List.all_eq_true.mp ct (l-1) (List.mem_range.mpr (by omega))
  rw [show l-1+1=l by omega] at yes
  obtain ⟨j,hj,hit⟩ := last_ok x cl (fun p pp ↦ (ff p pp).1) 8 _ ins yes
  rcases hit with ⟨sd,dd,uu,kk,aa,ls,ww,vv,zl,zh⟩
  have vv' := (ff x ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩).2
  have eq:=smallD sd
  rw [eq] at dd uu zh
  have ueq : u=field rows j 1 := Nat.eq_of_mul_eq_mul_left hd uu
  have mb : m≤maxM G d (d*u) k l := by unfold maxM;omega
  exact Or.inr ⟨j,hj,dd,ueq,kk,aa,ls,ww.trans wmin,vv'.trans vv,zl.trans_le hz,mb.trans_eq zh.symm⟩
private theorem useSingleTables {G pos nr neg nn rows rn : ℕ}
    (bounds : G≤4730) (part : partition pos nr neg nn nr ⟨1,1,1,1⟩=true)
    (cost : ∀ D, D=1 → checkCost G D neg nn rows rn=true)
    (d u k a m o w l s : ℕ) (hd : 0<d) (one : d=1) (hu : 0<u) (hk : 0<k) (ha : 0<a)
    (hz : start k a≤m) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l)
    (live : 0<Fintype.card (layer w l s)) (sg : signer d u k a w l s o≤10000000)
    (ve : verifier d u k m w l s≤450) (sm : size d (d*u) k m l<G) (cd : 40*size d (d*u) k m l≤189168)
    (gas : affine (size d (d*u) k m l) (verifier d u k m w l s) m a≤189168) :
    covers pos nr ⟨d*u,k,a,1⟩ ∨ ∃ i<rn, covered rows i d u k a m w l s := by
  let D:=min d 5
  have dpos : 0<D := by dsimp [D];omega
  have dlow : D≤d := min_le_left _ _
  have dhigh : D≤5 := min_le_right _ _
  have smallD (h : D<5) : D=d := by dsimp [D] at *;omega
  let x : Pt := ⟨d*u,k,a,1⟩
  have in0 : dom ⟨1,1,1,1⟩ x := ⟨Nat.mul_pos hd hu,hk,ha,le_rfl⟩
  rcases partition_ok x nr le_rfl _ in0 part with ok|⟨i,hi,ins⟩
  · exact Or.inl ok
  have B : 32+4*d+16*(d*u+k+m+d*l)<G := sm
  have dl := Nat.mul_le_mul_right l dlow
  have ll : l≤G/(16*D) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).2
    rw [show l*(16*D)=16*(D*l) by ring]
    omega
  have ll' : l≤296 := by
    have : 1*l≤d*l := Nat.mul_le_mul_right l hd
    omega
  have wmin:=minw hl ll' cap
  have hh (p : Pt) (pp : dom p x) : heightStep D p≤u := by
    by_cases lt : D<5
    · have press : p.h≤D*u := by simpa only [smallD lt,x] using pp.1
      simp only [heightStep,if_pos lt]
      apply Nat.lt_succ_iff.mp
      apply (Nat.div_lt_iff_lt_mul dpos).2
      rw [Nat.succ_mul,Nat.mul_comm u D]
      omega
    · simp only [heightStep,if_neg lt];omega
  have cl (p : Pt) (pp : dom p x) : dom (adjust D p) x := by
    exact ⟨max_le pp.1 (Nat.mul_le_mul dlow (hh p pp)),pp.2.1,pp.2.2.1,
      pp.2.2.2⟩
  have ff (p : Pt) (pp : dom p x) :=
    fit dpos dlow (hh p pp) pp.1 pp.2.1 pp.2.2.1 pp.2.2.2 wmin hl hw live sg hz ve sm cd gas
  have ct:=List.all_eq_true.mp (cost D (by simp [D,one])) i (List.mem_range.mpr hi)
  have yes:=List.all_eq_true.mp ct (l-1) (List.mem_range.mpr (by omega))
  rw [show l-1+1=l by omega] at yes
  obtain ⟨j,hj,hit⟩ := last_ok x cl (fun p pp ↦ (ff p pp).1) 8 _ ins yes
  rcases hit with ⟨sd,dd,uu,kk,aa,ls,ww,vv,zl,zh⟩
  have vv' := (ff x ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩).2
  have eq:=smallD sd
  rw [eq] at dd uu zh
  have ueq : u=field rows j 1 := Nat.eq_of_mul_eq_mul_left hd uu
  have mb : m≤maxM G d (d*u) k l := by unfold maxM;omega
  exact Or.inr ⟨j,hj,dd,ueq,kk,aa,ls,ww.trans wmin,vv'.trans vv,zl.trans_le hz,mb.trans_eq zh.symm⟩
private theorem useMultiTables {G pos nr neg nn rows rn : ℕ}
    (bounds : G≤4730) (part : partition pos nr neg nn nr ⟨1,1,1,1⟩=true)
    (cost : ∀ D, 2≤D → D≤5 → checkCost G D neg nn rows rn=true)
    (d u k a m o w l s : ℕ) (hd : 0<d) (two : 2≤d) (hu : 0<u) (hk : 0<k) (ha : 0<a)
    (hz : start k a≤m) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l)
    (live : 0<Fintype.card (layer w l s)) (sg : signer d u k a w l s o≤10000000)
    (ve : verifier d u k m w l s≤450) (sm : size d (d*u) k m l<G) (cd : 40*size d (d*u) k m l≤189168)
    (gas : affine (size d (d*u) k m l) (verifier d u k m w l s) m a≤189168) :
    covers pos nr ⟨d*u,k,a,1⟩ ∨ ∃ i<rn, covered rows i d u k a m w l s := by
  let D:=min d 5
  have dpos : 0<D := by dsimp [D];omega
  have dlow : D≤d := min_le_left _ _
  have dhigh : D≤5 := min_le_right _ _
  have smallD (h : D<5) : D=d := by dsimp [D] at *;omega
  let x : Pt := ⟨d*u,k,a,1⟩
  have in0 : dom ⟨1,1,1,1⟩ x := ⟨Nat.mul_pos hd hu,hk,ha,le_rfl⟩
  rcases partition_ok x nr le_rfl _ in0 part with ok|⟨i,hi,ins⟩
  · exact Or.inl ok
  have B : 32+4*d+16*(d*u+k+m+d*l)<G := sm
  have dl := Nat.mul_le_mul_right l dlow
  have ll : l≤G/(16*D) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).2
    rw [show l*(16*D)=16*(D*l) by ring]
    omega
  have ll' : l≤296 := by
    have : 1*l≤d*l := Nat.mul_le_mul_right l hd
    omega
  have wmin:=minw hl ll' cap
  have hh (p : Pt) (pp : dom p x) : heightStep D p≤u := by
    by_cases lt : D<5
    · have press : p.h≤D*u := by simpa only [smallD lt,x] using pp.1
      simp only [heightStep,if_pos lt]
      apply Nat.lt_succ_iff.mp
      apply (Nat.div_lt_iff_lt_mul dpos).2
      rw [Nat.succ_mul,Nat.mul_comm u D]
      omega
    · simp only [heightStep,if_neg lt];omega
  have cl (p : Pt) (pp : dom p x) : dom (adjust D p) x := by
    exact ⟨max_le pp.1 (Nat.mul_le_mul dlow (hh p pp)),pp.2.1,pp.2.2.1,
      pp.2.2.2⟩
  have ff (p : Pt) (pp : dom p x) :=
    fit dpos dlow (hh p pp) pp.1 pp.2.1 pp.2.2.1 pp.2.2.2 wmin hl hw live sg hz ve sm cd gas
  have ct:=List.all_eq_true.mp (cost D (le_min two (by decide)) dhigh) i (List.mem_range.mpr hi)
  have yes:=List.all_eq_true.mp ct (l-1) (List.mem_range.mpr (by omega))
  rw [show l-1+1=l by omega] at yes
  obtain ⟨j,hj,hit⟩ := last_ok x cl (fun p pp ↦ (ff p pp).1) 8 _ ins yes
  rcases hit with ⟨sd,dd,uu,kk,aa,ls,ww,vv,zl,zh⟩
  have vv' := (ff x ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩).2
  have eq:=smallD sd
  rw [eq] at dd uu zh
  have ueq : u=field rows j 1 := Nat.eq_of_mul_eq_mul_left hd uu
  have mb : m≤maxM G d (d*u) k l := by unfold maxM;omega
  exact Or.inr ⟨j,hj,dd,ueq,kk,aa,ls,ww.trans wmin,vv'.trans vv,zl.trans_le hz,mb.trans_eq zh.symm⟩
private theorem part16 : partition boxes16 54 neg16 66 54 ⟨1,1,1,1⟩=true := by decide +kernel
private theorem cost16_1 : checkCost 2980 1 neg16 66 rows16 25=true := by decide +kernel
private theorem cost16_2 : checkCost 2980 2 neg16 66 rows16 25=true := by decide +kernel
private theorem cost16_3 : checkCost 2980 3 neg16 66 rows16 25=true := by decide +kernel
private theorem cost16_4 : checkCost 2980 4 neg16 66 rows16 25=true := by decide +kernel
private theorem cost16_5 : checkCost 2980 5 neg16 66 rows16 25=true := by decide +kernel
private theorem cost16 (D : ℕ) (hl : 0<D) (hh : D≤5) : checkCost 2980 D neg16 66 rows16 25=true := by
  interval_cases D
  · exact cost16_1
  · exact cost16_2
  · exact cost16_3
  · exact cost16_4
  · exact cost16_5
private theorem part20 : partition boxes20 58 neg20 72 58 ⟨1,1,1,1⟩=true := by decide +kernel
private theorem cost20_1 : checkCost 3544 1 neg20 72 rows20 73=true := by decide +kernel
private theorem cost20_2 : checkCost 3544 2 neg20 72 rows20 73=true := by decide +kernel
private theorem cost20_3 : checkCost 3544 3 neg20 72 rows20 73=true := by decide +kernel
private theorem cost20_4 : checkCost 3544 4 neg20 72 rows20 73=true := by decide +kernel
private theorem cost20_5 : checkCost 3544 5 neg20 72 rows20 73=true := by decide +kernel
private theorem cost20 (D : ℕ) (hl : 0<D) (hh : D≤5) : checkCost 3544 D neg20 72 rows20 73=true := by
  interval_cases D
  · exact cost20_1
  · exact cost20_2
  · exact cost20_3
  · exact cost20_4
  · exact cost20_5
private theorem partSingle : partition boxesSingle 48 negSingle 58 48 ⟨1,1,1,1⟩=true := by decide +kernel
private theorem costSingle_1 : checkCost 4730 1 negSingle 58 rowsSingle 0=true := by decide +kernel
private theorem costSingle (D : ℕ) (h : D=1) : checkCost 4730 D negSingle 58 rowsSingle 0=true := by subst D; exact costSingle_1
private theorem partMulti : partition boxesMulti 50 negMulti 63 50 ⟨1,1,1,1⟩=true := by decide +kernel
private theorem costMulti_2 : checkCost 3016 2 negMulti 63 rowsMulti 23=true := by decide +kernel
private theorem costMulti_3 : checkCost 3016 3 negMulti 63 rowsMulti 23=true := by decide +kernel
private theorem costMulti_4 : checkCost 3016 4 negMulti 63 rowsMulti 23=true := by decide +kernel
private theorem costMulti_5 : checkCost 3016 5 negMulti 63 rowsMulti 23=true := by decide +kernel
private theorem costMulti (D : ℕ) (hl : 2≤D) (hh : D≤5) : checkCost 3016 D negMulti 63 rowsMulti 23=true := by
  interval_cases D
  · exact costMulti_2
  · exact costMulti_3
  · exact costMulti_4
  · exact costMulti_5

def target : Option Bool → ℕ | none => 3016 | some false => 2980 | some true => 3544
def countRows : Option Bool → ℕ | none => 23 | some false => 25 | some true => 73
def boxes : Option Bool → ℕ | none => boxesMulti | some false => boxes16 | some true => boxes20
def countBoxes : Option Bool → ℕ | none => 50 | some false => 54 | some true => 58
def rows : Option Bool → ℕ | none => rowsMulti | some false => rows16 | some true => rows20
def power : Option Bool → ℕ | some true => 20 | _ => 16

theorem geometry (high : Option Bool) (d u k a m o w l s : ℕ)
    (hd : 0<d) (multi : high=none → 2≤d) (hu : 0<u) (hk : 0<k) (ha : 0<a) (hz : start k a≤m)
    (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l) (live : 0<Fintype.card (layer w l s))
    (sg : signer d u k a w l s o≤10000000) (ve : verifier d u k m w l s≤450)
    (sm : size d (d*u) k m l<target high) (cd : 40*size d (d*u) k m l≤189168)
    (gas : affine (size d (d*u) k m l) (verifier d u k m w l s) m a≤189168) :
    covers (boxes high) (countBoxes high) ⟨d*u,k,a,1⟩ ∨
    ∃ i<countRows high, covered (rows high) i d u k a m w l s := by
  rcases high with _|high
  · exact useMultiTables (by decide) partMulti costMulti d u k a m o w l s hd (multi rfl) hu hk ha hz hl hw cap live sg ve sm cd gas
  · cases high
    · exact useTables (by decide) part16 cost16 d u k a m o w l s hd hu hk ha hz hl hw cap live sg ve sm cd gas
    · exact useTables (by decide) part20 cost20 d u k a m o w l s hd hu hk ha hz hl hw cap live sg ve sm cd gas

theorem geometrySingle (u k a m o w l s : ℕ)
    (hu : 0<u) (hk : 0<k) (ha : 0<a) (hz : start k a≤m)
    (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l) (live : 0<Fintype.card (layer w l s))
    (sg : signer 1 u k a w l s o≤10000000) (ve : verifier 1 u k m w l s≤450)
    (sm : size 1 (1*u) k m l<4730) (cd : 40*size 1 (1*u) k m l≤189168)
    (gas : affine (size 1 (1*u) k m l) (verifier 1 u k m w l s) m a≤189168) :
    covers boxesSingle 48 ⟨1*u,k,a,1⟩ := by
  rcases useSingleTables (by decide) partSingle costSingle 1 u k a m o w l s
      (by decide) rfl hu hk ha hz hl hw cap live sg ve sm cd gas with h|⟨_,hi,_⟩
  · exact h
  · omega
end HeadContour
end
section
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
open Finset
namespace PorsLower
theorem scale_mul {S a b A B C D : ℕ} (hS : 0<S)
    (ha : a*A ≤ S*B) (hb : b*C ≤ S*D) :
    (a*b/S)*(A*C) ≤ S*(B*D) := by
  refine Nat.le_of_mul_le_mul_left ?_ hS
  calc
    S*((a*b/S)*(A*C)) = (a*b/S*S)*(A*C) := by ac_rfl
    _ ≤ (a*b)*(A*C) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
    _ = (a*A)*(b*C) := by ac_rfl
    _ ≤ (S*B)*(S*D) := Nat.mul_le_mul ha hb
    _ = S*(S*(B*D)) := by ac_rfl
def exponent : List Bool → ℕ
  | [] => 0
  | b :: bs => exponent bs + exponent bs + (if b then 1 else 0)
def powLower (S a : ℕ) : List Bool → ℕ
  | [] => S
  | b :: bs =>
    let x := powLower S a bs
    let y := x*x/S
    if b then y*a/S else y
theorem pow_lower {S H num a : ℕ} (hS : 0<S) (ha : a*H ≤ S*num) (bs : List Bool) :
    powLower S a bs * H^(exponent bs) ≤ S*num^(exponent bs) := by
  induction bs with
  | nil => simp [powLower,exponent]
  | cons b bs ih =>
    have pair := scale_mul hS ih ih
    cases b with
    | false => simpa [powLower,exponent,pow_add] using pair
    | true => simpa [powLower,exponent,pow_add] using scale_mul hS pair ha
def weight (q H r : ℕ) := q.choose r * (H-1)^(q-r)
theorem weight_step {q H r : ℕ} (hr : r<q) :
    weight q H (r+1) * ((H-1)*(r+1)) = weight q H r * (q-r) := by
  have e : q-r = (q-(r+1))+1 := by omega
  calc
    _ = (q.choose (r+1)*(r+1))*((H-1)^(q-(r+1))*(H-1)) := by unfold weight; ac_rfl
    _ = (q.choose r*(q-r))*((H-1)^(q-r)) := by rw [Nat.choose_succ_right_eq, ← pow_succ, ← e]
    _ = _ := by unfold weight; ac_rfl
def lowerMass (b q H : ℕ) : ℕ → ℕ
  | 0 => b
  | r+1 => lowerMass b q H r*(q-r)/((H-1)*(r+1))
theorem mass_lower {b S q H : ℕ} (hH : 1<H)
    (h0 : b*H^q ≤ S*(H-1)^q) {r : ℕ} (hr : r≤q) :
    lowerMass b q H r * H^q ≤ S * weight q H r := by
  induction r with
  | zero => simpa [lowerMass,weight] using h0
  | succ r ih =>
    have hr' : r<q := by omega
    have last := ih hr'.le
    let den := (H-1)*(r+1)
    have hden : 0<den := Nat.mul_pos (by omega) (by omega)
    refine Nat.le_of_mul_le_mul_left ?_ hden
    calc
      den*(lowerMass b q H (r+1)*H^q)
          = (lowerMass b q H r*(q-r)/den*den)*H^q := by
            change den*((lowerMass b q H r*(q-r)/den)*H^q)=_
            ac_rfl
      _ ≤ (lowerMass b q H r*(q-r))*H^q := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
      _ = (lowerMass b q H r*H^q)*(q-r) := by ac_rfl
      _ ≤ (S*weight q H r)*(q-r) := Nat.mul_le_mul_right _ last
      _ = den*(S*weight q H (r+1)) := by
        dsimp [den]
        calc
          _ = S*(weight q H r*(q-r)) := by ac_rfl
          _ = _ := by rw [← weight_step hr']; ac_rfl
theorem clipped_sum_lower {b S q H : ℕ} (hH : 1<H) (h0 : b*H^q ≤ S*(H-1)^q)
    (k t m : ℕ) (hm : m≤q+1) :
    (∑ r ∈ range m, lowerMass b q H r*(min (r*k) t).choose k)*H^q ≤
      S * (∑ r ∈ range (q+1), weight q H r*(min (r*k) t).choose k) := by
  let f := fun r ↦ weight q H r*(min (r*k) t).choose k
  have hprefix : (∑ r ∈ range m, f r) ≤ ∑ r ∈ range (q+1), f r := by
    have e : m+(q+1-m)=q+1 := by omega
    have split := sum_range_add f m (q+1-m)
    rw [e] at split
    omega
  calc
    _ = ∑ r ∈ range m, (lowerMass b q H r*H^q)*(min (r*k) t).choose k := by
      rw [sum_mul]
      apply sum_congr rfl
      intro r _
      ac_rfl
    _ ≤ ∑ r ∈ range m, S*f r := by
      apply sum_le_sum
      intro r hr
      have h := mem_range.mp hr
      dsimp [f]
      rw [← Nat.mul_assoc]
      apply Nat.mul_le_mul_right
      apply mass_lower hH h0
      omega
    _ = S*(∑ r ∈ range m, f r) := by rw [mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left S hprefix
theorem result (S H a k t m : ℕ) (bits : List Bool) (hS : 0<S) (hH : 1<H)
    (ha : a*H ≤ S*(H-1)) (hm : m≤exponent bits+1)
    (hcert : S*t.choose k < 2^128 *
      ∑ r ∈ range m, lowerMass (powLower S a bits) (exponent bits) H r *
        (min (r*k) t).choose k) :
    H^(exponent bits)*t.choose k <
      2^128 * ∑ r ∈ range (exponent bits+1), weight (exponent bits) H r *
        (min (r*k) t).choose k := by
  let q := exponent bits
  let head := ∑ r ∈ range m, lowerMass (powLower S a bits) q H r *
    (min (r*k) t).choose k
  let whole := ∑ r ∈ range (q+1), weight q H r * (min (r*k) t).choose k
  have hh : head*H^q ≤ S*whole :=
    clipped_sum_lower hH (pow_lower hS ha bits) k t m hm
  have h : S*(H^q*t.choose k) < S*(2^128*whole) := calc
    _ = (S*t.choose k)*H^q := by ac_rfl
    _ < (2^128*head)*H^q := Nat.mul_lt_mul_of_pos_right hcert (by positivity)
    _ = 2^128*(head*H^q) := by ac_rfl
    _ ≤ 2^128*(S*whole) := Nat.mul_le_mul_left _ hh
    _ = _ := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_left h
end PorsLower
open Finset
namespace PorsMonotone
def mass (q r : ℕ) (p : ℚ) :=
  (q.choose r : ℚ) * p^r * (1-p)^(q-r)
def average (q : ℕ) (p : ℚ) (f : ℕ → ℚ) :=
  ∑ r ∈ range (q+1), mass q r p * f r
theorem succ_mass (q r : ℕ) (p : ℚ) (hr : r≤q) :
    mass (q+1) (r+1) p = (1-p)*mass q (r+1) p + p*mass q r p := by
  rcases hr.eq_or_lt with e|lt
  · subst r
    simp [mass,pow_succ]
    ring
  · have e : q-r=(q-(r+1))+1 := by omega
    unfold mass
    rw [Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ]
    rw [e,pow_succ (1-p),pow_succ p]
    ring
theorem avg_step (q : ℕ) (p : ℚ) (f : ℕ → ℚ) :
    average (q+1) p f = (1-p)*average q p f + p*average q p (fun r ↦ f (r+1)) := by
  have shift : (∑ i ∈ range (q+1), mass q (i+1) p*f (i+1)) + mass q 0 p*f 0 =
      average q p f := by
    rw [sum_range_succ]
    simp only [mass, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self q), Nat.cast_zero, zero_mul,add_zero]
    exact (sum_range_succ' (fun r ↦ mass q r p*f r) q).symm
  have zer : mass (q+1) 0 p = (1-p)*mass q 0 p := by
    simp [mass,pow_succ,mul_comm]
  unfold average
  rw [sum_range_succ',zer]
  calc
    _ = (∑ i ∈ range (q+1), ((1-p)*(mass q (i+1) p*f (i+1)) +
      p*(mass q i p*f (i+1)))) + ((1-p)*mass q 0 p)*f 0 := by
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [succ_mass q i p (by have := mem_range.mp hi; omega)]
      ring
    _ = _ := by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
      change _ = (1-p)*average q p f + _
      rw [←shift]
      ring
theorem pointwise {p : ℚ} (hp : 0≤p) (hp' : p≤1)
    (q : ℕ) {f g : ℕ→ℚ} (hh : ∀ r, f r≤g r) :
    average q p f≤average q p g := by
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left (hh i)
  unfold mass
  have : 0≤1-p := by linarith
  positivity
theorem monotone_probability {p v : ℚ} (hp : 0≤p) (hpv : p≤v) (hv : v≤1)
    (q : ℕ) (f : ℕ→ℚ) (hf : Monotone f) :
    average q p f ≤ average q v f := by
  induction q generalizing f with
  | zero => simp [average,mass]
  | succ q ih =>
    rw [avg_step,avg_step]
    have hi := ih f hf
    have hj := ih (fun r ↦ f (r+1)) (hf.comp (fun _ _ h ↦ Nat.succ_le_succ h))
    have hk := pointwise (hp.trans hpv) hv q (fun r ↦ hf (Nat.le_succ r))
    have hp' : 0≤1-p := by linarith
    have h1 := mul_le_mul_of_nonneg_left hi hp'
    have h2 := mul_le_mul_of_nonneg_left hj hp
    have h3 := mul_nonneg (sub_nonneg.mpr hpv) (sub_nonneg.mpr hk)
    nlinarith
theorem scaled_clipped (q H k t : ℕ) (hH : 1≤H) :
    (H:ℚ)^q * average q (1/H) (fun r ↦ ((min (r*k) t).choose k : ℚ)) =
    ((∑ r ∈ range (q+1), q.choose r*(H-1)^(q-r)*(min (r*k) t).choose k : ℕ) : ℚ) := by
  have h0 : (H:ℚ) ≠ 0 := by exact_mod_cast (by omega : H≠0)
  have hfrac : 1-(1:ℚ)/H = ((H-1:ℕ):ℚ)/H := by
    rw [Nat.cast_sub hH,Nat.cast_one]
    field_simp
  unfold average
  rw [mul_sum,Nat.cast_sum]
  apply sum_congr rfl
  intro r hr
  have e : r+(q-r)=q := by have := mem_range.mp hr; omega
  have he : (H:ℚ)^q = (H:ℚ)^r*(H:ℚ)^(q-r) := by rw [←pow_add,e]
  simp only [mass,hfrac,he,div_pow,one_pow,Nat.cast_mul,Nat.cast_pow]
  field_simp
end PorsMonotone
open Finset PorsMonotone
namespace PorsTail
theorem quadratic (q : ℕ) (p A B C : ℚ) :
    average q p (fun r ↦ A*(r:ℚ)^2+B*r+C) =
      A*((q*p)^2+q*p*(1-p))+B*(q*p)+C := by
  induction q generalizing B C with
  | zero => simp [average,mass]
  | succ q ih =>
    rw [avg_step]
    have e : (fun r : ℕ ↦ A*((r+1:ℕ):ℚ)^2+B*(r+1:ℕ)+C) =
        (fun r : ℕ ↦ A*(r:ℚ)^2+(B+2*A)*r+(C+B+A)) := by
      funext r
      push_cast
      ring
    rw [e,ih,ih]
    push_cast
    ring
theorem tail_lower (q u : ℕ) (p : ℚ) (hp : 0≤p) (hp' : p≤1)
    (hu : (4:ℚ)≤u) (hmean : (q:ℚ)*p=2*u) :
    (1/8:ℚ) ≤ average q p (fun r ↦ if u≤r then 1 else 0) := by
  let A : ℚ := -1/(u:ℚ)^2
  let B : ℚ := 4/u
  let C : ℚ := -3
  have hu' : (0:ℚ)<u := by linarith
  have hu0 := ne_of_gt hu'
  have hh := pointwise hp hp' q (f:=fun r ↦ A*(r:ℚ)^2+B*r+C)
    (g:=fun r ↦ if u≤r then 1 else 0) (by
      intro r
      dsimp [A,B,C]
      split_ifs with hr
      · field_simp
        nlinarith [sq_nonneg ((r:ℚ)-2*u)]
      · have hru : (r:ℚ)≤u := by exact_mod_cast (by omega : r≤u)
        field_simp
        nlinarith [mul_nonneg (sub_nonneg.mpr hru) (show 0≤3*(u:ℚ)-r by linarith)])
  apply le_trans _ hh
  rw [quadratic,hmean]
  dsimp [A,B,C]
  field_simp
  nlinarith [mul_nonneg hp hu'.le, mul_nonneg (show (0:ℚ)≤u-4 by linarith) hu'.le]
end PorsTail
open Finset PorsLower PorsMonotone
namespace PorsCut
abbrev scale : ℕ := 2^160
def bits : ℕ → List Bool
  | 0 => [true]
  | n+1 => false :: bits n
theorem exp_bits (n : ℕ) : exponent (bits n)=2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp [bits,exponent,ih,pow_succ]
    omega
def fast (n k : ℕ) := n.descFactorial k / k.factorial
theorem fast_eq (n k : ℕ) : fast n k=n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial ..).symm
def prefixLower (b q H k t : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => prefixLower b q H k t m + lowerMass b q H m * fast (min (m*k) t) k
theorem prefix_eq (b q H k t m : ℕ) :
    prefixLower b q H k t m = ∑ r ∈ range m, lowerMass b q H r * (min (r*k) t).choose k := by
  induction m with
  | zero => simp [prefixLower]
  | succ m ih => rw [prefixLower,ih,sum_range_succ,fast_eq]
def valid (p h k a m : ℕ) : Bool :=
  let H := 2^h
  let t := k*2^a
  let b := powLower scale (scale*(H-1)/H) (bits p)
  decide (1<H ∧ m≤2^p+1 ∧ scale*fast t k < 2^128*prefixLower b (2^p) H k t m)
def risk (p h k a : ℕ) : ℚ :=
  let t := k*2^a
  average (2^p) (1/(2:ℚ)^h) (fun r ↦ ((min (r*k) t).choose k : ℚ)) / t.choose k
theorem exact_bad (p h k a m : ℕ) (hv : valid p h k a m=true) :
    (1/(2:ℚ)^128)<risk p h k a := by
  simp only [valid,decide_eq_true_iff] at hv
  obtain ⟨hH,hm,cert⟩ := hv
  let H := 2^h
  let t := k*2^a
  let q := 2^p
  let f := fun r : ℕ ↦ ((min (r*k) t).choose k : ℚ)
  have hi := PorsLower.result scale H (scale*(H-1)/H) k t m (bits p)
    (by decide) hH (Nat.div_mul_le_self ..) (by simpa [exp_bits] using hm)
    (by simpa only [exp_bits,fast_eq,prefix_eq,H,t] using cert)
  rw [exp_bits] at hi
  have hmQ := scaled_clipped q H k t (by omega)
  have hcoef : (0:ℚ)<t.choose k := by
    dsimp [t]
    exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_right k (by positivity))
  have hHq : (0:ℚ)<(H:ℚ)^q := by
    have : (0:ℚ)<H := by exact_mod_cast (by omega : 0<H)
    positivity
  have hcast : (H:ℚ)^q*(t.choose k:ℚ) <
      (2:ℚ)^128*((∑ r ∈ range (q+1), weight q H r*(min (r*k) t).choose k : ℕ):ℚ) := by
    exact_mod_cast hi
  unfold weight at hcast
  rw [←hmQ] at hcast
  change _ < (2:ℚ)^128*((H:ℚ)^q*average q (1/H) f) at hcast
  have h' : (t.choose k:ℚ) < (2:ℚ)^128*average q (1/H) f :=
    lt_of_mul_lt_mul_left (by simpa [mul_left_comm,mul_comm,mul_assoc] using hcast) hHq.le
  have goal : 1/(2:ℚ)^128 < average q (1/H) f / t.choose k := by
    rw [div_lt_div_iff₀ (by positivity) hcoef]
    linarith
  simpa only [risk,q,H,t,f,Nat.cast_pow,Nat.cast_ofNat] using goal
theorem avg_scale (q : ℕ) (p c : ℚ) (f : ℕ→ℚ) :
    average q p (fun x ↦ c*f x) = c*average q p f := by
  unfold average
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  ring
theorem at_tail (p h k a r : ℕ) (ht : (1/8:ℚ) ≤
      average (2^p) (1/(2:ℚ)^h) (fun j ↦ if r≤j then 1 else 0))
    (he : 8*fast (k*2^a) k < 2^128*fast (min (r*k) (k*2^a)) k) :
    (1/(2:ℚ)^128) < risk p h k a := by
  let t := k*2^a
  let prob := 1/(2:ℚ)^h
  let c : ℚ := (min (r*k) t).choose k
  let ind := fun j : ℕ ↦ if r≤j then (1:ℚ) else 0
  let f := fun j : ℕ ↦ ((min (j*k) t).choose k : ℚ)
  have hpos : (0:ℚ)<t.choose k := by
    dsimp [t];exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_right k (by positivity))
  have hp : 0≤prob := by dsimp [prob];positivity
  have hp' : prob≤1 := by
    exact (one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num) : (1:ℚ)≤2^h)).trans_eq (by norm_num)
  have hw := pointwise hp hp' (2^p) (f:=fun j ↦ c*ind j) (g:=f) (by
    intro j
    by_cases hj : r≤j
    · simp only [ind,ite_eq_left hj,mul_one]
      dsimp [c,f]
      exact_mod_cast Nat.choose_le_choose k (min_le_min_right t (Nat.mul_le_mul_right k hj))
    · simp only [ind,ite_eq_right hj,mul_zero];dsimp [f];positivity)
  rw [avg_scale] at hw
  have h1 : c*(1/8)≤average (2^p) prob f :=
    (mul_le_mul_of_nonneg_left ht (by dsimp [c];positivity)).trans hw
  simp only [fast_eq] at he
  have heQ : (8:ℚ)*(t.choose k:ℚ)<2^128*c := by dsimp [t,c];exact_mod_cast he
  change _ < average (2^p) prob f / (t.choose k:ℚ)
  rw [div_lt_div_iff₀ (by positivity) hpos]
  linarith
end PorsCut
namespace PorsOrder
theorem choose_cross (n d N D j : ℕ)
    (hs : ∀ i < j, (N-i)*(d-i) ≤ (n-i)*(D-i)) :
    N.choose j * d.choose j ≤ n.choose j * D.choose j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have prev := ih (fun i hi ↦ hs i (by omega))
    have prod := Nat.mul_le_mul prev (hs j (by omega))
    apply Nat.le_of_mul_le_mul_right (c := (j+1)*(j+1)) _ (by positivity)
    calc
      (N.choose (j+1)*d.choose (j+1))*((j+1)*(j+1))
          = (N.choose (j+1)*(j+1))*(d.choose (j+1)*(j+1)) := by ring
      _ = (N.choose j*d.choose j)*((N-j)*(d-j)) := by
        rw [Nat.choose_succ_right_eq, Nat.choose_succ_right_eq]; ring
      _ ≤ (n.choose j*D.choose j)*((n-j)*(D-j)) := prod
      _ = (n.choose (j+1)*(j+1))*(D.choose (j+1)*(j+1)) := by
        rw [Nat.choose_succ_right_eq, Nat.choose_succ_right_eq]; ring
      _ = (n.choose (j+1)*D.choose (j+1))*((j+1)*(j+1)) := by ring
theorem paired (r A k i : ℕ) (hr : 1 ≤ r) (hA : r ≤ A) (hi : i < k) :
    (r*(k+1)-1-i)*(A*k-i) ≤ (r*k-i)*(A*(k+1)-1-i) := by
  have x : k ≤ r*k := by simpa using Nat.mul_le_mul_right k hr
  have y : r*k ≤ A*k := Nat.mul_le_mul_right k hA
  have x' : i+1 ≤ r*(k+1) := by rw [Nat.mul_add]; omega
  have y' : i+1 ≤ A*(k+1) := x'.trans (Nat.mul_le_mul_right _ hA)
  zify [show i≤r*k by omega, show i≤A*k by omega, show 1≤r*(k+1) by omega,
    show i≤r*(k+1)-1 by omega, show 1≤A*(k+1) by omega, show i≤A*(k+1)-1 by omega] at *
  nlinarith [mul_nonneg (show (0:ℤ) ≤ (A:ℤ)-r by omega) (show (0:ℤ) ≤ (k:ℤ)-i by omega)]
theorem choose_start (n j : ℕ) (hn : 0 < n) :
    n.choose (j+1)*(j+1) = n*((n-1).choose j) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  simp only [Nat.succ_sub_one]
  exact (Nat.add_one_mul_choose_eq n j).symm
theorem more_leaves (r A k : ℕ) (ha : 0 < A) (hk : 0 < k) :
    ((min r A)*(k+1)).choose (k+1) * (A*k).choose k ≤
      ((min r A)*k).choose k * (A*(k+1)).choose (k+1) := by
  let t := min r A
  change (t*(k+1)).choose (k+1) * (A*k).choose k ≤
    (t*k).choose k * (A*(k+1)).choose (k+1)
  by_cases hz : t=0
  · simp [hz,Nat.choose_eq_zero_of_lt hk]
  have ht : 0<t := by omega
  have bound : t≤A := min_le_right ..
  have ratios := choose_cross (t*k) (A*k) (t*(k+1)-1) (A*(k+1)-1) k
    (fun i hi ↦ paired t A k i ht bound hi)
  apply Nat.le_of_mul_le_mul_right (c:=k+1) _ (by omega)
  calc
    (t*(k+1)).choose (k+1) * (A*k).choose k * (k+1)
        = ((t*(k+1)).choose (k+1)*(k+1)) * (A*k).choose k := by ring
    _ = (t*(k+1))*(((t*(k+1)-1).choose k)*(A*k).choose k) := by
      rw [choose_start _ _ (by positivity)]; ring
    _ ≤ (A*(k+1))*(((t*k).choose k)*((A*(k+1)-1).choose k)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ bound) ratios
    _ = (t*k).choose k * ((A*(k+1)).choose (k+1)*(k+1)) := by
      rw [choose_start _ _ (by positivity)]; ring
    _ = (t*k).choose k * (A*(k+1)).choose (k+1)*(k+1) := by ring
def clip (r k A : ℕ) : ℚ :=
  (((min r A)*k).choose k : ℚ) / (A*k).choose k
theorem denom_pos (A k : ℕ) (hA : 0<A) :
    (0:ℚ)< (A*k).choose k := by
  exact_mod_cast Nat.choose_pos (show k ≤ A*k by simpa using Nat.mul_le_mul_right k hA)
theorem count_anti (r k K A : ℕ) (hA : 0<A) (hk : 0<k) (hle : k≤K) :
    clip r K A ≤ clip r k A := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction j with
  | zero => simp
  | succ j ih =>
    apply le_trans _ ih
    unfold clip
    apply (div_le_div_iff₀ (denom_pos A _ hA) (denom_pos A _ hA)).mpr
    exact_mod_cast more_leaves r A (k+j) hA (by omega)
theorem population_anti (r k a b : ℕ) (ha : 0<a) (hab : a≤b) :
    clip r k b ≤ clip r k a := by
  have hb : 0<b := ha.trans_le hab
  unfold clip
  by_cases hr : a≤r
  · rw [min_eq_right hr, div_self (denom_pos a k ha).ne']
    apply (div_le_one (denom_pos b k hb)).mpr
    exact_mod_cast Nat.choose_le_choose k (Nat.mul_le_mul_right k (min_le_right r b))
  · have h1 : r≤a := by omega
    rw [min_eq_left h1, min_eq_left (h1.trans hab)]
    apply div_le_div_of_nonneg_left (by positivity) (denom_pos a k ha)
    exact_mod_cast Nat.choose_le_choose k (Nat.mul_le_mul_right k hab)
theorem clip_mono (k A : ℕ) : Monotone (fun r ↦ clip r k A) := by
  intro r s h
  unfold clip
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.choose_le_choose k (Nat.mul_le_mul_right k (min_le_min_right A h))
end PorsOrder
open Finset PorsMonotone
namespace PorsOrder
def expectation (p h k a : ℕ) : ℚ :=
  let t := k*2^a
  average (2^p) (1/(2:ℚ)^h) (fun r ↦ ((min (r*k) t).choose k : ℚ)) / t.choose k
theorem normalized (p h k a : ℕ) :
    expectation p h k a = average (2^p) (1/(2:ℚ)^h) (fun r ↦ clip r k (2^a)) := by
  unfold expectation average clip
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  rw [Nat.mul_comm k (2^a)]
  have c : min (r*k) (2^a*k) = min r (2^a)*k := by
    by_cases hr : r≤2^a
    · rw [min_eq_left hr, min_eq_left (Nat.mul_le_mul_right k hr)]
    · have hr' : 2^a≤r := by omega
      rw [min_eq_right hr', min_eq_right (Nat.mul_le_mul_right k hr')]
  simp only [c, mul_div_assoc]
theorem risk_antitone (p h H k K a A : ℕ) (hk : 0<k) (hh : h≤H) (hK : k≤K) (hA : a≤A) :
    expectation p H K A ≤ expectation p h k a := by
  rw [normalized, normalized]
  have hp : 0 ≤ 1/(2:ℚ)^H := by positivity
  have hle : (1/(2:ℚ)^H) ≤ 1/(2:ℚ)^h :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hh)
  have hp' : 1/(2:ℚ)^h ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    exact one_le_pow₀ (by norm_num)
  apply le_trans (pointwise hp (hle.trans hp') (2^p) (f:=fun r ↦ clip r K (2^A))
    (g:=fun r ↦ clip r k (2^a)) (fun r ↦ ?_))
  · exact monotone_probability hp hle hp' (2^p) _ (clip_mono k (2^a))
  · exact (count_anti r k K (2^A) (by positivity) hk hK).trans
      (population_anti r k (2^a) (2^A) (by positivity) (Nat.pow_le_pow_right (by decide) hA))
end PorsOrder
open Finset
open Finset PorsLower PorsMonotone
namespace PorsCutWide
abbrev scale : ℕ := 2^768
def bits : ℕ → List Bool
  | 0 => [true]
  | n+1 => false :: bits n
theorem exp_bits (n : ℕ) : exponent (bits n)=2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp [bits,exponent,ih,pow_succ]
    omega
def fast (n k : ℕ) := n.descFactorial k / k.factorial
theorem fast_eq (n k : ℕ) : fast n k=n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial ..).symm
def prefixLower (b q H k t : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => prefixLower b q H k t m + lowerMass b q H m * fast (min (m*k) t) k
theorem prefix_eq (b q H k t m : ℕ) :
    prefixLower b q H k t m = ∑ r ∈ range m, lowerMass b q H r * (min (r*k) t).choose k := by
  induction m with
  | zero => simp [prefixLower]
  | succ m ih => rw [prefixLower,ih,sum_range_succ,fast_eq]
def valid (p h k a m : ℕ) : Bool :=
  let H := 2^h
  let t := k*2^a
  let b := powLower scale (scale*(H-1)/H) (bits p)
  decide (1<H ∧ m≤2^p+1 ∧ scale*fast t k < 2^128*prefixLower b (2^p) H k t m)
def risk (p h k a : ℕ) : ℚ :=
  let t := k*2^a
  average (2^p) (1/(2:ℚ)^h) (fun r ↦ ((min (r*k) t).choose k : ℚ)) / t.choose k
theorem exact_bad (p h k a m : ℕ) (hv : valid p h k a m=true) :
    (1/(2:ℚ)^128)<risk p h k a := by
  simp only [valid,decide_eq_true_iff] at hv
  obtain ⟨hH,hm,cert⟩ := hv
  let H := 2^h
  let t := k*2^a
  let q := 2^p
  let f := fun r : ℕ ↦ ((min (r*k) t).choose k : ℚ)
  have hi := PorsLower.result scale H (scale*(H-1)/H) k t m (bits p)
    (by decide) hH (Nat.div_mul_le_self ..) (by simpa [exp_bits] using hm)
    (by simpa only [exp_bits,fast_eq,prefix_eq,H,t] using cert)
  rw [exp_bits] at hi
  have hmQ := scaled_clipped q H k t (by omega)
  have hcoef : (0:ℚ)<t.choose k := by
    dsimp [t]
    exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_right k (by positivity))
  have hHq : (0:ℚ)<(H:ℚ)^q := by
    have : (0:ℚ)<H := by exact_mod_cast (by omega : 0<H)
    positivity
  have hcast : (H:ℚ)^q*(t.choose k:ℚ) <
      (2:ℚ)^128*((∑ r ∈ range (q+1), weight q H r*(min (r*k) t).choose k : ℕ):ℚ) := by
    exact_mod_cast hi
  unfold weight at hcast
  rw [←hmQ] at hcast
  change _ < (2:ℚ)^128*((H:ℚ)^q*average q (1/H) f) at hcast
  have h' : (t.choose k:ℚ) < (2:ℚ)^128*average q (1/H) f :=
    lt_of_mul_lt_mul_left (by simpa [mul_left_comm,mul_comm,mul_assoc] using hcast) hHq.le
  have goal : 1/(2:ℚ)^128 < average q (1/H) f / t.choose k := by
    rw [div_lt_div_iff₀ (by positivity) hcoef]
    linarith
  simpa only [risk,q,H,t,f,Nat.cast_pow,Nat.cast_ofNat] using goal
theorem avg_scale (q : ℕ) (p c : ℚ) (f : ℕ→ℚ) :
    average q p (fun x ↦ c*f x) = c*average q p f := by
  unfold average
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  ring
theorem at_tail (p h k a r : ℕ) (ht : (1/8:ℚ) ≤
      average (2^p) (1/(2:ℚ)^h) (fun j ↦ if r≤j then 1 else 0))
    (he : 8*fast (k*2^a) k < 2^128*fast (min (r*k) (k*2^a)) k) :
    (1/(2:ℚ)^128) < risk p h k a := by
  let t := k*2^a
  let prob := 1/(2:ℚ)^h
  let c : ℚ := (min (r*k) t).choose k
  let ind := fun j : ℕ ↦ if r≤j then (1:ℚ) else 0
  let f := fun j : ℕ ↦ ((min (j*k) t).choose k : ℚ)
  have hpos : (0:ℚ)<t.choose k := by
    dsimp [t];exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_right k (by positivity))
  have hp : 0≤prob := by dsimp [prob];positivity
  have hp' : prob≤1 := by
    exact (one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num) : (1:ℚ)≤2^h)).trans_eq (by norm_num)
  have hw := pointwise hp hp' (2^p) (f:=fun j ↦ c*ind j) (g:=f) (by
    intro j
    by_cases hj : r≤j
    · simp only [ind,ite_eq_left hj,mul_one]
      dsimp [c,f]
      exact_mod_cast Nat.choose_le_choose k (min_le_min_right t (Nat.mul_le_mul_right k hj))
    · simp only [ind,ite_eq_right hj,mul_zero];dsimp [f];positivity)
  rw [avg_scale] at hw
  have h1 : c*(1/8)≤average (2^p) prob f :=
    (mul_le_mul_of_nonneg_left ht (by dsimp [c];positivity)).trans hw
  simp only [fast_eq] at he
  have heQ : (8:ℚ)*(t.choose k:ℚ)<2^128*c := by dsimp [t,c];exact_mod_cast he
  change _ < average (2^p) prob f / (t.choose k:ℚ)
  rw [div_lt_div_iff₀ (by positivity) hpos]
  linarith
end PorsCutWide

namespace RiskBounds
open HeadContour
private def cut (packed i : ℕ) := packed/(128^i)%128
private def test (p box witness i : ℕ) :=
  let c := cut witness i
  c=0 || PorsCut.valid p (coord box i 0) (coord box i 1) (coord box i 2) c
private theorem sparse {p b w n i : ℕ} (hi : i<n) (hc : cut w i≠0)
    (whole : (List.range n).all (test p b w)=true) :
    1/(2:ℚ)^128<PorsOrder.expectation p (coord b i 0) (coord b i 1) (coord b i 2) := by
  apply PorsCut.exact_bad _ _ _ _ (cut w i)
  have ok := (List.all_eq_true.mp whole) i (List.mem_range.mpr hi)
  simpa [test,hc] using ok
private def cs16 : ℕ := 0x131a244070c1420408101c3870e14284080c183060c183060c183060c18306081000024303060810004101110608104
private theorem checked16 : (List.range 54).all (test 16 boxes16 cs16)=true := by decide +kernel
theorem box16 (i : ℕ) (hi : i<54) :
    1/(2:ℚ)^128<PorsOrder.expectation 16 (coord boxes16 i 0) (coord boxes16 i 1) (coord boxes16 i 2) := by
  by_cases zero : cut cs16 i=0
  · have dense : ∀ j : Fin 54, cut cs16 j=0 → j.val=8 ∨ j.val=15 ∨ j.val=16 := by decide +kernel
    rcases dense ⟨i,hi⟩ zero with eq | eq | eq
    · have x : i=8 := eq
      subst i
      exact PorsCut.at_tail 16 6 12 18 512 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=15 := eq
      subst i
      exact PorsCut.at_tail 16 6 21 14 512 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=16 := eq
      subst i
      exact PorsCut.at_tail 16 11 12 14 16 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
  · exact sparse hi zero checked16
private def cs20 : ℕ := 0x1bb666b94a31c203850a14284081020408102040810203060c183060c183060c1830608102040000000000000c101030410102
private theorem checked20 : (List.range 58).all (test 20 boxes20 cs20)=true := by decide +kernel
theorem box20 (i : ℕ) (hi : i<58) :
    1/(2:ℚ)^128<PorsOrder.expectation 20 (coord boxes20 i 0) (coord boxes20 i 1) (coord boxes20 i 2) := by
  by_cases zero : cut cs20 i=0
  · have dense : ∀ j : Fin 58, cut cs20 j=0 → j.val=8 ∨ j.val=9 ∨ j.val=10 ∨ j.val=11 ∨ j.val=12 ∨ j.val=13 ∨ j.val=14 := by decide +kernel
    rcases dense ⟨i,hi⟩ zero with eq | eq | eq | eq | eq | eq | eq
    · have x : i=8 := eq
      subst i
      exact PorsCut.at_tail 20 8 21 16 2048 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=9 := eq
      subst i
      exact PorsCut.at_tail 20 9 12 17 1024 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=10 := eq
      subst i
      exact PorsCut.at_tail 20 12 11 18 128 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=11 := eq
      subst i
      exact PorsCut.at_tail 20 12 15 14 128 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=12 := eq
      subst i
      exact PorsCut.at_tail 20 13 10 18 64 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=13 := eq
      subst i
      exact PorsCut.at_tail 20 14 20 11 32 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=14 := eq
      subst i
      exact PorsCut.at_tail 20 16 8 18 8 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
  · exact sparse hi zero checked20
private def csSingle : ℕ := 0x6ed99ae528c7080e1428508102040810203060c183060c183060c183060c182040810200000000000e80
private theorem checkedSingle : (List.range 48).all (test 20 boxesSingle csSingle)=true := by decide +kernel
theorem boxSingle (i : ℕ) (hi : i<48) :
    1/(2:ℚ)^128<PorsOrder.expectation 20 (coord boxesSingle i 0) (coord boxesSingle i 1) (coord boxesSingle i 2) := by
  by_cases zero : cut csSingle i=0
  · have dense : ∀ j : Fin 48, cut csSingle j=0 → j.val=0 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 ∨ j.val=5 ∨ j.val=6 ∨ j.val=7 := by decide +kernel
    rcases dense ⟨i,hi⟩ zero with eq | eq | eq | eq | eq | eq | eq
    · have x : i=0 := eq
      subst i
      exact PorsCut.at_tail 20 15 123 4 16 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=2 := eq
      subst i
      exact PorsCut.at_tail 20 8 21 16 2048 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=3 := eq
      subst i
      exact PorsCut.at_tail 20 9 12 17 1024 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=4 := eq
      subst i
      exact PorsCut.at_tail 20 12 11 18 128 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=5 := eq
      subst i
      exact PorsCut.at_tail 20 12 15 14 128 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=6 := eq
      subst i
      exact PorsCut.at_tail 20 13 10 18 64 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=7 := eq
      subst i
      exact PorsCut.at_tail 20 16 8 18 8 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
  · exact sparse hi zero checkedSingle
private def csMulti : ℕ := 0x13121c3050810203870e1c2850a10204060c183060c183060c183060c18304081020000183040c203040c102
private theorem checkedMulti : (List.range 50).all (test 16 boxesMulti csMulti)=true := by decide +kernel
theorem boxMulti (i : ℕ) (hi : i<50) :
    1/(2:ℚ)^128<PorsOrder.expectation 16 (coord boxesMulti i 0) (coord boxesMulti i 1) (coord boxesMulti i 2) := by
  by_cases zero : cut csMulti i=0
  · have dense : ∀ j : Fin 50, cut csMulti j=0 → j.val=10 ∨ j.val=11 := by decide +kernel
    rcases dense ⟨i,hi⟩ zero with eq | eq
    · have x : i=10 := eq
      subst i
      exact PorsCut.at_tail 16 6 12 17 512 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=11 := eq
      subst i
      exact PorsCut.at_tail 16 6 21 14 512 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
  · exact sparse hi zero checkedMulti
end RiskBounds
end
section

namespace PorsOctopus


def join (B cut left right : ℕ) :=
  (left*right+B*(left+right)) % cut

def perfect (B X cut : ℕ) : ℕ → ℕ
  | 0 => X % cut
  | h+1 =>
    let s := perfect B X cut h
    join B cut s s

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

theorem pack_full (B X cut h : ℕ) :
    pack B X cut (full h) = perfect B X cut h := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [full,pack,perfect,ih]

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

theorem full_leaves (h : ℕ) : leaves (full h)=2^h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [full,leaves,ih,pow_succ]; omega

theorem full_height (h : ℕ) : height (full h)=h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [full,height,ih]

def shape16 : Shape :=
  let x := full 13
  let p2 := Shape.fork x x
  let p3 := Shape.fork p2 x
  let p4 := Shape.fork p2 p2
  Shape.fork (Shape.fork p3 p2) p4

end PorsCdf

open Finset


open PorsOctopus PorsCdf PorsCapacity PorsRadix

namespace PorsBaseAux
private theorem filter_mono {I : Type} (p q : I→Bool) (xs : List I)
    (h : ∀ z, p z=true → q z=true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    cases hp : p z <;> cases hq : q z <;>
      simp [List.filter_cons,hp,hq] <;> first | omega | have := h z hp; simp [hq] at this

theorem counts_mono (T : Shape) (k : ℕ) {i j : ℕ} (h : i≤j) :
    count T k i≤count T k j := by
  apply filter_mono
  intro z hz
  simpa [decide_eq_true_iff] using
    (show z.1=k ∧ z.2 ≤ j from by
      have p := of_decide_eq_true hz
      exact ⟨p.1,p.2.trans h⟩)

def binom (t k : ℕ) := t.descFactorial k / k.factorial
def th (l : ℕ) := 30+6*((28+16*l+31)/32)
def gas (d u w l s : ℕ) :=
  42*(d*(2^u*(l*w+2)-1+attempts w l s))+(th l-42)*(d*2^u)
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

def accepts (T : Shape) (d u k a w l s m : ℕ) :=
  0<count T k m ∧
  100*(gas d u w l s+42*(3*(k*2^a)-1)+96*cost T k a m) <
    111*(gas d u w l s+42*(k-1)*(3*2^a-1)+th (k-1)+96*2^a)

def choice (T : Shape) (d u k a w l s m : ℕ) :=
  let b := (k-1)*a-22
  b≤m ∧ m≤b+19 ∧ 0<count T k b ∧
    (accepts T d u k a w l s m ∨ m=b+19) ∧
    ∀ j, b≤j → j<m → ¬accepts T d u k a w l s j

theorem pos {T : Shape} {d u k a w l s m : ℕ} (ch : choice T d u k a w l s m) :
    0<cost T k a m := by
  let c := count T k m
  let n := binom (k*2^a) k
  have live : 0<c := lt_of_lt_of_le ch.2.2.1 (counts_mono _ _ ch.1)
  have npos : 0<n := by
    rw [show n=(k*2^a).choose k by rw [Nat.choose_eq_descFactorial_div_factorial];rfl]
    exact Nat.choose_pos (Nat.le_mul_of_pos_right _ (by positivity))
  change 0<(n+c-1)/c
  rw [show n+c-1=n-1+c by omega,Nat.add_div_right _ live]
  exact Nat.zero_lt_succ _


theorem canonical_pos {d u k a w l s m : ℕ}
    (ch : choice (tree k a) d u k a w l s m) : 0<cost (tree k a) k a m :=
  pos ch
end PorsModel


end
section

open PorsOctopus PorsCdf PorsCapacity PorsBaseAux PorsModel

namespace PorsCdfBounds

/-- Earlier cutoffs have fewer acceptable subsets and require at least as
    many expected trials, with the source convention of rounding upward. -/
theorem earlier {k a m j : ℕ} (le : m ≤ j)
    (live : 0 < count (tree k a) k m) :
    cost (tree k a) k a j ≤ cost (tree k a) k a m := by
  let n := binom (k*2^a) k
  have pos : 0 < n := by
    rw [show n=(k*2^a).choose k by rw [Nat.choose_eq_descFactorial_div_factorial];rfl]
    exact Nat.choose_pos (Nat.le_mul_of_pos_right _ (by positivity))
  have form (v : ℕ) (hv : 0 < v) : (n+v-1)/v=(n-1)/v+1 := by
    rw [show n+v-1=n-1+v by omega,Nat.add_div_right _ hv]
  have mono := counts_mono (tree k a) k le
  unfold cost
  rw [form _ (live.trans_le mono),form _ live]
  exact Nat.add_le_add_right (Nat.div_le_div_left mono live) 1

private theorem evaluated (k a j c L : ℕ) (h : count (tree k a) k j=c)
    (v : (binom (k*2^a) k+c-1)/c=L) : cost (tree k a) k a j=L := by
  unfold cost
  rw [h]
  exact v

/-- A right-hand digit window and its cumulative starting count suffice to
    recover every cumulative count in the window. -/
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


private def g9_17 : Shape := (Shape.fork (Shape.fork (Shape.fork (full 18) (full 17)) (full 18)) (full 19))
private def window_g9_17 : ℕ := 0xc93637200000000000000000000000000000000000000000ec3038800000000000000000000000000000000000000001137ceba000000000000000000000000000000000000000013f60d44000000000000000000000000000000000000000017008d3400000000000000000000000000000000000000001a5aa2f200000000000000000000000000000000000000001e059e0c0000000000000000000000000000

private theorem raw_g9_17 :
    let b : ℕ := 2^191
    let x := b^190
    let z := pack b x (x^(9+1)) g9_17 / x^9
    (z % b^(114+1) % (b-1), z / b^(114+1) % b^(121-114)) =
      (3364940236800263238778741881208277261484032,window_g9_17) := by
  dsimp only
  simp only [g9_17,pack,pack_full]
  decide +kernel

private theorem counts_g9_17 (m : ℕ) (lower : 114≤m) (upper : m≤121) :
    count (tree 9 17) 9 m = (3364940236800263238778741881208277261484032 + window_g9_17 % (2^191)^(m-114)) % (2^191-1) := by
  have shape : tree 9 17 = g9_17 := rfl
  rw [shape,←correct g9_17 9 m 190 (2^191) (by simp [g9_17,height,full_height])
    (by omega) (by simp [g9_17,leaves,full_leaves]),readCount,
    project _ _ 114 121 m (by decide) lower upper]
  have vals := Prod.mk.inj raw_g9_17
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^191)^(m-114)) % (2^191-1)) vals.1 vals.2

private theorem cost_9_17_114 : cost (tree 9 17) 9 17 114 = 3622583 :=
  evaluated 9 17 114 3364940236800263238778741881208277261484032 3622583
    ((counts_g9_17 114 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_9_17_115 : cost (tree 9 17) 9 17 115 = 2038349 :=
  evaluated 9 17 115 5980220306918571649620626083202896211607552 2038349
    ((counts_g9_17 115 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_9_17_116 : cost (tree 9 17) 9 17 116 = 1153053 :=
  evaluated 9 17 116 10571743184358187242267869328920067094740992 1153053
    ((counts_g9_17 116 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_9_17_117 : cost (tree 9 17) 9 17 117 = 655829 :=
  evaluated 9 17 117 18586824254667499201553732564678306603073536 655829
    ((counts_g9_17 117 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_9_17_118 : cost (tree 9 17) 9 17 118 = 375097 :=
  evaluated 9 17 118 32497708478716516262133498433013263338962944 375097
    ((counts_g9_17 118 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_9_17_119 : cost (tree 9 17) 9 17 119 = 215764 :=
  evaluated 9 17 119 56496095322795287280227082207069863239876608 215764
    ((counts_g9_17 119 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_9_17_120 : cost (tree 9 17) 9 17 120 = 124837 :=
  evaluated 9 17 120 97645911592574057485419684864776541193764864 124837
    ((counts_g9_17 120 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_9_17_121 : cost (tree 9 17) 9 17 121 = 72663 :=
  evaluated 9 17 121 167757983567737289071363364269474855298138112 72663
    ((counts_g9_17 121 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private def g10_16 : Shape := (Shape.fork (Shape.fork (full 18) (full 17)) (full 18))
private def window_g10_16 : ℕ := 0x20be6cc40000000000000000000000000000000000000000000133e917480000000000000000000000000000000000000000000b3d931f0000000000000000000000000000000

private theorem raw_g10_16 :
    let b : ℕ := 2^204
    let x := b^201
    let z := pack b x (x^(10+1)) g10_16 / x^10
    (z % b^(122+1) % (b-1), z / b^(122+1) % b^(125-122)) =
      (5453124361475206400421020086208498295556210688,window_g10_16) := by
  dsimp only
  simp only [g10_16,pack,pack_full]
  decide +kernel

private theorem counts_g10_16 (m : ℕ) (lower : 122≤m) (upper : m≤125) :
    count (tree 10 16) 10 m = (5453124361475206400421020086208498295556210688 + window_g10_16 % (2^204)^(m-122)) % (2^204-1) := by
  have shape : tree 10 16 = g10_16 := rfl
  rw [shape,←correct g10_16 10 m 201 (2^204) (by simp [g10_16,height,full_height])
    (by omega) (by simp [g10_16,leaves,full_leaves]),readCount,
    project _ _ 122 125 m (by decide) lower upper]
  have vals := Prod.mk.inj raw_g10_16
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^204)^(m-122)) % (2^204-1)) vals.1 vals.2

private theorem cost_10_16_122 : cost (tree 10 16) 10 16 122 = 738518 :=
  evaluated 10 16 122 5453124361475206400421020086208498295556210688 738518
    ((counts_g10_16 122 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_10_16_123 : cost (tree 10 16) 10 16 123 = 425537 :=
  evaluated 10 16 123 9463878110910078030642750245474063216734568448 425537
    ((counts_g10_16 123 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_10_16_124 : cost (tree 10 16) 10 16 124 = 246608 :=
  evaluated 10 16 124 16330511971679934350661481630451279580201156608 246608
    ((counts_g10_16 124 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_10_16_125 : cost (tree 10 16) 10 16 125 = 143759 :=
  evaluated 10 16 125 28013907038949198712094548178195523098776633344 143759
    ((counts_g10_16 125 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private def g7_17 : Shape := (Shape.fork (full 19) (Shape.fork (full 18) (full 17)))
private def window_g7_17 : ℕ := 0xb1571000000000000000000000000000000017b98000000000000000000000

private theorem raw_g7_17 :
    let b : ℕ := 2^146
    let x := b^141
    let z := pack b x (x^(7+1)) g7_17 / x^7
    (z % b^(80+1) % (b-1), z / b^(80+1) % b^(82-80)) =
      (2107048904380045847533474414592,window_g7_17) := by
  dsimp only
  simp only [g7_17,pack,pack_full]
  decide +kernel

private theorem counts_g7_17 (m : ℕ) (lower : 80≤m) (upper : m≤82) :
    count (tree 7 17) 7 m = (2107048904380045847533474414592 + window_g7_17 % (2^146)^(m-80)) % (2^146-1) := by
  have shape : tree 7 17 = g7_17 := rfl
  rw [shape,←correct g7_17 7 m 141 (2^146) (by simp [g7_17,height,full_height])
    (by omega) (by simp [g7_17,leaves,full_leaves]),readCount,
    project _ _ 80 82 m (by decide) lower upper]
  have vals := Prod.mk.inj raw_g7_17
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^146)^(m-80)) % (2^146-1)) vals.1 vals.2

private theorem cost_7_17_80 : cost (tree 7 17) 7 17 80 = 51539556 :=
  evaluated 7 17 80 2107048904380045847533474414592 51539556
    ((counts_g7_17 80 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_7_17_81 : cost (tree 7 17) 7 17 81 = 27239622 :=
  evaluated 7 17 81 3986706111529985122433432158208 27239622
    ((counts_g7_17 81 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_7_17_82 : cost (tree 7 17) 7 17 82 = 14480890 :=
  evaluated 7 17 82 7499288437453074774709214773248 14480890
    ((counts_g7_17 82 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private def g9_13 : Shape := (Shape.fork (Shape.fork (Shape.fork (full 14) (full 13)) (full 14)) (full 15))
private def window_g9_13 : ℕ := 0x0

private theorem raw_g9_13 :
    let b : ℕ := 2^155
    let x := b^154
    let z := pack b x (x^(9+1)) g9_13 / x^9
    (z % b^(82+1) % (b-1), z / b^(82+1) % b^(82-82)) =
      (303488524140323976175996603736064,window_g9_13) := by
  dsimp only
  simp only [g9_13,pack,pack_full]
  decide +kernel

private theorem counts_g9_13 (m : ℕ) (lower : 82≤m) (upper : m≤82) :
    count (tree 9 13) 9 m = (303488524140323976175996603736064 + window_g9_13 % (2^155)^(m-82)) % (2^155-1) := by
  have shape : tree 9 13 = g9_13 := rfl
  rw [shape,←correct g9_13 9 m 154 (2^155) (by simp [g9_13,height,full_height])
    (by omega) (by simp [g9_13,leaves,full_leaves]),readCount,
    project _ _ 82 82 m (by decide) lower upper]
  have vals := Prod.mk.inj raw_g9_13
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^155)^(m-82)) % (2^155-1)) vals.1 vals.2

private theorem cost_9_13_82 : cost (tree 9 13) 9 13 82 = 584218 :=
  evaluated 9 13 82 303488524140323976175996603736064 584218
    ((counts_g9_13 82 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private def g7_18 : Shape := (Shape.fork (full 20) (Shape.fork (full 19) (full 18)))
private def window_g7_18 : ℕ := 0x167f1400000000000000000000000000000000061b4f0000000000000000000000000000000001a603a000000000000000000000000000000000714e80000000000000000000000

private theorem raw_g7_18 :
    let b : ℕ := 2^153
    let x := b^148
    let z := pack b x (x^(7+1)) g7_18 / x^7
    (z % b^(86+1) % (b-1), z / b^(86+1) % b^(90-86)) =
      (162598902306115185336239725477888,window_g7_18) := by
  dsimp only
  simp only [g7_18,pack,pack_full]
  decide +kernel

private theorem counts_g7_18 (m : ℕ) (lower : 86≤m) (upper : m≤90) :
    count (tree 7 18) 7 m = (162598902306115185336239725477888 + window_g7_18 % (2^153)^(m-86)) % (2^153-1) := by
  have shape : tree 7 18 = g7_18 := rfl
  rw [shape,←correct g7_18 7 m 148 (2^153) (by simp [g7_18,height,full_height])
    (by omega) (by simp [g7_18,leaves,full_leaves]),readCount,
    project _ _ 86 90 m (by decide) lower upper]
  have vals := Prod.mk.inj raw_g7_18
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^153)^(m-86)) % (2^153-1)) vals.1 vals.2

private theorem cost_7_18_86 : cost (tree 7 18) 7 18 86 = 85489469 :=
  evaluated 7 18 86 162598902306115185336239725477888 85489469
    ((counts_g7_18 86 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_7_18_87 : cost (tree 7 18) 7 18 87 = 45392016 :=
  evaluated 7 18 87 306232133304240717111685512691712 45392016
    ((counts_g7_18 87 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_7_18_88 : cost (tree 7 18) 7 18 88 = 24228902 :=
  evaluated 7 18 88 573715385017681939834482907676672 24228902
    ((counts_g7_18 88 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_7_18_89 : cost (tree 7 18) 7 18 89 = 13001473 :=
  evaluated 7 18 89 1069147654319966123511036715991040 13001473
    ((counts_g7_18 89 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_7_18_90 : cost (tree 7 18) 7 18 90 = 7014394 :=
  evaluated 7 18 90 1981710009559655617716224927203328 7014394
    ((counts_g7_18 90 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private def g8_16 : Shape := (full 19)
private def window_g8_16 : ℕ := 0x8d3d6c0000000000000000000000000000000000277c3e80000000000000000000000000000000000af628a000000000000000000000000000000000030691880000000000000000000000

private theorem raw_g8_16 :
    let b : ℕ := 2^161
    let x := b^153
    let z := pack b x (x^(8+1)) g8_16 / x^8
    (z % b^(90+1) % (b-1), z / b^(90+1) % b^(94-90)) =
      (18793937082733727352415553788510208,window_g8_16) := by
  dsimp only
  simp only [g8_16,pack,pack_full]
  decide +kernel

private theorem counts_g8_16 (m : ℕ) (lower : 90≤m) (upper : m≤94) :
    count (tree 8 16) 8 m = (18793937082733727352415553788510208 + window_g8_16 % (2^161)^(m-90)) % (2^161-1) := by
  have shape : tree 8 16 = g8_16 := rfl
  rw [shape,←correct g8_16 8 m 153 (2^161) (by simp [g8_16,height,full_height])
    (by omega) (by simp [g8_16,leaves,full_leaves]),readCount,
    project _ _ 90 94 m (by decide) lower upper]
  have vals := Prod.mk.inj raw_g8_16
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^161)^(m-90)) % (2^161-1)) vals.1 vals.2

private theorem cost_8_16_90 : cost (tree 8 16) 8 16 90 = 7533519 :=
  evaluated 8 16 90 18793937082733727352415553788510208 7533519
    ((counts_g8_16 90 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_8_16_91 : cost (tree 8 16) 8 16 91 = 4103416 :=
  evaluated 8 16 91 34504052289486024292431136726908928 4103416
    ((counts_g8_16 91 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_8_16_92 : cost (tree 8 16) 8 16 92 = 2248734 :=
  evaluated 8 16 92 62961882285460388891586499142680576 2248734
    ((counts_g8_16 92 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_8_16_93 : cost (tree 8 16) 8 16 93 = 1239612 :=
  evaluated 8 16 93 114216769293927445433176102266667008 1239612
    ((counts_g8_16 93 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_8_16_94 : cost (tree 8 16) 8 16 94 = 687682 :=
  evaluated 8 16 94 205886724379025568941566210703556608 687682
    ((counts_g8_16 94 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private def g9_14 : Shape := (Shape.fork (Shape.fork (Shape.fork (full 15) (full 14)) (full 15)) (full 16))
private def window_g9_14 : ℕ := 0x1ba252a40000000000000000000000000000000000fa3c2ec0000000000000000000000

private theorem raw_g9_14 :
    let b : ℕ := 2^164
    let x := b^163
    let z := pack b x (x^(9+1)) g9_14 / x^9
    (z % b^(90+1) % (b-1), z / b^(90+1) % b^(92-90)) =
      (102131648953693871165841193784328192,window_g9_14) := by
  dsimp only
  simp only [g9_14,pack,pack_full]
  decide +kernel

private theorem counts_g9_14 (m : ℕ) (lower : 90≤m) (upper : m≤92) :
    count (tree 9 14) 9 m = (102131648953693871165841193784328192 + window_g9_14 % (2^164)^(m-90)) % (2^164-1) := by
  have shape : tree 9 14 = g9_14 := rfl
  rw [shape,←correct g9_14 9 m 163 (2^164) (by simp [g9_14,height,full_height])
    (by omega) (by simp [g9_14,leaves,full_leaves]),readCount,
    project _ _ 90 92 m (by decide) lower upper]
  have vals := Prod.mk.inj raw_g9_14
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^164)^(m-90)) % (2^164-1)) vals.1 vals.2

private theorem cost_9_14_90 : cost (tree 9 14) 9 14 90 = 889064 :=
  evaluated 9 14 90 102131648953693871165841193784328192 889064
    ((counts_g9_14 90 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_9_14_91 : cost (tree 9 14) 9 14 91 = 495270 :=
  evaluated 9 14 91 183337577899101592991831407256944640 495270
    ((counts_g9_14 91 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_9_14_92 : cost (tree 9 14) 9 14 92 = 277832 :=
  evaluated 9 14 92 326821890900201289947108204322242560 277832
    ((counts_g9_14 92 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private def g8_15 : Shape := (full 18)
private def window_g8_15 : ℕ := 0x0

private theorem raw_g8_15 :
    let b : ℕ := 2^153
    let x := b^145
    let z := pack b x (x^(8+1)) g8_15 / x^8
    (z % b^(83+1) % (b-1), z / b^(83+1) % b^(83-83)) =
      (117469303608360833334785695776768,window_g8_15) := by
  dsimp only
  simp only [g8_15,pack,pack_full]
  decide +kernel

private theorem counts_g8_15 (m : ℕ) (lower : 83≤m) (upper : m≤83) :
    count (tree 8 15) 8 m = (117469303608360833334785695776768 + window_g8_15 % (2^153)^(m-83)) % (2^153-1) := by
  have shape : tree 8 15 = g8_15 := rfl
  rw [shape,←correct g8_15 8 m 145 (2^153) (by simp [g8_15,height,full_height])
    (by omega) (by simp [g8_15,leaves,full_leaves]),readCount,
    project _ _ 83 83 m (by decide) lower upper]
  have vals := Prod.mk.inj raw_g8_15
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^153)^(m-83)) % (2^153-1)) vals.1 vals.2

private theorem cost_8_15_83 : cost (tree 8 15) 8 15 83 = 4707910 :=
  evaluated 8 15 83 117469303608360833334785695776768 4707910
    ((counts_g8_15 83 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

/-- Tuples (selected leaves, base depth, final cutoff, rounded trials). -/
def known (k a j L : ℕ) : Bool :=
  ([(9,17,114,3622583),
    (9,17,115,2038349),
    (9,17,116,1153053),
    (9,17,117,655829),
    (9,17,118,375097),
    (9,17,119,215764),
    (9,17,120,124837),
    (9,17,121,72663),
    (10,16,122,738518),
    (10,16,123,425537),
    (10,16,124,246608),
    (10,16,125,143759),
    (7,17,80,51539556),
    (7,17,81,27239622),
    (7,17,82,14480890),
    (9,13,82,584218),
    (7,18,86,85489469),
    (7,18,87,45392016),
    (7,18,88,24228902),
    (7,18,89,13001473),
    (7,18,90,7014394),
    (8,16,90,7533519),
    (8,16,91,4103416),
    (8,16,92,2248734),
    (8,16,93,1239612),
    (8,16,94,687682),
    (9,14,90,889064),
    (9,14,91,495270),
    (9,14,92,277832),
    (8,15,83,4707910)] :
    List (ℕ×ℕ×ℕ×ℕ)).contains (k,a,j,L)

theorem exact_at (k a j L : ℕ) (entry : known k a j L=true) :
    cost (tree k a) k a j = L := by
  simp only [known,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq] at entry
  rcases entry with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact cost_9_17_114
  · exact cost_9_17_115
  · exact cost_9_17_116
  · exact cost_9_17_117
  · exact cost_9_17_118
  · exact cost_9_17_119
  · exact cost_9_17_120
  · exact cost_9_17_121
  · exact cost_10_16_122
  · exact cost_10_16_123
  · exact cost_10_16_124
  · exact cost_10_16_125
  · exact cost_7_17_80
  · exact cost_7_17_81
  · exact cost_7_17_82
  · exact cost_9_13_82
  · exact cost_7_18_86
  · exact cost_7_18_87
  · exact cost_7_18_88
  · exact cost_7_18_89
  · exact cost_7_18_90
  · exact cost_8_16_90
  · exact cost_8_16_91
  · exact cost_8_16_92
  · exact cost_8_16_93
  · exact cost_8_16_94
  · exact cost_9_14_90
  · exact cost_9_14_91
  · exact cost_9_14_92
  · exact cost_8_15_83

end PorsCdfBounds

end
section
open TerminalCheck.HeadTerminal
namespace PorsGasBytes

def book : Option Bool → List Entry | none => cellsMulti | some false => cells16 | some true => cells20
def pick (high : Option Bool) (i : ℕ) : Entry := ((book high)[i]?).getD (⟨0,0,0,0,0,0,0,0,0⟩,[])
def aligned (p i : ℕ) (r : Row) : Prop :=
  r.d=HeadContour.field p i 0 ∧ r.u=HeadContour.field p i 1 ∧ r.k=HeadContour.field p i 2 ∧
  r.a=HeadContour.field p i 3 ∧ r.l=HeadContour.field p i 4 ∧ r.w=HeadContour.field p i 5 ∧
  r.v=HeadContour.field p i 6 ∧ r.lo=HeadContour.field p i 7 ∧ r.hi=HeadContour.field p i 8
instance (p i : ℕ) (r : Row) : Decidable (aligned p i r) := by unfold aligned; infer_instance
def heightCertified (r : Row) := height r=0 ∨ 2^(height r-1)<r.k*2^r.a
instance (r : Row) : Decidable (heightCertified r) := by unfold heightCertified; infer_instance
def justified (r : Row) (m P L : ℕ) :=
  (L=0 ∨ PorsCdfBounds.known r.k r.a m L=true) ∧
  (P=0 ∨ PorsCdfBounds.known r.k r.a (m-1) P=true)
instance (r : Row) (m P L : ℕ) : Decidable (justified r m P L) := by unfold justified; infer_instance
def consistent (high : Option Bool) (i : ℕ) :=
  let e := pick high i
  let r := e.1
  decide (aligned (HeadContour.rows high) i r ∧ r.lo=(r.k-1)*r.a-22 ∧
    min (r.lo+19) r.hi+1=r.lo+e.2.length ∧ heightCertified r) &&
  (List.range e.2.length).all fun j ↦
    let m:=r.lo+j; let z:=offset e m; decide (justified r m z.1 z.2)

private theorem tables (high : Option Bool) : (List.range (HeadContour.countRows high)).all (consistent high)=true := by
  rcases high with _|high
  · decide +kernel
  · cases high <;> decide +kernel
private theorem okRows (high : Option Bool) : (book high).all rowTest=true := by
  rcases high with _|high
  · exact cellsMulti_pass
  · cases high
    · exact cells16_pass
    · exact cells20_pass

private theorem gasEq (r : Row) (w s : ℕ) : PorsBaseAux.gas r.d r.u w r.l s=42*hyper r w s+adjustment r := by
  simp only [PorsBaseAux.gas,hyper,treeWork,adjustment,th,PorsBaseAux.th,Nat.mul_add] <;> rfl

private theorem measured {r : Row} {w s m L : ℕ}
    (ch : PorsModel.choice (PorsModel.tree r.k r.a) r.d r.u r.k r.a w r.l s m)
    (sg : PorsRadix.signer r.d r.u r.k r.a w r.l s
      (PorsModel.cost (PorsModel.tree r.k r.a) r.k r.a m)≤10000000)
    (lo : L≤PorsModel.cost (PorsModel.tree r.k r.a) r.k r.a m) :
    hyper r w s+f r+2*L≤10000000 ∧ ¬badRatio r m L (hyper r w s) := by
  let o := PorsModel.cost (PorsModel.tree r.k r.a) r.k r.a m
  have same : r.d*(2^r.u*(r.l*w+2)-1+PorsRadix.attempts w r.l s)=hyper r w s := by
    unfold hyper treeWork; rw [Nat.mul_add]; rfl
  change r.d*(2^r.u*(r.l*w+2)-1+PorsRadix.attempts w r.l s)+f r+2*o≤10000000 at sg
  rw [same] at sg
  change L≤o at lo
  refine ⟨by omega,?_⟩
  rintro ⟨notEnd,tooLarge⟩
  rcases ch.2.2.2.1 with yes|last
  · have good := yes.2
    change 100*(PorsBaseAux.gas r.d r.u w r.l s+42*f r+96*o) <
      111*(PorsBaseAux.gas r.d r.u w r.l s+42*(r.k-1)*(3*2^r.a-1)+th (r.k-1)+96*2^r.a) at good
    rw [gasEq] at good
    unfold reference at tooLarge
    omega
  · exact notEnd last

private theorem impossibleEarlier {r : Row} {w s m P : ℕ} (hw : r.w≤w)
    (start : r.lo=(r.k-1)*r.a-22) (ok : skip r m P)
    (known : PorsCdfBounds.known r.k r.a (m-1) P=true)
    (ch : PorsModel.choice (PorsModel.tree r.k r.a) r.d r.u r.k r.a w r.l s m) : False := by
  have lo : (r.k-1)*r.a-22≤m-1 := by have := ok.1; omega
  have hi : m-1<m := by have := ok.1; omega
  apply ch.2.2.2.2 (m-1) lo hi
  have live := ch.2.2.1.trans_le (PorsBaseAux.counts_mono _ _ lo)
  refine ⟨live,?_⟩
  have work := PorsCdfBounds.exact_at _ _ _ _ known
  have treeLe : treeWork r r.w≤hyper r w s := by
    apply le_trans _ (Nat.le_add_right ..)
    unfold treeWork
    exact Nat.mul_le_mul_left r.d (Nat.sub_le_sub_right
      (Nat.mul_le_mul_left (2^r.u) (Nat.add_le_add_right (Nat.mul_le_mul_left r.l hw) 2)) 1)
  have inequality := ok.2
  unfold reference at inequality
  change 100*(PorsBaseAux.gas r.d r.u w r.l s+42*f r+
      96*PorsModel.cost (PorsModel.tree r.k r.a) r.k r.a (m-1)) <
    111*(PorsBaseAux.gas r.d r.u w r.l s+42*(r.k-1)*(3*2^r.a-1)+th (r.k-1)+96*2^r.a)
  rw [gasEq,work]
  omega

private theorem minHeight {r : Row} {t : ℕ} (checked : heightCertified r)
    (valid : CalibratedFloor.heightOf r.k r.a t) : height r≤t := by
  rcases checked with zero|h
  · simp [zero]
  · by_contra! fail
    have cmp := Nat.pow_le_pow_right (by decide : 0<2) (by omega : t≤height r-1)
    exact (not_lt_of_ge (valid.1.trans cmp)) h

theorem fromRows (high : Option Bool) (d u k a m w l s t : ℕ)
    (region : ∃ i<HeadContour.countRows high, HeadContour.covered (HeadContour.rows high) i d u k a m w l s)
    (ch : PorsModel.choice (PorsModel.tree k a) d u k a w l s m)
    (live : 0<Fintype.card (PorsRadix.layer w l s))
    (sg : PorsRadix.signer d u k a w l s (PorsModel.cost (PorsModel.tree k a) k a m)≤10000000)
    (ve : PorsRadix.verifier d u k m w l s≤450)
    (heightOf : CalibratedFloor.heightOf k a t)
    (gas : CalibratedFloor.price (PorsRadix.bytes d u k m l)
      (PorsRadix.verifier d u k m w l s+m+5*t+26)≤189168) : False := by
  obtain ⟨i,hi,reg⟩ := region
  let e := pick high i
  let r := e.1
  have limit : i<(book high).length := by
    have eq : (book high).length=HeadContour.countRows high := by
      rcases high with _|high
      · decide
      · cases high <;> decide
    omega
  have mem : e∈book high := by simp [e,pick,List.getElem?_eq_getElem limit]
  have checked := List.all_eq_true.mp (tables high) i (List.mem_range.mpr hi)
  change (decide (aligned (HeadContour.rows high) i r ∧ r.lo=(r.k-1)*r.a-22 ∧
       min (r.lo+19) r.hi+1=r.lo+e.2.length ∧ heightCertified r) && _)=true at checked
  simp only [Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨al,start,enough,hCert⟩,obs⟩ := checked
  obtain ⟨cd,cu,ck,ca,cl,cw,cv,cmin,cmax⟩ := reg
  obtain ⟨ad,au,ak,aa,al',aw,av,amin,amax⟩ := al
  replace cd := cd.trans ad.symm
  replace cu := cu.trans au.symm
  replace ck := ck.trans ak.symm
  replace ca := ca.trans aa.symm
  replace cl := cl.trans al'.symm
  subst d; subst u; subst k; subst a; subst l
  have ml : r.lo≤m := by omega
  have mt := ch.2.1
  have j : m-r.lo<e.2.length := by omega
  have mid : r.lo+(m-r.lo)=m := by omega
  let P := (offset e m).1
  let L := (offset e m).2
  have entry := List.all_eq_true.mp obs (m-r.lo) (List.mem_range.mpr j)
  change decide (justified r (r.lo+(m-r.lo)) (offset e (r.lo+(m-r.lo))).1 (offset e (r.lo+(m-r.lo))).2)=true at entry
  rw [mid] at entry
  have entry : justified r m P L := of_decide_eq_true entry
  have result := List.all_eq_true.mp (okRows high) e mem
  have row := List.all_eq_true.mp result (m-r.lo) (List.mem_range.mpr j)
  change cellTest r (r.lo+(m-r.lo)) (offset e (r.lo+(m-r.lo))).1 (offset e (r.lo+(m-r.lo))).2=true at row
  rw [mid] at row
  change cellTest r m P L=true at row
  have lower : L≤PorsModel.cost (PorsModel.tree r.k r.a) r.k r.a m := by
    rcases entry.1 with zero|known
    · omega
    · exact (PorsCdfBounds.exact_at _ _ _ _ known).ge
  by_cases prior : P=0
  · simp only [cellTest,prior,ite_true] at row
    have both := measured ch sg lower
    have height := minHeight hCert heightOf
    have cheap : price (size r m) (ops r m ((w-1)*r.l-s))<189169 := by
      have le : ops r m ((w-1)*r.l-s) ≤ PorsRadix.verifier r.d r.u r.k m w r.l s+m+5*t+26 := by
        unfold ops raw PorsRadix.verifier; omega
      exact (mPrice le).trans_lt (by exact Nat.lt_succ_of_le gas)
    exact sound row (aw ▸ cw) live (av ▸ cv) both.1 both.2 ve cheap
  · simp only [cellTest,prior,ite_false] at row
    exact impossibleEarlier (aw ▸ cw) start (of_decide_eq_true row) (entry.2.resolve_left prior) ch

open PorsRadix

theorem lowerMode (high : Option Bool) (d u k a w l s m t : ℕ)
    (hd : 0<d) (multi : high=none → 2≤d) (hu : 0<u) (hk : 0<k) (ha : 0<a) (hw : 2≤w) (hl : 0<l)
    (cap : 2^128≤w^l) (live : 0<Fintype.card (layer w l s))
    (ch : PorsModel.choice (PorsModel.tree k a) d u k a w l s m)
    (sg : signer d u k a w l s (PorsModel.cost (PorsModel.tree k a) k a m)≤10000000)
    (ve : verifier d u k m w l s≤450) (heightOf : CalibratedFloor.heightOf k a t)
    (safe : PorsOrder.expectation (HeadContour.power high) (d*u) k a≤1/(2:ℚ)^128)
    (gas : CalibratedFloor.price (bytes d u k m l) (verifier d u k m w l s+m+5*t+26)≤189168) :
    HeadContour.target high≤bytes d u k m l := by
  by_contra! small
  have same : HeadContour.size d (d*u) k m l=bytes d u k m l := by unfold HeadContour.size bytes; ring
  have cd : 40*HeadContour.size d (d*u) k m l≤189168 := by
    rw [same]
    exact (le_max_left _ _).trans gas
  have gc := (CalibratedFloor.calibrated_dominates (bytes d u k m l) (verifier d u k m w l s) m k a t hk heightOf).trans gas
  have gc : HeadContour.affine (HeadContour.size d (d*u) k m l) (verifier d u k m w l s) m a≤189168 := by
    unfold HeadContour.affine; rwa [same]
  rcases HeadContour.geometry high d u k a m _ w l s hd multi hu hk ha ch.1 hl (by omega)
    cap live sg ve (same ▸ small) cd gc with ⟨i,hi,hh,kk,aa,_⟩|ok
  · have base : 1/(2:ℚ)^128 < PorsOrder.expectation (HeadContour.power high)
        (HeadContour.coord (HeadContour.boxes high) i 0)
        (HeadContour.coord (HeadContour.boxes high) i 1)
        (HeadContour.coord (HeadContour.boxes high) i 2) := by
      rcases high with _|high
      · exact RiskBounds.boxMulti i hi
      · cases high
        · exact RiskBounds.box16 i hi
        · exact RiskBounds.box20 i hi
    exact not_lt_of_ge safe (base.trans_le (PorsOrder.risk_antitone _ _ _ _ _ _ _ hk hh kk aa))
  · exact fromRows high d u k a m w l s t ok ch live sg ve heightOf gas

theorem lower (high : Bool) (d u k a w l s m t : ℕ)
    (hd : 0<d) (hu : 0<u) (hk : 0<k) (ha : 0<a) (hw : 2≤w) (hl : 0<l)
    (cap : 2^128≤w^l) (live : 0<Fintype.card (layer w l s))
    (ch : PorsModel.choice (PorsModel.tree k a) d u k a w l s m)
    (sg : signer d u k a w l s (PorsModel.cost (PorsModel.tree k a) k a m)≤10000000)
    (ve : verifier d u k m w l s≤450) (heightOf : CalibratedFloor.heightOf k a t)
    (safe : PorsOrder.expectation (if high then 20 else 16) (d*u) k a≤1/(2:ℚ)^128)
    (gas : CalibratedFloor.price (bytes d u k m l) (verifier d u k m w l s+m+5*t+26)≤189168) :
    (if high then 3544 else 2980)≤bytes d u k m l := by
  cases high
  · exact lowerMode (some false) d u k a w l s m t hd (by simp) hu hk ha hw hl cap live ch sg ve heightOf safe gas
  · exact lowerMode (some true) d u k a w l s m t hd (by simp) hu hk ha hw hl cap live ch sg ve heightOf safe gas

theorem multi16 (d u k a w l s m t : ℕ)
    (two : 2≤d) (hu : 0<u) (hk : 0<k) (ha : 0<a) (hw : 2≤w) (hl : 0<l)
    (cap : 2^128≤w^l) (live : 0<Fintype.card (layer w l s))
    (ch : PorsModel.choice (PorsModel.tree k a) d u k a w l s m)
    (sg : signer d u k a w l s (PorsModel.cost (PorsModel.tree k a) k a m)≤10000000)
    (ve : verifier d u k m w l s≤450) (heightOf : CalibratedFloor.heightOf k a t)
    (safe : PorsOrder.expectation 16 (d*u) k a≤1/(2:ℚ)^128)
    (gas : CalibratedFloor.price (bytes d u k m l) (verifier d u k m w l s+m+5*t+26)≤189168) :
    3016≤bytes d u k m l :=
  lowerMode none d u k a w l s m t (by omega) (fun _ ↦ two) hu hk ha hw hl cap live ch sg ve heightOf safe gas

theorem single20 (u k a w l s m t : ℕ)
    (hu : 0<u) (hk : 0<k) (ha : 0<a) (hw : 2≤w) (hl : 0<l)
    (cap : 2^128≤w^l) (live : 0<Fintype.card (layer w l s))
    (ch : PorsModel.choice (PorsModel.tree k a) 1 u k a w l s m)
    (sg : signer 1 u k a w l s (PorsModel.cost (PorsModel.tree k a) k a m)≤10000000)
    (ve : verifier 1 u k m w l s≤450) (heightOf : CalibratedFloor.heightOf k a t)
    (safe : PorsOrder.expectation 20 u k a≤1/(2:ℚ)^128)
    (gas : CalibratedFloor.price (bytes 1 u k m l) (verifier 1 u k m w l s+m+5*t+26)≤189168) : False := by
  have same : HeadContour.size 1 (1*u) k m l=bytes 1 u k m l := by unfold HeadContour.size bytes; ring
  have cd : 40*HeadContour.size 1 (1*u) k m l≤189168 := by rw [same]; exact (le_max_left _ _).trans gas
  have small : HeadContour.size 1 (1*u) k m l<4730 := by omega
  have gc := (CalibratedFloor.calibrated_dominates (bytes 1 u k m l) (verifier 1 u k m w l s) m k a t hk heightOf).trans gas
  have gc : HeadContour.affine (HeadContour.size 1 (1*u) k m l) (verifier 1 u k m w l s) m a≤189168 := by
    unfold HeadContour.affine; rwa [same]
  obtain ⟨i,hi,hh,kk,aa,_⟩ := HeadContour.geometrySingle u k a m _ w l s hu hk ha ch.1 hl
    (by omega) cap live sg ve small cd gc
  simp only [one_mul] at hh
  exact not_lt_of_ge safe ((RiskBounds.boxSingle i hi).trans_le
    (PorsOrder.risk_antitone 20 _ _ _ _ _ _ hk hh kk aa))
end PorsGasBytes

end

section
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
open PorsRadix
namespace GasOnlyContour

def start (K A : ℕ) := (K-1)*A-22
def size (D H K M l : ℕ) := 32+4*D+16*(H+K+M+D*l)
def raw0 (D H K M : ℕ) := 1+H+K+M+2*D
def affine (b v m a : ℕ) := 16*b+36117+194*(v+m+5*a+26)
def maxD (_ D H K A l : ℕ) :=
  let m := start K A
  let base := raw0 D H K m
  ((189168-16*size D H K m l-36117)/194-(base+m+5*A+26))/D
def maxM (G D H K l : ℕ) := (G-1-(32+4*D))/16-H-K-D*l
def fixed (D U K A l W : ℕ) := D*(2^U*(l*W+2)-1)+(3*(K*2^A)-1)
def gate (G D U H K A Z l W : ℕ) : Bool :=
  let F:=fixed D U K A l W
  let V:=maxD G D H K A l
  let b:=size D H K (start K A) l
  decide (Z≤1 ∧ b<G ∧ F+D*W≤10000000 ∧ 40*b≤189168 ∧
    affine b (raw0 D H K (start K A)) (start K A) A≤189168 ∧
    W^l≤((10000000-F)/D)*((V+(l-1)).descFactorial (l-1)/(l-1).factorial))

private theorem fit {G d u k a m o w l s D U H K A Z W : ℕ}
    (hd : 0<D) (lowD : D≤d) (lowU : U≤u) (lowH : H≤d*u) (lowK : K≤k)
    (lowA : A≤a) (lowZ : Z≤1) (lowW : W≤w) (hl : 0<l) (hw : 0<w)
    (live : 0<Fintype.card (layer w l s)) (sg : signer d u k a w l s o≤10000000)
    (hz : start k a≤m)
    (sm : size d (d*u) k m l<G) (cd : 40*size d (d*u) k m l≤189168)
    (gas : affine (size d (d*u) k m l) (verifier d u k m w l s) m a≤189168) :
    gate G D U H K A Z l W = true ∧ (w-1)*l-s≤maxD G D H K A l := by
  let v:=(w-1)*l-s
  let g:=attempts w l s
  let f:=fixed D U K A l W
  let b:=size D H K (start K A) l
  let r:=raw0 D H K (start K A)
  have ne : start K A≤m := by
    have c:=Nat.mul_le_mul (by omega : K-1≤k-1) lowA
    unfold start at *; omega
  have sz : b≤size d (d*u) k m l := by
    have dl := Nat.mul_le_mul_right l lowD
    dsimp [b,size]; omega
  have raw : r+D*v≤verifier d u k m w l s := by
    have dl := Nat.mul_le_mul_right v lowD
    change _≤1+k+m+d*(v+2)+d*u
    rw [Nat.mul_add]
    dsimp [r,raw0]; omega
  have ops : r+D*v+start K A+5*A+26≤verifier d u k m w l s+m+5*a+26 := by omega
  have sg0 : affine b (r+D*v) (start K A) A≤189168 :=
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 16 sz) 36117)
      (Nat.mul_le_mul_left 194 ops)).trans gas
  have gasOk : affine b r (start K A) A≤189168 := by
    apply le_trans _ sg0
    unfold affine; omega
  have hv : v≤maxD G D H K A l := by
    apply (Nat.le_div_iff_mul_le hd).2
    change v*D≤(189168-16*b-36117)/194-(r+start K A+5*A+26)
    rw [Nat.mul_comm v D]
    have room : r+D*v+start K A+5*A+26≤(189168-16*b-36117)/194 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0<194)).2
      unfold affine at sg0; omega
    omega
  have t : D*(2^U*(l*W+2)-1)≤d*(2^u*(l*w+2)-1) := by
    apply Nat.mul_le_mul lowD
    have raw := Nat.mul_le_mul (Nat.pow_le_pow_right (show 0<2 by decide) lowU)
      (Nat.add_le_add_right (Nat.mul_le_mul_left l lowW) 2)
    omega
  have pp:=Nat.mul_le_mul lowK (Nat.pow_le_pow_right (by decide : 0<2) lowA)
  have fg : f+D*g≤10000000 := by
    change d*(2^u*(l*w+2)-1+g)+(3*(k*2^a)-1)+2*o≤10000000 at sg
    rw [Nat.mul_add] at sg
    have mul:=Nat.mul_le_mul_right g lowD
    dsimp [f,fixed]; omega
  have wl := lowW.trans (radix_le_attempts w l s hw hl live)
  have floor : D*W ≤ D*g := Nat.mul_le_mul_left D wl
  have gg : g≤(10000000-f)/D := by
    apply (Nat.le_div_iff_mul_le hd).2
    rw [Nat.mul_comm g D];omega
  have mass : w^l≤g*Fintype.card (layer w l s) := by
    have h : attempts w l s≤g := le_rfl
    rw [attempts,←Nat.ceilDiv_eq_add_pred_div] at h
    simpa [Nat.mul_comm] using (ceilDiv_le_iff_le_mul live).mp h
  have c:=layer_bound w l s hl
  rw [show l+((w-1)*l-s)-1=v+(l-1) by dsimp [v];omega] at c
  have cc := c.trans (Nat.choose_le_choose (l-1) (Nat.add_le_add_right hv _))
  rw [Nat.choose_eq_descFactorial_div_factorial] at cc
  have vol := (Nat.pow_le_pow_left lowW l).trans (mass.trans (Nat.mul_le_mul gg cc))
  exact ⟨decide_eq_true ⟨lowZ,sz.trans_lt sm,by omega,by omega,gasOk,vol⟩,hv⟩

end GasOnlyContour

namespace GasOnlyContour
def roots : ℕ := 0x400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000100000200000400000c0000180000300000600000c0000180000300000600000c0000180000300000600000c0000180000300000600000c0000180000300000600000c0000180000300000600000c0000180000300000600000c0000180000300000600000c0000180000300000600000c0000180000300000600000c0000180000300000600000c00001800003000008000010000020000040000080000100000200000400000800001000002000004000008000010000020000040000080000140000280000500000a0000140000280000500000a0000180000300000600000c0000180000300000700000e00001c00003800008000010000020000048000090000140000280000580000c0000180000340000700000f0000200000480000a00001600003000006c0000f8000230000520000c00001c8000450000aa0001ac000458000b90002000005cc0011b000399000cb40031c000dee004aa9020000138119428a34c4b41989683312d06625a0cc4b41
def boxes16 : ℕ := 0x23480b024450c024848c023c58d024050d0224a0f024448d0219110023460e023858e023c50e020e99c022c70f024048f024840e023458f023850f023c4160240412021899c022461c022859a022c51a023049a023841a024039a0224696023051602344960244396022c5940228612023849202483920220790023c39c024c316023860b0238a86023068f022880e021c81a022071a02542a1024831a024860602383a40214d1a02186a7021d20e0210ca402502a70224528020adac
def neg16 : ℕ := 0x2040ad020c0a9020c5a802280a8020c725022832502540a2020cd1d021471d021c59d023c31d0210d1b0214a1b021c69b022841b024031b022469702305170234497023c4170244397024c317022c59502286130238493024041302483930210d910218a110220791021c890022081002247100228690022c61002305900234510023c490021118f021ca8f022878f023460f023858f023c50f024440f023c58e024050e024448e024450d024848d022c78c023070c023468c023860c0220a8702288870238687023c607024058702485070206e01020ea0102112810220b01023c681024c381025030102580810404081
def rows16 : ℕ := 0x52291f01e21068241a0229148fa0e11034120c01150a47e078841a0906008ac5240040400d048300453299e01c220782018022a94cf20f1083c100c0115ca67a080801e0806008a0503b0304811038300452281dc1a230881c18022a140f20e110440e0c01158a07a07884220706008b0503d84040110383004562b1c01a230901c14022c158e20e110480e0a011e8f4a706094200a07004f67a54030481005038027c3d2a81a23080281c013e9e9560e11040140e009c8e4b3038b8220907004e6725a0205a11048380274392d8102c088241c013a9c96e0815844120e009d8e4b8048a8220907004ee725d0245211048380279392f01427088241c01
def boxes20 : ℕ := 0x24458e024060e023098f023c68f0221410023870f0240510020f42102155160218b1c022c69402444140238512022079c022081a022471a023c41a02286980238498022c6160230596023451602404160224794023c494020cf270210d270220627022469c022859c022c51c023841c024c31c022861a022c59a023051a023449a024439a024839602383a702502a7023049c024039c0248410022ca0e024850d023878c024858c02446090240a88021c91c0214e9a0218724022c4a7025412c020b5ac023c3300214830
def neg20 : ℕ := 0x2040b102048ad02400ad020c8a802183a802401a802186a5020cfa2021489d021879d021c69d022451d023041d023c39d024031d0210d9b0214b9b022081b022471b022861b022c59b023051b023449b023c41b024439b022869902384990210f17022c61702305970234517024041702483970224795022c695023c495024441502385130218b91021c9910220891023c5110240491024841102248100228710023061002345900224a0f024058f024448f024848e023478d024858d024460a0224a890230a090234809023c70902406890207601020f481021158102194810224b0102446810248601024c3810250301025418102580810404081
def rows20 : ℕ := 0x65311701427050341a0231988ae0914830160d01180be58040ac1a0a06808c45f2c824540d0503404642f96c1229068281a023417cba0a13834140d0116cb45b038b81c0906808ba5a2e0205a0e04834045f2d178102c070241a0230968be0815838120d0118cb460048a81c0906808ca5a31024520e0483404672d18c1428070241a0234968c80a13838120d011acb466058981c0906808de5a34030480e04834045a2d1580e2f080201a022e168ae0717040100d01178b459040b4200806808c05a2d02058100403404622d16c102b080201a0232168ba0915040100d01198b45e048a4200806808d45a308284e100403404643196412290583018023418cb80a1382c180c0118cc458048a8180b06008ca622c824520c0583004693117014270602c18023017cb20816034140c01188be5a040ac1a0a06008c85f2e024540d0503004662f97412290682818023417cbc0a14034140c011a8be600509c1a0a06008d85f3082c4c0d0503004702f990182406828180231988a4081583c120c0119cc454048a41e0906008c86127820561104030045a2d15c0e300802018022e168b00717840100c01178b45a038b8200806008c05a2d8205a100403004622d170102c08020180232168bc0815840100c01198b45f048a8200806008d05a30024521004030046a2d188142808020180236168c60a13840100c011b8b46405898200806008e45a3383048100403004572b15c0c320901c18022c958b007188480e0c0116cac5a038c0240706008ba562d81c5e1203830045f2b1700e2e0901c180230958bc08168480e0c0118cac5f040b0240706008ca563002056120383004672b188122a0901c180234958c609148480e0c011acac64050a0240706008da56330284e1203830046f2b19c16260901c180239958d40c120480e0c0118cc453040b01e0905808ca622a020560f0482c04693115c122907824160236988b20a1383c120b01190c250040b0220805808cc612902056110402c046a309501229088201602
def boxesSingle : ℕ := 0x24458e024060e023098f023c68f0221410023870f0240510020f42102155160218b1c022c6940244414022079c023c41a0238498023059602345160240416023c494020cf270210d270220627021c89c022469c022859c022c51c023841c024c31c022861a022c59a023051a023449a024439a0224716024839602383a702502a702540a4023049c024039c0248410024850d023878c024858c02446090240a88022ca0f0213d8f
def negSingle : ℕ := 0x2040a802540a50204fa2021469d022441d023c31d022861b022c59b023051b023449b023c41b024439b02384990210d970214b97022471702305970234517024041702483970228695022c615023c49502444150218b91021c9110220811023851102404910248411020749002115900224790022871002306100234590024058f024448f024848e023478d024858d024460a0224a890230a090234809023c70902406890207e01021558102194810224b0102446810248601024c3810250301025410102580810404081
def rowsSingle : ℕ := 0x0
def boxesMulti : ℕ := 0x23480b024848c024050c0224a0f024448d0219110023858e023c50e020e99c022c70f024048f024840e023060f023458f023850f023c41602384940240412021899c022461c021c79a022859a022c51a023049a023841a024039a0224696022c59602305160234496024439602286140220792024839202540a80210a24022849e023c39c024c3160238a860244606022071a021c89802542a1024831e0214b1a0214827020952702304270210da102502a7021c62c
def negMulti : ℕ := 0x2040ad02200a902046a80220128020c8a5020caa20254122022049f023431f020559d020ce1d021489d021869d022051d023439d0214a1b021c69b022851b022c49b023441b024039b021c8190224697022c59702305170234497023c4170244397024c317022861502384950220793024041302483930210e110214b910218a11021c910022081002247100228690022c61002305900234510023c490023858f023c50f024440f024448e024050d024848d022878c023068c023460c021ca8702288870238607023c58702445070206a010211181021cb01023c6810248501024c381025030102580810404081
def rowsMulti : ℕ := 0x148a47b070881a0906808a8523e03c420d048340453299d41c22078201a0228140e80c120440e0d0115cac7a08080180a06008a4523e034460d048300454291f41c220682418022b148fc0f10834120c01160a480080801a0906008a6533b034460f040300455299e01c220782018022b94cf20f1083c100c01164a67a080801e0806008a0503a8304a11038300452281d818240881c18022a140ee0d118440e0c01158a07907088220706008b0503d03c421103830045a281ec20200881c18022b158da0d118480e0b01158ac6e06090240705008b05638034461203828045a2b1c41c220901c1402
@[ext] structure Pt where
  h : ℕ
  k : ℕ
  a : ℕ
  z : ℕ

def dom (p x : Pt) := p.h≤x.h ∧ p.k≤x.k ∧ p.a≤x.a ∧ p.z≤x.z
instance (p x : Pt) : Decidable (dom p x) := by unfold dom;infer_instance
def coord (b i j : ℕ) := b / (128^(4*i+j)) % 128
def point (b i : ℕ) : Pt := ⟨coord b i 0,coord b i 1,coord b i 2,coord b i 3⟩
def covers (b n : ℕ) (x : Pt) : Prop := ∃ i<n, dom x (point b i)
def outside (b n : ℕ) (x : Pt) : Prop := ∃ i<n, dom (point b i) x

private theorem trans {p q x : Pt} (pq : dom p q) (qx : dom q x) : dom p x :=
  ⟨pq.1.trans qx.1,pq.2.1.trans qx.2.1,pq.2.2.1.trans qx.2.2.1,pq.2.2.2.trans qx.2.2.2⟩

def partition (b count neg nneg : ℕ) : ℕ → Pt → Bool
  | 0,p => (List.range nneg).any (fun i ↦ decide (dom (point neg i) p))
  | n+1,p =>
    let e:=point b (count-(n+1))
    if dom p e then
      partition b count neg nneg n {p with h:=e.h+1} &&
      partition b count neg nneg n {p with k:=e.k+1} &&
      partition b count neg nneg n {p with a:=e.a+1} &&
      partition b count neg nneg n {p with z:=e.z+1}
    else partition b count neg nneg n p

private theorem partition_ok {b count neg nneg : ℕ} (x : Pt) (n : ℕ) (hn : n≤count)
    (p : Pt) (inside : dom p x) (cert : partition b count neg nneg n p=true) :
    covers b count x ∨ outside neg nneg x := by
  induction n generalizing p with
  | zero =>
    obtain ⟨i,hi,hit⟩ := List.any_eq_true.mp cert
    exact Or.inr ⟨i,List.mem_range.mp hi,trans (of_decide_eq_true hit) inside⟩
  | succ n ih =>
    let e:=point b (count-(n+1))
    have next:=ih (by omega)
    change (if dom p e then _ else _)=true at cert
    split at cert
    · simp only [Bool.and_eq_true] at cert
      rcases cert with ⟨⟨⟨h,k⟩,a⟩,z⟩
      by_cases hh : x.h≤e.h
      · by_cases hk : x.k≤e.k
        · by_cases ha : x.a≤e.a
          · by_cases hz : x.z≤e.z
            · exact Or.inl ⟨count-(n+1),by omega,hh,hk,ha,hz⟩
            · apply next _ _ z
              exact ⟨inside.1,inside.2.1,inside.2.2.1,Nat.lt_of_not_ge hz⟩
          · apply next _ _ a
            exact ⟨inside.1,inside.2.1,Nat.lt_of_not_ge ha,inside.2.2.2⟩
        · apply next _ _ k
          exact ⟨inside.1,Nat.lt_of_not_ge hk,inside.2.2.1,inside.2.2.2⟩
      · apply next _ _ h
        exact ⟨Nat.lt_of_not_ge hh,inside.2.1,inside.2.2.1,inside.2.2.2⟩
    · exact next p inside cert

def heightStep (D : ℕ) (p : Pt) := if D<5 then (p.h+D-1)/D else 1
def adjust (D : ℕ) (p : Pt) : Pt := ⟨max p.h (D*heightStep D p),p.k,p.a,p.z⟩
def field (rows i j : ℕ) := rows / (512^(9*i+j)) % 512
def row (G rows i D l : ℕ) (x : Pt) (W V : ℕ) :=
  D<5 ∧ D=field rows i 0 ∧ x.h=D*field rows i 1 ∧ x.k=field rows i 2 ∧
  x.a=field rows i 3 ∧ l=field rows i 4 ∧ field rows i 5≤W ∧ V≤field rows i 6 ∧
  field rows i 7=start x.k x.a ∧ field rows i 8=maxM G D x.h x.k l
instance (G r i D l : ℕ) (x : Pt) (w v : ℕ) : Decidable (row G r i D l x w v) := by
  unfold row;infer_instance
def low (l : ℕ) := roots/(8388608^(l-1))%8388608
private theorem root_test : (List.range 296).all
    (fun i ↦ decide ((low (i+1)-1)^(i+1)<2^128))=true := by decide +kernel
private theorem minw {l w : ℕ} (hl : 0<l) (bl : l≤296) (cap : 2^128≤w^l) : low l≤w := by
  by_contra! wrong
  have hm := List.all_eq_true.mp root_test (l-1) (List.mem_range.mpr (by omega))
  rw [show l-1+1=l by omega] at hm
  exact (not_lt_of_ge cap) (lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : w≤low l-1) _) (of_decide_eq_true hm))

def testGate (G D l : ℕ) (p : Pt) := gate G D (heightStep D p) p.h p.k p.a p.z l (low l)
def inRows (G D l rows nr : ℕ) (p : Pt) :=
 (List.range nr).any (fun i ↦ decide (row G rows i D l p (low l) (maxD G D p.h p.k p.a l)))

def last (G D l rows nr : ℕ) : ℕ → Pt → Bool
  | 0,p => !(testGate G D l (adjust D p))
  | n+1,p =>
    let c:=adjust D p
    if testGate G D l c then
      inRows G D l rows nr c &&
      last G D l rows nr n {c with h:=c.h+1} &&
      last G D l rows nr n {c with k:=c.k+1} &&
      last G D l rows nr n {c with a:=c.a+1} &&
      last G D l rows nr n {c with z:=c.z+1}
    else true

private theorem last_ok {G D l rows nr : ℕ} (x : Pt)
    (close : ∀ p, dom p x → dom (adjust D p) x)
    (real : ∀ p, dom p x → testGate G D l p=true)
    (n : ℕ) (p : Pt) (inside : dom p x) (yes : last G D l rows nr n p=true) :
    ∃ i<nr, row G rows i D l x (low l) (maxD G D x.h x.k x.a l) := by
  induction n generalizing p with
  | zero => simp [last,real _ (close p inside)] at yes
  | succ n ih =>
    let c:=adjust D p
    have ci := close p inside
    change dom c x at ci
    have hit := real c ci
    change (if testGate G D l c then _ else _)=true at yes
    simp only [hit,ite_true,Bool.and_eq_true] at yes
    obtain ⟨⟨⟨⟨r,h⟩,k⟩,a⟩,z⟩ := yes
    obtain ⟨hh,hk,ha,hz⟩ := ci
    rcases hh.eq_or_lt with e1|gt
    · rcases hk.eq_or_lt with e2|gt
      · rcases ha.eq_or_lt with e3|gt
        · rcases hz.eq_or_lt with e4|gt
          · obtain ⟨i,hi,ok⟩ := List.any_eq_true.mp r
            have eq : c=x := Pt.ext e1 e2 e3 e4
            refine ⟨i,List.mem_range.mp hi,?_⟩
            have actual : row G rows i D l c (low l) (maxD G D c.h c.k c.a l) :=
              of_decide_eq_true ok
            simpa only [eq] using actual
          · apply ih _ _ z
            exact ⟨hh,hk,ha,gt⟩
        · apply ih _ _ a
          exact ⟨hh,hk,gt,hz⟩
      · apply ih _ _ k
        exact ⟨hh,gt,ha,hz⟩
    · apply ih _ _ h
      exact ⟨gt,hk,ha,hz⟩

def checkCost (G D neg nneg rows nr : ℕ) :=
  (List.range nneg).all (fun i ↦ (List.range (G/(16*D))).all
    (fun j ↦ last G D (j+1) rows nr 8 (point neg i)))


def covered (r i d u k a m w l s : ℕ) := d=field r i 0 ∧ u=field r i 1 ∧ k=field r i 2 ∧ a=field r i 3 ∧ l=field r i 4 ∧ field r i 5≤w ∧ (w-1)*l-s≤field r i 6 ∧ field r i 7≤m ∧ m≤field r i 8

private theorem useTables {G pos nr neg nn rows rn : ℕ}
    (bounds : G≤4730) (part : partition pos nr neg nn nr ⟨1,1,1,1⟩=true)
    (cost : ∀ D, 0<D → D≤5 → checkCost G D neg nn rows rn=true)
    (d u k a m o w l s : ℕ) (hd : 0<d) (hu : 0<u) (hk : 0<k) (ha : 0<a)
    (hz : start k a≤m) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l)
    (live : 0<Fintype.card (layer w l s)) (sg : signer d u k a w l s o≤10000000)
    (sm : size d (d*u) k m l<G) (cd : 40*size d (d*u) k m l≤189168)
    (gas : affine (size d (d*u) k m l) (verifier d u k m w l s) m a≤189168) :
    covers pos nr ⟨d*u,k,a,1⟩ ∨ ∃ i<rn, covered rows i d u k a m w l s := by
  let D:=min d 5
  have dpos : 0<D := by dsimp [D];omega
  have dlow : D≤d := min_le_left _ _
  have dhigh : D≤5 := min_le_right _ _
  have smallD (h : D<5) : D=d := by dsimp [D] at *;omega
  let x : Pt := ⟨d*u,k,a,1⟩
  have in0 : dom ⟨1,1,1,1⟩ x := ⟨Nat.mul_pos hd hu,hk,ha,le_rfl⟩
  rcases partition_ok x nr le_rfl _ in0 part with ok|⟨i,hi,ins⟩
  · exact Or.inl ok
  have B : 32+4*d+16*(d*u+k+m+d*l)<G := sm
  have dl := Nat.mul_le_mul_right l dlow
  have ll : l≤G/(16*D) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).2
    rw [show l*(16*D)=16*(D*l) by ring]
    omega
  have ll' : l≤296 := by
    have : 1*l≤d*l := Nat.mul_le_mul_right l hd
    omega
  have wmin:=minw hl ll' cap
  have hh (p : Pt) (pp : dom p x) : heightStep D p≤u := by
    by_cases lt : D<5
    · have press : p.h≤D*u := by simpa only [smallD lt,x] using pp.1
      simp only [heightStep,if_pos lt]
      apply Nat.lt_succ_iff.mp
      apply (Nat.div_lt_iff_lt_mul dpos).2
      rw [Nat.succ_mul,Nat.mul_comm u D]
      omega
    · simp only [heightStep,if_neg lt];omega
  have cl (p : Pt) (pp : dom p x) : dom (adjust D p) x := by
    exact ⟨max_le pp.1 (Nat.mul_le_mul dlow (hh p pp)),pp.2.1,pp.2.2.1,
      pp.2.2.2⟩
  have ff (p : Pt) (pp : dom p x) :=
    fit dpos dlow (hh p pp) pp.1 pp.2.1 pp.2.2.1 pp.2.2.2 wmin hl hw live sg hz sm cd gas
  have ct:=List.all_eq_true.mp (cost D dpos dhigh) i (List.mem_range.mpr hi)
  have yes:=List.all_eq_true.mp ct (l-1) (List.mem_range.mpr (by omega))
  rw [show l-1+1=l by omega] at yes
  obtain ⟨j,hj,hit⟩ := last_ok x cl (fun p pp ↦ (ff p pp).1) 8 _ ins yes
  rcases hit with ⟨sd,dd,uu,kk,aa,ls,ww,vv,zl,zh⟩
  have vv' := (ff x ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩).2
  have eq:=smallD sd
  rw [eq] at dd uu zh
  have ueq : u=field rows j 1 := Nat.eq_of_mul_eq_mul_left hd uu
  have mb : m≤maxM G d (d*u) k l := by unfold maxM;omega
  exact Or.inr ⟨j,hj,dd,ueq,kk,aa,ls,ww.trans wmin,vv'.trans vv,zl.trans_le hz,mb.trans_eq zh.symm⟩
private theorem useSingleTables {G pos nr neg nn rows rn : ℕ}
    (bounds : G≤4730) (part : partition pos nr neg nn nr ⟨1,1,1,1⟩=true)
    (cost : ∀ D, D=1 → checkCost G D neg nn rows rn=true)
    (d u k a m o w l s : ℕ) (hd : 0<d) (one : d=1) (hu : 0<u) (hk : 0<k) (ha : 0<a)
    (hz : start k a≤m) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l)
    (live : 0<Fintype.card (layer w l s)) (sg : signer d u k a w l s o≤10000000)
    (sm : size d (d*u) k m l<G) (cd : 40*size d (d*u) k m l≤189168)
    (gas : affine (size d (d*u) k m l) (verifier d u k m w l s) m a≤189168) :
    covers pos nr ⟨d*u,k,a,1⟩ ∨ ∃ i<rn, covered rows i d u k a m w l s := by
  let D:=min d 5
  have dpos : 0<D := by dsimp [D];omega
  have dlow : D≤d := min_le_left _ _
  have dhigh : D≤5 := min_le_right _ _
  have smallD (h : D<5) : D=d := by dsimp [D] at *;omega
  let x : Pt := ⟨d*u,k,a,1⟩
  have in0 : dom ⟨1,1,1,1⟩ x := ⟨Nat.mul_pos hd hu,hk,ha,le_rfl⟩
  rcases partition_ok x nr le_rfl _ in0 part with ok|⟨i,hi,ins⟩
  · exact Or.inl ok
  have B : 32+4*d+16*(d*u+k+m+d*l)<G := sm
  have dl := Nat.mul_le_mul_right l dlow
  have ll : l≤G/(16*D) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).2
    rw [show l*(16*D)=16*(D*l) by ring]
    omega
  have ll' : l≤296 := by
    have : 1*l≤d*l := Nat.mul_le_mul_right l hd
    omega
  have wmin:=minw hl ll' cap
  have hh (p : Pt) (pp : dom p x) : heightStep D p≤u := by
    by_cases lt : D<5
    · have press : p.h≤D*u := by simpa only [smallD lt,x] using pp.1
      simp only [heightStep,if_pos lt]
      apply Nat.lt_succ_iff.mp
      apply (Nat.div_lt_iff_lt_mul dpos).2
      rw [Nat.succ_mul,Nat.mul_comm u D]
      omega
    · simp only [heightStep,if_neg lt];omega
  have cl (p : Pt) (pp : dom p x) : dom (adjust D p) x := by
    exact ⟨max_le pp.1 (Nat.mul_le_mul dlow (hh p pp)),pp.2.1,pp.2.2.1,
      pp.2.2.2⟩
  have ff (p : Pt) (pp : dom p x) :=
    fit dpos dlow (hh p pp) pp.1 pp.2.1 pp.2.2.1 pp.2.2.2 wmin hl hw live sg hz sm cd gas
  have ct:=List.all_eq_true.mp (cost D (by simp [D,one])) i (List.mem_range.mpr hi)
  have yes:=List.all_eq_true.mp ct (l-1) (List.mem_range.mpr (by omega))
  rw [show l-1+1=l by omega] at yes
  obtain ⟨j,hj,hit⟩ := last_ok x cl (fun p pp ↦ (ff p pp).1) 8 _ ins yes
  rcases hit with ⟨sd,dd,uu,kk,aa,ls,ww,vv,zl,zh⟩
  have vv' := (ff x ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩).2
  have eq:=smallD sd
  rw [eq] at dd uu zh
  have ueq : u=field rows j 1 := Nat.eq_of_mul_eq_mul_left hd uu
  have mb : m≤maxM G d (d*u) k l := by unfold maxM;omega
  exact Or.inr ⟨j,hj,dd,ueq,kk,aa,ls,ww.trans wmin,vv'.trans vv,zl.trans_le hz,mb.trans_eq zh.symm⟩
private theorem useMultiTables {G pos nr neg nn rows rn : ℕ}
    (bounds : G≤4730) (part : partition pos nr neg nn nr ⟨1,1,1,1⟩=true)
    (cost : ∀ D, 2≤D → D≤5 → checkCost G D neg nn rows rn=true)
    (d u k a m o w l s : ℕ) (hd : 0<d) (two : 2≤d) (hu : 0<u) (hk : 0<k) (ha : 0<a)
    (hz : start k a≤m) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l)
    (live : 0<Fintype.card (layer w l s)) (sg : signer d u k a w l s o≤10000000)
    (sm : size d (d*u) k m l<G) (cd : 40*size d (d*u) k m l≤189168)
    (gas : affine (size d (d*u) k m l) (verifier d u k m w l s) m a≤189168) :
    covers pos nr ⟨d*u,k,a,1⟩ ∨ ∃ i<rn, covered rows i d u k a m w l s := by
  let D:=min d 5
  have dpos : 0<D := by dsimp [D];omega
  have dlow : D≤d := min_le_left _ _
  have dhigh : D≤5 := min_le_right _ _
  have smallD (h : D<5) : D=d := by dsimp [D] at *;omega
  let x : Pt := ⟨d*u,k,a,1⟩
  have in0 : dom ⟨1,1,1,1⟩ x := ⟨Nat.mul_pos hd hu,hk,ha,le_rfl⟩
  rcases partition_ok x nr le_rfl _ in0 part with ok|⟨i,hi,ins⟩
  · exact Or.inl ok
  have B : 32+4*d+16*(d*u+k+m+d*l)<G := sm
  have dl := Nat.mul_le_mul_right l dlow
  have ll : l≤G/(16*D) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).2
    rw [show l*(16*D)=16*(D*l) by ring]
    omega
  have ll' : l≤296 := by
    have : 1*l≤d*l := Nat.mul_le_mul_right l hd
    omega
  have wmin:=minw hl ll' cap
  have hh (p : Pt) (pp : dom p x) : heightStep D p≤u := by
    by_cases lt : D<5
    · have press : p.h≤D*u := by simpa only [smallD lt,x] using pp.1
      simp only [heightStep,if_pos lt]
      apply Nat.lt_succ_iff.mp
      apply (Nat.div_lt_iff_lt_mul dpos).2
      rw [Nat.succ_mul,Nat.mul_comm u D]
      omega
    · simp only [heightStep,if_neg lt];omega
  have cl (p : Pt) (pp : dom p x) : dom (adjust D p) x := by
    exact ⟨max_le pp.1 (Nat.mul_le_mul dlow (hh p pp)),pp.2.1,pp.2.2.1,
      pp.2.2.2⟩
  have ff (p : Pt) (pp : dom p x) :=
    fit dpos dlow (hh p pp) pp.1 pp.2.1 pp.2.2.1 pp.2.2.2 wmin hl hw live sg hz sm cd gas
  have ct:=List.all_eq_true.mp (cost D (le_min two (by decide)) dhigh) i (List.mem_range.mpr hi)
  have yes:=List.all_eq_true.mp ct (l-1) (List.mem_range.mpr (by omega))
  rw [show l-1+1=l by omega] at yes
  obtain ⟨j,hj,hit⟩ := last_ok x cl (fun p pp ↦ (ff p pp).1) 8 _ ins yes
  rcases hit with ⟨sd,dd,uu,kk,aa,ls,ww,vv,zl,zh⟩
  have vv' := (ff x ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩).2
  have eq:=smallD sd
  rw [eq] at dd uu zh
  have ueq : u=field rows j 1 := Nat.eq_of_mul_eq_mul_left hd uu
  have mb : m≤maxM G d (d*u) k l := by unfold maxM;omega
  exact Or.inr ⟨j,hj,dd,ueq,kk,aa,ls,ww.trans wmin,vv'.trans vv,zl.trans_le hz,mb.trans_eq zh.symm⟩
private theorem part16 : partition boxes16 54 neg16 69 54 ⟨1,1,1,1⟩=true := by decide +kernel
private theorem cost16_1 : checkCost 2980 1 neg16 69 rows16 25=true := by decide +kernel
private theorem cost16_2 : checkCost 2980 2 neg16 69 rows16 25=true := by decide +kernel
private theorem cost16_3 : checkCost 2980 3 neg16 69 rows16 25=true := by decide +kernel
private theorem cost16_4 : checkCost 2980 4 neg16 69 rows16 25=true := by decide +kernel
private theorem cost16_5 : checkCost 2980 5 neg16 69 rows16 25=true := by decide +kernel
private theorem cost16 (D : ℕ) (hl : 0<D) (hh : D≤5) : checkCost 2980 D neg16 69 rows16 25=true := by
  interval_cases D
  · exact cost16_1
  · exact cost16_2
  · exact cost16_3
  · exact cost16_4
  · exact cost16_5
private theorem part20 : partition boxes20 58 neg20 72 58 ⟨1,1,1,1⟩=true := by decide +kernel
private theorem cost20_1 : checkCost 3544 1 neg20 72 rows20 73=true := by decide +kernel
private theorem cost20_2 : checkCost 3544 2 neg20 72 rows20 73=true := by decide +kernel
private theorem cost20_3 : checkCost 3544 3 neg20 72 rows20 73=true := by decide +kernel
private theorem cost20_4 : checkCost 3544 4 neg20 72 rows20 73=true := by decide +kernel
private theorem cost20_5 : checkCost 3544 5 neg20 72 rows20 73=true := by decide +kernel
private theorem cost20 (D : ℕ) (hl : 0<D) (hh : D≤5) : checkCost 3544 D neg20 72 rows20 73=true := by
  interval_cases D
  · exact cost20_1
  · exact cost20_2
  · exact cost20_3
  · exact cost20_4
  · exact cost20_5
private theorem partSingle : partition boxesSingle 48 negSingle 58 48 ⟨1,1,1,1⟩=true := by decide +kernel
private theorem costSingle_1 : checkCost 4730 1 negSingle 58 rowsSingle 0=true := by decide +kernel
private theorem costSingle (D : ℕ) (h : D=1) : checkCost 4730 D negSingle 58 rowsSingle 0=true := by subst D; exact costSingle_1
private theorem partMulti : partition boxesMulti 52 negMulti 68 52 ⟨1,1,1,1⟩=true := by decide +kernel
private theorem costMulti_2 : checkCost 3016 2 negMulti 68 rowsMulti 23=true := by decide +kernel
private theorem costMulti_3 : checkCost 3016 3 negMulti 68 rowsMulti 23=true := by decide +kernel
private theorem costMulti_4 : checkCost 3016 4 negMulti 68 rowsMulti 23=true := by decide +kernel
private theorem costMulti_5 : checkCost 3016 5 negMulti 68 rowsMulti 23=true := by decide +kernel
private theorem costMulti (D : ℕ) (hl : 2≤D) (hh : D≤5) : checkCost 3016 D negMulti 68 rowsMulti 23=true := by
  interval_cases D
  · exact costMulti_2
  · exact costMulti_3
  · exact costMulti_4
  · exact costMulti_5

def target : Option Bool → ℕ | none => 3016 | some false => 2980 | some true => 3544
def countRows : Option Bool → ℕ | none => 23 | some false => 25 | some true => 73
def boxes : Option Bool → ℕ | none => boxesMulti | some false => boxes16 | some true => boxes20
def countBoxes : Option Bool → ℕ | none => 52 | some false => 54 | some true => 58
def rows : Option Bool → ℕ | none => rowsMulti | some false => rows16 | some true => rows20
def power : Option Bool → ℕ | some true => 20 | _ => 16

theorem geometry (high : Option Bool) (d u k a m o w l s : ℕ)
    (hd : 0<d) (multi : high=none → 2≤d) (hu : 0<u) (hk : 0<k) (ha : 0<a) (hz : start k a≤m)
    (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l) (live : 0<Fintype.card (layer w l s))
    (sg : signer d u k a w l s o≤10000000)
    (sm : size d (d*u) k m l<target high) (cd : 40*size d (d*u) k m l≤189168)
    (gas : affine (size d (d*u) k m l) (verifier d u k m w l s) m a≤189168) :
    covers (boxes high) (countBoxes high) ⟨d*u,k,a,1⟩ ∨
    ∃ i<countRows high, covered (rows high) i d u k a m w l s := by
  rcases high with _|high
  · exact useMultiTables (by decide) partMulti costMulti d u k a m o w l s hd (multi rfl) hu hk ha hz hl hw cap live sg sm cd gas
  · cases high
    · exact useTables (by decide) part16 cost16 d u k a m o w l s hd hu hk ha hz hl hw cap live sg sm cd gas
    · exact useTables (by decide) part20 cost20 d u k a m o w l s hd hu hk ha hz hl hw cap live sg sm cd gas

theorem geometrySingle (u k a m o w l s : ℕ)
    (hu : 0<u) (hk : 0<k) (ha : 0<a) (hz : start k a≤m)
    (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l) (live : 0<Fintype.card (layer w l s))
    (sg : signer 1 u k a w l s o≤10000000)
    (sm : size 1 (1*u) k m l<4730) (cd : 40*size 1 (1*u) k m l≤189168)
    (gas : affine (size 1 (1*u) k m l) (verifier 1 u k m w l s) m a≤189168) :
    covers boxesSingle 48 ⟨1*u,k,a,1⟩ := by
  rcases useSingleTables (by decide) partSingle costSingle 1 u k a m o w l s
      (by decide) rfl hu hk ha hz hl hw cap live sg sm cd gas with h|⟨_,hi,_⟩
  · exact h
  · omega
end GasOnlyContour

end
section
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace GasOnlyRisk
open GasOnlyContour
private def cut (packed i : ℕ) := packed/(128^i)%128
private def test (p box witness i : ℕ) :=
  let c := cut witness i
  c=0 || PorsCut.valid p (coord box i 0) (coord box i 1) (coord box i 2) c
private theorem sparse {p b w n i : ℕ} (hi : i<n) (hc : cut w i≠0)
    (whole : (List.range n).all (test p b w)=true) :
    1/(2:ℚ)^128<PorsOrder.expectation p (coord b i 0) (coord b i 1) (coord b i 2) := by
  apply PorsCut.exact_bad _ _ _ _ (cut w i)
  have ok := (List.all_eq_true.mp whole) i (List.mem_range.mpr hi)
  simpa [test,hc] using ok
private def cs16 : ℕ := 0x131a244070c1420408101c3870e14284080c183060c183060c183060c18306081000024303060810004101110608105
private theorem checked16 : (List.range 54).all (test 16 boxes16 cs16)=true := by decide +kernel
theorem box16 (i : ℕ) (hi : i<54) :
    1/(2:ℚ)^128<PorsOrder.expectation 16 (coord boxes16 i 0) (coord boxes16 i 1) (coord boxes16 i 2) := by
  by_cases zero : cut cs16 i=0
  · have dense : ∀ j : Fin 54, cut cs16 j=0 → j.val=8 ∨ j.val=15 ∨ j.val=16 := by decide +kernel
    rcases dense ⟨i,hi⟩ zero with eq | eq | eq
    · have x : i=8 := eq
      subst i
      exact PorsCut.at_tail 16 6 12 18 512 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=15 := eq
      subst i
      exact PorsCut.at_tail 16 6 21 14 512 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=16 := eq
      subst i
      exact PorsCut.at_tail 16 11 12 14 16 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
  · exact sparse hi zero checked16
private def cs20 : ℕ := 0x1bb666b94a31c203850a14284081020408102040810203060c183060c183060c1830608102040000000000000c101030410102
private theorem checked20 : (List.range 58).all (test 20 boxes20 cs20)=true := by decide +kernel
theorem box20 (i : ℕ) (hi : i<58) :
    1/(2:ℚ)^128<PorsOrder.expectation 20 (coord boxes20 i 0) (coord boxes20 i 1) (coord boxes20 i 2) := by
  by_cases zero : cut cs20 i=0
  · have dense : ∀ j : Fin 58, cut cs20 j=0 → j.val=8 ∨ j.val=9 ∨ j.val=10 ∨ j.val=11 ∨ j.val=12 ∨ j.val=13 ∨ j.val=14 := by decide +kernel
    rcases dense ⟨i,hi⟩ zero with eq | eq | eq | eq | eq | eq | eq
    · have x : i=8 := eq
      subst i
      exact PorsCut.at_tail 20 8 21 16 2048 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=9 := eq
      subst i
      exact PorsCut.at_tail 20 9 12 17 1024 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=10 := eq
      subst i
      exact PorsCut.at_tail 20 12 11 18 128 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=11 := eq
      subst i
      exact PorsCut.at_tail 20 12 15 14 128 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=12 := eq
      subst i
      exact PorsCut.at_tail 20 13 10 18 64 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=13 := eq
      subst i
      exact PorsCut.at_tail 20 14 20 11 32 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=14 := eq
      subst i
      exact PorsCut.at_tail 20 16 8 18 8 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
  · exact sparse hi zero checked20
private def csSingle : ℕ := 0x6ed99ae528c7080e1428508102040810203060c183060c183060c183060c182040810200000000000e80
private theorem checkedSingle : (List.range 48).all (test 20 boxesSingle csSingle)=true := by decide +kernel
theorem boxSingle (i : ℕ) (hi : i<48) :
    1/(2:ℚ)^128<PorsOrder.expectation 20 (coord boxesSingle i 0) (coord boxesSingle i 1) (coord boxesSingle i 2) := by
  by_cases zero : cut csSingle i=0
  · have dense : ∀ j : Fin 48, cut csSingle j=0 → j.val=0 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 ∨ j.val=5 ∨ j.val=6 ∨ j.val=7 := by decide +kernel
    rcases dense ⟨i,hi⟩ zero with eq | eq | eq | eq | eq | eq | eq
    · have x : i=0 := eq
      subst i
      exact PorsCut.at_tail 20 15 123 4 16 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=2 := eq
      subst i
      exact PorsCut.at_tail 20 8 21 16 2048 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=3 := eq
      subst i
      exact PorsCut.at_tail 20 9 12 17 1024 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=4 := eq
      subst i
      exact PorsCut.at_tail 20 12 11 18 128 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=5 := eq
      subst i
      exact PorsCut.at_tail 20 12 15 14 128 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=6 := eq
      subst i
      exact PorsCut.at_tail 20 13 10 18 64 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=7 := eq
      subst i
      exact PorsCut.at_tail 20 16 8 18 8 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
  · exact sparse hi zero checkedSingle
private def csMulti : ℕ := 0x4c4870c14204080e1c3870a142840810183060c183060c183060c183060c1020408100000c182060c103040c102
private theorem checkedMulti : (List.range 52).all (test 16 boxesMulti csMulti)=true := by decide +kernel
theorem boxMulti (i : ℕ) (hi : i<52) :
    1/(2:ℚ)^128<PorsOrder.expectation 16 (coord boxesMulti i 0) (coord boxesMulti i 1) (coord boxesMulti i 2) := by
  by_cases zero : cut csMulti i=0
  · have dense : ∀ j : Fin 52, cut csMulti j=0 → j.val=11 ∨ j.val=12 := by decide +kernel
    rcases dense ⟨i,hi⟩ zero with eq | eq
    · have x : i=11 := eq
      subst i
      exact PorsCut.at_tail 16 6 12 17 512 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=12 := eq
      subst i
      exact PorsCut.at_tail 16 6 21 14 512 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
  · exact sparse hi zero checkedMulti
end GasOnlyRisk

end
section
open PorsRadix
namespace PorsGasOnly

private def rowRaw (rows i : ℕ) :=
  let get := GasOnlyContour.field rows i
  1+get 2+get 8+get 0*(get 6+2)+get 0*get 1

private theorem rawTable (mode : Option Bool) :
    (List.range (GasOnlyContour.countRows mode)).all
      (fun i ↦ decide (rowRaw (GasOnlyContour.rows mode) i≤450))=true := by
  rcases mode with _|high
  · decide +kernel
  · cases high <;> decide +kernel

private theorem rawFromRow {mode : Option Bool} {d u k a m w l s : ℕ}
    (yes : ∃ i<GasOnlyContour.countRows mode,
      GasOnlyContour.covered (GasOnlyContour.rows mode) i d u k a m w l s) :
    verifier d u k m w l s≤450 := by
  obtain ⟨i,hi,dd,uu,kk,_,_,_,v,_,mm⟩ := yes
  have checked := of_decide_eq_true (List.all_eq_true.mp (rawTable mode) i (List.mem_range.mpr hi))
  dsimp only [rowRaw] at checked
  rw [←dd,←uu,←kk] at checked
  have gap := Nat.mul_le_mul_left d (Nat.add_le_add_right v 2)
  unfold verifier
  omega

private theorem gasLower {d u k a w l s m t : ℕ} (hk : 0<k)
    (heightOf : CalibratedFloor.heightOf k a t)
    (gas : CalibratedFloor.price (bytes d u k m l) (verifier d u k m w l s+m+5*t+26)≤189168) :
    40*GasOnlyContour.size d (d*u) k m l≤189168 ∧
    GasOnlyContour.affine (GasOnlyContour.size d (d*u) k m l) (verifier d u k m w l s) m a≤189168 := by
  have same : GasOnlyContour.size d (d*u) k m l=bytes d u k m l := by
    unfold GasOnlyContour.size bytes
    ring
  rw [same]
  exact ⟨(le_max_left _ _).trans gas,
    (CalibratedFloor.calibrated_dominates (bytes d u k m l) (verifier d u k m w l s) m k a t hk heightOf).trans gas⟩

theorem lowerMode (mode : Option Bool) (d u k a w l s m t : ℕ)
    (hd : 0<d) (multi : mode=none → 2≤d) (hu : 0<u) (hk : 0<k) (ha : 0<a) (hw : 2≤w) (hl : 0<l)
    (cap : 2^128≤w^l) (live : 0<Fintype.card (layer w l s))
    (ch : PorsModel.choice (PorsModel.tree k a) d u k a w l s m)
    (sg : signer d u k a w l s (PorsModel.cost (PorsModel.tree k a) k a m)≤10000000)
    (heightOf : CalibratedFloor.heightOf k a t)
    (safe : PorsOrder.expectation (GasOnlyContour.power mode) (d*u) k a≤1/(2:ℚ)^128)
    (gas : CalibratedFloor.price (bytes d u k m l) (verifier d u k m w l s+m+5*t+26)≤189168) :
    GasOnlyContour.target mode≤bytes d u k m l := by
  by_contra! small
  have same : GasOnlyContour.size d (d*u) k m l=bytes d u k m l := by
    unfold GasOnlyContour.size bytes
    ring
  have gs := gasLower hk heightOf gas
  rcases GasOnlyContour.geometry mode d u k a m _ w l s hd multi hu hk ha ch.1 hl (by omega)
      cap live sg (same ▸ small) gs.1 gs.2 with ⟨i,hi,hh,kk,aa,_⟩|yes
  · have base : 1/(2:ℚ)^128<PorsOrder.expectation (GasOnlyContour.power mode)
      (GasOnlyContour.coord (GasOnlyContour.boxes mode) i 0)
      (GasOnlyContour.coord (GasOnlyContour.boxes mode) i 1)
      (GasOnlyContour.coord (GasOnlyContour.boxes mode) i 2) := by
      rcases mode with _|high
      · exact GasOnlyRisk.boxMulti i hi
      · cases high
        · exact GasOnlyRisk.box16 i hi
        · exact GasOnlyRisk.box20 i hi
    exact not_lt_of_ge safe (base.trans_le (PorsOrder.risk_antitone _ _ _ _ _ _ _ hk hh kk aa))
  · apply not_lt_of_ge _ small
    exact PorsGasBytes.lowerMode mode d u k a w l s m t hd multi hu hk ha hw hl cap live ch sg
      (rawFromRow yes) heightOf safe gas

theorem lower (high : Bool) (d u k a w l s m t : ℕ)
    (hd : 0<d) (hu : 0<u) (hk : 0<k) (ha : 0<a) (hw : 2≤w) (hl : 0<l)
    (cap : 2^128≤w^l) (live : 0<Fintype.card (layer w l s))
    (ch : PorsModel.choice (PorsModel.tree k a) d u k a w l s m)
    (sg : signer d u k a w l s (PorsModel.cost (PorsModel.tree k a) k a m)≤10000000)
    (heightOf : CalibratedFloor.heightOf k a t)
    (safe : PorsOrder.expectation (if high then 20 else 16) (d*u) k a≤1/(2:ℚ)^128)
    (gas : CalibratedFloor.price (bytes d u k m l) (verifier d u k m w l s+m+5*t+26)≤189168) :
    (if high then 3544 else 2980)≤bytes d u k m l := by
  cases high
  · exact lowerMode (some false) d u k a w l s m t hd (by simp) hu hk ha hw hl cap live ch sg heightOf safe gas
  · exact lowerMode (some true) d u k a w l s m t hd (by simp) hu hk ha hw hl cap live ch sg heightOf safe gas

theorem multi16 (d u k a w l s m t : ℕ)
    (two : 2≤d) (hu : 0<u) (hk : 0<k) (ha : 0<a) (hw : 2≤w) (hl : 0<l)
    (cap : 2^128≤w^l) (live : 0<Fintype.card (layer w l s))
    (ch : PorsModel.choice (PorsModel.tree k a) d u k a w l s m)
    (sg : signer d u k a w l s (PorsModel.cost (PorsModel.tree k a) k a m)≤10000000)
    (heightOf : CalibratedFloor.heightOf k a t)
    (safe : PorsOrder.expectation 16 (d*u) k a≤1/(2:ℚ)^128)
    (gas : CalibratedFloor.price (bytes d u k m l) (verifier d u k m w l s+m+5*t+26)≤189168) :
    3016≤bytes d u k m l :=
  lowerMode none d u k a w l s m t (by omega) (fun _ ↦ two) hu hk ha hw hl cap live ch sg heightOf safe gas

theorem single20 (u k a w l s m t : ℕ)
    (hu : 0<u) (hk : 0<k) (ha : 0<a) (hw : 2≤w) (hl : 0<l)
    (cap : 2^128≤w^l) (live : 0<Fintype.card (layer w l s))
    (ch : PorsModel.choice (PorsModel.tree k a) 1 u k a w l s m)
    (sg : signer 1 u k a w l s (PorsModel.cost (PorsModel.tree k a) k a m)≤10000000)
    (heightOf : CalibratedFloor.heightOf k a t)
    (safe : PorsOrder.expectation 20 u k a≤1/(2:ℚ)^128)
    (gas : CalibratedFloor.price (bytes 1 u k m l) (verifier 1 u k m w l s+m+5*t+26)≤189168) : False := by
  have gs := gasLower hk heightOf gas
  have small : GasOnlyContour.size 1 (1*u) k m l<4730 := by have := gs.1; omega
  obtain ⟨i,hi,hh,kk,aa,_⟩ := GasOnlyContour.geometrySingle u k a m _ w l s hu hk ha ch.1 hl
    (by omega) cap live sg small gs.1 gs.2
  simp only [one_mul] at hh
  exact not_lt_of_ge safe ((GasOnlyRisk.boxSingle i hi).trans_le
    (PorsOrder.risk_antitone 20 _ _ _ _ _ _ hk hh kk aa))
end PorsGasOnly

end

section
open Finset
open PorsOctopus PorsCdf PorsCapacity PorsBaseAux PorsModel

set_option maxRecDepth 10000

namespace FastOctopus

open PorsOctopus

def low (n bits : ℕ) := n &&& (2^bits - 1)

theorem low_eq_mod (n bits : ℕ) : low n bits = n % 2^bits :=
  Nat.and_two_pow_sub_one_eq_mod n bits

def join (B bits left right : ℕ) :=
  low (left*right + B*(left+right)) bits

def perfect (B X bits : ℕ) : ℕ → ℕ
  | 0 => low X bits
  | h+1 =>
    let s := perfect B X bits h
    join B bits s s

theorem perfect_eq (B X bits h : ℕ) :
    perfect B X bits h = PorsOctopus.perfect B X (2^bits) h := by
  induction h with
  | zero => simp only [perfect,PorsOctopus.perfect,low_eq_mod]
  | succ h ih =>
    simp only [perfect,PorsOctopus.perfect,ih,join,PorsOctopus.join,low_eq_mod]

def pack (B X bits : ℕ) : Shape → ℕ
  | .leaf => low X bits
  | .fork L R => join B bits (pack B X bits L) (pack B X bits R)

theorem pack_eq (B X bits : ℕ) (T : Shape) :
    pack B X bits T = PorsOctopus.pack B X (2^bits) T := by
  induction T with
  | leaf => simp only [pack,PorsOctopus.pack,low_eq_mod]
  | fork L R hl hr =>
    simp only [pack,PorsOctopus.pack,hl,hr,join,PorsOctopus.join,low_eq_mod]

theorem pack_full (B X bits h : ℕ) : pack B X bits (full h) = perfect B X bits h := by
  rw [pack_eq,perfect_eq,PorsOctopus.pack_full]

def decoded (x bits stride k first last : ℕ) :=
  let z := x >>> (bits*stride*k)
  (low z (bits*(first+1)) % (2^bits-1),
    low (z >>> (bits*(first+1))) (bits*(last-first)))

theorem decoded_eq (x bits stride k first last : ℕ) :
    decoded x bits stride k first last =
      let b := 2^bits
      let z := x / (b^stride)^k
      (z % b^(first+1) % (b-1), z / b^(first+1) % b^(last-first)) := by
  simp only [decoded,Nat.shiftRight_eq_div_pow,low_eq_mod,←pow_mul]

end FastOctopus

namespace SingleCdf

/-- Earlier cutoffs have fewer acceptable subsets and require at least as
    many expected trials, with the source convention of rounding upward. -/
theorem earlier {k a m j : ℕ} (le : m ≤ j)
    (live : 0 < count (tree k a) k m) :
    cost (tree k a) k a j ≤ cost (tree k a) k a m := by
  let n := binom (k*2^a) k
  have pos : 0 < n := by
    rw [show n=(k*2^a).choose k by rw [Nat.choose_eq_descFactorial_div_factorial];rfl]
    exact Nat.choose_pos (Nat.le_mul_of_pos_right _ (by positivity))
  have form (v : ℕ) (hv : 0 < v) : (n+v-1)/v=(n-1)/v+1 := by
    rw [show n+v-1=n-1+v by omega,Nat.add_div_right _ hv]
  have mono := counts_mono (tree k a) k le
  unfold cost
  rw [form _ (live.trans_le mono),form _ live]
  exact Nat.add_le_add_right (Nat.div_le_div_left mono live) 1

private theorem evaluated (k a j c L : ℕ) (h : count (tree k a) k j=c)
    (v : (binom (k*2^a) k+c-1)/c=L) : cost (tree k a) k a j=L := by
  unfold cost
  rw [h]
  exact v

/-- A right-hand digit window and its cumulative starting count suffice to
    recover every cumulative count in the window. -/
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

end SingleCdf

namespace SingleUpper
open Finset PorsMonotone

namespace GasMoment

private theorem total (q : ℕ) (p : ℚ) : average q p (fun _ ↦ 1)=1 := by
  induction q with
  | zero => simp [average,PorsMonotone.mass]
  | succ q ih => rw [avg_step,ih]; ring

private theorem avg_add (q : ℕ) (p : ℚ) (f g : ℕ → ℚ) :
    average q p (fun r ↦ f r+g r)=average q p f+average q p g := by
  simp only [average,mul_add,sum_add_distrib]

theorem chooseMoment (q j : ℕ) (p : ℚ) :
    average q p (fun r ↦ (r.choose j : ℚ))=q.choose j*p^j := by
  induction q generalizing j with
  | zero => simp [average,PorsMonotone.mass]; cases j <;> simp [Nat.choose]
  | succ q ih =>
    cases j with
    | zero => simpa using total (q+1) p
    | succ j =>
      rw [avg_step]
      simp only [Nat.choose_succ_succ,Nat.cast_add]
      rw [avg_add,ih,ih,pow_succ]
      ring

def moment (q k : ℕ) (p : ℚ) : ℚ :=
  ∑ j ∈ range (k+1), (k.stirlingSecond j : ℚ)*j.factorial*q.choose j*p^j

theorem exactMoment (q k : ℕ) (p : ℚ) :
    average q p (fun r ↦ (r:ℚ)^k) = moment q k p := by
  have atR (r : ℕ) : (r:ℚ)^k =
      ∑ j ∈ range (k+1), (k.stirlingSecond j:ℚ)*j.factorial*r.choose j := by
    exact_mod_cast (by
      rw [Nat.pow_eq_sum_stirlingSecond_mul_descFactorial]
      simp only [Nat.descFactorial_eq_factorial_mul_choose,Nat.mul_assoc]
      : r^k = ∑ j ∈ range (k+1), k.stirlingSecond j*j.factorial*r.choose j)
  unfold average moment
  simp_rw [atR,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have localMoment := chooseMoment q j p
  unfold average at localMoment
  calc
    _ = ((k.stirlingSecond j : ℚ)*j.factorial)*
        ∑ r ∈ range (q+1), PorsMonotone.mass q r p*r.choose j := by
      rw [mul_sum];apply sum_congr rfl;intro r _;ring
    _ = _ := by rw [localMoment];ring

private theorem avg_scale (q : ℕ) (p c : ℚ) (f : ℕ → ℚ) :
    average q p (fun r ↦ f r*c) = average q p f*c := by
  unfold average
  rw [sum_mul]
  apply sum_congr rfl
  intro r _
  ring

theorem pors_upper (q h k a : ℕ) :
    let t := k*2^a
    let p := 1/(2:ℚ)^h
    average q p (fun r ↦ ((min (r*k) t).choose k : ℚ)) / t.choose k ≤
      moment q k p * k^k /(k.factorial * (t.choose k:ℚ)) := by
  intro t p
  have hpos : (0:ℚ)<t.choose k := by
    exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_right k (by positivity))
  have nn : 0≤p := by dsimp [p]; positivity
  have small : p≤1 := by
    exact (one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num) : (1:ℚ)≤2^h)).trans_eq (by norm_num)
  have main := pointwise nn small q
    (f:=fun r ↦ ((min (r*k) t).choose k : ℚ) * k.factorial)
    (g:=fun r ↦ (r:ℚ)^k * k^k) (by
      intro r
      exact_mod_cast (by
        rw [Nat.mul_comm _ k.factorial,←Nat.descFactorial_eq_factorial_mul_choose,←Nat.mul_pow]
        exact (Nat.descFactorial_le_pow ..).trans (Nat.pow_le_pow_left (min_le_left ..) _)
        : (min (r*k) t).choose k * k.factorial ≤ r^k*k^k))
  rw [avg_scale,avg_scale,exactMoment] at main
  have fact : (0:ℚ)<k.factorial := by positivity
  rw [div_le_div_iff₀ hpos (mul_pos fact hpos)]
  exact (by simpa [mul_assoc] using mul_le_mul_of_nonneg_right main hpos.le)

end GasMoment

open Finset PorsDecode

namespace GasWitness

def words (w l s : ℕ) :=
  Fintype.card {x : Fin l → Fin w // ∑ i, (x i).val = s}

private theorem indicator (xs : List ℕ) (s : ℕ) :
    (xs.map (fun x ↦ if x=s then 1 else 0)).sum = (bucket s 1 xs).length := by
  unfold bucket
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x=s
    · subst x; simp [ih,Nat.add_comm]
    · by_cases h1 : s≤x
      · have h2 : ¬x≤s := by omega
        simp [h,h1,h2,ih]
      · simp [h,h1,ih]

theorem wordValue (w l s : ℕ) (hc : w^l<2^160-1) :
    words w l s = (((∑ d : Fin w,(2^160)^d.val)^l / (2^160)^s)
      % (2^160)) % (2^160-1) := by
  classical
  let W := Fin l → Fin w
  let e := (Fintype.equivFin W).symm
  let f := fun x : W ↦ ∑ j, (x j).val
  let xs := List.ofFn (fun i ↦ f (e i))
  have sum (g : ℕ→ℕ) : (xs.map g).sum = ∑ x : W, g (f x) := by
    rw [← e.sum_comp (fun x ↦ g (f x))]
    simp [xs,List.map_ofFn,List.sum_ofFn]
  have co : words w l s = (bucket s 1 xs).length := by
    rw [words,Fintype.card_subtype,Finset.card_filter,←indicator,sum]
  have val : value (2^160) xs=(∑ d : Fin w,(2^160)^d.val)^l := by
    rw [value,sum]
    have eq := Fintype.prod_sum (fun _ : Fin l ↦ fun d : Fin w ↦ (2^160:ℕ)^d.val)
    simpa [f,W,Finset.prod_pow_eq_pow_sum] using eq.symm
  have sz (L U : ℕ) : (bucket L U xs).length ≤ w^l := by
    have h := List.length_filter_le (fun j : ℕ ↦ decide (L≤j ∧ j<L+U)) xs
    simpa [bucket,xs,W] using h
  have hd := decode (B:=2^160) (L:=s) (U:=1) (cut:=0) (by decide) xs
    (dvd_zero _) (by have := sz 0 s;omega) ((sz s 1).trans_lt hc)
  simpa only [co,val,pow_one,Nat.mod_zero] using hd.symm

end GasWitness

end SingleUpper

open SingleUpper

open Finset PorsMonotone
namespace ExactNine
def falling (r : ℚ) : ℕ → ℚ
  | 0 => 1
  | j+1 => (r-j)*falling r j

theorem falling_cast (n j : ℕ) (h : j≤n) : (n.descFactorial j : ℚ) = falling n j := by
  induction j with
  | zero => simp [falling]
  | succ j ih =>
    simp only [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by omega : j≤n),falling,ih (by omega)]

theorem choose_falling (n j : ℕ) (h : j≤n) :
    (n.choose j : ℚ) = falling n j/(j.factorial:ℚ) := by
  apply (eq_div_iff (by positivity : (j.factorial:ℚ)≠0)).2
  rw [← falling_cast _ _ h]
  exact_mod_cast ((Nat.mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose n j).symm)

def poly (r : ℕ) : ℚ := (r.choose 1:ℚ)*1 + (r.choose 2:ℚ)*48618 + (r.choose 3:ℚ)*4540968 + (r.choose 4:ℚ)*75687696 + (r.choose 5:ℚ)*461828790 + (r.choose 6:ℚ)*1320099444 + (r.choose 7:ℚ)*1919564892 + (r.choose 8:ℚ)*1377495072 + (r.choose 9:ℚ)*387420489

theorem identity (r : ℕ) : ((r*9).choose 9:ℚ) = poly r := by
  by_cases hr : r<9
  · interval_cases r <;> simp only [poly,Nat.choose_eq_descFactorial_div_factorial] <;> decide +kernel
  unfold poly
  rw [choose_falling (r*9) 9 (by omega),choose_falling r 1 (by omega),choose_falling r 2 (by omega),choose_falling r 3 (by omega),choose_falling r 4 (by omega),choose_falling r 5 (by omega),choose_falling r 6 (by omega),choose_falling r 7 (by omega),choose_falling r 8 (by omega),choose_falling r 9 (by omega)]
  norm_num [falling,Nat.factorial]
  ring

private theorem avg_add (q : ℕ) (p : ℚ) (f g : ℕ → ℚ) :
    average q p (fun r ↦ f r+g r)=average q p f+average q p g := by
  simp only [average,mul_add,sum_add_distrib]
private theorem avg_scale (q : ℕ) (p c : ℚ) (f : ℕ → ℚ) :
    average q p (fun r ↦ f r*c)=average q p f*c := by
  unfold average
  rw [sum_mul]
  apply sum_congr rfl
  intro r _
  ring

def expectation (q : ℕ) (p : ℚ) := ((q.choose 1:ℚ)*p^1)*1 + ((q.choose 2:ℚ)*p^2)*48618 + ((q.choose 3:ℚ)*p^3)*4540968 + ((q.choose 4:ℚ)*p^4)*75687696 + ((q.choose 5:ℚ)*p^5)*461828790 + ((q.choose 6:ℚ)*p^6)*1320099444 + ((q.choose 7:ℚ)*p^7)*1919564892 + ((q.choose 8:ℚ)*p^8)*1377495072 + ((q.choose 9:ℚ)*p^9)*387420489

theorem mean (q : ℕ) (p : ℚ) :
    average q p (fun r ↦ ((r*9).choose 9:ℚ))=expectation q p := by
  simp_rw [identity]
  unfold poly expectation
  simp only [avg_add,avg_scale,GasMoment.chooseMoment]

theorem safe : let p := 1/(2:ℚ)^24
    let t := 9*2^13
    average 65536 p (fun r ↦ ((min (r*9) t).choose 9:ℚ))/(t.choose 9)≤1/(2:ℚ)^128 := by
  intro p t
  have order := pointwise (by norm_num [p] : 0≤p) (by norm_num [p] : p≤1) 65536
    (f:=fun r ↦ ((min (r*9) t).choose 9:ℚ)) (g:=fun r ↦ ((r*9).choose 9:ℚ))
    (fun r ↦ by exact_mod_cast Nat.choose_le_choose 9 (min_le_left (r*9) t))
  rw [mean] at order
  apply (div_le_div_of_nonneg_right order (by positivity)).trans
  simp only [expectation,p,t,Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel
end ExactNine

open PorsOctopus PorsCdf PorsCapacity PorsBaseAux PorsModel PorsRadix
open SingleUpper

namespace GasCapPorsUpper

private def trialPasses (d u k a w l c favorable : ℕ) : Prop :=
  let grind := (w^l+c-1)/c
  let g := 42*(d*(2^u*(l*w+2)-1+grind))+(th l-42)*(d*2^u)
  let trials := (binom (k*2^a) k+favorable-1)/favorable
  0<favorable ∧ 100*(g+42*(3*(k*2^a)-1)+96*trials) <
    111*(g+42*(k-1)*(3*2^a-1)+th (k-1)+96*2^a)

private theorem accepts_eq (d u k a w l s m c favorable : ℕ)
    (word : Fintype.card (layer w l s)=c) (cdf : count (tree k a) k m=favorable) :
    accepts (tree k a) d u k a w l s m ↔ trialPasses d u k a w l c favorable := by
  simp only [accepts,cost,gas,attempts,trialPasses,word,cdf]

private theorem signer_value (d u k a w l s m c favorable : ℕ)
    (word : Fintype.card (layer w l s)=c) (cdf : count (tree k a) k m=favorable) :
    signer d u k a w l s (cost (tree k a) k a m) =
      d*(2^u*(l*w+2)-1+(w^l+c-1)/c)+(3*(k*2^a)-1)+
        2*((binom (k*2^a) k+favorable-1)/favorable) := by
  unfold signer attempts cost
  rw [word,cdf]

private theorem first_acceptance (d u k a w l s m : ℕ)
    (lo : (k-1)*a-22≤m) (hi : m≤(k-1)*a-22+19)
    (live : 0<count (tree k a) k ((k-1)*a-22))
    (accept : accepts (tree k a) d u k a w l s m)
    (prior : m=(k-1)*a-22 ∨ ¬accepts (tree k a) d u k a w l s (m-1)) :
    choice (tree k a) d u k a w l s m := by
  refine ⟨lo,hi,live,Or.inl accept,?_⟩
  intro j jlo jhi ok
  rcases prior with eq|bad
  · omega
  · have hj : j≤m-1 := by omega
    have hc := SingleCdf.earlier hj ok.1
    exact bad ⟨ok.1.trans_le (counts_mono _ _ hj),by have := ok.2; omega⟩

/-- The study's calibrated byte and operation model, excluding transaction base gas. -/
def price (bytes ops : ℕ) :=
  max (40*bytes) (16*bytes+
    (361175811518324500+1942041884816754*ops+5000000000000)/10000000000000)

/-- The tree population lies at or below this power of two and above the previous one. -/
def heightOf (k a t : ℕ) : Prop :=
  k*2^a≤2^t ∧ (t=0 ∨ 2^(t-1)<k*2^a)

/-- Constructive full-word witnesses with exact sizes, work, and calibrated gas. -/
structure Fits (p d u k a w l s m t B S V G : ℕ) : Prop where
  layerCount : 0<d
  layerHeight : 0<u
  fewTimeCount : 0<k
  fewTimeHeight : 0<a
  radix : 2≤w
  length : 0<l
  capacity : 2^128≤w^l
  populationHeight : heightOf k a t
  nonempty : 0<Fintype.card (layer w l s)
  cutoff : choice (tree k a) d u k a w l s m
  accepted : accepts (tree k a) d u k a w l s m
  signerExact : signer d u k a w l s (cost (tree k a) k a m)=S
  signerBudget : S≤10000000
  verifierExact : verifier d u k m w l s=V
  verifierBudget : V≤450
  risk : PorsOrder.expectation p (d*u) k a≤1/(2:ℚ)^128
  sizeExact : bytes d u k m l=B
  gasExact : price B (V+m+5*t+26)=G
  gasBudget : G≤189168

private theorem geometric (B w : ℕ) (hb : 1<B) :
    (∑ d : Fin w, B^d.val)=(B^w-1)/(B-1) := by
  rw [Fin.sum_univ_eq_sum_range (fun d ↦ B^d) w]
  have scaled (n : ℕ) : (∑ d ∈ Finset.range n, B^d)*(B-1)=B^n-1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,Nat.add_mul,ih,pow_succ,Nat.mul_sub_left_distrib,Nat.mul_one]
      have hlo : 0<B^n := by positivity
      have hhi : B^n≤B^n*B := Nat.le_mul_of_pos_right _ (by omega)
      omega
  rw [←scaled w,Nat.mul_div_cancel _ (by omega)]

private def g9_17 : Shape := Shape.fork (Shape.fork (Shape.fork (full 18) (full 17)) (full 18)) (full 19)
private def window_g9_17 : ℕ := 0x9fb06a200000000000000000000000000000000000000000005c0234d000000000000000000000000000000000000000000034b545e40000000000000000000000000000000000000000001e059e0c0000000000000000000000000000

private theorem raw_g9_17 :
    let b : ℕ := 2^200
    let x := b^190
    let z := pack b x (x^(9+1)) g9_17 / x^9
    (z % b^(114+1) % (b-1), z / b^(114+1) % b^(118-114)) =
      (3364940236800263238778741881208277261484032,window_g9_17) := by
  have valueFast :
      FastOctopus.decoded
        (FastOctopus.pack (2^200) ((2^200)^190) (200*190*(9+1)) g9_17)
        200 190 9 114 118 = (3364940236800263238778741881208277261484032,window_g9_17) := by
    simp only [g9_17,FastOctopus.pack,FastOctopus.pack_full]
    decide +kernel
  simp only [FastOctopus.pack_eq,FastOctopus.decoded_eq,←pow_mul] at valueFast ⊢
  exact valueFast

private theorem counts_g9_17 (m : ℕ) (lower : 114≤m) (upper : m≤118) :
    count (tree 9 17) 9 m =
      (3364940236800263238778741881208277261484032 + window_g9_17 % (2^200)^(m-114)) % (2^200-1) := by
  have shape : tree 9 17 = g9_17 := rfl
  rw [shape,←correct g9_17 9 m 190 (2^200) (by simp [g9_17,height,full_height])
    (by omega) (by decide +kernel),readCount,
    SingleCdf.project _ _ 114 118 m (by decide +kernel) lower upper]
  have vals := Prod.mk.inj raw_g9_17
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^200)^(m-114)) % (2^200-1)) vals.1 vals.2

private theorem c_9_17_114 : count (tree 9 17) 9 114=3364940236800263238778741881208277261484032 :=
  (counts_g9_17 114 (by decide) (by decide)).trans (by decide +kernel)

private theorem c_9_17_117 : count (tree 9 17) 9 117=18586824254667499201553732564678306603073536 :=
  (counts_g9_17 117 (by decide) (by decide)).trans (by decide +kernel)

private theorem c_9_17_118 : count (tree 9 17) 9 118=32497708478716516262133498433013263338962944 :=
  (counts_g9_17 118 (by decide) (by decide)).trans (by decide +kernel)


theorem at16 : Fits 16 1 14 9 17 8 43 206 118 21 2980 9997696 239 178569 := by
  have word : Fintype.card (layer 8 43 206)=17144737830330203553126801087441600 :=
    (GasWitness.wordValue 8 43 206 (by decide)).trans (by
      rw [geometric _ _ (by decide)]
      decide +kernel)
  have acceptsM : accepts (tree 9 17) 1 14 9 17 8 43 206 118 := by
    apply (accepts_eq _ _ _ _ _ _ _ _ _ _ word c_9_17_118).mpr
    simp only [trialPasses]; decide +kernel
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by unfold heightOf; decide +kernel,by rw [word]; decide,?_,acceptsM,?_,by decide,by decide,by decide,?_,
    by decide,by decide +kernel,by decide⟩
  · apply first_acceptance 1 14 9 17 8 43 206 118 (by decide) (by decide)
      (by change 0<count (tree 9 17) 9 114; rw [c_9_17_114]; decide) acceptsM
    apply Or.inr
    apply mt (accepts_eq _ _ _ _ _ _ _ _ _ _ word c_9_17_117).mp
    simp only [trialPasses]; decide +kernel
  · rw [signer_value 1 14 9 17 8 43 206 118 _ _ word c_9_17_118]
    decide +kernel
  · apply (GasMoment.pors_upper (2^16) 14 9 17).trans
    simp only [GasMoment.moment,Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel


private def g9_13 : Shape := Shape.fork (Shape.fork (Shape.fork (full 14) (full 13)) (full 14)) (full 15)
private def window_g9_13 : ℕ := 0xc1364c200000000000000000000

private theorem raw_g9_13 :
    let b : ℕ := 2^164
    let x := b^154
    let z := pack b x (x^(9+1)) g9_13 / x^9
    (z % b^(82+1) % (b-1), z / b^(82+1) % b^(83-82)) =
      (303488524140323976175996603736064,window_g9_13) := by
  have valueFast :
      FastOctopus.decoded
        (FastOctopus.pack (2^164) ((2^164)^154) (164*154*(9+1)) g9_13)
        164 154 9 82 83 = (303488524140323976175996603736064,window_g9_13) := by
    simp only [g9_13,FastOctopus.pack,FastOctopus.pack_full]
    decide +kernel
  simp only [FastOctopus.pack_eq,FastOctopus.decoded_eq,←pow_mul] at valueFast ⊢
  exact valueFast

private theorem counts_g9_13 (m : ℕ) (lower : 82≤m) (upper : m≤83) :
    count (tree 9 13) 9 m =
      (303488524140323976175996603736064 + window_g9_13 % (2^164)^(m-82)) % (2^164-1) := by
  have shape : tree 9 13 = g9_13 := rfl
  rw [shape,←correct g9_13 9 m 154 (2^164) (by simp [g9_13,height,full_height])
    (by omega) (by decide +kernel),readCount,
    SingleCdf.project _ _ 82 83 m (by decide +kernel) lower upper]
  have vals := Prod.mk.inj raw_g9_13
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^164)^(m-82)) % (2^164-1)) vals.1 vals.2

private theorem c_9_13_82 : count (tree 9 13) 9 82=303488524140323976175996603736064 :=
  (counts_g9_13 82 (by decide) (by decide)).trans (by decide +kernel)

private theorem c_9_13_83 : count (tree 9 13) 9 83=548413957504506183422573325328384 :=
  (counts_g9_13 83 (by decide) (by decide)).trans (by decide +kernel)


theorem at16hypertree : Fits 16 2 12 9 13 13 35 310 83 17 3016 9509477 341 188273 := by
  have word : Fintype.card (layer 13 35 310)=397222083695735631998507843915005 :=
    (GasWitness.wordValue 13 35 310 (by decide)).trans (by
      rw [geometric _ _ (by decide)]
      decide +kernel)
  have acceptsM : accepts (tree 9 13) 2 12 9 13 13 35 310 83 := by
    apply (accepts_eq _ _ _ _ _ _ _ _ _ _ word c_9_13_83).mpr
    simp only [trialPasses]; decide +kernel
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by unfold heightOf; decide +kernel,by rw [word]; decide,?_,acceptsM,?_,by decide,by decide,by decide,?_,
    by decide,by decide +kernel,by decide⟩
  · apply first_acceptance 2 12 9 13 13 35 310 83 (by decide) (by decide)
      (by change 0<count (tree 9 13) 9 82; rw [c_9_13_82]; decide) acceptsM
    apply Or.inr
    apply mt (accepts_eq _ _ _ _ _ _ _ _ _ _ word c_9_13_82).mp
    simp only [trialPasses]; decide +kernel
  · rw [signer_value 2 12 9 13 13 35 310 83 _ _ word c_9_13_83]
    decide +kernel
  · simpa only [PorsOrder.expectation,show (2:ℕ)^16=65536 by decide,
      show 2*12=24 by decide] using ExactNine.safe


private def g9_14 : Shape := Shape.fork (Shape.fork (Shape.fork (full 15) (full 14)) (full 15)) (full 16)
private def window_g9_14 : ℕ := 0x3744a548000000000000000000000000000000000000fa3c2ec0000000000000000000000

private theorem raw_g9_14 :
    let b : ℕ := 2^173
    let x := b^163
    let z := pack b x (x^(9+1)) g9_14 / x^9
    (z % b^(90+1) % (b-1), z / b^(90+1) % b^(92-90)) =
      (102131648953693871165841193784328192,window_g9_14) := by
  have valueFast :
      FastOctopus.decoded
        (FastOctopus.pack (2^173) ((2^173)^163) (173*163*(9+1)) g9_14)
        173 163 9 90 92 = (102131648953693871165841193784328192,window_g9_14) := by
    simp only [g9_14,FastOctopus.pack,FastOctopus.pack_full]
    decide +kernel
  simp only [FastOctopus.pack_eq,FastOctopus.decoded_eq,←pow_mul] at valueFast ⊢
  exact valueFast

private theorem counts_g9_14 (m : ℕ) (lower : 90≤m) (upper : m≤92) :
    count (tree 9 14) 9 m =
      (102131648953693871165841193784328192 + window_g9_14 % (2^173)^(m-90)) % (2^173-1) := by
  have shape : tree 9 14 = g9_14 := rfl
  rw [shape,←correct g9_14 9 m 163 (2^173) (by simp [g9_14,height,full_height])
    (by omega) (by decide +kernel),readCount,
    SingleCdf.project _ _ 90 92 m (by decide +kernel) lower upper]
  have vals := Prod.mk.inj raw_g9_14
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^173)^(m-90)) % (2^173-1)) vals.1 vals.2

private theorem c_9_14_90 : count (tree 9 14) 9 90=102131648953693871165841193784328192 :=
  (counts_g9_14 90 (by decide) (by decide)).trans (by decide +kernel)

private theorem c_9_14_91 : count (tree 9 14) 9 91=183337577899101592991831407256944640 :=
  (counts_g9_14 91 (by decide) (by decide)).trans (by decide +kernel)

private theorem c_9_14_92 : count (tree 9 14) 9 92=326821890900201289947108204322242560 :=
  (counts_g9_14 92 (by decide) (by decide)).trans (by decide +kernel)


theorem at20 : Fits 20 2 13 9 14 7 46 200 92 18 3544 9779851 284 188370 := by
  have word : Fintype.card (layer 7 46 200)=431304879943343893678260315861944 :=
    (GasWitness.wordValue 7 46 200 (by decide)).trans (by
      rw [geometric _ _ (by decide)]
      decide +kernel)
  have acceptsM : accepts (tree 9 14) 2 13 9 14 7 46 200 92 := by
    apply (accepts_eq _ _ _ _ _ _ _ _ _ _ word c_9_14_92).mpr
    simp only [trialPasses]; decide +kernel
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by unfold heightOf; decide +kernel,by rw [word]; decide,?_,acceptsM,?_,by decide,by decide,by decide,?_,
    by decide,by decide +kernel,by decide⟩
  · apply first_acceptance 2 13 9 14 7 46 200 92 (by decide) (by decide)
      (by change 0<count (tree 9 14) 9 90; rw [c_9_14_90]; decide) acceptsM
    apply Or.inr
    apply mt (accepts_eq _ _ _ _ _ _ _ _ _ _ word c_9_14_91).mp
    simp only [trialPasses]; decide +kernel
  · rw [signer_value 2 13 9 14 7 46 200 92 _ _ word c_9_14_92]
    decide +kernel
  · apply (GasMoment.pors_upper (2^20) 26 9 14).trans
    simp only [GasMoment.moment,Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel


theorem witnesses :
    Fits 16 1 14 9 17 8 43 206 118 21 2980 9997696 239 178569 ∧
    Fits 16 2 12 9 13 13 35 310 83 17 3016 9509477 341 188273 ∧
    Fits 20 2 13 9 14 7 46 200 92 18 3544 9779851 284 188370 :=
  ⟨at16,at16hypertree,at20⟩

end GasCapPorsUpper

end

namespace ForsSide
set_option maxHeartbeats 0
set_option maxRecDepth 100000
section

open Finset

namespace PorsRadix

abbrev layer (w l s : ℕ) := {x : Fin l → Fin w // ∑ i, (x i).val = s}

private def marks {w l : ℕ} (x : Fin l → Fin w) : Multiset (Fin l) :=
  ∑ i, Multiset.replicate (w - 1 - (x i).val) i

private theorem marked {w l : ℕ} (x : Fin l → Fin w) (i : Fin l) :
    (marks x).count i = w - 1 - (x i).val := by
  simp [marks, Multiset.count_sum', Multiset.count_replicate]

private theorem count_marks {w l s : ℕ} (x : layer w l s) :
    (marks x.val).card = (w-1)*l - s := by
  have he (i : Fin l) : w - 1 - (x.val i).val + (x.val i).val = w - 1 := by
    have := (x.val i).isLt
    omega
  have h : (marks x.val).card + (∑ i, (x.val i).val) = (w-1)*l := by
    rw [marks, Multiset.card_sum, ← sum_add_distrib]
    simp [he, Nat.mul_comm]
  have hs := x.property
  omega

theorem layer_bound (w l s : ℕ) (hl : 0 < l) :
    Fintype.card (layer w l s) ≤ (l + ((w-1)*l-s) - 1).choose (l-1) := by
  classical
  let v := (w-1)*l-s
  let enc (x : layer w l s) : Sym (Fin l) v := ⟨marks x.val, count_marks x⟩
  have hinj : Function.Injective enc := by
    intro x y h
    apply Subtype.ext
    funext i
    apply Fin.ext
    have e := congrArg (fun a : Sym (Fin l) v ↦ a.val.count i) h
    change (marks x.val).count i = (marks y.val).count i at e
    rw [marked, marked] at e
    have := (x.val i).isLt
    have := (y.val i).isLt
    omega
  have h := Fintype.card_le_of_injective enc hinj
  rw [Sym.card_sym_eq_choose, Fintype.card_fin] at h
  have hsym := Nat.choose_symm (n := l+v-1) (k := v) (by omega)
  have e : l+v-1-v = l-1 := by omega
  rw [e] at hsym
  exact h.trans_eq hsym.symm

def attempts (w l s : ℕ) :=
  (w^l + Fintype.card (layer w l s) - 1) / Fintype.card (layer w l s)

end PorsRadix
namespace PorsRadix

private theorem fixed_sum_bound (w n s : ℕ) :
    Fintype.card (layer w (n+1) s) ≤ w^n := by
  let drop (f : layer w (n+1) s) : Fin n → Fin w := fun i ↦ f.val i.castSucc
  have hinj : Function.Injective drop := by
    intro x y h
    have hp (i : Fin n) : x.val i.castSucc = y.val i.castSucc := congrFun h i
    have hx := x.property
    have hy := y.property
    rw [Fin.sum_univ_castSucc] at hx hy
    simp_rw [hp] at hx
    have he : x.val (Fin.last n) = y.val (Fin.last n) := Fin.ext (by omega)
    apply Subtype.ext
    funext i
    exact Fin.lastCases he hp i
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective drop hinj

theorem radix_le_attempts (w l s : ℕ) (hw : 0 < w) (hl : 0 < l)
    (live : 0 < Fintype.card (layer w l s)) : w ≤ attempts w l s := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  let G := attempts w (n+1) s
  have HG : attempts w (n+1) s ≤ G := le_rfl
  rw [attempts, ← Nat.ceilDiv_eq_add_pred_div] at HG
  have a := (ceilDiv_le_iff_le_mul live).mp HG
  have b := a.trans (Nat.mul_le_mul_right G (fixed_sum_bound w n s))
  rw [pow_succ] at b
  exact Nat.le_of_mul_le_mul_left b (Nat.pow_pos hw)

end PorsRadix
end

section

open Finset

namespace PorsLower

private theorem scale_mul {S a b A B C D : ℕ} (hS : 0<S)
    (ha : a*A ≤ S*B) (hb : b*C ≤ S*D) :
    (a*b/S)*(A*C) ≤ S*(B*D) := by
  refine Nat.le_of_mul_le_mul_left ?_ hS
  calc
    S*((a*b/S)*(A*C)) = (a*b/S*S)*(A*C) := by ac_rfl
    _ ≤ (a*b)*(A*C) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
    _ = (a*A)*(b*C) := by ac_rfl
    _ ≤ (S*B)*(S*D) := Nat.mul_le_mul ha hb
    _ = S*(S*(B*D)) := by ac_rfl

def exponent : List Bool → ℕ
  | [] => 0
  | b :: bs => exponent bs + exponent bs + (if b then 1 else 0)

def powLower (S a : ℕ) : List Bool → ℕ
  | [] => S
  | b :: bs =>
    let x := powLower S a bs
    let y := x*x/S
    if b then y*a/S else y

theorem pow_lower {S H num a : ℕ} (hS : 0<S) (ha : a*H ≤ S*num) (bs : List Bool) :
    powLower S a bs * H^(exponent bs) ≤ S*num^(exponent bs) := by
  induction bs with
  | nil => simp [powLower,exponent]
  | cons b bs ih =>
    have pair := scale_mul hS ih ih
    cases b with
    | false => simpa [powLower,exponent,pow_add] using pair
    | true => simpa [powLower,exponent,pow_add] using scale_mul hS pair ha

/-- Binomial numerator with denominator H^q for R ~ Bin(q, 1/H). -/
def weight (q H r : ℕ) := q.choose r * (H-1)^(q-r)

private theorem weight_step {q H r : ℕ} (hr : r<q) :
    weight q H (r+1) * ((H-1)*(r+1)) = weight q H r * (q-r) := by
  have e : q-r = (q-(r+1))+1 := by omega
  calc
    _ = (q.choose (r+1)*(r+1))*((H-1)^(q-(r+1))*(H-1)) := by unfold weight; ac_rfl
    _ = (q.choose r*(q-r))*((H-1)^(q-r)) := by rw [Nat.choose_succ_right_eq, ← pow_succ, ← e]
    _ = _ := by unfold weight; ac_rfl

def lowerMass (b q H : ℕ) : ℕ → ℕ
  | 0 => b
  | r+1 => lowerMass b q H r*(q-r)/((H-1)*(r+1))

theorem mass_lower {b S q H : ℕ} (hH : 1<H)
    (h0 : b*H^q ≤ S*(H-1)^q) {r : ℕ} (hr : r≤q) :
    lowerMass b q H r * H^q ≤ S * weight q H r := by
  induction r with
  | zero => simpa [lowerMass,weight] using h0
  | succ r ih =>
    have hr' : r<q := by omega
    have last := ih hr'.le
    let den := (H-1)*(r+1)
    have hden : 0<den := Nat.mul_pos (by omega) (by omega)
    refine Nat.le_of_mul_le_mul_left ?_ hden
    calc
      den*(lowerMass b q H (r+1)*H^q)
          = (lowerMass b q H r*(q-r)/den*den)*H^q := by
            change den*((lowerMass b q H r*(q-r)/den)*H^q)=_
            ac_rfl
      _ ≤ (lowerMass b q H r*(q-r))*H^q := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
      _ = (lowerMass b q H r*H^q)*(q-r) := by ac_rfl
      _ ≤ (S*weight q H r)*(q-r) := Nat.mul_le_mul_right _ last
      _ = den*(S*weight q H (r+1)) := by
        dsimp [den]
        calc
          _ = S*(weight q H r*(q-r)) := by ac_rfl
          _ = _ := by rw [← weight_step hr']; ac_rfl

end PorsLower

namespace PorsMonotone

def mass (q r : ℕ) (p : ℚ) :=
  (q.choose r : ℚ) * p^r * (1-p)^(q-r)

def average (q : ℕ) (p : ℚ) (f : ℕ → ℚ) :=
  ∑ r ∈ range (q+1), mass q r p * f r

private theorem succ_mass (q r : ℕ) (p : ℚ) (hr : r≤q) :
    mass (q+1) (r+1) p = (1-p)*mass q (r+1) p + p*mass q r p := by
  rcases hr.eq_or_lt with e|lt
  · subst r
    simp [mass,pow_succ]
    ring
  · have e : q-r=(q-(r+1))+1 := by omega
    unfold mass
    rw [Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ]
    rw [e,pow_succ (1-p),pow_succ p]
    ring

theorem avg_step (q : ℕ) (p : ℚ) (f : ℕ → ℚ) :
    average (q+1) p f = (1-p)*average q p f + p*average q p (fun r ↦ f (r+1)) := by
  have shift : (∑ i ∈ range (q+1), mass q (i+1) p*f (i+1)) + mass q 0 p*f 0 =
      average q p f := by
    rw [sum_range_succ]
    simp only [mass, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self q), Nat.cast_zero, zero_mul,add_zero]
    exact (sum_range_succ' (fun r ↦ mass q r p*f r) q).symm
  have zer : mass (q+1) 0 p = (1-p)*mass q 0 p := by
    simp [mass,pow_succ,mul_comm]
  unfold average
  rw [sum_range_succ',zer]
  calc
    _ = (∑ i ∈ range (q+1), ((1-p)*(mass q (i+1) p*f (i+1)) +
      p*(mass q i p*f (i+1)))) + ((1-p)*mass q 0 p)*f 0 := by
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [succ_mass q i p (by have := mem_range.mp hi; omega)]
      ring
    _ = _ := by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
      change _ = (1-p)*average q p f + _
      rw [←shift]
      ring

theorem pointwise {p : ℚ} (hp : 0≤p) (hp' : p≤1)
    (q : ℕ) {f g : ℕ→ℚ} (hh : ∀ r, f r≤g r) :
    average q p f≤average q p g := by
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left (hh i)
  unfold mass
  have : 0≤1-p := by linarith
  positivity

theorem monotone_probability {p v : ℚ} (hp : 0≤p) (hpv : p≤v) (hv : v≤1)
    (q : ℕ) (f : ℕ→ℚ) (hf : Monotone f) :
    average q p f ≤ average q v f := by
  induction q generalizing f with
  | zero => simp [average,mass]
  | succ q ih =>
    rw [avg_step,avg_step]
    have hi := ih f hf
    have hj := ih (fun r ↦ f (r+1)) (hf.comp (fun _ _ h ↦ Nat.succ_le_succ h))
    have hk := pointwise (hp.trans hpv) hv q (fun r ↦ hf (Nat.le_succ r))
    have hp' : 0≤1-p := by linarith
    have h1 := mul_le_mul_of_nonneg_left hi hp'
    have h2 := mul_le_mul_of_nonneg_left hj hp
    have h3 := mul_nonneg (sub_nonneg.mpr hpv) (sub_nonneg.mpr hk)
    nlinarith

end PorsMonotone
open Finset PorsLower PorsMonotone

namespace ForsRisk

def miss (A : ℕ) : ℚ := 1 - 1/(A:ℚ)
def hit (A r : ℕ) : ℚ := 1 - (miss A)^r
def risk (q h k a : ℕ) := average q (1/(2:ℚ)^h) (fun r ↦ hit (2^a) r ^ (k-1))

private theorem hit_lower {A : ℕ} (hA : 2 ≤ A) (r : ℕ) :
    (r:ℚ) / ((A:ℚ)-1+r) ≤ hit A r := by
  have ha : (2:ℚ) ≤ A := by exact_mod_cast hA
  have hp : 0 ≤ miss A := by
    unfold miss
    rw [sub_nonneg, div_le_iff₀ (by linarith : 0 < (A:ℚ))]
    linarith
  have aux (i : ℕ) : ((A:ℚ)-1+i) * (miss A)^i ≤ A-1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have lc : ((A:ℚ)-1+(i+1:ℕ)) * miss A ≤ (A:ℚ)-1+i := by
        unfold miss
        push_cast
        field_simp
        nlinarith
      rw [pow_succ, ← mul_assoc, mul_comm _ (miss A), ← mul_assoc]
      calc
        miss A * ((A:ℚ)-1+↑(i+1)) * miss A ^ i ≤ ((A:ℚ)-1+i) * miss A ^ i :=
          mul_le_mul_of_nonneg_right (by simpa [mul_comm] using lc) (pow_nonneg hp i)
        _ ≤ _ := ih
  apply (div_le_iff₀ (by linarith [Nat.cast_nonneg (α:=ℚ) r] : 0 < (A:ℚ)-1+r)).2
  unfold hit
  nlinarith [aux r]

private theorem mass_eq {q H r : ℕ} (hH : 1 < H) (hr : r ≤ q) :
    mass q r (1/(H:ℚ)) = (weight q H r : ℚ)/(H:ℚ)^q := by
  have hh : 0 < (H:ℚ) := by exact_mod_cast (by omega : 0 < H)
  have hg : (1:ℚ) - 1/H = ((H-1 : ℕ):ℚ)/H := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp
  have hn : q = r+(q-r) := by omega
  have ep : (H:ℚ)^q = (H:ℚ)^r * (H:ℚ)^(q-r) :=
    (congrArg (fun n : ℕ ↦ (H:ℚ)^n) hn).trans (pow_add ..)
  unfold mass weight
  rw [hg, ep]; push_cast
  rw [div_pow,div_pow,one_pow]
  field_simp

def term (_S b q H A K r : ℕ) :=
  lowerMass b q H r * r^K / (A-1+r)^K

private theorem term_le {S b q H A : ℕ} (_hS : 0<S) (hh : 1<H) (hA : 2≤A)
    (init : b*H^q ≤ S*(H-1)^q) (K r : ℕ) (hr : r≤q) :
    (term S b q H A K r : ℚ) ≤ S * (mass q r (1/(H:ℚ)) * hit A r ^ K) := by
  let m := lowerMass b q H r
  have h1 := mass_lower hh init hr
  have h1q : (m:ℚ)*(H:ℚ)^q ≤ (S:ℚ)*(weight q H r : ℚ) := by exact_mod_cast h1
  have hHq : (0:ℚ)<H := by exact_mod_cast (by omega : 0<H)
  have hm : (m:ℚ) ≤ (S:ℚ)*mass q r (1/(H:ℚ)) := by
    rw [mass_eq hh hr, ← mul_div_assoc]
    exact (le_div_iff₀ (pow_pos hHq _)).2 h1q
  have dpos : 0 < (A-1+r)^K := Nat.pow_pos (by omega)
  have tail : (term S b q H A K r : ℚ) * ((A-1+r : ℕ):ℚ)^K ≤ (m:ℚ)*(r:ℚ)^K := by
    exact_mod_cast (Nat.div_mul_le_self (m*r^K) ((A-1+r)^K))
  have first : (term S b q H A K r : ℚ) ≤ (m:ℚ)*((r:ℚ)/((A-1+r : ℕ):ℚ))^K := by
    rw [div_pow, ← mul_div_assoc]
    exact (le_div_iff₀ (by exact_mod_cast dpos)).2 tail
  have pos : 0 ≤ (r:ℚ) / ((A-1+r : ℕ):ℚ) := by positivity
  have hc : (r:ℚ) / ((A-1+r : ℕ):ℚ) ≤ hit A r := by
    simpa [Nat.cast_sub (by omega : 1≤A)] using hit_lower hA r
  calc
    _ ≤ _ := first
    _ ≤ ((S:ℚ)*mass q r (1/H)) * hit A r ^ K :=
      mul_le_mul hm (pow_le_pow_left₀ pos hc _) (pow_nonneg pos _) (by linarith [Nat.cast_nonneg (α:=ℚ) m])
    _ = _ := by ring

def bits (n : ℕ) := List.replicate n false ++ [true]

private theorem bits_eq (n : ℕ) : exponent (bits n) = 2^n := by
  induction n with
  | zero => simp [bits,exponent]
  | succ n ih =>
    simpa [bits,List.replicate_succ,exponent,pow_succ,two_mul, Nat.mul_comm] using
      congrArg (fun x : ℕ ↦ x+x) ih

def initMass (S t h : ℕ) :=
  powLower S (S*(2^h-1)/2^h) (bits t)

private theorem init_ok (S t h : ℕ) (hs : 0<S) :
    initMass S t h * (2^h)^(2^t) ≤ S*(2^h-1)^(2^t) := by
  simpa [initMass,bits_eq] using
    pow_lower hs (Nat.div_mul_le_self (S*(2^h-1)) (2^h)) (bits t)

def testSum (S t h k a : ℕ) (rs : Finset ℕ) :=
  ∑ r ∈ rs, term S (initMass S t h) (2^t) (2^h) (2^a) (k-1) r

theorem certificate (S t h k a z : ℕ) (rs : Finset ℕ) (hs : 0<S) (hh : 1<2^h)
    (ha : 2≤2^a) (hr : ∀ r ∈ rs, r ≤ 2^t)
    (observed : S * 2^z < testSum S t h k a rs * 2^128) :
    (2:ℚ)^z < risk (2^t) h k a * 2^128 := by
  have hpart : (testSum S t h k a rs : ℚ) ≤ (S:ℚ) * risk (2^t) h k a := by
    unfold testSum risk average
    rw [Nat.cast_sum, Finset.mul_sum]
    refine (sum_le_sum (fun r hr' ↦ ?_)).trans
      (sum_le_sum_of_subset_of_nonneg (s := rs) (t := range (2^t+1))
        (fun r hr' ↦ mem_range.mpr (by have := hr r hr'; omega)) ?_)
    · simpa only [Nat.cast_pow,Nat.cast_ofNat] using
        term_le hs hh ha (init_ok S t h hs) (k-1) r (hr r hr')
    · intro r _ _
      have hHq : (1:ℚ) < (2:ℚ)^h := by exact_mod_cast hh
      have h1 : 0 ≤ 1-1/(2:ℚ)^h := by rw [sub_nonneg,div_le_iff₀ (by positivity)]; linarith
      have h2 : 0 ≤ miss (2^a) := by
        unfold miss; rw [sub_nonneg, div_le_iff₀ (by positivity), one_mul]
        exact_mod_cast (show 1 ≤ (2:ℕ)^a by omega)
      have h3 : 0 ≤ hit (2^a) r := by
        apply sub_nonneg.mpr
        exact pow_le_one₀ h2 (sub_le_self _ (by positivity))
      unfold mass
      positivity
  have obs : (S:ℚ)*2^z < (testSum S t h k a rs : ℚ)*2^128 := by exact_mod_cast observed
  have fin := lt_of_lt_of_le obs (mul_le_mul_of_nonneg_right hpart (by positivity : (0:ℚ) ≤ 2^128))
  rw [mul_assoc] at fin
  exact (mul_lt_mul_iff_right₀ (by exact_mod_cast hs : (0:ℚ)<S)).mp fin

private theorem miss_bounds (a : ℕ) : 0 ≤ miss (2^a) ∧ miss (2^a) ≤ 1 := by
  constructor
  · unfold miss
    rw [sub_nonneg,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast Nat.one_le_two_pow
  · exact sub_le_self _ (by positivity)

private theorem hit_bounds (a r : ℕ) : 0 ≤ hit (2^a) r ∧ hit (2^a) r ≤ 1 := by
  have am := miss_bounds a
  exact ⟨sub_nonneg.mpr (pow_le_one₀ am.1 am.2), sub_le_self _ (pow_nonneg am.1 _)⟩

theorem risk_antitone {q h H k K a A : ℕ} (hh : h≤H) (hk : k≤K) (ha : a≤A) :
    risk q H K A ≤ risk q h k a := by
  have hw (n : ℕ) : (1:ℚ)/(2:ℚ)^n ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact one_le_pow₀ (by norm_num)
  have p1 : (1:ℚ)/(2:ℚ)^H ≤ (1:ℚ)/(2:ℚ)^h :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hh)
  have am := miss_bounds A
  have inc : Monotone (fun r ↦ hit (2^A) r ^ (K-1)) := by
    intro i j hij
    apply pow_le_pow_left₀ (hit_bounds A i).1
    apply sub_le_sub_left
    exact pow_le_pow_of_le_one am.1 am.2 hij
  have hmove := monotone_probability (by positivity) p1 (hw h) q _ inc
  refine hmove.trans (pointwise (by positivity) (hw h) q (fun r ↦ ?_))
  have miss_order : miss (2^a) ≤ miss (2^A) := by
    unfold miss
    apply sub_le_sub_left
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ha)
  have ht : hit (2^A) r ≤ hit (2^a) r :=
    sub_le_sub_left (pow_le_pow_left₀ (miss_bounds a).1 miss_order r) _
  exact (pow_le_pow_left₀ (hit_bounds A r).1 ht _).trans
    (pow_le_pow_of_le_one (hit_bounds a r).1 (hit_bounds a r).2 (by omega))

def coord (packed index digit : ℕ) :=
  packed / (128^(4*index+digit)) % 128

def covers (packed count h k a z : ℕ) : Prop :=
  ∃ i < count, h ≤ coord packed i 0 ∧ k ≤ coord packed i 1 ∧
    a ≤ coord packed i 2 ∧ z ≤ coord packed i 3

theorem spread {q packed count : ℕ}
    (endpoints : ∀ i < count, (2:ℚ)^(coord packed i 3) <
      risk q (coord packed i 0) (coord packed i 1) (coord packed i 2)*2^128)
    {h k a z : ℕ} (c : covers packed count h k a z) :
    (2:ℚ)^z < risk q h k a * 2^128 := by
  obtain ⟨i,hi,hh,hk,ha,hz⟩ := c
  exact lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) hz)
    (lt_of_lt_of_le (endpoints i hi)
      (mul_le_mul_of_nonneg_right (risk_antitone hh hk ha) (by positivity)))

theorem at_list (t h k a z : ℕ) (rs : List ℕ) (hh : 1<2^h) (ha : 2≤2^a)
    (hr : rs.all (fun r ↦ decide (r ≤ 2^t)) = true)
    (test : 2^512*2^z < testSum (2^512) t h k a rs.toFinset * 2^128) :
    (2:ℚ)^z < risk (2^t) h k a * 2^128 := by
  apply certificate (2^512) t h k a z rs.toFinset (by positivity) hh ha _ test
  simp only [List.all_eq_true,decide_eq_true_eq] at hr
  simpa using hr

end ForsRisk
end

section

namespace ForsRisk
open PorsMonotone

private theorem risk_queries (h k a : ℕ) : Monotone (fun q ↦ risk q h k a) := by
  apply monotone_nat_of_le_succ
  intro q
  let p := 1/(2:ℚ)^h
  let f := fun r ↦ hit (2^a) r ^ (k-1)
  have pn : 0≤p := by dsimp [p]; positivity
  have pl : p≤1 := by
    dsimp [p]
    rw [div_le_iff₀ (by positivity),one_mul]
    exact one_le_pow₀ (by norm_num)
  have fs (r : ℕ) : f r≤f (r+1) := by
    have m := miss_bounds a
    apply pow_le_pow_left₀ (hit_bounds a r).1
    apply sub_le_sub_left
    exact pow_le_pow_of_le_one m.1 m.2 (by omega)
  change average q p f≤average (q+1) p f
  rw [avg_step]
  have eq : average q p f = (1-p)*average q p f + p*average q p f := by ring
  exact eq.le.trans (add_le_add_right (mul_le_mul_of_nonneg_left (pointwise pn pl q fs) pn) _)

theorem thin_special : (2:ℚ)^19 < risk 1048576 7 12 18 * 2^128 := by
  have early := certificate (2^1024) 16 7 12 18 19 ({522} : Finset ℕ)
    (by positivity) (by decide) (by decide) (by intro r hr; simp at hr; subst r; decide)
    (by decide +kernel)
  exact early.trans_le (mul_le_mul_of_nonneg_right (risk_queries 7 12 18 (by decide : 2^16≤1048576)) (by positivity))

theorem thin_special_low : (2:ℚ)^21 < risk 1048576 1 13 17 * 2^128 := by
  have early := certificate (2^1024) 10 1 13 17 21 ({520} : Finset ℕ)
    (by positivity) (by decide) (by decide) (by intro r hr; simp at hr; subst r; decide)
    (by decide +kernel)
  exact early.trans_le (mul_le_mul_of_nonneg_right (risk_queries 1 13 17 (by decide : 2^10≤1048576)) (by positivity))
end ForsRisk
end

section
open PorsRadix
namespace FS
def execLow (H : ℕ) := (3611758115183245000+19420418848167540*(H+1)+49999999999999)/100000000000000
def gasLow (B H : ℕ) := max (40*B) (16*B+execLow H)
def hashLimit (G B : ℕ) := ((G-16*B)*100000000000000-3611758115183245000-50000000000000)/19420418848167540-1
def nodes (K A : ℕ) := (K-1)*(A+1)
def size (D H K A l : ℕ) := 32+4*D+16*(nodes K A+H+D*l)
def maxD (G D H K A l : ℕ) := (hashLimit 189169 (size D H K A l)-(2+H+nodes K A+2*D))/D
def fixed (D U K A Z l W : ℕ) := D*(2^U*(l*W+2)-1)+(K-1)*(3*2^A-1)+1+2*2^Z
def sign (d u k a z w l s : ℕ) := d*(2^u*(l*w+2)-1+attempts w l s)+(k-1)*(3*2^a-1)+1+2*2^z
def verify (d u k a w l s : ℕ) := 2+d*u+nodes k a+d*((w-1)*l-s+2)

def gate (G D U H K A Z l W : ℕ) : Bool :=
  let F:=fixed D U K A Z l W
  let V:=maxD G D H K A l
  decide (size D H K A l<G ∧ F+D*W≤10000000 ∧
    W^l≤((10000000-F)/D)*((V+(l-1)).descFactorial (l-1)/(l-1).factorial))

private theorem hash_ok {G B b H : ℕ} (small : gasLow B H<G) (hb : b≤B) :
    H ≤ hashLimit G b := by
  have s := lt_of_le_of_lt (le_max_right _ _) small
  change 16*B+(3611758115183245000+19420418848167540*(H+1)+49999999999999)/100000000000000 < G at s
  unfold hashLimit
  omega

private theorem fit {G d u k a z w l s D U H K A Z W : ℕ}
    (hd : 0<D) (lowD : D≤d) (lowU : U≤u) (lowH : H≤d*u) (lowK : K≤k)
    (lowA : A≤a) (lowZ : Z≤z) (lowW : W≤w) (hl : 0<l) (hw : 0<w)
    (live : 0<Fintype.card (layer w l s)) (sg : sign d u k a z w l s≤10000000)
    (ve : gasLow (size d (d*u) k a l) (verify d u k a w l s)<189169) (sm : size d (d*u) k a l<G) :
    gate G D U H K A Z l W = true ∧ (w-1)*l-s≤maxD G D H K A l := by
  let v:=(w-1)*l-s
  let g:=attempts w l s
  let f:=fixed D U K A Z l W
  have ne : nodes K A ≤ nodes k a := Nat.mul_le_mul (by omega) (by omega)
  have sz : size D H K A l ≤ size d (d*u) k a l := by
    have dl := Nat.mul_le_mul_right l lowD
    unfold size
    omega
  have hh := hash_ok ve sz
  have hv : v≤maxD G D H K A l := by
    apply (Nat.le_div_iff_mul_le hd).2
    change 2+d*u+nodes k a+d*(v+2)≤hashLimit 189169 (size D H K A l) at hh
    rw [Nat.mul_add] at hh
    have x := Nat.mul_le_mul_right v lowD
    rw [Nat.mul_comm v D]
    omega
  have t : D*(2^U*(l*W+2)-1)≤d*(2^u*(l*w+2)-1) := by
    apply Nat.mul_le_mul lowD
    have raw := Nat.mul_le_mul (Nat.pow_le_pow_right (show 0<2 by decide) lowU)
      (Nat.add_le_add_right (Nat.mul_le_mul_left l lowW) 2)
    omega
  have forscost : (K-1)*(3*2^A-1)≤(k-1)*(3*2^a-1) := by
    apply Nat.mul_le_mul (by omega)
    have step := Nat.pow_le_pow_right (show 0<2 by decide) lowA
    omega
  have zcost := Nat.pow_le_pow_right (show 0<2 by decide) lowZ
  have fg : f+D*g≤10000000 := by
    change d*(2^u*(l*w+2)-1+g)+(k-1)*(3*2^a-1)+1+2*2^z≤10000000 at sg
    rw [Nat.mul_add] at sg
    have mul:=Nat.mul_le_mul_right g lowD
    dsimp [f,fixed]
    omega
  have wl := lowW.trans (radix_le_attempts w l s hw hl live)
  have floor : D*W ≤ D*g := Nat.mul_le_mul_left D wl
  have gg : g≤(10000000-f)/D := by
    apply (Nat.le_div_iff_mul_le hd).2
    rw [Nat.mul_comm g D];omega
  have mass : w^l≤g*Fintype.card (layer w l s) := by
    have h : attempts w l s≤g := le_rfl
    rw [attempts,←Nat.ceilDiv_eq_add_pred_div] at h
    simpa [Nat.mul_comm] using (ceilDiv_le_iff_le_mul live).mp h
  have c:=layer_bound w l s hl
  rw [show l+((w-1)*l-s)-1=v+(l-1) by dsimp [v];omega] at c
  have cc := c.trans (Nat.choose_le_choose (l-1) (Nat.add_le_add_right hv _))
  rw [Nat.choose_eq_descFactorial_div_factorial] at cc
  have vol := (Nat.pow_le_pow_left lowW l).trans (mass.trans (Nat.mul_le_mul gg cc))
  exact ⟨decide_eq_true ⟨by omega,by omega,vol⟩,hv⟩
end FS

end

section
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

/-- Decode the number of terms in a consecutive range of exponents,
    when the lower and selected ranges have too few terms to carry. -/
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
open PorsDecode

namespace PorsWords

/-- Enumerates sums of length-l words of radix w, with multiplicities. -/
def sums (w : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | l+1 => (List.range w).flatMap fun d ↦ (sums w l).map (d+·)

def target (w l s : ℕ) := (bucket s 1 (sums w l)).length

private theorem len (w l : ℕ) : (sums w l).length=w^l := by
  induction l with
  | zero => simp [sums]
  | succ l ih =>
    rw [sums,List.length_flatMap]
    simp [ih,pow_succ,Nat.mul_comm]

private theorem shift (B d : ℕ) (xs : List ℕ) :
    value B (xs.map (d+·))=B^d*value B xs := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    simp only [value,List.map_cons,List.sum_cons] at *
    rw [ih,pow_add,Nat.mul_add]

private theorem concat_value (B : ℕ) (xs ds : List ℕ) :
    value B (ds.flatMap fun d ↦ xs.map (d+·))=value B ds*value B xs := by
  induction ds with
  | nil => simp [value]
  | cons d ds ih =>
    rw [List.flatMap_cons]
    have add (a b : List ℕ) : value B (a++b) = value B a+value B b := by simp [value]
    rw [add,shift,ih]
    simp [value,Nat.add_mul]

private theorem evaluated (B w l : ℕ) : value B (sums w l)=(value B (List.range w))^l := by
  induction l with
  | zero => simp [sums,value]
  | succ l ih => rw [sums,concat_value,ih,pow_succ,Nat.mul_comm]

theorem coeff (B w l s : ℕ) (hs : w^l<B-1) (hb : 1<B) :
    target w l s = ((value B (List.range w))^l / B^s % B) % (B-1) := by
  have less (L U : ℕ) : (bucket L U (sums w l)).length ≤ w^l := by
    rw [← len]
    exact List.length_filter_le ..
  have eq := decode (B:=B) (L:=s) (U:=1) (cut:=0) hb (sums w l)
    (dvd_zero _) (by have := less 0 s;omega) ((less s 1).trans_lt hs)
  simpa [target,evaluated] using eq.symm


end PorsWords
namespace PorsWords
open Finset

private theorem mapped_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]

private theorem flatten_sum (L : List ℕ) (g : ℕ → List ℕ) :
    (L.flatMap g).sum = (L.map (fun x ↦ (g x).sum)).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem word_sum (w l : ℕ) (f : ℕ → ℕ) :
    (∑ x : Fin l → Fin w, f (∑ i, (x i).val)) = ((sums w l).map f).sum := by
  induction l generalizing f with
  | zero => simp [sums]
  | succ l ih =>
    let e := Fin.consEquiv (fun _ : Fin (l+1) ↦ Fin w)
    rw [← e.sum_comp (fun x ↦ f (∑ i, (x i).val)), Fintype.sum_prod_type]
    simp only [e, Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [sums, List.map_flatMap, flatten_sum, mapped_range, Finset.sum_range]
    apply Finset.sum_congr rfl
    intro d _
    simpa only [List.map_map, Function.comp_def] using ih (fun s ↦ f (d.val+s))

private theorem count_indicator (xs : List ℕ) (s : ℕ) :
    (xs.map (fun x ↦ if x=s then 1 else 0)).sum =
      (PorsDecode.bucket s 1 xs).length := by
  unfold PorsDecode.bucket
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x=s
    · subst x; simp [ih,Nat.add_comm]
    · by_cases h1 : s≤x
      · have h2 : ¬x≤s := by omega
        simp [h,h1,h2,ih]
      · simp [h,h1,ih]

theorem actual_card (w l s : ℕ) :
    Fintype.card {x : Fin l → Fin w // ∑ i, (x i).val = s} = target w l s := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter]
  exact (word_sum w l (fun v ↦ if v=s then 1 else 0)).trans (count_indicator _ s)


end PorsWords
namespace GasTerminal
open Finset
open PorsRadix

structure Row where
  d : ℕ
  u : ℕ
  k : ℕ
  a : ℕ
  minZeros : ℕ
  chains : ℕ
  minRadix : ℕ
  maxDeficit : ℕ
  trials : ℕ

def covered (r : Row) (d u k a z w l s : ℕ) : Prop :=
  d=r.d ∧ u=r.u ∧ k=r.k ∧ a=r.a ∧ r.minZeros≤z ∧ l=r.chains ∧
  r.minRadix≤w ∧ (w-1)*l-s≤r.maxDeficit

def work (d u k a z w l s : ℕ) : ℕ :=
  d*(2^u*(l*w+2)-1+attempts w l s)+(k-1)*(3*2^a-1)+1+2*2^z

def digitsSmall (base A P : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, v => decide (A*(v%base)<P) && digitsSmall base A P n (v/base)

private theorem digit_lt (base A P n v j : ℕ) (ok : digitsSmall base A P n v = true)
    (hj : j<n) : A*(v/base^j%base)<P := by
  induction n generalizing v j with
  | zero => omega
  | succ n ih =>
    simp only [digitsSmall,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases j with _|j
    · simpa using ok.1
    · have bound := ih (v/base) j ok.2 (by omega)
      simpa only [Nat.div_div_eq_div_mul, pow_succ', Nat.mul_comm (base^j) base] using bound

def base := 2^160
def cut (r : Row) := (r.minRadix-1)*r.chains-r.maxDeficit
def packed (r : Row) := PorsDecode.value base (List.range r.minRadix)^r.chains
def test (r : Row) : Bool :=
  let w := r.minRadix
  let l := r.chains
  let A := r.trials
  let n := l+r.maxDeficit-1
  decide (0<l ∧ w^l<base-1 ∧
    10000000<r.d*(2^r.u*(l*w+2)-1+(A+1))+(r.k-1)*(3*2^r.a-1)+1+2*2^r.minZeros ∧
    A*(n.descFactorial (l-1)/(l-1).factorial)<(w+1)^l) &&
    digitsSmall base A (w^l) (r.maxDeficit+1) (packed r/base^(cut r))

theorem sound (r : Row) (w s z : ℕ) (ok : test r=true)
    (hw : r.minRadix≤w) (hz : r.minZeros≤z) (hd : (w-1)*r.chains-s≤r.maxDeficit)
    (alive : 0<Fintype.card (layer w r.chains s)) :
    10000000<work r.d r.u r.k r.a z w r.chains s := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hl,hbase,hbudget,hcomb⟩,digits⟩ := ok
  by_contra! budget
  have wt := Nat.mul_le_mul_left r.chains hw
  have wt' := Nat.mul_le_mul_left (2^r.u) (Nat.add_le_add_right wt 2)
  have fz := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0<2) hz)
  have attempts_bound : attempts w r.chains s≤r.trials := by
    by_contra! exceed
    have use := Nat.mul_le_mul_left r.d (Nat.add_le_add
      (Nat.sub_le_sub_right wt' 1) (by omega : r.trials+1≤attempts w r.chains s))
    unfold work at budget
    omega
  rw [attempts, ← Nat.ceilDiv_eq_add_pred_div] at attempts_bound
  have volume : w^r.chains≤r.trials*Fintype.card (layer w r.chains s) := by
    simpa [Nat.mul_comm] using (ceilDiv_le_iff_le_mul alive).mp attempts_bound
  have cap := layer_bound w r.chains s hl
  have more := Nat.choose_le_choose (r.chains-1)
    (by omega : r.chains+((w-1)*r.chains-s)-1≤r.chains+r.maxDeficit-1)
  rw [← Nat.choose_eq_descFactorial_div_factorial] at hcomb
  have eq : w=r.minRadix := by
    by_contra ne
    have pw := Nat.pow_le_pow_left (by omega : r.minRadix+1≤w) r.chains
    have upper := volume.trans (Nat.mul_le_mul_left r.trials (cap.trans more))
    omega
  subst w
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp alive
  have hs : s≤(r.minRadix-1)*r.chains := by
    rw [← x.property]
    calc
      _ ≤ ∑ i : Fin r.chains, (r.minRadix-1) :=
        Finset.sum_le_sum fun i _ ↦ by have := (x.val i).isLt; omega
      _ = _ := by simp [Nat.mul_comm]
  have offset : cut r≤s := by unfold cut; omega
  have index : s-cut r<r.maxDeficit+1 := by unfold cut; omega
  have bound := digit_lt _ _ _ _ _ _ digits index
  rw [Nat.div_div_eq_div_mul, ←pow_add, show cut r+(s-cut r)=s by omega] at bound
  have cardEq : Fintype.card (layer r.minRadix r.chains s) =
      (packed r/base^s%base)%(base-1) :=
    (PorsWords.actual_card ..).trans (PorsWords.coeff base _ _ _ hbase (by decide))
  rw [cardEq] at volume
  exact (not_lt_of_ge (volume.trans (Nat.mul_le_mul_left r.trials (Nat.mod_le ..)))) bound

end GasTerminal
end

section
namespace FS
open PorsRadix
@[ext] structure Pt where
  h : ℕ
  k : ℕ
  a : ℕ
  z : ℕ

def dom (p x : Pt) := p.h≤x.h ∧ p.k≤x.k ∧ p.a≤x.a ∧ p.z≤x.z
instance (p x : Pt) : Decidable (dom p x) := by unfold dom;infer_instance
def coord (b i j : ℕ) := b / (128^(4*i+j)) % 128
def point (b i : ℕ) : Pt := ⟨coord b i 0,coord b i 1,coord b i 2,coord b i 3⟩
def covers (b n : ℕ) (x : Pt) : Prop := ∃ i<n, dom x (point b i)
def outside (b n : ℕ) (x : Pt) : Prop := ∃ i<n, dom (point b i) x

private theorem trans {p q x : Pt} (pq : dom p q) (qx : dom q x) : dom p x :=
  ⟨pq.1.trans qx.1,pq.2.1.trans qx.2.1,pq.2.2.1.trans qx.2.2.1,pq.2.2.2.trans qx.2.2.2⟩

def partition (b count neg nneg : ℕ) : ℕ → Pt → Bool
  | 0,p => (List.range nneg).any (fun i ↦ decide (dom (point neg i) p))
  | n+1,p =>
    let e:=point b (count-(n+1))
    if dom p e then
      partition b count neg nneg n {p with h:=e.h+1} &&
      partition b count neg nneg n {p with k:=e.k+1} &&
      partition b count neg nneg n {p with a:=e.a+1} &&
      partition b count neg nneg n {p with z:=e.z+1}
    else partition b count neg nneg n p

private theorem partition_ok {b count neg nneg : ℕ} (x : Pt) (n : ℕ) (hn : n≤count)
    (p : Pt) (inside : dom p x) (cert : partition b count neg nneg n p=true) :
    covers b count x ∨ outside neg nneg x := by
  induction n generalizing p with
  | zero =>
    obtain ⟨i,hi,hit⟩ := List.any_eq_true.mp cert
    exact Or.inr ⟨i,List.mem_range.mp hi,trans (of_decide_eq_true hit) inside⟩
  | succ n ih =>
    let e:=point b (count-(n+1))
    have next:=ih (by omega)
    change (if dom p e then _ else _)=true at cert
    split at cert
    · simp only [Bool.and_eq_true] at cert
      rcases cert with ⟨⟨⟨h,k⟩,a⟩,z⟩
      by_cases hh : x.h≤e.h
      · by_cases hk : x.k≤e.k
        · by_cases ha : x.a≤e.a
          · by_cases hz : x.z≤e.z
            · exact Or.inl ⟨count-(n+1),by omega,hh,hk,ha,hz⟩
            · apply next _ _ z
              exact ⟨inside.1,inside.2.1,inside.2.2.1,Nat.lt_of_not_ge hz⟩
          · apply next _ _ a
            exact ⟨inside.1,inside.2.1,Nat.lt_of_not_ge ha,inside.2.2.2⟩
        · apply next _ _ k
          exact ⟨inside.1,Nat.lt_of_not_ge hk,inside.2.2.1,inside.2.2.2⟩
      · apply next _ _ h
        exact ⟨Nat.lt_of_not_ge hh,inside.2.1,inside.2.2.1,inside.2.2.2⟩
    · exact next p inside cert

def heightStep (D : ℕ) (p : Pt) := if D<5 then (p.h+D-1)/D else 1
def adjust (F : Bool) (D : ℕ) (p : Pt) : Pt := ⟨max p.h (D*heightStep D p),p.k,(if F then max p.a p.z else p.a),max p.z p.a⟩
def field (rows i j : ℕ) := rows / (128^(9*i+j)) % 128
def row (rows i D l : ℕ) (x : Pt) (W V : ℕ) :=
  D<5 ∧ D=field rows i 0 ∧ x.h=D*field rows i 1 ∧ x.k=field rows i 2 ∧
  x.a=field rows i 3 ∧ field rows i 4≤x.z ∧ x.z≤field rows i 8 ∧
  l=field rows i 5 ∧ field rows i 6≤W ∧ V≤field rows i 7

instance (r i D l : ℕ) (x : Pt) (w v : ℕ) : Decidable (row r i D l x w v) := by
  unfold row;infer_instance
def roots : ℕ := 344123409996430257870505808055245563330588143819448818168796469019264908676160524610777416640262952413273758566141386416042784899276351475308490021040708719857097624166259188721276298375727938551835567241809394548335075376775852940092406098037611836576978074656059680050594604161759317574971833312289457223647078469470840829145211992417714057862899787584044184158322839232054964737812850133712086161669655941160930923752151408585629917103746771583969648256999302522505725288898176480315868239925378892405708328263084356845005650042131826665773180954272044738554449929119933210281076476670595658271960527529103655281784556010359663986996812836141477209421711905784730842189838252164732000484900390864903165527759990562646416316822856940518161005009751316177960282800588980316938666379737813704957623552101655475532082403492365826939613522538680663001385889525684492002571075048556056581953106410781172997877336769931582770721048610695786710177313857091463599729626173452368138103378709418713450454766829786900982564902050880715512544683449668225278436102181693185447040898040229015374487066549748381151237139270217006585023549097335239721734402330268725607999898536600705371030164914513548132404381065203666801757212265779145546824945787312770529797072371948680733141757149274952762110472671500765861182171309668612441015211855625915576478282755988606105099381934218583847654807741760043190393544824043342611482558505325388281119254860426007094964036595729937000483996839406297498427859488301371440745424268262997075799200469255620120330979701718449658569413980488109950043552020090773646193435206854852742309794668553878971210915695936149699935664783086481716158690559594819272524829195852104705516434295237544622585646977320796894455898826929744949905557636277872557361915032129207859864685377
def low (l : ℕ) := roots/(8388608^(l-1))%8388608
private theorem root_test : (List.range 260).all
    (fun i ↦ decide ((low (i+1)-1)^(i+1)<2^128))=true := by decide +kernel
private theorem minw {l w : ℕ} (hl : 0<l) (bl : l≤260) (cap : 2^128≤w^l) : low l≤w := by
  by_contra! wrong
  have hm := List.all_eq_true.mp root_test (l-1) (List.mem_range.mpr (by omega))
  rw [show l-1+1=l by omega] at hm
  exact (not_lt_of_ge cap) (lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : w≤low l-1) _) (of_decide_eq_true hm))

def testGate (G D l : ℕ) (p : Pt) := gate G D (heightStep D p) p.h p.k p.a p.z l (low l)
def inRows (G D l rows nr : ℕ) (p : Pt) :=
 (List.range nr).any (fun i ↦ decide (row rows i D l p (low l) (maxD G D p.h p.k p.a l)))

def last (F : Bool) (G D l rows nr : ℕ) : ℕ → Pt → Bool
  | 0,p => !(testGate G D l (adjust F D p))
  | n+1,p =>
    let c:=adjust F D p
    if testGate G D l c then
      inRows G D l rows nr c &&
      last F G D l rows nr n {c with h:=c.h+1} &&
      last F G D l rows nr n {c with k:=c.k+1} &&
      last F G D l rows nr n {c with a:=c.a+1} &&
      last F G D l rows nr n {c with z:=c.z+1}
    else true

private theorem last_ok {F : Bool} {G D l rows nr : ℕ} (x : Pt)
    (close : ∀ p, dom p x → dom (adjust F D p) x)
    (real : ∀ p, dom p x → testGate G D l p=true)
    (n : ℕ) (p : Pt) (inside : dom p x) (yes : last F G D l rows nr n p=true) :
    ∃ i<nr, row rows i D l x (low l) (maxD G D x.h x.k x.a l) := by
  induction n generalizing p with
  | zero => simp [last,real _ (close p inside)] at yes
  | succ n ih =>
    let c:=adjust F D p
    have ci := close p inside
    change dom c x at ci
    have hit := real c ci
    change (if testGate G D l c then _ else _)=true at yes
    simp only [hit,ite_true,Bool.and_eq_true] at yes
    obtain ⟨⟨⟨⟨r,h⟩,k⟩,a⟩,z⟩ := yes
    obtain ⟨hh,hk,ha,hz⟩ := ci
    rcases hh.eq_or_lt with e1|gt
    · rcases hk.eq_or_lt with e2|gt
      · rcases ha.eq_or_lt with e3|gt
        · rcases hz.eq_or_lt with e4|gt
          · obtain ⟨i,hi,ok⟩ := List.any_eq_true.mp r
            have eq : c=x := Pt.ext e1 e2 e3 e4
            refine ⟨i,List.mem_range.mp hi,?_⟩
            have actual : row rows i D l c (low l) (maxD G D c.h c.k c.a l) :=
              of_decide_eq_true ok
            simpa only [eq] using actual
          · apply ih _ _ z
            exact ⟨hh,hk,ha,gt⟩
        · apply ih _ _ a
          exact ⟨hh,hk,gt,hz⟩
      · apply ih _ _ k
        exact ⟨hh,gt,ha,hz⟩
    · apply ih _ _ h
      exact ⟨gt,hk,ha,hz⟩

def checkCost (F : Bool) (G D neg nneg rows nr : ℕ) :=
  (List.range nneg).all (fun i ↦ (List.range (G/(16*D))).all
    (fun j ↦ last F G D (j+1) rows nr 4 (point neg i)))


private theorem useTables {F S : Bool} {G pos nr neg nn rows rn : ℕ}
    (bounds : G≤4084) (part : partition pos nr neg nn nr ⟨1,2,1,1⟩=true)
    (cost : ∀ D, 0<D → D≤5 → (S=true → D=1) → checkCost F G D neg nn rows rn=true)
    (d u k a z w l s : ℕ) (hd : 0<d) (hu : 0<u) (hk : 2≤k) (ha : 0<a)
    (hz : a≤z) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l)
    (live : 0<Fintype.card (layer w l s)) (sg : sign d u k a z w l s≤10000000)
    (zf : F=true → a=z) (one : S=true → d=1) (ve : gasLow (size d (d*u) k a l) (verify d u k a w l s)<189169)
    (sm : size d (d*u) k a l<G) :
    covers pos nr ⟨d*u,k,a,z⟩ ∨ ∃ i<rn, row rows i d l ⟨d*u,k,a,z⟩ w ((w-1)*l-s) := by
  let D:=min d 5
  have dpos : 0<D := by dsimp [D];omega
  have dlow : D≤d := min_le_left _ _
  have dhigh : D≤5 := min_le_right _ _
  have smallD (h : D<5) : D=d := by dsimp [D] at *;omega
  let x : Pt := ⟨d*u,k,a,z⟩
  have in0 : dom ⟨1,2,1,1⟩ x := ⟨Nat.mul_pos hd hu,hk,ha,by dsimp [x];omega⟩
  rcases partition_ok x nr le_rfl _ in0 part with ok|⟨i,hi,ins⟩
  · exact Or.inl ok
  have B := sm
  unfold size at B
  have m := Nat.mul_le_mul_right l dlow
  have ll : l≤G/(16*D) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).2
    rw [show l*(16*D)=16*(D*l) by ring]
    omega
  have ll' : l≤260 := by
    have : 1*l≤d*l := Nat.mul_le_mul_right l hd
    omega
  have wmin:=minw hl ll' cap
  have hh (p : Pt) (pp : dom p x) : heightStep D p≤u := by
    by_cases lt : D<5
    · have press : p.h≤D*u := by simpa only [smallD lt,x] using pp.1
      simp only [heightStep,if_pos lt]
      apply Nat.lt_succ_iff.mp
      apply (Nat.div_lt_iff_lt_mul dpos).2
      rw [Nat.succ_mul,Nat.mul_comm u D]
      omega
    · simp only [heightStep,if_neg lt];omega
  have cl (p : Pt) (pp : dom p x) : dom (adjust F D p) x := by
    refine ⟨max_le pp.1 (Nat.mul_le_mul dlow (hh p pp)),pp.2.1,?_,
      max_le pp.2.2.2 (pp.2.2.1.trans hz)⟩
    change (if F then max p.a p.z else p.a)≤a
    split
    · exact max_le pp.2.2.1 (pp.2.2.2.trans (zf (by assumption)).symm.le)
    · exact pp.2.2.1
  have ff (p : Pt) (pp : dom p x) :=
    fit dpos dlow (hh p pp) pp.1 pp.2.1 pp.2.2.1 pp.2.2.2 wmin hl hw live sg ve sm
  have ct:=List.all_eq_true.mp (cost D dpos dhigh (fun hs ↦ by simp [D,one hs])) i (List.mem_range.mpr hi)
  have yes:=List.all_eq_true.mp ct (l-1) (List.mem_range.mpr (by omega))
  rw [show l-1+1=l by omega] at yes
  obtain ⟨j,hj,hit⟩ := last_ok x cl (fun p pp ↦ (ff p pp).1) 4 _ ins yes
  rcases hit with ⟨sd,dd,uu,kk,aa,zm,zM,ls,ww,vv⟩
  have vv' := (ff x ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩).2
  have eq := smallD sd
  rw [eq] at sd dd uu
  exact Or.inr ⟨j,hj,sd,dd,uu,kk,aa,zm,zM,ls,ww.trans wmin,vv'.trans vv⟩

end FS
end

section
namespace FS

def ba16e : ℕ := 919501649372889777036864218686844594546115348476145051121060973522127329261974295043324238642981917097673399654671814226039084623470641967954307944071568482301813981652451102137396645783107516361120059587147868954336932900811884445474804495521253580712878160453578906553942283123855962509568320879984095547441366395044828526721200028826074537648633298767008805382433504889081903649466639
def nega16e : ℕ := 307653876302794996614916608804483324183708995832943730355084023575602164673339739481333464814135162548129304424814686547397702162635197806340913764763759077177322477814131834290187183245598725367488020238054225023854324299165673140838346877517868568304664315113497464512496699109761125338362365563390866859407069223678575034389558551330565854984589721592255896821359751804219130049781038495910228845780326590415094370105559188648899394442184575764980472756846697446005986712128547432659399516101581925712093433128498217065524214104259382267132891396589388583492841549970589669744459717157635231444299028532616004786149123701799950227620097
private theorem parta16e : partition ba16e 46 nega16e 76 46 ⟨1,2,1,1⟩=true := by decide +kernel
private theorem costa16e_1 : checkCost false 2984 1 nega16e 76 0 0=true := by decide +kernel
private theorem costa16e_2 : checkCost false 2984 2 nega16e 76 0 0=true := by decide +kernel
private theorem costa16e_3 : checkCost false 2984 3 nega16e 76 0 0=true := by decide +kernel
private theorem costa16e_4 : checkCost false 2984 4 nega16e 76 0 0=true := by decide +kernel
private theorem costa16e_5 : checkCost false 2984 5 nega16e 76 0 0=true := by decide +kernel
private theorem costa16e (d : ℕ) (hd : 0<d) (hh : d≤5) (one : false=true → d=1) : checkCost false 2984 d nega16e 76 0 0=true := by
  interval_cases d
  · exact costa16e_1
  · exact costa16e_2
  · exact costa16e_3
  · exact costa16e_4
  · exact costa16e_5
private theorem riska16e (i : ℕ) (hi : i<46) : (2:ℚ)^(ForsRisk.coord ba16e i 3) < ForsRisk.risk 65536 (ForsRisk.coord ba16e i 0) (ForsRisk.coord ba16e i 1) (ForsRisk.coord ba16e i 2)*2^128 := by
  interval_cases i
  · apply ForsRisk.at_list 16 15 82 4 22 [14,15,16,17,18,19,20] <;> decide +kernel
  · apply ForsRisk.at_list 16 44 5 19 22 [1] <;> decide +kernel
  · apply ForsRisk.at_list 16 42 17 5 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 16 30 62 2 22 [3] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 23 8 22 [14,15,16,17] <;> decide +kernel
  · apply ForsRisk.at_list 16 38 8 12 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 16 26 29 4 22 [3] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 14 11 22 [11,12,13] <;> decide +kernel
  · apply ForsRisk.at_list 16 16 30 6 22 [10,11] <;> decide +kernel
  · apply ForsRisk.at_list 16 26 15 7 22 [2] <;> decide +kernel
  · apply ForsRisk.at_list 16 26 7 16 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 16 32 10 10 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 16 12 10 16 22 [19,20,21,22,23,24,25,26,27] <;> decide +kernel
  · apply ForsRisk.at_list 16 36 31 3 21 [2] <;> decide +kernel
  · apply ForsRisk.at_list 16 13 17 10 22 [18] <;> decide +kernel
  · apply ForsRisk.at_list 16 24 19 6 22 [2,3,4] <;> decide +kernel
  · apply ForsRisk.at_list 16 11 13 14 22 [36,37,38,39,40,41,42,43,44,45,46,47,48] <;> decide +kernel
  · apply ForsRisk.at_list 16 27 6 19 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 16 24 12 9 22 [2] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 9 16 21 [7,8,9,10,11] <;> decide +kernel
  · apply ForsRisk.at_list 16 20 9 13 22 [2] <;> decide +kernel
  · apply ForsRisk.at_list 16 8 11 18 22 [265] <;> decide +kernel
  · apply ForsRisk.at_list 16 11 9 18 22 [38,39] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 10 14 22 [10] <;> decide +kernel
  · apply ForsRisk.at_list 16 24 8 14 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 16 26 9 12 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 16 13 8 18 22 [13] <;> decide +kernel
  · apply ForsRisk.at_list 16 23 11 10 22 [2] <;> decide +kernel
  · apply ForsRisk.at_list 16 23 14 8 22 [2,3] <;> decide +kernel
  · apply ForsRisk.at_list 16 41 5 20 22 [1] <;> decide +kernel
  · apply ForsRisk.at_list 16 42 11 8 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 16 13 11 14 22 [14,15,16,17] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 12 12 22 [11] <;> decide +kernel
  · apply ForsRisk.at_list 16 16 7 19 21 [3,4,5] <;> decide +kernel
  · apply ForsRisk.at_list 16 19 8 15 22 [2] <;> decide +kernel
  · apply ForsRisk.at_list 16 19 10 12 22 [3] <;> decide +kernel
  · apply ForsRisk.at_list 16 12 9 17 22 [22] <;> decide +kernel
  · apply ForsRisk.at_list 16 13 9 17 19 [11,12,13,14,15,16,17] <;> decide +kernel
  · apply ForsRisk.at_list 16 13 10 15 22 [14,15] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 8 18 20 [7,8,9,10,11] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 15 11 16 [8,9,10,11,12,13,14,15,16,17] <;> decide +kernel
  · apply ForsRisk.at_list 16 18 20 7 22 [5,6] <;> decide +kernel
  · apply ForsRisk.at_list 16 20 8 15 21 [2,3] <;> decide +kernel
  · apply ForsRisk.at_list 16 21 7 17 22 [1,2,3] <;> decide +kernel
  · apply ForsRisk.at_list 16 22 7 17 20 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 16 24 10 11 22 [1,2,3] <;> decide +kernel
theorem lowera16e (d u k a z w l s : ℕ) (hd : 0<d) (hu : 0<u) (hk : 2≤k) (ha : 0<a)
    (hz : a≤z) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l) (live : 0<Fintype.card (PorsRadix.layer w l s))
    (zf : false=true → a=z) (one : false=true → d=1)
    (ve : gasLow (size d (d*u) k a l) (verify d u k a w l s)<189169)
    (sg : sign d u k a z w l s≤10000000) (sec : ForsRisk.risk 65536 (d*u) k a*2^128≤(2:ℚ)^z) :
    2984≤size d (d*u) k a l := by
  by_contra! cheap
  rcases useTables (by decide) parta16e costa16e d u k a z w l s hd hu hk ha hz hl hw cap live sg zf one ve cheap with risk | ⟨i,hi,hit⟩
  · exact (not_lt_of_ge sec) (ForsRisk.spread riska16e risk)
  · omega

def ba16f : ℕ := 5994615764780094228543357648272489524539582421766041965058915634502256181722407765962394575281828295160884246636333136230179722599522517571067038796326297808315841036310733992533736165837708543851828326055915847467561275830770364283029823084031162825361676275671896763388540069410285982
def nega16f : ℕ := 4325338338258891756113580840310816690861719065593705213660992082012928623167283226938619932673154645652789652497843214453431796425277952478394989341581971749294924153278817876889034632349321594714584871831048177463807979059565012117326106421918056220242803171451090457829608731793986162370745558654373802065952051218929177983196398607667137886563589367003381925501411518310580770694983599316337841829063663238256013631528325976809328730630662434799756698515664305633256160404462428205563623714296082277657501809048769806054587617206956259901006513315273642192021661149075366418219288523817384611207985060568345460459327728800938920612750967091706516403165850103622654431506806137417444095545566363362289100608896484762987403024787209784375635662880126253616826255635110958965420600216261073433542913
private theorem parta16f : partition ba16f 34 nega16f 95 34 ⟨1,2,1,1⟩=true := by decide +kernel
private theorem costa16f_1 : checkCost true 3016 1 nega16f 95 0 0=true := by decide +kernel
private theorem costa16f_2 : checkCost true 3016 2 nega16f 95 0 0=true := by decide +kernel
private theorem costa16f_3 : checkCost true 3016 3 nega16f 95 0 0=true := by decide +kernel
private theorem costa16f_4 : checkCost true 3016 4 nega16f 95 0 0=true := by decide +kernel
private theorem costa16f_5 : checkCost true 3016 5 nega16f 95 0 0=true := by decide +kernel
private theorem costa16f (d : ℕ) (hd : 0<d) (hh : d≤5) (one : false=true → d=1) : checkCost true 3016 d nega16f 95 0 0=true := by
  interval_cases d
  · exact costa16f_1
  · exact costa16f_2
  · exact costa16f_3
  · exact costa16f_4
  · exact costa16f_5
private theorem riska16f (i : ℕ) (hi : i<34) : (2:ℚ)^(ForsRisk.coord ba16f i 3) < ForsRisk.risk 65536 (ForsRisk.coord ba16f i 0) (ForsRisk.coord ba16f i 1) (ForsRisk.coord ba16f i 2)*2^128 := by
  interval_cases i
  · apply ForsRisk.at_list 16 30 83 2 2 [3,4] <;> decide +kernel
  · apply ForsRisk.at_list 16 44 20 5 5 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 16 15 41 6 7 [13,14,15,16,17,18,19] <;> decide +kernel
  · apply ForsRisk.at_list 16 43 5 20 20 [1] <;> decide +kernel
  · apply ForsRisk.at_list 16 36 9 12 12 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 18 10 10 [12,13,14,15] <;> decide +kernel
  · apply ForsRisk.at_list 16 20 21 7 8 [3,4,5,6,7] <;> decide +kernel
  · apply ForsRisk.at_list 16 26 30 4 20 [3] <;> decide +kernel
  · apply ForsRisk.at_list 16 15 14 11 16 [5,6,7,8,9,10,11,12,13] <;> decide +kernel
  · apply ForsRisk.at_list 16 26 15 8 9 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 16 33 11 10 11 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 16 8 12 18 18 [246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288] <;> decide +kernel
  · apply ForsRisk.at_list 16 13 13 13 15 [12,13,14,15,16,17,18,19,20,21,22] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 11 14 16 [7,8,9,10,11,12,13,14] <;> decide +kernel
  · apply ForsRisk.at_list 16 26 7 17 16 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 16 33 42 3 4 [2] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 8 18 20 [7,8,9,10,11] <;> decide +kernel
  · apply ForsRisk.at_list 16 24 6 20 20 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 16 24 8 15 15 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 16 24 10 12 13 [1,2,3] <;> decide +kernel
  · apply ForsRisk.at_list 16 8 19 14 20 [254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291] <;> decide +kernel
  · apply ForsRisk.at_list 16 11 9 18 20 [39] <;> decide +kernel
  · apply ForsRisk.at_list 16 12 10 16 20 [23,24] <;> decide +kernel
  · apply ForsRisk.at_list 16 13 9 17 19 [11,12,13,14,15,16,17] <;> decide +kernel
  · apply ForsRisk.at_list 16 13 10 15 20 [14] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 9 16 20 [9,10] <;> decide +kernel
  · apply ForsRisk.at_list 16 16 8 17 18 [4,5,6] <;> decide +kernel
  · apply ForsRisk.at_list 16 18 7 18 20 [2] <;> decide +kernel
  · apply ForsRisk.at_list 16 20 9 14 15 [2,3] <;> decide +kernel
  · apply ForsRisk.at_list 16 22 7 17 20 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 16 22 12 10 16 [2,3] <;> decide +kernel
  · apply ForsRisk.at_list 16 24 16 7 20 [2] <;> decide +kernel
  · apply ForsRisk.at_list 16 36 39 3 4 [2] <;> decide +kernel
  · apply ForsRisk.at_list 16 44 4 20 20 [1] <;> decide +kernel
theorem lowera16f (d u k a z w l s : ℕ) (hd : 0<d) (hu : 0<u) (hk : 2≤k) (ha : 0<a)
    (hz : a≤z) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l) (live : 0<Fintype.card (PorsRadix.layer w l s))
    (zf : true=true → a=z) (one : false=true → d=1)
    (ve : gasLow (size d (d*u) k a l) (verify d u k a w l s)<189169)
    (sg : sign d u k a z w l s≤10000000) (sec : ForsRisk.risk 65536 (d*u) k a*2^128≤(2:ℚ)^z) :
    3016≤size d (d*u) k a l := by
  by_contra! cheap
  rcases useTables (by decide) parta16f costa16f d u k a z w l s hd hu hk ha hz hl hw cap live sg zf one ve cheap with risk | ⟨i,hi,hit⟩
  · exact (not_lt_of_ge sec) (ForsRisk.spread riska16f risk)
  · omega

def ba20e : ℕ := 177213920238711728427062228213393810223036085316813489887833172252694184879526699844314266160300146904384113046974106246865933491676904417248182710841373567279351332587718599707075179113795641385119032389057065511909026246786335229294238227439564772173427957898346937735173631616295809709168435318804239662740630754944375940949423183709297820436952886159
def nega20e : ℕ := 158366904265266679705650975674627320627932411453275075623962556555603642731906120118821009842418895965436047658057130352358347322575293678563561279443345143209136666179346737822574700533626307624370024733014346522322335798466366366548019211013534810232380592537039443420667991002911541121159253353880166078916828179602321479128712135997911625401652058461653554085968176706967075022788394451189644102626689940664340325529724119695334914976100153181447123079235733816371524810807292068038252878501801505106150634438687051318520821266731751698744973795016961
private theorem parta20e : partition ba20e 42 nega20e 66 42 ⟨1,2,1,1⟩=true := by decide +kernel
private theorem costa20e_1 : checkCost false 3160 1 nega20e 66 0 0=true := by decide +kernel
private theorem costa20e_2 : checkCost false 3160 2 nega20e 66 0 0=true := by decide +kernel
private theorem costa20e_3 : checkCost false 3160 3 nega20e 66 0 0=true := by decide +kernel
private theorem costa20e_4 : checkCost false 3160 4 nega20e 66 0 0=true := by decide +kernel
private theorem costa20e_5 : checkCost false 3160 5 nega20e 66 0 0=true := by decide +kernel
private theorem costa20e (d : ℕ) (hd : 0<d) (hh : d≤5) (one : false=true → d=1) : checkCost false 3160 d nega20e 66 0 0=true := by
  interval_cases d
  · exact costa20e_1
  · exact costa20e_2
  · exact costa20e_3
  · exact costa20e_4
  · exact costa20e_5
private theorem riska20e (i : ℕ) (hi : i<42) : (2:ℚ)^(ForsRisk.coord ba20e i 3) < ForsRisk.risk 1048576 (ForsRisk.coord ba20e i 0) (ForsRisk.coord ba20e i 1) (ForsRisk.coord ba20e i 2)*2^128 := by
  interval_cases i
  · apply ForsRisk.at_list 20 15 87 6 22 [62,63,64] <;> decide +kernel
  · apply ForsRisk.at_list 20 45 10 9 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 20 30 43 3 22 [3] <;> decide +kernel
  · apply ForsRisk.at_list 20 48 5 19 22 [1] <;> decide +kernel
  · apply ForsRisk.at_list 20 14 19 12 22 [71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88] <;> decide +kernel
  · apply ForsRisk.at_list 20 41 18 5 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 20 14 11 16 22 [73] <;> decide +kernel
  · apply ForsRisk.at_list 20 47 87 1 22 [2] <;> decide +kernel
  · apply ForsRisk.at_list 20 26 26 5 22 [3,4,5] <;> decide +kernel
  · apply ForsRisk.at_list 20 30 7 16 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 20 22 20 7 22 [5,6] <;> decide +kernel
  · apply ForsRisk.at_list 20 27 14 8 22 [2,3] <;> decide +kernel
  · apply ForsRisk.at_list 20 13 10 18 22 [136] <;> decide +kernel
  · apply ForsRisk.at_list 20 20 14 10 22 [6,7,8] <;> decide +kernel
  · apply ForsRisk.at_list 20 28 10 11 22 [1,2,3] <;> decide +kernel
  · apply ForsRisk.at_list 20 36 6 18 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 20 12 22 13 22 [266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285] <;> decide +kernel
  · apply ForsRisk.at_list 20 21 9 14 22 [4] <;> decide +kernel
  · apply ForsRisk.at_list 20 26 17 7 21 [2,3,4] <;> decide +kernel
  · apply ForsRisk.at_list 20 13 12 16 22 [138] <;> decide +kernel
  · apply ForsRisk.at_list 20 16 8 19 22 [21,22] <;> decide +kernel
  · apply ForsRisk.at_list 20 20 11 12 22 [6] <;> decide +kernel
  · apply ForsRisk.at_list 20 22 7 18 21 [2,3] <;> decide +kernel
  · apply ForsRisk.at_list 20 24 8 15 21 [2,3] <;> decide +kernel
  · apply ForsRisk.at_list 20 45 5 20 22 [1] <;> decide +kernel
  · apply ForsRisk.at_list 20 21 8 16 22 [3,4,5] <;> decide +kernel
  · apply ForsRisk.at_list 20 24 12 10 21 [2,3] <;> decide +kernel
  · apply ForsRisk.at_list 20 28 8 14 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 20 36 11 9 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 20 36 34 3 22 [2] <;> decide +kernel
  · apply ForsRisk.at_list 20 16 10 16 22 [19,20,21,22,23,24,25,26,27] <;> decide +kernel
  · apply ForsRisk.at_list 20 16 15 12 21 [23,24,25,26,27,28,29,30] <;> decide +kernel
  · apply ForsRisk.at_list 20 20 7 19 21 [3,4,5] <;> decide +kernel
  · apply ForsRisk.at_list 20 22 8 16 19 [2,3,4] <;> decide +kernel
  · apply ForsRisk.at_list 20 22 9 14 20 [3,4] <;> decide +kernel
  · apply ForsRisk.at_list 20 22 13 10 20 [3,4,5] <;> decide +kernel
  · apply ForsRisk.at_list 20 23 10 12 22 [3] <;> decide +kernel
  · apply ForsRisk.at_list 20 23 11 11 22 [3] <;> decide +kernel
  · apply ForsRisk.at_list 20 24 9 13 22 [2] <;> decide +kernel
  · apply ForsRisk.at_list 20 25 7 17 22 [1,2,3] <;> decide +kernel
  · apply ForsRisk.at_list 20 26 9 13 19 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 20 35 8 13 22 [1,2] <;> decide +kernel
theorem lowera20e (d u k a z w l s : ℕ) (hd : 0<d) (hu : 0<u) (hk : 2≤k) (ha : 0<a)
    (hz : a≤z) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l) (live : 0<Fintype.card (PorsRadix.layer w l s))
    (zf : false=true → a=z) (one : false=true → d=1)
    (ve : gasLow (size d (d*u) k a l) (verify d u k a w l s)<189169)
    (sg : sign d u k a z w l s≤10000000) (sec : ForsRisk.risk 1048576 (d*u) k a*2^128≤(2:ℚ)^z) :
    3160≤size d (d*u) k a l := by
  by_contra! cheap
  rcases useTables (by decide) parta20e costa20e d u k a z w l s hd hu hk ha hz hl hw cap live sg zf one ve cheap with risk | ⟨i,hi,hit⟩
  · exact (not_lt_of_ge sec) (ForsRisk.spread riska20e risk)
  · omega

def ba20f : ℕ := 15991333624664797705154069767709744090953144231580780899892941934128269662940808382640733991579148870119469295092694086482478370390658361494401052474012330009930822387061499932602372110538854511969713744977345450601065063843991769951247
def nega20f : ℕ := 220731248864633336818805062365131728659678465547591647972359619356086990100251209312305946748981187351915021794808766864984377202792315587085299022928067914055802316875687995291095668738333654432795118980649554011637721053050987757942551010574199246045327270860490744306261299888796281675092094604253098402076004048121207468906772356717914707867141916534261468884955891431584203912831456724261163477911506501769508387604056215547393878668822448355173829115941872793063084528458984606201845643519004810487361539777244627838398206225367115782778110375184500521038187436704730783589313502951231209729
private theorem parta20f : partition ba20f 28 nega20f 71 28 ⟨1,2,1,1⟩=true := by decide +kernel
private theorem costa20f_1 : checkCost true 3192 1 nega20f 71 0 0=true := by decide +kernel
private theorem costa20f_2 : checkCost true 3192 2 nega20f 71 0 0=true := by decide +kernel
private theorem costa20f_3 : checkCost true 3192 3 nega20f 71 0 0=true := by decide +kernel
private theorem costa20f_4 : checkCost true 3192 4 nega20f 71 0 0=true := by decide +kernel
private theorem costa20f_5 : checkCost true 3192 5 nega20f 71 0 0=true := by decide +kernel
private theorem costa20f (d : ℕ) (hd : 0<d) (hh : d≤5) (one : false=true → d=1) : checkCost true 3192 d nega20f 71 0 0=true := by
  interval_cases d
  · exact costa20f_1
  · exact costa20f_2
  · exact costa20f_3
  · exact costa20f_4
  · exact costa20f_5
private theorem riska20f (i : ℕ) (hi : i<28) : (2:ℚ)^(ForsRisk.coord ba20f i 3) < ForsRisk.risk 1048576 (ForsRisk.coord ba20f i 0) (ForsRisk.coord ba20f i 1) (ForsRisk.coord ba20f i 2)*2^128 := by
  interval_cases i
  · apply ForsRisk.at_list 20 15 88 6 20 [63,64] <;> decide +kernel
  · apply ForsRisk.at_list 20 44 26 4 4 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 20 48 5 19 20 [1] <;> decide +kernel
  · apply ForsRisk.at_list 20 15 21 11 13 [43,44,45,46,47,48,49,50,51,52] <;> decide +kernel
  · apply ForsRisk.at_list 20 27 67 3 4 [4,5,6,7] <;> decide +kernel
  · apply ForsRisk.at_list 20 36 14 8 8 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 20 14 12 16 19 [60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88] <;> decide +kernel
  · apply ForsRisk.at_list 20 24 21 7 8 [3,4,5,6,7] <;> decide +kernel
  · apply ForsRisk.at_list 20 36 8 14 14 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 20 14 10 18 20 [66,67,68,69,70,71,72,73,74,75,76,77,78,79] <;> decide +kernel
  · apply ForsRisk.at_list 20 12 22 13 20 [273,274,275,276,277] <;> decide +kernel
  · apply ForsRisk.at_list 20 26 7 17 20 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 20 26 10 12 16 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 20 26 12 10 16 [2,3] <;> decide +kernel
  · apply ForsRisk.at_list 20 26 23 6 10 [3,4] <;> decide +kernel
  · apply ForsRisk.at_list 20 36 43 3 5 [2,3] <;> decide +kernel
  · apply ForsRisk.at_list 20 18 10 15 17 [8,9,10,11] <;> decide +kernel
  · apply ForsRisk.at_list 20 22 16 9 11 [4,5] <;> decide +kernel
  · apply ForsRisk.at_list 20 24 9 14 15 [2,3] <;> decide +kernel
  · apply ForsRisk.at_list 20 28 6 20 20 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 20 39 7 17 7 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 20 47 5 20 20 [1] <;> decide +kernel
  · apply ForsRisk.at_list 20 13 13 16 20 [129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] <;> decide +kernel
  · apply ForsRisk.at_list 20 18 8 18 20 [7,8,9,10,11] <;> decide +kernel
  · apply ForsRisk.at_list 20 22 7 18 20 [2] <;> decide +kernel
  · apply ForsRisk.at_list 20 22 8 16 19 [2,3,4] <;> decide +kernel
  · apply ForsRisk.at_list 20 22 11 12 16 [3,4,5] <;> decide +kernel
  · apply ForsRisk.at_list 20 24 8 15 20 [2] <;> decide +kernel
theorem lowera20f (d u k a z w l s : ℕ) (hd : 0<d) (hu : 0<u) (hk : 2≤k) (ha : 0<a)
    (hz : a≤z) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l) (live : 0<Fintype.card (PorsRadix.layer w l s))
    (zf : true=true → a=z) (one : false=true → d=1)
    (ve : gasLow (size d (d*u) k a l) (verify d u k a w l s)<189169)
    (sg : sign d u k a z w l s≤10000000) (sec : ForsRisk.risk 1048576 (d*u) k a*2^128≤(2:ℚ)^z) :
    3192≤size d (d*u) k a l := by
  by_contra! cheap
  rcases useTables (by decide) parta20f costa20f d u k a z w l s hd hu hk ha hz hl hw cap live sg zf one ve cheap with risk | ⟨i,hi,hit⟩
  · exact (not_lt_of_ge sec) (ForsRisk.spread riska20f risk)
  · omega

def bs16e : ℕ := 12613895987195024470461214868191218938623129267598707780980403776668643635663359728534800296624444034466239190944908400085995029818160949866800681852549770830847273032430784369279015116662188303
def negs16e : ℕ := 4160080889836459333380303490238128323947128751963085774335323787115496342649806041999138291566053974888593567890635709744866023222890234318126540522988544079480022529134651532694023219748774635984071944015712658816105041809468597725834078100760539437220225322166796545
private theorem parts16e : partition bs16e 23 negs16e 32 23 ⟨1,2,1,1⟩=true := by decide +kernel
private theorem costs16e_1 : checkCost false 3044 1 negs16e 32 0 0=true := by decide +kernel
private theorem costs16e (d : ℕ) (hd : 0<d) (hh : d≤5) (one : true=true → d=1) : checkCost false 3044 d negs16e 32 0 0=true := by
  obtain rfl := one rfl
  exact costs16e_1
private theorem risks16e (i : ℕ) (hi : i<23) : (2:ℚ)^(ForsRisk.coord bs16e i 3) < ForsRisk.risk 65536 (ForsRisk.coord bs16e i 0) (ForsRisk.coord bs16e i 1) (ForsRisk.coord bs16e i 2)*2^128 := by
  interval_cases i
  · apply ForsRisk.at_list 16 15 82 4 22 [14,15,16,17,18,19,20] <;> decide +kernel
  · apply ForsRisk.at_list 16 15 7 19 22 [5] <;> decide +kernel
  · apply ForsRisk.at_list 16 15 26 7 22 [10,11,12,13,14,15] <;> decide +kernel
  · apply ForsRisk.at_list 16 15 15 10 22 [6,7,8,9,10,11,12] <;> decide +kernel
  · apply ForsRisk.at_list 16 11 19 11 22 [45,46,47] <;> decide +kernel
  · apply ForsRisk.at_list 16 11 13 14 22 [36,37,38,39,40,41,42,43,44,45,46,47,48] <;> decide +kernel
  · apply ForsRisk.at_list 16 12 10 16 22 [19,20,21,22,23,24,25,26,27] <;> decide +kernel
  · apply ForsRisk.at_list 16 11 84 6 22 [62] <;> decide +kernel
  · apply ForsRisk.at_list 16 15 10 14 21 [5,6,7,8,9,10] <;> decide +kernel
  · apply ForsRisk.at_list 16 13 12 13 22 [15,16] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 9 16 21 [7,8,9,10,11] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 19 9 22 [11,12,13,14,15,16] <;> decide +kernel
  · apply ForsRisk.at_list 16 8 11 18 22 [265] <;> decide +kernel
  · apply ForsRisk.at_list 16 13 8 18 22 [13] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 7 20 22 [7,8,9] <;> decide +kernel
  · apply ForsRisk.at_list 16 15 13 11 22 [8,9] <;> decide +kernel
  · apply ForsRisk.at_list 16 11 9 18 22 [38,39] <;> decide +kernel
  · apply ForsRisk.at_list 16 13 11 14 22 [14,15,16,17] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 11 13 22 [10] <;> decide +kernel
  · apply ForsRisk.at_list 16 15 8 17 22 [5,6,7] <;> decide +kernel
  · apply ForsRisk.at_list 16 12 9 17 22 [22] <;> decide +kernel
  · apply ForsRisk.at_list 16 13 9 17 19 [11,12,13,14,15,16,17] <;> decide +kernel
  · apply ForsRisk.at_list 16 13 10 15 22 [14,15] <;> decide +kernel
theorem lowers16e (d u k a z w l s : ℕ) (hd : 0<d) (hu : 0<u) (hk : 2≤k) (ha : 0<a)
    (hz : a≤z) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l) (live : 0<Fintype.card (PorsRadix.layer w l s))
    (zf : false=true → a=z) (one : true=true → d=1)
    (ve : gasLow (size d (d*u) k a l) (verify d u k a w l s)<189169)
    (sg : sign d u k a z w l s≤10000000) (sec : ForsRisk.risk 65536 (d*u) k a*2^128≤(2:ℚ)^z) :
    3044≤size d (d*u) k a l := by
  by_contra! cheap
  rcases useTables (by decide) parts16e costs16e d u k a z w l s hd hu hk ha hz hl hw cap live sg zf one ve cheap with risk | ⟨i,hi,hit⟩
  · exact (not_lt_of_ge sec) (ForsRisk.spread risks16e risk)
  · omega

def bs16f : ℕ := 114237492839546719108499556183753111428099594060381460371336477766539931458085456108035676789856529233296460109906716655659160971586191
def negs16f : ℕ := 1556471048172445018639666635513845252277730210470832480873393515508798963923507957374776446165741958007866588435199826190831133174176008214076590949719812918570978178619388666617551633712522444685094342260182450675996460089698092123086008238467246257990475997485644488289772113954884239170699747109432578760720389259521
private theorem parts16f : partition bs16f 16 negs16f 38 16 ⟨1,2,1,1⟩=true := by decide +kernel
private theorem costs16f_1 : checkCost true 3076 1 negs16f 38 0 0=true := by decide +kernel
private theorem costs16f (d : ℕ) (hd : 0<d) (hh : d≤5) (one : true=true → d=1) : checkCost true 3076 d negs16f 38 0 0=true := by
  obtain rfl := one rfl
  exact costs16f_1
private theorem risks16f (i : ℕ) (hi : i<16) : (2:ℚ)^(ForsRisk.coord bs16f i 3) < ForsRisk.risk 65536 (ForsRisk.coord bs16f i 0) (ForsRisk.coord bs16f i 1) (ForsRisk.coord bs16f i 2)*2^128 := by
  interval_cases i
  · apply ForsRisk.at_list 16 15 85 4 19 [16,17,18,19,20] <;> decide +kernel
  · apply ForsRisk.at_list 16 15 29 7 11 [12,13,14] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 18 10 10 [12,13,14,15] <;> decide +kernel
  · apply ForsRisk.at_list 16 15 6 20 20 [5] <;> decide +kernel
  · apply ForsRisk.at_list 16 15 14 11 16 [5,6,7,8,9,10,11,12,13] <;> decide +kernel
  · apply ForsRisk.at_list 16 8 19 14 20 [254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291] <;> decide +kernel
  · apply ForsRisk.at_list 16 15 9 16 16 [5,6,7,8] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 8 18 20 [7,8,9,10,11] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 11 14 16 [7,8,9,10,11,12,13,14] <;> decide +kernel
  · apply ForsRisk.at_list 16 9 11 17 20 [137] <;> decide +kernel
  · apply ForsRisk.at_list 16 12 13 13 20 [25] <;> decide +kernel
  · apply ForsRisk.at_list 16 15 12 12 20 [7,8,9] <;> decide +kernel
  · apply ForsRisk.at_list 16 11 9 18 20 [39] <;> decide +kernel
  · apply ForsRisk.at_list 16 12 10 16 20 [23,24] <;> decide +kernel
  · apply ForsRisk.at_list 16 13 9 17 19 [11,12,13,14,15,16,17] <;> decide +kernel
  · apply ForsRisk.at_list 16 13 10 15 20 [14] <;> decide +kernel
theorem lowers16f (d u k a z w l s : ℕ) (hd : 0<d) (hu : 0<u) (hk : 2≤k) (ha : 0<a)
    (hz : a≤z) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l) (live : 0<Fintype.card (PorsRadix.layer w l s))
    (zf : true=true → a=z) (one : true=true → d=1)
    (ve : gasLow (size d (d*u) k a l) (verify d u k a w l s)<189169)
    (sg : sign d u k a z w l s≤10000000) (sec : ForsRisk.risk 65536 (d*u) k a*2^128≤(2:ℚ)^z) :
    3076≤size d (d*u) k a l := by
  by_contra! cheap
  rcases useTables (by decide) parts16f costs16f d u k a z w l s hd hu hk ha hz hl hw cap live sg zf one ve cheap with risk | ⟨i,hi,hit⟩
  · exact (not_lt_of_ge sec) (ForsRisk.spread risks16f risk)
  · omega

def bs20e : ℕ := 233131249095556630044277752811418536842756856941572360747215212900342909016524478617790535505692325996303601457362367385662628124870075053875162669831659540546931578782991829947857034609140139375115323197544495048652431
def negs20e : ℕ := 80467667195222391326763245939355850670440960395591027828545173383860065484140228041224857516596049890184924173712738961994599025052295957723984293284827889735300455099255661083440462297149466600123863878075040929289796099138738467943631993975666914184977759046395169595418421329574045667049729
private theorem parts20e : partition bs20e 26 negs20e 35 26 ⟨1,2,1,1⟩=true := by decide +kernel
private theorem costs20e_1 : checkCost false 3908 1 negs20e 35 0 0=true := by decide +kernel
private theorem costs20e (d : ℕ) (hd : 0<d) (hh : d≤5) (one : true=true → d=1) : checkCost false 3908 d negs20e 35 0 0=true := by
  obtain rfl := one rfl
  exact costs20e_1
private theorem risks20e (i : ℕ) (hi : i<26) : (2:ℚ)^(ForsRisk.coord bs20e i 3) < ForsRisk.risk 1048576 (ForsRisk.coord bs20e i 0) (ForsRisk.coord bs20e i 1) (ForsRisk.coord bs20e i 2)*2^128 := by
  interval_cases i
  · apply ForsRisk.at_list 20 15 109 5 22 [59] <;> decide +kernel
  · apply ForsRisk.at_list 20 15 29 9 22 [50,51,52,53] <;> decide +kernel
  · apply ForsRisk.at_list 20 15 8 20 22 [36,37,38,39,40] <;> decide +kernel
  · apply ForsRisk.at_list 20 14 19 12 22 [71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88] <;> decide +kernel
  · apply ForsRisk.at_list 20 12 16 15 22 [263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278] <;> decide +kernel
  · apply ForsRisk.at_list 20 12 11 18 22 [265] <;> decide +kernel
  · apply ForsRisk.at_list 20 13 35 10 22 [152,153,154,155,156] <;> decide +kernel
  · apply ForsRisk.at_list 20 15 13 14 22 [36,37,38,39,40,41,42,43,44,45,46,47,48] <;> decide +kernel
  · apply ForsRisk.at_list 20 15 17 12 20 [32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] <;> decide +kernel
  · apply ForsRisk.at_list 20 15 10 17 21 [33,34,35,36,37,38,39,40,41,42,43,44,45,46] <;> decide +kernel
  · apply ForsRisk.at_list 20 14 13 15 21 [65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85] <;> decide +kernel
  · apply ForsRisk.at_list 20 14 14 14 22 [75,76] <;> decide +kernel
  · apply ForsRisk.at_list 20 12 12 17 22 [266] <;> decide +kernel
  · apply ForsRisk.at_list 20 12 14 16 22 [265,266,267,268,269,270,271,272] <;> decide +kernel
  · apply ForsRisk.at_list 20 13 10 18 22 [136] <;> decide +kernel
  · apply ForsRisk.at_list 20 14 16 13 22 [76,77,78] <;> decide +kernel
  · apply ForsRisk.at_list 20 12 12 18 18 [246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288] <;> decide +kernel
  · apply ForsRisk.at_list 20 13 11 17 22 [137] <;> decide +kernel
  · apply ForsRisk.at_list 20 13 12 16 22 [138] <;> decide +kernel
  · apply ForsRisk.at_list 20 13 12 17 18 [127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] <;> decide +kernel
  · apply ForsRisk.at_list 20 14 11 16 22 [73] <;> decide +kernel
  · apply ForsRisk.at_list 20 14 11 17 18 [67,68,69,70,71,72,73,74,75,76,77,78] <;> decide +kernel
  · apply ForsRisk.at_list 20 14 12 16 19 [60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88] <;> decide +kernel
  · apply ForsRisk.at_list 20 15 11 15 22 [40] <;> decide +kernel
  · exact ForsRisk.thin_special
  · exact ForsRisk.thin_special_low
theorem lowers20e (d u k a z w l s : ℕ) (hd : 0<d) (hu : 0<u) (hk : 2≤k) (ha : 0<a)
    (hz : a≤z) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l) (live : 0<Fintype.card (PorsRadix.layer w l s))
    (zf : false=true → a=z) (one : true=true → d=1)
    (ve : gasLow (size d (d*u) k a l) (verify d u k a w l s)<189169)
    (sg : sign d u k a z w l s≤10000000) (sec : ForsRisk.risk 1048576 (d*u) k a*2^128≤(2:ℚ)^z) :
    3908≤size d (d*u) k a l := by
  by_contra! cheap
  rcases useTables (by decide) parts20e costs20e d u k a z w l s hd hu hk ha hz hl hw cap live sg zf one ve cheap with risk | ⟨i,hi,hit⟩
  · exact (not_lt_of_ge sec) (ForsRisk.spread risks20e risk)
  · omega

def bs20f : ℕ := 592930057734304781959795222985932027574357892451362327328729635065260935623123537111630004194573176888716855410923151872009565476182358160917110229011758486304153762063
def negs20f : ℕ := 2169404016013712455925946391199285637589513923488117923147117404960836385574108139787182361025544253195300065444996749410880419247029637068875109386802237914174864078946674510205090370452619868400026855225378093350799044948258864659046658119775744068828172096303772298674150526341059698180918929535307287160621758625612357905532319666280148050508946869743272193
private theorem parts20f : partition bs20f 20 negs20f 43 20 ⟨1,2,1,1⟩=true := by decide +kernel
private theorem costs20f_1 : checkCost true 4084 1 negs20f 43 0 0=true := by decide +kernel
private theorem costs20f (d : ℕ) (hd : 0<d) (hh : d≤5) (one : true=true → d=1) : checkCost true 4084 d negs20f 43 0 0=true := by
  obtain rfl := one rfl
  exact costs20f_1
private theorem risks20f (i : ℕ) (hi : i<20) : (2:ℚ)^(ForsRisk.coord bs20f i 3) < ForsRisk.risk 1048576 (ForsRisk.coord bs20f i 0) (ForsRisk.coord bs20f i 1) (ForsRisk.coord bs20f i 2)*2^128 := by
  interval_cases i
  · apply ForsRisk.at_list 20 15 114 5 20 [60] <;> decide +kernel
  · apply ForsRisk.at_list 20 15 33 9 10 [46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62] <;> decide +kernel
  · apply ForsRisk.at_list 20 15 8 20 20 [38] <;> decide +kernel
  · apply ForsRisk.at_list 20 14 20 12 16 [74,75,76,77,78,79,80,81,82,83,84,85,86,87] <;> decide +kernel
  · apply ForsRisk.at_list 20 13 17 14 17 [120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166] <;> decide +kernel
  · apply ForsRisk.at_list 20 15 18 12 13 [40,41,42,43,44,45,46,47,48,49,50,51] <;> decide +kernel
  · apply ForsRisk.at_list 20 12 12 18 18 [246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288] <;> decide +kernel
  · apply ForsRisk.at_list 20 12 15 16 16 [251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287] <;> decide +kernel
  · apply ForsRisk.at_list 20 14 15 14 17 [70,71,72,73,74,75,76,77,78,79,80,81,82,83] <;> decide +kernel
  · apply ForsRisk.at_list 20 15 11 16 19 [36,37,38,39,40,41,42,43,44,45] <;> decide +kernel
  · apply ForsRisk.at_list 20 12 13 17 20 [248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288] <;> decide +kernel
  · apply ForsRisk.at_list 20 12 22 13 20 [273,274,275,276,277] <;> decide +kernel
  · apply ForsRisk.at_list 20 13 10 19 20 [123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] <;> decide +kernel
  · apply ForsRisk.at_list 20 13 12 17 18 [127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] <;> decide +kernel
  · apply ForsRisk.at_list 20 13 13 16 20 [129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149] <;> decide +kernel
  · apply ForsRisk.at_list 20 13 14 15 20 [139,140] <;> decide +kernel
  · apply ForsRisk.at_list 20 14 11 17 18 [67,68,69,70,71,72,73,74,75,76,77,78] <;> decide +kernel
  · apply ForsRisk.at_list 20 14 12 16 19 [60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88] <;> decide +kernel
  · apply ForsRisk.at_list 20 14 13 15 20 [71,72,73,74,75,76,77,78,79] <;> decide +kernel
  · apply ForsRisk.at_list 20 15 13 14 20 [41,42,43] <;> decide +kernel
theorem lowers20f (d u k a z w l s : ℕ) (hd : 0<d) (hu : 0<u) (hk : 2≤k) (ha : 0<a)
    (hz : a≤z) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l) (live : 0<Fintype.card (PorsRadix.layer w l s))
    (zf : true=true → a=z) (one : true=true → d=1)
    (ve : gasLow (size d (d*u) k a l) (verify d u k a w l s)<189169)
    (sg : sign d u k a z w l s≤10000000) (sec : ForsRisk.risk 1048576 (d*u) k a*2^128≤(2:ℚ)^z) :
    4084≤size d (d*u) k a l := by
  by_contra! cheap
  rcases useTables (by decide) parts20f costs20f d u k a z w l s hd hu hk ha hz hl hw cap live sg zf one ve cheap with risk | ⟨i,hi,hit⟩
  · exact (not_lt_of_ge sec) (ForsRisk.spread risks20f risk)
  · omega
end FS
end

section
open Finset PorsMonotone

namespace GasMoment

private theorem total (q : ℕ) (p : ℚ) : average q p (fun _ ↦ 1)=1 := by
  induction q with
  | zero => simp [average,mass]
  | succ q ih => rw [avg_step,ih]; ring

private theorem avg_add (q : ℕ) (p : ℚ) (f g : ℕ → ℚ) :
    average q p (fun r ↦ f r+g r)=average q p f+average q p g := by
  simp only [average,mul_add,sum_add_distrib]

theorem chooseMoment (q j : ℕ) (p : ℚ) :
    average q p (fun r ↦ (r.choose j : ℚ))=q.choose j*p^j := by
  induction q generalizing j with
  | zero => simp [average,mass]; cases j <;> simp [Nat.choose]
  | succ q ih =>
    cases j with
    | zero => simpa using total (q+1) p
    | succ j =>
      rw [avg_step]
      simp only [Nat.choose_succ_succ,Nat.cast_add]
      rw [avg_add,ih,ih,pow_succ]
      ring

def moment (q k : ℕ) (p : ℚ) : ℚ :=
  ∑ j ∈ range (k+1), (k.stirlingSecond j : ℚ)*j.factorial*q.choose j*p^j

theorem exactMoment (q k : ℕ) (p : ℚ) :
    average q p (fun r ↦ (r:ℚ)^k) = moment q k p := by
  have atR (r : ℕ) : (r:ℚ)^k =
      ∑ j ∈ range (k+1), (k.stirlingSecond j:ℚ)*j.factorial*r.choose j := by
    exact_mod_cast (by
      rw [Nat.pow_eq_sum_stirlingSecond_mul_descFactorial]
      simp only [Nat.descFactorial_eq_factorial_mul_choose,Nat.mul_assoc]
      : r^k = ∑ j ∈ range (k+1), k.stirlingSecond j*j.factorial*r.choose j)
  unfold average moment
  simp_rw [atR,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have localMoment := chooseMoment q j p
  unfold average at localMoment
  calc
    _ = ((k.stirlingSecond j : ℚ)*j.factorial)*
        ∑ r ∈ range (q+1), mass q r p*r.choose j := by
      rw [mul_sum];apply sum_congr rfl;intro r _;ring
    _ = _ := by rw [localMoment];ring

private theorem avg_scale (q : ℕ) (p c : ℚ) (f : ℕ → ℚ) :
    average q p (fun r ↦ f r*c) = average q p f*c := by
  unfold average
  rw [sum_mul]
  apply sum_congr rfl
  intro r _
  ring

theorem pors_upper (q h k a : ℕ) :
    let t := k*2^a
    let p := 1/(2:ℚ)^h
    average q p (fun r ↦ ((min (r*k) t).choose k : ℚ)) / t.choose k ≤
      moment q k p * k^k /(k.factorial * (t.choose k:ℚ)) := by
  intro t p
  have hpos : (0:ℚ)<t.choose k := by
    exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_right k (by positivity))
  have nn : 0≤p := by dsimp [p]; positivity
  have small : p≤1 := by
    exact (one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num) : (1:ℚ)≤2^h)).trans_eq (by norm_num)
  have main := pointwise nn small q
    (f:=fun r ↦ ((min (r*k) t).choose k : ℚ) * k.factorial)
    (g:=fun r ↦ (r:ℚ)^k * k^k) (by
      intro r
      exact_mod_cast (by
        rw [Nat.mul_comm _ k.factorial,←Nat.descFactorial_eq_factorial_mul_choose,←Nat.mul_pow]
        exact (Nat.descFactorial_le_pow ..).trans (Nat.pow_le_pow_left (min_le_left ..) _)
        : (min (r*k) t).choose k * k.factorial ≤ r^k*k^k))
  rw [avg_scale,avg_scale,exactMoment] at main
  have fact : (0:ℚ)<k.factorial := by positivity
  rw [div_le_div_iff₀ hpos (mul_pos fact hpos)]
  exact (by simpa [mul_assoc] using mul_le_mul_of_nonneg_right main hpos.le)

private theorem hit (b : ℚ) (hb : 0≤b) (hb' : b≤1) (r : ℕ) :
    1-(1-b)^r ≤ r*b := by
  induction r with
  | zero => simp
  | succ r ih =>
    have upper : (1-b)^r ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [pow_succ,Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_right upper hb]

theorem fors_upper (q h k a : ℕ) :
    let p := 1/(2:ℚ)^h
    let b := 1/(2:ℚ)^a
    average q p (fun r ↦ (1-(1-b)^r)^(k-1)) ≤ moment q (k-1) p * b^(k-1) := by
  intro p b
  have dy (n : ℕ) : 1/(2:ℚ)^n ≤1 :=
    (one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num) : (1:ℚ)≤2^n)).trans_eq (by norm_num)
  have bp : 0≤b := by dsimp [b]; positivity
  have bb : b≤1 := dy a
  have pp : 0≤p := by dsimp [p]; positivity
  have H := pointwise pp (dy h) q
    (f:=fun r ↦ (1-(1-b)^r)^(k-1)) (g:=fun r ↦ (r:ℚ)^(k-1)*b^(k-1)) (by
      intro r
      rw [←mul_pow]
      apply pow_le_pow_left₀ _ (hit _ bp bb _) _
      exact sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith)))
  rwa [avg_scale,exactMoment] at H

end GasMoment


open Finset PorsMonotone GasMoment

namespace GasWitness

def words (w l s : ℕ) :=
  Fintype.card {x : Fin l → Fin w // ∑ i, (x i).val = s}

theorem wordValue (w l s : ℕ) (hc : w^l<2^160-1) :
    words w l s = (((PorsDecode.value (2^160) (List.range w))^l / (2^160)^s)
      % (2^160)) % (2^160-1) :=
  (PorsWords.actual_card ..).trans (PorsWords.coeff (2^160) w l s hc (by decide))

/-- All calldata bytes are nonzero. Operations and the decimal calibration
    determine execution gas; the transaction base cost is excluded. -/
def gas (bytes ops : ℕ) :=
  max (40*bytes) (16*bytes + (361175811518324500+1942041884816754*ops+
    5000000000000)/10000000000000)

/-- Omitted FORS index plus optional forced zeros. All roots, WOTS trials,
    authentication nodes and per-layer counters are charged at source costs. -/
def fors (q d u k a z w l s bytes hashes signing calibrated : ℕ) : Prop :=
  let c := words w l s
  let grind := (w^l+c-1)/c
  let n := (k-1)*(a+1)
  let p := 1/(2:ℚ)^(d*u)
  let b := 1/(2:ℚ)^a
  a≤z ∧ 2^128≤w^l ∧ 0<c ∧
    average q p (fun r ↦ (1-(1-b)^r)^(k-1))*2^128 ≤ (2:ℚ)^z ∧
    bytes=32+16*(n+d*u+d*l)+4*d ∧
    hashes=2+d*u+n+d*((w-1)*l-s+2) ∧
    signing=d*(2^u*(l*w+2)-1+grind)+(k-1)*(3*2^a-1)+1+2*2^z ∧
    calibrated=gas bytes (hashes+1)

private theorem frow (q d u k a z w l s bytes hashes signing calibrated c : ℕ)
    (wc : words w l s=c)
    (stat : moment q (k-1) (1/(2:ℚ)^(d*u))*(1/(2:ℚ)^a)^(k-1)*2^128≤(2:ℚ)^z)
    (arith : a≤z ∧ 2^128≤w^l ∧ 0<c ∧
      bytes=32+16*((k-1)*(a+1)+d*u+d*l)+4*d ∧
      hashes=2+d*u+(k-1)*(a+1)+d*((w-1)*l-s+2) ∧
      signing=d*(2^u*(l*w+2)-1+(w^l+c-1)/c)+(k-1)*(3*2^a-1)+1+2*2^z ∧
      calibrated=gas bytes (hashes+1)) :
    fors q d u k a z w l s bytes hashes signing calibrated := by
  obtain ⟨hz,cap,pos,hb,hv,hs,hg⟩ := arith
  obtain rfl := wc
  have sec := (mul_le_mul_of_nonneg_right (fors_upper q (d*u) k a)
    (by positivity : (0:ℚ)≤2^128)).trans stat
  exact ⟨hz,cap,pos,sec,hb,hv,hs,hg⟩

end GasWitness

namespace GasWitness
theorem capped_a16e : fors 65536 2 11 7 17 21 27 27 506 2984 528 9955769 186596 := by
  apply frow 65536 2 11 7 17 21 27 27 506 2984 528 9955769 186596 2173666582814624831158079896026549
  · exact (wordValue 27 27 506 (by decide)).trans (by decide +kernel)
  · norm_num [GasMoment.moment,Finset.sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial,Nat.stirlingSecond]
  · decide +kernel

theorem capped_a16f : fors 65536 2 10 7 18 18 31 26 583 3016 534 9781319 188273 := by
  apply frow 65536 2 10 7 18 18 31 26 583 3016 534 9781319 188273 413513592952826503270728959374036
  · exact (wordValue 31 26 583 (by decide)).trans (by decide +kernel)
  · norm_num [GasMoment.moment,Finset.sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial,Nat.stirlingSecond]
  · decide +kernel

theorem capped_a20e : fors 1048576 2 11 8 16 20 27 27 525 3160 501 9948046 184168 := by
  apply frow 1048576 2 11 8 16 20 27 27 525 3160 501 9948046 184168 254808400182753880594281912070635
  · exact (wordValue 27 27 525 (by decide)).trans (by decide +kernel)
  · norm_num [GasMoment.moment,Finset.sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial,Nat.stirlingSecond]
  · decide +kernel

theorem capped_a20f : fors 1048576 2 12 8 16 16 27 27 522 3192 509 9922654 186234 := by
  apply frow 1048576 2 12 8 16 16 27 27 522 3192 509 9922654 186234 365414063542823392796828302975374
  · exact (wordValue 27 27 522 (by decide)).trans (by decide +kernel)
  · norm_num [GasMoment.moment,Finset.sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial,Nat.stirlingSecond]
  · decide +kernel

theorem capped_s16e : fors 65536 1 13 9 17 20 18 31 375 3044 313 9989400 145802 := by
  apply frow 65536 1 13 9 17 20 18 31 375 3044 313 9989400 145802 5152646726186517611332281327449334
  · exact (wordValue 18 31 375 (by decide)).trans (by decide +kernel)
  · norm_num [GasMoment.moment,Finset.sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial,Nat.stirlingSecond]
  · decide +kernel

theorem capped_s16f : fors 65536 1 13 10 16 16 41 24 662 3076 468 9999903 176415 := by
  apply frow 65536 1 13 10 16 16 41 24 662 3076 468 9999903 176415 23082683155363548630187765896069696
  · exact (wordValue 41 24 662 (by decide)).trans (by decide +kernel)
  · norm_num [GasMoment.moment,Finset.sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial,Nat.stirlingSecond]
  · decide +kernel

theorem capped_s20e : fors 1048576 1 13 12 17 19 18 31 364 3908 378 9996715 172249 := by
  apply frow 1048576 1 13 12 17 19 18 31 364 3908 378 9996715 172249 23240211075996384203277903133398477
  · exact (wordValue 18 31 364 (by decide)).trans (by decide +kernel)
  · norm_num [GasMoment.moment,Finset.sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial,Nat.stirlingSecond]
  · decide +kernel

theorem capped_s20f : fors 1048576 1 14 13 16 16 13 35 285 4084 357 9996958 170987 := by
  apply frow 1048576 1 14 13 16 16 13 35 285 4084 357 9996958 170987 50896086679719689862602722067450320
  · exact (wordValue 13 35 285 (by decide)).trans (by decide +kernel)
  · norm_num [GasMoment.moment,Finset.sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial,Nat.factorial,Nat.stirlingSecond]
  · decide +kernel

end GasWitness
end

section

namespace FS

/-- Pinned rational calibration, with the published ties-to-even rounding. -/
def sourceExecution (ops : ℕ) : ℕ :=
  let n := 361175811518324500+1942041884816754*ops
  let d := 10000000000000
  let q := n/d
  let r := n%d
  if 2*r<d then q else if d<2*r then q+1 else if q%2=0 then q else q+1

private theorem roundingTable : (List.range 789).all
    (fun ops ↦ decide ((361175811518324500+1942041884816754*ops+5000000000000)/10000000000000
      = sourceExecution ops))=true := by decide +kernel

theorem source_price (b ops : ℕ) (bound : ops≤788) :
    GasWitness.gas b ops = max (40*b) (16*b+sourceExecution ops) := by
  have eq := of_decide_eq_true (List.all_eq_true.mp roundingTable ops (List.mem_range.mpr (by omega)))
  unfold GasWitness.gas
  rw [eq]

theorem source_cap (b ops : ℕ) : GasWitness.gas b ops≤189168 ↔
    max (40*b) (16*b+sourceExecution ops)≤189168 := by
  let n := 361175811518324500+1942041884816754*ops
  have bound (h : n/10000000000000≤189168) : ops≤788 := by
    by_contra! bad
    have mul := Nat.mul_le_mul_left 1942041884816754 (by omega : 789≤ops)
    have product : 189169*10000000000000≤n := by dsimp [n]; omega
    have bad := (Nat.le_div_iff_mul_le (by decide : 0<(10000000000000:ℕ))).2 product
    exact (by decide : ¬189169≤189168) (bad.trans h)
  have floor : (361175811518324500+1942041884816754*ops)/10000000000000≤sourceExecution ops := by
    dsimp only [sourceExecution]
    split
    · exact le_rfl
    · split
      · exact Nat.le_succ _
      · split
        · exact le_rfl
        · exact Nat.le_succ _
  constructor
  · intro h
    have rhs := (le_max_right _ _).trans h
    change 16*b+(n+5000000000000)/10000000000000≤189168 at rhs
    have less : n/10000000000000≤(n+5000000000000)/10000000000000 :=
      Nat.div_le_div_right (Nat.le_add_right _ _)
    have cap : (n+5000000000000)/10000000000000≤189168 := by omega
    rwa [←source_price b ops (bound (less.trans cap))]
  · intro h
    have rhs := (le_max_right _ _).trans h
    have cap : sourceExecution ops≤189168 := by omega
    rwa [source_price b ops (bound (floor.trans cap))]

/-- Full-word FORS+C under the signer and gas caps, with optional fixed zeros and one layer. -/
def feasible (high fixed single : Bool) (b : ℕ) (minLayers : ℕ := 1) : Prop :=
  ∃ d u k a z w l s : ℕ,
    0<d ∧ minLayers≤d ∧ 0<u ∧ 2≤k ∧ 0<a ∧ 0<w ∧ 0<l ∧ a≤z ∧
    (fixed=true → a=z) ∧ (single=true → d=1) ∧
    2^128≤w^l ∧ 0<Fintype.card (PorsRadix.layer w l s) ∧
    ForsRisk.risk (if high then 1048576 else 65536) (d*u) k a*2^128≤(2:ℚ)^z ∧
    sign d u k a z w l s≤10000000 ∧
    GasWitness.gas b (verify d u k a w l s+1)≤189168 ∧ b=size d (d*u) k a l

def target (high fixed single : Bool) : ℕ :=
  if high then (if single then (if fixed then 4084 else 3908) else (if fixed then 3192 else 3160))
  else (if single then (if fixed then 3076 else 3044) else (if fixed then 3016 else 2984))

private theorem refines_witness (high fixed single : Bool) (d u k a z w l s b v c g : ℕ) {minLayers : ℕ}
    (hd : 0<d) (hm : minLayers≤d) (hu : 0<u) (hk : 2≤k) (ha : 0<a) (hw : 0<w) (hl : 0<l)
    (zf : fixed=true → a=z) (one : single=true → d=1)
    (sc : c≤10000000) (sg : g≤189168)
    (row : GasWitness.fors (if high then 1048576 else 65536) d u k a z w l s b v c g) :
    feasible high fixed single b minLayers := by
  obtain ⟨hz,cap,live,risk,sz,hv,hc,hg⟩ := row
  change v=verify d u k a w l s at hv
  change c=sign d u k a z w l s at hc
  refine ⟨d,u,k,a,z,w,l,s,hd,hm,hu,hk,ha,hw,hl,hz,zf,one,cap,live,?_,?_,?_,?_⟩
  · simpa only [ForsRisk.risk,ForsRisk.hit,ForsRisk.miss,Nat.cast_pow,Nat.cast_ofNat] using risk
  · rw [←hc];exact sc
  · rw [←hv,←hg];exact sg
  · unfold size nodes
    omega

theorem upper (high fixed single : Bool) : feasible high fixed single (target high fixed single) := by
  cases high <;> cases fixed <;> cases single
  · exact refines_witness false false false 2 11 7 17 21 27 27 506 2984 528 9955769 186596 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) GasWitness.capped_a16e
  · exact refines_witness false false true 1 13 9 17 20 18 31 375 3044 313 9989400 145802 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) GasWitness.capped_s16e
  · exact refines_witness false true false 2 10 7 18 18 31 26 583 3016 534 9781319 188273 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) GasWitness.capped_a16f
  · exact refines_witness false true true 1 13 10 16 16 41 24 662 3076 468 9999903 176415 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) GasWitness.capped_s16f
  · exact refines_witness true false false 2 11 8 16 20 27 27 525 3160 501 9948046 184168 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) GasWitness.capped_a20e
  · exact refines_witness true false true 1 13 12 17 19 18 31 364 3908 378 9996715 172249 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) GasWitness.capped_s20e
  · exact refines_witness true true false 2 12 8 16 16 27 27 522 3192 509 9922654 186234 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) GasWitness.capped_a20f
  · exact refines_witness true true true 1 14 13 16 16 13 35 285 4084 357 9996958 170987 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) GasWitness.capped_s20f

theorem hyperUpper (high fixed : Bool) : feasible high fixed false (target high fixed false) 2 := by
  cases high <;> cases fixed
  · exact refines_witness false false false 2 11 7 17 21 27 27 506 2984 528 9955769 186596 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) GasWitness.capped_a16e
  · exact refines_witness false true false 2 10 7 18 18 31 26 583 3016 534 9781319 188273 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) GasWitness.capped_a16f
  · exact refines_witness true false false 2 11 8 16 20 27 27 525 3160 501 9948046 184168 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) GasWitness.capped_a20e
  · exact refines_witness true true false 2 12 8 16 16 27 27 522 3192 509 9922654 186234 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) GasWitness.capped_a20f

theorem lower (high fixed single : Bool) {b minLayers : ℕ} (ok : feasible high fixed single b minLayers) :
    target high fixed single≤b := by
  obtain ⟨d,u,k,a,z,w,l,s,hd,hm,hu,hk,ha,hw,hl,hz,zf,one,words,live,sec,signer,gas,hb⟩ := ok
  subst b
  have ver : gasLow (size d (d*u) k a l) (verify d u k a w l s)<189169 := by
    apply Nat.lt_succ_of_le
    refine le_trans ?_ gas
    apply max_le_max le_rfl
    apply Nat.add_le_add_left
    unfold execLow
    omega
  cases high <;> cases fixed <;> cases single
  · exact lowera16e d u k a z w l s hd hu hk ha hz hl hw words live (by intro h; cases h) (by intro h; cases h) ver signer sec
  · exact lowers16e d u k a z w l s hd hu hk ha hz hl hw words live (by intro h; cases h) one ver signer sec
  · exact lowera16f d u k a z w l s hd hu hk ha hz hl hw words live zf (by intro h; cases h) ver signer sec
  · exact lowers16f d u k a z w l s hd hu hk ha hz hl hw words live zf one ver signer sec
  · exact lowera20e d u k a z w l s hd hu hk ha hz hl hw words live (by intro h; cases h) (by intro h; cases h) ver signer sec
  · exact lowers20e d u k a z w l s hd hu hk ha hz hl hw words live (by intro h; cases h) one ver signer sec
  · exact lowera20f d u k a z w l s hd hu hk ha hz hl hw words live zf (by intro h; cases h) ver signer sec
  · exact lowers20f d u k a z w l s hd hu hk ha hz hl hw words live zf one ver signer sec

theorem minima (high fixed single : Bool) :
    IsLeast {b : ℕ | feasible high fixed single b} (target high fixed single) :=
  ⟨upper high fixed single,fun _ h ↦ lower high fixed single h⟩

theorem hyperMinima (high fixed : Bool) :
    IsLeast {b : ℕ | feasible high fixed false b 2} (target high fixed false) :=
  ⟨hyperUpper high fixed,fun _ h ↦ lower high fixed false h⟩

end FS
end

end ForsSide

namespace GasOnlyBytes

inductive Layers where
  | any
  | single
  | multiple

def minimumLayers : Layers → ℕ
  | .multiple => 2
  | _ => 1

def singleLayer : Layers → Bool
  | .single => true
  | _ => false

def admits (scope : Layers) (d : ℕ) : Prop :=
  minimumLayers scope ≤ d ∧ (singleLayer scope=true → d=1)

instance (scope : Layers) (d : ℕ) : Decidable (admits scope d) := by
  unfold admits
  infer_instance

open PorsRadix

def charge (b ops : ℕ) := max (40*b) (16*b+ForsSide.FS.sourceExecution ops)

theorem calibrated_cap (b ops : ℕ) : CalibratedFloor.price b ops≤189168 ↔ charge b ops≤189168 :=
  ForsSide.FS.source_cap b ops

/-- Full-word PORS+FP, including the chooser's forced twentieth return and the
    first-qualifying cutoff requirement before that return. -/
def pors (high : Bool) (scope : Layers) (b : ℕ) : Prop :=
  ∃ d u k a w l s m t : ℕ, admits scope d ∧ 0<d ∧ 0<u ∧ 0<k ∧ 0<a ∧ 2≤w ∧ 0<l ∧
    2^128≤w^l ∧ 0<Fintype.card (layer w l s) ∧
    PorsModel.choice (PorsModel.tree k a) d u k a w l s m ∧
    signer d u k a w l s (PorsModel.cost (PorsModel.tree k a) k a m)≤10000000 ∧
    CalibratedFloor.heightOf k a t ∧
    PorsOrder.expectation (if high then 20 else 16) (d*u) k a≤1/(2:ℚ)^128 ∧
    charge b (verifier d u k m w l s+m+5*t+26)≤189168 ∧ bytes d u k m l=b

/-- Full-word FORS+C, with exact ties-to-even source gas and the selected zero rule. -/
def fors (high fixed : Bool) (scope : Layers) (b : ℕ) : Prop :=
  ∃ d u k a z w l s : ℕ, admits scope d ∧ 0<d ∧ 0<u ∧ 2≤k ∧ 0<a ∧ 2≤w ∧ 0<l ∧ a≤z ∧
    (fixed=true → a=z) ∧ 2^128≤w^l ∧ 0<Fintype.card (ForsSide.PorsRadix.layer w l s) ∧
    ForsSide.ForsRisk.risk (if high then 1048576 else 65536) (d*u) k a*2^128≤(2:ℚ)^z ∧
    ForsSide.FS.sign d u k a z w l s≤10000000 ∧
    charge b (ForsSide.FS.verify d u k a w l s+1)≤189168 ∧ b=ForsSide.FS.size d (d*u) k a l

theorem fors_equiv (high fixed : Bool) (scope : Layers) (b : ℕ) :
    fors high fixed scope b ↔ ForsSide.FS.feasible high fixed (singleLayer scope) b (minimumLayers scope) := by
  constructor
  · rintro ⟨d,u,k,a,z,w,l,s,adm,hd,hu,hk,ha,hw,hl,hz,zf,cap,live,risk,sg,gas,size⟩
    exact ⟨d,u,k,a,z,w,l,s,hd,adm.1,hu,hk,ha,by omega,hl,hz,zf,adm.2,cap,live,risk,sg,
      (ForsSide.FS.source_cap _ _).mpr gas,size⟩
  · rintro ⟨d,u,k,a,z,w,l,s,hd,hm,hu,hk,ha,hw,hl,hz,zf,one,cap,live,risk,sg,gas,size⟩
    have radix : 2≤w := by
      by_contra! small
      have oneW : w=1 := by omega
      rw [oneW,one_pow] at cap
      omega
    exact ⟨d,u,k,a,z,w,l,s,⟨hm,one⟩,hd,hu,hk,ha,radix,hl,hz,zf,cap,live,risk,sg,
      (ForsSide.FS.source_cap _ _).mp gas,size⟩

def porsTarget (high : Bool) (scope : Layers) : ℕ :=
  if high then 3544 else match scope with | .multiple => 3016 | _ => 2980

def forsTarget (high fixed : Bool) (scope : Layers) : ℕ :=
  ForsSide.FS.target high fixed (singleLayer scope)

def target (high fixed : Bool) (scope : Layers) : ℕ :=
  if high then forsTarget high fixed scope
  else match scope with | .multiple => if fixed then 3016 else 2984 | _ => 2980

private theorem fromFits (high : Bool) {scope : Layers} {d u k a w l s m t b n v g : ℕ}
    (ok : admits scope d)
    (x : GasCapPorsUpper.Fits (if high then 20 else 16) d u k a w l s m t b n v g) :
    pors high scope b := by
  refine ⟨d,u,k,a,w,l,s,m,t,ok,x.layerCount,x.layerHeight,x.fewTimeCount,x.fewTimeHeight,
    x.radix,x.length,x.capacity,x.nonempty,x.cutoff,x.signerExact.le.trans x.signerBudget,
    x.populationHeight,x.risk,?_,x.sizeExact⟩
  apply (calibrated_cap _ _).mp
  rw [x.verifierExact]
  exact x.gasExact.le.trans x.gasBudget

theorem porsSingle20 (b : ℕ) : ¬ pors true .single b := by
  rintro ⟨d,u,k,a,w,l,s,m,t,ad,hd,hu,hk,ha,hw,hl,cap,live,ch,sg,tree,risk,gas,rfl⟩
  have one : d=1 := ad.2 rfl
  subst d
  have clipped : PorsOrder.expectation 20 u k a≤1/(2:ℚ)^128 := by
    simpa only [one_mul, ite_true] using risk
  exact PorsGasOnly.single20 u k a w l s m t hu hk ha hw hl cap live ch sg tree clipped
    ((calibrated_cap _ _).mpr gas)

private theorem porsLower (high : Bool) (scope : Layers) (b : ℕ) (x : pors high scope b) :
    porsTarget high scope≤b := by
  obtain ⟨d,u,k,a,w,l,s,m,t,ad,hd,hu,hk,ha,hw,hl,cap,live,ch,sg,tree,risk,gas,rfl⟩ := x
  have realGas := (calibrated_cap _ _).mpr gas
  have general := PorsGasOnly.lower high d u k a w l s m t hd hu hk ha hw hl cap live ch sg tree risk realGas
  cases high with
  | false =>
    cases scope with
    | any | single => exact general
    | multiple => exact PorsGasOnly.multi16 d u k a w l s m t ad.1 hu hk ha hw hl cap live ch sg tree risk realGas
  | true => exact general

theorem porsMinima (high : Bool) (scope : Layers) :
    if high && singleLayer scope then ∀ b, ¬ pors high scope b
    else IsLeast {b : ℕ | pors high scope b} (porsTarget high scope) := by
  cases high with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, if_false]
    refine ⟨?_, fun b h ↦ porsLower false scope b h⟩
    cases scope with
    | any => exact fromFits false (by decide) GasCapPorsUpper.at16
    | single => exact fromFits false (by decide) GasCapPorsUpper.at16
    | multiple => exact fromFits false (by decide) GasCapPorsUpper.at16hypertree
  | true =>
    cases scope with
    | single => exact porsSingle20
    | any | multiple => exact ⟨fromFits true (by decide) GasCapPorsUpper.at20, fun b h ↦ porsLower true _ b h⟩

theorem forsMinima (high fixed : Bool) (scope : Layers) :
    IsLeast {b : ℕ | fors high fixed scope b} (forsTarget high fixed scope) := by
  refine ⟨?_,fun b h ↦ ForsSide.FS.lower high fixed (singleLayer scope) ((fors_equiv _ _ _ _).mp h)⟩
  apply (fors_equiv _ _ _ _).mpr
  cases scope with
  | any => exact ForsSide.FS.upper high fixed false
  | single => exact ForsSide.FS.upper high fixed true
  | multiple => exact ForsSide.FS.hyperUpper high fixed

private theorem attained (high fixed : Bool) (scope : Layers) :
    pors high scope (target high fixed scope) ∨ fors high fixed scope (target high fixed scope) := by
  cases high with
  | false =>
    cases scope with
    | any => exact Or.inl (fromFits false (by decide) GasCapPorsUpper.at16)
    | single => exact Or.inl (fromFits false (by decide) GasCapPorsUpper.at16)
    | multiple =>
      cases fixed with
      | false => exact Or.inr (forsMinima false false .multiple).1
      | true => exact Or.inl (fromFits false (by decide) GasCapPorsUpper.at16hypertree)
  | true => exact Or.inr (forsMinima true fixed scope).1

theorem minima (high fixed : Bool) (scope : Layers) :
    IsLeast {b : ℕ | pors high scope b ∨ fors high fixed scope b} (target high fixed scope) := by
  refine ⟨attained high fixed scope, ?_⟩
  intro b h
  rcases h with hp|hf
  · have lower := porsLower high scope b hp
    cases high with
    | false => exact (by cases scope <;> cases fixed <;> decide : target false fixed scope≤porsTarget false scope).trans lower
    | true =>
      cases scope with
      | single => exact (porsSingle20 b hp).elim
      | any => exact (by cases fixed <;> decide : target true fixed .any≤3544).trans lower
      | multiple => exact (by cases fixed <;> decide : target true fixed .multiple≤3544).trans lower
  · have lower := (forsMinima high fixed scope).2 hf
    exact (by cases high <;> cases fixed <;> cases scope <;> decide : target high fixed scope≤forsTarget high fixed scope).trans lower

theorem fixedTwoLayerTie : pors false .multiple 3016 ∧ fors false true .multiple 3016 :=
  ⟨fromFits false (by decide) GasCapPorsUpper.at16hypertree, (forsMinima false true .multiple).1⟩

theorem winningGas :
    charge 2980 (239+118+5*21+26)=178569 ∧
    charge 3016 (341+83+5*17+26)=188273 ∧
    charge 3016 (534+1)=188273 ∧
    charge 2984 (528+1)=186596 ∧
    charge 3544 (284+92+5*18+26)=188370 ∧
    charge 3192 (509+1)=186234 ∧
    charge 3160 (501+1)=184168 ∧
    charge 4084 (357+1)=170987 ∧
    charge 3908 (378+1)=172249 := by decide +kernel

theorem results :
    (∀ high fixed scope, IsLeast {b : ℕ | pors high scope b ∨ fors high fixed scope b} (target high fixed scope)) ∧
    (∀ high scope, if high && singleLayer scope then ∀ b, ¬ pors high scope b
      else IsLeast {b : ℕ | pors high scope b} (porsTarget high scope)) ∧
    (∀ high fixed scope, IsLeast {b : ℕ | fors high fixed scope b} (forsTarget high fixed scope)) :=
  ⟨minima,porsMinima,forsMinima⟩
end GasOnlyBytes


#print axioms GasOnlyBytes.results
