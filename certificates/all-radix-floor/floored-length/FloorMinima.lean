import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Sym.Card
import Mathlib.Tactic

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
def price (b _ : ℕ) := b
def capV (G : ℕ) (r : Row) (m : ℕ) :=
  min r.v ((450-raw r m 0)/r.d)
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
       (r.v≤V ∨ G≤price (size r m) (raw r m (V+1)) ∨ 450<raw r m (V+1)) ∧
       capA r L*((r.l+V-1).descFactorial (r.l-1)/(r.l-1).factorial)<(r.w+1)^r.l) &&
     (decide (capA r L*((r.l+V-1).descFactorial (r.l-1)/(r.l-1).factorial)<r.w^r.l) ||
       digits (digitTest r m L) (V+1) (wordPoly r/base^start)))

private theorem mPrice {b v v' : ℕ} (le : v≤v') : price b v≤price b v' := by
  unfold price
  omega

theorem sound {G : ℕ} {r : Row} {m L w s : ℕ} (ok : test G r m L=true)
    (hw : r.w≤w) (live : 0<Fintype.card (layer w r.l s))
    (hv : (w-1)*r.l-s≤r.v) (budget : hyper r w s+f r+2*L≤10000000)
    (choose : ¬badRatio r m L (hyper r w s)) (ve : raw r m ((w-1)*r.l-s)≤450)
    (cheap : price (size r m) (raw r m ((w-1)*r.l-s))<G) : False := by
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
    · exact (not_lt_of_ge (x.trans (mPrice le))) cheap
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
def rowTest (G : ℕ) (e : Entry) := ((List.range e.2.length).all fun j ↦ test G e.1 (e.1.lo+j) (offset e (e.1.lo+j)).2)
def cell16_0 : Entry := (⟨2,10,7,18,26,27,166,86,90⟩,[(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell16_0 : rowTest 2760 cell16_0=true := by decide +kernel
def cell16_1 : Entry := (⟨2,10,7,18,27,24,166,86,88⟩,[(88,24228902),(88,24228902),(88,24228902)])
private theorem pass_cell16_1 : rowTest 2760 cell16_1=true := by decide +kernel
def cell16_2 : Entry := (⟨2,10,7,18,28,22,166,86,86⟩,[(86,85489469)])
private theorem pass_cell16_2 : rowTest 2760 cell16_2=true := by decide +kernel
def cell16_3 : Entry := (⟨2,11,7,18,27,24,165,86,86⟩,[(86,85489469)])
private theorem pass_cell16_3 : rowTest 2760 cell16_3=true := by decide +kernel
def cell16_4 : Entry := (⟨2,12,7,17,27,24,167,80,84⟩,[(84,4163942),(84,4163942),(84,4163942),(84,4163942),(84,4163942)])
private theorem pass_cell16_4 : rowTest 2760 cell16_4=true := by decide +kernel
def cell16_5 : Entry := (⟨2,12,7,17,28,22,167,80,82⟩,[(82,14480890),(82,14480890),(82,14480890)])
private theorem pass_cell16_5 : rowTest 2760 cell16_5=true := by decide +kernel
def cell16_6 : Entry := (⟨2,12,7,17,29,20,167,80,80⟩,[(80,51539556)])
private theorem pass_cell16_6 : rowTest 2760 cell16_6=true := by decide +kernel
def cell16_7 : Entry := (⟨2,12,8,15,26,27,165,83,85⟩,[(0,0),(0,0),(0,0)])
private theorem pass_cell16_7 : rowTest 2760 cell16_7=true := by decide +kernel
def cell16_8 : Entry := (⟨2,12,8,15,27,24,165,83,83⟩,[(83,4707910)])
private theorem pass_cell16_8 : rowTest 2760 cell16_8=true := by decide +kernel
def cell16_9 : Entry := (⟨2,12,9,13,26,27,165,82,84⟩,[(0,0),(0,0),(0,0)])
private theorem pass_cell16_9 : rowTest 2760 cell16_9=true := by decide +kernel
def cell16_10 : Entry := (⟨2,12,9,13,27,24,165,82,82⟩,[(82,584218)])
private theorem pass_cell16_10 : rowTest 2760 cell16_10=true := by decide +kernel
def cells16 := [cell16_0,cell16_1,cell16_2,cell16_3,cell16_4,cell16_5,cell16_6,cell16_7,cell16_8,cell16_9,cell16_10]
theorem cells16_pass : cells16.all (rowTest 2760)=true := by simp [cells16,pass_cell16_0,pass_cell16_1,pass_cell16_2,pass_cell16_3,pass_cell16_4,pass_cell16_5,pass_cell16_6,pass_cell16_7,pass_cell16_8,pass_cell16_9,pass_cell16_10]
def cell20_0 : Entry := (⟨2,12,7,18,30,18,164,86,89⟩,[(89,13001473),(89,13001473),(89,13001473),(89,13001473)])
private theorem pass_cell20_0 : rowTest 2936 cell20_0=true := by decide +kernel
def cell20_1 : Entry := (⟨2,12,7,18,31,17,164,86,87⟩,[(87,45392016),(87,45392016)])
private theorem pass_cell20_1 : rowTest 2936 cell20_1=true := by decide +kernel
def cell20_2 : Entry := (⟨2,12,8,16,27,24,161,90,94⟩,[(94,687682),(94,687682),(94,687682),(94,687682),(94,687682)])
private theorem pass_cell20_2 : rowTest 2936 cell20_2=true := by decide +kernel
def cell20_3 : Entry := (⟨2,12,8,16,28,22,161,90,92⟩,[(92,2248734),(92,2248734),(92,2248734)])
private theorem pass_cell20_3 : rowTest 2936 cell20_3=true := by decide +kernel
def cell20_4 : Entry := (⟨2,12,8,16,29,20,161,90,90⟩,[(90,7533519)])
private theorem pass_cell20_4 : rowTest 2936 cell20_4=true := by decide +kernel
def cells20 := [cell20_0,cell20_1,cell20_2,cell20_3,cell20_4]
theorem cells20_pass : cells20.all (rowTest 2936)=true := by simp [cells20,pass_cell20_0,pass_cell20_1,pass_cell20_2,pass_cell20_3,pass_cell20_4]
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
def lowPrice (b _ : ℕ) := b
def hashLimit (_ _ : ℕ) := 450
def start (K A : ℕ) := (K-1)*A-22
def size (D H K M l : ℕ) := 32+4*D+16*(H+K+M+D*l)
def maxD (G D H K A l : ℕ) := (hashLimit G (size D H K (start K A) l)-(1+H+K+start K A+2*D))/D
def maxM (G D H K l : ℕ) := (G-1-(32+4*D))/16-H-K-D*l
def fixed (D U K A l W : ℕ) := D*(2^U*(l*W+2)-1)+(3*(K*2^A)-1)
def gate (G D U H K A Z l W : ℕ) : Bool :=
  let F:=fixed D U K A l W
  let V:=maxD G D H K A l
  decide (Z≤1 ∧ size D H K (start K A) l<G ∧ F+D*W≤10000000 ∧
    W^l≤((10000000-F)/D)*((V+(l-1)).descFactorial (l-1)/(l-1).factorial))
private theorem fit {G d u k a m o w l s D U H K A Z W : ℕ}
    (hd : 0<D) (lowD : D≤d) (lowU : U≤u) (lowH : H≤d*u) (lowK : K≤k)
    (lowA : A≤a) (lowZ : Z≤1) (lowW : W≤w) (hl : 0<l) (hw : 0<w)
    (live : 0<Fintype.card (layer w l s)) (sg : signer d u k a w l s o≤10000000)
    (hz : start k a≤m) (ve : verifier d u k m w l s≤450)
    (sm : lowPrice (size d (d*u) k m l) (verifier d u k m w l s)<G) :
    gate G D U H K A Z l W = true ∧ (w-1)*l-s≤maxD G D H K A l := by
  let v:=(w-1)*l-s
  let g:=attempts w l s
  let f:=fixed D U K A l W
  have ne : start K A≤m := by
    have c:=Nat.mul_le_mul (by omega : K-1≤k-1) lowA
    unfold start at *
    omega
  have sz : size D H K (start K A) l ≤ size d (d*u) k m l := by
    have dl := Nat.mul_le_mul_right l lowD
    unfold size
    omega
  have B : size d (d*u) k m l<G := sm
  have prospective := sz.trans_lt B
  have hh : verifier d u k m w l s≤hashLimit G (size D H K (start K A) l) := ve
  have hv : v≤maxD G D H K A l := by
    apply (Nat.le_div_iff_mul_le hd).2
    change 1+k+m+d*(v+2)+d*u≤hashLimit G (size D H K (start K A) l) at hh
    rw [Nat.mul_add] at hh
    have x:=Nat.mul_le_mul_right v lowD
    rw [Nat.mul_comm v D]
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
  exact ⟨decide_eq_true ⟨lowZ,by omega,by omega,vol⟩,hv⟩
end HeadContour

namespace HeadContour
def roots : ℕ := 115588921703476614983852299649642115063051904501145569411840609656140756259287548202637155143117005322098485877208957426460541614582052079690741605449755225304901303685217202930866241525921417340230648297145989263149452427089050093715373666690529938397919254874403450220577007065304272943274600067902933344349739250880706598219288141716349551607486782856537306092507582737754801713306053739583716194004137404355524467994319339924919809210478876706160564201998390469698833961271111078828636171861631324447846487966670261504576950263511004617643273235959257233400824306220076026716155490174078058639510070437032133436002332249679078345600817906859274618963873994053784643438427565812418674875708951062782912698655359186900304658728806564337569455931916718529941753525466546076009662543529777973446263328070859317262649732254020871787928408429916494087431540508988390383588709467611880867884829553593566953856201539092307552446902706791701172858796632545886490343130042015376179742528544813848961037775321481602357661958494395053642046469953065658595618246400243595963955999114113273343557335338430247987418623672063123517802229466046799556914260172801030500427964078400978541588672235790223505225865735358111755838429383425440507859329310764813031861184679642836589328269214341884192414621464830615175694531816156196478216891224881186673089343375782317767689036296692434388931689232963600449924306448673162392372476669553961146474953847334434326856691915880643027861368496829736791462408794778438648142226972290729899793421490701000979079782353764974468744386428266751193307474747090449628785958907519585209807805576040039063355260194408487839682027821222721
def boxes16 : ℕ := 238330713408026145969528879857096657044552931422500253816942191312687949284719280815126933006057147670106457732836742815628660088473530003783509322470332870536378802008249777623345241789901440403788007100777089331633330974346951627020631334356567101415796925238768199761049224138697949350845064062204582749484770833658959120161092729663089651710861055829473865702178545838007676419347390028245186301038397420525806750631
def neg16 : ℕ := 42508536965578519417730441252331099158976175689972579948295152729274683811399271591772579751651995667579044881046673860590786012855113360721697829007355651234662182295745990917718754633780550975257713899183525580105968425396135083915122161264047807540060508502853670536400579161034754548992043810691265379321483898128791157551534242535918142272246838552325129467673115101718969624790957355338930114282328462261886292847958661410490105478946308467381299082786264578182939383914732813847041970245517329489569541279795835831772720120080781704480344826695782645121153
def rows16 : ℕ := 2649236684607665354383327456619029969692997135199078054186046933475463813750464950574812621772516153178039503240283380277176453818595025317272466330035711158831641680207675023755881996605418649418770050751652753087282283749619257380069875017249660066688019837872772098
def boxes20 : ℕ := 912771331959970784191537955589062322159165589463282083738712239762025065896379853581433999485747776666567289358820137691084058304996554958060344346266870816276080897496475499516854199706024706249328392960949325495684361515332881272268232471453632606091471558769187889028704766071205061437418468260921226646045360472993203352598307036761552800676902015885968569983191492020419817113818636396196488490538175091111
def neg20 : ℕ := 113615317544273289556423024954262409176124984488622178679248209930816110375387966354527460822118644842288674606558335644443660818935716019419620113965791155934268162814872126056247796720575918203623909965446892235558412519198558559840389281242732390047252652881948742234460802966521646815824563821502329041337625818854163651771710592419993949904740413348631309993554821836206753110486490465701339410847367831897106038018076297031443212363460454809754450579467732012271987266653750244310661503806129126559566545025
def rows20 : ℕ := 14553624153489359893051242063925860078887440046886262667907351075662100311743271078230474804318238436247803735724365977602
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
private theorem root_test : (List.range 240).all
    (fun i ↦ decide ((low (i+1)-1)^(i+2)≤2^128))=true := by decide +kernel
private theorem minw {l w : ℕ} (hl : 0<l) (bl : l≤240) (cap : 2^128<w^(l+1)) : low l≤w := by
  by_contra! wrong
  have hm := List.all_eq_true.mp root_test (l-1) (List.mem_range.mpr (by omega))
  rw [show l-1+1=l by omega, show l-1+2=l+1 by omega] at hm
  exact (not_lt_of_ge ((Nat.pow_le_pow_left (by omega : w≤low l-1) (l+1)).trans (of_decide_eq_true hm))) cap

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
    (fun j ↦ last G D (j+1) rows nr 4 (point neg i)))


def covered (r i d u k a m w l s : ℕ) := d=field r i 0 ∧ u=field r i 1 ∧ k=field r i 2 ∧ a=field r i 3 ∧ l=field r i 4 ∧ field r i 5≤w ∧ (w-1)*l-s≤field r i 6 ∧ field r i 7≤m ∧ m≤field r i 8

private theorem useTables {G pos nr neg nn rows rn : ℕ}
    (bounds : G≤2936) (part : partition pos nr neg nn nr ⟨1,1,1,1⟩=true)
    (cost : ∀ D, 0<D → D≤5 → checkCost G D neg nn rows rn=true)
    (d u k a m o w l s : ℕ) (hd : 0<d) (hu : 0<u) (hk : 0<k) (ha : 0<a)
    (hz : start k a≤m) (hl : 0<l) (hw : 0<w) (cap : 2^128<w^(l+1))
    (live : 0<Fintype.card (layer w l s)) (sg : signer d u k a w l s o≤10000000)
    (ve : verifier d u k m w l s≤450) (sm : lowPrice (size d (d*u) k m l) (verifier d u k m w l s)<G) :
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
  have ll' : l≤240 := by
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
    fit dpos dlow (hh p pp) pp.1 pp.2.1 pp.2.2.1 pp.2.2.2 wmin hl hw live sg hz ve sm
  have ct:=List.all_eq_true.mp (cost D dpos dhigh) i (List.mem_range.mpr hi)
  have yes:=List.all_eq_true.mp ct (l-1) (List.mem_range.mpr (by omega))
  rw [show l-1+1=l by omega] at yes
  obtain ⟨j,hj,hit⟩ := last_ok x cl (fun p pp ↦ (ff p pp).1) 4 _ ins yes
  rcases hit with ⟨sd,dd,uu,kk,aa,ls,ww,vv,zl,zh⟩
  have vv' := (ff x ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩).2
  have eq:=smallD sd
  rw [eq] at dd uu zh
  have ueq : u=field rows j 1 := Nat.eq_of_mul_eq_mul_left hd uu
  have mb : m≤maxM G d (d*u) k l := by unfold maxM;omega
  exact Or.inr ⟨j,hj,dd,ueq,kk,aa,ls,ww.trans wmin,vv'.trans vv,zl.trans_le hz,mb.trans_eq zh.symm⟩
private theorem part16 : partition boxes16 50 neg16 67 50 ⟨1,1,1,1⟩=true := by decide +kernel
private theorem cost16_1 : checkCost 2760 1 neg16 67 rows16 11=true := by decide +kernel
private theorem cost16_2 : checkCost 2760 2 neg16 67 rows16 11=true := by decide +kernel
private theorem cost16_3 : checkCost 2760 3 neg16 67 rows16 11=true := by decide +kernel
private theorem cost16_4 : checkCost 2760 4 neg16 67 rows16 11=true := by decide +kernel
private theorem cost16_5 : checkCost 2760 5 neg16 67 rows16 11=true := by decide +kernel
private theorem cost16 (D : ℕ) (hl : 0<D) (hh : D≤5) : checkCost 2760 D neg16 67 rows16 11=true := by
  interval_cases D
  · exact cost16_1
  · exact cost16_2
  · exact cost16_3
  · exact cost16_4
  · exact cost16_5
private theorem part20 : partition boxes20 49 neg20 61 49 ⟨1,1,1,1⟩=true := by decide +kernel
private theorem cost20_1 : checkCost 2936 1 neg20 61 rows20 5=true := by decide +kernel
private theorem cost20_2 : checkCost 2936 2 neg20 61 rows20 5=true := by decide +kernel
private theorem cost20_3 : checkCost 2936 3 neg20 61 rows20 5=true := by decide +kernel
private theorem cost20_4 : checkCost 2936 4 neg20 61 rows20 5=true := by decide +kernel
private theorem cost20_5 : checkCost 2936 5 neg20 61 rows20 5=true := by decide +kernel
private theorem cost20 (D : ℕ) (hl : 0<D) (hh : D≤5) : checkCost 2936 D neg20 61 rows20 5=true := by
  interval_cases D
  · exact cost20_1
  · exact cost20_2
  · exact cost20_3
  · exact cost20_4
  · exact cost20_5

theorem geometry (high : Bool) (d u k a m o w l s : ℕ) (hd : 0<d) (hu : 0<u)
    (hk : 0<k) (ha : 0<a) (hz : start k a≤m) (hl : 0<l) (hw : 0<w) (cap : 2^128<w^(l+1))
    (live : 0<Fintype.card (layer w l s)) (sg : signer d u k a w l s o≤10000000)
    (ve : verifier d u k m w l s≤450)
    (sm : lowPrice (size d (d*u) k m l) (verifier d u k m w l s)<(if high then 2936 else 2760)) :
    covers (if high then boxes20 else boxes16) (if high then 49 else 50) ⟨d*u,k,a,1⟩ ∨
    ∃ i<(if high then 5 else 11), covered (if high then rows20 else rows16) i d u k a m w l s := by
  cases high
  · exact useTables (by decide) part16 cost16 d u k a m o w l s hd hu hk ha hz hl hw cap live sg ve sm
  · exact useTables (by decide) part20 cost20 d u k a m o w l s hd hu hk ha hz hl hw cap live sg ve sm
end HeadContour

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
namespace HeadlineRisk

def coord (packed i j : ℕ) := packed/(128^(4*i+j))%128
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

def boxes16 : ℕ := 238330713408026145969528879857096657044552931422500253816942191312687949284719280815126933006057147670106457732836742815628660088473530003783509322470332870536378802008249777623345241789901440403788007100777089331633330974346951627020631334356567101415796925238768199761049224138697949350845064062204582749484770833658959120161092729663089651710861055829473865702178545838007676419347390028245186301038397420525806750631
private def cs16 : ℕ := 683417528411154362646428664284633839682325986517832435196228693844394630591080480488527731368154489716995

private theorem checked16 : (List.range 50).all (test 16 boxes16 cs16)=true := by
  decide +kernel

theorem box16 (i : ℕ) (hi : i<50) :
    1/(2:ℚ)^128<PorsOrder.expectation 16 (coord boxes16 i 0) (coord boxes16 i 1) (coord boxes16 i 2) := by
  by_cases zero : cut cs16 i=0
  · have dense : ∀ j : Fin 50, cut cs16 j=0 → j.val=6 ∨ j.val=14 ∨ j.val=15 ∨ j.val=16 ∨ j.val=17 ∨ j.val=18 := by decide +kernel
    rcases dense ⟨i,hi⟩ zero with eq | eq | eq | eq | eq | eq
    · have fixed : i=6 := eq
      subst i
      apply PorsCut.at_tail 16 11 35 7 16
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=14 := eq
      subst i
      apply PorsCut.at_tail 16 6 12 17 512
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=15 := eq
      subst i
      apply PorsCut.at_tail 16 6 21 14 512
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=16 := eq
      subst i
      apply PorsCut.at_tail 16 9 10 17 64
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=17 := eq
      subst i
      apply PorsCut.at_tail 16 11 11 15 16
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=18 := eq
      subst i
      apply PorsCut.at_tail 16 13 15 10 4
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
  · exact sparse hi zero checked16

def boxes20 : ℕ := 912771331959970784191537955589062322159165589463282083738712239762025065896379853581433999485747776666567289358820137691084058304996554958060344346266870816276080897496475499516854199706024706249328392960949325495684361515332881272268232471453632606091471558769187889028704766071205061437418468260921226646045360472993203352598307036761552800676902015885968569983191492020419817113818636396196488490538175091111
private def cs20 : ℕ := 7758617154165805028252431487887396260731527813600273908273243005883017830590776699916678147306936074243

private theorem checked20 : (List.range 49).all (test 20 boxes20 cs20)=true := by
  decide +kernel

theorem box20 (i : ℕ) (hi : i<49) :
    1/(2:ℚ)^128<PorsOrder.expectation 20 (coord boxes20 i 0) (coord boxes20 i 1) (coord boxes20 i 2) := by
  by_cases zero : cut cs20 i=0
  · have dense : ∀ j : Fin 49, cut cs20 j=0 → j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 ∨ j.val=5 ∨ j.val=6 ∨ j.val=7 := by decide +kernel
    rcases dense ⟨i,hi⟩ zero with eq | eq | eq | eq | eq | eq | eq
    · have fixed : i=1 := eq
      subst i
      apply PorsCut.at_tail 20 8 21 16 2048
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=2 := eq
      subst i
      apply PorsCut.at_tail 20 9 12 17 1024
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=3 := eq
      subst i
      apply PorsCut.at_tail 20 12 11 18 128
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=4 := eq
      subst i
      apply PorsCut.at_tail 20 12 15 14 128
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=5 := eq
      subst i
      apply PorsCut.at_tail 20 13 10 18 64
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=6 := eq
      subst i
      apply PorsCut.at_tail 20 14 20 11 32
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=7 := eq
      subst i
      apply PorsCut.at_tail 20 16 8 18 8
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
  · exact sparse hi zero checked20


/-- Every coordinatewise dominated nonempty PORS parameter triple violates
    the exact clipped occupancy risk, at the original signing-query budget. -/
theorem rejects (p boxes n i h k a : ℕ)
    (mode : (p=16 ∧ boxes=boxes16 ∧ n=50) ∨ (p=20 ∧ boxes=boxes20 ∧ n=49))
    (index : i<n) (hk : 0<k)
    (hh : h≤coord boxes i 0) (kk : k≤coord boxes i 1) (aa : a≤coord boxes i 2) :
    1/(2:ℚ)^128 < PorsOrder.expectation p h k a := by
  have transfer := PorsOrder.risk_antitone p _ _ _ _ _ _ hk hh kk aa
  rcases mode with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact (box16 i index).trans_le transfer
  · exact (box20 i index).trans_le transfer

end HeadlineRisk

open PorsRadix
namespace HeadContour
theorem residual (high : Bool) (d u k a m o w l s : ℕ) (hd : 0<d) (hu : 0<u)
    (hk : 0<k) (ha : 0<a) (hz : start k a≤m) (hl : 0<l) (hw : 0<w) (cap : 2^128<w^(l+1))
    (live : 0<Fintype.card (layer w l s)) (sg : signer d u k a w l s o≤10000000)
    (ve : verifier d u k m w l s≤450)
    (sec : PorsOrder.expectation (if high then 20 else 16) (d*u) k a≤1/(2:ℚ)^128)
    (sm : lowPrice (bytes d u k m l) (verifier d u k m w l s)<(if high then 2936 else 2760)) :
    ∃ i<(if high then 5 else 11), covered (if high then rows20 else rows16) i d u k a m w l s := by
  have same : size d (d*u) k m l=bytes d u k m l := by unfold size bytes;ring
  rw [←same] at sm
  rcases geometry high d u k a m o w l s hd hu hk ha hz hl hw cap live sg ve sm with ⟨i,hi,hh,kk,aa,_⟩|ok
  · exfalso
    apply not_lt_of_ge sec
    apply HeadlineRisk.rejects (if high then 20 else 16) (if high then boxes20 else boxes16)
      (if high then 49 else 50) i (d*u) k a _ hi hk hh kk aa
    cases high <;> decide +kernel
  · exact ok
end HeadContour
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


private def g7_18 : Shape := (Shape.fork (full 20) (Shape.fork (full 19) (full 18)))
private def window_g7_18 : ℕ := 0x61b4f0000000000000000000000000000000001a603a000000000000000000000000000000000714e80000000000000000000000

private theorem raw_g7_18 :
    let b : ℕ := 2^153
    let x := b^148
    let z := pack b x (x^(7+1)) g7_18 / x^7
    (z % b^(86+1) % (b-1), z / b^(86+1) % b^(89-86)) =
      (162598902306115185336239725477888,window_g7_18) := by
  dsimp only
  simp only [g7_18,pack,pack_full]
  decide +kernel

private theorem counts_g7_18 (m : ℕ) (lower : 86≤m) (upper : m≤89) :
    count (tree 7 18) 7 m = (162598902306115185336239725477888 + window_g7_18 % (2^153)^(m-86)) % (2^153-1) := by
  have shape : tree 7 18 = g7_18 := rfl
  rw [shape,←correct g7_18 7 m 148 (2^153) (by simp [g7_18,height,full_height])
    (by omega) (by simp [g7_18,leaves,full_leaves]),readCount,
    project _ _ 86 89 m (by decide) lower upper]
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

private def g7_17 : Shape := (Shape.fork (full 19) (Shape.fork (full 18) (full 17)))
private def window_g7_17 : ℕ := 0x26085c00000000000000000000000000000005264b00000000000000000000000000000000b1571000000000000000000000000000000017b98000000000000000000000

private theorem raw_g7_17 :
    let b : ℕ := 2^146
    let x := b^141
    let z := pack b x (x^(7+1)) g7_17 / x^7
    (z % b^(80+1) % (b-1), z / b^(80+1) % b^(84-80)) =
      (2107048904380045847533474414592,window_g7_17) := by
  dsimp only
  simp only [g7_17,pack,pack_full]
  decide +kernel

private theorem counts_g7_17 (m : ℕ) (lower : 80≤m) (upper : m≤84) :
    count (tree 7 17) 7 m = (2107048904380045847533474414592 + window_g7_17 % (2^146)^(m-80)) % (2^146-1) := by
  have shape : tree 7 17 = g7_17 := rfl
  rw [shape,←correct g7_17 7 m 141 (2^146) (by simp [g7_17,height,full_height])
    (by omega) (by simp [g7_17,leaves,full_leaves]),readCount,
    project _ _ 80 84 m (by decide) lower upper]
  have vals := Prod.mk.inj raw_g7_17
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^146)^(m-80)) % (2^146-1)) vals.1 vals.2

private theorem cost_7_17_80 : cost (tree 7 17) 7 17 80 = 51539556 :=
  evaluated 7 17 80 2107048904380045847533474414592 51539556
    ((counts_g7_17 80 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_7_17_82 : cost (tree 7 17) 7 17 82 = 14480890 :=
  evaluated 7 17 82 7499288437453074774709214773248 14480890
    ((counts_g7_17 82 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_7_17_84 : cost (tree 7 17) 7 17 84 = 4163942 :=
  evaluated 7 17 84 26080188142733217678941210411008 4163942
    ((counts_g7_17 84 (by decide) (by decide)).trans (by decide +kernel))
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

private theorem cost_8_16_92 : cost (tree 8 16) 8 16 92 = 2248734 :=
  evaluated 8 16 92 62961882285460388891586499142680576 2248734
    ((counts_g8_16 92 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_8_16_94 : cost (tree 8 16) 8 16 94 = 687682 :=
  evaluated 8 16 94 205886724379025568941566210703556608 687682
    ((counts_g8_16 94 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

/-- Tuples (selected leaves, base depth, final cutoff, rounded trials). -/
def known (k a j L : ℕ) : Bool :=
  ([(7,18,86,85489469),
    (7,18,87,45392016),
    (7,18,88,24228902),
    (7,18,89,13001473),
    (7,17,80,51539556),
    (7,17,82,14480890),
    (7,17,84,4163942),
    (8,15,83,4707910),
    (9,13,82,584218),
    (8,16,90,7533519),
    (8,16,92,2248734),
    (8,16,94,687682)] :
    List (ℕ×ℕ×ℕ×ℕ)).contains (k,a,j,L)

theorem work_lower (k a j L m : ℕ) (entry : known k a j L=true)
    (le : m≤j) (live : 0<count (tree k a) k m) :
    L ≤ cost (tree k a) k a m := by
  apply le_trans _ (earlier le live)
  simp only [known,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq] at entry
  rcases entry with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact (cost_7_18_86).ge
  · exact (cost_7_18_87).ge
  · exact (cost_7_18_88).ge
  · exact (cost_7_18_89).ge
  · exact (cost_7_17_80).ge
  · exact (cost_7_17_82).ge
  · exact (cost_7_17_84).ge
  · exact (cost_8_15_83).ge
  · exact (cost_9_13_82).ge
  · exact (cost_8_16_90).ge
  · exact (cost_8_16_92).ge
  · exact (cost_8_16_94).ge

end PorsCdfBounds

end
section
open TerminalCheck.HeadTerminal
namespace HeadProof

def countRows (high : Bool) := if high then 5 else 11
def target (high : Bool) := if high then 2936 else 2760
def packed (high : Bool) := if high then HeadContour.rows20 else HeadContour.rows16
def book (high : Bool) := if high then cells20 else cells16
def pick (high : Bool) (i : ℕ) : Entry := ((book high)[i]?).getD (⟨0,0,0,0,0,0,0,0,0⟩,[])
def aligned (p i : ℕ) (r : Row) : Prop :=
  r.d=HeadContour.field p i 0 ∧ r.u=HeadContour.field p i 1 ∧ r.k=HeadContour.field p i 2 ∧
  r.a=HeadContour.field p i 3 ∧ r.l=HeadContour.field p i 4 ∧ r.w=HeadContour.field p i 5 ∧
  r.v=HeadContour.field p i 6 ∧ r.lo=HeadContour.field p i 7 ∧ r.hi=HeadContour.field p i 8
instance (p i : ℕ) (r : Row) : Decidable (aligned p i r) := by unfold aligned; infer_instance
def consistent (high : Bool) (i : ℕ) :=
  let e := pick high i
  let r := e.1
  decide (aligned (packed high) i r ∧ r.lo=(r.k-1)*r.a-22 ∧
    min (r.lo+19) r.hi + 1 = r.lo + e.2.length) &&
    (List.range e.2.length).all fun j ↦
      let m := r.lo+j
      let obs := offset e m
      decide (obs.2=0 ∨ (m≤obs.1 ∧ PorsCdfBounds.known r.k r.a obs.1 obs.2=true))
private theorem tables (high : Bool) :
    (List.range (countRows high)).all (consistent high)=true := by cases high <;> decide +kernel
private theorem okRows (high : Bool) : (book high).all (rowTest (target high))=true := by
  cases high
  · exact cells16_pass
  · exact cells20_pass

private theorem measured {r : Row} {w s m L : ℕ}
    (ch : PorsModel.choice (PorsModel.tree r.k r.a) r.d r.u r.k r.a w r.l s m)
    (sg : PorsRadix.signer r.d r.u r.k r.a w r.l s
      (PorsModel.cost (PorsModel.tree r.k r.a) r.k r.a m)≤10000000)
    (lo : L≤PorsModel.cost (PorsModel.tree r.k r.a) r.k r.a m) :
    hyper r w s+f r+2*L≤10000000 ∧ ¬badRatio r m L (hyper r w s) := by
  let o := PorsModel.cost (PorsModel.tree r.k r.a) r.k r.a m
  have same : r.d*(2^r.u*(r.l*w+2)-1+PorsRadix.attempts w r.l s)=hyper r w s := by
    unfold hyper treeWork
    rw [Nat.mul_add]
    rfl
  change r.d*(2^r.u*(r.l*w+2)-1+PorsRadix.attempts w r.l s)+f r+2*o≤10000000 at sg
  rw [same] at sg
  change L≤o at lo
  refine ⟨by omega,?_⟩
  rintro ⟨notEnd,tooLarge⟩
  rcases ch.2.2.2.1 with yes|last
  · have good := yes.2
    have gasEq : PorsBaseAux.gas r.d r.u w r.l s = 42*hyper r w s+adjustment r := by
      unfold PorsBaseAux.gas
      rw [same]
      rfl
    change 100*(PorsBaseAux.gas r.d r.u w r.l s+42*f r+96*o) <
      111*(PorsBaseAux.gas r.d r.u w r.l s+42*(r.k-1)*(3*2^r.a-1)+th (r.k-1)+96*2^r.a) at good
    rw [gasEq] at good
    unfold reference at tooLarge
    omega
  · exact notEnd last

theorem fromRows (high : Bool) (d u k a m w l s : ℕ)
    (region : ∃ i<countRows high, HeadContour.covered (packed high) i d u k a m w l s)
    (ch : PorsModel.choice (PorsModel.tree k a) d u k a w l s m)
    (live : 0<Fintype.card (PorsRadix.layer w l s))
    (sg : PorsRadix.signer d u k a w l s (PorsModel.cost (PorsModel.tree k a) k a m)≤10000000)
    (ve : PorsRadix.verifier d u k m w l s≤450)
    (cheap : HeadContour.lowPrice (PorsRadix.bytes d u k m l) (PorsRadix.verifier d u k m w l s)<target high)
    (work_lower : ∀ k a j L m : ℕ, PorsCdfBounds.known k a j L=true → m≤j →
       0<PorsCdf.count (PorsModel.tree k a) k m → L≤PorsModel.cost (PorsModel.tree k a) k a m) : False := by
  obtain ⟨i,hi,reg⟩ := region
  let e := pick high i
  let r := e.1
  have limit : i<(book high).length := by
    have eq : (book high).length=countRows high := by cases high <;> decide
    omega
  have mem : e∈book high := by
    simp [e,pick,List.getElem?_eq_getElem limit]
  have checked := List.all_eq_true.mp (tables high) i (List.mem_range.mpr hi)
  change (decide (aligned (packed high) i r ∧ r.lo=(r.k-1)*r.a-22 ∧
       min (r.lo+19) r.hi + 1 = r.lo+e.2.length) && _)=true at checked
  simp only [Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨al,start,enough⟩,observations⟩ := checked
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
  let L := (offset e m).2
  have entry := List.all_eq_true.mp observations (m-r.lo) (List.mem_range.mpr j)
  change decide ((offset e (r.lo+(m-r.lo))).2=0 ∨
    (r.lo+(m-r.lo)≤(offset e (r.lo+(m-r.lo))).1 ∧
    PorsCdfBounds.known r.k r.a (offset e (r.lo+(m-r.lo))).1 (offset e (r.lo+(m-r.lo))).2=true))=true at entry
  rw [mid] at entry
  have lo : L≤PorsModel.cost (PorsModel.tree r.k r.a) r.k r.a m := by
    rcases of_decide_eq_true entry with zero|⟨before,known⟩
    · change (offset e m).2≤_
      rw [zero]
      omega
    · exact work_lower _ _ _ _ _ known before
        (lt_of_lt_of_le ch.2.2.1 (PorsBaseAux.counts_mono _ _ ch.1))
  have result := List.all_eq_true.mp (okRows high) e mem
  have row := List.all_eq_true.mp result (m-r.lo) (List.mem_range.mpr j)
  change test (target high) r (r.lo+(m-r.lo)) (offset e (r.lo+(m-r.lo))).2=true at row
  rw [mid] at row
  have both := measured ch sg lo
  exact sound row (aw ▸ cw) live (av ▸ cv) both.1 both.2 ve cheap

/-- Universal lower bound at the two prescribed signing-query budgets. The strict
    upper coverage bound is the only part of the floor convention needed here. -/
theorem lower (high : Bool) (d u k a w l s m : ℕ)
    (hd : 0<d) (hu : 0<u) (hk : 0<k) (ha : 0<a) (hw : 2≤w) (hl : 0<l)
    (coverage : 2^128 < w^(l+1)) (live : 0<Fintype.card (PorsRadix.layer w l s))
    (ch : PorsModel.choice (PorsModel.tree k a) d u k a w l s m)
    (sg : PorsRadix.signer d u k a w l s (PorsModel.cost (PorsModel.tree k a) k a m)≤10000000)
    (ve : PorsRadix.verifier d u k m w l s≤450)
    (risk : PorsOrder.expectation (if high then 20 else 16) (d*u) k a≤1/(2:ℚ)^128) :
    target high≤PorsRadix.bytes d u k m l := by
  by_contra! cheap
  have low : HeadContour.lowPrice (PorsRadix.bytes d u k m l)
      (PorsRadix.verifier d u k m w l s)<(if high then 2936 else 2760) := cheap
  have reg := HeadContour.residual high d u k a m _ w l s hd hu hk ha ch.1 hl (by omega)
    coverage live sg ve risk low
  exact fromRows high d u k a m w l s reg ch live sg ve low PorsCdfBounds.work_lower

end HeadProof

end

section
open TerminalCheck.HeadTerminal
namespace SingleTerminalRows
def cell16_0 : Entry := (⟨1,13,10,17,26,27,293,131,132⟩,[(132,688941),(132,688941)])
private theorem pass_cell16_0 : rowTest 2948 cell16_0=true := by decide +kernel
def cell16_1 : Entry := (⟨1,13,10,17,27,24,293,131,131⟩,[(131,1194641)])
private theorem pass_cell16_1 : rowTest 2948 cell16_1=true := by decide +kernel
def cell16_2 : Entry := (⟨1,14,9,17,38,10,310,114,120⟩,[(120,124837),(120,124837),(120,124837),(120,124837),(120,124837),(120,124837),(120,124837)])
private theorem pass_cell16_2 : rowTest 2948 cell16_2=true := by decide +kernel
def cell16_3 : Entry := (⟨1,14,9,17,39,10,310,114,119⟩,[(119,215764),(119,215764),(119,215764),(119,215764),(119,215764),(119,215764)])
private theorem pass_cell16_3 : rowTest 2948 cell16_3=true := by decide +kernel
def cell16_4 : Entry := (⟨1,14,9,17,40,9,310,114,118⟩,[(118,375097),(118,375097),(118,375097),(118,375097),(118,375097)])
private theorem pass_cell16_4 : rowTest 2948 cell16_4=true := by decide +kernel
def cell16_5 : Entry := (⟨1,14,9,17,41,9,310,114,117⟩,[(117,655829),(117,655829),(117,655829),(117,655829)])
private theorem pass_cell16_5 : rowTest 2948 cell16_5=true := by decide +kernel
def cell16_6 : Entry := (⟨1,14,9,17,42,8,310,114,116⟩,[(116,1153053),(116,1153053),(116,1153053)])
private theorem pass_cell16_6 : rowTest 2948 cell16_6=true := by decide +kernel
def cell16_7 : Entry := (⟨1,14,9,17,43,8,310,114,115⟩,[(115,2038349),(115,2038349)])
private theorem pass_cell16_7 : rowTest 2948 cell16_7=true := by decide +kernel
def cell16_8 : Entry := (⟨1,14,9,17,44,8,310,114,114⟩,[(114,3622583)])
private theorem pass_cell16_8 : rowTest 2948 cell16_8=true := by decide +kernel
def cell16_9 : Entry := (⟨1,14,10,16,32,15,301,122,125⟩,[(125,143759),(125,143759),(125,143759),(125,143759)])
private theorem pass_cell16_9 : rowTest 2948 cell16_9=true := by decide +kernel
def cell16_10 : Entry := (⟨1,14,10,16,33,14,301,122,124⟩,[(124,246608),(124,246608),(124,246608)])
private theorem pass_cell16_10 : rowTest 2948 cell16_10=true := by decide +kernel
def cell16_11 : Entry := (⟨1,14,10,16,34,13,301,122,123⟩,[(123,425537),(123,425537)])
private theorem pass_cell16_11 : rowTest 2948 cell16_11=true := by decide +kernel
def cell16_12 : Entry := (⟨1,14,10,16,35,12,301,122,122⟩,[(122,738518)])
private theorem pass_cell16_12 : rowTest 2948 cell16_12=true := by decide +kernel
def cells16 : List Entry := [cell16_0,cell16_1,cell16_2,cell16_3,cell16_4,cell16_5,cell16_6,cell16_7,cell16_8,cell16_9,cell16_10,cell16_11,cell16_12]
theorem cells16_pass : cells16.all (rowTest 2948)=true := by simp [cells16,pass_cell16_0,pass_cell16_1,pass_cell16_2,pass_cell16_3,pass_cell16_4,pass_cell16_5,pass_cell16_6,pass_cell16_7,pass_cell16_8,pass_cell16_9,pass_cell16_10,pass_cell16_11,pass_cell16_12]
def cells20 : List Entry := []
theorem cells20_pass : cells20.all (rowTest 3732)=true := by simp [cells20,]
end SingleTerminalRows

end

section
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
open PorsRadix
namespace SingleContour
def lowPrice (b _ : ℕ) := b
def hashLimit (_ _ : ℕ) := 450
def start (K A : ℕ) := (K-1)*A-22
def size (D H K M l : ℕ) := 32+4*D+16*(H+K+M+D*l)
def maxD (G D H K A l : ℕ) := (hashLimit G (size D H K (start K A) l)-(1+H+K+start K A+2*D))/D
def maxM (G D H K l : ℕ) := (G-1-(32+4*D))/16-H-K-D*l
def fixed (D U K A l W : ℕ) := D*(2^U*(l*W+2)-1)+(3*(K*2^A)-1)
def gate (G D U H K A Z l W : ℕ) : Bool :=
  let F:=fixed D U K A l W
  let V:=maxD G D H K A l
  decide (Z≤1 ∧ size D H K (start K A) l<G ∧ F+D*W≤10000000 ∧
    W^l≤((10000000-F)/D)*((V+(l-1)).descFactorial (l-1)/(l-1).factorial))
private theorem fit {G d u k a m o w l s D U H K A Z W : ℕ}
    (hd : 0<D) (lowD : D≤d) (lowU : U≤u) (lowH : H≤d*u) (lowK : K≤k)
    (lowA : A≤a) (lowZ : Z≤1) (lowW : W≤w) (hl : 0<l) (hw : 0<w)
    (live : 0<Fintype.card (layer w l s)) (sg : signer d u k a w l s o≤10000000)
    (hz : start k a≤m) (ve : verifier d u k m w l s≤450)
    (sm : lowPrice (size d (d*u) k m l) (verifier d u k m w l s)<G) :
    gate G D U H K A Z l W = true ∧ (w-1)*l-s≤maxD G D H K A l := by
  let v:=(w-1)*l-s
  let g:=attempts w l s
  let f:=fixed D U K A l W
  have ne : start K A≤m := by
    have c:=Nat.mul_le_mul (by omega : K-1≤k-1) lowA
    unfold start at *
    omega
  have sz : size D H K (start K A) l ≤ size d (d*u) k m l := by
    have dl := Nat.mul_le_mul_right l lowD
    unfold size
    omega
  have B : size d (d*u) k m l<G := sm
  have prospective := sz.trans_lt B
  have hh : verifier d u k m w l s≤hashLimit G (size D H K (start K A) l) := ve
  have hv : v≤maxD G D H K A l := by
    apply (Nat.le_div_iff_mul_le hd).2
    change 1+k+m+d*(v+2)+d*u≤hashLimit G (size D H K (start K A) l) at hh
    rw [Nat.mul_add] at hh
    have x:=Nat.mul_le_mul_right v lowD
    rw [Nat.mul_comm v D]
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
  exact ⟨decide_eq_true ⟨lowZ,by omega,by omega,vol⟩,hv⟩
end SingleContour

namespace SingleContour
def roots : ℕ := 115588921703476614983852299649642115063051904501145569411840609656140756259287548202637155143117005322098485877208957426460541614582052079690741605449755225304901303685217202930866241525921417340230648297145989263149452427089050093715373666690529938397919254874403450220577007065304272943274600067902933344349739250880706598219288141716349551607486782856537306092507582737754801713306053739583716194004137404355524467994319339924919809210478876706160564201998390469698833961271111078828636171861631324447846487966670261504576950263511004617643273235959257233400824306220076026716155490174078058639510070437032133436002332249679078345600817906859274618963873994053784643438427565812418674875708951062782912698655359186900304658728806564337569455931916718529941753525466546076009662543529777973446263328070859317262649732254020871787928408429916494087431540508988390383588709467611880867884829553593566953856201539092307552446902706791701172858796632545886490343130042015376179742528544813848961037775321481602357661958494395053642046469953065658595618246400243595963955999114113273343557335338430247987418623672063123517802229466046799556914260172801030500427964078400978541588672235790223505225865735358111755838429383425440507859329310764813031861184679642836589328269214341884192414621464830615175694531816156196478216891224881186673089343375782317767689036296692434388931689232963600449924306448673162392372476669553961146474953847334434326856691915880643027861368496829736791462408794778438648142226972290729899793421490701000979079782353764974468744386428266751193307474747090449628785958907519585209807805576040039063355260194408487839682027821222721
def boxes16 : ℕ := 1264395833822201228086123528615700337197759392806885178806968923807487782103700425158125317393221188248788697976557893483538021441954104277084131369776160337076490135905118658539138868826389405350193367507497243135903778145121788657021418055418520262619563279539425099208797581
def neg16 : ℕ := 8081220058176458988670635080688678505157440522523753838827407283476212061726647487743094150859141828557482126021573794456662466533271045601169943107703991403231955206846064847156956339462081798479546806129613255145623501791270472003583178819139154268963943350763285273560471859519472253145236157759221081718987228060457329019557472133705444104293335169
def rows16 : ℕ := 23042350995086250175542413457384231693315104233604792017919908141351270841880210694192391810448307313126031362291722765901758369267225014962431532079491580178808006727541210723677651181040242289010137215397558624621862617577222860787840060663913836602479064936274160379747325148962573418300847157725632413695960685057
def boxes20 : ℕ := 4739886135600364022865872271529346940064113111635900739896240082047500585167931844154699678178607975717564927662228501828748934389594564299827524160753359575557166323597815092064975208524953939754058663719172485021193926845923198234229924642710933271700086705029164045715433223763245647504981672194262823575845672527977130524633839160508135195041702462879538451517232267786834127993053286787940105714626974451730183523721507834628218859814992270
def neg20 : ℕ := 589924456366567088101603600974515047391368716330558655914615279702768356829900445946029594093423798564743222921600212140628179268087477098905345443331000147637017047576148614336767384392116423079004627255648183270809791746306760832815231343952517797577635842503182929012030667674504716085339927404776576420106033813089983422874679612429986721735339307929184803572079536038135702081977750838543264511394924288978298918459851396343728439299038659152479803084750607507810143827650761783111143705538840700520486709351933905418029624953381737287663745
def rows20 : ℕ := 0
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
private theorem root_test : (List.range 240).all
    (fun i ↦ decide ((low (i+1)-1)^(i+2)≤2^128))=true := by decide +kernel
private theorem minw {l w : ℕ} (hl : 0<l) (bl : l≤240) (cap : 2^128<w^(l+1)) : low l≤w := by
  by_contra! wrong
  have hm := List.all_eq_true.mp root_test (l-1) (List.mem_range.mpr (by omega))
  rw [show l-1+1=l by omega, show l-1+2=l+1 by omega] at hm
  exact (not_lt_of_ge ((Nat.pow_le_pow_left (by omega : w≤low l-1) (l+1)).trans (of_decide_eq_true hm))) cap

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
    (fun j ↦ last G D (j+1) rows nr 4 (point neg i)))


def covered (r i d u k a m w l s : ℕ) := d=field r i 0 ∧ u=field r i 1 ∧ k=field r i 2 ∧ a=field r i 3 ∧ l=field r i 4 ∧ field r i 5≤w ∧ (w-1)*l-s≤field r i 6 ∧ field r i 7≤m ∧ m≤field r i 8

private theorem useTables {G pos nr neg nn rows rn : ℕ}
    (bounds : G≤3732) (part : partition pos nr neg nn nr ⟨1,1,1,1⟩=true)
    (cost : ∀ D, D=1 → checkCost G D neg nn rows rn=true)
    (d u k a m o w l s : ℕ) (hd : 0<d) (one : d=1) (hu : 0<u) (hk : 0<k) (ha : 0<a)
    (hz : start k a≤m) (hl : 0<l) (hw : 0<w) (cap : 2^128<w^(l+1))
    (live : 0<Fintype.card (layer w l s)) (sg : signer d u k a w l s o≤10000000)
    (ve : verifier d u k m w l s≤450) (sm : lowPrice (size d (d*u) k m l) (verifier d u k m w l s)<G) :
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
  have ll' : l≤240 := by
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
    fit dpos dlow (hh p pp) pp.1 pp.2.1 pp.2.2.1 pp.2.2.2 wmin hl hw live sg hz ve sm
  have ct:=List.all_eq_true.mp (cost D (by simp [D,one])) i (List.mem_range.mpr hi)
  have yes:=List.all_eq_true.mp ct (l-1) (List.mem_range.mpr (by omega))
  rw [show l-1+1=l by omega] at yes
  obtain ⟨j,hj,hit⟩ := last_ok x cl (fun p pp ↦ (ff p pp).1) 4 _ ins yes
  rcases hit with ⟨sd,dd,uu,kk,aa,ls,ww,vv,zl,zh⟩
  have vv' := (ff x ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩).2
  have eq:=smallD sd
  rw [eq] at dd uu zh
  have ueq : u=field rows j 1 := Nat.eq_of_mul_eq_mul_left hd uu
  have mb : m≤maxM G d (d*u) k l := by unfold maxM;omega
  exact Or.inr ⟨j,hj,dd,ueq,kk,aa,ls,ww.trans wmin,vv'.trans vv,zl.trans_le hz,mb.trans_eq zh.symm⟩
private theorem part16 : partition boxes16 33 neg16 42 33 ⟨1,1,1,1⟩=true := by decide +kernel
private theorem cost16_1 : checkCost 2948 1 neg16 42 rows16 13=true := by decide +kernel
private theorem cost16 (D : ℕ) (one : D=1) : checkCost 2948 D neg16 42 rows16 13=true := by
  subst D
  exact cost16_1
private theorem part20 : partition boxes20 53 neg20 65 53 ⟨1,1,1,1⟩=true := by decide +kernel
private theorem cost20_1 : checkCost 3732 1 neg20 65 rows20 0=true := by decide +kernel
private theorem cost20 (D : ℕ) (one : D=1) : checkCost 3732 D neg20 65 rows20 0=true := by
  subst D
  exact cost20_1

theorem geometry (high : Bool) (d u k a m o w l s : ℕ) (hd : 0<d) (one : d=1) (hu : 0<u)
    (hk : 0<k) (ha : 0<a) (hz : start k a≤m) (hl : 0<l) (hw : 0<w) (cap : 2^128<w^(l+1))
    (live : 0<Fintype.card (layer w l s)) (sg : signer d u k a w l s o≤10000000)
    (ve : verifier d u k m w l s≤450)
    (sm : lowPrice (size d (d*u) k m l) (verifier d u k m w l s)<(if high then 3732 else 2948)) :
    covers (if high then boxes20 else boxes16) (if high then 53 else 33) ⟨d*u,k,a,1⟩ ∨
    ∃ i<(if high then 0 else 13), covered (if high then rows20 else rows16) i d u k a m w l s := by
  cases high
  · exact useTables (by decide) part16 cost16 d u k a m o w l s hd one hu hk ha hz hl hw cap live sg ve sm
  · exact useTables (by decide) part20 cost20 d u k a m o w l s hd one hu hk ha hz hl hw cap live sg ve sm
end SingleContour

end

section
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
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

namespace SingleRisk

def coord (packed i j : ℕ) := packed/(128^(4*i+j))%128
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

def boxes16 : ℕ := 1264395833822201228086123528615700337197759392806885178806968923807487782103700425158125317393221188248788697976557893483538021441954104277084131369776160337076490135905118658539138868826389405350193367507497243135903778145121788657021418055418520262619563279539425099208797581
private def cs16 : ℕ := 1436927317716964582926086914069078116842889654259367560722697045655560

private theorem checked16 : (List.range 33).all (test 16 boxes16 cs16)=true := by
  decide +kernel

theorem box16 (i : ℕ) (hi : i<33) :
    1/(2:ℚ)^128<PorsOrder.expectation 16 (coord boxes16 i 0) (coord boxes16 i 1) (coord boxes16 i 2) := by
  by_cases zero : cut cs16 i=0
  · have dense : ∀ j : Fin 33, cut cs16 j=0 → j.val=1 ∨ j.val=5 ∨ j.val=6 := by decide +kernel
    rcases dense ⟨i,hi⟩ zero with eq | eq | eq
    · have fixed : i=1 := eq
      subst i
      apply PorsCut.at_tail 16 13 23 7 4
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=5 := eq
      subst i
      apply PorsCut.at_tail 16 6 12 17 512
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=6 := eq
      subst i
      apply PorsCut.at_tail 16 6 21 14 512
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
  · exact sparse hi zero checked16

def boxes20 : ℕ := 4739886135600364022865872271529346940064113111635900739896240082047500585167931844154699678178607975717564927662228501828748934389594564299827524160753359575557166323597815092064975208524953939754058663719172485021193926845923198234229924642710933271700086705029164045715433223763245647504981672194262823575845672527977130524633839160508135195041702462879538451517232267786834127993053286787940105714626974451730183523721507834628218859814992270
private def cs20 : ℕ := 7758617154165805028252431487887396260731527813600273908273243005883017830907689349973591382493036796544

private theorem checked20 : (List.range 53).all (test 20 boxes20 cs20)=true := by
  decide +kernel

theorem box20 (i : ℕ) (hi : i<53) :
    1/(2:ℚ)^128<PorsOrder.expectation 20 (coord boxes20 i 0) (coord boxes20 i 1) (coord boxes20 i 2) := by
  by_cases zero : cut cs20 i=0
  · have dense : ∀ j : Fin 53, cut cs20 j=0 → j.val=0 ∨ j.val=3 ∨ j.val=4 ∨ j.val=5 ∨ j.val=6 ∨ j.val=7 ∨ j.val=8 ∨ j.val=49 ∨ j.val=50 ∨ j.val=51 ∨ j.val=52 := by decide +kernel
    rcases dense ⟨i,hi⟩ zero with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
    · have fixed : i=0 := eq
      subst i
      apply PorsCut.at_tail 20 14 115 4 32
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=3 := eq
      subst i
      apply PorsCut.at_tail 20 8 21 16 2048
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=4 := eq
      subst i
      apply PorsCut.at_tail 20 10 12 18 512
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=5 := eq
      subst i
      apply PorsCut.at_tail 20 12 11 18 128
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=6 := eq
      subst i
      apply PorsCut.at_tail 20 13 10 18 64
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=7 := eq
      subst i
      apply PorsCut.at_tail 20 13 15 14 64
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=8 := eq
      subst i
      apply PorsCut.at_tail 20 16 8 18 8
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=49 := eq
      subst i
      exact PorsCutWide.exact_bad 20 13 14 15 97 (by decide +kernel)
    · have fixed : i=50 := eq
      subst i
      exact PorsCutWide.exact_bad 20 13 13 16 104 (by decide +kernel)
    · have fixed : i=51 := eq
      subst i
      exact PorsCutWide.exact_bad 20 13 12 17 110 (by decide +kernel)
    · have fixed : i=52 := eq
      subst i
      exact PorsCutWide.exact_bad 20 12 13 17 218 (by decide +kernel)
  · exact sparse hi zero checked20


/-- Every coordinatewise dominated nonempty PORS parameter triple violates
    the exact clipped occupancy risk, at the original signing-query budget. -/
theorem rejects (p boxes n i h k a : ℕ)
    (mode : (p=16 ∧ boxes=boxes16 ∧ n=33) ∨ (p=20 ∧ boxes=boxes20 ∧ n=53))
    (index : i<n) (hk : 0<k)
    (hh : h≤coord boxes i 0) (kk : k≤coord boxes i 1) (aa : a≤coord boxes i 2) :
    1/(2:ℚ)^128 < PorsOrder.expectation p h k a := by
  have transfer := PorsOrder.risk_antitone p _ _ _ _ _ _ hk hh kk aa
  rcases mode with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact (box16 i index).trans_le transfer
  · exact (box20 i index).trans_le transfer

end SingleRisk

end

section
open PorsRadix
namespace SingleContour
theorem residual (high : Bool) (d u k a m o w l s : ℕ) (hd : 0<d) (one : d=1) (hu : 0<u)
    (hk : 0<k) (ha : 0<a) (hz : start k a≤m) (hl : 0<l) (hw : 0<w) (cap : 2^128<w^(l+1))
    (live : 0<Fintype.card (layer w l s)) (sg : signer d u k a w l s o≤10000000)
    (ve : verifier d u k m w l s≤450)
    (sec : PorsOrder.expectation (if high then 20 else 16) (d*u) k a≤1/(2:ℚ)^128)
    (sm : lowPrice (bytes d u k m l) (verifier d u k m w l s)<(if high then 3732 else 2948)) :
    ∃ i<(if high then 0 else 13), covered (if high then rows20 else rows16) i d u k a m w l s := by
  have same : size d (d*u) k m l=bytes d u k m l := by unfold size bytes;ring
  rw [←same] at sm
  rcases geometry high d u k a m o w l s hd one hu hk ha hz hl hw cap live sg ve sm with ⟨i,hi,hh,kk,aa,_⟩|ok
  · exfalso
    apply not_lt_of_ge sec
    apply SingleRisk.rejects (if high then 20 else 16) (if high then boxes20 else boxes16)
      (if high then 53 else 33) i (d*u) k a _ hi hk hh kk aa
    cases high <;> decide +kernel
  · exact ok
end SingleContour

end

section

open PorsOctopus PorsCdf PorsCapacity PorsBaseAux PorsModel

namespace SingleCdfBounds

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


private def g10_17 : Shape := (Shape.fork (Shape.fork (full 19) (full 18)) (full 19))
private def window_g10_17 : ℕ := 0x1bbd9c54000000000000000000000000000000000

private theorem raw_g10_17 :
    let b : ℕ := 2^214
    let x := b^211
    let z := pack b x (x^(10+1)) g10_17 / x^10
    (z % b^(131+1) % (b-1), z / b^(131+1) % b^(132-131)) =
      (3452104433883850980224771290747296360094175723520,window_g10_17) := by
  dsimp only
  simp only [g10_17,pack,pack_full]
  decide +kernel

private theorem counts_g10_17 (m : ℕ) (lower : 131≤m) (upper : m≤132) :
    count (tree 10 17) 10 m = (3452104433883850980224771290747296360094175723520 + window_g10_17 % (2^214)^(m-131)) % (2^214-1) := by
  have shape : tree 10 17 = g10_17 := rfl
  rw [shape,←correct g10_17 10 m 211 (2^214) (by simp [g10_17,height,full_height])
    (by omega) (by simp [g10_17,leaves,full_leaves]),readCount,
    project _ _ 131 132 m (by decide) lower upper]
  have vals := Prod.mk.inj raw_g10_17
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^214)^(m-131)) % (2^214-1)) vals.1 vals.2

private theorem cost_10_17_131 : cost (tree 10 17) 10 17 131 = 1194641 :=
  evaluated 10 17 131 3452104433883850980224771290747296360094175723520 1194641
    ((counts_g10_17 131 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_10_17_132 : cost (tree 10 17) 10 17 132 = 688941 :=
  evaluated 10 17 132 5986043789965293074390418326041143310778806173696 688941
    ((counts_g10_17 132 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private def g9_17 : Shape := (Shape.fork (Shape.fork (Shape.fork (full 18) (full 17)) (full 18)) (full 19))
private def window_g9_17 : ℕ := 0xec3038800000000000000000000000000000000000000001137ceba000000000000000000000000000000000000000013f60d44000000000000000000000000000000000000000017008d3400000000000000000000000000000000000000001a5aa2f200000000000000000000000000000000000000001e059e0c0000000000000000000000000000

private theorem raw_g9_17 :
    let b : ℕ := 2^191
    let x := b^190
    let z := pack b x (x^(9+1)) g9_17 / x^9
    (z % b^(114+1) % (b-1), z / b^(114+1) % b^(120-114)) =
      (3364940236800263238778741881208277261484032,window_g9_17) := by
  dsimp only
  simp only [g9_17,pack,pack_full]
  decide +kernel

private theorem counts_g9_17 (m : ℕ) (lower : 114≤m) (upper : m≤120) :
    count (tree 9 17) 9 m = (3364940236800263238778741881208277261484032 + window_g9_17 % (2^191)^(m-114)) % (2^191-1) := by
  have shape : tree 9 17 = g9_17 := rfl
  rw [shape,←correct g9_17 9 m 190 (2^191) (by simp [g9_17,height,full_height])
    (by omega) (by simp [g9_17,leaves,full_leaves]),readCount,
    project _ _ 114 120 m (by decide) lower upper]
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

/-- Tuples (selected leaves, base depth, final cutoff, rounded trials). -/
def known (k a j L : ℕ) : Bool :=
  ([(10,17,131,1194641),
    (10,17,132,688941),
    (9,17,114,3622583),
    (9,17,115,2038349),
    (9,17,116,1153053),
    (9,17,117,655829),
    (9,17,118,375097),
    (9,17,119,215764),
    (9,17,120,124837),
    (10,16,122,738518),
    (10,16,123,425537),
    (10,16,124,246608),
    (10,16,125,143759)] :
    List (ℕ×ℕ×ℕ×ℕ)).contains (k,a,j,L)

theorem work_lower (k a j L m : ℕ) (entry : known k a j L=true)
    (le : m≤j) (live : 0<count (tree k a) k m) :
    L ≤ cost (tree k a) k a m := by
  apply le_trans _ (earlier le live)
  simp only [known,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq] at entry
  rcases entry with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact (cost_10_17_131).ge
  · exact (cost_10_17_132).ge
  · exact (cost_9_17_114).ge
  · exact (cost_9_17_115).ge
  · exact (cost_9_17_116).ge
  · exact (cost_9_17_117).ge
  · exact (cost_9_17_118).ge
  · exact (cost_9_17_119).ge
  · exact (cost_9_17_120).ge
  · exact (cost_10_16_122).ge
  · exact (cost_10_16_123).ge
  · exact (cost_10_16_124).ge
  · exact (cost_10_16_125).ge

end SingleCdfBounds

end

section
open TerminalCheck.HeadTerminal
namespace SingleProof

def countRows (high : Bool) := if high then 0 else 13
def target (high : Bool) := if high then 3732 else 2948
def packed (high : Bool) := if high then SingleContour.rows20 else SingleContour.rows16
def book (high : Bool) := if high then SingleTerminalRows.cells20 else SingleTerminalRows.cells16
def pick (high : Bool) (i : ℕ) : Entry := ((book high)[i]?).getD (⟨0,0,0,0,0,0,0,0,0⟩,[])
def aligned (p i : ℕ) (r : Row) : Prop :=
  r.d=SingleContour.field p i 0 ∧ r.u=SingleContour.field p i 1 ∧ r.k=SingleContour.field p i 2 ∧
  r.a=SingleContour.field p i 3 ∧ r.l=SingleContour.field p i 4 ∧ r.w=SingleContour.field p i 5 ∧
  r.v=SingleContour.field p i 6 ∧ r.lo=SingleContour.field p i 7 ∧ r.hi=SingleContour.field p i 8
instance (p i : ℕ) (r : Row) : Decidable (aligned p i r) := by unfold aligned; infer_instance
def consistent (high : Bool) (i : ℕ) :=
  let e := pick high i
  let r := e.1
  decide (aligned (packed high) i r ∧ r.lo=(r.k-1)*r.a-22 ∧
    min (r.lo+19) r.hi + 1 = r.lo + e.2.length) &&
    (List.range e.2.length).all fun j ↦
      let m := r.lo+j
      let obs := offset e m
      decide (obs.2=0 ∨ (m≤obs.1 ∧ SingleCdfBounds.known r.k r.a obs.1 obs.2=true))
private theorem tables (high : Bool) :
    (List.range (countRows high)).all (consistent high)=true := by cases high <;> decide +kernel
private theorem okRows (high : Bool) : (book high).all (rowTest (target high))=true := by
  cases high
  · exact SingleTerminalRows.cells16_pass
  · exact SingleTerminalRows.cells20_pass

private theorem measured {r : Row} {w s m L : ℕ}
    (ch : PorsModel.choice (PorsModel.tree r.k r.a) r.d r.u r.k r.a w r.l s m)
    (sg : PorsRadix.signer r.d r.u r.k r.a w r.l s
      (PorsModel.cost (PorsModel.tree r.k r.a) r.k r.a m)≤10000000)
    (lo : L≤PorsModel.cost (PorsModel.tree r.k r.a) r.k r.a m) :
    hyper r w s+f r+2*L≤10000000 ∧ ¬badRatio r m L (hyper r w s) := by
  let o := PorsModel.cost (PorsModel.tree r.k r.a) r.k r.a m
  have same : r.d*(2^r.u*(r.l*w+2)-1+PorsRadix.attempts w r.l s)=hyper r w s := by
    unfold hyper treeWork
    rw [Nat.mul_add]
    rfl
  change r.d*(2^r.u*(r.l*w+2)-1+PorsRadix.attempts w r.l s)+f r+2*o≤10000000 at sg
  rw [same] at sg
  change L≤o at lo
  refine ⟨by omega,?_⟩
  rintro ⟨notEnd,tooLarge⟩
  rcases ch.2.2.2.1 with yes|last
  · have good := yes.2
    have gasEq : PorsBaseAux.gas r.d r.u w r.l s = 42*hyper r w s+adjustment r := by
      unfold PorsBaseAux.gas
      rw [same]
      rfl
    change 100*(PorsBaseAux.gas r.d r.u w r.l s+42*f r+96*o) <
      111*(PorsBaseAux.gas r.d r.u w r.l s+42*(r.k-1)*(3*2^r.a-1)+th (r.k-1)+96*2^r.a) at good
    rw [gasEq] at good
    unfold reference at tooLarge
    omega
  · exact notEnd last

theorem fromRows (high : Bool) (d u k a m w l s : ℕ)
    (region : ∃ i<countRows high, SingleContour.covered (packed high) i d u k a m w l s)
    (ch : PorsModel.choice (PorsModel.tree k a) d u k a w l s m)
    (live : 0<Fintype.card (PorsRadix.layer w l s))
    (sg : PorsRadix.signer d u k a w l s (PorsModel.cost (PorsModel.tree k a) k a m)≤10000000)
    (ve : PorsRadix.verifier d u k m w l s≤450)
    (cheap : SingleContour.lowPrice (PorsRadix.bytes d u k m l) (PorsRadix.verifier d u k m w l s)<target high)
    (work_lower : ∀ k a j L m : ℕ, SingleCdfBounds.known k a j L=true → m≤j →
       0<PorsCdf.count (PorsModel.tree k a) k m → L≤PorsModel.cost (PorsModel.tree k a) k a m) : False := by
  obtain ⟨i,hi,reg⟩ := region
  let e := pick high i
  let r := e.1
  have limit : i<(book high).length := by
    have eq : (book high).length=countRows high := by cases high <;> decide
    omega
  have mem : e∈book high := by
    simp [e,pick,List.getElem?_eq_getElem limit]
  have checked := List.all_eq_true.mp (tables high) i (List.mem_range.mpr hi)
  change (decide (aligned (packed high) i r ∧ r.lo=(r.k-1)*r.a-22 ∧
       min (r.lo+19) r.hi + 1 = r.lo+e.2.length) && _)=true at checked
  simp only [Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨al,start,enough⟩,observations⟩ := checked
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
  let L := (offset e m).2
  have entry := List.all_eq_true.mp observations (m-r.lo) (List.mem_range.mpr j)
  change decide ((offset e (r.lo+(m-r.lo))).2=0 ∨
    (r.lo+(m-r.lo)≤(offset e (r.lo+(m-r.lo))).1 ∧
    SingleCdfBounds.known r.k r.a (offset e (r.lo+(m-r.lo))).1 (offset e (r.lo+(m-r.lo))).2=true))=true at entry
  rw [mid] at entry
  have lo : L≤PorsModel.cost (PorsModel.tree r.k r.a) r.k r.a m := by
    rcases of_decide_eq_true entry with zero|⟨before,known⟩
    · change (offset e m).2≤_
      rw [zero]
      omega
    · exact work_lower _ _ _ _ _ known before
        (lt_of_lt_of_le ch.2.2.1 (PorsBaseAux.counts_mono _ _ ch.1))
  have result := List.all_eq_true.mp (okRows high) e mem
  have row := List.all_eq_true.mp result (m-r.lo) (List.mem_range.mpr j)
  change test (target high) r (r.lo+(m-r.lo)) (offset e (r.lo+(m-r.lo))).2=true at row
  rw [mid] at row
  have both := measured ch sg lo
  exact sound row (aw ▸ cw) live (av ▸ cv) both.1 both.2 ve cheap

/-- Universal lower bound at the two prescribed signing-query budgets. The strict
    upper coverage bound is the only part of the floor convention needed here. -/
theorem lower (high : Bool) (d u k a w l s m : ℕ)
    (hd : 0<d) (one : d=1) (hu : 0<u) (hk : 0<k) (ha : 0<a) (hw : 2≤w) (hl : 0<l)
    (coverage : 2^128 < w^(l+1)) (live : 0<Fintype.card (PorsRadix.layer w l s))
    (ch : PorsModel.choice (PorsModel.tree k a) d u k a w l s m)
    (sg : PorsRadix.signer d u k a w l s (PorsModel.cost (PorsModel.tree k a) k a m)≤10000000)
    (ve : PorsRadix.verifier d u k m w l s≤450)
    (risk : PorsOrder.expectation (if high then 20 else 16) (d*u) k a≤1/(2:ℚ)^128) :
    target high≤PorsRadix.bytes d u k m l := by
  by_contra! cheap
  have low : SingleContour.lowPrice (PorsRadix.bytes d u k m l)
      (PorsRadix.verifier d u k m w l s)<(if high then 3732 else 2948) := cheap
  have reg := SingleContour.residual high d u k a m _ w l s hd one hu hk ha ch.1 hl (by omega)
    coverage live sg ve risk low
  exact fromRows high d u k a m w l s reg ch live sg ve low SingleCdfBounds.work_lower

end SingleProof

end

namespace FS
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
open PorsRadix
namespace FloorFors
def nodes (K A : ℕ) := (K-1)*(A+1)
def size (D H K A l : ℕ) := 32+4*D+16*(nodes K A+H+D*l)
def maxD (G D H K A l : ℕ) := (450-(2+H+nodes K A+2*D))/D
def fixed (D U K A Z l W : ℕ) := D*(2^U*(l*W+2)-1)+(K-1)*(3*2^A-1)+1+2*2^Z
def sign (d u k a z w l s : ℕ) := d*(2^u*(l*w+2)-1+attempts w l s)+(k-1)*(3*2^a-1)+1+2*2^z
def verify (d u k a w l s : ℕ) := 2+d*u+nodes k a+d*((w-1)*l-s+2)

def gate (G D U H K A Z l W : ℕ) : Bool :=
  let F:=fixed D U K A Z l W
  let V:=maxD G D H K A l
  decide (size D H K A l<G ∧ F+D*W≤10000000 ∧
    W^l≤((10000000-F)/D)*((V+(l-1)).descFactorial (l-1)/(l-1).factorial))

private theorem fit {G d u k a z w l s D U H K A Z W : ℕ}
    (hd : 0<D) (lowD : D≤d) (lowU : U≤u) (lowH : H≤d*u) (lowK : K≤k)
    (lowA : A≤a) (lowZ : Z≤z) (lowW : W≤w) (hl : 0<l) (hw : 0<w)
    (live : 0<Fintype.card (layer w l s)) (sg : sign d u k a z w l s≤10000000)
    (ve : verify d u k a w l s≤450) (sm : size d (d*u) k a l<G) :
    gate G D U H K A Z l W = true ∧ (w-1)*l-s≤maxD G D H K A l := by
  let v:=(w-1)*l-s
  let g:=attempts w l s
  let f:=fixed D U K A Z l W
  have ne : nodes K A ≤ nodes k a := Nat.mul_le_mul (by omega) (by omega)
  have sz : size D H K A l ≤ size d (d*u) k a l := by
    have dl := Nat.mul_le_mul_right l lowD
    unfold size
    omega
  have hh := ve
  have hv : v≤maxD G D H K A l := by
    apply (Nat.le_div_iff_mul_le hd).2
    change 2+d*u+nodes k a+d*(v+2)≤450 at hh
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
end FloorFors

end

section
namespace FloorFors
def roots : ℕ := 115588921703476614983852299649642115063051904501145569411840609656140756259287548202637155143117005322098485877208957426460541614582052079690741605449755225304901303685217202930866241525921417340230648297145989263149452427089050093715373666690529938397919254874403450220577007065304272943274600067902933344349739250880706598219288141716349551607486782856537306092507582737754801713306053739583716194004137404355524467994319339924919809210478876706160564201998390469698833961271111078828636171861631324447846487966670261504576950263511004617643273235959257233400824306220076026716155490174078058639510070437032133436002332249679078345600817906859274618963873994053784643438427565812418674875708951062782912698655359186900304658728806564337569455931916718529941753525466546076009662543529777973446263328070859317262649732254020871787928408429916494087431540508988390383588709467611880867884829553593566953856201539092307552446902706791701172858796632545886490343130042015376179742528544813848961037775321481602357661958494395053642046469953065658595618246400243595963955999114113273343557335338430247987418623672063123517802229466046799556914260172801030500427964078400978541588672235790223505225865735358111755838429383425440507859329310764813031861184679642836589328269214341884192414621464830615175694531816156196478216891224881186673089343375782317767689036296692434388931689232963600449924306448673162392372476669553961146474953847334434326856691915880643027861368496829736791462408794778438648142226972290729899793421490701000979079782353764974468744386428266751193307474747090449628785958907519585209807805576040039063355260194408487839682027821222721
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

def low (l : ℕ) := roots/(8388608^(l-1))%8388608
private theorem root_test : (List.range 240).all
    (fun i ↦ decide ((low (i+1)-1)^(i+1+1)≤2^128))=true := by decide +kernel
private theorem minw {l w : ℕ} (hl : 0<l) (bl : l≤240) (cap : 2^128<w^(l+1)) : low l≤w := by
  by_contra! wrong
  have hm := List.all_eq_true.mp root_test (l-1) (List.mem_range.mpr (by omega))
  rw [show l-1+1=l by omega] at hm
  exact (not_le_of_gt cap) (le_trans (Nat.pow_le_pow_left (by omega : w≤low l-1) _) (of_decide_eq_true hm))

private def ceilHeight (p : Pt) (d : ℕ) := (p.h+d-1)/d
private def impossible (B d l : ℕ) (p : Pt) : Bool :=
  let u := ceilHeight p d
  !gate B d u (d*u) p.k p.a (max p.a p.z) l (low l)
private def checkD (B neg nn d : ℕ) :=
  (List.range nn).all fun i ↦ (List.range (B/(16*d))).all fun j ↦
    impossible B d (j+1) (point neg i)

private theorem useCost {B pos nr neg nn : ℕ} {restricted : Bool} (smallB : B≤3732)
    (part : partition pos nr neg nn nr ⟨1,2,1,1⟩=true)
    (cost : ∀ d, 0<d → d≤B/16 → (restricted=true → d=1) → checkD B neg nn d=true)
    (d u k a z w l s : ℕ) (hd : 0<d) (hu : 0<u) (hk : 2≤k) (ha : 0<a)
    (hz : a≤z) (hl : 0<l) (hw : 0<w) (cap : 2^128<w^(l+1)) (live : 0<Fintype.card (PorsRadix.layer w l s))
    (single : restricted=true → d=1) (ve : verify d u k a w l s≤450) (sg : sign d u k a z w l s≤10000000) (sm : size d (d*u) k a l<B) :
    covers pos nr ⟨d*u,k,a,z⟩ := by
  rcases partition_ok ⟨d*u,k,a,z⟩ nr le_rfl ⟨1,2,1,1⟩
    ⟨Nat.mul_pos hd hu,hk,ha,ha.trans_le hz⟩ part with yes|⟨i,hi,ins⟩
  · exact yes
  exfalso
  let p := point neg i
  obtain ⟨hh,hk',ha',hz'⟩ : dom p ⟨d*u,k,a,z⟩ := ins
  change p.h≤d*u at hh
  change p.k≤k at hk'
  change p.a≤a at ha'
  change p.z≤z at hz'
  have bound := sm
  unfold size at bound
  have dl := Nat.mul_le_mul_left d hl
  have ld := Nat.mul_le_mul_right l hd
  simp only [Nat.mul_one,Nat.one_mul] at dl ld
  have ll : l≤B/(16*d) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).2
    rw [show l*(16*d)=16*(d*l) by ring]
    omega
  have lmin := minw hl (by omega : l≤240) cap
  have upper : ceilHeight p d≤u := by
    unfold ceilHeight
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul hd).2
    rw [Nat.succ_mul,Nat.mul_comm u d]
    omega
  have ck := List.all_eq_true.mp (cost d hd (by omega) single) i (List.mem_range.mpr hi)
  have ok := List.all_eq_true.mp ck (l-1) (List.mem_range.mpr (by omega))
  rw [show l-1+1=l by omega] at ok
  change impossible B d l p=true at ok
  have yes := (fit hd le_rfl upper (Nat.mul_le_mul_left d upper) hk' ha'
      (max_le (ha'.trans hz) hz') lmin hl hw live sg ve sm).1
  change (!gate B d (ceilHeight p d) (d*ceilHeight p d) p.k p.a (max p.a p.z) l (low l))=true at ok
  simp [yes] at ok

def ba16 : ℕ := 232358393226877651249227935439070250459374386436342550793394459408484881274350936818436036885110651635448290332811680100811135573981833742354882253447062844351169960039752372035891086727935268785581743085954776992654735
def nega16 : ℕ := 217883589203318821301615936735518327786011164180298904241188213722486005533451979736205370570010094504296207653458201637710096823184471150029867457473498613126657868696278019137864845730474218498191395131012681544091935794249277817834927826001573891367635827338614589251130237488065572722872285151329950560470250297839335944559761348835721255435493674895270265966892271170384636708771932564955073148263374933967677440257
private theorem parta16 : partition ba16 26 nega16 50 26 ⟨1,2,1,1⟩=true := by decide +kernel
private theorem costa16_0 : (List.range 10).all (fun i ↦ checkD 2760 nega16 50 (i+1))=true := by decide +kernel
private theorem costa16_10 : (List.range 10).all (fun i ↦ checkD 2760 nega16 50 (i+11))=true := by decide +kernel
private theorem costa16_20 : (List.range 10).all (fun i ↦ checkD 2760 nega16 50 (i+21))=true := by decide +kernel
private theorem costa16_30 : (List.range 10).all (fun i ↦ checkD 2760 nega16 50 (i+31))=true := by decide +kernel
private theorem costa16_40 : (List.range 10).all (fun i ↦ checkD 2760 nega16 50 (i+41))=true := by decide +kernel
private theorem costa16_50 : (List.range 10).all (fun i ↦ checkD 2760 nega16 50 (i+51))=true := by decide +kernel
private theorem costa16_60 : (List.range 10).all (fun i ↦ checkD 2760 nega16 50 (i+61))=true := by decide +kernel
private theorem costa16_70 : (List.range 10).all (fun i ↦ checkD 2760 nega16 50 (i+71))=true := by decide +kernel
private theorem costa16_80 : (List.range 10).all (fun i ↦ checkD 2760 nega16 50 (i+81))=true := by decide +kernel
private theorem costa16_90 : (List.range 10).all (fun i ↦ checkD 2760 nega16 50 (i+91))=true := by decide +kernel
private theorem costa16_100 : (List.range 10).all (fun i ↦ checkD 2760 nega16 50 (i+101))=true := by decide +kernel
private theorem costa16_110 : (List.range 10).all (fun i ↦ checkD 2760 nega16 50 (i+111))=true := by decide +kernel
private theorem costa16_120 : (List.range 10).all (fun i ↦ checkD 2760 nega16 50 (i+121))=true := by decide +kernel
private theorem costa16_130 : (List.range 10).all (fun i ↦ checkD 2760 nega16 50 (i+131))=true := by decide +kernel
private theorem costa16_140 : (List.range 10).all (fun i ↦ checkD 2760 nega16 50 (i+141))=true := by decide +kernel
private theorem costa16_150 : (List.range 10).all (fun i ↦ checkD 2760 nega16 50 (i+151))=true := by decide +kernel
private theorem costa16_160 : (List.range 10).all (fun i ↦ checkD 2760 nega16 50 (i+161))=true := by decide +kernel
private theorem costa16_170 : (List.range 2).all (fun i ↦ checkD 2760 nega16 50 (i+171))=true := by decide +kernel
private theorem costa16 (d : ℕ) (hd : 0<d) (hh : d≤2760/16) (single : false=true → d=1) : checkD 2760 nega16 50 d=true := by
  by_cases stop : d≤10
  · have h := List.all_eq_true.mp costa16_0 (d-1) (List.mem_range.mpr (by omega))
    simpa only [show d-1+1=d by omega] using h
  by_cases stop : d≤20
  · have h := List.all_eq_true.mp costa16_10 (d-11) (List.mem_range.mpr (by omega))
    simpa only [show d-11+11=d by omega] using h
  by_cases stop : d≤30
  · have h := List.all_eq_true.mp costa16_20 (d-21) (List.mem_range.mpr (by omega))
    simpa only [show d-21+21=d by omega] using h
  by_cases stop : d≤40
  · have h := List.all_eq_true.mp costa16_30 (d-31) (List.mem_range.mpr (by omega))
    simpa only [show d-31+31=d by omega] using h
  by_cases stop : d≤50
  · have h := List.all_eq_true.mp costa16_40 (d-41) (List.mem_range.mpr (by omega))
    simpa only [show d-41+41=d by omega] using h
  by_cases stop : d≤60
  · have h := List.all_eq_true.mp costa16_50 (d-51) (List.mem_range.mpr (by omega))
    simpa only [show d-51+51=d by omega] using h
  by_cases stop : d≤70
  · have h := List.all_eq_true.mp costa16_60 (d-61) (List.mem_range.mpr (by omega))
    simpa only [show d-61+61=d by omega] using h
  by_cases stop : d≤80
  · have h := List.all_eq_true.mp costa16_70 (d-71) (List.mem_range.mpr (by omega))
    simpa only [show d-71+71=d by omega] using h
  by_cases stop : d≤90
  · have h := List.all_eq_true.mp costa16_80 (d-81) (List.mem_range.mpr (by omega))
    simpa only [show d-81+81=d by omega] using h
  by_cases stop : d≤100
  · have h := List.all_eq_true.mp costa16_90 (d-91) (List.mem_range.mpr (by omega))
    simpa only [show d-91+91=d by omega] using h
  by_cases stop : d≤110
  · have h := List.all_eq_true.mp costa16_100 (d-101) (List.mem_range.mpr (by omega))
    simpa only [show d-101+101=d by omega] using h
  by_cases stop : d≤120
  · have h := List.all_eq_true.mp costa16_110 (d-111) (List.mem_range.mpr (by omega))
    simpa only [show d-111+111=d by omega] using h
  by_cases stop : d≤130
  · have h := List.all_eq_true.mp costa16_120 (d-121) (List.mem_range.mpr (by omega))
    simpa only [show d-121+121=d by omega] using h
  by_cases stop : d≤140
  · have h := List.all_eq_true.mp costa16_130 (d-131) (List.mem_range.mpr (by omega))
    simpa only [show d-131+131=d by omega] using h
  by_cases stop : d≤150
  · have h := List.all_eq_true.mp costa16_140 (d-141) (List.mem_range.mpr (by omega))
    simpa only [show d-141+141=d by omega] using h
  by_cases stop : d≤160
  · have h := List.all_eq_true.mp costa16_150 (d-151) (List.mem_range.mpr (by omega))
    simpa only [show d-151+151=d by omega] using h
  by_cases stop : d≤170
  · have h := List.all_eq_true.mp costa16_160 (d-161) (List.mem_range.mpr (by omega))
    simpa only [show d-161+161=d by omega] using h
  have h := List.all_eq_true.mp costa16_170 (d-171) (List.mem_range.mpr (by omega))
  simpa only [show d-171+171=d by omega] using h
private theorem riska16 (i : ℕ) (hi : i<26) : (2:ℚ)^(ForsRisk.coord ba16 i 3) < ForsRisk.risk 65536 (ForsRisk.coord ba16 i 0) (ForsRisk.coord ba16 i 1) (ForsRisk.coord ba16 i 2)*2^128 := by
  interval_cases i
  · apply ForsRisk.at_list 16 15 75 4 22 [16] <;> decide +kernel
  · apply ForsRisk.at_list 16 39 5 20 22 [1] <;> decide +kernel
  · apply ForsRisk.at_list 16 38 13 7 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 16 36 50 2 22 [2] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 23 8 22 [14,15,16,17] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 14 11 22 [11,12,13] <;> decide +kernel
  · apply ForsRisk.at_list 16 26 22 5 22 [2] <;> decide +kernel
  · apply ForsRisk.at_list 16 26 7 16 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 16 12 10 16 22 [19,20,21,22,23,24,25,26,27] <;> decide +kernel
  · apply ForsRisk.at_list 16 26 9 12 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 16 22 26 5 22 [3,4,5] <;> decide +kernel
  · apply ForsRisk.at_list 16 13 8 18 22 [13] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 11 13 22 [10] <;> decide +kernel
  · apply ForsRisk.at_list 16 32 11 9 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 16 16 16 9 22 [7,8] <;> decide +kernel
  · apply ForsRisk.at_list 16 39 14 6 22 [1] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 9 16 21 [7,8,9,10,11] <;> decide +kernel
  · apply ForsRisk.at_list 16 27 6 19 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 16 8 12 17 22 [266] <;> decide +kernel
  · apply ForsRisk.at_list 16 19 12 10 22 [3] <;> decide +kernel
  · apply ForsRisk.at_list 16 19 8 15 22 [2] <;> decide +kernel
  · apply ForsRisk.at_list 16 24 24 5 21 [3,4] <;> decide +kernel
  · apply ForsRisk.at_list 16 13 10 15 22 [14,15] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 7 20 22 [7,8,9] <;> decide +kernel
  · apply ForsRisk.at_list 16 16 67 4 22 [12,13,14] <;> decide +kernel
  · apply ForsRisk.at_list 16 18 17 8 21 [3,4,5,6,7,8] <;> decide +kernel
theorem lowera16 (d u k a z w l s : ℕ) (hd : 0<d) (hu : 0<u) (hk : 2≤k) (ha : 0<a)
    (hz : a≤z) (hl : 0<l) (hw : 0<w) (cap : 2^128<w^(l+1)) (live : 0<Fintype.card (PorsRadix.layer w l s))
    (one : false=true → d=1) (ve : verify d u k a w l s≤450) (sg : sign d u k a z w l s≤10000000)
    (sec : ForsRisk.risk 65536 (d*u) k a*2^128≤(2:ℚ)^z) : 2760≤size d (d*u) k a l := by
  by_contra! cheap
  obtain ⟨i,hi,hh,hk',ha',hz'⟩ := useCost (by decide) parta16 costa16 d u k a z w l s hd hu hk ha hz hl hw cap live one ve sg cheap
  exact (not_lt_of_ge sec) (ForsRisk.spread riska16 ⟨i,hi,hh,hk',ha',hz'⟩)

def ba20 : ℕ := 38359977016212449228950360976811068523739480984746460706478894171941880322924094047432211548683645466706820387009939327085085621512834768967994063499187655323928718100262244993252583310
def nega20 : ℕ := 5798372327910745150049381533401520445287390369783267983688713871366867654076965131871142438134555063508629535428056961897047486118628980882453336782664805758757675857526914416022444623649256335541926640783008630494139970745567649012181352045181659295129042744557638147154409515908609115878707197542773156757761
private theorem parta20 : partition ba20 22 nega20 37 22 ⟨1,2,1,1⟩=true := by decide +kernel
private theorem costa20_0 : (List.range 10).all (fun i ↦ checkD 2936 nega20 37 (i+1))=true := by decide +kernel
private theorem costa20_10 : (List.range 10).all (fun i ↦ checkD 2936 nega20 37 (i+11))=true := by decide +kernel
private theorem costa20_20 : (List.range 10).all (fun i ↦ checkD 2936 nega20 37 (i+21))=true := by decide +kernel
private theorem costa20_30 : (List.range 10).all (fun i ↦ checkD 2936 nega20 37 (i+31))=true := by decide +kernel
private theorem costa20_40 : (List.range 10).all (fun i ↦ checkD 2936 nega20 37 (i+41))=true := by decide +kernel
private theorem costa20_50 : (List.range 10).all (fun i ↦ checkD 2936 nega20 37 (i+51))=true := by decide +kernel
private theorem costa20_60 : (List.range 10).all (fun i ↦ checkD 2936 nega20 37 (i+61))=true := by decide +kernel
private theorem costa20_70 : (List.range 10).all (fun i ↦ checkD 2936 nega20 37 (i+71))=true := by decide +kernel
private theorem costa20_80 : (List.range 10).all (fun i ↦ checkD 2936 nega20 37 (i+81))=true := by decide +kernel
private theorem costa20_90 : (List.range 10).all (fun i ↦ checkD 2936 nega20 37 (i+91))=true := by decide +kernel
private theorem costa20_100 : (List.range 10).all (fun i ↦ checkD 2936 nega20 37 (i+101))=true := by decide +kernel
private theorem costa20_110 : (List.range 10).all (fun i ↦ checkD 2936 nega20 37 (i+111))=true := by decide +kernel
private theorem costa20_120 : (List.range 10).all (fun i ↦ checkD 2936 nega20 37 (i+121))=true := by decide +kernel
private theorem costa20_130 : (List.range 10).all (fun i ↦ checkD 2936 nega20 37 (i+131))=true := by decide +kernel
private theorem costa20_140 : (List.range 10).all (fun i ↦ checkD 2936 nega20 37 (i+141))=true := by decide +kernel
private theorem costa20_150 : (List.range 10).all (fun i ↦ checkD 2936 nega20 37 (i+151))=true := by decide +kernel
private theorem costa20_160 : (List.range 10).all (fun i ↦ checkD 2936 nega20 37 (i+161))=true := by decide +kernel
private theorem costa20_170 : (List.range 10).all (fun i ↦ checkD 2936 nega20 37 (i+171))=true := by decide +kernel
private theorem costa20_180 : (List.range 3).all (fun i ↦ checkD 2936 nega20 37 (i+181))=true := by decide +kernel
private theorem costa20 (d : ℕ) (hd : 0<d) (hh : d≤2936/16) (single : false=true → d=1) : checkD 2936 nega20 37 d=true := by
  by_cases stop : d≤10
  · have h := List.all_eq_true.mp costa20_0 (d-1) (List.mem_range.mpr (by omega))
    simpa only [show d-1+1=d by omega] using h
  by_cases stop : d≤20
  · have h := List.all_eq_true.mp costa20_10 (d-11) (List.mem_range.mpr (by omega))
    simpa only [show d-11+11=d by omega] using h
  by_cases stop : d≤30
  · have h := List.all_eq_true.mp costa20_20 (d-21) (List.mem_range.mpr (by omega))
    simpa only [show d-21+21=d by omega] using h
  by_cases stop : d≤40
  · have h := List.all_eq_true.mp costa20_30 (d-31) (List.mem_range.mpr (by omega))
    simpa only [show d-31+31=d by omega] using h
  by_cases stop : d≤50
  · have h := List.all_eq_true.mp costa20_40 (d-41) (List.mem_range.mpr (by omega))
    simpa only [show d-41+41=d by omega] using h
  by_cases stop : d≤60
  · have h := List.all_eq_true.mp costa20_50 (d-51) (List.mem_range.mpr (by omega))
    simpa only [show d-51+51=d by omega] using h
  by_cases stop : d≤70
  · have h := List.all_eq_true.mp costa20_60 (d-61) (List.mem_range.mpr (by omega))
    simpa only [show d-61+61=d by omega] using h
  by_cases stop : d≤80
  · have h := List.all_eq_true.mp costa20_70 (d-71) (List.mem_range.mpr (by omega))
    simpa only [show d-71+71=d by omega] using h
  by_cases stop : d≤90
  · have h := List.all_eq_true.mp costa20_80 (d-81) (List.mem_range.mpr (by omega))
    simpa only [show d-81+81=d by omega] using h
  by_cases stop : d≤100
  · have h := List.all_eq_true.mp costa20_90 (d-91) (List.mem_range.mpr (by omega))
    simpa only [show d-91+91=d by omega] using h
  by_cases stop : d≤110
  · have h := List.all_eq_true.mp costa20_100 (d-101) (List.mem_range.mpr (by omega))
    simpa only [show d-101+101=d by omega] using h
  by_cases stop : d≤120
  · have h := List.all_eq_true.mp costa20_110 (d-111) (List.mem_range.mpr (by omega))
    simpa only [show d-111+111=d by omega] using h
  by_cases stop : d≤130
  · have h := List.all_eq_true.mp costa20_120 (d-121) (List.mem_range.mpr (by omega))
    simpa only [show d-121+121=d by omega] using h
  by_cases stop : d≤140
  · have h := List.all_eq_true.mp costa20_130 (d-131) (List.mem_range.mpr (by omega))
    simpa only [show d-131+131=d by omega] using h
  by_cases stop : d≤150
  · have h := List.all_eq_true.mp costa20_140 (d-141) (List.mem_range.mpr (by omega))
    simpa only [show d-141+141=d by omega] using h
  by_cases stop : d≤160
  · have h := List.all_eq_true.mp costa20_150 (d-151) (List.mem_range.mpr (by omega))
    simpa only [show d-151+151=d by omega] using h
  by_cases stop : d≤170
  · have h := List.all_eq_true.mp costa20_160 (d-161) (List.mem_range.mpr (by omega))
    simpa only [show d-161+161=d by omega] using h
  by_cases stop : d≤180
  · have h := List.all_eq_true.mp costa20_170 (d-171) (List.mem_range.mpr (by omega))
    simpa only [show d-171+171=d by omega] using h
  have h := List.all_eq_true.mp costa20_180 (d-181) (List.mem_range.mpr (by omega))
  simpa only [show d-181+181=d by omega] using h
private theorem riska20 (i : ℕ) (hi : i<22) : (2:ℚ)^(ForsRisk.coord ba20 i 3) < ForsRisk.risk 1048576 (ForsRisk.coord ba20 i 0) (ForsRisk.coord ba20 i 1) (ForsRisk.coord ba20 i 2)*2^128 := by
  interval_cases i
  · apply ForsRisk.at_list 20 14 79 7 22 [94,95,96,97,98,99,100,101,102,103,104] <;> decide +kernel
  · apply ForsRisk.at_list 20 39 5 20 22 [1] <;> decide +kernel
  · apply ForsRisk.at_list 20 36 57 2 22 [2,3] <;> decide +kernel
  · apply ForsRisk.at_list 20 14 16 13 22 [76,77,78] <;> decide +kernel
  · apply ForsRisk.at_list 20 39 13 7 22 [1] <;> decide +kernel
  · apply ForsRisk.at_list 20 26 26 5 22 [3,4,5] <;> decide +kernel
  · apply ForsRisk.at_list 20 16 10 16 22 [19,20,21,22,23,24,25,26,27] <;> decide +kernel
  · apply ForsRisk.at_list 20 28 10 11 22 [1,2,3] <;> decide +kernel
  · apply ForsRisk.at_list 20 20 19 8 22 [7,8,9,10] <;> decide +kernel
  · apply ForsRisk.at_list 20 30 7 16 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 20 14 9 19 22 [70,71,72,73] <;> decide +kernel
  · apply ForsRisk.at_list 20 22 81 3 22 [9] <;> decide +kernel
  · apply ForsRisk.at_list 20 28 12 9 22 [2] <;> decide +kernel
  · apply ForsRisk.at_list 20 30 15 7 22 [2] <;> decide +kernel
  · apply ForsRisk.at_list 20 36 6 18 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 20 28 8 14 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 20 12 11 18 22 [265] <;> decide +kernel
  · apply ForsRisk.at_list 20 18 11 13 22 [10] <;> decide +kernel
  · apply ForsRisk.at_list 20 18 7 20 22 [7,8,9] <;> decide +kernel
  · apply ForsRisk.at_list 20 12 18 14 22 [271,272] <;> decide +kernel
  · apply ForsRisk.at_list 20 23 10 12 22 [3] <;> decide +kernel
  · apply ForsRisk.at_list 20 39 14 7 18 [1,2] <;> decide +kernel
theorem lowera20 (d u k a z w l s : ℕ) (hd : 0<d) (hu : 0<u) (hk : 2≤k) (ha : 0<a)
    (hz : a≤z) (hl : 0<l) (hw : 0<w) (cap : 2^128<w^(l+1)) (live : 0<Fintype.card (PorsRadix.layer w l s))
    (one : false=true → d=1) (ve : verify d u k a w l s≤450) (sg : sign d u k a z w l s≤10000000)
    (sec : ForsRisk.risk 1048576 (d*u) k a*2^128≤(2:ℚ)^z) : 2936≤size d (d*u) k a l := by
  by_contra! cheap
  obtain ⟨i,hi,hh,hk',ha',hz'⟩ := useCost (by decide) parta20 costa20 d u k a z w l s hd hu hk ha hz hl hw cap live one ve sg cheap
  exact (not_lt_of_ge sec) (ForsRisk.spread riska20 ⟨i,hi,hh,hk',ha',hz'⟩)

def bs16 : ℕ := 651664263048260292256173461635328297954025647440916656643607024209364899954359502815402305037450573923231586154652735244019056756947856673641928254899937270605912549519
def negs16 : ℕ := 215071141170316679544482519052929425863988124963911730730272402241378835099570755116584062928144741963126415910917681778695864268407642971745700020755036234467193810129603424672935554039249996160701933292257354128125056304450698930468994171137
private theorem parts16 : partition bs16 20 negs16 29 20 ⟨1,2,1,1⟩=true := by decide +kernel
private theorem costs16 (d : ℕ) (hd : 0<d) (hh : d≤2948/16) (single : true=true → d=1) : checkD 2948 negs16 29 d=true := by
  obtain rfl := single rfl
  decide +kernel
private theorem risks16 (i : ℕ) (hi : i<20) : (2:ℚ)^(ForsRisk.coord bs16 i 3) < ForsRisk.risk 65536 (ForsRisk.coord bs16 i 0) (ForsRisk.coord bs16 i 1) (ForsRisk.coord bs16 i 2)*2^128 := by
  interval_cases i
  · apply ForsRisk.at_list 16 15 81 4 22 [16,17,18] <;> decide +kernel
  · apply ForsRisk.at_list 16 15 7 19 22 [5] <;> decide +kernel
  · apply ForsRisk.at_list 16 15 26 7 22 [10,11,12,13,14,15] <;> decide +kernel
  · apply ForsRisk.at_list 16 15 15 10 22 [6,7,8,9,10,11,12] <;> decide +kernel
  · apply ForsRisk.at_list 16 15 10 14 21 [5,6,7,8,9,10] <;> decide +kernel
  · apply ForsRisk.at_list 16 12 13 13 22 [24,25,26] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 19 9 22 [11,12,13,14,15,16] <;> decide +kernel
  · apply ForsRisk.at_list 16 12 10 16 22 [19,20,21,22,23,24,25,26,27] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 14 11 22 [11,12,13] <;> decide +kernel
  · apply ForsRisk.at_list 16 13 8 18 22 [13] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 9 16 21 [7,8,9,10,11] <;> decide +kernel
  · apply ForsRisk.at_list 16 10 11 16 22 [73] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 7 20 22 [7,8,9] <;> decide +kernel
  · apply ForsRisk.at_list 16 8 27 12 22 [270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287] <;> decide +kernel
  · apply ForsRisk.at_list 16 11 9 18 22 [38,39] <;> decide +kernel
  · apply ForsRisk.at_list 16 13 12 13 22 [15,16] <;> decide +kernel
  · apply ForsRisk.at_list 16 12 9 17 22 [22] <;> decide +kernel
  · apply ForsRisk.at_list 16 13 10 15 22 [14,15] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 8 18 20 [7,8,9,10,11] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 11 13 22 [10] <;> decide +kernel
theorem lowers16 (d u k a z w l s : ℕ) (hd : 0<d) (hu : 0<u) (hk : 2≤k) (ha : 0<a)
    (hz : a≤z) (hl : 0<l) (hw : 0<w) (cap : 2^128<w^(l+1)) (live : 0<Fintype.card (PorsRadix.layer w l s))
    (one : true=true → d=1) (ve : verify d u k a w l s≤450) (sg : sign d u k a z w l s≤10000000)
    (sec : ForsRisk.risk 65536 (d*u) k a*2^128≤(2:ℚ)^z) : 2948≤size d (d*u) k a l := by
  by_contra! cheap
  obtain ⟨i,hi,hh,hk',ha',hz'⟩ := useCost (by decide) parts16 costs16 d u k a z w l s hd hu hk ha hz hl hw cap live one ve sg cheap
  exact (not_lt_of_ge sec) (ForsRisk.spread risks16 ⟨i,hi,hh,hk',ha',hz'⟩)

def bs20 : ℕ := 9050076682564126309714382342337654339610637548475666136763273467600642615676364657866959817438049223080315951591317352229859165994135139941161803805711
def negs20 : ℕ := 11118917394128442186017954267427621223199460275707071248135037134273117758263993691553678302869629745232764052673094295798341402689437203573115593410664023300839457586008974710835809561931419591741708593472742325502209
private theorem parts20 : partition bs20 18 negs20 26 18 ⟨1,2,1,1⟩=true := by decide +kernel
private theorem costs20 (d : ℕ) (hd : 0<d) (hh : d≤3732/16) (single : true=true → d=1) : checkD 3732 negs20 26 d=true := by
  obtain rfl := single rfl
  decide +kernel
private theorem risks20 (i : ℕ) (hi : i<18) : (2:ℚ)^(ForsRisk.coord bs20 i 3) < ForsRisk.risk 1048576 (ForsRisk.coord bs20 i 0) (ForsRisk.coord bs20 i 1) (ForsRisk.coord bs20 i 2)*2^128 := by
  interval_cases i
  · apply ForsRisk.at_list 20 15 104 5 22 [58] <;> decide +kernel
  · apply ForsRisk.at_list 20 15 29 9 22 [50,51,52,53] <;> decide +kernel
  · apply ForsRisk.at_list 20 15 8 20 22 [36,37,38,39,40] <;> decide +kernel
  · apply ForsRisk.at_list 20 14 19 12 22 [71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88] <;> decide +kernel
  · apply ForsRisk.at_list 20 13 14 15 22 [138,139,140,141,142] <;> decide +kernel
  · apply ForsRisk.at_list 20 12 11 18 22 [265] <;> decide +kernel
  · apply ForsRisk.at_list 20 15 13 14 22 [36,37,38,39,40,41,42,43,44,45,46,47,48] <;> decide +kernel
  · apply ForsRisk.at_list 20 15 10 17 21 [33,34,35,36,37,38,39,40,41,42,43,44,45,46] <;> decide +kernel
  · apply ForsRisk.at_list 20 14 16 13 22 [76,77,78] <;> decide +kernel
  · apply ForsRisk.at_list 20 15 16 12 22 [44] <;> decide +kernel
  · apply ForsRisk.at_list 20 12 12 17 22 [266] <;> decide +kernel
  · apply ForsRisk.at_list 20 14 11 16 22 [73] <;> decide +kernel
  · apply ForsRisk.at_list 20 12 35 11 22 [268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300] <;> decide +kernel
  · apply ForsRisk.at_list 20 12 14 16 22 [265,266,267,268,269,270,271,272] <;> decide +kernel
  · apply ForsRisk.at_list 20 13 9 20 22 [133,134,135,136,137,138] <;> decide +kernel
  · apply ForsRisk.at_list 20 13 11 17 22 [137] <;> decide +kernel
  · apply ForsRisk.at_list 20 13 12 16 22 [138] <;> decide +kernel
  · apply ForsRisk.at_list 20 14 12 15 22 [74] <;> decide +kernel
theorem lowers20 (d u k a z w l s : ℕ) (hd : 0<d) (hu : 0<u) (hk : 2≤k) (ha : 0<a)
    (hz : a≤z) (hl : 0<l) (hw : 0<w) (cap : 2^128<w^(l+1)) (live : 0<Fintype.card (PorsRadix.layer w l s))
    (one : true=true → d=1) (ve : verify d u k a w l s≤450) (sg : sign d u k a z w l s≤10000000)
    (sec : ForsRisk.risk 1048576 (d*u) k a*2^128≤(2:ℚ)^z) : 3732≤size d (d*u) k a l := by
  by_contra! cheap
  obtain ⟨i,hi,hh,hk',ha',hz'⟩ := useCost (by decide) parts20 costs20 d u k a z w l s hd hu hk ha hz hl hw cap live one ve sg cheap
  exact (not_lt_of_ge sec) (ForsRisk.spread risks20 ⟨i,hi,hh,hk',ha',hz'⟩)
end FloorFors
end
end FS

section
open Finset
open PorsOctopus PorsCdf PorsCapacity PorsBaseAux PorsModel

set_option maxRecDepth 10000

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


-- The construction uses the mathematically floored word length. In particular, the
-- strict inequality in Fits records that all four concrete encodings are shorter
-- than 128 bits, independently of the study's occupancy threshold.
open PorsOctopus PorsCdf PorsCapacity PorsBaseAux PorsModel PorsRadix
open SingleUpper

namespace FloorUpper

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

/-- Constructive witnesses for the study's floor interpretation, with exact reported
    costs and the clipped occupancy inequality. No claim about deployable encodings
    or a cryptographic security reduction follows from this arithmetic predicate. -/
structure Fits (p d u k a w l s m B S V : ℕ) : Prop where
  layerCount : 0<d
  layerHeight : 0<u
  fewTimeCount : 0<k
  fewTimeHeight : 0<a
  radix : 2≤w
  length : 0<l
  short : w^l<2^128
  nextCovers : 2^128<w^(l+1)
  nonempty : 0<Fintype.card (layer w l s)
  cutoff : choice (tree k a) d u k a w l s m
  accepted : accepts (tree k a) d u k a w l s m
  signerExact : signer d u k a w l s (cost (tree k a) k a m)=S
  signerBudget : S≤10000000
  verifierExact : verifier d u k m w l s=V
  verifierBudget : V≤450
  risk : PorsOrder.expectation p (d*u) k a≤1/(2:ℚ)^128
  sizeExact : bytes d u k m l=B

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

private def g9_13 : Shape := Shape.fork (Shape.fork (Shape.fork (full 14) (full 13)) (full 14)) (full 15)
private def window_g9_13 : ℕ := 0xc1364c200000000000000000000

private theorem raw_g9_13 :
    let b : ℕ := 2^164
    let x := b^154
    let z := pack b x (x^(9+1)) g9_13 / x^9
    (z % b^(82+1) % (b-1), z / b^(82+1) % b^(83-82)) =
      (303488524140323976175996603736064,window_g9_13) := by
  dsimp only
  simp only [g9_13,pack,pack_full]
  decide +kernel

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


theorem two16 : Fits 16 2 12 9 13 24 27 466 83 2760 9675993 431 := by
  have word : Fintype.card (layer 24 27 466)=10585940519724345791184907661598 :=
    (GasWitness.wordValue 24 27 466 (by decide)).trans (by
      rw [geometric _ _ (by decide)]
      decide +kernel)
  have acceptsM : accepts (tree 9 13) 2 12 9 13 24 27 466 83 := by
    apply (accepts_eq _ _ _ _ _ _ _ _ _ _ word c_9_13_83).mpr
    simp only [trialPasses]; decide +kernel
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by rw [word]; decide,?_,acceptsM,?_,by decide,by decide,by decide,?_,by decide⟩
  · apply first_acceptance 2 12 9 13 24 27 466 83 (by decide) (by decide)
      (by change 0<count (tree 9 13) 9 82; rw [c_9_13_82]; decide) acceptsM
    apply Or.inr
    apply mt (accepts_eq _ _ _ _ _ _ _ _ _ _ word c_9_13_82).mp
    simp only [trialPasses]; decide +kernel
  · rw [signer_value 2 12 9 13 24 27 466 83 _ _ word c_9_13_83]
    decide +kernel
  · simpa only [PorsOrder.expectation,show (2:ℕ)^16=65536 by decide,
      show 2*12=24 by decide] using ExactNine.safe


private def g8_16 : Shape := full 19
private def window_g8_16 : ℕ := 0x1f630600000000000000000000000000000000000469eb6000000000000000000000000000000000009df0fa000000000000000000000000000000000015ec514000000000000000000000000000000000030691880000000000000000000000

private theorem raw_g8_16 :
    let b : ℕ := 2^162
    let x := b^153
    let z := pack b x (x^(8+1)) g8_16 / x^8
    (z % b^(90+1) % (b-1), z / b^(90+1) % b^(95-90)) =
      (18793937082733727352415553788510208,window_g8_16) := by
  dsimp only
  simp only [g8_16,pack_full]
  decide +kernel

private theorem counts_g8_16 (m : ℕ) (lower : 90≤m) (upper : m≤95) :
    count (tree 8 16) 8 m =
      (18793937082733727352415553788510208 + window_g8_16 % (2^162)^(m-90)) % (2^162-1) := by
  have shape : tree 8 16 = g8_16 := rfl
  rw [shape,←correct g8_16 8 m 153 (2^162) (by simp [g8_16,full_height])
    (by omega) (by decide +kernel),readCount,
    SingleCdf.project _ _ 90 95 m (by decide +kernel) lower upper]
  have vals := Prod.mk.inj raw_g8_16
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^162)^(m-90)) % (2^162-1)) vals.1 vals.2

private theorem c_8_16_90 : count (tree 8 16) 8 90=18793937082733727352415553788510208 :=
  (counts_g8_16 90 (by decide) (by decide)).trans (by decide +kernel)

private theorem c_8_16_94 : count (tree 8 16) 8 94=205886724379025568941566210703556608 :=
  (counts_g8_16 94 (by decide) (by decide)).trans (by decide +kernel)

private theorem c_8_16_95 : count (tree 8 16) 8 95=368856360913341826384007936050397184 :=
  (counts_g8_16 95 (by decide) (by decide)).trans (by decide +kernel)


theorem two20 : Fits 20 2 12 8 16 24 27 463 95 2936 9981219 448 := by
  have word : Fintype.card (layer 24 27 463)=15922859109149379606177206731248 :=
    (GasWitness.wordValue 24 27 463 (by decide)).trans (by
      rw [geometric _ _ (by decide)]
      decide +kernel)
  have acceptsM : accepts (tree 8 16) 2 12 8 16 24 27 463 95 := by
    apply (accepts_eq _ _ _ _ _ _ _ _ _ _ word c_8_16_95).mpr
    simp only [trialPasses]; decide +kernel
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by rw [word]; decide,?_,acceptsM,?_,by decide,by decide,by decide,?_,by decide⟩
  · apply first_acceptance 2 12 8 16 24 27 463 95 (by decide) (by decide)
      (by change 0<count (tree 8 16) 8 90; rw [c_8_16_90]; decide) acceptsM
    apply Or.inr
    apply mt (accepts_eq _ _ _ _ _ _ _ _ _ _ word c_8_16_94).mp
    simp only [trialPasses]; decide +kernel
  · rw [signer_value 2 12 8 16 24 27 463 95 _ _ word c_8_16_95]
    decide +kernel
  · apply (GasMoment.pors_upper (2^20) 24 8 16).trans
    simp only [GasMoment.moment,Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel


private def g10_16 : Shape := Shape.fork (Shape.fork (full 18) (full 17)) (full 18)
private def window_g10_16 : ℕ := 0x133e91748000000000000000000000000000000000000000000000b3d931f0000000000000000000000000000000

private theorem raw_g10_16 :
    let b : ℕ := 2^212
    let x := b^201
    let z := pack b x (x^(10+1)) g10_16 / x^10
    (z % b^(122+1) % (b-1), z / b^(122+1) % b^(124-122)) =
      (5453124361475206400421020086208498295556210688,window_g10_16) := by
  dsimp only
  simp only [g10_16,pack,pack_full]
  decide +kernel

private theorem counts_g10_16 (m : ℕ) (lower : 122≤m) (upper : m≤124) :
    count (tree 10 16) 10 m =
      (5453124361475206400421020086208498295556210688 + window_g10_16 % (2^212)^(m-122)) % (2^212-1) := by
  have shape : tree 10 16 = g10_16 := rfl
  rw [shape,←correct g10_16 10 m 201 (2^212) (by simp [g10_16,height,full_height])
    (by omega) (by decide +kernel),readCount,
    SingleCdf.project _ _ 122 124 m (by decide +kernel) lower upper]
  have vals := Prod.mk.inj raw_g10_16
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^212)^(m-122)) % (2^212-1)) vals.1 vals.2

private theorem c_10_16_122 : count (tree 10 16) 10 122=5453124361475206400421020086208498295556210688 :=
  (counts_g10_16 122 (by decide) (by decide)).trans (by decide +kernel)

private theorem c_10_16_123 : count (tree 10 16) 10 123=9463878110910078030642750245474063216734568448 :=
  (counts_g10_16 123 (by decide) (by decide)).trans (by decide +kernel)

private theorem c_10_16_124 : count (tree 10 16) 10 124=16330511971679934350661481630451279580201156608 :=
  (counts_g10_16 124 (by decide) (by decide)).trans (by decide +kernel)


theorem one16 : Fits 16 1 14 10 16 13 34 281 124 2948 9765487 278 := by
  have word : Fintype.card (layer 13 34 281)=2360825744726287965498719308475592 :=
    (GasWitness.wordValue 13 34 281 (by decide)).trans (by
      rw [geometric _ _ (by decide)]
      decide +kernel)
  have acceptsM : accepts (tree 10 16) 1 14 10 16 13 34 281 124 := by
    apply (accepts_eq _ _ _ _ _ _ _ _ _ _ word c_10_16_124).mpr
    simp only [trialPasses]; decide +kernel
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by rw [word]; decide,?_,acceptsM,?_,by decide,by decide,by decide,?_,by decide⟩
  · apply first_acceptance 1 14 10 16 13 34 281 124 (by decide) (by decide)
      (by change 0<count (tree 10 16) 10 122; rw [c_10_16_122]; decide) acceptsM
    apply Or.inr
    apply mt (accepts_eq _ _ _ _ _ _ _ _ _ _ word c_10_16_123).mp
    simp only [trialPasses]; decide +kernel
  · rw [signer_value 1 14 10 16 13 34 281 124 _ _ word c_10_16_124]
    decide +kernel
  · apply (GasMoment.pors_upper (2^16) 14 10 16).trans
    simp only [GasMoment.moment,Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel


private def g13_16 : Shape := Shape.fork (full 19) (Shape.fork (Shape.fork (full 17) (full 16)) (full 17))
private def window_g13_16 : ℕ := 0x0

private theorem raw_g13_16 :
    let b : ℕ := 2^275
    let x := b^261
    let z := pack b x (x^(13+1)) g13_16 / x^13
    (z % b^(170+1) % (b-1), z / b^(170+1) % b^(170-170)) =
      (420047432302720056733799010927963599788386183274467648954499072,window_g13_16) := by
  dsimp only
  simp only [g13_16,pack,pack_full]
  decide +kernel

private theorem counts_g13_16 (m : ℕ) (lower : 170≤m) (upper : m≤170) :
    count (tree 13 16) 13 m =
      (420047432302720056733799010927963599788386183274467648954499072 + window_g13_16 % (2^275)^(m-170)) % (2^275-1) := by
  have shape : tree 13 16 = g13_16 := rfl
  rw [shape,←correct g13_16 13 m 261 (2^275) (by simp [g13_16,height,full_height])
    (by omega) (by decide +kernel),readCount,
    SingleCdf.project _ _ 170 170 m (by decide +kernel) lower upper]
  have vals := Prod.mk.inj raw_g13_16
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^275)^(m-170)) % (2^275-1)) vals.1 vals.2

private theorem c_13_16_170 : count (tree 13 16) 13 170=420047432302720056733799010927963599788386183274467648954499072 :=
  (counts_g13_16 170 (by decide) (by decide)).trans (by decide +kernel)


theorem one20 : Fits 20 1 14 13 16 13 34 285 170 3732 9990057 323 := by
  have word : Fintype.card (layer 13 34 285)=1162018684301054602094797780764072 :=
    (GasWitness.wordValue 13 34 285 (by decide)).trans (by
      rw [geometric _ _ (by decide)]
      decide +kernel)
  have acceptsM : accepts (tree 13 16) 1 14 13 16 13 34 285 170 := by
    apply (accepts_eq _ _ _ _ _ _ _ _ _ _ word c_13_16_170).mpr
    simp only [trialPasses]; decide +kernel
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by rw [word]; decide,?_,acceptsM,?_,by decide,by decide,by decide,?_,by decide⟩
  · apply first_acceptance 1 14 13 16 13 34 285 170 (by decide) (by decide)
      (by change 0<count (tree 13 16) 13 170; rw [c_13_16_170]; decide) acceptsM
    exact Or.inl (by decide)
  · rw [signer_value 1 14 13 16 13 34 285 170 _ _ word c_13_16_170]
    decide +kernel
  · apply (GasMoment.pors_upper (2^20) 14 13 16).trans
    simp only [GasMoment.moment,Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel


theorem twoLayer :
    Fits 16 2 12 9 13 24 27 466 83 2760 9675993 431 ∧
      Fits 20 2 12 8 16 24 27 463 95 2936 9981219 448 :=
  ⟨two16,two20⟩

theorem oneLayer :
    Fits 16 1 14 10 16 13 34 281 124 2948 9765487 278 ∧
      Fits 20 1 14 13 16 13 34 285 170 3732 9990057 323 :=
  ⟨one16,one20⟩

end FloorUpper

#print axioms FloorUpper.twoLayer
#print axioms FloorUpper.oneLayer

end

namespace FloorSizes

def target (single : Bool) (p : ℕ) :=
  if single then (if p=16 then 2948 else 3732) else (if p=16 then 2760 else 2936)

def pors (single : Bool) (p b : ℕ) : Prop :=
  ∃ d u k a w l s m : ℕ, (single=true → d=1) ∧ 0<d ∧ 0<u ∧ 0<k ∧ 0<a ∧ 2≤w ∧ 0<l ∧
    w^l≤2^128 ∧ 2^128<w^(l+1) ∧ 0<Fintype.card (PorsRadix.layer w l s) ∧
    PorsModel.choice (PorsModel.tree k a) d u k a w l s m ∧
    PorsRadix.signer d u k a w l s (PorsModel.cost (PorsModel.tree k a) k a m)≤10000000 ∧
    PorsRadix.verifier d u k m w l s≤450 ∧
    PorsOrder.expectation p (d*u) k a≤1/(2:ℚ)^128 ∧ PorsRadix.bytes d u k m l=b

def fors (single : Bool) (p b : ℕ) : Prop :=
  ∃ d u k a z w l s : ℕ, (single=true → d=1) ∧ 0<d ∧ 0<u ∧ 0<k ∧ 0<a ∧ a≤z ∧ 2≤w ∧
    0<l ∧ w^l≤2^128 ∧ 2^128<w^(l+1) ∧ 0<Fintype.card (FS.PorsRadix.layer w l s) ∧
    FS.FloorFors.sign d u k a z w l s≤10000000 ∧ FS.FloorFors.verify d u k a w l s≤450 ∧
    FS.ForsRisk.risk (2^p) (d*u) k a*2^128≤(2:ℚ)^z ∧ FS.FloorFors.size d (d*u) k a l=b

private theorem feasible {p d u k a w l s m b sg ve : ℕ} {single : Bool}
    (one : single=true → d=1) (x : FloorUpper.Fits p d u k a w l s m b sg ve) : pors single p b :=
  ⟨d,u,k,a,w,l,s,m,one,x.layerCount,x.layerHeight,x.fewTimeCount,x.fewTimeHeight,x.radix,x.length,
   x.short.le,x.nextCovers,x.nonempty,x.cutoff,x.signerExact.le.trans x.signerBudget,
   x.verifierExact.le.trans x.verifierBudget,x.risk,x.sizeExact⟩

private theorem total (q : ℕ) (prob : ℚ) :
    FS.PorsMonotone.average q prob (fun _ ↦ 1)=1 := by
  induction q with
  | zero => simp [FS.PorsMonotone.average,FS.PorsMonotone.mass]
  | succ q ih => rw [FS.PorsMonotone.avg_step,ih]; ring

/-- Exact, attained size in the mathematical integer extension of the Sage floor-length rule.
    The Boolean restricts the layer count to exactly one when true. -/
theorem minima (single : Bool) (p : ℕ) (budget : p=16 ∨ p=20) :
    IsLeast {b : ℕ | pors single p b ∨ fors single p b} (target single p) := by
  constructor
  · apply Or.inl
    cases single <;> rcases budget with rfl|rfl
    · exact feasible (by simp) FloorUpper.twoLayer.1
    · exact feasible (by simp) FloorUpper.twoLayer.2
    · exact feasible (by simp) FloorUpper.oneLayer.1
    · exact feasible (by simp) FloorUpper.oneLayer.2
  · intro b good
    rcases good with hp|hf
    · obtain ⟨d,u,k,a,w,l,s,m,one,hd,hu,hk,ha,hw,hl,short,cap,live,ch,sg,ve,risk,rfl⟩ := hp
      cases single
      · rcases budget with rfl|rfl
        · exact HeadProof.lower false d u k a w l s m hd hu hk ha hw hl cap live ch sg ve risk
        · exact HeadProof.lower true d u k a w l s m hd hu hk ha hw hl cap live ch sg ve risk
      · obtain rfl := one rfl
        rcases budget with rfl|rfl
        · exact SingleProof.lower false 1 u k a w l s m hd rfl hu hk ha hw hl cap live ch sg ve risk
        · exact SingleProof.lower true 1 u k a w l s m hd rfl hu hk ha hw hl cap live ch sg ve risk
    · obtain ⟨d,u,k,a,z,w,l,s,one,hd,hu,hk,ha,hz,hw,hl,short,cap,live,sg,ve,risk,rfl⟩ := hf
      by_cases two : 2≤k
      · cases single <;> rcases budget with rfl|rfl
        · exact FS.FloorFors.lowera16 d u k a z w l s hd hu two ha hz hl (by omega) cap live one ve sg risk
        · exact FS.FloorFors.lowera20 d u k a z w l s hd hu two ha hz hl (by omega) cap live one ve sg risk
        · exact FS.FloorFors.lowers16 d u k a z w l s hd hu two ha hz hl (by omega) cap live one ve sg risk
        · exact FS.FloorFors.lowers20 d u k a z w l s hd hu two ha hz hl (by omega) cap live one ve sg risk
      · have eq : k=1 := by omega
        subst k
        have oneRisk : FS.ForsRisk.risk (2^p) (d*u) 1 a=1 := by
          unfold FS.ForsRisk.risk
          simp only [Nat.sub_self,pow_zero]
          exact total ..
        rw [oneRisk,one_mul] at risk
        have bound : 2^z≤10000000 := by unfold FS.FloorFors.sign at sg; omega
        have lifted : (2:ℚ)^z≤10000000 := by exact_mod_cast bound
        have impossible : ¬(2:ℚ)^128≤10000000 := by norm_num
        exact False.elim (impossible (risk.trans lifted))

end FloorSizes
