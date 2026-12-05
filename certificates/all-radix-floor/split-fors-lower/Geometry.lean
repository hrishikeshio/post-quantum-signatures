import WordTable
import Affine
import StockKOne

namespace SplitForsGeometry
open SplitForsAffine ForsSide.PorsRadix

theorem perLayer (x : Limb) (ok : legal x) (limit : x.length≤184)
    (he : deficit x≤450) (hw : work x≤10000000) :
    19≤x.length ∧ x.height≤15 ∧ (weakWord x.length).1≤x.radix ∧ (weakWord x.length).2≤deficit x := by
  have lo := notShort x ok he hw
  obtain ⟨ep,rbound,leaf,small⟩ := wordFacts x.length lo limit
  obtain ⟨_,hl,_,cap,live⟩ := ok
  have radix : (weakWord x.length).1 ≤ x.radix := by
    by_contra! low
    have rr : x.radix ≤ (weakWord x.length).1-1 := by omega
    exact (not_lt_of_ge cap) ((Nat.pow_le_pow_left rr _).trans_lt rbound)
  have height : x.height≤15 := by
    by_contra! big
    have m := Nat.mul_le_mul_left x.length radix
    have costly := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 16≤x.height by omega))
      (show 245≤x.length*x.radix+2 by omega)
    change 16056320 ≤ _ at costly
    unfold work tree at hw
    omega
  refine ⟨lo,height,radix,?_⟩
  by_contra! smaller
  have card := layer_bound x.radix x.length x.target hl
  change Fintype.card (layer x.radix x.length x.target) ≤ (x.length+deficit x-1).choose (x.length-1) at card
  have count := card.trans (Nat.choose_le_choose _ (show x.length+deficit x-1≤x.length+(weakWord x.length).2-2 by omega))
  have tries : attempts x.radix x.length x.target ≤ 10000000 := by unfold work at hw; omega
  have bound := (Nat.pow_le_pow_left radix _).trans ((volume x live).trans (Nat.mul_le_mul tries count))
  exact (not_lt_of_ge bound) small

def weakCost (tilt u l : ℕ) := tree u l (weakWord l).1 + tilt*(weakWord l).2

theorem tilted (tilt : ℕ) (x : Limb) (ok : legal x) (limit : x.length≤184)
    (he : deficit x≤450) (hw : work x≤10000000) :
    weakCost tilt x.height x.length ≤ work x + tilt*deficit x := by
  obtain ⟨_,_,rad,ex⟩ := perLayer x ok limit he hw
  have treeBound : tree x.height x.length (weakWord x.length).1 ≤ tree x.height x.length x.radix := by
    unfold tree
    gcongr
  unfold weakCost work
  exact Nat.add_le_add (treeBound.trans (Nat.le_add_right _ _)) (Nat.mul_le_mul_left _ ex)

def total (f : Limb → ℕ) (xs : List Limb) := (xs.map f).sum
def ceiling (high : Bool) := if high then 2984 else 2792
def nodes (k a : ℕ) := (k-1)*(a+1)
def bytes (xs : List Limb) (k a : ℕ) :=
  32+4*xs.length+16*(nodes k a+total Limb.height xs+total Limb.length xs)
def raw (xs : List Limb) (k a : ℕ) :=
  2+total Limb.height xs+nodes k a+2*xs.length+total deficit xs
def signer (xs : List Limb) (k a z : ℕ) :=
  total work xs+(k-1)*(3*2^a-1)+1+2*2^z

structure Fits (high : Bool) (xs : List Limb) (k a z : ℕ) : Prop where
  nonempty : xs ≠ []
  valid : ∀ x ∈ xs, legal x
  positiveK : 0<k
  positiveA : 0<a
  grinding : a≤z
  byteCap : bytes xs k a ≤ ceiling high
  rawCap : raw xs k a ≤ 450
  signCap : signer xs k a z ≤ 10000000

theorem member_le_total (f : Limb → ℕ) (x : Limb) (xs : List Limb) (mem : x∈xs) : f x≤total f xs := by
  induction xs with
  | nil => simp at mem
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · simp [total]
    · simpa [total] using (ih rest).trans (Nat.le_add_left (total f ys) (f y))

theorem localCaps {high xs k a z} (f : Fits high xs k a z) (x : Limb) (mem : x∈xs) :
    x.length ≤ 184 ∧ deficit x≤450 ∧ work x≤10000000 := by
  have hL := member_le_total Limb.length x xs mem
  have hE := member_le_total deficit x xs mem
  have hW := member_le_total work x xs mem
  have cap : ceiling high ≤ 2984 := by cases high <;> decide
  have b := f.byteCap.trans cap
  have r := f.rawCap
  have s := f.signCap
  unfold bytes at b
  unfold raw at r
  unfold signer at s
  omega

theorem totalsBounds (xs : List Limb) (localBound : ∀ x∈xs, 19≤x.length ∧ 0<x.height ∧ x.height≤15) :
    19*xs.length≤total Limb.length xs ∧ xs.length≤total Limb.height xs ∧
    total Limb.height xs≤15*xs.length := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have one := localBound x (by simp)
    obtain ⟨l,h,u⟩ := ih (fun y hy ↦ localBound y (List.mem_cons_of_mem x hy))
    simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at *
    omega

theorem finiteBounds {high xs k a z} (f : Fits high xs k a z) :
    0<xs.length ∧ xs.length≤(if high then 9 else 8) ∧ a≤22 ∧ z≤22 ∧
    19*xs.length≤total Limb.length xs ∧ xs.length≤total Limb.height xs ∧
    total Limb.height xs≤15*xs.length := by
  obtain ⟨l,h,u⟩ := totalsBounds xs (fun x mem ↦ by
    obtain ⟨len,e,w⟩ := localCaps f x mem
    obtain ⟨least,most,_,_⟩ := perLayer x (f.valid x mem) len e w
    exact ⟨least,(f.valid x mem).1,most⟩)
  have positive := List.length_pos_iff.mpr f.nonempty
  have b := f.byteCap
  unfold bytes at b
  have dBound : xs.length ≤ (if high then 9 else 8) := by
    cases high <;> simp [ceiling] at b ⊢ <;> omega
  have zBound : z≤22 := by
    by_contra! more
    have g := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 23≤z by omega)
    change 8388608 ≤ _ at g
    have s := f.signCap
    unfold signer at s
    omega
  exact ⟨positive,dBound,f.grinding.trans zBound,zBound,l,h,u⟩

theorem oneStock {high xs a z} (q : ℕ) (positive : 0<q) (f : Fits high xs 1 a z) :
    1/(2:ℚ)^128 < StockFors.risk q (total Limb.height xs) 1 a := by
  obtain ⟨_,_,aBound,_,lens,_,heights⟩ := finiteBounds f
  have b := f.byteCap.trans (show ceiling high ≤ 2984 by cases high <;> decide)
  unfold bytes at b
  have short : total Limb.height xs+a<128 := by omega
  have strict := pow_lt_pow_right₀ (by norm_num : (1:ℚ)<2) short
  exact (one_div_lt_one_div_of_lt (by positivity) strict).trans_le (StockKOne.firstQuery _ _ _ positive)

theorem oneEffective {high xs a z} (q : ℕ) (f : Fits high xs 1 a z) :
    (2:ℚ)^z < ForsSide.ForsRisk.risk q (total Limb.height xs) 1 a * 2^128 := by
  have one (n : ℕ) (p : ℚ) : ForsSide.PorsMonotone.average n p (fun _ ↦ 1)=1 := by
    induction n with
    | zero => simp [ForsSide.PorsMonotone.average, ForsSide.PorsMonotone.mass]
    | succ n ih =>
      rw [ForsSide.PorsMonotone.avg_step]
      simp [ih]
  have eq : ForsSide.ForsRisk.risk q (total Limb.height xs) 1 a=1 := by
    simpa only [ForsSide.ForsRisk.risk, Nat.sub_self, pow_zero] using one q (1/(2:ℚ)^(total Limb.height xs))
  obtain ⟨_,_,_,zBound,_,_,_⟩ := finiteBounds f
  rw [eq,one_mul]
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

end SplitForsGeometry

#print axioms SplitForsGeometry.perLayer
#print axioms SplitForsGeometry.oneStock
#print axioms SplitForsGeometry.oneEffective
