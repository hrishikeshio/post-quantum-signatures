import StockJoint

namespace StockKOne

open Finset ForsSide.PorsMonotone ForsSide.FS

theorem firstQuery (q h a : ℕ) (hq : 0<q) :
    1/(2:ℚ)^(h+a) ≤ StockFors.risk q h 1 a := by
  let p : ℚ := 1/2^h
  let z : ℚ := 1/2^a
  let f : ℕ → ℚ := fun r ↦ 1-(1-z)^r
  have small (n : ℕ) : 1/(2:ℚ)^n ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact one_le_pow₀ (by norm_num)
  have hp : 0≤p := by dsimp [p]; positivity
  have hp' : p≤1 := small h
  have hz : 0≤z := by dsimp [z]; positivity
  have hz' : z≤1 := small a
  have step (r : ℕ) : f r ≤ f (r+1) := by
    dsimp [f]
    rw [pow_succ]
    have mul := mul_le_mul_of_nonneg_left (show 1-z≤1 by linarith)
      (pow_nonneg (sub_nonneg.mpr hz') r)
    linarith
  have avgStep (n : ℕ) : average n p f ≤ average (n+1) p f := by
    rw [avg_step]
    have ordered := pointwise hp hp' n step
    nlinarith [mul_le_mul_of_nonneg_left ordered hp]
  have grow : Monotone (fun n ↦ average n p f) := monotone_nat_of_le_succ avgStep
  have first : average 1 p f=p*z := by
    simp [average, mass, f, Finset.sum_range_succ]
  calc
    _ = p*z := by dsimp [p,z]; rw [pow_add, one_div_mul_one_div]
    _ = average 1 p f := first.symm
    _ ≤ average q p f := grow (by omega)
    _ = StockFors.risk q h 1 a := by simp [StockFors.risk,p,z,f]

private def maxProduct (d u : ℕ) := (10000000/d+1)/2^u-2

private def sliceCheck (d u : ℕ) : Bool :=
  if 106≤d*u ∧ d*u≤253 then
    (List.range ((253-d*u)/d+1)).all fun l ↦
      if 0<l then decide ((maxProduct d u/l)^l<2^128) else true
  else true

private theorem check : (List.range 254).all (fun d ↦ (List.range 24).all (sliceCheck d)) = true := by
  decide +kernel

private theorem cheapNotCovered (d u l w : ℕ) (hd : 0<d) (hl : 0<l)
    (dd : d<254) (uu : u<24) (hlo : 106≤d*u) (hwords : d*u+d*l≤253)
    (work : d*(2^u*(l*w+2)-1)≤10000000) : w^l<2^128 := by
  have outer := List.all_eq_true.mp check d (List.mem_range.mpr dd)
  have inner := List.all_eq_true.mp outer u (List.mem_range.mpr uu)
  have hhi : d*u≤253 := by omega
  simp only [sliceCheck, hlo, hhi, and_self, ite_true] at inner
  have lBound : l≤(253-d*u)/d := (Nat.le_div_iff_mul_le hd).mpr (by
    rw [Nat.mul_comm]
    omega)
  have terminal := List.all_eq_true.mp inner l (List.mem_range.mpr (by omega))
  simp only [hl, ite_true, decide_eq_true_eq] at terminal
  have workDiv : 2^u*(l*w+2)-1≤10000000/d := (Nat.le_div_iff_mul_le hd).mpr
    (by simpa only [Nat.mul_comm] using work)
  have widened : 2^u*(l*w+2)≤10000000/d+1 := by omega
  have lw : l*w+2 ≤ (10000000/d+1)/2^u :=
    (Nat.le_div_iff_mul_le (by positivity : 0<(2:ℕ)^u)).mpr
      (by simpa only [Nat.mul_comm] using widened)
  have wBound : w≤maxProduct d u/l := (Nat.le_div_iff_mul_le hl).mpr (by
    unfold maxProduct
    rw [Nat.mul_comm]
    omega)
  exact (Nat.pow_le_pow_left wBound _).trans_lt terminal

/-- A stock k=1 profile cannot fit even the relaxed signer and byte budgets. -/
theorem notCheap (q d u a w l s : ℕ) (hq : 0<q) (hd : 0<d) (hl : 0<l)
    (cap : 2^128≤w^l) (safe : StockFors.risk q (d*u) 1 a≤1/(2:ℚ)^128)
    (sg : sign d u 1 a a w l s≤10000000) : 4084<size d (d*u) 1 a l := by
  by_contra! cheap
  have necessary := (firstQuery q (d*u) a hq).trans safe
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul] at necessary
  have h128 : 128≤d*u+a := by
    by_contra! smaller
    exact (not_lt_of_ge necessary) (pow_lt_pow_right₀ (by norm_num : (1:ℚ)<2) smaller)
  have heightWords : d*u+d*l≤253 := by
    simp only [size,nodes,Nat.sub_self,zero_mul,zero_add] at cheap
    omega
  have da : d≤d*l := Nat.le_mul_of_pos_right _ hl
  have dBound : d<254 := by omega
  have signA : 2^a≤5000000 := by unfold sign at sg; omega
  have ha : a≤22 := by
    by_contra! bad
    have impossible := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 23≤a by omega)).trans signA
    norm_num at impossible
  have base : d*(2^u*(l*w+2)-1)≤10000000 := by
    unfold sign at sg
    have rel := Nat.mul_le_mul_left d (Nat.le_add_right (2^u*(l*w+2)-1) (ForsSide.PorsRadix.attempts w l s))
    omega
  have upperU : 2^u≤10000001 := by
    have bounded := (Nat.le_mul_of_pos_left (2^u*(l*w+2)-1) hd).trans base
    have has : 2^u≤2^u*(l*w+2) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have uBound : u<24 := by
    by_contra! bad
    have impossible := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bad).trans upperU
    norm_num at impossible
  exact (not_lt_of_ge cap) (cheapNotCovered d u l w hd hl dBound uBound (by omega) heightWords base)

end StockKOne

#print axioms StockKOne.notCheap
