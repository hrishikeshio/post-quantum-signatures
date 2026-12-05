import GasOnlyMinima

namespace SplitShape
open Finset PorsRadix

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- One independently parameterized WOTS+C layer. -/
structure Layer where
  u : ℕ
  w : ℕ
  l : ℕ
  s : ℕ

def valid (x : Layer) : Prop :=
  0 < x.u ∧ 2 ≤ x.w ∧ 0 < x.l ∧ 2^128 ≤ x.w^x.l ∧ 0 < Fintype.card (layer x.w x.l x.s)

def deficit (x : Layer) := (x.w-1)*x.l-x.s
noncomputable def work (x : Layer) := 2^x.u*(x.l*x.w+2)-1 + attempts x.w x.l x.s

theorem minHeight (h : ℕ) (safe : PorsOrder.expectation 20 h 8 16 ≤ 1/(2:ℚ)^128) : 23 ≤ h := by
  by_contra! hh
  have hb : 1/(2:ℚ)^128 < PorsOrder.expectation 20 22 8 16 :=
    PorsCutWide.exact_bad 20 22 8 16 4 (by decide +kernel)
  exact (not_lt_of_ge safe) (hb.trans_le (PorsOrder.risk_antitone 20 h 22 8 8 16 16
    (by decide) (by omega) le_rfl le_rfl))

theorem maxHeight (x : Layer) (ok : valid x) (budget : work x ≤ 10000000) : x.u ≤ 21 := by
  obtain ⟨_,hw,hl,_,_⟩ := ok
  have lw : 2 ≤ x.l*x.w := (Nat.mul_le_mul_right x.w (by omega : 1 ≤ x.l)).trans' (by simpa using hw)
  by_contra! big
  have height := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 22 ≤ x.u)
  have t := Nat.mul_le_mul height (by omega : 4 ≤ x.l*x.w+2)
  change 16777216 ≤ _ at t
  unfold work at budget
  omega

theorem minDigits (x : Layer) (ok : valid x) (budget : work x ≤ 10000000)
    (steps : deficit x ≤ 322) : 21 ≤ x.l := by
  obtain ⟨_,_,hl,cap,live⟩ := ok
  by_contra! short
  have ha : attempts x.w x.l x.s ≤ 10000000 := by unfold work at budget; omega
  rw [attempts, ← Nat.ceilDiv_eq_add_pred_div] at ha
  have vol : x.w^x.l ≤ 10000000 * Fintype.card (layer x.w x.l x.s) := by
    simpa [Nat.mul_comm] using (ceilDiv_le_iff_le_mul live).mp ha
  have count := layer_bound x.w x.l x.s hl
  change _ ≤ (x.l + deficit x - 1).choose (x.l-1) at count
  have more := Nat.choose_le_choose (x.l-1) (by omega : x.l+deficit x-1 ≤ x.l+322-1)
  have flip := Nat.choose_symm (n := x.l+322-1) (k := 322) (by omega)
  have eqn : x.l+322-1-322 = x.l-1 := by omega
  rw [eqn] at flip
  have top := Nat.choose_le_choose 322 (by omega : x.l+322-1 ≤ 341)
  have c := Nat.choose_symm (n := 341) (k := 322) (by decide)
  change Nat.choose 341 19 = _ at c
  have small : 10000000*Nat.choose 341 19 < 2^128 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  have lim := Nat.mul_le_mul_left 10000000 (count.trans (more.trans (flip.le.trans (top.trans_eq c.symm))))
  omega

/-- Necessary shape of every strict competitor at (q,k,a)=(2^20,8,16).
    The signer budget here even omits the nonnegative few-time cost. -/
theorem twoLayers (d m : ℕ) (x : Fin d → Layer) (pos : 0 < d) (start : 90 ≤ m)
    (each : ∀ i, valid (x i))
    (safe : PorsOrder.expectation 20 (∑ i, (x i).u) 8 16 ≤ 1/(2:ℚ)^128)
    (signer : ∑ i, work (x i) ≤ 10000000)
    (raw : 1+8+m+(∑ i, (x i).u)+2*d+(∑ i, deficit (x i)) ≤ 450)
    (bytes : 32+4*d+16*((∑ i, (x i).u)+8+m+∑ i, (x i).l) < 2984) :
    d=2 ∧ 23 ≤ (∑ i, (x i).u) ∧ (∑ i, (x i).u) ≤ 42 ∧
      32+4*d+16*((∑ i, (x i).u)+8+m+∑ i, (x i).l) ≤ 2968 := by
  have h := minHeight _ safe
  have one (i : Fin d) : work (x i) ≤ 10000000 :=
    (Finset.single_le_sum (f := fun j ↦ work (x j)) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans signer
  have upper : (∑ i, (x i).u) ≤ 21*d := by
    calc
      _ ≤ ∑ _i : Fin d, 21 := Finset.sum_le_sum fun i _ ↦ maxHeight _ (each i) (one i)
      _ = _ := by simp [Nat.mul_comm]
  have depth : d = 2 := by
    by_contra hn
    have three : 3 ≤ d := by omega
    have digits (i : Fin d) : 21 ≤ (x i).l := by
      apply minDigits _ (each i) (one i)
      have b := Finset.single_le_sum (f := fun j ↦ deficit (x j)) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
      omega
    have total : 21*d ≤ ∑ i, (x i).l := by
      calc
        _ = ∑ _i : Fin d, 21 := by simp [Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦ digits i
    omega
  exact ⟨depth,h,by omega,by omega⟩

#print axioms twoLayers
end SplitShape
