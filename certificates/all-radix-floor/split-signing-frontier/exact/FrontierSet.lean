import Frontier
import MixedGasMinima

namespace FrontierSet

open MixedSignature

abbrev Cost := ℕ × ℕ

/-- Expected signing hashes first, calibrated verifier gas second. -/
noncomputable def cost (p : Profile) : Cost :=
  (work p + few p + 2 * trials p p.m, MixedGasTie.calibrated p)

def achievable (high : Bool) (c : Cost) : Prop :=
  ∃ p : Profile, Feasible high p ∧ bytes p = MixedPorsGeometry.cap high ∧ cost p = c

def noWorse (a b : Cost) : Prop := a.1 ≤ b.1 ∧ a.2 ≤ b.2

def efficient (high : Bool) (c : Cost) : Prop :=
  achievable high c ∧ ∀ d, achievable high d → noWorse d c → d = c

def points : Bool → List Cost
  | false => [(9937264, 205469), (9698479, 205663), (9491481, 205857)]
  | true => [(9888063, 211454), (9626860, 211648), (9388075, 211842),
             (9217353, 212036), (9204902, 212231), (9204026, 212619)]

private theorem checkedCost {high p b s v t ops g}
    (checked : MixedFrontier.Checked high p b s v t ops g)
    (size : b = MixedPorsGeometry.cap high) (height : (p.k * 2 ^ p.a - 1).log2 + 1 = t)
    (price : GasOnlyBytes.charge b ops = g) : achievable high (s, g) := by
  refine ⟨p, checked.feasible, checked.byteSize.trans size, Prod.ext checked.signerWork ?_⟩
  change GasOnlyBytes.charge (bytes p) (raw p + p.m + 5 * ((p.k * 2 ^ p.a - 1).log2 + 1) + 26) = g
  rw [height, checked.operations, checked.byteSize, price]

theorem attained {high c} (listed : c ∈ points high) : achievable high c := by
  cases high with
  | false =>
    simp only [points, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl
    · exact checkedCost MixedFrontier.attain16_0 rfl (by decide +kernel) (by decide +kernel)
    · exact checkedCost MixedFrontier.attain16_1 rfl (by decide +kernel) (by decide +kernel)
    · exact checkedCost MixedFrontier.attain16_2 rfl (by decide +kernel) (by decide +kernel)
  | true =>
    simp only [points, List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
    · exact checkedCost MixedFrontier.attain20_0 rfl (by decide +kernel) (by decide +kernel)
    · exact checkedCost MixedFrontier.attain20_1 rfl (by decide +kernel) (by decide +kernel)
    · exact checkedCost MixedFrontier.attain20_2 rfl (by decide +kernel) (by decide +kernel)
    · exact checkedCost MixedFrontier.attain20_3 rfl (by decide +kernel) (by decide +kernel)
    · exact checkedCost MixedFrontier.attain20_4 rfl (by decide +kernel) (by decide +kernel)
    · exact checkedCost MixedFrontier.attain20_5 rfl (by decide +kernel) (by decide +kernel)

private theorem antichain {high a b} (ha : a ∈ points high) (hb : b ∈ points high)
    (le : noWorse a b) : a = b := by
  have checked : (points high).all (fun x ↦ (points high).all (fun y ↦
      decide (y.1 < x.1 ∨ y.2 < x.2 ∨ x = y))) = true := by
    cases high <;> decide
  have both := List.all_eq_true.mp (List.all_eq_true.mp checked a ha) b hb
  rcases of_decide_eq_true both with h | h | eq
  · exact (not_lt_of_ge le.1 h).elim
  · exact (not_lt_of_ge le.2 h).elim
  · exact eq

theorem efficient_iff {high}
    (cover : ∀ c, achievable high c → ∃ b ∈ points high, noWorse b c) (c : Cost) :
    efficient high c ↔ c ∈ points high := by
  constructor
  · rintro ⟨hc, minimal⟩
    obtain ⟨b, listed, le⟩ := cover c hc
    exact minimal b (attained listed) le ▸ listed
  · intro listed
    refine ⟨attained listed, ?_⟩
    intro d hd le
    obtain ⟨b, hb, bd⟩ := cover d hd
    have same := antichain hb listed ⟨bd.1.trans le.1, bd.2.trans le.2⟩
    subst b
    exact Prod.ext (Nat.le_antisymm le.1 bd.1) (Nat.le_antisymm le.2 bd.2)

end FrontierSet
