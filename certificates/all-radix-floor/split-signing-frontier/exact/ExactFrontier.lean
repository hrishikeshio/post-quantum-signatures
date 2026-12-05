import FrontierSet
import MixedFrontier16
import MixedFrontier20

namespace FrontierSet

theorem covered (high : Bool) (c : Cost) (feasible : achievable high c) :
    ∃ b ∈ points high, noWorse b c := by
  obtain ⟨p, ok, size, rfl⟩ := feasible
  cases high with
  | false =>
    rcases MixedFrontier16.q16Dominated ok size with h | h | h
    · exact ⟨(9937264, 205469), by decide, h⟩
    · exact ⟨(9698479, 205663), by decide, h⟩
    · exact ⟨(9491481, 205857), by decide, h⟩
  | true =>
    rcases MixedFrontier20.q20Dominated ok size with h | h | h | h | h | h
    · exact ⟨(9888063, 211454), by decide, h⟩
    · exact ⟨(9626860, 211648), by decide, h⟩
    · exact ⟨(9388075, 211842), by decide, h⟩
    · exact ⟨(9217353, 212036), by decide, h⟩
    · exact ⟨(9204902, 212231), by decide, h⟩
    · exact ⟨(9204026, 212619), by decide, h⟩

/-- At each joint minimum signature size, FORS+C is excluded under either
    study rule. Exactly the listed PORS+FP cost pairs are Pareto-efficient. -/
theorem exactFrontier (high stock : Bool) :
    IsLeast {b : ℕ | MixedSignature.possible high stock b} (MixedPorsGeometry.cap high) ∧
      (¬ MixedSignature.fors high stock (MixedPorsGeometry.cap high)) ∧
      ∀ c : Cost, efficient high c ↔ c ∈ points high := by
  refine ⟨MixedSignature.results high stock, fun f ↦ (Nat.lt_irrefl _ (MixedSignature.forsStrict f)), ?_⟩
  exact efficient_iff (covered high)

end FrontierSet

#print axioms FrontierSet.exactFrontier
