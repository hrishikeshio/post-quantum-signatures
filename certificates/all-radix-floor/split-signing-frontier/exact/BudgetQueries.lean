import ExactFrontier

namespace FrontierSet.BudgetQueries

/-- Both caps apply to a profile at the joint minimum signature size. The
    first coordinate is modeled expected signing work, not a worst-case bound. -/
def fits (high : Bool) (signerCap gasCap : ℕ) : Prop :=
  ∃ c : Cost, achievable high c ∧ noWorse c (signerCap, gasCap)

/-- Checking the published rows suffices for arbitrary nonnegative integer
    signer and gas caps. The FORS alternatives are excluded at this size by
    `FrontierSet.exactFrontier`, for either study predicate. -/
theorem fits_iff (high : Bool) (signerCap gasCap : ℕ) :
    fits high signerCap gasCap ↔
      ∃ c ∈ points high, noWorse c (signerCap, gasCap) := by
  constructor
  · rintro ⟨c, live, hc⟩
    obtain ⟨b, listed, hb⟩ := covered high c live
    exact ⟨b, listed, hb.1.trans hc.1, hb.2.trans hc.2⟩
  · rintro ⟨b, listed, hb⟩
    exact ⟨b, attained listed, hb⟩

def fitsInt (high : Bool) (signerCap gasCap : ℤ) : Prop :=
  ∃ c : Cost, achievable high c ∧ (c.1 : ℤ) ≤ signerCap ∧ (c.2 : ℤ) ≤ gasCap

/-- Arbitrary integer inputs, including negative caps. -/
theorem fitsInt_iff (high : Bool) (signerCap gasCap : ℤ) :
    fitsInt high signerCap gasCap ↔
      ∃ c ∈ points high, (c.1 : ℤ) ≤ signerCap ∧ (c.2 : ℤ) ≤ gasCap := by
  constructor
  · rintro ⟨c, live, signer, gas⟩
    obtain ⟨b, listed, hb⟩ := covered high c live
    refine ⟨b, listed, ?_, ?_⟩
    · exact (show (b.1 : ℤ) ≤ c.1 by exact_mod_cast hb.1).trans signer
    · exact (show (b.2 : ℤ) ≤ c.2 by exact_mod_cast hb.2).trans gas
  · rintro ⟨b, listed, signer, gas⟩
    exact ⟨b, attained listed, signer, gas⟩

/-- Gas values attainable at the joint minimum size under a signer budget. -/
def gasValues (high : Bool) (signerCap : ℕ) : Set ℕ :=
  {g | ∃ s ≤ signerCap, achievable high (s, g)}

private theorem least_of_rows {high : Bool} {cap : ℕ} {witness : Cost}
    (listed : witness ∈ points high) (within : witness.1 ≤ cap)
    (checked : (points high).all (fun c ↦ decide (cap < c.1 ∨ witness.2 ≤ c.2)) = true) :
    IsLeast (gasValues high cap) witness.2 := by
  refine ⟨⟨witness.1, within, ?_⟩, ?_⟩
  · have live := attained listed
    cases witness
    exact live
  · rintro g ⟨s, hs, live⟩
    obtain ⟨c, hc, le⟩ := covered high (s,g) live
    rcases of_decide_eq_true (List.all_eq_true.mp checked c hc) with exceeds | enough
    · exact (not_lt_of_ge (le.1.trans hs) exceeds).elim
    · exact enough.trans le.2

theorem q16_9500000 : IsLeast (gasValues false 9500000) 205857 :=
  least_of_rows (witness := (9491481,205857))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem q16_9250000 (gasCap : ℕ) : ¬ fits false 9250000 gasCap := by
  intro live
  obtain ⟨c, listed, le⟩ := (fits_iff false 9250000 gasCap).mp live
  have checked : (points false).all (fun x ↦ decide (9250000 < x.1)) = true := by
    decide +kernel
  exact (not_lt_of_ge le.1) (of_decide_eq_true (List.all_eq_true.mp checked c listed))

theorem q20_9500000 : IsLeast (gasValues true 9500000) 211842 :=
  least_of_rows (witness := (9388075,211842))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem q20_9250000 : IsLeast (gasValues true 9250000) 212036 :=
  least_of_rows (witness := (9217353,212036))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem q20_9210000 : IsLeast (gasValues true 9210000) 212231 :=
  least_of_rows (witness := (9204902,212231))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms fits_iff
#print axioms fitsInt_iff
#print axioms q16_9500000
#print axioms q16_9250000
#print axioms q20_9500000
#print axioms q20_9250000
#print axioms q20_9210000

end FrontierSet.BudgetQueries
