import MixedAttainment
import MixedFixed
import MixedNonfixed
import SplitForsLower

namespace MixedSignature

open SplitForsAffine (Limb)
open SplitForsGeometry (total)

def fors (high stock : Bool) (b : ℕ) : Prop :=
  ∃ (xs : List Limb) (k a z : ℕ), xs≠[] ∧ (∀ x∈xs, SplitForsAffine.legal x) ∧
    0<k ∧ 0<a ∧ a≤z ∧ SplitForsGeometry.bytes xs k a=b ∧
    SplitForsGeometry.raw xs k a≤450 ∧ SplitForsGeometry.signer xs k a z≤10000000 ∧
    (if stock then StockFors.risk (2^(MixedPorsRisk.power high)) (total Limb.height xs) k a ≤ 1/(2:ℚ)^128
     else ForsSide.ForsRisk.risk (2^(MixedPorsRisk.power high)) (total Limb.height xs) k a*2^128 ≤ (2:ℚ)^z)

def possible (high stock : Bool) (b : ℕ) : Prop :=
  (∃ p : Profile, Feasible high p ∧ bytes p=b) ∨ fors high stock b

theorem forsStrict {high stock b} (f : fors high stock b) : MixedPorsGeometry.cap high < b := by
  by_contra! small
  obtain ⟨xs,k,a,z,ne,each,hk,ha,grind,sz,raw,sign,risk⟩ := f
  have fits : SplitForsGeometry.Fits high xs k a z := ⟨ne,each,hk,ha,grind,sz.le.trans small,raw,sign⟩
  obtain ⟨effective,vanilla⟩ := SplitForsLower.exclusion high xs k a z fits
  cases stock
  · exact (not_le_of_gt effective) risk
  · exact (not_le_of_gt vanilla) risk

theorem porsBound {high p} (f : Feasible high p) : MixedPorsGeometry.cap high ≤ bytes p := by
  by_contra! small
  by_cases target : MixedPorsWindows.fixed high p.k p.a
  · cases high
    · exact (not_lt_of_ge (q16fixed _ f target.1 target.2)) small
    · exact (not_lt_of_ge (q20fixed _ f target.1 target.2)) small
  · exact nonfixed f target small.le

/-- The least achievable size at each query count, under either study FORS
    predicate. All positive layer counts and all independent full-word parameters
    are available to both signature families. -/
theorem results (high stock : Bool) :
    IsLeast {b : ℕ | possible high stock b} (if high then 2984 else 2792) := by
  constructor
  · obtain ⟨p,f,sz⟩ := MixedAttainment.exists_at_cap high
    exact Or.inl ⟨p,f,sz⟩
  · intro b mem
    rcases mem with ⟨p,f,rfl⟩ | f
    · exact porsBound f
    · exact (forsStrict f).le

end MixedSignature

#print axioms MixedSignature.results
