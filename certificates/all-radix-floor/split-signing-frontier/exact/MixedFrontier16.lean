import MixedGasMinima
import FrontierFixed16_0
import FrontierFixed16_1
import FrontierFixed16_2

namespace MixedFrontier16

open MixedSignature MixedGasTie
set_option maxRecDepth 65536

noncomputable def signerCost (p : Profile) := work p+few p+2*trials p p.m

private def fixed16 (d m : ℕ) (x : Fin d → SplitShape.Layer) : Profile :=
  ⟨d,9,13,m,x⟩


private theorem acceptsCost (p : Profile) (j fuel ref : ℕ)
    (hFuel : few p=fuel) (hRef : SplitPorsOther.reference p.k p.a=ref) :
    accepts p j ↔
      0<PorsCdf.count (PorsModel.tree p.k p.a) p.k j ∧
        100*(gas p+42*fuel+96*trials p j)<111*(gas p+ref) := by
  unfold accepts
  rw [hFuel,hRef]

private theorem choiceAt (p : Profile) (lo : ℕ) (tests : ℕ → Prop)
    (hlo : MixedPorsGeometry.start p.k p.a=lo)
    (hTest : ∀ j, accepts p j ↔ tests j) (h : choice p) :
    lo≤p.m ∧ p.m≤lo+19 ∧ 0<PorsCdf.count (PorsModel.tree p.k p.a) p.k lo ∧
      (tests p.m ∨ p.m=lo+19) ∧ ∀ j, lo≤j → j<p.m → ¬tests j := by
  unfold choice at h
  rw [hlo] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1.imp (hTest p.m).mp id,
    fun j lo hi good ↦ h.2.2.2.2 j lo hi ((hTest j).mpr good)⟩


attribute [local irreducible] PorsModel.tree PorsCdf.count PorsModel.cost PorsOrder.expectation

private theorem start16 : MixedPorsGeometry.start 9 13=82 := by decide +kernel

private theorem fuel16 : 3*(9*2^13)-1=221183 := by decide +kernel

private theorem ref16 : SplitPorsOther.reference 9 13=9043692 := by decide +kernel

private theorem accepts16 (d m : ℕ) (x : Fin d → SplitShape.Layer) (j : ℕ) :
    accepts (fixed16 d m x) j ↔ GasTieFixed16.accepts d x j :=
  acceptsCost (fixed16 d m x) j 221183 9043692 fuel16 ref16


private theorem choice16 (d m : ℕ) (x : Fin d → SplitShape.Layer)
    (h : choice (fixed16 d m x)) : GasTieFixed16.choice d x m :=
  choiceAt (fixed16 d m x) 82 _ start16 (accepts16 d m x) h


private theorem depth16 : ((9*2^13-1 : ℕ).log2+1)=17 := by decide +kernel

private theorem price_mono (b small large : ℕ) (le : small≤large) (upper : large≤788) :
    GasOnlyBytes.charge b small≤GasOnlyBytes.charge b large := by
  unfold GasOnlyBytes.charge
  rw [← ForsSide.FS.source_price b small (le.trans upper), ← ForsSide.FS.source_price b large upper]
  unfold ForsSide.GasWitness.gas
  exact max_le_max le_rfl (Nat.add_le_add_left (Nat.div_le_div_right (by omega)) _)



private theorem fixedBound0 (q : Profile) (f : Feasible false q) (sz : bytes q=2792)
    (hk : q.k=9) (ha : q.a=13) (cap : operations q≤642) : 9937264≤signerCost q := by
  rcases q with ⟨d,k,a,m,x⟩
  change k=9 at hk
  change a=13 at ha
  subst k
  subst a
  let p := fixed16 d m x
  have op : raw p+m+111≤642 := by
    change raw p+m+5*((9*2^13-1 : ℕ).log2+1)+26≤642 at cap
    rw [depth16] at cap
    omega
  by_contra! small
  have s : work p+221183+2*GasTieFixed16.trialCount m≤9937263 := by
    change work p+few p+2*trials p m<9937264 at small
    have hFuel : few p=221183 := fuel16
    rw [hFuel] at small
    change work p+221183+2*GasTieFixed16.trialCount m<9937264 at small
    omega
  exact FrontierFixed16_0.impossible ⟨d,m,x,f.depth,f.each,f.safe,
    choice16 d m x f.chosen,s,f.verifier,op,sz⟩

private theorem fixedBound1 (q : Profile) (f : Feasible false q) (sz : bytes q=2792)
    (hk : q.k=9) (ha : q.a=13) (cap : operations q≤643) : 9698479≤signerCost q := by
  rcases q with ⟨d,k,a,m,x⟩
  change k=9 at hk
  change a=13 at ha
  subst k
  subst a
  let p := fixed16 d m x
  have op : raw p+m+111≤643 := by
    change raw p+m+5*((9*2^13-1 : ℕ).log2+1)+26≤643 at cap
    rw [depth16] at cap
    omega
  by_contra! small
  have s : work p+221183+2*GasTieFixed16.trialCount m≤9698478 := by
    change work p+few p+2*trials p m<9698479 at small
    have hFuel : few p=221183 := fuel16
    rw [hFuel] at small
    change work p+221183+2*GasTieFixed16.trialCount m<9698479 at small
    omega
  exact FrontierFixed16_1.impossible ⟨d,m,x,f.depth,f.each,f.safe,
    choice16 d m x f.chosen,s,f.verifier,op,sz⟩

private theorem fixedBound2 (q : Profile) (f : Feasible false q) (sz : bytes q=2792)
    (hk : q.k=9) (ha : q.a=13) (cap : operations q≤662) : 9491481≤signerCost q := by
  rcases q with ⟨d,k,a,m,x⟩
  change k=9 at hk
  change a=13 at ha
  subst k
  subst a
  let p := fixed16 d m x
  have op : raw p+m+111≤662 := by
    change raw p+m+5*((9*2^13-1 : ℕ).log2+1)+26≤662 at cap
    rw [depth16] at cap
    omega
  by_contra! small
  have s : work p+221183+2*GasTieFixed16.trialCount m≤9491480 := by
    change work p+few p+2*trials p m<9491481 at small
    have hFuel : few p=221183 := fuel16
    rw [hFuel] at small
    change work p+221183+2*GasTieFixed16.trialCount m<9491481 at small
    omega
  exact FrontierFixed16_2.impossible ⟨d,m,x,f.depth,f.each,f.safe,
    choice16 d m x f.chosen,s,f.verifier,op,sz⟩

theorem q16Dominated {p : Profile} (f : Feasible false p) (sz : bytes p=2792) :
    (9937264≤signerCost p ∧ 205469≤calibrated p) ∨
    (9698479≤signerCost p ∧ 205663≤calibrated p) ∨
    (9491481≤signerCost p ∧ 205857≤calibrated p) := by
  have fixed : MixedPorsWindows.fixed false p.k p.a := by
    by_contra nf
    exact MixedSignature.nonfixed f nf sz.le
  obtain ⟨k,a⟩ := fixed
  have count := f.verifier
  have m := f.chosen.2.1
  have cutoff : p.m≤101 := by simpa only [k,a,start16] using m
  have upper : operations p≤662 := by
    unfold operations
    simp only [k,a,depth16]
    omega
  have charge (n g : ℕ) (h : n≤operations p)
      (hg : g≤GasOnlyBytes.charge 2792 n) : g≤calibrated p := by
    unfold calibrated
    rw [sz]
    exact hg.trans (price_mono _ _ _ h (upper.trans (by decide)))
  by_cases low : operations p≤642
  · exact Or.inl ⟨fixedBound0 p f sz k a low,MixedGasTie.gas_lower f sz⟩
  · by_cases mid : operations p≤643
    · exact Or.inr (Or.inl ⟨fixedBound1 p f sz k a mid,
        charge 643 205663 (by omega) (by decide +kernel)⟩)
    · exact Or.inr (Or.inr ⟨fixedBound2 p f sz k a upper,
        charge 644 205857 (by omega) (by decide +kernel)⟩)

#print axioms q16Dominated
end MixedFrontier16
