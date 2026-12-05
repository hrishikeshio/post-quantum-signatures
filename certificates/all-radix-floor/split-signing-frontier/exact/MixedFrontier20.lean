import MixedGasMinima
import FrontierFixed20_0
import FrontierFixed20_1
import FrontierFixed20_2
import FrontierFixed20_3
import FrontierFixed20_4
import FrontierFixed20_5

namespace MixedFrontier20

open MixedSignature MixedGasTie
set_option maxRecDepth 65536

noncomputable def signerCost (p : Profile) := work p+few p+2*trials p p.m

private def fixed20 (d m : ℕ) (x : Fin d → SplitShape.Layer) : Profile :=
  ⟨d,8,16,m,x⟩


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

private theorem start20 : MixedPorsGeometry.start 8 16=90 := by decide +kernel

private theorem fuel20 : 3*(8*2^16)-1=1572863 := by decide +kernel

private theorem ref20 : SplitPorsOther.reference 8 16=64093974 := by decide +kernel

private theorem accepts20 (d m : ℕ) (x : Fin d → SplitShape.Layer) (j : ℕ) :
    accepts (fixed20 d m x) j ↔ GasTieFixed20.accepts d x j :=
  acceptsCost (fixed20 d m x) j 1572863 64093974 fuel20 ref20


private theorem choice20 (d m : ℕ) (x : Fin d → SplitShape.Layer)
    (h : choice (fixed20 d m x)) : GasTieFixed20.choice d x m :=
  choiceAt (fixed20 d m x) 90 _ start20 (accepts20 d m x) h


private theorem depth20 : ((8*2^16-1 : ℕ).log2+1)=19 := by decide +kernel

private theorem price_mono (b small large : ℕ) (le : small≤large) (upper : large≤788) :
    GasOnlyBytes.charge b small≤GasOnlyBytes.charge b large := by
  unfold GasOnlyBytes.charge
  rw [← ForsSide.FS.source_price b small (le.trans upper), ← ForsSide.FS.source_price b large upper]
  unfold ForsSide.GasWitness.gas
  exact max_le_max le_rfl (Nat.add_le_add_left (Nat.div_le_div_right (by omega)) _)



private theorem fixedBound0 (q : Profile) (f : Feasible true q) (sz : bytes q=2984)
    (hk : q.k=8) (ha : q.a=16) (cap : operations q≤657) : 9888063≤signerCost q := by
  rcases q with ⟨d,k,a,m,x⟩
  change k=8 at hk
  change a=16 at ha
  subst k
  subst a
  let p := fixed20 d m x
  have op : raw p+m+121≤657 := by
    change raw p+m+5*((8*2^16-1 : ℕ).log2+1)+26≤657 at cap
    rw [depth20] at cap
    omega
  by_contra! small
  have s : work p+1572863+2*GasTieFixed20.trialCount m≤9888062 := by
    change work p+few p+2*trials p m<9888063 at small
    have hFuel : few p=1572863 := fuel20
    rw [hFuel] at small
    change work p+1572863+2*GasTieFixed20.trialCount m<9888063 at small
    omega
  exact FrontierFixed20_0.impossible ⟨d,m,x,f.depth,f.each,f.safe,
    choice20 d m x f.chosen,s,f.verifier,op,sz⟩

private theorem fixedBound1 (q : Profile) (f : Feasible true q) (sz : bytes q=2984)
    (hk : q.k=8) (ha : q.a=16) (cap : operations q≤658) : 9626860≤signerCost q := by
  rcases q with ⟨d,k,a,m,x⟩
  change k=8 at hk
  change a=16 at ha
  subst k
  subst a
  let p := fixed20 d m x
  have op : raw p+m+121≤658 := by
    change raw p+m+5*((8*2^16-1 : ℕ).log2+1)+26≤658 at cap
    rw [depth20] at cap
    omega
  by_contra! small
  have s : work p+1572863+2*GasTieFixed20.trialCount m≤9626859 := by
    change work p+few p+2*trials p m<9626860 at small
    have hFuel : few p=1572863 := fuel20
    rw [hFuel] at small
    change work p+1572863+2*GasTieFixed20.trialCount m<9626860 at small
    omega
  exact FrontierFixed20_1.impossible ⟨d,m,x,f.depth,f.each,f.safe,
    choice20 d m x f.chosen,s,f.verifier,op,sz⟩

private theorem fixedBound2 (q : Profile) (f : Feasible true q) (sz : bytes q=2984)
    (hk : q.k=8) (ha : q.a=16) (cap : operations q≤659) : 9388075≤signerCost q := by
  rcases q with ⟨d,k,a,m,x⟩
  change k=8 at hk
  change a=16 at ha
  subst k
  subst a
  let p := fixed20 d m x
  have op : raw p+m+121≤659 := by
    change raw p+m+5*((8*2^16-1 : ℕ).log2+1)+26≤659 at cap
    rw [depth20] at cap
    omega
  by_contra! small
  have s : work p+1572863+2*GasTieFixed20.trialCount m≤9388074 := by
    change work p+few p+2*trials p m<9388075 at small
    have hFuel : few p=1572863 := fuel20
    rw [hFuel] at small
    change work p+1572863+2*GasTieFixed20.trialCount m<9388075 at small
    omega
  exact FrontierFixed20_2.impossible ⟨d,m,x,f.depth,f.each,f.safe,
    choice20 d m x f.chosen,s,f.verifier,op,sz⟩

private theorem fixedBound3 (q : Profile) (f : Feasible true q) (sz : bytes q=2984)
    (hk : q.k=8) (ha : q.a=16) (cap : operations q≤660) : 9217353≤signerCost q := by
  rcases q with ⟨d,k,a,m,x⟩
  change k=8 at hk
  change a=16 at ha
  subst k
  subst a
  let p := fixed20 d m x
  have op : raw p+m+121≤660 := by
    change raw p+m+5*((8*2^16-1 : ℕ).log2+1)+26≤660 at cap
    rw [depth20] at cap
    omega
  by_contra! small
  have s : work p+1572863+2*GasTieFixed20.trialCount m≤9217352 := by
    change work p+few p+2*trials p m<9217353 at small
    have hFuel : few p=1572863 := fuel20
    rw [hFuel] at small
    change work p+1572863+2*GasTieFixed20.trialCount m<9217353 at small
    omega
  exact FrontierFixed20_3.impossible ⟨d,m,x,f.depth,f.each,f.safe,
    choice20 d m x f.chosen,s,f.verifier,op,sz⟩

private theorem fixedBound4 (q : Profile) (f : Feasible true q) (sz : bytes q=2984)
    (hk : q.k=8) (ha : q.a=16) (cap : operations q≤662) : 9204902≤signerCost q := by
  rcases q with ⟨d,k,a,m,x⟩
  change k=8 at hk
  change a=16 at ha
  subst k
  subst a
  let p := fixed20 d m x
  have op : raw p+m+121≤662 := by
    change raw p+m+5*((8*2^16-1 : ℕ).log2+1)+26≤662 at cap
    rw [depth20] at cap
    omega
  by_contra! small
  have s : work p+1572863+2*GasTieFixed20.trialCount m≤9204901 := by
    change work p+few p+2*trials p m<9204902 at small
    have hFuel : few p=1572863 := fuel20
    rw [hFuel] at small
    change work p+1572863+2*GasTieFixed20.trialCount m<9204902 at small
    omega
  exact FrontierFixed20_4.impossible ⟨d,m,x,f.depth,f.each,f.safe,
    choice20 d m x f.chosen,s,f.verifier,op,sz⟩

private theorem fixedBound5 (q : Profile) (f : Feasible true q) (sz : bytes q=2984)
    (hk : q.k=8) (ha : q.a=16) (cap : operations q≤680) : 9204026≤signerCost q := by
  rcases q with ⟨d,k,a,m,x⟩
  change k=8 at hk
  change a=16 at ha
  subst k
  subst a
  let p := fixed20 d m x
  have op : raw p+m+121≤680 := by
    change raw p+m+5*((8*2^16-1 : ℕ).log2+1)+26≤680 at cap
    rw [depth20] at cap
    omega
  by_contra! small
  have s : work p+1572863+2*GasTieFixed20.trialCount m≤9204025 := by
    change work p+few p+2*trials p m<9204026 at small
    have hFuel : few p=1572863 := fuel20
    rw [hFuel] at small
    change work p+1572863+2*GasTieFixed20.trialCount m<9204026 at small
    omega
  exact FrontierFixed20_5.impossible ⟨d,m,x,f.depth,f.each,f.safe,
    choice20 d m x f.chosen,s,f.verifier,op,sz⟩


theorem q20Dominated {p : Profile} (f : Feasible true p) (sz : bytes p=2984) :
    (9888063≤signerCost p ∧ 211454≤calibrated p) ∨
    (9626860≤signerCost p ∧ 211648≤calibrated p) ∨
    (9388075≤signerCost p ∧ 211842≤calibrated p) ∨
    (9217353≤signerCost p ∧ 212036≤calibrated p) ∨
    (9204902≤signerCost p ∧ 212231≤calibrated p) ∨
    (9204026≤signerCost p ∧ 212619≤calibrated p) := by

  have fixed : MixedPorsWindows.fixed true p.k p.a := by
    by_contra nf
    exact MixedSignature.nonfixed f nf sz.le
  obtain ⟨k,a⟩ := fixed
  have count := f.verifier
  have m := f.chosen.2.1
  have cutoff : p.m≤109 := by simpa only [k,a,start20] using m
  have upper : operations p≤680 := by
    unfold operations
    simp only [k,a,depth20]
    omega
  have charge (n g : ℕ) (h : n≤operations p)
      (hg : g≤GasOnlyBytes.charge 2984 n) : g≤calibrated p := by
    unfold calibrated
    rw [sz]
    exact hg.trans (price_mono _ _ _ h (upper.trans (by decide)))
  by_cases c0 : operations p≤657
  · exact Or.inl ⟨fixedBound0 p f sz k a c0,
      MixedGasTie.gas_lower f sz⟩
  · skip
    by_cases c1 : operations p≤658
    · exact Or.inr (Or.inl ⟨fixedBound1 p f sz k a c1,
        charge 658 211648 (by omega) (by decide +kernel)⟩)
    · skip
      by_cases c2 : operations p≤659
      · exact Or.inr (Or.inr (Or.inl ⟨fixedBound2 p f sz k a c2,
          charge 659 211842 (by omega) (by decide +kernel)⟩))
      · skip
        by_cases c3 : operations p≤660
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨fixedBound3 p f sz k a c3,
            charge 660 212036 (by omega) (by decide +kernel)⟩)))
        · skip
          by_cases c4 : operations p≤662
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨fixedBound4 p f sz k a c4,
              charge 661 212231 (by omega) (by decide +kernel)⟩))))
          · skip
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨fixedBound5 p f sz k a upper,
                charge 663 212619 (by omega) (by decide +kernel)⟩))))

#print axioms q20Dominated
end MixedFrontier20
