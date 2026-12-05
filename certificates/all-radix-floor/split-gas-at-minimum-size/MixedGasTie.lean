import MixedModel
import GasTieFixed16
import GasTieFixed20
import MixedNonfixed

namespace MixedGasTie
open MixedSignature
set_option maxRecDepth 16384

private def fixed16 (d m : ℕ) (x : Fin d → SplitShape.Layer) : Profile :=
  ⟨d,9,13,m,x⟩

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

private theorem signerAt (p : Profile) (n : ℕ) (fuel : few p=n)
    (h : work p+few p+2*trials p p.m≤10000000) :
    work p+n+2*trials p p.m≤10000000 := by
  rwa [← fuel]

attribute [local irreducible] PorsModel.tree PorsCdf.count PorsModel.cost PorsOrder.expectation

private theorem start16 : MixedPorsGeometry.start 9 13=82 := by decide +kernel
private theorem start20 : MixedPorsGeometry.start 8 16=90 := by decide +kernel
private theorem fuel16 : 3*(9*2^13)-1=221183 := by decide +kernel
private theorem fuel20 : 3*(8*2^16)-1=1572863 := by decide +kernel
private theorem ref16 : SplitPorsOther.reference 9 13=9043692 := by decide +kernel
private theorem ref20 : SplitPorsOther.reference 8 16=64093974 := by decide +kernel

private theorem accepts16 (d m : ℕ) (x : Fin d → SplitShape.Layer) (j : ℕ) :
    accepts (fixed16 d m x) j ↔ GasTieFixed16.accepts d x j :=
  acceptsCost (fixed16 d m x) j 221183 9043692 fuel16 ref16

private theorem accepts20 (d m : ℕ) (x : Fin d → SplitShape.Layer) (j : ℕ) :
    accepts (fixed20 d m x) j ↔ GasTieFixed20.accepts d x j :=
  acceptsCost (fixed20 d m x) j 1572863 64093974 fuel20 ref20

private theorem choice16 (d m : ℕ) (x : Fin d → SplitShape.Layer)
    (h : choice (fixed16 d m x)) : GasTieFixed16.choice d x m :=
  choiceAt (fixed16 d m x) 82 _ start16 (accepts16 d m x) h

private theorem choice20 (d m : ℕ) (x : Fin d → SplitShape.Layer)
    (h : choice (fixed20 d m x)) : GasTieFixed20.choice d x m :=
  choiceAt (fixed20 d m x) 90 _ start20 (accepts20 d m x) h


/-- The stock calibration counts raw hashes, the cutoff authentication work
    and five operations per level of the few-time tree, plus 26. -/
def operations (p : Profile) : ℕ :=
  raw p+p.m+5*((p.k*2^p.a-1).log2+1)+26

def calibrated (p : Profile) : ℕ :=
  GasOnlyBytes.charge (bytes p) (operations p)

private theorem depth16 : ((9*2^13-1 : ℕ).log2+1)=17 := by decide +kernel
private theorem depth20 : ((8*2^16-1 : ℕ).log2+1)=19 := by decide +kernel

private theorem feasible16 (d m : ℕ) (x : Fin d → SplitShape.Layer)
    (f : Feasible false (fixed16 d m x)) (size : bytes (fixed16 d m x)=2792)
    (cheap : operations (fixed16 d m x)≤641) : GasTieFixed16.feasible := by
  have op : raw (fixed16 d m x)+m+111≤641 := by
    unfold operations at cheap
    simpa only [fixed16,depth16,Nat.add_assoc] using cheap
  exact ⟨d,m,x,f.depth,f.each,f.safe,choice16 d m x f.chosen,
    signerAt (fixed16 d m x) 221183 fuel16 f.signer,f.verifier,op,size⟩

private theorem feasible20 (d m : ℕ) (x : Fin d → SplitShape.Layer)
    (f : Feasible true (fixed20 d m x)) (size : bytes (fixed20 d m x)=2984)
    (cheap : operations (fixed20 d m x)≤656) : GasTieFixed20.feasible := by
  have op : raw (fixed20 d m x)+m+121≤656 := by
    unfold operations at cheap
    simpa only [fixed20,depth20,Nat.add_assoc] using cheap
  exact ⟨d,m,x,f.depth,f.each,f.safe,choice20 d m x f.chosen,
    signerAt (fixed20 d m x) 1572863 fuel20 f.signer,f.verifier,op,size⟩

private theorem fixed16_ops (p : Profile) (f : Feasible false p) (hk : p.k=9) (ha : p.a=13)
    (size : bytes p=2792) : 642≤operations p := by
  rcases p with ⟨d,k,a,m,x⟩
  change k=9 at hk
  change a=13 at ha
  subst k
  subst a
  by_contra! smaller
  exact GasTieFixed16.impossible (feasible16 d m x f size (Nat.le_of_lt_succ smaller))

private theorem fixed20_ops (p : Profile) (f : Feasible true p) (hk : p.k=8) (ha : p.a=16)
    (size : bytes p=2984) : 657≤operations p := by
  rcases p with ⟨d,k,a,m,x⟩
  change k=8 at hk
  change a=16 at ha
  subst k
  subst a
  by_contra! smaller
  exact GasTieFixed20.impossible (feasible20 d m x f size (Nat.le_of_lt_succ smaller))

theorem operations_lower {high : Bool} {p : Profile}
    (f : Feasible high p) (minimum : bytes p=MixedPorsGeometry.cap high) :
    (if high then 657 else 642)≤operations p := by
  have fixed : MixedPorsWindows.fixed high p.k p.a := by
    by_contra nf
    exact MixedSignature.nonfixed f nf minimum.le
  cases high with
  | false => exact fixed16_ops p f fixed.1 fixed.2 minimum
  | true => exact fixed20_ops p f fixed.1 fixed.2 minimum

private theorem price_mono (b small large : ℕ) (le : small≤large) (upper : large≤788) :
    GasOnlyBytes.charge b small≤GasOnlyBytes.charge b large := by
  unfold GasOnlyBytes.charge
  rw [← ForsSide.FS.source_price b small (le.trans upper), ← ForsSide.FS.source_price b large upper]
  unfold ForsSide.GasWitness.gas
  exact max_le_max le_rfl (Nat.add_le_add_left (Nat.div_le_div_right (by omega)) _)

theorem gas_lower {high : Bool} {p : Profile}
    (f : Feasible high p) (minimum : bytes p=MixedPorsGeometry.cap high) :
    (if high then 211454 else 205469)≤calibrated p := by
  have fixed : MixedPorsWindows.fixed high p.k p.a := by
    by_contra nf
    exact MixedSignature.nonfixed f nf minimum.le
  have ops := operations_lower f minimum
  have n := f.verifier
  have m := f.chosen.2.1
  unfold calibrated
  cases high with
  | false =>
    obtain ⟨k,a⟩ := fixed
    have cutoff : p.m≤101 := by simpa only [k,a,start16] using m
    have upper : operations p≤788 := by
      unfold operations
      simp only [k,a,depth16]
      omega
    rw [minimum]
    exact (by decide +kernel : 205469≤GasOnlyBytes.charge 2792 642).trans (price_mono _ _ _ ops upper)
  | true =>
    obtain ⟨k,a⟩ := fixed
    have cutoff : p.m≤109 := by simpa only [k,a,start20] using m
    have upper : operations p≤788 := by
      unfold operations
      simp only [k,a,depth20]
      omega
    rw [minimum]
    exact (by decide +kernel : 211454≤GasOnlyBytes.charge 2984 657).trans (price_mono _ _ _ ops upper)

end MixedGasTie

#print axioms MixedGasTie.operations_lower
#print axioms MixedGasTie.gas_lower
