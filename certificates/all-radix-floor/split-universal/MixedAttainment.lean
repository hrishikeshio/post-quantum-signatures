import MixedModel
import Attained

namespace MixedAttainment

open Finset
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private def lift (x : SplitWitness.Layer) : SplitShape.Layer :=
  ⟨x.height, x.radix, x.length, x.target⟩

/-- The source witness contains two independently selected WOTS+C layers. -/
def pair (k a m : ℕ) (x y : SplitWitness.Layer) : MixedSignature.Profile :=
  ⟨2,k,a,m,Fin.cases (lift x) (fun _ ↦ lift y)⟩

private theorem validLift (x : SplitWitness.Layer)
    (canonical : SplitWitness.canonical x) (nonempty : 0<SplitWitness.wordCount x) :
    SplitShape.valid (lift x) := by
  obtain ⟨height,radix,len,_,_,capacity⟩ := canonical
  exact ⟨height,radix,len,capacity,nonempty⟩

private theorem sum_pair (k a m : ℕ) (x y : SplitWitness.Layer) (g : SplitShape.Layer → ℕ) :
    (∑ i, g ((pair k a m x y).x i)) = g (lift x)+g (lift y) := by
  change (∑ i : Fin 2, g (Fin.cases (lift x) (fun _ ↦ lift y) i)) = g (lift x)+g (lift y)
  exact Fin.sum_univ_two _

private theorem height_pair (k a m : ℕ) (x y : SplitWitness.Layer) :
    MixedSignature.height (pair k a m x y) = x.height+y.height :=
  sum_pair k a m x y SplitShape.Layer.u

private theorem length_pair (k a m : ℕ) (x y : SplitWitness.Layer) :
    (∑ i, ((pair k a m x y).x i).l) = x.length+y.length :=
  sum_pair k a m x y SplitShape.Layer.l

private theorem work_pair (k a m : ℕ) (x y : SplitWitness.Layer) :
    MixedSignature.work (pair k a m x y) = SplitWitness.work x+SplitWitness.work y :=
  sum_pair k a m x y SplitShape.work

private theorem gas_pair (k a m : ℕ) (x y : SplitWitness.Layer) :
    MixedSignature.gas (pair k a m x y) = SplitWitness.layerGas x+SplitWitness.layerGas y := by
  unfold MixedSignature.gas
  rw [work_pair, sum_pair k a m x y (fun z ↦ SplitPorsOther.shift z.u z.l)]
  have shift (z : SplitWitness.Layer) :
      SplitWitness.layerGas z = 42*SplitWitness.work z+SplitPorsOther.shift (lift z).u (lift z).l := rfl
  rw [shift x,shift y]
  omega

private theorem accepts_pair (k a m j : ℕ) (x y : SplitWitness.Layer) :
    MixedSignature.accepts (pair k a m x y) j ↔ SplitWitness.accepts x y k a j := by
  unfold MixedSignature.accepts SplitWitness.accepts SplitWitness.acceptFrom
  rw [gas_pair]
  simp only [MixedSignature.few,MixedSignature.trials,pair,SplitPorsOther.reference,
    SplitPorsOther.hashGas,PorsBaseAux.th,Nat.add_assoc]

private theorem choice_pair (k a m : ℕ) (x y : SplitWitness.Layer) :
    MixedSignature.choice (pair k a m x y) ↔ SplitWitness.choice x y k a m := by
  unfold MixedSignature.choice SplitWitness.choice
  simp only [accepts_pair]
  rfl

private theorem lifted
    (high : Bool) (k a m t : ℕ) (x y : SplitWitness.Layer) (cx cy b s v ops g : ℕ)
    (hk : 0<k) (ha : 0<a)
    (witness : SplitWitness.Fits (2^(if high then 20 else 16)) k a m t x y cx cy b s v ops g) :
    MixedSignature.Feasible high (pair k a m x y) ∧ MixedSignature.bytes (pair k a m x y)=b := by
  have vx := validLift x witness.layerOne (witness.countOne.symm ▸ witness.countOnePositive)
  have vy := validLift y witness.layerTwo (witness.countTwo.symm ▸ witness.countTwoPositive)
  refine ⟨⟨by change 0<2; decide,hk,ha,?_,?_,(choice_pair k a m x y).mpr witness.chosen,?_,?_⟩,?_⟩
  · intro i
    change Fin 2 at i
    fin_cases i
    · exact vx
    · exact vy
  · rw [height_pair]
    exact witness.safe
  · rw [work_pair]
    exact witness.signerWork.le.trans witness.signerCap
  · have eq := witness.rawHashes
    have upper := witness.rawCap
    unfold MixedSignature.raw
    rw [height_pair,sum_pair]
    change 1+k+m+(x.height+y.height)+2*2+
      (SplitWitness.deficit x+SplitWitness.deficit y) ≤ 450
    omega
  · unfold MixedSignature.bytes
    rw [height_pair,length_pair]
    have eq := witness.byteSize
    change 32+4*2+16*(x.height+y.height+k+m+(x.length+y.length))=b
    omega

theorem exists_at_cap (high : Bool) :
    ∃ p : MixedSignature.Profile,
      MixedSignature.Feasible high p ∧ MixedSignature.bytes p = MixedPorsGeometry.cap high := by
  cases high with
  | false =>
    exact ⟨pair 9 13 83 SplitWitness.q16left SplitWitness.q16right,
      lifted false 9 13 83 17 _ _ _ _ _ _ _ _ _ (by decide) (by decide) SplitWitness.attained.1⟩
  | true =>
    exact ⟨pair 8 16 95 SplitWitness.q20left SplitWitness.q20right,
      lifted true 8 16 95 19 _ _ _ _ _ _ _ _ _ (by decide) (by decide) SplitWitness.attained.2⟩

end MixedAttainment

#print axioms MixedAttainment.exists_at_cap
