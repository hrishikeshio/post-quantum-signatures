import MixedMinima
import MixedAttainment
import MixedGasTie

namespace MixedGasMinima

open Finset MixedSignature
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private def lift (x : SplitWitness.Layer) : SplitShape.Layer :=
  ⟨x.height, x.radix, x.length, x.target⟩

open MixedAttainment (pair)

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
    height (pair k a m x y) = x.height+y.height :=
  sum_pair k a m x y SplitShape.Layer.u

private theorem length_pair (k a m : ℕ) (x y : SplitWitness.Layer) :
    (∑ i, ((pair k a m x y).x i).l) = x.length+y.length :=
  sum_pair k a m x y SplitShape.Layer.l

private theorem work_pair (k a m : ℕ) (x y : SplitWitness.Layer) :
    work (pair k a m x y) = SplitWitness.work x+SplitWitness.work y :=
  sum_pair k a m x y SplitShape.work

private theorem gas_pair (k a m : ℕ) (x y : SplitWitness.Layer) :
    gas (pair k a m x y) = SplitWitness.layerGas x+SplitWitness.layerGas y := by
  unfold gas
  rw [work_pair, sum_pair k a m x y (fun z ↦ SplitPorsOther.shift z.u z.l)]
  have shift (z : SplitWitness.Layer) :
      SplitWitness.layerGas z = 42*SplitWitness.work z+SplitPorsOther.shift (lift z).u (lift z).l := rfl
  rw [shift x,shift y]
  omega

private theorem accepts_pair (k a m j : ℕ) (x y : SplitWitness.Layer) :
    accepts (pair k a m x y) j ↔ SplitWitness.accepts x y k a j := by
  unfold accepts SplitWitness.accepts SplitWitness.acceptFrom
  rw [gas_pair]
  simp only [few,trials,pair,SplitPorsOther.reference,
    SplitPorsOther.hashGas,PorsBaseAux.th,Nat.add_assoc]

private theorem choice_pair (k a m : ℕ) (x y : SplitWitness.Layer) :
    choice (pair k a m x y) ↔ SplitWitness.choice x y k a m := by
  unfold choice SplitWitness.choice
  simp only [accepts_pair]
  rfl

private theorem lifted
    (high : Bool) (k a m t : ℕ) (x y : SplitWitness.Layer) (cx cy b s v ops g : ℕ)
    (hk : 0<k) (ha : 0<a)
    (witness : SplitWitness.Fits (2^(if high then 20 else 16)) k a m t x y cx cy b s v ops g) :
    Feasible high (pair k a m x y) ∧ bytes (pair k a m x y)=b ∧ raw (pair k a m x y)=v := by
  have vx := validLift x witness.layerOne (witness.countOne.symm ▸ witness.countOnePositive)
  have vy := validLift y witness.layerTwo (witness.countTwo.symm ▸ witness.countTwoPositive)
  have rawEq : raw (pair k a m x y)=v := by
    have eq := witness.rawHashes
    unfold raw
    rw [height_pair,sum_pair]
    change 1+k+m+(x.height+y.height)+2*2+
      (SplitWitness.deficit x+SplitWitness.deficit y) = v
    omega
  refine ⟨⟨by change 0<2; decide,hk,ha,?_,?_,(choice_pair k a m x y).mpr witness.chosen,
    ?_,rawEq.le.trans witness.rawCap⟩,?_,rawEq⟩
  · intro i
    change Fin 2 at i
    fin_cases i
    · exact vx
    · exact vy
  · rw [height_pair]
    exact witness.safe
  · rw [work_pair]
    exact witness.signerWork.le.trans witness.signerCap
  · unfold bytes
    rw [height_pair,length_pair]
    have eq := witness.byteSize
    change 32+4*2+16*(x.height+y.height+k+m+(x.length+y.length))=b
    omega

def target (high : Bool) : ℕ := if high then 211454 else 205469

private theorem chargeAt16 :
    GasOnlyBytes.charge 2792 (448+83+5*((9*2^13-1 : ℕ).log2+1)+26)=205469 := by
  decide +kernel

private theorem chargeAt20 :
    GasOnlyBytes.charge 2984 (441+95+5*((8*2^16-1 : ℕ).log2+1)+26)=211454 := by
  decide +kernel

theorem attained (high : Bool) :
    ∃ p : Profile, Feasible high p ∧ bytes p=MixedPorsGeometry.cap high ∧
      MixedGasTie.calibrated p=target high := by
  cases high with
  | false =>
    let p := pair 9 13 83 SplitWitness.q16left SplitWitness.q16right
    obtain ⟨ok,sz,hraw⟩ := lifted false 9 13 83 17 _ _ _ _ _ _ _ _ _ (by decide) (by decide)
      SplitWitness.attained.1
    refine ⟨p,ok,sz,?_⟩
    unfold MixedGasTie.calibrated MixedGasTie.operations
    change GasOnlyBytes.charge (bytes p) (raw p+83+5*((9*2^13-1 : ℕ).log2+1)+26)=205469
    rw [show bytes p=2792 from sz,show raw p=448 from hraw]
    exact chargeAt16
  | true =>
    let p := pair 8 16 95 SplitWitness.q20left SplitWitness.q20right
    obtain ⟨ok,sz,hraw⟩ := lifted true 8 16 95 19 _ _ _ _ _ _ _ _ _ (by decide) (by decide)
      SplitWitness.attained.2
    refine ⟨p,ok,sz,?_⟩
    unfold MixedGasTie.calibrated MixedGasTie.operations
    change GasOnlyBytes.charge (bytes p) (raw p+95+5*((8*2^16-1 : ℕ).log2+1)+26)=211454
    rw [show bytes p=2984 from sz,show raw p=441 from hraw]
    exact chargeAt20

/-- The FORS alternative cannot attain the minimum byte size. Accordingly,
    it needs no verifier-gas equation at that byte size. -/
def possible (high stock : Bool) (g : ℕ) : Prop :=
  (∃ p : Profile, Feasible high p ∧ bytes p=MixedPorsGeometry.cap high ∧ MixedGasTie.calibrated p=g) ∨
  MixedSignature.fors high stock (MixedPorsGeometry.cap high)

theorem results (high stock : Bool) :
    IsLeast {g : ℕ | possible high stock g} (target high) := by
  refine ⟨Or.inl (attained high), ?_⟩
  intro g h
  rcases h with ⟨p,ok,sz,rfl⟩ | fors
  · exact MixedGasTie.gas_lower ok sz
  · exact (Nat.lt_irrefl _ (MixedSignature.forsStrict fors)).elim

/-- The least number of bytes and the least calibrated gas among those
    byte-minimizing signatures, for either FORS security predicate. -/
theorem lexicographic (high stock : Bool) :
    IsLeast {b : ℕ | MixedSignature.possible high stock b} (MixedPorsGeometry.cap high) ∧
    IsLeast {g : ℕ | possible high stock g} (target high) :=
  ⟨MixedSignature.results high stock, results high stock⟩

end MixedGasMinima

#print axioms MixedGasMinima.lexicographic
