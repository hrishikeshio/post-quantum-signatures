import Words
import Cdf16
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace SplitWitness
open Finset PorsOctopus PorsCdf PorsCapacity PorsBaseAux PorsModel PorsRadix SingleUpper PorsMonotone
theorem cutoffFrom (x y : Layer) (k a m n₁ n₂ startC prevC nowC : ℕ)
    (wx : wordCount x=n₁) (wy : wordCount y=n₂)
    (st : count (tree k a) k ((k-1)*a-22)=startC)
    (prev : count (tree k a) k (m-1)=prevC)
    (now : count (tree k a) k m=nowC)
    (bounds : (k-1)*a-22≤m ∧ m≤(k-1)*a-22+19)
    (pos : 0<startC ∧ 0<nowC)
    (good : acceptFrom (layerGasFrom x n₁+layerGasFrom y n₂) k a ((binom (k*2^a) k+nowC-1)/nowC))
    (bad : ¬acceptFrom (layerGasFrom x n₁+layerGasFrom y n₂) k a ((binom (k*2^a) k+prevC-1)/prevC)) :
    choice x y k a m := by
  refine first x y k a m bounds.1 bounds.2 (st.symm ▸ pos.1) ?_ ?_
  · simpa only [accepts,layerGas,cost,wx,wy,now] using And.intro pos.2 good
  · intro h
    apply bad
    simpa only [accepts,layerGas,cost,wx,wy,prev] using h.2

theorem signerFrom (x y : Layer) (k a m n₁ n₂ nowC s : ℕ)
    (wx : wordCount x=n₁) (wy : wordCount y=n₂)
    (now : count (tree k a) k m=nowC)
    (arith : workFrom x n₁+workFrom y n₂+(3*(k*2^a)-1)+2*((binom (k*2^a) k+nowC-1)/nowC)=s) :
    work x+work y+(3*(k*2^a)-1)+2*cost (tree k a) k a m=s := by
  simpa only [work,cost,wx,wy,now] using arith

attribute [local irreducible] PorsCdf.count PorsModel.tree wordCount clippedRisk

private theorem choose16 : choice q16left q16right 9 13 83 := by
  refine cutoffFrom q16left q16right 9 13 83 _ _ _ _ _ w16l w16r
    c_9_13_82 c_9_13_82 c_9_13_83 (by decide) (by decide) ?_ ?_
  · unfold acceptFrom; decide +kernel
  · unfold acceptFrom; decide +kernel

private theorem sign16 : work q16left+work q16right+(3*(9*2^13)-1)+2*cost (tree 9 13) 9 13 83=9937264 := by
  refine signerFrom q16left q16right 9 13 83 _ _ _ 9937264 w16l w16r c_9_13_83 ?_
  decide +kernel

theorem q16 :
    Fits 65536 9 13 83 17 q16left q16right
      267430424425333060053132225839458 233704037048969705853265481527768
      2792 9937264 448 642 205469 := by
  refine ⟨by unfold canonical; decide,by unfold canonical; decide,w16l,w16r,by decide,by decide,choose16,
    ?_,by unfold heightOf; decide,by decide,sign16,by decide,by decide,by decide,by decide,by decide⟩
  change clippedRisk 65536 24 9 13≤1/(2:ℚ)^128
  unfold clippedRisk
  exact ExactNine.safe


end SplitWitness
