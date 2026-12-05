import Point16
import Cdf20
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace SplitWitness
open Finset PorsOctopus PorsCdf PorsCapacity PorsBaseAux PorsModel PorsRadix SingleUpper PorsMonotone
attribute [local irreducible] PorsCdf.count PorsModel.tree wordCount clippedRisk
private theorem choose20 : choice q20left q20right 8 16 95 := by
  refine cutoffFrom q20left q20right 8 16 95 _ _ _ _ _ w20l w20r
    c_8_16_90 c_8_16_94 c_8_16_95 (by decide) (by decide) ?_ ?_
  · unfold acceptFrom; decide +kernel
  · unfold acceptFrom; decide +kernel

private theorem sign20 : work q20left+work q20right+(3*(8*2^16)-1)+2*cost (tree 8 16) 8 16 95=9888063 := by
  refine signerFrom q20left q20right 8 16 95 _ _ _ 9888063 w20l w20r c_8_16_95 ?_
  decide +kernel

theorem q20 :
    Fits 1048576 8 16 95 19 q20left q20right
      233704037048969705853265481527768 593905110425509510865108074541600
      2984 9888063 441 657 211454 := by
  refine ⟨by unfold canonical; decide,by unfold canonical; decide,w20l,w20r,by decide,by decide,choose20,
    ?_,by unfold heightOf; decide,by decide,sign20,by decide,by decide,by decide,by decide,by decide⟩
  change clippedRisk 1048576 23 8 16≤1/(2:ℚ)^128
  unfold clippedRisk
  exact ExactEight.safe


end SplitWitness
