import Point16
import Point20
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace SplitWitness
open Finset PorsOctopus PorsCdf PorsCapacity PorsBaseAux PorsModel PorsRadix SingleUpper PorsMonotone
theorem attained :
    Fits 65536 9 13 83 17 q16left q16right
      267430424425333060053132225839458 233704037048969705853265481527768
      2792 9937264 448 642 205469 ∧
    Fits 1048576 8 16 95 19 q20left q20right
      233704037048969705853265481527768 593905110425509510865108074541600
      2984 9888063 441 657 211454 :=
  ⟨q16,q20⟩

end SplitWitness

#print axioms SplitWitness.attained
