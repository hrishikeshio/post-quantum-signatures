import Core
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace SplitWitness
open Finset PorsOctopus PorsCdf PorsCapacity PorsBaseAux PorsModel PorsRadix SingleUpper PorsMonotone
private def g9_13 : Shape := Shape.fork (Shape.fork (Shape.fork (full 14) (full 13)) (full 14)) (full 15)
private def window_g9_13 : ℕ := 0xc1364c200000000000000000000

private theorem raw_g9_13 :
    let b : ℕ := 2^164
    let x := b^154
    let z := pack b x (x^(9+1)) g9_13 / x^9
    (z % b^(82+1) % (b-1), z / b^(82+1) % b^(83-82)) =
      (303488524140323976175996603736064,window_g9_13) := by
  have valueFast :
      FastOctopus.decoded
        (FastOctopus.pack (2^164) ((2^164)^154) (164*154*(9+1)) g9_13)
        164 154 9 82 83 = (303488524140323976175996603736064,window_g9_13) := by
    simp only [g9_13,FastOctopus.pack,FastOctopus.pack_full]
    decide +kernel
  simp only [FastOctopus.pack_eq,FastOctopus.decoded_eq,←pow_mul] at valueFast ⊢
  exact valueFast

private theorem counts_g9_13 (m : ℕ) (lower : 82≤m) (upper : m≤83) :
    count (tree 9 13) 9 m =
      (303488524140323976175996603736064 + window_g9_13 % (2^164)^(m-82)) % (2^164-1) := by
  have shape : tree 9 13 = g9_13 := rfl
  rw [shape,←correct g9_13 9 m 154 (2^164) (by simp [g9_13,height,full_height])
    (by omega) (by decide +kernel),readCount,
    SingleCdf.project _ _ 82 83 m (by decide +kernel) lower upper]
  have vals := Prod.mk.inj raw_g9_13
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^164)^(m-82)) % (2^164-1)) vals.1 vals.2

theorem c_9_13_82 : count (tree 9 13) 9 82=303488524140323976175996603736064 :=
  (counts_g9_13 82 (by decide) (by decide)).trans (by decide +kernel)

theorem c_9_13_83 : count (tree 9 13) 9 83=548413957504506183422573325328384 :=
  (counts_g9_13 83 (by decide) (by decide)).trans (by decide +kernel)





end SplitWitness
