import Core
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace SplitWitness
open Finset PorsOctopus PorsCdf PorsCapacity PorsBaseAux PorsModel PorsRadix SingleUpper PorsMonotone
private def g8_16 : Shape := full 19
private def window_g8_16 : ℕ := 0x1f6306000000000000000000000000000000000008d3d6c0000000000000000000000000000000000277c3e80000000000000000000000000000000000af628a000000000000000000000000000000000030691880000000000000000000000

private theorem raw_g8_16 :
    let b : ℕ := 2^161
    let x := b^153
    let z := pack b x (x^(8+1)) g8_16 / x^8
    (z % b^(90+1) % (b-1), z / b^(90+1) % b^(95-90)) =
      (18793937082733727352415553788510208,window_g8_16) := by
  have valueFast :
      FastOctopus.decoded
        (FastOctopus.pack (2^161) ((2^161)^153) (161*153*(8+1)) g8_16)
        161 153 8 90 95 = (18793937082733727352415553788510208,window_g8_16) := by
    simp only [g8_16,FastOctopus.pack_full]
    decide +kernel
  simp only [FastOctopus.pack_eq,FastOctopus.decoded_eq,←pow_mul] at valueFast ⊢
  exact valueFast

private theorem counts_g8_16 (m : ℕ) (lower : 90≤m) (upper : m≤95) :
    count (tree 8 16) 8 m =
      (18793937082733727352415553788510208 + window_g8_16 % (2^161)^(m-90)) % (2^161-1) := by
  have shape : tree 8 16 = g8_16 := rfl
  rw [shape,←correct g8_16 8 m 153 (2^161) (by simp [g8_16,full_height])
    (by omega) (by simp [g8_16,leaves,full_leaves]),readCount,
    SingleCdf.project _ _ 90 95 m (by decide +kernel) lower upper]
  have vals := Prod.mk.inj raw_g8_16
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^161)^(m-90)) % (2^161-1)) vals.1 vals.2

theorem c_8_16_90 : count (tree 8 16) 8 90=18793937082733727352415553788510208 :=
  (counts_g8_16 90 (by decide) (by decide)).trans (by decide +kernel)

theorem c_8_16_94 : count (tree 8 16) 8 94=205886724379025568941566210703556608 :=
  (counts_g8_16 94 (by decide) (by decide)).trans (by decide +kernel)

theorem c_8_16_95 : count (tree 8 16) 8 95=368856360913341826384007936050397184 :=
  (counts_g8_16 95 (by decide) (by decide)).trans (by decide +kernel)



end SplitWitness
