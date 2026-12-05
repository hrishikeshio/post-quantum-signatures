import Geometry
import CornerProof

namespace SplitForsLower

open SplitForsGeometry SplitForsAffine
open SplitForsCorners (Point Below initial maximum)

private theorem mustBeCovered {high xs k a z} (f : Fits high xs k a z) (two : 2≤k) :
    SplitForsRisk.covered high (total Limb.height xs) k a z := by
  let d := xs.length
  let p : Point := ⟨total Limb.height xs,k,a,z⟩
  obtain ⟨positive,dCap,aCap,zCap,lens,hLow,hUpper⟩ := finiteBounds f
  have hInit : Below (initial d) p :=
    ⟨hLow,two,f.positiveA,Nat.le_trans f.positiveA f.grinding⟩
  have nodeBound : 2*(k-1) ≤ nodes k a := by
    simpa [nodes, Nat.mul_comm] using Nat.mul_le_mul_left (k-1) (show 2 ≤ a+1 by have := f.positiveA; omega)
  have b := f.byteCap
  unfold bytes at b
  have kCap : k≤((ceiling high-32-4*d)/16-20*d)/2+1 := by dsimp [d]; omega
  have hTop : Below p (maximum (ceiling high) d) := ⟨hUpper,kCap,aCap,zCap⟩
  have height (x : Limb) (mem : x∈xs) : 1≤x.height ∧ x.height≤15 := by
    obtain ⟨len,e,w⟩ := localCaps f x mem
    exact ⟨(f.valid x mem).1,(perLayer x (f.valid x mem) len e w).2.1⟩
  have lengths (x : Limb) (mem : x∈xs) : 19≤x.length := by
    obtain ⟨len,e,w⟩ := localCaps f x mem
    exact (perLayer x (f.valid x mem) len e w).1
  have cost (x : Limb) (mem : x∈xs) (t : ℕ) :
      SplitForsCorners.weakCost t x.height x.length ≤ work x+t*deficit x := by
    obtain ⟨len,e,w⟩ := localCaps f x mem
    exact tilted t x (f.valid x mem) len e w
  have bytes' : 32+4*d+16*(p.h+SplitForsCorners.nodes p+(xs.map Limb.length).sum)≤ceiling high := by
    simpa only [p,d,SplitForsCorners.nodes,nodes,total,Nat.add_comm] using b
  have raw' : SplitForsCorners.scaffold d p+(xs.map deficit).sum≤450 := f.rawCap
  have sign' : SplitForsCorners.few p+(xs.map work).sum≤10000000 := by
    have cap := f.signCap
    dsimp [SplitForsCorners.few,p]
    unfold signer total at cap
    omega
  by_contra bad
  have none : ∀ b ∈ SplitForsRisk.boxes high, ¬b.dominates p.h p.k p.a p.z :=
    fun b mem dom ↦ bad ⟨b,mem,dom⟩
  cases high
  · exact SplitForsCorners.exclude16 positive dCap hInit hTop f.grinding none rfl rfl
      height lengths bytes' raw' sign' cost
  · exact SplitForsCorners.exclude20 positive dCap hInit hTop f.grinding none rfl rfl
      height lengths bytes' raw' sign' cost

/-- Any full-word nonuniform FORS+C signature satisfying the two work budgets
    and no larger than the PORS winner fails both study occupancy predicates. -/
theorem exclusion (high : Bool) (xs : List Limb) (k a z : ℕ) (f : Fits high xs k a z) :
    (2:ℚ)^z < ForsSide.ForsRisk.risk (2^(SplitForsRisk.power high)) (total Limb.height xs) k a * 2^128 ∧
    1/(2:ℚ)^128 < StockFors.risk (2^(SplitForsRisk.power high)) (total Limb.height xs) k a := by
  by_cases one : k=1
  · subst k
    exact ⟨oneEffective _ f,oneStock _ (by positivity) f⟩
  · have two : 2≤k := by have := f.positiveK; omega
    have c := mustBeCovered f two
    exact ⟨SplitForsRisk.effective high _ _ _ _ c,SplitForsRisk.stock high _ _ _ _ two f.grinding c⟩

end SplitForsLower

#print axioms SplitForsLower.exclusion
