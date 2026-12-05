import CornerTable
import Cone

namespace SplitForsCorners

open SplitForsAffine

theorem exclude16 {d : ℕ} {p : Point} {xs : List Limb}
    (dpos : 1 ≤ d) (dmax : d ≤ 8)
    (hi : Below (initial d) p) (ht : Below p (maximum 2792 d))
    (haz : p.a ≤ p.z)
    (uncovered : ∀ b ∈ SplitForsRisk.boxes16, ¬b.dominates p.h p.k p.a p.z)
    (hd : xs.length = d) (hh : (xs.map Limb.height).sum = p.h)
    (height : ∀ x ∈ xs, 1 ≤ x.height ∧ x.height ≤ 15)
    (length : ∀ x ∈ xs, 19 ≤ x.length)
    (bytes : 32+4*d+16*(p.h+nodes p+(xs.map Limb.length).sum) ≤ 2792)
    (raw : scaffold d p+(xs.map deficit).sum ≤ 450)
    (sign : few p+(xs.map work).sum ≤ 10000000)
    (cost : ∀ x ∈ xs, ∀ tilt, weakCost tilt x.height x.length ≤ work x+tilt*deficit x) :
    False := by
  obtain ⟨c,hc,hcp⟩ := compatibleCovers hi ht haz uncovered (covered16 d dpos dmax)
  exact excludesCorner (List.all_eq_true.mp (checked16 d dpos dmax) c hc)
    hcp hd hh height length bytes raw sign cost

theorem exclude20 {d : ℕ} {p : Point} {xs : List Limb}
    (dpos : 1 ≤ d) (dmax : d ≤ 9)
    (hi : Below (initial d) p) (ht : Below p (maximum 2984 d))
    (haz : p.a ≤ p.z)
    (uncovered : ∀ b ∈ SplitForsRisk.boxes20, ¬b.dominates p.h p.k p.a p.z)
    (hd : xs.length = d) (hh : (xs.map Limb.height).sum = p.h)
    (height : ∀ x ∈ xs, 1 ≤ x.height ∧ x.height ≤ 15)
    (length : ∀ x ∈ xs, 19 ≤ x.length)
    (bytes : 32+4*d+16*(p.h+nodes p+(xs.map Limb.length).sum) ≤ 2984)
    (raw : scaffold d p+(xs.map deficit).sum ≤ 450)
    (sign : few p+(xs.map work).sum ≤ 10000000)
    (cost : ∀ x ∈ xs, ∀ tilt, weakCost tilt x.height x.length ≤ work x+tilt*deficit x) :
    False := by
  obtain ⟨c,hc,hcp⟩ := compatibleCovers hi ht haz uncovered (covered20 d dpos dmax)
  exact excludesCorner (List.all_eq_true.mp (checked20 d dpos dmax) c hc)
    hcp hd hh height length bytes raw sign cost

#print axioms exclude16
#print axioms exclude20

end SplitForsCorners
