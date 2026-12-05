import StockFors

namespace SplitForsRisk

open ForsSide.ForsRisk

structure Box where
  height : ℕ
  trees : ℕ
  depth : ℕ
  zeros : ℕ
  terms : List ℕ

def Box.dominates (b : Box) (h k a z : ℕ) : Prop :=
  h ≤ b.height ∧ k ≤ b.trees ∧ a ≤ b.depth ∧ z ≤ b.zeros

def Box.valid (b : Box) (p : ℕ) : Bool :=
  decide (1 < 2^b.height) && decide (2 ≤ 2^b.depth) &&
  b.terms.all (fun r ↦ decide (r ≤ 2^p)) &&
  decide (2^512 * 2^b.zeros < testSum (2^512) p b.height b.trees b.depth b.terms.toFinset * 2^128)

private theorem sound (p h k a z : ℕ) (b : Box) (dom : b.dominates h k a z)
    (valid : b.valid p = true) : (2:ℚ)^z < risk (2^p) h k a * 2^128 := by
  simp only [Box.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨hh,ha⟩,rs⟩,tested⟩ := valid
  obtain ⟨leH,leK,leA,leZ⟩ := dom
  have bound := at_list p b.height b.trees b.depth b.zeros b.terms hh ha rs tested
  exact (pow_le_pow_right₀ (by norm_num) leZ).trans_lt
    (bound.trans_le (mul_le_mul_of_nonneg_right (risk_antitone leH leK leA) (by positivity)))

def boxes16 : List Box := [
  ⟨50,9,9,22,[1, 2]⟩,
  ⟨44,40,2,22,[1, 2]⟩,
  ⟨46,5,19,22,[1, 2]⟩,
  ⟨42,17,5,22,[1, 2]⟩,
  ⟨15,77,4,22,[17]⟩,
  ⟨51,72,1,22,[1, 2]⟩,
  ⟨31,25,4,22,[2]⟩,
  ⟨38,7,14,22,[1, 2]⟩,
  ⟨14,23,8,22,[14, 15, 16, 17]⟩,
  ⟨34,12,8,22,[1, 2]⟩,
  ⟨24,19,6,22,[2, 3, 4]⟩,
  ⟨13,15,11,22,[17]⟩,
  ⟨33,33,3,22,[2]⟩,
  ⟨13,11,14,22,[14, 15, 16, 17]⟩,
  ⟨24,10,11,22,[1, 2, 3]⟩,
  ⟨32,6,18,22,[1, 2]⟩,
  ⟨31,8,13,22,[1, 2]⟩,
  ⟨26,15,7,22,[2]⟩,
  ⟨51,4,20,22,[1]⟩,
  ⟨13,8,18,22,[13]⟩,
  ⟨24,12,9,22,[2]⟩,
  ⟨20,29,5,22,[5, 6]⟩,
  ⟨26,7,16,22,[1, 2]⟩,
  ⟨9,10,18,22,[136]⟩,
  ⟨14,12,12,22,[11]⟩,
  ⟨15,9,15,22,[6]⟩,
  ⟨23,11,10,22,[2]⟩,
  ⟨23,14,8,22,[2, 3]⟩,
  ⟨24,8,14,22,[1, 2]⟩,
  ⟨26,9,12,22,[1, 2]⟩,
  ⟨14,16,10,22,[12, 13, 14]⟩,
  ⟨17,10,13,21,[3, 4, 5, 6]⟩,
  ⟨18,7,18,21,[2, 3]⟩,
  ⟨20,8,15,21,[2, 3]⟩,
  ⟨21,7,17,22,[1, 2, 3]⟩,
  ⟨21,9,13,21,[2, 3]⟩,
  ⟨22,6,20,22,[1, 2]⟩,
  ⟨29,17,6,21,[1, 2]⟩,
  ⟨12,9,17,22,[22]⟩,
  ⟨15,8,17,22,[5, 6, 7]⟩,
  ⟨21,8,15,19,[1, 2]⟩,
  ⟨25,10,11,20,[1, 2]⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem checked16 : boxes16.all (·.valid 16) = true := by decide +kernel

def boxes20 : List Box := [
  ⟨53,13,6,22,[1]⟩,
  ⟨50,5,19,22,[1, 2]⟩,
  ⟨42,47,2,22,[2]⟩,
  ⟨14,79,7,22,[94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104]⟩,
  ⟨46,21,4,22,[1, 2]⟩,
  ⟨42,8,12,22,[1, 2]⟩,
  ⟨48,83,1,22,[2]⟩,
  ⟨24,29,5,22,[5, 6]⟩,
  ⟨14,19,12,22,[71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88]⟩,
  ⟨36,11,9,22,[1, 2]⟩,
  ⟨32,17,6,22,[2]⟩,
  ⟨36,6,18,22,[1, 2]⟩,
  ⟨32,39,3,22,[3]⟩,
  ⟨13,11,17,22,[137]⟩,
  ⟨24,15,8,22,[3]⟩,
  ⟨30,7,16,22,[1, 2]⟩,
  ⟨22,20,7,22,[5, 6]⟩,
  ⟨23,10,12,22,[3]⟩,
  ⟨35,14,7,22,[1, 2]⟩,
  ⟨52,6,15,21,[1, 2]⟩,
  ⟨23,12,10,22,[3]⟩,
  ⟨31,9,12,21,[1, 2]⟩,
  ⟨14,9,19,22,[70, 71, 72, 73]⟩,
  ⟨28,8,14,22,[1, 2]⟩,
  ⟨22,7,18,21,[2, 3]⟩,
  ⟨17,11,14,22,[14, 15, 16, 17]⟩,
  ⟨19,8,17,22,[5, 6, 7]⟩,
  ⟨22,14,9,22,[4]⟩,
  ⟨24,9,13,22,[2]⟩,
  ⟨24,8,15,21,[2, 3]⟩,
  ⟨24,11,11,20,[2, 3]⟩,
  ⟨32,7,16,20,[1, 2]⟩,
  ⟨37,10,10,21,[1, 2]⟩,
  ⟨46,5,20,22,[1, 2]⟩,
  ⟨12,12,17,22,[266]⟩,
  ⟨20,10,13,22,[5]⟩,
  ⟨21,8,16,22,[3, 4, 5]⟩,
  ⟨25,7,17,22,[1, 2, 3]⟩,
  ⟨25,27,5,22,[4]⟩,
  ⟨28,12,9,22,[2]⟩,
  ⟨18,9,16,21,[7, 8, 9, 10, 11]⟩,
  ⟨20,7,19,21,[3, 4, 5]⟩,
  ⟨20,8,17,18,[4, 5, 6]⟩,
  ⟨21,9,14,22,[4]⟩,
  ⟨21,12,11,21,[4, 5, 6]⟩,
  ⟨22,8,16,19,[2, 3, 4]⟩,
  ⟨22,9,14,20,[3, 4]⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem checked20 : boxes20.all (·.valid 20) = true := by decide +kernel

def boxes (high : Bool) := if high then boxes20 else boxes16
def power (high : Bool) : ℕ := if high then 20 else 16
def covered (high : Bool) (h k a z : ℕ) := ∃ b ∈ boxes high, b.dominates h k a z

/-- A coordinatewise covered geometry fails even the effective FORS+C test.
    All h,k,a,z are free variables. The census separately establishes coverage. -/
theorem effective (high : Bool) (h k a z : ℕ) (c : covered high h k a z) :
    (2:ℚ)^z < risk (2^(power high)) h k a * 2^128 := by
  obtain ⟨b,mem,dom⟩ := c
  apply sound _ _ _ _ _ b dom
  have check : (boxes high).all (·.valid (power high)) = true := by
    cases high
    · exact checked16
    · exact checked20
  exact List.all_eq_true.mp check b mem

theorem stock (high : Bool) (h k a z : ℕ) (two : 2≤k) (grind : a≤z)
    (c : covered high h k a z) : 1/(2:ℚ)^128 < StockFors.risk (2^(power high)) h k a := by
  by_contra! safe
  exact (not_lt_of_ge (StockFors.stock_implies_deployment _ _ _ _ _ two grind safe))
    (effective high h k a z c)

end SplitForsRisk

#print axioms SplitForsRisk.effective
#print axioms SplitForsRisk.stock
