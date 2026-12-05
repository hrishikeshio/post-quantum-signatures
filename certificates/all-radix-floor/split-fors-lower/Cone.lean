import CornerCore

namespace SplitForsCorners

open SplitForsAffine

theorem nodesMono {p x : Point} (h : Below p x) : nodes p ≤ nodes x :=
  Nat.mul_le_mul (Nat.sub_le_sub_right h.2.1 1) (Nat.add_le_add_right h.2.2.1 1)

theorem fewMono {p x : Point} (h : Below p x) : few p ≤ few x := by
  have ha : 2^p.a ≤ 2^x.a := Nat.pow_le_pow_right (by decide) h.2.2.1
  have hz : 2^p.z ≤ 2^x.z := Nat.pow_le_pow_right (by decide) h.2.2.2
  have hprod := Nat.mul_le_mul (Nat.sub_le_sub_right h.2.1 1)
    (Nat.sub_le_sub_right (Nat.mul_le_mul_left 3 ha) 1)
  unfold few
  omega

theorem sumLengths (xs : List Limb) (h : ∀ x ∈ xs, 19 ≤ x.length) :
    19*xs.length ≤ (xs.map Limb.length).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hy := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem singleLength {x : Limb} (xs : List Limb) (hx : x ∈ xs)
    (h : ∀ y ∈ xs, 19 ≤ y.length) :
    x.length + 19*(xs.length-1) ≤ (xs.map Limb.length).sum := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    have hy := h y (by simp)
    have hs : ∀ z ∈ ys, 19 ≤ z.length := fun z hz => h z (by simp [hz])
    rcases List.mem_cons.mp hx with rfl | hx
    · have := sumLengths ys hs
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
    · have := ih hx hs
      have hne : 0 < ys.length := by
        cases ys <;> simp_all
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

theorem sumPlanes (xs : List Limb) (tilt alpha beta : ℕ) (gamma : ℤ)
    (plane : ∀ x ∈ xs,
      (alpha:ℤ)*x.height-(beta:ℤ)*x.length+gamma ≤
        (work x : ℤ)+tilt*(deficit x)) :
    (alpha:ℤ)*(xs.map Limb.height).sum-(beta:ℤ)*(xs.map Limb.length).sum+
        xs.length*gamma ≤ (xs.map work).sum+tilt*((xs.map deficit).sum) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := plane x (by simp)
    have hy := ih (fun y hy => plane y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [hx,hy]

theorem excludesCorner {size d : ℕ} {c : Certificate} {p : Point} {xs : List Limb}
    (hc : valid size d c = true) (hp : Below c.point p)
    (hd : xs.length = d) (hh : (xs.map Limb.height).sum = p.h)
    (height : ∀ x ∈ xs, 1 ≤ x.height ∧ x.height ≤ 15)
    (length : ∀ x ∈ xs, 19 ≤ x.length)
    (bytes : 32+4*d+16*(p.h+nodes p+(xs.map Limb.length).sum) ≤ size)
    (raw : scaffold d p+(xs.map deficit).sum ≤ 450)
    (sign : few p+(xs.map work).sum ≤ 10000000)
    (cost : ∀ x ∈ xs, ∀ tilt, weakCost tilt x.height x.length ≤ work x+tilt*deficit x) :
    False := by
  have hn := nodesMono hp
  have hf := fewMono hp
  have hheight := hp.1
  have hs : scaffold d c.point ≤ scaffold d p := by unfold scaffold; omega
  have hwidth := sumLengths xs length
  cases c with
  | trivial q =>
    change q.h ≤ p.h at hheight
    change nodes q ≤ nodes p at hn
    change few q ≤ few p at hf
    change scaffold d q ≤ scaffold d p at hs
    simp only [valid, decide_eq_true_eq] at hc
    rcases hc with h | h | h <;> omega
  | affine q tilt alpha beta gamma =>
    change q.h ≤ p.h at hheight
    change nodes q ≤ nodes p at hn
    change few q ≤ few p at hf
    change scaffold d q ≤ scaffold d p at hs
    have hl : (xs.map Limb.length).sum ≤ lenCap size d q := by
      unfold lenCap
      omega
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hclear,Hall⟩ := hc
    have layerLower (x : Limb) (hx : x ∈ xs) :
        (alpha:ℤ)*x.height-(beta:ℤ)*x.length+gamma ≤
          (work x : ℤ)+tilt*(deficit x) := by
      have hu := height x hx
      have hL := length x hx
      have hsmall := singleLength xs hx length
      rw [hd] at hsmall
      have Hstep := List.all_eq_true.mp Hall (x.height-1) (List.mem_range.mpr (by omega))
      have Lstep := List.all_eq_true.mp Hstep (x.length-19) (List.mem_range.mpr (by omega))
      have hu' : x.height-1+1 = x.height := by omega
      have hl' : x.length-19+19 = x.length := by omega
      rw [hu',hl'] at Lstep
      have hcost := cost x hx tilt
      have low := of_decide_eq_true Lstep
      have hcost' : (weakCost tilt x.height x.length : ℤ) ≤
          (work x : ℤ)+tilt*(deficit x) := by exact_mod_cast hcost
      have hu'' : (↑(x.height-1) : ℤ)+1 = x.height := by exact_mod_cast hu'
      have hl'' : (↑(x.length-19) : ℤ)+19 = x.length := by exact_mod_cast hl'
      rw [hu'',hl''] at low
      exact low.trans hcost'
    have hsum := sumPlanes xs tilt alpha beta gamma layerLower
    rw [hh,hd] at hsum
    have lowerH : (alpha:ℤ)*q.h ≤ (alpha:ℤ)*p.h :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hheight) (by positivity)
    have lowerL : (beta:ℤ)*(xs.map Limb.length).sum ≤ (beta:ℤ)*lenCap size d q :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by positivity)
    have upperSign : (xs.map work).sum ≤ 10000000 - few q := by omega
    have upperRaw : (xs.map deficit).sum ≤ 450-scaffold d q := by omega
    have cap : (xs.map work).sum + tilt*(xs.map deficit).sum ≤ upper size d tilt q :=
      Nat.add_le_add upperSign (Nat.mul_le_mul_left tilt upperRaw)
    have cap' : (↑((xs.map work).sum) : ℤ)+tilt*((xs.map deficit).sum)
        ≤ ↑(upper size d tilt q) := by exact_mod_cast cap
    linarith

end SplitForsCorners
