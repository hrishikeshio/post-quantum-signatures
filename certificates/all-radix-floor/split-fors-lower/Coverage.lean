import Affine

namespace SplitForsCorners

structure Point where
  h : ℕ
  k : ℕ
  a : ℕ
  z : ℕ
deriving DecidableEq, Repr

def Below (p q : Point) : Prop := p.h ≤ q.h ∧ p.k ≤ q.k ∧ p.a ≤ q.a ∧ p.z ≤ q.z

instance (p q : Point) : Decidable (Below p q) := inferInstanceAs
  (Decidable (p.h ≤ q.h ∧ p.k ≤ q.k ∧ p.a ≤ q.a ∧ p.z ≤ q.z))

theorem belowTrans {p q r : Point} (hpq : Below p q) (hqr : Below q r) :
    Below p r :=
  ⟨hpq.1.trans hqr.1, hpq.2.1.trans hqr.2.1,
    hpq.2.2.1.trans hqr.2.2.1, hpq.2.2.2.trans hqr.2.2.2⟩

def Covers (ps : List Point) (x : Point) : Prop := ∃ p ∈ ps, Below p x

def raise (b p : Point) : List Point :=
  if Below p b then
    [{p with h := b.h+1}, {p with k := b.k+1},
     {p with a := b.a+1, z := max (b.a+1) p.z}, {p with z := b.z+1}]
  else [p]

theorem raiseCovers {b p x : Point} (hp : Below p x)
    (hx : ¬ Below x b) (haz : x.a ≤ x.z) : Covers (raise b p) x := by
  unfold raise
  split
  next hb =>
    rcases hp with ⟨hh,hk,ha,hz⟩
    simp only [Below] at hx
    by_cases h : x.h ≤ b.h
    · by_cases k : x.k ≤ b.k
      · by_cases a : x.a ≤ b.a
        · have z : b.z+1 ≤ x.z := by omega
          exact ⟨{p with z := b.z+1}, by simp, hh,hk,ha,z⟩
        · have az : b.a+1 ≤ x.a := by omega
          exact ⟨{p with a := b.a+1, z := max (b.a+1) p.z},
            by simp, hh,hk,az,max_le (az.trans haz) hz⟩
      · have kk : b.k+1 ≤ x.k := by omega
        exact ⟨{p with k := b.k+1}, by simp, hh,kk,ha,hz⟩
    · have hh' : b.h+1 ≤ x.h := by omega
      exact ⟨{p with h := b.h+1}, by simp, hh',hk,ha,hz⟩
  next => exact ⟨p,by simp,hp⟩

def coverInsert (ps : List Point) (p : Point) : List Point :=
  if ps.any (fun q => decide (Below q p)) then ps
  else p :: ps.filter (fun q => !decide (Below p q))

theorem insertCovers {ps : List Point} {p x : Point}
    (hx : Covers (p :: ps) x) : Covers (coverInsert ps p) x := by
  obtain ⟨q,hq,hqx⟩ := hx
  simp only [List.mem_cons] at hq
  unfold coverInsert
  split
  next h =>
    rcases hq with rfl | hq
    · obtain ⟨r,hr,hrp⟩ := List.any_eq_true.mp h
      exact ⟨r,hr,belowTrans (of_decide_eq_true hrp) hqx⟩
    · exact ⟨q,hq,hqx⟩
  next =>
    rcases hq with rfl | hq
    · exact ⟨q,by simp,hqx⟩
    · by_cases hpq : Below p q
      · exact ⟨p,by simp,belowTrans hpq hqx⟩
      · exact ⟨q,by simp [hq,hpq],hqx⟩

theorem foldCovers (ys ps : List Point) {x : Point}
    (hx : Covers ps x ∨ Covers ys x) : Covers (ys.foldl coverInsert ps) x := by
  induction ys generalizing ps with
  | nil =>
    simpa [Covers] using hx
  | cons y ys ih =>
    apply ih
    rcases hx with ⟨p,hp,hpx⟩ | ⟨p,hp,hpx⟩
    · exact Or.inl (insertCovers ⟨p,by simp [hp],hpx⟩)
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact Or.inl (insertCovers ⟨p,by simp,hpx⟩)
      · exact Or.inr ⟨p,hp,hpx⟩

def step (top : Point) (ps : List Point) (b : Point) : List Point :=
  ((ps.flatMap (raise b)).filter (fun p => decide (Below p top))).foldl coverInsert []

theorem stepCovers {top b x : Point} {ps : List Point}
    (hp : Covers ps x) (ht : Below x top) (hb : ¬ Below x b) (haz : x.a ≤ x.z) :
    Covers (step top ps b) x := by
  obtain ⟨p,hp,hpx⟩ := hp
  obtain ⟨q,hq,hqx⟩ := raiseCovers hpx hb haz
  apply foldCovers
  exact Or.inr ⟨q,List.mem_filter.mpr
    ⟨List.mem_flatMap.mpr ⟨p,hp,hq⟩,decide_eq_true (belowTrans hqx ht)⟩,hqx⟩

theorem atlasCovers {top x : Point} (boxes ps : List Point)
    (hp : Covers ps x) (ht : Below x top) (hb : ∀ b ∈ boxes, ¬ Below x b)
    (haz : x.a ≤ x.z) : Covers (boxes.foldl (step top) ps) x := by
  induction boxes generalizing ps with
  | nil => exact hp
  | cons b boxes ih =>
    exact ih _ (stepCovers hp ht (hb b (by simp)) haz) (fun p hp => hb p (by simp [hp]))

end SplitForsCorners
