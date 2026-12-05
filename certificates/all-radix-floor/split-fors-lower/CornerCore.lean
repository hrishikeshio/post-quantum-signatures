import Coverage
import RiskAtlas
import WordTable

namespace SplitForsCorners

open SplitForsAffine
open SplitForsGeometry (weakWord)

inductive Certificate where
  | trivial (p : Point)
  | affine (p : Point) (tilt alpha beta : ℕ) (gamma : ℤ)

def Certificate.point : Certificate → Point
  | .trivial p => p
  | .affine p _ _ _ _ => p

def nodes (p : Point) := (p.k-1)*(p.a+1)
def few (p : Point) := (p.k-1)*(3*2^p.a-1)+1+2*2^p.z
def scaffold (d : ℕ) (p : Point) := 2+p.h+nodes p+2*d
def lenCap (size d : ℕ) (p : Point) := (size-32-4*d)/16-p.h-nodes p
def upper (size d tilt : ℕ) (p : Point) :=
  10000000 - few p + tilt*(450-scaffold d p)

def weakCost (tilt u l : ℕ) := tree u l (weakWord l).1 + tilt*(weakWord l).2

def valid (size d : ℕ) : Certificate → Bool
  | .trivial p => decide (size < 32+4*d+16*(p.h+nodes p+19*d) ∨
      450 < scaffold d p ∨ 10000000 < few p)
  | .affine p tilt alpha beta gamma =>
    decide ((upper size d tilt p : ℤ) < (alpha:ℤ)*p.h-(beta:ℤ)*lenCap size d p+d*gamma) &&
      (List.range 15).all (fun du =>
        (List.range (lenCap size d p-19*(d-1)-19+1)).all (fun dl =>
          decide ((alpha:ℤ)*(du+1)-(beta:ℤ)*(dl+19)+gamma ≤
            (weakCost tilt (du+1) (dl+19) : ℤ))))

def fromBox (b : SplitForsRisk.Box) : Point := ⟨b.height,b.trees,b.depth,b.zeros⟩

def initial (d : ℕ) : Point := ⟨d,2,1,1⟩
def maximum (size d : ℕ) : Point := ⟨15*d, ((size-32-4*d)/16-20*d)/2+1,22,22⟩

def compatible (size d : ℕ) (boxes : List SplitForsRisk.Box) (rows : List Certificate) : Bool :=
  (((boxes.map fromBox).foldl (step (maximum size d)) [initial d]).all (fun p =>
    rows.any (fun c => decide (Below c.point p))))

theorem compatibleCovers {size d : ℕ} {boxes : List SplitForsRisk.Box}
    {rows : List Certificate} {x : Point} (hi : Below (initial d) x)
    (ht : Below x (maximum size d)) (haz : x.a ≤ x.z)
    (hb : ∀ b ∈ boxes, ¬b.dominates x.h x.k x.a x.z)
    (hc : compatible size d boxes rows = true) :
    ∃ c ∈ rows, Below c.point x := by
  obtain ⟨p,hp,hpx⟩ := atlasCovers (boxes.map fromBox) [initial d] ⟨_,by simp,hi⟩ ht
    (by
      intro p hp
      obtain ⟨b,hb',rfl⟩ := List.mem_map.mp hp
      exact hb b hb') haz
  obtain ⟨c,hr,hcp⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc p hp)
  exact ⟨c,hr,belowTrans (of_decide_eq_true hcp) hpx⟩

end SplitForsCorners
