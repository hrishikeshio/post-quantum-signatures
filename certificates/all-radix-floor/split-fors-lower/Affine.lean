import StockFors

namespace SplitForsAffine

open ForsSide.PorsRadix

structure Limb where
  height : ℕ
  length : ℕ
  radix : ℕ
  target : ℕ

def legal (x : Limb) : Prop :=
  0 < x.height ∧ 0 < x.length ∧ 2 ≤ x.radix ∧
  2^128 ≤ x.radix^x.length ∧ 0 < Fintype.card (layer x.radix x.length x.target)

def deficit (x : Limb) := (x.radix-1)*x.length-x.target
def tree (u l w : ℕ) := 2^u*(l*w+2)-1
def work (x : Limb) := tree x.height x.length x.radix + attempts x.radix x.length x.target

theorem volume (x : Limb) (live : 0 < Fintype.card (layer x.radix x.length x.target)) :
    x.radix^x.length ≤ attempts x.radix x.length x.target * Fintype.card (layer x.radix x.length x.target) := by
  rw [Nat.mul_comm]
  apply (ceilDiv_le_iff_le_mul live).mp
  unfold attempts
  rw [Nat.ceilDiv_eq_add_pred_div]

theorem notShort (x : Limb) (ok : legal x) (he : deficit x≤450) (hw : work x≤10000000) :
    19≤x.length := by
  obtain ⟨_,hl,_,cap,live⟩ := ok
  by_contra! short
  have count := layer_bound x.radix x.length x.target hl
  change Fintype.card (layer x.radix x.length x.target) ≤ (x.length+deficit x-1).choose (x.length-1) at count
  have limited := count.trans (Nat.choose_le_choose _ (show x.length+deficit x-1≤x.length+450-1 by omega))
  have swap := Nat.choose_symm (n:=x.length+450-1) (k:=450) (by omega)
  rw [show x.length+450-1-450=x.length-1 by omega] at swap
  rw [swap] at limited
  have cardinality := limited.trans (Nat.choose_le_choose _ (show x.length+450-1≤467 by omega))
  have trial : attempts x.radix x.length x.target≤10000000 := by unfold work at hw; omega
  have bound := (volume x live).trans (Nat.mul_le_mul trial cardinality)
  have fail : 10000000 * Nat.choose 467 450 < 2^128 := by
    rw [Nat.choose_eq_fast_choose]; decide +kernel
  exact (not_lt_of_ge cap) (bound.trans_lt fail)

private def lengthTable : List (ℕ × ℕ) :=
  [(107,419),(85,355),(69,306),(57,268),(48,238),(41,214)]

private def lb (l : ℕ) : ℕ × ℕ := lengthTable[l-19]?.getD (2,0)

private def goodLength (l : ℕ) : Bool :=
  let (r,e) := lb l
  decide (0<e ∧ (r-1)^l<2^128 ∧ 10000000*Nat.fast_choose (l+e-2) (l-1)<r^l)

private theorem lengthChecks (l : ℕ) (lo : 19≤l) (hi : l≤24) : goodLength l=true := by
  interval_cases l <;> decide +kernel

private theorem lengthBounds (x : Limb) (ok : legal x) (lo : 19≤x.length) (hi : x.length≤24)
    (hw : work x≤10000000) : (lb x.length).1≤x.radix ∧ (lb x.length).2≤deficit x := by
  obtain ⟨_,hl,_,cap,live⟩ := ok
  have facts := lengthChecks x.length lo hi
  simp only [goodLength, decide_eq_true_eq, ← Nat.choose_eq_fast_choose] at facts
  obtain ⟨ep,risk,small⟩ := facts
  have radix : (lb x.length).1≤x.radix := by
    by_contra! rb
    exact (not_lt_of_ge cap) ((Nat.pow_le_pow_left (show x.radix≤(lb x.length).1-1 by omega) _).trans_lt risk)
  refine ⟨radix, ?_⟩
  by_contra! excess
  have count := layer_bound x.radix x.length x.target hl
  change Fintype.card (layer x.radix x.length x.target) ≤ (x.length+deficit x-1).choose (x.length-1) at count
  have maxCounts := count.trans (Nat.choose_le_choose _ (show x.length+deficit x-1≤x.length+(lb x.length).2-2 by omega))
  have trial : attempts x.radix x.length x.target≤10000000 := by unfold work at hw; omega
  have bound := (Nat.pow_le_pow_left radix _).trans ((volume x live).trans (Nat.mul_le_mul trial maxCounts))
  exact (not_lt_of_ge bound) small

structure Cell where
  h : ℕ
  k : ℕ
  a : ℕ
  z : ℕ
  words : ℕ
  alpha : ℕ
  beta : ℕ
  gamma : ℤ

def cells : Fin 5 → Cell := ![
  ⟨19,7,18,20,39,857557,961276,13683257⟩,
  ⟨20,7,18,18,38,1688861,100000000,1887290336⟩,
  ⟨21,8,15,20,39,1879245,666805,-2074815⟩,
  ⟨20,8,17,19,38,1562880,100000000,1888550146⟩,
  ⟨22,8,16,20,43,1937261,592912,-4357003⟩]

def fixedWork (c : Cell) := (c.k-1)*(3*2^c.a-1)+1+2*2^c.z
def fixedRaw (c : Cell) := 2+c.h+(c.k-1)*(c.a+1)+4
def byteCount (c : Cell) (length : ℕ) := 40+16*(c.h+(c.k-1)*(c.a+1)+length)
def queryPower (i : Fin 5) : ℕ := if i.val<3 then 16 else 20
def byteCeiling (i : Fin 5) : ℕ := if i.val<3 then 2792 else 2984

private def affine (c : Cell) (u l : ℕ) : ℤ := ((c.alpha*u : ℕ) : ℤ) - ((c.beta*l : ℕ) : ℤ) + c.gamma
private def base (u l : ℕ) := tree u l (lb l).1 + (lb l).1 + 5000*(lb l).2

private def planeChecks (c : Cell) : Bool :=
  (List.range (c.h-1)).all fun i ↦ (List.range (c.words-37)).all fun j ↦
    decide (affine c (i+1) (j+19) ≤ (base (i+1) (j+19) : ℤ))

private theorem exactCheck (i : Fin 5) : planeChecks (cells i)=true := by
  fin_cases i <;> decide +kernel

private theorem onPlane (i : Fin 5) (x : Limb) (ok : legal x)
    (height : x.height< (cells i).h) (lo : 19≤x.length) (hi : x.length+19≤(cells i).words)
    (hw : work x≤10000000) :
    affine (cells i) x.height x.length ≤ (work x + 5000*deficit x : ℕ) := by
  have top : (cells i).words≤43 := by fin_cases i <;> decide
  obtain ⟨wr,er⟩ := lengthBounds x ok lo (by omega) hw
  obtain ⟨hu,hl,width,_,live⟩ := ok
  have rows := List.all_eq_true.mp (exactCheck i) (x.height-1) (List.mem_range.mpr (by omega))
  have row := List.all_eq_true.mp rows (x.length-19) (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq, show x.height-1+1=x.height by omega,
    show x.length-19+19=x.length by omega] at row
  refine row.trans ?_
  exact_mod_cast (by
    unfold base work tree
    have ht := Nat.sub_le_sub_right (Nat.mul_le_mul_left (2^x.height)
      (Nat.add_le_add_right (Nat.mul_le_mul_left x.length wr) 2)) 1
    have hv := radix_le_attempts x.radix x.length x.target (by omega) hl live
    exact Nat.add_le_add (Nat.add_le_add ht (wr.trans hv)) (Nat.mul_le_mul_left 5000 er) :
      base x.height x.length≤work x+5000*deficit x)

/-- Each of the five named cells is infeasible. The theorem does not assert that they exhaust the census. -/
theorem exclude (i : Fin 5) (left right : Limb) (hl : legal left) (hr : legal right)
    (height : left.height+right.height=(cells i).h)
    (length : left.length+right.length≤(cells i).words)
    (signer : work left+work right+fixedWork (cells i)≤10000000)
    (raw : deficit left+deficit right+fixedRaw (cells i)≤450) : False := by
  have lw : work left≤10000000 := by omega
  have rw : work right≤10000000 := by omega
  have low := notShort left hl (by omega) lw
  have high := notShort right hr (by omega) rw
  have l := onPlane i left hl (by have := hr.1; omega) low (by omega) lw
  have r := onPlane i right hr (by have := hl.1; omega) high (by omega) rw
  have both := add_le_add l r
  have len := Nat.mul_le_mul_left (cells i).beta length
  have impossible : ((10000000-fixedWork (cells i) + 5000*(450-fixedRaw (cells i)) : ℕ) : ℤ) <
      (((cells i).alpha*(cells i).h : ℕ) : ℤ) - (((cells i).beta*(cells i).words : ℕ) : ℤ) + 2*(cells i).gamma := by
    fin_cases i <;> decide +kernel
  have uh := congrArg (fun n ↦ (cells i).alpha * n) height
  rw [Nat.mul_add] at uh
  rw [Nat.mul_add] at len
  unfold affine at both
  omega

theorem excludeAtCeiling (i : Fin 5) (left right : Limb) (hl : legal left) (hr : legal right)
    (height : left.height+right.height=(cells i).h)
    (bytes : byteCount (cells i) (left.length+right.length)≤byteCeiling i)
    (signer : work left+work right+fixedWork (cells i)≤10000000)
    (raw : deficit left+deficit right+fixedRaw (cells i)≤450) : False := by
  apply exclude i left right hl hr height _ signer raw
  by_contra! tooMany
  have gap : byteCeiling i < byteCount (cells i) ((cells i).words+1) := by
    fin_cases i <;> decide
  have grows : byteCount (cells i) ((cells i).words+1) ≤
      byteCount (cells i) (left.length+right.length) := by unfold byteCount; omega
  exact (not_lt_of_ge bytes) (gap.trans_le grows)

end SplitForsAffine

#print axioms SplitForsAffine.exclude
#print axioms SplitForsAffine.excludeAtCeiling
