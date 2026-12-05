import Core
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace SplitWitness
open Finset PorsOctopus PorsCdf PorsCapacity PorsBaseAux PorsModel PorsRadix SingleUpper PorsMonotone
structure Layer where
  height : ℕ
  radix : ℕ
  length : ℕ
  target : ℕ

def canonical (x : Layer) : Prop :=
  0<x.height ∧ 2≤x.radix ∧ 0<x.length ∧ x.target≤(x.radix-1)*x.length ∧
    x.radix^(x.length-1)<2^128 ∧ 2^128≤x.radix^x.length

def wordCount (x : Layer) := Fintype.card (PorsRadix.layer x.radix x.length x.target)
def deficit (x : Layer) := (x.radix-1)*x.length-x.target

def workFrom (x : Layer) (n : ℕ) :=
  2^x.height*(x.length*x.radix+2)-1+(x.radix^x.length+n-1)/n

def work (x : Layer) := workFrom x (wordCount x)

def layerGasFrom (x : Layer) (n : ℕ) := 42*workFrom x n+(th x.length-42)*2^x.height

def layerGas (x : Layer) := layerGasFrom x (wordCount x)

def acceptFrom (g k a tries : ℕ) : Prop :=
  100*(g+42*(3*(k*2^a)-1)+96*tries) <
    111*(g+42*(k-1)*(3*2^a-1)+th (k-1)+96*2^a)

def accepts (x y : Layer) (k a m : ℕ) : Prop :=
  0<count (tree k a) k m ∧
    acceptFrom (layerGas x+layerGas y) k a (cost (tree k a) k a m)

def choice (x y : Layer) (k a m : ℕ) : Prop :=
  let start := (k-1)*a-22
  start≤m ∧ m≤start+19 ∧ 0<count (tree k a) k start ∧
  (accepts x y k a m ∨ m=start+19) ∧
    ∀ j, start≤j → j<m → ¬ accepts x y k a j

theorem first (x y : Layer) (k a m : ℕ)
    (lo : (k-1)*a-22≤m) (hi : m≤(k-1)*a-22+19)
    (live : 0<count (tree k a) k ((k-1)*a-22))
    (accept : accepts x y k a m) (prior : ¬ accepts x y k a (m-1)) :
    choice x y k a m := by
  refine ⟨lo,hi,live,Or.inl accept,?_⟩
  intro j _ jhi ok
  have hj : j≤m-1 := by omega
  have hc := SingleCdf.earlier hj ok.1
  refine prior ⟨ok.1.trans_le (counts_mono _ _ hj),?_⟩
  unfold acceptFrom at *
  have h := ok.2
  unfold acceptFrom at h
  omega

def sourceExecution (ops : ℕ) : ℕ :=
  let n := 361175811518324500+1942041884816754*ops
  let d := 10000000000000
  let base := n/d
  let remain := n%d
  base + if 2*remain>d ∨ (2*remain=d ∧ base%2=1) then 1 else 0

def charge (bytes ops : ℕ) := max (40*bytes) (16*bytes+sourceExecution ops)

def heightOf (k a t : ℕ) : Prop := k*2^a≤2^t ∧ (t=0 ∨ 2^(t-1)<k*2^a)

def clippedRisk (q h k a : ℕ) : ℚ :=
  let t := k*2^a
  average q (1/(2:ℚ)^h) (fun r ↦ ((min (r*k) t).choose k : ℚ)) / t.choose k

structure Fits (q k a m t : ℕ) (x y : Layer) (n₁ n₂ b s v ops g : ℕ) : Prop where
  layerOne : canonical x
  layerTwo : canonical y
  countOne : wordCount x=n₁
  countTwo : wordCount y=n₂
  countOnePositive : 0<n₁
  countTwoPositive : 0<n₂
  chosen : choice x y k a m
  safe : clippedRisk q (x.height+y.height) k a≤1/(2:ℚ)^128
  populationHeight : heightOf k a t
  byteSize : 40+16*(x.height+y.height+k+m+x.length+y.length)=b
  signerWork : work x+work y+(3*(k*2^a)-1)+2*cost (tree k a) k a m=s
  signerCap : s≤10000000
  rawHashes : 1+x.height+y.height+k+m+4+deficit x+deficit y=v
  rawCap : v≤450
  operations : v+m+5*t+26=ops
  gas : charge b ops=g

private theorem geometric (B w : ℕ) (hb : 1<B) :
    (∑ d : Fin w, B^d.val)=(B^w-1)/(B-1) := by
  rw [Fin.sum_univ_eq_sum_range (fun d ↦ B^d) w]
  have scaled (n : ℕ) : (∑ d ∈ Finset.range n, B^d)*(B-1)=B^n-1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,Nat.add_mul,ih,pow_succ,Nat.mul_sub_left_distrib,Nat.mul_one]
      have hlo : 0<B^n := by positivity
      have hhi : B^n≤B^n*B := Nat.le_mul_of_pos_right _ (by omega)
      omega
  rw [←scaled w,Nat.mul_div_cancel _ (by omega)]

private theorem word (x : Layer) (radix : x.radix^x.length<2^160-1) :
    wordCount x =
      ((((2^160)^x.radix-1)/(2^160-1))^x.length / (2^160)^x.target %
        (2^160)) % (2^160-1) := by
  change GasWitness.words x.radix x.length x.target = _
  rw [GasWitness.wordValue _ _ _ radix, geometric _ _ (by decide)]

def q16left : Layer := ⟨12,24,28,480⟩
def q16right : Layer := ⟨12,24,28,481⟩
def q20left : Layer := ⟨11,24,28,481⟩
def q20right : Layer := ⟨12,20,30,423⟩

theorem w16l : wordCount q16left=267430424425333060053132225839458 :=
  (word q16left (by decide)).trans (by decide +kernel)
theorem w16r : wordCount q16right=233704037048969705853265481527768 :=
  (word q16right (by decide)).trans (by decide +kernel)
theorem w20l : wordCount q20left=233704037048969705853265481527768 := w16r
theorem w20r : wordCount q20right=593905110425509510865108074541600 :=
  (word q20right (by decide)).trans (by decide +kernel)


end SplitWitness
