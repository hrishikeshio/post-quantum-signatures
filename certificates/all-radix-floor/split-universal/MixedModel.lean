import SplitShape
import ResidualCore
import PorsGeometry

namespace MixedSignature

open Finset
open SplitShape (Layer)
open SplitForsAffine (Limb)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

structure Profile where
  d : ℕ
  k : ℕ
  a : ℕ
  m : ℕ
  x : Fin d → Layer

def height (p : Profile) := ∑ i, (p.x i).u
def bytes (p : Profile) := 32+4*p.d+16*(height p+p.k+p.m+∑ i, (p.x i).l)
def trials (p : Profile) (m : ℕ) := PorsModel.cost (PorsModel.tree p.k p.a) p.k p.a m
def few (p : Profile) := 3*(p.k*2^p.a)-1
noncomputable def work (p : Profile) := ∑ i, SplitShape.work (p.x i)
def raw (p : Profile) := 1+p.k+p.m+height p+2*p.d+∑ i, SplitShape.deficit (p.x i)
noncomputable def gas (p : Profile) :=
  42*work p+∑ i, SplitPorsOther.shift (p.x i).u (p.x i).l
noncomputable def accepts (p : Profile) (m : ℕ) : Prop :=
  0<PorsCdf.count (PorsModel.tree p.k p.a) p.k m ∧
  100*(gas p+42*few p+96*trials p m)<111*(gas p+SplitPorsOther.reference p.k p.a)
noncomputable def choice (p : Profile) : Prop :=
  let lo := MixedPorsGeometry.start p.k p.a
  lo≤p.m ∧ p.m≤lo+19 ∧ 0<PorsCdf.count (PorsModel.tree p.k p.a) p.k lo ∧
  (accepts p p.m ∨ p.m=lo+19) ∧ ∀ j, lo≤j → j<p.m → ¬accepts p j

structure Feasible (high : Bool) (p : Profile) : Prop where
  depth : 0<p.d
  trees : 0<p.k
  leaves : 0<p.a
  each : ∀ i, SplitShape.valid (p.x i)
  safe : PorsOrder.expectation (if high then 20 else 16) (height p) p.k p.a ≤ 1/(2:ℚ)^128
  chosen : choice p
  signer : work p+few p+2*trials p p.m≤10000000
  verifier : raw p≤450

def lift (x : Layer) : Limb := ⟨x.u,x.l,x.w,x.s⟩
def layers (p : Profile) := List.ofFn (fun i ↦ lift (p.x i))

theorem legalLift (x : Layer) (valid : SplitShape.valid x) : SplitForsAffine.legal (lift x) := by
  exact ⟨valid.1,valid.2.2.1,valid.2.1,valid.2.2.2.1,valid.2.2.2.2⟩

theorem sumLift (p : Profile) (g : Limb → ℕ) :
    SplitForsGeometry.total g (layers p) = ∑ i, g (lift (p.x i)) := by
  simp only [SplitForsGeometry.total,layers,List.map_ofFn,List.sum_ofFn,Function.comp_apply]

theorem lengths (p : Profile) : (layers p).length = p.d := by simp [layers]
theorem heights (p : Profile) : SplitForsGeometry.total Limb.height (layers p) = height p := sumLift _ _
theorem deficits (p : Profile) :
    SplitForsGeometry.total SplitForsAffine.deficit (layers p) = ∑ i, SplitShape.deficit (p.x i) := sumLift _ _
theorem works (p : Profile) : SplitForsGeometry.total SplitForsAffine.work (layers p) = work p := sumLift _ _
theorem shifts (p : Profile) :
    SplitForsGeometry.total (fun x ↦ SplitPorsOther.shift x.height x.length) (layers p) =
      ∑ i, SplitPorsOther.shift (p.x i).u (p.x i).l := sumLift _ _
theorem sizes (p : Profile) : MixedPorsGeometry.bytes (layers p) p.k p.m = bytes p := by
  simp only [MixedPorsGeometry.bytes,bytes,lengths,sumLift,lift,height]

theorem trialsPositive (p : Profile) (chosen : choice p) : 0<trials p p.m := by
  let c := PorsCdf.count (PorsModel.tree p.k p.a) p.k p.m
  let n := PorsBaseAux.binom (p.k*2^p.a) p.k
  have live : 0<c := lt_of_lt_of_le chosen.2.2.1 (PorsBaseAux.counts_mono _ _ chosen.1)
  have npos : 0<n := by
    rw [show n=(p.k*2^p.a).choose p.k by rw [Nat.choose_eq_descFactorial_div_factorial];rfl]
    exact Nat.choose_pos (Nat.le_mul_of_pos_right _ (by positivity))
  change 0<(n+c-1)/c
  rw [show n+c-1=n-1+c by omega,Nat.add_div_right _ live]
  exact Nat.zero_lt_succ _

theorem limits {high p} (f : Feasible high p) (cut : bytes p ≤ MixedPorsGeometry.cap high) :
    MixedPorsGeometry.Limits high (layers p) p.k p.a p.m (trials p p.m) := by
  refine ⟨List.length_pos_iff.mp (by rw [lengths]; exact f.depth),?_,f.trees,f.leaves,
    trialsPositive _ f.chosen,⟨f.chosen.1,f.chosen.2.1⟩,(sizes _).le.trans cut,?_,?_⟩
  · intro x mem
    obtain ⟨i,_,rfl⟩ := List.mem_ofFn.mp mem
    exact legalLift _ (f.each i)
  · rw [heights,lengths,deficits]
    have h := f.verifier
    unfold raw at h
    omega
  · rw [works]
    have h := f.signer
    unfold few at h
    unfold MixedPorsGeometry.base
    omega

end MixedSignature
