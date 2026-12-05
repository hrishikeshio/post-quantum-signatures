import SplitQ16Geometry

namespace SplitQ16Fixed
open Finset
open SplitShape (Layer valid work deficit)

def trialCount (m : ℕ) := PorsModel.cost (PorsModel.tree 9 13) 9 13 m

noncomputable def hyperGas (d : ℕ) (x : Fin d → Layer) :=
  42*(∑ i, work (x i)) + ∑ i, SplitQ16Geometry.adjust (x i).u (x i).l

noncomputable def accepts (d : ℕ) (x : Fin d → Layer) (m : ℕ) : Prop :=
  0<PorsCdf.count (PorsModel.tree 9 13) 9 m ∧
    100*(hyperGas d x+42*221183+96*trialCount m) <
      111*(hyperGas d x+9043692)

noncomputable def choice (d : ℕ) (x : Fin d → Layer) (m : ℕ) : Prop :=
  82≤m ∧ m≤101 ∧ 0<PorsCdf.count (PorsModel.tree 9 13) 9 82 ∧
    (accepts d x m ∨ m=101) ∧ (∀ j, 82≤j → j<m → ¬accepts d x j)

noncomputable def feasible (b : ℕ) : Prop :=
  ∃ d m : ℕ, ∃ x : Fin d → Layer, 0<d ∧ (∀ i, valid (x i)) ∧
    PorsOrder.expectation 16 (∑ i, (x i).u) 9 13≤1/(2:ℚ)^128 ∧ choice d x m ∧
    (∑ i, work (x i))+221183+2*trialCount m≤10000000 ∧
    1 +9+m+(∑ i, (x i).u)+2*d+∑ i, deficit (x i)≤450 ∧
    32+4*d+16*((∑ i, (x i).u) +9+m+∑ i, (x i).l)=b

private theorem trials (m : ℕ) (lo : 82≤m) (hi : m≤101) :
    trialCount m=SplitQ16Geometry.tries m := SplitQ16Counts.exactTries m lo hi

private theorem dismiss (m : ℕ) (x y : Layer) (hx : valid x) (hy : valid y)
    (ord : x.u≤y.u) (yt : y.u≤21) (height : 24≤x.u+y.u ∧ x.u+y.u≤42)
    (hm : 82≤m ∧ m≤101)
    (bytes : 40+16*(x.l+y.l+(x.u+y.u) +9+m)<2792)
    (raw : 1+(x.u+y.u) +9+m+4+deficit x+deficit y≤450)
    (signed : work x+work y+SplitQ16Geometry.few m≤10000000)
    (qualify : SplitQ16Geometry.accept m
      (42*(work x+work y)+SplitQ16Geometry.adjust x.u x.l+SplitQ16Geometry.adjust y.u y.l)) : False := by
  have cancel : x.u+y.u-x.u=y.u := by omega
  have h := SplitQ16Geometry.impossibleTwo m (x.u+y.u) x.u x.l y.l x.w x.s y.w y.s
  rw [cancel] at h
  exact h hx.1 ord yt height hx.2.2.1 hy.2.2.1 hm
    ⟨hx.2.2.2.2,hx.2.2.2.1⟩ ⟨hy.2.2.2.2,hy.2.2.2.1⟩ bytes raw signed qualify

/-- Universal byte lower bound at fixed q=2^16, k=9 and a=13 in the
    additive unequal-height, per-layer WOTS+C extension. -/
theorem lower (b : ℕ) (f : feasible b) : 2792≤b := by
  by_contra! small
  obtain ⟨d,m,x,hd,each,safe,ch,signed,raw,sz⟩ := f
  have hyper : (∑ i, work (x i))≤10000000 := by omega
  have bytes_lt : 32+4*d+16*((∑ i, (x i).u) +9+m+∑ i, (x i).l)<2792 := by
    rw [sz]
    exact small
  have sh := SplitQ16Shape.twoLayers d m x hd ch.1 each safe hyper raw bytes_lt
  obtain ⟨rfl,lowH,highH,_⟩ := sh
  let a := x 0
  let b := x 1
  have va : valid a := each 0
  have vb : valid b := each 1
  have lwork : work a≤10000000 := by
    have h : work a+work b≤10000000 := by simpa only [Fin.sum_univ_two] using hyper
    omega
  have rwork : work b≤10000000 := by
    have h : work a+work b≤10000000 := by simpa only [Fin.sum_univ_two] using hyper
    omega
  have la := SplitShape.maxHeight a va lwork
  have lb := SplitShape.maxHeight b vb rwork
  have hb : 24≤a.u+b.u ∧ a.u+b.u≤42 := by
    simpa only [Fin.sum_univ_two] using And.intro lowH highH
  have bytes : 40+16*(a.l+b.l+(a.u+b.u) +9+m)<2792 := by
    have hs : 40+16*((a.u+b.u) +9+m+(a.l+b.l))<2792 := by
      simpa only [Fin.sum_univ_two] using bytes_lt
    omega
  have raw' : 1+(a.u+b.u) +9+m+4+deficit a+deficit b≤450 := by
    have hs : 1 +9+m+(a.u+b.u)+4+(deficit a+deficit b)≤450 := by
      simpa only [Fin.sum_univ_two] using raw
    omega
  have signed' : work a+work b+SplitQ16Geometry.few m≤10000000 := by
    unfold SplitQ16Geometry.few
    rw [← trials m ch.1 ch.2.1]
    have hs : (work a+work b)+221183+2*trialCount m≤10000000 := by
      simpa only [Fin.sum_univ_two] using signed
    omega
  have accept' : SplitQ16Geometry.accept m
      (42*(work a+work b)+SplitQ16Geometry.adjust a.u a.l+SplitQ16Geometry.adjust b.u b.l) := by
    unfold SplitQ16Geometry.accept SplitQ16Geometry.reference
    rcases ch.2.2.2.1 with yes|last
    · right
      have hs := yes.2
      rw [trials m ch.1 ch.2.1] at hs
      unfold hyperGas at hs
      simp only [Fin.sum_univ_two] at hs
      change 100*(42*(work a+work b)+(SplitQ16Geometry.adjust a.u a.l+SplitQ16Geometry.adjust b.u b.l)
        +42*221183+96*SplitQ16Geometry.tries m) <
        111*(42*(work a+work b)+(SplitQ16Geometry.adjust a.u a.l+SplitQ16Geometry.adjust b.u b.l)+9043692) at hs
      omega
    · exact Or.inl last
  by_cases order : a.u≤b.u
  · exact dismiss m a b va vb order lb hb ⟨ch.1,ch.2.1⟩ bytes raw' signed' accept'
  · have hswap : 24≤b.u+a.u ∧ b.u+a.u≤42 := by omega
    have bswap : 40+16*(b.l+a.l+(b.u+a.u) +9+m)<2792 := by omega
    have rswap : 1+(b.u+a.u) +9+m+4+deficit b+deficit a≤450 := by omega
    have sswap : work b+work a+SplitQ16Geometry.few m≤10000000 := by omega
    have gasEq : 42*(work b+work a)+SplitQ16Geometry.adjust b.u b.l+SplitQ16Geometry.adjust a.u a.l =
        42*(work a+work b)+SplitQ16Geometry.adjust a.u a.l+SplitQ16Geometry.adjust b.u b.l := by ring
    have qswap : SplitQ16Geometry.accept m
        (42*(work b+work a)+SplitQ16Geometry.adjust b.u b.l+SplitQ16Geometry.adjust a.u a.l) := by
      rw [gasEq]
      exact accept'
    exact dismiss m b a vb va (by omega) la hswap ⟨ch.1,ch.2.1⟩ bswap rswap sswap qswap

end SplitQ16Fixed

#print axioms SplitQ16Fixed.lower
