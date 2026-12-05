import MixedModel
import CutoffTransfer
import Interface
import LooseBound

namespace MixedSignature

open Finset
open SplitForsAffine (Limb)
open SplitPorsCutoff (LooseRow)

private theorem orderedLoose {high : Bool} {p : Profile} {r : LooseRow}
    (f : Feasible high p) (cut : bytes p ≤ MixedPorsGeometry.cap high)
    (mem : r ∈ SplitPorsCutoff.loose high)
    (rh : r.h=height p) (rk : r.k=p.k) (ra : r.a=p.a) (rm : r.m=p.m)
    (x y : Limb) (xok : SplitForsAffine.legal x) (yok : SplitForsAffine.legal y)
    (ord : x.height≤y.height) (hd : p.d=2)
    (hs : x.height+y.height=height p)
    (ls : x.length+y.length=∑ i, (p.x i).l)
    (ws : SplitForsAffine.work x+SplitForsAffine.work y=work p)
    (ds : SplitForsAffine.deficit x+SplitForsAffine.deficit y=∑ i, SplitShape.deficit (p.x i))
    (gs : SplitPorsOther.shift x.height x.length+SplitPorsOther.shift y.height y.length=
      ∑ i, SplitPorsOther.shift (p.x i).u (p.x i).l) : False := by
  have bx : 40+16*(r.h+r.k+r.m+x.length+y.length)≤(if high then 2984 else 2792) := by
    rw [rh,rk,rm]
    unfold bytes MixedPorsGeometry.cap at cut
    rw [← ls,hd] at cut
    omega
  have rx : 1+r.h+r.k+r.m+4+SplitForsAffine.deficit x+SplitForsAffine.deficit y≤450 := by
    rw [rh,rk,rm]
    have hx := f.verifier
    unfold raw at hx
    rw [← ds,hd] at hx
    omega
  have sx : SplitForsAffine.work x+SplitForsAffine.work y+3*r.k*2^r.a-1+
      2*PorsModel.cost (PorsModel.tree r.k r.a) r.k r.a r.m≤10000000 := by
    rw [ws,rk,ra,rm]
    have h := f.signer
    unfold few trials at h
    rw [← Nat.mul_assoc] at h
    have pos : 0<3*p.k*2^p.a := by
      exact Nat.mul_pos (Nat.mul_pos (by decide) f.trees) (Nat.pow_pos (by decide))
    omega
  have ax : r.m=(r.k-1)*r.a-22+19 ∨
      100*(42*(3*r.k*2^r.a-1)+96*PorsModel.cost (PorsModel.tree r.k r.a) r.k r.a r.m)<
      111*SplitPorsOther.reference r.k r.a+
        11*(42*(SplitForsAffine.work x+SplitForsAffine.work y)+
          SplitPorsOther.shift x.height x.length+SplitPorsOther.shift y.height y.length) := by
    rw [rk,ra,rm]
    rcases f.chosen.2.2.2.1 with yes | last
    · right
      have pass := yes.2
      unfold gas few trials at pass
      rw [← Nat.mul_assoc,← ws,← gs] at pass
      omega
    · exact Or.inl last
  have live := SplitPorsCutoff.transfer high r mem x y xok yok ord (hs.trans rh.symm) bx rx sx ax
  exact SplitPorsOther.excludeActual high (SplitPorsCutoff.sharpen r) live
    x y xok yok ord (hs.trans rh.symm) bx rx sx ax

/-- A nonuniform profile in a checked loose band contradicts the terminal constraints. -/
theorem contradictsLoose {high : Bool} {p : Profile} (f : Feasible high p)
    (cut : bytes p ≤ MixedPorsGeometry.cap high) (r : LooseRow)
    (mem : r ∈ SplitPorsCutoff.loose high) (rd : r.d=p.d) (rh : r.h=height p)
    (rk : r.k=p.k) (ra : r.a=p.a) (rm : r.m=p.m) : False := by
  have hd : p.d=2 := rd.symm.trans (SplitPorsCutoff.data high r mem).1
  rcases p with ⟨d,k,a,m,layers⟩
  change d=2 at hd
  subst d
  let p : Profile := ⟨2,k,a,m,layers⟩
  let x := lift (layers 0)
  let y := lift (layers 1)
  have xok : SplitForsAffine.legal x := legalLift _ (f.each 0)
  have yok : SplitForsAffine.legal y := legalLift _ (f.each 1)
  have hs : x.height+y.height=height p := by
    simp only [height,p,x,y,lift,Fin.sum_univ_two]
  have ls : x.length+y.length=∑ i, (p.x i).l := by
    simp only [p,x,y,lift,Fin.sum_univ_two]
  have ws : SplitForsAffine.work x+SplitForsAffine.work y=work p := by
    simp only [work,p,Fin.sum_univ_two]
    rfl
  have ds : SplitForsAffine.deficit x+SplitForsAffine.deficit y=∑ i, SplitShape.deficit (p.x i) := by
    simp only [p,Fin.sum_univ_two]
    rfl
  have gs : SplitPorsOther.shift x.height x.length+SplitPorsOther.shift y.height y.length=
      ∑ i, SplitPorsOther.shift (p.x i).u (p.x i).l := by
    simp only [p,x,y,lift,Fin.sum_univ_two]
  by_cases ord : x.height≤y.height
  · exact orderedLoose f cut mem rh rk ra rm x y xok yok ord rfl hs ls ws ds gs
  · apply orderedLoose f cut mem rh rk ra rm y x yok xok (by omega) rfl
    · simpa only [Nat.add_comm] using hs
    · simpa only [Nat.add_comm] using ls
    · simpa only [Nat.add_comm] using ws
    · simpa only [Nat.add_comm] using ds
    · simpa only [Nat.add_comm] using gs

theorem nonfixed {high : Bool} {p : Profile} (f : Feasible high p)
    (other : ¬ MixedPorsWindows.fixed high p.k p.a)
    (cut : bytes p ≤ MixedPorsGeometry.cap high) : False := by
  have lim := limits f cut
  have safe : PorsOrder.expectation (MixedPorsRisk.power high)
      (SplitForsGeometry.total Limb.height (layers p)) p.k p.a ≤ 1/(2:ℚ)^128 := by
    rw [heights]
    exact f.safe
  have coarse := MixedPorsCoarse.necessary lim other safe
  obtain ⟨r,mem,rd,rh,rk,ra,rm⟩ := SplitPorsLooseBound.selects lim coarse
  exact contradictsLoose f cut r mem (rd.trans (lengths p)) (rh.trans (heights p)) rk ra rm

#print axioms MixedSignature.nonfixed
end MixedSignature
