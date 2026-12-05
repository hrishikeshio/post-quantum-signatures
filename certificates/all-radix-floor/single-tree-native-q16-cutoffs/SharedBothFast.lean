import Geometry16Shared
import Candidate

open B_87747ef6420fac75da51674fa5130d8f1aacf278585f7b35650c4c68cce10b12

open PorsRadix PorsCdf PorsOctopus
namespace PorsBaseAux
def th (l : ℕ) := 30+6*((28+16*l+31)/32)
def gas (d u w l s : ℕ) :=
  42*(d*(2^u*(l*w+2)-1+attempts w l s))+(th l-42)*(d*2^u)
end PorsBaseAux
open PorsBaseAux
namespace PorsModel
def accepts (T : Shape) (d u k a w l s m : ℕ) :=
  0<count T k m ∧
  100*(gas d u w l s+42*(3*(k*2^a)-1)+96*PorsModel.cost T k a m) <
    111*(gas d u w l s+42*(k-1)*(3*2^a-1)+th (k-1)+96*2^a)

def choice (T : Shape) (d u k a w l s m : ℕ) :=
  let b := (k-1)*a-22
  b≤m ∧ m≤b+19 ∧ 0<count T k b ∧
    (accepts T d u k a w l s m ∨ m=b+19) ∧
    ∀ j, b≤j → j<m → ¬accepts T d u k a w l s j

end PorsModel

namespace FullWordSingle16

open PorsRadix
open Single16Terminal (Row)
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def rowFrom (i : ℕ) : Row :=
  ⟨SinglePors.field SinglePors.rows16 i 1, SinglePors.field SinglePors.rows16 i 2,
   SinglePors.field SinglePors.rows16 i 3, SinglePors.field SinglePors.rows16 i 4,
   SinglePors.field SinglePors.rows16 i 5, SinglePors.field SinglePors.rows16 i 7,
   SinglePors.field SinglePors.rows16 i 8⟩

private theorem rowsAgree (i : ℕ) (h : i<15) : rowFrom i ∈ Single16Terminal.rows := by
  interval_cases i <;> decide +kernel

private theorem acceptanceEq (r : Row) (listed : r ∈ Single16Terminal.rows) (w s j : ℕ) :
    PorsModel.accepts (PorsModel.tree r.k r.a) 1 r.h r.k r.a w r.l s j ↔
      Single16Terminal.accepts r (Single16Terminal.treeWork r w+attempts w r.l s) j := by
  unfold PorsModel.accepts Single16Terminal.accepts PorsBaseAux.gas Single16Terminal.treeWork
    Single16Terminal.few Single16Terminal.trials Single16Terminal.shift
    Single16Terminal.refGas Single16Terminal.hGas PorsBaseAux.th
  simp only [one_mul, Single16Terminal.countDirect_eq, Single16Terminal.costDirect_eq,
    Single16Terminal.tree_eq_of_mem r listed]
  constructor <;> rintro ⟨live,pass⟩ <;> exact ⟨live,by omega⟩

private theorem chooser (r : Row) (listed : r ∈ Single16Terminal.rows) (w s m : ℕ)
    (choice : PorsModel.choice (PorsModel.tree r.k r.a) 1 r.h r.k r.a w r.l s m) :
    Single16Terminal.chosen r (Single16Terminal.treeWork r w+attempts w r.l s) m := by
  refine ⟨choice.1,choice.2.1,?_,?_⟩
  · rcases choice.2.2.2.1 with yes|last
    · exact Or.inl ((acceptanceEq r listed w s m).mp yes)
    · exact Or.inr last
  · intro j lo hi yes
    exact choice.2.2.2.2 j lo hi ((acceptanceEq r listed w s j).mpr yes)

/-- Full-model q16 one-layer PORS lower using exact canonical costs and the
    compact terminal proof. No word, radix, height, or cutoff rows are assumed. -/
theorem lower (u k a m w l s : ℕ) (hu : 0<u) (hk : 0<k) (ha : 0<a)
    (hl : 0<l) (hw : 2≤w) (capacity : 2^128≤w^l)
    (live : 0<Fintype.card (layer w l s))
    (choice : PorsModel.choice (PorsModel.tree k a) 1 u k a w l s m)
    (sign : signer 1 u k a w l s (PorsModel.cost (PorsModel.tree k a) k a m)≤10000000)
    (raw : verifier 1 u k m w l s≤450)
    (safe : PorsOrder.expectation 16 u k a≤1/(2:ℚ)^128) :
    2980≤bytes 1 u k m l := by
  by_contra! small
  obtain ⟨i,hi,_,hh,kk,aa,ll,ww,_,_,_⟩ := SinglePors.residual16
    u k a m _ w l s hu hk ha choice.1 hl (by omega) capacity live sign raw safe small
  let r := rowFrom i
  change u=r.h at hh
  change k=r.k at kk
  change a=r.a at aa
  change l=r.l at ll
  change r.w≤w at ww
  rw [hh,kk,ll] at choice sign raw small
  rw [aa] at choice sign
  rw [ll] at live
  let v := (w-1)*r.l-s
  let g := attempts w r.l s
  have tries : attempts w r.l s≤g := le_rfl
  rw [attempts,← Nat.ceilDiv_eq_add_pred_div] at tries
  have volume : w^r.l≤g*(r.l+v-1).choose (r.l-1) := by
    have length : 0<r.l := ll ▸ hl
    have card := layer_bound w r.l s length
    change _≤(r.l+v-1).choose (r.l-1) at card
    have q := (ceilDiv_le_iff_le_mul live).mp tries
    rw [Nat.mul_comm] at q
    exact q.trans (Nat.mul_le_mul_left g card)
  have listed := rowsAgree i hi
  apply Single16Terminal.exclusion r m w v g listed ww volume
  · simpa only [signer, one_mul, Single16Terminal.treeWork, Single16Terminal.few,
      Single16Terminal.trials,g, Single16Terminal.costDirect_eq,
      Single16Terminal.tree_eq_of_mem r listed] using sign
  · unfold verifier at raw
    simp only [one_mul] at raw
    unfold Single16Terminal.raw v
    omega
  · exact chooser r listed w s m choice
  · unfold bytes at small
    simp only [one_mul] at small
    unfold Single16Terminal.bytes
    omega

#print axioms lower
end FullWordSingle16

namespace FullWordPorsModel
open PorsRadix

/-- The exact fixed-sum work formulas imply all inequalities in the compact
    certificate. Any original Octopus chooser satisfies its start inequality,
    and its exact retry count is covered by the arbitrary natural number o. -/
theorem exactWorkLower (u k a m w l s o : ℕ) (hu : 0<u) (hk : 0<k) (ha : 0<a)
    (hz : HeadContour.start k a≤m) (hl : 0<l) (hw : 2≤w) (capacity : 2^128≤w^l)
    (live : 0<Fintype.card (layer w l s))
    (signing : signer 1 u k a w l s o≤10000000)
    (raw : verifier 1 u k m w l s≤450)
    (risk : PorsOrder.expectation 20 u k a≤1/(2:ℚ)^128) :
    3764≤bytes 1 u k m l := by
  let v := (w-1)*l-s
  let g := attempts w l s
  have cnt := layer_bound w l s hl
  have attemptsEnough : attempts w l s ≤ g := le_rfl
  rw [attempts, ← Nat.ceilDiv_eq_add_pred_div] at attemptsEnough
  have vol : w^l≤g*(v+l-1).choose (l-1) := by
    have q := (ceilDiv_le_iff_le_mul live).mp attemptsEnough
    rw [Nat.mul_comm] at q
    exact q.trans (Nat.mul_le_mul_left g (by simpa only [v, Nat.add_comm l] using cnt))
  have sc : HeadContour.fixed u k a l w+g≤10000000 := by
    unfold signer at signing
    rw [one_mul] at signing
    unfold HeadContour.fixed g
    omega
  have vc : 1+k+m+v+2+u≤450 := by
    unfold verifier at raw
    rw [one_mul,one_mul] at raw
    dsimp [v]
    omega
  have bound := oneTreeFullWordPors20 u k a m w l v g hu hk ha hz hl capacity
    (radix_le_attempts w l s (by omega) hl live) vol sc vc risk
  unfold bytes HeadContour.sigBytes at *
  omega

#print axioms exactWorkLower
end FullWordPorsModel

namespace OneTreePors
open PorsRadix

theorem lower (high : Bool) (u k a m w l s : ℕ) (hu : 0<u) (hk : 0<k) (ha : 0<a)
    (hl : 0<l) (hw : 2≤w) (capacity : 2^128≤w^l)
    (live : 0<Fintype.card (layer w l s))
    (choice : PorsModel.choice (PorsModel.tree k a) 1 u k a w l s m)
    (sign : signer 1 u k a w l s (PorsModel.cost (PorsModel.tree k a) k a m)≤10000000)
    (raw : verifier 1 u k m w l s≤450)
    (safe : PorsOrder.expectation (if high then 20 else 16) u k a≤1/(2:ℚ)^128) :
    (if high then 3764 else 2980)≤bytes 1 u k m l := by
  cases high
  · exact FullWordSingle16.lower _ _ _ _ _ _ _ hu hk ha hl hw capacity live choice sign raw safe
  · exact FullWordPorsModel.exactWorkLower _ _ _ _ _ _ _ _ hu hk ha choice.1 hl hw capacity live sign raw safe

#print axioms lower
end OneTreePors
