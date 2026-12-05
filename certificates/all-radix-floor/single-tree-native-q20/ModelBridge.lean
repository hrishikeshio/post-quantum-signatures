import FullWordPors
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Tactic

open Finset

namespace PorsRadix

abbrev layer (w l s : ℕ) := {x : Fin l → Fin w // ∑ i, (x i).val = s}

private def marks {w l : ℕ} (x : Fin l → Fin w) : Multiset (Fin l) :=
  ∑ i, Multiset.replicate (w - 1 - (x i).val) i

private theorem marked {w l : ℕ} (x : Fin l → Fin w) (i : Fin l) :
    (marks x).count i = w - 1 - (x i).val := by
  simp [marks, Multiset.count_sum', Multiset.count_replicate]

private theorem count_marks {w l s : ℕ} (x : layer w l s) :
    (marks x.val).card = (w-1)*l - s := by
  have he (i : Fin l) : w - 1 - (x.val i).val + (x.val i).val = w - 1 := by
    have := (x.val i).isLt
    omega
  have h : (marks x.val).card + (∑ i, (x.val i).val) = (w-1)*l := by
    rw [marks, Multiset.card_sum, ← sum_add_distrib]
    simp [he, Nat.mul_comm]
  have hs := x.property
  omega

theorem layer_bound (w l s : ℕ) (hl : 0 < l) :
    Fintype.card (layer w l s) ≤ (l + ((w-1)*l-s) - 1).choose (l-1) := by
  classical
  let v := (w-1)*l-s
  let enc (x : layer w l s) : Sym (Fin l) v := ⟨marks x.val, count_marks x⟩
  have hinj : Function.Injective enc := by
    intro x y h
    apply Subtype.ext
    funext i
    apply Fin.ext
    have e := congrArg (fun a : Sym (Fin l) v ↦ a.val.count i) h
    change (marks x.val).count i = (marks y.val).count i at e
    rw [marked, marked] at e
    have := (x.val i).isLt
    have := (y.val i).isLt
    omega
  have h := Fintype.card_le_of_injective enc hinj
  rw [Sym.card_sym_eq_choose, Fintype.card_fin] at h
  have hsym := Nat.choose_symm (n := l+v-1) (k := v) (by omega)
  have e : l+v-1-v = l-1 := by omega
  rw [e] at hsym
  exact h.trans_eq hsym.symm

def attempts (w l s : ℕ) :=
  (w^l + Fintype.card (layer w l s) - 1) / Fintype.card (layer w l s)

def signer (d u k a w l s o : ℕ) :=
  d * (2^u*(l*w+2)-1 + attempts w l s) + (3*(k*2^a)-1) + 2*o

def verifier (d u k m w l s : ℕ) :=
  1 + k + m + d*((w-1)*l-s+2) + d*u

def bytes (d u k m l : ℕ) := 32 + 16*(k+m) + d*((l+u)*16+4)

end PorsRadix
namespace PorsRadix

private theorem fixed_sum_bound (w n s : ℕ) :
    Fintype.card (layer w (n+1) s) ≤ w^n := by
  let drop (f : layer w (n+1) s) : Fin n → Fin w := fun i ↦ f.val i.castSucc
  have hinj : Function.Injective drop := by
    intro x y h
    have hp (i : Fin n) : x.val i.castSucc = y.val i.castSucc := congrFun h i
    have hx := x.property
    have hy := y.property
    rw [Fin.sum_univ_castSucc] at hx hy
    simp_rw [hp] at hx
    have he : x.val (Fin.last n) = y.val (Fin.last n) := Fin.ext (by omega)
    apply Subtype.ext
    funext i
    exact Fin.lastCases he hp i
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective drop hinj

theorem radix_le_attempts (w l s : ℕ) (hw : 0 < w) (hl : 0 < l)
    (live : 0 < Fintype.card (layer w l s)) : w ≤ attempts w l s := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  let G := attempts w (n+1) s
  have HG : attempts w (n+1) s ≤ G := le_rfl
  rw [attempts, ← Nat.ceilDiv_eq_add_pred_div] at HG
  have a := (ceilDiv_le_iff_le_mul live).mp HG
  have b := a.trans (Nat.mul_le_mul_right G (fixed_sum_bound w n s))
  rw [pow_succ] at b
  exact Nat.le_of_mul_le_mul_left b (Nat.pow_pos hw)

end PorsRadix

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
