import StockAllK

namespace StockExtraGrind

open ForsSide.FS

theorem sign_mono_z (d u k a z z' w l s : ℕ) (hz : z ≤ z') :
    sign d u k a z w l s ≤ sign d u k a z' w l s := by
  unfold sign
  exact Nat.add_le_add_left
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hz)) _

theorem exists_sign_iff (d u k a w l s budget : ℕ) :
    (∃ z, a ≤ z ∧ sign d u k a z w l s ≤ budget) ↔
    sign d u k a a w l s ≤ budget := by
  constructor
  · rintro ⟨z, hz, hs⟩
    exact (sign_mono_z d u k a a z w l s hz).trans hs
  · intro hs
    exact ⟨a, le_rfl, hs⟩

/-- Stock FORS risk with any extra grinding; its vanilla test has no z parameter. -/
def rawFors (p : ℕ) (single : Bool) (b : ℕ) : Prop :=
  ∃ d u k a z w l s : ℕ,
    0<d ∧ 0<u ∧ 0<k ∧ 0<a ∧ a≤z ∧ 2≤w ∧ 0<l ∧ (single=true → d=1) ∧
    2^128≤w^l ∧ 0<Fintype.card (ForsSide.PorsRadix.layer w l s) ∧
    StockFors.risk (2^p) (d*u) k a≤1/(2:ℚ)^128 ∧
    sign d u k a z w l s≤10000000 ∧ verify d u k a w l s≤450 ∧ b=size d (d*u) k a l

theorem rawFors_iff (p : ℕ) (single : Bool) (b : ℕ) :
    rawFors p single b ↔ StockAllK.rawFors p single b := by
  constructor
  · rintro ⟨d,u,k,a,z,w,l,s,hd,hu,hk,ha,hz,hw,hl,one,cap,live,risk,sg,ve,sz⟩
    have hs := (exists_sign_iff d u k a w l s 10000000).mp ⟨z,hz,sg⟩
    exact ⟨d,u,k,a,w,l,s,hd,hu,hk,ha,hw,hl,one,cap,live,risk,hs,ve,sz⟩
  · rintro ⟨d,u,k,a,w,l,s,hd,hu,hk,ha,hw,hl,one,cap,live,risk,sg,ve,sz⟩
    exact ⟨d,u,k,a,a,w,l,s,hd,hu,hk,ha,le_rfl,hw,hl,one,cap,live,risk,sg,ve,sz⟩

theorem results :
    (∀ p, p=16 ∨ p=20 → IsLeast {b | SignatureSize.pors p b ∨ rawFors p false b}
      (if p=16 then 2792 else 3000)) ∧
    (∀ p, p=16 ∨ p=20 → IsLeast {b | SingleBytes.pors p b ∨ rawFors p true b}
      (if p=16 then 2980 else 3764)) ∧
    IsLeast {b | rawFors 20 true b} 4084 := by
  simpa only [rawFors_iff] using StockAllK.results

end StockExtraGrind

#print axioms StockExtraGrind.exists_sign_iff
#print axioms StockExtraGrind.rawFors_iff
#print axioms StockExtraGrind.results
