import StockKOne

namespace StockAllK

open ForsSide.FS

/-- The fixed-zero stock FORS cost model with every positive number of trees. -/
def rawFors (p : ℕ) (single : Bool) (b : ℕ) : Prop :=
  ∃ d u k a w l s : ℕ,
    0<d ∧ 0<u ∧ 0<k ∧ 0<a ∧ 2≤w ∧ 0<l ∧ (single=true → d=1) ∧
    2^128≤w^l ∧ 0<Fintype.card (ForsSide.PorsRadix.layer w l s) ∧
    StockFors.risk (2^p) (d*u) k a≤1/(2:ℚ)^128 ∧
    sign d u k a a w l s≤10000000 ∧ verify d u k a w l s≤450 ∧ b=size d (d*u) k a l

theorem rawSuperset {p b : ℕ} {single : Bool} (row : StockJoint.rawFors p single b) : rawFors p single b := by
  obtain ⟨d,u,k,a,w,l,s,hd,hu,hk,ha,hw,hl,one,cap,live,risk,sg,ve,sz⟩ := row
  exact ⟨d,u,k,a,w,l,s,hd,hu,by omega,ha,hw,hl,one,cap,live,risk,sg,ve,sz⟩

theorem agreesBelow {p b : ℕ} {single : Bool} (cheap : b≤4084) (row : rawFors p single b) :
    StockJoint.rawFors p single b := by
  obtain ⟨d,u,k,a,w,l,s,hd,hu,hk,ha,hw,hl,one,cap,live,risk,sg,ve,sz⟩ := row
  have two : 2≤k := by
    by_contra! few
    have kOne : k=1 := by omega
    subst k
    have impossible := StockKOne.notCheap (2^p) d u a w l s (by positivity) hd hl cap risk sg
    rw [← sz] at impossible
    exact (not_lt_of_ge cheap) impossible
  exact ⟨d,u,k,a,w,l,s,hd,hu,two,ha,hw,hl,one,cap,live,risk,sg,ve,sz⟩

private theorem combined {p target : ℕ} {single : Bool} {pors : ℕ → Prop}
    (bound : target≤4084) (prior : IsLeast {b | pors b ∨ StockJoint.rawFors p single b} target) :
    IsLeast {b | pors b ∨ rawFors p single b} target := by
  refine ⟨prior.1.imp_right rawSuperset, ?_⟩
  intro b row
  by_contra! smaller
  exact (not_lt_of_ge (prior.2 (row.imp_right (agreesBelow (smaller.le.trans bound))))) smaller

theorem rawAll (p : ℕ) (hp : p=16 ∨ p=20) :
    IsLeast {b | SignatureSize.pors p b ∨ rawFors p false b} (if p=16 then 2792 else 3000) := by
  apply combined _ (StockJoint.rawAll p hp)
  split <;> decide

theorem rawSingle (p : ℕ) (hp : p=16 ∨ p=20) :
    IsLeast {b | SingleBytes.pors p b ∨ rawFors p true b} (if p=16 then 2980 else 3764) := by
  apply combined _ (StockJoint.rawSingle p hp)
  split <;> decide

theorem rawForsSingle20 : IsLeast {b | rawFors 20 true b} 4084 := by
  refine ⟨rawSuperset StockJoint.rawForsSingle20.1, ?_⟩
  intro b row
  by_contra! smaller
  exact (not_lt_of_ge (StockJoint.rawForsSingle20.2 (agreesBelow smaller.le row))) smaller

theorem results :
    (∀ p, p=16 ∨ p=20 → IsLeast {b | SignatureSize.pors p b ∨ rawFors p false b}
      (if p=16 then 2792 else 3000)) ∧
    (∀ p, p=16 ∨ p=20 → IsLeast {b | SingleBytes.pors p b ∨ rawFors p true b}
      (if p=16 then 2980 else 3764)) ∧
    IsLeast {b | rawFors 20 true b} 4084 := ⟨rawAll,rawSingle,rawForsSingle20⟩

end StockAllK

#print axioms StockAllK.results
