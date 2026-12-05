import Global
import SingleMinima
import StockFors

namespace StockJoint

open ForsSide.FS

def rawFors (p : ℕ) (single : Bool) (b : ℕ) : Prop :=
  ∃ d u k a w l s : ℕ,
    0<d ∧ 0<u ∧ 2≤k ∧ 0<a ∧ 2≤w ∧ 0<l ∧ (single=true → d=1) ∧
    2^128≤w^l ∧ 0<Fintype.card (ForsSide.PorsRadix.layer w l s) ∧
    StockFors.risk (2^p) (d*u) k a≤1/(2:ℚ)^128 ∧
    sign d u k a a w l s≤10000000 ∧ verify d u k a w l s≤450 ∧ b=size d (d*u) k a l

private theorem deployAll (p b : ℕ) (stock : rawFors p false b) : SignatureSize.fors p b := by
  obtain ⟨d,u,k,a,w,l,s,hd,hu,hk,ha,hw,hl,_,cap,live,secure,sg,ve,sz⟩ := stock
  refine ⟨d,u,k,a,a,w,l,s,hd,hu,by omega,ha,le_rfl,hw,hl,cap,live,sg,ve,?_,?_⟩
  · exact StockFors.stock_implies_deployment _ _ _ _ _ hk le_rfl secure
  · rw [sz]
    simp only [size, nodes,
      B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e.ForsRisk.forsBytes,
      B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e.ForsRisk.leafWords]
    omega

private theorem deploySingle (p b : ℕ) (stock : rawFors p true b) : SingleBytes.fors p b := by
  obtain ⟨d,u,k,a,w,l,s,_,hu,hk,ha,hw,hl,one,cap,live,secure,sg,ve,sz⟩ := stock
  have hd := one rfl
  subst d
  simp only [one_mul] at secure sz
  exact ⟨u,k,a,a,w,l,s,hu,hk,ha,le_rfl,hw,hl,cap,live,sg,ve,
    StockFors.stock_implies_deployment _ _ _ _ _ hk le_rfl secure,sz.symm⟩

theorem rawAll (p : ℕ) (hp : p=16 ∨ p=20) :
    IsLeast {b | SignatureSize.pors p b ∨ rawFors p false b} (if p=16 then 2792 else 3000) := by
  refine ⟨Or.inl (B_ac6a8dcab55f1710cf023f44eb56ab9413a2df2e8297a16ee6a410d1b42f2182.PorsUpper.result p hp), ?_⟩
  intro b hb
  exact SignatureSize.all_layers_lower_bound p hp b (hb.imp_right (deployAll p b))

theorem rawSingle (p : ℕ) (hp : p=16 ∨ p=20) :
    IsLeast {b | SingleBytes.pors p b ∨ rawFors p true b} (if p=16 then 2980 else 3764) := by
  refine ⟨Or.inl (BSP.SingleUpper.attain p hp), ?_⟩
  intro b hb
  exact SingleBytes.lower p b hp (hb.imp_right (deploySingle p b))

theorem gasAutomatic4084 {b v : ℕ} (hb : b≤4084) (hv : v≤450) :
    GasOnlyBytes.charge b (v+1) ≤ 189168 := by
  apply (source_cap _ _).mp
  calc
    _ ≤ ForsSide.GasWitness.gas 4084 (450+1) := by
      unfold ForsSide.GasWitness.gas
      gcongr
    _ ≤ _ := by decide +kernel

theorem rawForsSingle20 : IsLeast {b | rawFors 20 true b} 4084 := by
  have earlier := StockFors.minimum4084 true
  refine ⟨?_, ?_⟩
  · obtain ⟨d,u,k,a,w,l,s,hd,_,hu,hk,ha,hw,hl,one,cap,live,secure,sg,ve,_,sz⟩ := earlier.1
    exact ⟨d,u,k,a,w,l,s,hd,hu,hk,ha,hw,hl,one,cap,live,secure,sg,ve rfl,sz⟩
  · intro b hb
    by_contra! cheap
    apply (not_le_of_gt cheap) (earlier.2 ?_)
    obtain ⟨d,u,k,a,w,l,s,hd,hu,hk,ha,hw,hl,one,cap,live,secure,sg,ve,sz⟩ := hb
    exact ⟨d,u,k,a,w,l,s,hd,hd,hu,hk,ha,hw,hl,one,cap,live,secure,sg,fun _ ↦ ve,
      gasAutomatic4084 cheap.le ve,sz⟩

theorem results :
    (∀ p, p=16 ∨ p=20 → IsLeast {b | SignatureSize.pors p b ∨ rawFors p false b}
      (if p=16 then 2792 else 3000)) ∧
    (∀ p, p=16 ∨ p=20 → IsLeast {b | SingleBytes.pors p b ∨ rawFors p true b}
      (if p=16 then 2980 else 3764)) ∧
    IsLeast {b | rawFors 20 true b} 4084 := ⟨rawAll,rawSingle,rawForsSingle20⟩

end StockJoint

#print axioms StockJoint.results
