import StockKOne

namespace StockGasTransfer

open GasOnlyBytes (Layers minimumLayers singleLayer admits charge)
open PorsRadix

/-- The gas-only PORS model with the option to cap the same witness's raw work. -/
def pors (high rawCap : Bool) (scope : Layers) (b : ℕ) : Prop :=
  ∃ d u k a w l s m t : ℕ, admits scope d ∧ 0<d ∧ 0<u ∧ 0<k ∧ 0<a ∧ 2≤w ∧ 0<l ∧
    2^128≤w^l ∧ 0<Fintype.card (layer w l s) ∧
    PorsModel.choice (PorsModel.tree k a) d u k a w l s m ∧
    signer d u k a w l s (PorsModel.cost (PorsModel.tree k a) k a m)≤10000000 ∧
    CalibratedFloor.heightOf k a t ∧
    PorsOrder.expectation (if high then 20 else 16) (d*u) k a≤1/(2:ℚ)^128 ∧
    (rawCap=true → verifier d u k m w l s≤450) ∧
    charge b (verifier d u k m w l s+m+5*t+26)≤189168 ∧ bytes d u k m l=b

theorem forgetPors {high rawCap : Bool} {scope : Layers} {b : ℕ} (row : pors high rawCap scope b) :
    GasOnlyBytes.pors high scope b := by
  obtain ⟨d,u,k,a,w,l,s,m,t,ok,hd,hu,hk,ha,hw,hl,cap,live,ch,sg,tree,risk,_,gas,sz⟩ := row
  exact ⟨d,u,k,a,w,l,s,m,t,ok,hd,hu,hk,ha,hw,hl,cap,live,ch,sg,tree,risk,gas,sz⟩

open ForsSide.FS in
def fors16 (rawCap : Bool) (scope : Layers) (b : ℕ) : Prop :=
  ∃ d u k a w l s : ℕ,
    admits scope d ∧ 0<d ∧ 0<u ∧ 0<k ∧ 0<a ∧ 2≤w ∧ 0<l ∧ 2^128≤w^l ∧
    0<Fintype.card (ForsSide.PorsRadix.layer w l s) ∧
    StockFors.risk 65536 (d*u) k a≤1/(2:ℚ)^128 ∧ sign d u k a a w l s≤10000000 ∧
    (rawCap=true → verify d u k a w l s≤450) ∧
    charge b (verify d u k a w l s+1)≤189168 ∧ b=size d (d*u) k a l

theorem forgetFors16 {rawCap : Bool} {scope : Layers} {b : ℕ} (cheap : b≤4084)
    (row : fors16 rawCap scope b) :
    GasOnlyBytes.fors false true scope b := by
  obtain ⟨d,u,k,a,w,l,s,ok,hd,hu,hk,ha,hw,hl,cap,live,risk,sg,_,gas,size⟩ := row
  have two : 2≤k := by
    by_contra! few
    have kOne : k=1 := by omega
    subst k
    have impossible := StockKOne.notCheap 65536 d u a w l s (by decide) hd hl cap risk sg
    rw [← size] at impossible
    exact (not_lt_of_ge cheap) impossible
  exact ⟨d,u,k,a,a,w,l,s,ok,hd,hu,two,ha,hw,hl,le_rfl,fun _ ↦ rfl,cap,live,
    StockFors.stock_implies_deployment _ _ _ _ _ two le_rfl risk,sg,gas,size⟩

private theorem fromPors16 {rawCap : Bool} {scope : Layers} {d u k a w l s m t b v sg g : ℕ}
    (ok : admits scope d) (rawBound : v≤450)
    (x : GasCapPorsUpper.Fits 16 d u k a w l s m t b sg v g) : pors false rawCap scope b := by
  refine ⟨d,u,k,a,w,l,s,m,t,ok,x.layerCount,x.layerHeight,x.fewTimeCount,x.fewTimeHeight,
    x.radix,x.length,x.capacity,x.nonempty,x.cutoff,x.signerExact.le.trans x.signerBudget,
    x.populationHeight,x.risk,fun _ ↦ x.verifierExact.le.trans rawBound,?_,x.sizeExact⟩
  apply (GasOnlyBytes.calibrated_cap _ _).mp
  rw [x.verifierExact]
  exact x.gasExact.le.trans x.gasBudget

theorem q16 (rawCap : Bool) (scope : Layers) :
    IsLeast {b | pors false rawCap scope b ∨ fors16 rawCap scope b}
      (GasOnlyBytes.target false true scope) := by
  refine ⟨Or.inl ?_, ?_⟩
  · cases scope
    · exact fromPors16 (by decide) (by decide) GasCapPorsUpper.at16
    · exact fromPors16 (by decide) (by decide) GasCapPorsUpper.at16
    · exact fromPors16 (by decide) (by decide) GasCapPorsUpper.at16hypertree
  · intro b hb
    by_contra! smaller
    have enough : GasOnlyBytes.target false true scope≤4084 := by cases scope <;> decide
    exact (not_lt_of_ge ((GasOnlyBytes.minima false true scope).2
      (hb.imp forgetPors (forgetFors16 (smaller.le.trans enough))))) smaller

end StockGasTransfer

#print axioms StockGasTransfer.q16
