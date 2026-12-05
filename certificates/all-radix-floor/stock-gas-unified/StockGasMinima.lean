import RawBudget
import StockGasTransfer

namespace StockGasMinima

open GasOnlyBytes (Layers minimumLayers singleLayer admits charge)
open ForsSide.FS (sign verify size)

def queries (high : Bool) : ℕ := if high then 1048576 else 65536

/-- Stock vanilla risk and source gas. The raw cap is independent of the gas cap. -/
def fixedFors (high rawCap : Bool) (scope : Layers) (b : ℕ) : Prop :=
  ∃ d u k a w l s : ℕ, admits scope d ∧ 0<d ∧ 0<u ∧ 0<k ∧ 0<a ∧ 2≤w ∧ 0<l ∧
    2^128≤w^l ∧ 0<Fintype.card (ForsSide.PorsRadix.layer w l s) ∧
    StockFors.risk (queries high) (d*u) k a≤1/(2:ℚ)^128 ∧ sign d u k a a w l s≤10000000 ∧
    (rawCap=true → verify d u k a w l s≤450) ∧
    charge b (verify d u k a w l s+1)≤189168 ∧ b=size d (d*u) k a l

/-- Optional extra signer grinding. The stock risk, size and verifier cost
    have no grinding parameter. -/
def fors (high rawCap fixed : Bool) (scope : Layers) (b : ℕ) : Prop :=
  ∃ d u k a z w l s : ℕ, admits scope d ∧ 0<d ∧ 0<u ∧ 0<k ∧ 0<a ∧ 2≤w ∧ 0<l ∧
    a≤z ∧ (fixed=true → a=z) ∧ 2^128≤w^l ∧
    0<Fintype.card (ForsSide.PorsRadix.layer w l s) ∧
    StockFors.risk (queries high) (d*u) k a≤1/(2:ℚ)^128 ∧ sign d u k a z w l s≤10000000 ∧
    (rawCap=true → verify d u k a w l s≤450) ∧
    charge b (verify d u k a w l s+1)≤189168 ∧ b=size d (d*u) k a l

theorem fors_iff (high rawCap fixed : Bool) (scope : Layers) (b : ℕ) :
    fors high rawCap fixed scope b ↔ fixedFors high rawCap scope b := by
  constructor
  · rintro ⟨d,u,k,a,z,w,l,s,adm,hd,hu,hk,ha,hw,hl,hz,_,cap,live,risk,sg,raw,gas,sz⟩
    have monotone : sign d u k a a w l s ≤ sign d u k a z w l s := by
      unfold sign
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hz)) _
    exact ⟨d,u,k,a,w,l,s,adm,hd,hu,hk,ha,hw,hl,cap,live,risk,monotone.trans sg,raw,gas,sz⟩
  · rintro ⟨d,u,k,a,w,l,s,adm,hd,hu,hk,ha,hw,hl,cap,live,risk,sg,raw,gas,sz⟩
    exact ⟨d,u,k,a,a,w,l,s,adm,hd,hu,hk,ha,hw,hl,le_rfl,fun _ ↦ rfl,
      cap,live,risk,sg,raw,gas,sz⟩

private theorem q20from {rawCap : Bool} {scope : Layers} {b : ℕ}
    (x : StockFors.feasible (singleLayer scope) rawCap (minimumLayers scope) b) :
    fixedFors true rawCap scope b := by
  obtain ⟨d,u,k,a,w,l,s,hd,hm,hu,hk,ha,hw,hl,one,cap,live,risk,sg,raw,gas,sz⟩ := x
  exact ⟨d,u,k,a,w,l,s,⟨hm,one⟩,hd,hu,by omega,ha,hw,hl,cap,live,risk,sg,raw,gas,sz⟩

/-- The separate k=1 proof permits the use of the earlier k≥2 gas theorems. -/
private theorem q20to {rawCap : Bool} {scope : Layers} {b : ℕ} (small : b≤4084)
    (x : fixedFors true rawCap scope b) :
    StockFors.feasible (singleLayer scope) rawCap (minimumLayers scope) b := by
  obtain ⟨d,u,k,a,w,l,s,adm,hd,hu,hk,ha,hw,hl,cap,live,risk,sg,raw,gas,sz⟩ := x
  have two : 2≤k := by
    by_contra! few
    have one : k=1 := by omega
    subst k
    have notCheap := StockKOne.notCheap 1048576 d u a w l s (by decide) hd hl cap risk sg
    rw [← sz] at notCheap
    exact (not_lt_of_ge small) notCheap
  exact ⟨d,u,k,a,w,l,s,hd,adm.1,hu,two,ha,hw,hl,adm.2,cap,live,risk,sg,raw,gas,sz⟩

theorem vanilla_eq (q h k a : ℕ) :
    RawBudget.GasCappedFors.vanillaRisk q h k a = StockFors.risk q h k a := by
  unfold RawBudget.GasCappedFors.vanillaRisk RawBudget.ForsRisk.risk StockFors.risk
  change RawBudget.PorsMonotone.average q (1/(2:ℚ)^h) _ =
    RawBudget.PorsMonotone.average q (1/(2:ℚ)^h) _
  apply congrArg (RawBudget.PorsMonotone.average q (1/(2:ℚ)^h))
  funext r
  simp only [RawBudget.ForsRisk.hit, RawBudget.ForsRisk.miss, Nat.cast_pow, Nat.cast_ofNat, show k+1-1=k by omega]

private theorem lower3288 {scope : Layers} {b : ℕ} (cheap : b≤4084)
    (x : fixedFors true true scope b) : 3288≤b := by
  obtain ⟨d,u,k,a,w,l,s,hd,hm,hu,hk,ha,hw,hl,one,cap,live,risk,sg,raw,gas,rfl⟩ := q20to cheap x
  apply RawBudget.GasCappedFors.stock_q20_lower d u k a w l s hd hu hk ha hl (by omega)
    cap live (raw rfl) sg
  rw [vanilla_eq]
  exact risk

private theorem byteSign (w l s b v n g : ℕ)
    (row : RawBudget.StockFors.costs w l s b v n g) :
    n=sign 2 12 8 16 16 w l s := by
  obtain ⟨_,_,_,_,_,_,sg,_⟩ := row
  exact sg

private theorem attained3288 (scope : Layers) (notOne : singleLayer scope=false) :
    fixedFors true true scope 3288 := by
  obtain ⟨hw,hl,cap,live,sz,raw,_,_⟩ := RawBudget.StockFors.byteWitness
  change 0<Fintype.card (ForsSide.PorsRadix.layer 20 30 422) at live
  change 445=verify 2 12 8 16 20 30 422 at raw
  have sg := byteSign _ _ _ _ _ _ _ RawBudget.StockFors.byteWitness
  change 3288=size 2 (2*12) 8 16 30 at sz
  have sec := RawBudget.StockFors.stock_q20
  change RawBudget.GasCappedFors.vanillaRisk (2^20) 24 8 16≤1/(2:ℚ)^128 at sec
  rw [vanilla_eq] at sec
  have adm : admits scope 2 := by cases scope <;> simp_all [admits, minimumLayers, singleLayer]
  refine ⟨2,12,8,16,20,30,422,adm,by decide,by decide,by decide,by decide,
    hw,hl,cap,live,sec,?_,?_,?_,sz⟩
  · rw [← sg]; decide
  · intro _
    rw [← raw]; decide
  · rw [← raw]; decide +kernel

def target (high rawCap : Bool) (scope : Layers) : ℕ :=
  if high then
    match scope with
    | .single => 4084
    | _ => if rawCap then 3288 else 3192
  else GasOnlyBytes.target false true scope

private theorem q20single (rawCap : Bool) :
    IsLeast {b | StockGasTransfer.pors true rawCap .single b ∨ fixedFors true rawCap .single b} 4084 := by
  have prior := StockFors.joint4084 rawCap
  refine ⟨Or.inr (q20from (StockFors.minimum4084 rawCap).1), ?_⟩
  intro b h
  by_contra! small
  have overlap : StockFors.feasible true rawCap 1 b ∨ GasOnlyBytes.pors true .single b :=
    h.elim (fun p ↦ Or.inr (StockGasTransfer.forgetPors p)) (fun f ↦ Or.inl (q20to small.le f))
  exact (not_lt_of_ge (prior.2 overlap)) small

private theorem q20otherGas (scope : Layers) (notOne : singleLayer scope=false) :
    IsLeast {b | StockGasTransfer.pors true false scope b ∨ fixedFors true false scope b} 3192 := by
  have prior := StockFors.joint3192 scope notOne
  have hm : minimumLayers scope≤2 := by cases scope <;> decide
  have witness : StockFors.feasible (singleLayer scope) false (minimumLayers scope) 3192 := by
    simpa only [Set.mem_ofPred_eq,notOne] using (StockFors.minimum3192 _ hm).1
  refine ⟨Or.inr (q20from witness), ?_⟩
  intro b h
  by_contra! small
  have cheap : b≤4084 := by omega
  have overlap : StockFors.feasible false false (minimumLayers scope) b ∨ GasOnlyBytes.pors true scope b :=
    h.elim (fun p ↦ Or.inr (StockGasTransfer.forgetPors p)) (fun f ↦ Or.inl (by simpa only [notOne] using q20to cheap f))
  exact (not_lt_of_ge (prior.2 overlap)) small

private theorem q20otherBoth (scope : Layers) (notOne : singleLayer scope=false) :
    IsLeast {b | StockGasTransfer.pors true true scope b ∨ fixedFors true true scope b} 3288 := by
  refine ⟨Or.inr (attained3288 scope notOne), ?_⟩
  intro b h
  by_contra! small
  rcases h with hp|hf
  · have p := GasOnlyBytes.porsMinima true scope
    simp only [notOne, Bool.and_false, Bool.false_eq_true, ite_false, GasOnlyBytes.porsTarget, ite_true] at p
    have bound := p.2 (StockGasTransfer.forgetPors hp)
    omega
  · have bound := lower3288 (by omega) hf
    omega

theorem fixedMinima (high rawCap : Bool) (scope : Layers) :
    IsLeast {b | StockGasTransfer.pors high rawCap scope b ∨ fixedFors high rawCap scope b}
      (target high rawCap scope) := by
  cases high with
  | false => exact StockGasTransfer.q16 rawCap scope
  | true =>
    cases scope with
    | single => exact q20single rawCap
    | any =>
      cases rawCap with
      | false => exact q20otherGas .any rfl
      | true => exact q20otherBoth .any rfl
    | multiple =>
      cases rawCap with
      | false => exact q20otherGas .multiple rfl
      | true => exact q20otherBoth .multiple rfl

/-- Both signer-grinding modes have the same byte minima. -/
theorem results (high rawCap fixed : Bool) (scope : Layers) :
    IsLeast {b | StockGasTransfer.pors high rawCap scope b ∨ fors high rawCap fixed scope b}
      (target high rawCap scope) := by
  have domains : {b | StockGasTransfer.pors high rawCap scope b ∨ fors high rawCap fixed scope b} =
      {b | StockGasTransfer.pors high rawCap scope b ∨ fixedFors high rawCap scope b} := by
    ext b
    exact or_congr Iff.rfl (fors_iff high rawCap fixed scope b)
  rw [domains]
  exact fixedMinima high rawCap scope

end StockGasMinima

#print axioms StockGasMinima.results
