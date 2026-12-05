import GasOnlyMinima

open Finset ForsSide.GasMoment ForsSide.PorsMonotone

namespace StockFors

def risk (q h k a : ℕ) : ℚ :=
  average q (1 / 2^h) (fun r ↦ (1 - (1 - 1 / 2^a)^r)^k)

def poissonMoment (k : ℕ) (mean : ℚ) : ℚ :=
  ∑ j ∈ range (k+1), (k.stirlingSecond j : ℚ) * mean^j

theorem moment_le_poisson (q k : ℕ) (p : ℚ) (hp : 0 ≤ p) :
    moment q k p ≤ poissonMoment k (q*p) := by
  unfold moment poissonMoment
  apply sum_le_sum
  intro j _
  rw [mul_pow, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp _)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast (by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow q j : j.factorial * q.choose j ≤ q^j)

theorem risk_le_poisson (q h k a : ℕ) :
    risk q h k a ≤ poissonMoment k (q * (1 / 2^h)) * (1 / 2^a)^k := by
  have first := fors_upper q h (k+1) a
  simp only [Nat.add_sub_cancel] at first
  exact first.trans (mul_le_mul_of_nonneg_right
    (moment_le_poisson _ _ _ (by positivity)) (by positivity))

theorem moment4084 : poissonMoment 13 64 = 902327509006335407812672 := by
  norm_num [poissonMoment, Finset.sum_range_succ, Nat.stirlingSecond]

theorem moment3192 : poissonMoment 8 (1/16) = 3527912385 / (16:ℚ)^8 := by
  norm_num [poissonMoment, Finset.sum_range_succ, Nat.stirlingSecond]

theorem stock4084 : risk 1048576 14 13 16 ≤ 1 / (2:ℚ)^128 := by
  apply (risk_le_poisson ..).trans
  rw [show ((1048576:ℕ):ℚ)*(1/2^14) = 64 by norm_num, moment4084]
  norm_num

theorem stock3192 : risk 1048576 24 8 16 ≤ 1 / (2:ℚ)^128 := by
  apply (risk_le_poisson ..).trans
  rw [show ((1048576:ℕ):ℚ)*(1/2^24) = 1/16 by norm_num, moment3192]
  norm_num

theorem deployment_le_stock (q h k a : ℕ) (hk : 2 ≤ k) :
    ForsSide.ForsRisk.risk q h k a / (2:ℚ)^a ≤ risk q h k a := by
  let p : ℚ := 1 / 2^h
  let b : ℚ := 1 / 2^a
  have dyadic (n : ℕ) : 1 / (2:ℚ)^n ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    simpa only [one_mul] using (one_le_pow₀ (by norm_num) : (1:ℚ) ≤ 2^n)
  have pb : 0 ≤ b := by dsimp [b]; positivity
  have bb : b ≤ 1 := dyadic a
  have hmiss : 0 ≤ 1-b := sub_nonneg.mpr bb
  have hmiss' : 1-b ≤ 1 := by linarith
  have pp : 0 ≤ p := by dsimp [p]; positivity
  have row := pointwise pp (dyadic h) q
    (f := fun r ↦ b * (1-(1-b)^r)^(k-1)) (g := fun r ↦ (1-(1-b)^r)^k) (by
      intro r
      cases r with
      | zero => simp [show k-1 ≠ 0 by omega]
      | succ r =>
        have rBound : (1-b)^r ≤ 1 := pow_le_one₀ hmiss hmiss'
        have mulBound := mul_le_mul_of_nonneg_right rBound hmiss
        have hitLower : b ≤ 1-(1-b)^r.succ := by
          rw [pow_succ]
          linarith
        have hitNonneg := pb.trans hitLower
        calc
          _ ≤ (1-(1-b)^r.succ) * (1-(1-b)^r.succ)^(k-1) :=
            mul_le_mul_of_nonneg_right hitLower (pow_nonneg hitNonneg _)
          _ = _ := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)])
  unfold ForsSide.ForsRisk.risk ForsSide.ForsRisk.hit ForsSide.ForsRisk.miss risk
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  change average q p (fun r ↦ (1-(1-b)^r)^(k-1)) / (2:ℚ)^a ≤ _
  rw [div_eq_mul_inv, ← one_div ((2:ℚ)^a)]
  change average q p (fun r ↦ (1-(1-b)^r)^(k-1)) * b ≤ _
  unfold average at row ⊢
  rw [Finset.sum_mul]
  convert row using 1
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem stock_implies_deployment (q h k a z : ℕ) (hk : 2 ≤ k) (hz : a ≤ z)
    (safe : risk q h k a ≤ 1 / (2:ℚ)^128) :
    ForsSide.ForsRisk.risk q h k a * 2^128 ≤ (2:ℚ)^z := by
  have bound := (div_le_iff₀ (by positivity : (0:ℚ) < 2^a)).mp
    ((deployment_le_stock q h k a hk).trans safe)
  calc
    _ ≤ ((1/(2:ℚ)^128)*2^a)*2^128 := mul_le_mul_of_nonneg_right bound (by positivity)
    _ = (2:ℚ)^a := by ring_nf
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hz

theorem costs4084 : ForsSide.GasWitness.fors 1048576 1 14 13 16 16 13 35 285
    4084 357 9996958 170987 := ForsSide.GasWitness.capped_s20f

theorem costs3192 : ForsSide.GasWitness.fors 1048576 2 12 8 16 16 27 27 522
    3192 509 9922654 186234 := ForsSide.GasWitness.capped_a20f

theorem exactSourceGas :
    GasOnlyBytes.charge 4084 (357+1) = 170987 ∧
    GasOnlyBytes.charge 3192 (509+1) = 186234 := by decide +kernel

open ForsSide.FS

/-- Full-word fixed-zero FORS cost domain with the stock security predicate. -/
def feasible (single rawCap : Bool) (minLayers b : ℕ) : Prop :=
  ∃ d u k a w l s : ℕ,
    0<d ∧ minLayers≤d ∧ 0<u ∧ 2≤k ∧ 0<a ∧ 2≤w ∧ 0<l ∧
    (single=true → d=1) ∧ 2^128≤w^l ∧ 0<Fintype.card (ForsSide.PorsRadix.layer w l s) ∧
    risk 1048576 (d*u) k a≤1/(2:ℚ)^128 ∧
    sign d u k a a w l s≤10000000 ∧
    (rawCap=true → verify d u k a w l s≤450) ∧
    GasOnlyBytes.charge b (verify d u k a w l s+1)≤189168 ∧ b=size d (d*u) k a l

theorem lower (single rawCap : Bool) (m b : ℕ) (ok : feasible single rawCap m b) :
    (if single then 4084 else 3192) ≤ b := by
  obtain ⟨d,u,k,a,w,l,s,hd,hm,hu,hk,ha,hw,hl,one,cap,live,secure,sg,_,gas,sz⟩ := ok
  have weak : ForsSide.FS.feasible true true single b m :=
    ⟨d,u,k,a,a,w,l,s,hd,hm,hu,hk,ha,by omega,hl,le_rfl,fun _ ↦ rfl,one,cap,live,
      stock_implies_deployment _ _ _ _ _ hk le_rfl secure,sg,(source_cap _ _).mpr gas,sz⟩
  simpa [target] using ForsSide.FS.lower true true single weak

private theorem fromWitness (single rawCap : Bool) (m d u k a w l s b v signCount gas : ℕ)
    (hd : 0<d) (hm : m≤d) (hu : 0<u) (hk : 2≤k) (ha : 0<a) (hw : 2≤w) (hl : 0<l)
    (one : single=true → d=1) (hv : rawCap=true → v≤450)
    (sec : risk 1048576 (d*u) k a≤1/(2:ℚ)^128) (sg : signCount≤10000000) (hg : gas≤189168)
    (witness : ForsSide.GasWitness.fors 1048576 d u k a a w l s b v signCount gas) :
    feasible single rawCap m b := by
  obtain ⟨_,cap,live,_,sz,verifyEq,signEq,gasEq⟩ := witness
  change v=verify d u k a w l s at verifyEq
  change signCount=sign d u k a a w l s at signEq
  refine ⟨d,u,k,a,w,l,s,hd,hm,hu,hk,ha,hw,hl,one,cap,live,sec,?_,?_,?_,?_⟩
  · rwa [← signEq]
  · rwa [← verifyEq]
  · apply (source_cap _ _).mp
    rwa [← verifyEq,← gasEq]
  · unfold size nodes
    omega

theorem minimum4084 (rawCap : Bool) : IsLeast {b | feasible true rawCap 1 b} 4084 := by
  refine ⟨?_, fun b ok ↦ lower true rawCap 1 b ok⟩
  exact fromWitness true rawCap 1 1 14 13 16 13 35 285 4084 357 9996958 170987
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ ↦ rfl) (fun _ ↦ by decide) stock4084 (by decide) (by decide) costs4084

theorem minimum3192 (m : ℕ) (hm : m≤2) : IsLeast {b | feasible false false m b} 3192 := by
  refine ⟨?_, fun b ok ↦ lower false false m b ok⟩
  exact fromWitness false false m 2 12 8 16 27 27 522 3192 509 9922654 186234
    (by decide) hm (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) stock3192 (by decide) (by decide) costs3192

theorem joint4084 (rawCap : Bool) :
    IsLeast {b | feasible true rawCap 1 b ∨ GasOnlyBytes.pors true .single b} 4084 := by
  refine ⟨Or.inl (minimum4084 rawCap).1, ?_⟩
  intro b hb
  rcases hb with h | h
  · exact (minimum4084 rawCap).2 h
  · exact (GasOnlyBytes.porsSingle20 b h).elim

theorem joint3192 (scope : GasOnlyBytes.Layers) (hs : GasOnlyBytes.singleLayer scope = false) :
    IsLeast {b | feasible false false (GasOnlyBytes.minimumLayers scope) b ∨
      GasOnlyBytes.pors true scope b} 3192 := by
  have layers : GasOnlyBytes.minimumLayers scope ≤ 2 := by cases scope <;> decide
  have p := GasOnlyBytes.porsMinima true scope
  simp only [hs, Bool.and_false, Bool.false_eq_true, ite_false, GasOnlyBytes.porsTarget, ite_true] at p
  refine ⟨Or.inl (minimum3192 _ layers).1, ?_⟩
  intro b hb
  rcases hb with h | h
  · exact (minimum3192 _ layers).2 h
  · exact (by decide : 3192 ≤ 3544).trans (p.2 h)

/-- The two q20 optima, their exact attaining profiles, and source gas costs. -/
theorem results :
    (∀ rawCap, IsLeast {b | feasible true rawCap 1 b ∨ GasOnlyBytes.pors true .single b} 4084) ∧
    (∀ scope, GasOnlyBytes.singleLayer scope = false →
      IsLeast {b | feasible false false (GasOnlyBytes.minimumLayers scope) b ∨
        GasOnlyBytes.pors true scope b} 3192) ∧
    (risk 1048576 14 13 16 ≤ 1 / (2:ℚ)^128 ∧
      ForsSide.GasWitness.fors 1048576 1 14 13 16 16 13 35 285 4084 357 9996958 170987) ∧
    (risk 1048576 24 8 16 ≤ 1 / (2:ℚ)^128 ∧
      ForsSide.GasWitness.fors 1048576 2 12 8 16 16 27 27 522 3192 509 9922654 186234) ∧
    GasOnlyBytes.charge 4084 (357+1) = 170987 ∧ GasOnlyBytes.charge 3192 (509+1) = 186234 :=
  ⟨joint4084, joint3192, ⟨stock4084, costs4084⟩, ⟨stock3192, costs3192⟩, exactSourceGas⟩

end StockFors

#print axioms StockFors.stock4084
#print axioms StockFors.stock3192
#print axioms StockFors.stock_implies_deployment
#print axioms StockFors.costs4084
#print axioms StockFors.costs3192
#print axioms StockFors.minimum4084
#print axioms StockFors.minimum3192
#print axioms StockFors.joint4084
#print axioms StockFors.joint3192
#print axioms StockFors.results
