import FloorMinima

namespace StockFlooredWord

open Finset FS.PorsMonotone FS.FloorFors

def risk (q h k a : ℕ) : ℚ :=
  average q (1 / 2^h) (fun r ↦ (1 - (1 - 1 / 2^a)^r)^k)

theorem deployment_le_stock (q h k a : ℕ) (hk : 2 ≤ k) :
    FS.ForsRisk.risk q h k a / (2:ℚ)^a ≤ risk q h k a := by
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
  unfold FS.ForsRisk.risk FS.ForsRisk.hit FS.ForsRisk.miss risk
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
    FS.ForsRisk.risk q h k a * 2^128 ≤ (2:ℚ)^z := by
  have bound := (div_le_iff₀ (by positivity : (0:ℚ) < 2^a)).mp
    ((deployment_le_stock q h k a hk).trans safe)
  calc
    _ ≤ ((1/(2:ℚ)^128)*2^a)*2^128 := mul_le_mul_of_nonneg_right bound (by positivity)
    _ = (2:ℚ)^a := by ring_nf
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hz

theorem firstQuery (q h a : ℕ) (hq : 0<q) :
    1/(2:ℚ)^(h+a) ≤ risk q h 1 a := by
  let p : ℚ := 1/2^h
  let z : ℚ := 1/2^a
  let f : ℕ → ℚ := fun r ↦ 1-(1-z)^r
  have small (n : ℕ) : 1/(2:ℚ)^n ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact one_le_pow₀ (by norm_num)
  have hp : 0≤p := by dsimp [p]; positivity
  have hp' : p≤1 := small h
  have hz : 0≤z := by dsimp [z]; positivity
  have hz' : z≤1 := small a
  have step (r : ℕ) : f r ≤ f (r+1) := by
    dsimp [f]
    rw [pow_succ]
    have mul := mul_le_mul_of_nonneg_left (show 1-z≤1 by linarith)
      (pow_nonneg (sub_nonneg.mpr hz') r)
    linarith
  have avgStep (n : ℕ) : average n p f ≤ average (n+1) p f := by
    rw [avg_step]
    have ordered := pointwise hp hp' n step
    nlinarith [mul_le_mul_of_nonneg_left ordered hp]
  have grow : Monotone (fun n ↦ average n p f) := monotone_nat_of_le_succ avgStep
  have first : average 1 p f=p*z := by
    simp [average, mass, f, Finset.sum_range_succ]
  calc
    _ = p*z := by dsimp [p,z]; rw [pow_add, one_div_mul_one_div]
    _ = average 1 p f := first.symm
    _ ≤ average q p f := grow (by omega)
    _ = risk q h 1 a := by simp [risk,p,z,f]

private def maxProduct (d u : ℕ) := (10000000/d+1)/2^u-2

private def sliceCheck (d u : ℕ) : Bool :=
  if 106≤d*u ∧ d*u≤253 then
    (List.range ((253-d*u)/d+1)).all fun l ↦
      if 0<l then decide ((maxProduct d u/l)^(l+1)≤2^128) else true
  else true

private theorem check : (List.range 254).all (fun d ↦ (List.range 24).all (sliceCheck d)) = true := by
  decide +kernel

private theorem cheapNotCovered (d u l w : ℕ) (hd : 0<d) (hl : 0<l)
    (dd : d<254) (uu : u<24) (hlo : 106≤d*u) (hwords : d*u+d*l≤253)
    (work : d*(2^u*(l*w+2)-1)≤10000000) : w^(l+1)≤2^128 := by
  have outer := List.all_eq_true.mp check d (List.mem_range.mpr dd)
  have inner := List.all_eq_true.mp outer u (List.mem_range.mpr uu)
  have hhi : d*u≤253 := by omega
  simp only [sliceCheck, hlo, hhi, and_self, ite_true] at inner
  have lBound : l≤(253-d*u)/d := (Nat.le_div_iff_mul_le hd).mpr (by
    rw [Nat.mul_comm]
    omega)
  have terminal := List.all_eq_true.mp inner l (List.mem_range.mpr (by omega))
  simp only [hl, ite_true, decide_eq_true_eq] at terminal
  have workDiv : 2^u*(l*w+2)-1≤10000000/d := (Nat.le_div_iff_mul_le hd).mpr
    (by simpa only [Nat.mul_comm] using work)
  have widened : 2^u*(l*w+2)≤10000000/d+1 := by omega
  have lw : l*w+2 ≤ (10000000/d+1)/2^u :=
    (Nat.le_div_iff_mul_le (by positivity : 0<(2:ℕ)^u)).mpr
      (by simpa only [Nat.mul_comm] using widened)
  have wBound : w≤maxProduct d u/l := (Nat.le_div_iff_mul_le hl).mpr (by
    unfold maxProduct
    rw [Nat.mul_comm]
    omega)
  exact (Nat.pow_le_pow_left wBound _).trans terminal

/-- A stock k=1 profile cannot fit even the relaxed signer and byte budgets. -/
theorem notCheap (q d u a w l s : ℕ) (hq : 0<q) (hd : 0<d) (hl : 0<l)
    (cap : 2^128<w^(l+1)) (safe : risk q (d*u) 1 a≤1/(2:ℚ)^128)
    (sg : sign d u 1 a a w l s≤10000000) : 4084<size d (d*u) 1 a l := by
  by_contra! cheap
  have necessary := (firstQuery q (d*u) a hq).trans safe
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul] at necessary
  have h128 : 128≤d*u+a := by
    by_contra! smaller
    exact (not_lt_of_ge necessary) (pow_lt_pow_right₀ (by norm_num : (1:ℚ)<2) smaller)
  have heightWords : d*u+d*l≤253 := by
    simp only [size,nodes,Nat.sub_self,zero_mul,zero_add] at cheap
    omega
  have da : d≤d*l := Nat.le_mul_of_pos_right _ hl
  have dBound : d<254 := by omega
  have signA : 2^a≤5000000 := by unfold sign at sg; omega
  have ha : a≤22 := by
    by_contra! bad
    have impossible := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 23≤a by omega)).trans signA
    norm_num at impossible
  have base : d*(2^u*(l*w+2)-1)≤10000000 := by
    unfold sign at sg
    have rel := Nat.mul_le_mul_left d (Nat.le_add_right (2^u*(l*w+2)-1) (FS.PorsRadix.attempts w l s))
    omega
  have upperU : 2^u≤10000001 := by
    have bounded := (Nat.le_mul_of_pos_left (2^u*(l*w+2)-1) hd).trans base
    have has : 2^u≤2^u*(l*w+2) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have uBound : u<24 := by
    by_contra! bad
    have impossible := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bad).trans upperU
    norm_num at impossible
  exact (not_lt_of_ge (cheapNotCovered d u l w hd hl dBound uBound (by omega) heightWords base)) cap

theorem sign_mono_z (d u k a z z' w l s : ℕ) (hz : z ≤ z') :
    sign d u k a z w l s ≤ sign d u k a z' w l s := by
  unfold sign
  exact Nat.add_le_add_left
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hz)) _

def rawFors (single : Bool) (p b : ℕ) : Prop :=
  ∃ d u k a z w l s : ℕ, (single=true → d=1) ∧ 0<d ∧ 0<u ∧ 0<k ∧ 0<a ∧ a≤z ∧ 2≤w ∧
    0<l ∧ w^l≤2^128 ∧ 2^128<w^(l+1) ∧ 0<Fintype.card (FS.PorsRadix.layer w l s) ∧
    sign d u k a z w l s≤10000000 ∧ verify d u k a w l s≤450 ∧
    risk (2^p) (d*u) k a≤1/(2:ℚ)^128 ∧ size d (d*u) k a l=b

theorem groundAtA {single : Bool} {p b : ℕ} (profile : rawFors single p b) :
    ∃ d u k a w l s : ℕ, (single=true → d=1) ∧ 0<d ∧ 0<u ∧ 0<k ∧ 0<a ∧ 2≤w ∧
      0<l ∧ w^l≤2^128 ∧ 2^128<w^(l+1) ∧ 0<Fintype.card (FS.PorsRadix.layer w l s) ∧
      sign d u k a a w l s≤10000000 ∧ verify d u k a w l s≤450 ∧
      risk (2^p) (d*u) k a≤1/(2:ℚ)^128 ∧ size d (d*u) k a l=b := by
  obtain ⟨d,u,k,a,z,w,l,s,one,hd,hu,hk,ha,hz,hw,hl,short,cap,live,sg,ve,rs,sz⟩ := profile
  exact ⟨d,u,k,a,w,l,s,one,hd,hu,hk,ha,hw,hl,short,cap,live,
    (sign_mono_z d u k a a z w l s hz).trans sg,ve,rs,sz⟩

private theorem porsProfile {p d u k a w l s m b sg ve : ℕ} {single : Bool}
    (one : single=true → d=1) (x : FloorUpper.Fits p d u k a w l s m b sg ve) :
    FloorSizes.pors single p b :=
  ⟨d,u,k,a,w,l,s,m,one,x.layerCount,x.layerHeight,x.fewTimeCount,x.fewTimeHeight,x.radix,x.length,
   x.short.le,x.nextCovers,x.nonempty,x.cutoff,x.signerExact.le.trans x.signerBudget,
   x.verifierExact.le.trans x.verifierBudget,x.risk,x.sizeExact⟩

theorem porsWitnesses :
    FloorUpper.Fits 16 2 12 9 13 24 27 466 83 2760 9675993 431 ∧
    FloorUpper.Fits 20 2 12 8 16 24 27 463 95 2936 9981219 448 ∧
    FloorUpper.Fits 16 1 14 10 16 13 34 281 124 2948 9765487 278 ∧
    FloorUpper.Fits 20 1 14 13 16 13 34 285 170 3732 9990057 323 :=
  ⟨FloorUpper.twoLayer.1,FloorUpper.twoLayer.2,FloorUpper.oneLayer.1,FloorUpper.oneLayer.2⟩

theorem minima (single : Bool) (p : ℕ) (budget : p=16 ∨ p=20) :
    IsLeast {b : ℕ | FloorSizes.pors single p b ∨ rawFors single p b}
      (FloorSizes.target single p) := by
  have prior := FloorSizes.minima single p budget
  refine ⟨Or.inl ?_, ?_⟩
  · cases single <;> rcases budget with rfl|rfl
    · exact porsProfile (by simp) porsWitnesses.1
    · exact porsProfile (by simp) porsWitnesses.2.1
    · exact porsProfile (by simp) porsWitnesses.2.2.1
    · exact porsProfile (by simp) porsWitnesses.2.2.2
  · intro b feasible
    rcases feasible with hp|hf
    · exact prior.2 (Or.inl hp)
    · obtain ⟨d,u,k,a,w,l,s,one,hd,hu,hk,ha,hw,hl,short,cap,live,sg,ve,rs,sz⟩ :=
        groundAtA hf
      by_cases two : 2≤k
      · refine prior.2 (Or.inr ⟨d,u,k,a,a,w,l,s,one,hd,hu,hk,ha,le_rfl,hw,hl,
          short,cap,live,sg,ve,?_ ,sz⟩)
        exact stock_implies_deployment _ _ _ _ _ two le_rfl rs
      · have eq : k=1 := by omega
        subst k
        have high := notCheap (2^p) d u a w l s (by positivity) hd hl cap rs sg
        have target : FloorSizes.target single p ≤ 4084 := by
          cases single <;> rcases budget with rfl|rfl <;> decide
        rw [← sz]
        exact target.trans high.le

end StockFlooredWord

#print axioms StockFlooredWord.notCheap
#print axioms StockFlooredWord.minima
#print axioms StockFlooredWord.porsWitnesses

