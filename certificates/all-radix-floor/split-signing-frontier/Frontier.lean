import MixedAttainment
open Finset
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace MixedFrontier
open SplitWitness PorsOctopus PorsCdf PorsCapacity PorsBaseAux PorsModel
open SingleUpper
private theorem geometric (B w : ℕ) (hb : 1<B) :
    (∑ d : Fin w, B^d.val)=(B^w-1)/(B-1) := by
  rw [Fin.sum_univ_eq_sum_range (fun d ↦ B^d) w]
  have scaled (n : ℕ) : (∑ d ∈ Finset.range n, B^d)*(B-1)=B^n-1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,Nat.add_mul,ih,pow_succ,Nat.mul_sub_left_distrib,Nat.mul_one]
      have hlo : 0<B^n := by positivity
      have hhi : B^n≤B^n*B := Nat.le_mul_of_pos_right _ (by omega)
      omega
  rw [←scaled w,Nat.mul_div_cancel _ (by omega)]

private theorem word (x : Layer) (radix : x.radix^x.length<2^160-1) :
    wordCount x =
      ((((2^160)^x.radix-1)/(2^160-1))^x.length / (2^160)^x.target %
        (2^160)) % (2^160-1) := by
  change GasWitness.words x.radix x.length x.target = _
  rw [GasWitness.wordValue _ _ _ radix, geometric _ _ (by decide)]

structure Checked (high : Bool) (p : MixedSignature.Profile) (b s v t ops gas : ℕ) : Prop where
  feasible : MixedSignature.Feasible high p
  byteSize : MixedSignature.bytes p=b
  signerWork : MixedSignature.work p+MixedSignature.few p+2*MixedSignature.trials p p.m=s
  rawHashes : MixedSignature.raw p=v
  treeHeight : heightOf p.k p.a t
  operations : MixedSignature.raw p+p.m+5*t+26=ops
  sourceGas : charge (MixedSignature.bytes p) ops=gas

private def lift (x : Layer) : SplitShape.Layer :=
  ⟨x.height,x.radix,x.length,x.target⟩

private theorem sumPair (k a m : ℕ) (x y : Layer) (g : SplitShape.Layer → ℕ) :
    (∑ i, g ((MixedAttainment.pair k a m x y).x i))=g (lift x)+g (lift y) := by
  change (∑ i : Fin 2, g (Fin.cases (lift x) (fun _ ↦ lift y) i))=g (lift x)+g (lift y)
  exact Fin.sum_univ_two _

private theorem validLift (x : Layer) (capacity : canonical x) (live : 0<wordCount x) :
    SplitShape.valid (lift x) := by
  obtain ⟨hp,wr,lp,_,_,full⟩ := capacity
  refine ⟨hp,wr,lp,full,?_⟩
  unfold wordCount at live
  exact live

private theorem acceptsPair (k a m j : ℕ) (x y : Layer) :
    MixedSignature.accepts (MixedAttainment.pair k a m x y) j ↔ SplitWitness.accepts x y k a j := by
  have workEq : MixedSignature.work (MixedAttainment.pair k a m x y)=work x+work y :=
    sumPair k a m x y SplitShape.work
  have gasEq : MixedSignature.gas (MixedAttainment.pair k a m x y)=layerGas x+layerGas y := by
    unfold MixedSignature.gas
    rw [workEq,sumPair k a m x y (fun z ↦ SplitPorsOther.shift z.u z.l)]
    have shift (z : Layer) : layerGas z = 42*work z+SplitPorsOther.shift (lift z).u (lift z).l := rfl
    rw [shift x,shift y]
    omega
  unfold MixedSignature.accepts SplitWitness.accepts acceptFrom
  rw [gasEq]
  simp only [MixedSignature.few,MixedSignature.trials,MixedAttainment.pair,SplitPorsOther.reference,
    SplitPorsOther.hashGas,PorsBaseAux.th,Nat.add_assoc]

private theorem fromFits (high : Bool) (k a m t : ℕ) (x y : Layer) (cx cy b s v ops g : ℕ)
    (hk : 0<k) (ha : 0<a)
    (cert : Fits (2^(if high then 20 else 16)) k a m t x y cx cy b s v ops g) :
    Checked high (MixedAttainment.pair k a m x y) b s v t ops g := by
  let p := MixedAttainment.pair k a m x y
  have hp : MixedSignature.height p=x.height+y.height := sumPair k a m x y SplitShape.Layer.u
  have lengthEq : (∑ i, (p.x i).l)=x.length+y.length := sumPair k a m x y SplitShape.Layer.l
  have byteEq : MixedSignature.bytes p=b := by
    unfold MixedSignature.bytes
    rw [hp,lengthEq]
    change 40+16*(x.height+y.height+k+m+(x.length+y.length))=b
    have eq := cert.byteSize
    omega
  have rawEq : MixedSignature.raw p=v := by
    unfold MixedSignature.raw
    rw [hp,sumPair k a m x y]
    change 1+k+m+(x.height+y.height)+4+(deficit x+deficit y)=v
    have eq := cert.rawHashes
    omega
  have signEq : MixedSignature.work p+MixedSignature.few p+2*MixedSignature.trials p p.m=s := by
    have workEq : MixedSignature.work p=work x+work y := sumPair k a m x y SplitShape.work
    rw [workEq]
    exact cert.signerWork
  have selected : MixedSignature.choice p := by
    have c : MixedSignature.choice p ↔ SplitWitness.choice x y k a m := by
      unfold p MixedSignature.choice SplitWitness.choice
      simp only [acceptsPair]
      rfl
    exact c.mpr cert.chosen
  have liveX := validLift x cert.layerOne (cert.countOne.symm ▸ cert.countOnePositive)
  have liveY := validLift y cert.layerTwo (cert.countTwo.symm ▸ cert.countTwoPositive)
  refine ⟨⟨by change 0<2; decide,hk,ha,?_,?_,selected,
    signEq.le.trans cert.signerCap,rawEq.le.trans cert.rawCap⟩,byteEq,signEq,rawEq,
    cert.populationHeight,?_,?_⟩
  · intro i
    change Fin 2 at i
    fin_cases i
    · exact liveX
    · exact liveY
  · rw [hp]
    change clippedRisk (2^(if high then 20 else 16)) (x.height+y.height) k a≤1/(2:ℚ)^128
    exact cert.safe
  · rw [rawEq]
    exact cert.operations
  · rw [byteEq]
    exact cert.gas

private theorem word_18_31_390 (h : ℕ) :
    wordCount ⟨h,18,31,390⟩=480398555946617332305778533599895 := by
  have same : wordCount (⟨h,18,31,390⟩ : Layer)=wordCount ⟨1,18,31,390⟩ := rfl
  rw [same]
  have cardinality := word (⟨1,18,31,390⟩ : Layer) (by decide)
  refine cardinality.trans ?_
  decide +kernel

private theorem word_20_30_419 (h : ℕ) :
    wordCount ⟨h,20,30,419⟩=1098662451741915315290641415442720 := by
  have same : wordCount (⟨h,20,30,419⟩ : Layer)=wordCount ⟨1,20,30,419⟩ := rfl
  rw [same]
  have cardinality := word (⟨1,20,30,419⟩ : Layer) (by decide)
  refine cardinality.trans ?_
  decide +kernel

private theorem word_20_30_420 (h : ℕ) :
    wordCount ⟨h,20,30,420⟩=944177510669571351051502766093234 := by
  have same : wordCount (⟨h,20,30,420⟩ : Layer)=wordCount ⟨1,20,30,420⟩ := rfl
  rw [same]
  have cardinality := word (⟨1,20,30,420⟩ : Layer) (by decide)
  refine cardinality.trans ?_
  decide +kernel

private theorem word_20_30_422 (h : ℕ) :
    wordCount ⟨h,20,30,422⟩=694200346091562779220213151609650 := by
  have same : wordCount (⟨h,20,30,422⟩ : Layer)=wordCount ⟨1,20,30,422⟩ := rfl
  rw [same]
  have cardinality := word (⟨1,20,30,422⟩ : Layer) (by decide)
  refine cardinality.trans ?_
  decide +kernel

private theorem word_20_30_423 (h : ℕ) :
    wordCount ⟨h,20,30,423⟩=593905110425509510865108074541600 := by
  have same : wordCount (⟨h,20,30,423⟩ : Layer)=wordCount ⟨1,20,30,423⟩ := rfl
  rw [same]
  have cardinality := word (⟨1,20,30,423⟩ : Layer) (by decide)
  refine cardinality.trans ?_
  decide +kernel

private theorem word_22_29_445 (h : ℕ) :
    wordCount ⟨h,22,29,445⟩=1460118078011157875394393215274566 := by
  have same : wordCount (⟨h,22,29,445⟩ : Layer)=wordCount ⟨1,22,29,445⟩ := rfl
  rw [same]
  have cardinality := word (⟨1,22,29,445⟩ : Layer) (by decide)
  refine cardinality.trans ?_
  decide +kernel

private theorem word_22_29_455 (h : ℕ) :
    wordCount ⟨h,22,29,455⟩=357308892497055016990177239947897 := by
  have same : wordCount (⟨h,22,29,455⟩ : Layer)=wordCount ⟨1,22,29,455⟩ := rfl
  rw [same]
  have cardinality := word (⟨1,22,29,455⟩ : Layer) (by decide)
  refine cardinality.trans ?_
  decide +kernel

private theorem word_24_28_479 (h : ℕ) :
    wordCount ⟨h,24,28,479⟩=305670298156843523972495813007328 := by
  have same : wordCount (⟨h,24,28,479⟩ : Layer)=wordCount ⟨1,24,28,479⟩ := rfl
  rw [same]
  have cardinality := word (⟨1,24,28,479⟩ : Layer) (by decide)
  refine cardinality.trans ?_
  decide +kernel

private theorem word_24_28_480 (h : ℕ) :
    wordCount ⟨h,24,28,480⟩=267430424425333060053132225839458 := by
  have same : wordCount (⟨h,24,28,480⟩ : Layer)=wordCount ⟨1,24,28,480⟩ := rfl
  rw [same]
  have cardinality := word (⟨1,24,28,480⟩ : Layer) (by decide)
  refine cardinality.trans ?_
  decide +kernel

private theorem word_24_28_481 (h : ℕ) :
    wordCount ⟨h,24,28,481⟩=233704037048969705853265481527768 := by
  have same : wordCount (⟨h,24,28,481⟩ : Layer)=wordCount ⟨1,24,28,481⟩ := rfl
  rw [same]
  have cardinality := word (⟨1,24,28,481⟩ : Layer) (by decide)
  refine cardinality.trans ?_
  decide +kernel

private theorem word_27_27_523 (h : ℕ) :
    wordCount ⟨h,27,27,523⟩=324345412017962169071436837210834 := by
  have same : wordCount (⟨h,27,27,523⟩ : Layer)=wordCount ⟨1,27,27,523⟩ := rfl
  rw [same]
  have cardinality := word (⟨1,27,27,523⟩ : Layer) (by decide)
  refine cardinality.trans ?_
  decide +kernel

attribute [local irreducible] PorsCdf.count PorsModel.tree wordCount clippedRisk
def q16_0_left : Layer := ⟨12,24,28,481⟩
def q16_0_right : Layer := ⟨12,24,28,480⟩

theorem fits16_0 :
    Fits 65536 9 13 83 17 q16_0_left q16_0_right 233704037048969705853265481527768 267430424425333060053132225839458
      2792 9937264 448 642 205469 := by
  have left : wordCount q16_0_left=233704037048969705853265481527768 := word_24_28_481 12
  have right : wordCount q16_0_right=267430424425333060053132225839458 := word_24_28_480 12
  have chosen : SplitWitness.choice q16_0_left q16_0_right 9 13 83 := by
    refine cutoffFrom q16_0_left q16_0_right 9 13 83 _ _ _ _ _ left right
      c_9_13_82 c_9_13_82 c_9_13_83 (by decide) (by decide) ?_ ?_
    · unfold acceptFrom; decide +kernel
    · unfold acceptFrom; decide +kernel
  have signing : work q16_0_left+work q16_0_right+(3*(9*2^13)-1)+2*cost (tree 9 13) 9 13 83=9937264 := by
    refine signerFrom q16_0_left q16_0_right 9 13 83 _ _ _ 9937264 left right c_9_13_83 ?_
    decide +kernel
  refine ⟨by unfold canonical; decide,by unfold canonical; decide,left,right,by decide,by decide,chosen,
    ?_,by unfold heightOf; decide,by decide,signing,by decide,by decide,by decide,by decide,by decide⟩
  change clippedRisk 65536 24 9 13≤1/(2:ℚ)^128
  unfold clippedRisk
  exact ExactNine.safe

theorem attain16_0 :
    Checked false (MixedAttainment.pair 9 13 83 q16_0_left q16_0_right) 2792 9937264 448 17 642 205469 :=
  fromFits _ 9 13 83 17 q16_0_left q16_0_right 233704037048969705853265481527768 267430424425333060053132225839458 2792 9937264 448 642 205469 (by decide) (by decide) fits16_0
def q16_1_left : Layer := ⟨12,24,28,480⟩
def q16_1_right : Layer := ⟨12,24,28,480⟩

theorem fits16_1 :
    Fits 65536 9 13 83 17 q16_1_left q16_1_right 267430424425333060053132225839458 267430424425333060053132225839458
      2792 9698479 449 643 205663 := by
  have left : wordCount q16_1_left=267430424425333060053132225839458 := word_24_28_480 12
  have right : wordCount q16_1_right=267430424425333060053132225839458 := word_24_28_480 12
  have chosen : SplitWitness.choice q16_1_left q16_1_right 9 13 83 := by
    refine cutoffFrom q16_1_left q16_1_right 9 13 83 _ _ _ _ _ left right
      c_9_13_82 c_9_13_82 c_9_13_83 (by decide) (by decide) ?_ ?_
    · unfold acceptFrom; decide +kernel
    · unfold acceptFrom; decide +kernel
  have signing : work q16_1_left+work q16_1_right+(3*(9*2^13)-1)+2*cost (tree 9 13) 9 13 83=9698479 := by
    refine signerFrom q16_1_left q16_1_right 9 13 83 _ _ _ 9698479 left right c_9_13_83 ?_
    decide +kernel
  refine ⟨by unfold canonical; decide,by unfold canonical; decide,left,right,by decide,by decide,chosen,
    ?_,by unfold heightOf; decide,by decide,signing,by decide,by decide,by decide,by decide,by decide⟩
  change clippedRisk 65536 24 9 13≤1/(2:ℚ)^128
  unfold clippedRisk
  exact ExactNine.safe

theorem attain16_1 :
    Checked false (MixedAttainment.pair 9 13 83 q16_1_left q16_1_right) 2792 9698479 449 17 643 205663 :=
  fromFits _ 9 13 83 17 q16_1_left q16_1_right 267430424425333060053132225839458 267430424425333060053132225839458 2792 9698479 449 643 205663 (by decide) (by decide) fits16_1
def q16_2_left : Layer := ⟨12,24,28,480⟩
def q16_2_right : Layer := ⟨12,24,28,479⟩

theorem fits16_2 :
    Fits 65536 9 13 83 17 q16_2_left q16_2_right 267430424425333060053132225839458 305670298156843523972495813007328
      2792 9491481 450 644 205857 := by
  have left : wordCount q16_2_left=267430424425333060053132225839458 := word_24_28_480 12
  have right : wordCount q16_2_right=305670298156843523972495813007328 := word_24_28_479 12
  have chosen : SplitWitness.choice q16_2_left q16_2_right 9 13 83 := by
    refine cutoffFrom q16_2_left q16_2_right 9 13 83 _ _ _ _ _ left right
      c_9_13_82 c_9_13_82 c_9_13_83 (by decide) (by decide) ?_ ?_
    · unfold acceptFrom; decide +kernel
    · unfold acceptFrom; decide +kernel
  have signing : work q16_2_left+work q16_2_right+(3*(9*2^13)-1)+2*cost (tree 9 13) 9 13 83=9491481 := by
    refine signerFrom q16_2_left q16_2_right 9 13 83 _ _ _ 9491481 left right c_9_13_83 ?_
    decide +kernel
  refine ⟨by unfold canonical; decide,by unfold canonical; decide,left,right,by decide,by decide,chosen,
    ?_,by unfold heightOf; decide,by decide,signing,by decide,by decide,by decide,by decide,by decide⟩
  change clippedRisk 65536 24 9 13≤1/(2:ℚ)^128
  unfold clippedRisk
  exact ExactNine.safe

theorem attain16_2 :
    Checked false (MixedAttainment.pair 9 13 83 q16_2_left q16_2_right) 2792 9491481 450 17 644 205857 :=
  fromFits _ 9 13 83 17 q16_2_left q16_2_right 267430424425333060053132225839458 305670298156843523972495813007328 2792 9491481 450 644 205857 (by decide) (by decide) fits16_2
def q20_0_left : Layer := ⟨11,24,28,481⟩
def q20_0_right : Layer := ⟨12,20,30,423⟩

theorem fits20_0 :
    Fits 1048576 8 16 95 19 q20_0_left q20_0_right 233704037048969705853265481527768 593905110425509510865108074541600
      2984 9888063 441 657 211454 := by
  have left : wordCount q20_0_left=233704037048969705853265481527768 := word_24_28_481 11
  have right : wordCount q20_0_right=593905110425509510865108074541600 := word_20_30_423 12
  have chosen : SplitWitness.choice q20_0_left q20_0_right 8 16 95 := by
    refine cutoffFrom q20_0_left q20_0_right 8 16 95 _ _ _ _ _ left right
      c_8_16_90 c_8_16_94 c_8_16_95 (by decide) (by decide) ?_ ?_
    · unfold acceptFrom; decide +kernel
    · unfold acceptFrom; decide +kernel
  have signing : work q20_0_left+work q20_0_right+(3*(8*2^16)-1)+2*cost (tree 8 16) 8 16 95=9888063 := by
    refine signerFrom q20_0_left q20_0_right 8 16 95 _ _ _ 9888063 left right c_8_16_95 ?_
    decide +kernel
  refine ⟨by unfold canonical; decide,by unfold canonical; decide,left,right,by decide,by decide,chosen,
    ?_,by unfold heightOf; decide,by decide,signing,by decide,by decide,by decide,by decide,by decide⟩
  change clippedRisk 1048576 23 8 16≤1/(2:ℚ)^128
  unfold clippedRisk
  exact ExactEight.safe

theorem attain20_0 :
    Checked true (MixedAttainment.pair 8 16 95 q20_0_left q20_0_right) 2984 9888063 441 19 657 211454 :=
  fromFits _ 8 16 95 19 q20_0_left q20_0_right 233704037048969705853265481527768 593905110425509510865108074541600 2984 9888063 441 657 211454 (by decide) (by decide) fits20_0
def q20_1_left : Layer := ⟨11,24,28,481⟩
def q20_1_right : Layer := ⟨12,20,30,422⟩

theorem fits20_1 :
    Fits 1048576 8 16 95 19 q20_1_left q20_1_right 233704037048969705853265481527768 694200346091562779220213151609650
      2984 9626860 442 658 211648 := by
  have left : wordCount q20_1_left=233704037048969705853265481527768 := word_24_28_481 11
  have right : wordCount q20_1_right=694200346091562779220213151609650 := word_20_30_422 12
  have chosen : SplitWitness.choice q20_1_left q20_1_right 8 16 95 := by
    refine cutoffFrom q20_1_left q20_1_right 8 16 95 _ _ _ _ _ left right
      c_8_16_90 c_8_16_94 c_8_16_95 (by decide) (by decide) ?_ ?_
    · unfold acceptFrom; decide +kernel
    · unfold acceptFrom; decide +kernel
  have signing : work q20_1_left+work q20_1_right+(3*(8*2^16)-1)+2*cost (tree 8 16) 8 16 95=9626860 := by
    refine signerFrom q20_1_left q20_1_right 8 16 95 _ _ _ 9626860 left right c_8_16_95 ?_
    decide +kernel
  refine ⟨by unfold canonical; decide,by unfold canonical; decide,left,right,by decide,by decide,chosen,
    ?_,by unfold heightOf; decide,by decide,signing,by decide,by decide,by decide,by decide,by decide⟩
  change clippedRisk 1048576 23 8 16≤1/(2:ℚ)^128
  unfold clippedRisk
  exact ExactEight.safe

theorem attain20_1 :
    Checked true (MixedAttainment.pair 8 16 95 q20_1_left q20_1_right) 2984 9626860 442 19 658 211648 :=
  fromFits _ 8 16 95 19 q20_1_left q20_1_right 233704037048969705853265481527768 694200346091562779220213151609650 2984 9626860 442 658 211648 (by decide) (by decide) fits20_1
def q20_2_left : Layer := ⟨11,24,28,480⟩
def q20_2_right : Layer := ⟨12,20,30,422⟩

theorem fits20_2 :
    Fits 1048576 8 16 95 19 q20_2_left q20_2_right 267430424425333060053132225839458 694200346091562779220213151609650
      2984 9388075 443 659 211842 := by
  have left : wordCount q20_2_left=267430424425333060053132225839458 := word_24_28_480 11
  have right : wordCount q20_2_right=694200346091562779220213151609650 := word_20_30_422 12
  have chosen : SplitWitness.choice q20_2_left q20_2_right 8 16 95 := by
    refine cutoffFrom q20_2_left q20_2_right 8 16 95 _ _ _ _ _ left right
      c_8_16_90 c_8_16_94 c_8_16_95 (by decide) (by decide) ?_ ?_
    · unfold acceptFrom; decide +kernel
    · unfold acceptFrom; decide +kernel
  have signing : work q20_2_left+work q20_2_right+(3*(8*2^16)-1)+2*cost (tree 8 16) 8 16 95=9388075 := by
    refine signerFrom q20_2_left q20_2_right 8 16 95 _ _ _ 9388075 left right c_8_16_95 ?_
    decide +kernel
  refine ⟨by unfold canonical; decide,by unfold canonical; decide,left,right,by decide,by decide,chosen,
    ?_,by unfold heightOf; decide,by decide,signing,by decide,by decide,by decide,by decide,by decide⟩
  change clippedRisk 1048576 23 8 16≤1/(2:ℚ)^128
  unfold clippedRisk
  exact ExactEight.safe

theorem attain20_2 :
    Checked true (MixedAttainment.pair 8 16 95 q20_2_left q20_2_right) 2984 9388075 443 19 659 211842 :=
  fromFits _ 8 16 95 19 q20_2_left q20_2_right 267430424425333060053132225839458 694200346091562779220213151609650 2984 9388075 443 659 211842 (by decide) (by decide) fits20_2
def q20_3_left : Layer := ⟨11,24,28,481⟩
def q20_3_right : Layer := ⟨12,20,30,420⟩

theorem fits20_3 :
    Fits 1048576 8 16 95 19 q20_3_left q20_3_right 233704037048969705853265481527768 944177510669571351051502766093234
      2984 9217353 444 660 212036 := by
  have left : wordCount q20_3_left=233704037048969705853265481527768 := word_24_28_481 11
  have right : wordCount q20_3_right=944177510669571351051502766093234 := word_20_30_420 12
  have chosen : SplitWitness.choice q20_3_left q20_3_right 8 16 95 := by
    refine cutoffFrom q20_3_left q20_3_right 8 16 95 _ _ _ _ _ left right
      c_8_16_90 c_8_16_94 c_8_16_95 (by decide) (by decide) ?_ ?_
    · unfold acceptFrom; decide +kernel
    · unfold acceptFrom; decide +kernel
  have signing : work q20_3_left+work q20_3_right+(3*(8*2^16)-1)+2*cost (tree 8 16) 8 16 95=9217353 := by
    refine signerFrom q20_3_left q20_3_right 8 16 95 _ _ _ 9217353 left right c_8_16_95 ?_
    decide +kernel
  refine ⟨by unfold canonical; decide,by unfold canonical; decide,left,right,by decide,by decide,chosen,
    ?_,by unfold heightOf; decide,by decide,signing,by decide,by decide,by decide,by decide,by decide⟩
  change clippedRisk 1048576 23 8 16≤1/(2:ℚ)^128
  unfold clippedRisk
  exact ExactEight.safe

theorem attain20_3 :
    Checked true (MixedAttainment.pair 8 16 95 q20_3_left q20_3_right) 2984 9217353 444 19 660 212036 :=
  fromFits _ 8 16 95 19 q20_3_left q20_3_right 233704037048969705853265481527768 944177510669571351051502766093234 2984 9217353 444 660 212036 (by decide) (by decide) fits20_3
def q20_4_left : Layer := ⟨11,20,30,419⟩
def q20_4_right : Layer := ⟨12,24,28,481⟩

theorem fits20_4 :
    Fits 1048576 8 16 95 19 q20_4_left q20_4_right 1098662451741915315290641415442720 233704037048969705853265481527768
      2984 9204902 445 661 212231 := by
  have left : wordCount q20_4_left=1098662451741915315290641415442720 := word_20_30_419 11
  have right : wordCount q20_4_right=233704037048969705853265481527768 := word_24_28_481 12
  have chosen : SplitWitness.choice q20_4_left q20_4_right 8 16 95 := by
    refine cutoffFrom q20_4_left q20_4_right 8 16 95 _ _ _ _ _ left right
      c_8_16_90 c_8_16_94 c_8_16_95 (by decide) (by decide) ?_ ?_
    · unfold acceptFrom; decide +kernel
    · unfold acceptFrom; decide +kernel
  have signing : work q20_4_left+work q20_4_right+(3*(8*2^16)-1)+2*cost (tree 8 16) 8 16 95=9204902 := by
    refine signerFrom q20_4_left q20_4_right 8 16 95 _ _ _ 9204902 left right c_8_16_95 ?_
    decide +kernel
  refine ⟨by unfold canonical; decide,by unfold canonical; decide,left,right,by decide,by decide,chosen,
    ?_,by unfold heightOf; decide,by decide,signing,by decide,by decide,by decide,by decide,by decide⟩
  change clippedRisk 1048576 23 8 16≤1/(2:ℚ)^128
  unfold clippedRisk
  exact ExactEight.safe

theorem attain20_4 :
    Checked true (MixedAttainment.pair 8 16 95 q20_4_left q20_4_right) 2984 9204902 445 19 661 212231 :=
  fromFits _ 8 16 95 19 q20_4_left q20_4_right 1098662451741915315290641415442720 233704037048969705853265481527768 2984 9204902 445 661 212231 (by decide) (by decide) fits20_4
def q20_5_left : Layer := ⟨11,27,27,523⟩
def q20_5_right : Layer := ⟨12,18,31,390⟩

theorem fits20_5 :
    Fits 1048576 8 16 95 19 q20_5_left q20_5_right 324345412017962169071436837210834 480398555946617332305778533599895
      2984 9204026 447 663 212619 := by
  have left : wordCount q20_5_left=324345412017962169071436837210834 := word_27_27_523 11
  have right : wordCount q20_5_right=480398555946617332305778533599895 := word_18_31_390 12
  have chosen : SplitWitness.choice q20_5_left q20_5_right 8 16 95 := by
    refine cutoffFrom q20_5_left q20_5_right 8 16 95 _ _ _ _ _ left right
      c_8_16_90 c_8_16_94 c_8_16_95 (by decide) (by decide) ?_ ?_
    · unfold acceptFrom; decide +kernel
    · unfold acceptFrom; decide +kernel
  have signing : work q20_5_left+work q20_5_right+(3*(8*2^16)-1)+2*cost (tree 8 16) 8 16 95=9204026 := by
    refine signerFrom q20_5_left q20_5_right 8 16 95 _ _ _ 9204026 left right c_8_16_95 ?_
    decide +kernel
  refine ⟨by unfold canonical; decide,by unfold canonical; decide,left,right,by decide,by decide,chosen,
    ?_,by unfold heightOf; decide,by decide,signing,by decide,by decide,by decide,by decide,by decide⟩
  change clippedRisk 1048576 23 8 16≤1/(2:ℚ)^128
  unfold clippedRisk
  exact ExactEight.safe

theorem attain20_5 :
    Checked true (MixedAttainment.pair 8 16 95 q20_5_left q20_5_right) 2984 9204026 447 19 663 212619 :=
  fromFits _ 8 16 95 19 q20_5_left q20_5_right 324345412017962169071436837210834 480398555946617332305778533599895 2984 9204026 447 663 212619 (by decide) (by decide) fits20_5
def q20_6_left : Layer := ⟨11,22,29,455⟩
def q20_6_right : Layer := ⟨12,22,29,445⟩

theorem fits20_6 :
    Fits 1048576 8 16 95 19 q20_6_left q20_6_right 357308892497055016990177239947897 1460118078011157875394393215274566
      2984 9239482 449 665 213007 := by
  have left : wordCount q20_6_left=357308892497055016990177239947897 := word_22_29_455 11
  have right : wordCount q20_6_right=1460118078011157875394393215274566 := word_22_29_445 12
  have chosen : SplitWitness.choice q20_6_left q20_6_right 8 16 95 := by
    refine cutoffFrom q20_6_left q20_6_right 8 16 95 _ _ _ _ _ left right
      c_8_16_90 c_8_16_94 c_8_16_95 (by decide) (by decide) ?_ ?_
    · unfold acceptFrom; decide +kernel
    · unfold acceptFrom; decide +kernel
  have signing : work q20_6_left+work q20_6_right+(3*(8*2^16)-1)+2*cost (tree 8 16) 8 16 95=9239482 := by
    refine signerFrom q20_6_left q20_6_right 8 16 95 _ _ _ 9239482 left right c_8_16_95 ?_
    decide +kernel
  refine ⟨by unfold canonical; decide,by unfold canonical; decide,left,right,by decide,by decide,chosen,
    ?_,by unfold heightOf; decide,by decide,signing,by decide,by decide,by decide,by decide,by decide⟩
  change clippedRisk 1048576 23 8 16≤1/(2:ℚ)^128
  unfold clippedRisk
  exact ExactEight.safe

theorem attain20_6 :
    Checked true (MixedAttainment.pair 8 16 95 q20_6_left q20_6_right) 2984 9239482 449 19 665 213007 :=
  fromFits _ 8 16 95 19 q20_6_left q20_6_right 357308892497055016990177239947897 1460118078011157875394393215274566 2984 9239482 449 665 213007 (by decide) (by decide) fits20_6

/-- All listed pairs improving signing and calibrated gas over TrackZone1's
    q20 point under the same source-operation calibration. -/
theorem strictlyBetter154 :
    ∃ reference p₁ p₂ p₃,
      Checked true reference 2984 9239482 449 19 665 213007 ∧
      Checked true p₁ 2984 9217353 444 19 660 212036 ∧
      Checked true p₂ 2984 9204902 445 19 661 212231 ∧
      Checked true p₃ 2984 9204026 447 19 663 212619 ∧
      9217353<9239482 ∧ 9204902<9239482 ∧ 9204026<9239482 ∧
      212036<213007 ∧ 212231<213007 ∧ 212619<213007 :=
  ⟨_,_,_,_,attain20_6,attain20_3,attain20_4,attain20_5,by decide⟩

/-- The nine numerical frontier points are attained by full mixed signatures. -/
theorem allNine :
    Checked false (MixedAttainment.pair 9 13 83 q16_0_left q16_0_right) 2792 9937264 448 17 642 205469 ∧
    Checked false (MixedAttainment.pair 9 13 83 q16_1_left q16_1_right) 2792 9698479 449 17 643 205663 ∧
    Checked false (MixedAttainment.pair 9 13 83 q16_2_left q16_2_right) 2792 9491481 450 17 644 205857 ∧
    Checked true (MixedAttainment.pair 8 16 95 q20_0_left q20_0_right) 2984 9888063 441 19 657 211454 ∧
    Checked true (MixedAttainment.pair 8 16 95 q20_1_left q20_1_right) 2984 9626860 442 19 658 211648 ∧
    Checked true (MixedAttainment.pair 8 16 95 q20_2_left q20_2_right) 2984 9388075 443 19 659 211842 ∧
    Checked true (MixedAttainment.pair 8 16 95 q20_3_left q20_3_right) 2984 9217353 444 19 660 212036 ∧
    Checked true (MixedAttainment.pair 8 16 95 q20_4_left q20_4_right) 2984 9204902 445 19 661 212231 ∧
    Checked true (MixedAttainment.pair 8 16 95 q20_5_left q20_5_right) 2984 9204026 447 19 663 212619 :=
  ⟨attain16_0, attain16_1, attain16_2, attain20_0, attain20_1, attain20_2, attain20_3, attain20_4, attain20_5⟩

end MixedFrontier

#print axioms MixedFrontier.allNine
#print axioms MixedFrontier.strictlyBetter154
