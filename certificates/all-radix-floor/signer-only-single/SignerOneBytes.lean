import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Sym.Card
import Mathlib.Tactic

set_option maxHeartbeats 0
set_option maxRecDepth 100000

section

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
open PorsRadix
namespace SingleSignerContour
def start (K A : ℕ) := (K-1)*A-22
def size (D H K M l : ℕ) := 32+4*D+16*(H+K+M+D*l)
def maxM (G D H K l : ℕ) := (G-1-32-4*D)/16-H-K-D*l
def gate (G D U H K A Z l W : ℕ) : Bool :=
  decide (Z≤1 ∧ size D H K (start K A) l<G ∧
    D*(2^U*(l*W+2)-1+W)+(3*(K*2^A)-1)≤10000000)
private theorem fit {G d u k a m o w l s D U H K A Z W : ℕ}
    (hd : D≤d) (hu : U≤u) (hh : H≤d*u) (hk : K≤k) (ha : A≤a)
    (hz : Z≤1) (hW : W≤w) (hl : 0<l) (hw : 0<w)
    (live : 0<Fintype.card (layer w l s)) (sg : signer d u k a w l s o≤10000000)
    (hs : start k a≤m) (sm : size d (d*u) k m l<G) : gate G D U H K A Z l W=true := by
  have product := Nat.mul_le_mul (by omega : K-1≤k-1) ha
  have ne : start K A≤m := by unfold start at *;omega
  have sh : size D H K (start K A) l≤size d (d*u) k m l := by
    have mult:=Nat.mul_le_mul_right l hd
    unfold size
    omega
  have base := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) hu)
    (Nat.add_le_add_right (Nat.mul_le_mul_left l hW) 2)
  have tries:=hW.trans (radix_le_attempts w l s hw hl live)
  have tree:=Nat.mul_le_mul hd (Nat.add_le_add (Nat.sub_le_sub_right base 1) tries)
  have few:=Nat.mul_le_mul hk (Nat.pow_le_pow_right (by decide : 0<2) ha)
  unfold signer at sg
  exact decide_eq_true ⟨hz,sh.trans_lt sm,by omega⟩
end SingleSignerContour
namespace SingleSignerContour
def roots : ℕ := 115588921703476614983852299649642115063051904501145569411840609656140756259287548202637155143117005322098485877208957426460541614582052079690741605449755225304901303685217202930866241525921417340230648297145989263149452427089050093715373666690529938397919254874403450220577007065304272943274600067902933344349739250880706598219288141716349551607486782856537306092507582737754801713306053739583716194004137404355524467994319339924919809210478876706160564201998390469698833961271111078828636171861631324447846487966670261504576950263511004617643273235959257233400824306220076026716155490174078058639510070437032133436002332249679078345600817906859274618963873994053784643438427565812418674875708951062782912698655359186900304658728806564337569455931916718529941753525466546076009662543529777973446263328070859317262649732254020871787928408429916494087431540508988390383588709467611880867884829553593566953856201539092307552446902706791701172858796632545886490343130042015376179742528544813848961037775321481602357661958494395053642046469953065658595618246400243595963955999114113273343557335338430247987418623681428001462451411336261489736956148233196689626604317519907020985962438319146207857757245641531609268605881777337309937725694499846398422418265581309304072322550707398649845643061486643149106055037850738506414175840792157617114403531616132117235470349676576605384209969578287030133228833888275624539908164038303641619070273620467937775775290118031728395017169352040687406480066115909487567231380481002767427849277938994921581719786894433440624451947269895844434487689607979393477407837073735075102470112810824321567171394204393455624706550483667777
def boxes16 : ℕ := 0x24850a024058b024450c024848c023c58d023860d024050d024448d023460e023858e023c50e023450f025408d023c60a0248588023470c022c78e024840e024048f0248685022890e023068f02388880224a0f025038f0220e0e021708f
def neg16 : ℕ := 0x2040900218a8f022870f023458f023850f024440f023860e023c58e024050e024448e025408e023070d023468d024450d024848d024058c023c60b024850b022c809023078902386890244589023c686024060602071010218e810224a810228981022c901023c701024c401025410102580810404081
def rows16 : ℕ := 0x7a0f403811010014038070010e41c80402b0220240700e0021cc390090540440480e01c0043a0720120a40880901c038008760e40281381101203807001
def boxes20 : ℕ := 0x24468c024070c024460d024068d023c70d024458e024060e024050f024850d024858c024860a023878e023098e023c68f023c88b023480f0244b87022cb0f025438f0224f8f021bd8f
def neg20 : ℕ := 0x204090023088f023870f024058f024440f023c70e024068e024460e024840e024070d024468d024858d023488c023880c023c78c024860b0228b880230a080234908024078802447080207e01021d0010228c010248681024c40102580810404081
def rows20 : ℕ := 0x0
@[ext] structure Pt where
  h : ℕ
  k : ℕ
  a : ℕ
  z : ℕ

def dom (p x : Pt) := p.h≤x.h ∧ p.k≤x.k ∧ p.a≤x.a ∧ p.z≤x.z
instance (p x : Pt) : Decidable (dom p x) := by unfold dom;infer_instance
def coord (b i j : ℕ) := b / (128^(4*i+j)) % 128
def point (b i : ℕ) : Pt := ⟨coord b i 0,coord b i 1,coord b i 2,coord b i 3⟩
def covers (b n : ℕ) (x : Pt) : Prop := ∃ i<n, dom x (point b i)
def outside (b n : ℕ) (x : Pt) : Prop := ∃ i<n, dom (point b i) x

private theorem trans {p q x : Pt} (pq : dom p q) (qx : dom q x) : dom p x :=
  ⟨pq.1.trans qx.1,pq.2.1.trans qx.2.1,pq.2.2.1.trans qx.2.2.1,pq.2.2.2.trans qx.2.2.2⟩

def partition (b count neg nneg : ℕ) : ℕ → Pt → Bool
  | 0,p => (List.range nneg).any (fun i ↦ decide (dom (point neg i) p))
  | n+1,p =>
    let e:=point b (count-(n+1))
    if dom p e then
      partition b count neg nneg n {p with h:=e.h+1} &&
      partition b count neg nneg n {p with k:=e.k+1} &&
      partition b count neg nneg n {p with a:=e.a+1} &&
      partition b count neg nneg n {p with z:=e.z+1}
    else partition b count neg nneg n p

private theorem partition_ok {b count neg nneg : ℕ} (x : Pt) (n : ℕ) (hn : n≤count)
    (p : Pt) (inside : dom p x) (cert : partition b count neg nneg n p=true) :
    covers b count x ∨ outside neg nneg x := by
  induction n generalizing p with
  | zero =>
    obtain ⟨i,hi,hit⟩ := List.any_eq_true.mp cert
    exact Or.inr ⟨i,List.mem_range.mp hi,trans (of_decide_eq_true hit) inside⟩
  | succ n ih =>
    let e:=point b (count-(n+1))
    have next:=ih (by omega)
    change (if dom p e then _ else _)=true at cert
    split at cert
    · simp only [Bool.and_eq_true] at cert
      rcases cert with ⟨⟨⟨h,k⟩,a⟩,z⟩
      by_cases hh : x.h≤e.h
      · by_cases hk : x.k≤e.k
        · by_cases ha : x.a≤e.a
          · by_cases hz : x.z≤e.z
            · exact Or.inl ⟨count-(n+1),by omega,hh,hk,ha,hz⟩
            · apply next _ _ z
              exact ⟨inside.1,inside.2.1,inside.2.2.1,Nat.lt_of_not_ge hz⟩
          · apply next _ _ a
            exact ⟨inside.1,inside.2.1,Nat.lt_of_not_ge ha,inside.2.2.2⟩
        · apply next _ _ k
          exact ⟨inside.1,Nat.lt_of_not_ge hk,inside.2.2.1,inside.2.2.2⟩
      · apply next _ _ h
        exact ⟨Nat.lt_of_not_ge hh,inside.2.1,inside.2.2.1,inside.2.2.2⟩
    · exact next p inside cert

def heightStep (D : ℕ) (p : Pt) := if D<9 then (p.h+D-1)/D else 1
def adjust (D : ℕ) (p : Pt) : Pt := ⟨max p.h (D*heightStep D p),p.k,p.a,p.z⟩
def field (rows i j : ℕ) := rows / (2048^(9*i+j)) % 2048
def row (G rows i D l : ℕ) (x : Pt) (W : ℕ) :=
  D<9 ∧ D=field rows i 0 ∧ x.h=D*field rows i 1 ∧ x.h=field rows i 2 ∧
  x.k=field rows i 3 ∧ x.a=field rows i 4 ∧ l=field rows i 5 ∧ field rows i 6≤W ∧
  field rows i 7=start x.k x.a ∧ field rows i 8=maxM G D x.h x.k l
instance (G r i D l : ℕ) (x : Pt) (w : ℕ) : Decidable (row G r i D l x w) := by
  unfold row;infer_instance
def low (l : ℕ) := roots/(8388608^(l-1))%8388608
private theorem root_test : (List.range 240).all
    (fun i ↦ decide ((low (i+1)-1)^(i+1)<2^128))=true := by decide +kernel
private theorem minw {l w : ℕ} (hl : 0<l) (bl : l≤240) (cap : 2^128≤w^l) : low l≤w := by
  by_contra! wrong
  have hm := List.all_eq_true.mp root_test (l-1) (List.mem_range.mpr (by omega))
  rw [show l-1+1=l by omega] at hm
  exact (not_lt_of_ge cap) (lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : w≤low l-1) _) (of_decide_eq_true hm))

def testGate (G D l : ℕ) (p : Pt) := gate G D (heightStep D p) p.h p.k p.a p.z l (low l)
def inRows (G D l rows nr : ℕ) (p : Pt) :=
 (List.range nr).any (fun i ↦ decide (row G rows i D l p (low l)))

def last (G D l rows nr : ℕ) : ℕ → Pt → Bool
  | 0,p => !(testGate G D l (adjust D p))
  | n+1,p =>
    let c:=adjust D p
    if testGate G D l c then
      inRows G D l rows nr c &&
      last G D l rows nr n {c with h:=c.h+1} &&
      last G D l rows nr n {c with k:=c.k+1} &&
      last G D l rows nr n {c with a:=c.a+1} &&
      last G D l rows nr n {c with z:=c.z+1}
    else true

private theorem last_ok {G D l rows nr : ℕ} (x : Pt)
    (close : ∀ p, dom p x → dom (adjust D p) x)
    (real : ∀ p, dom p x → testGate G D l p=true)
    (n : ℕ) (p : Pt) (inside : dom p x) (yes : last G D l rows nr n p=true) :
    ∃ i<nr, row G rows i D l x (low l) := by
  induction n generalizing p with
  | zero => simp [last,real _ (close p inside)] at yes
  | succ n ih =>
    let c:=adjust D p
    have ci := close p inside
    change dom c x at ci
    have hit := real c ci
    change (if testGate G D l c then _ else _)=true at yes
    simp only [hit,ite_true,Bool.and_eq_true] at yes
    obtain ⟨⟨⟨⟨r,h⟩,k⟩,a⟩,z⟩ := yes
    obtain ⟨hh,hk,ha,hz⟩ := ci
    rcases hh.eq_or_lt with e1|gt
    · rcases hk.eq_or_lt with e2|gt
      · rcases ha.eq_or_lt with e3|gt
        · rcases hz.eq_or_lt with e4|gt
          · obtain ⟨i,hi,ok⟩ := List.any_eq_true.mp r
            have eq : c=x := Pt.ext e1 e2 e3 e4
            refine ⟨i,List.mem_range.mp hi,?_⟩
            have actual : row G rows i D l c (low l) :=
              of_decide_eq_true ok
            simpa only [eq] using actual
          · apply ih _ _ z
            exact ⟨hh,hk,ha,gt⟩
        · apply ih _ _ a
          exact ⟨hh,hk,gt,hz⟩
      · apply ih _ _ k
        exact ⟨hh,gt,ha,hz⟩
    · apply ih _ _ h
      exact ⟨gt,hk,ha,hz⟩

def checkCost (G D neg nneg rows nr : ℕ) :=
  (List.range nneg).all (fun i ↦ (List.range (G/(16*D))).all
    (fun j ↦ last G D (j+1) rows nr 4 (point neg i)))


def covered (r i d u k a m w l : ℕ) := d=field r i 0 ∧ u=field r i 1 ∧ d*u=field r i 2 ∧ k=field r i 3 ∧ a=field r i 4 ∧ l=field r i 5 ∧ field r i 6≤w ∧ field r i 7≤m ∧ m≤field r i 8
private theorem useTables {G pos nr neg nn rows rn : ℕ}
    (bounds : G≤3764) (part : partition pos nr neg nn nr ⟨1,1,1,1⟩=true)
    (cost : ∀ D, D=1 → checkCost G D neg nn rows rn=true)
    (d u k a m o w l s : ℕ) (hd : 0<d) (one : d=1) (hu : 0<u) (hk : 0<k) (ha : 0<a)
    (hz : start k a≤m) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l)
    (live : 0<Fintype.card (layer w l s)) (sg : signer d u k a w l s o≤10000000)
    (sm : size d (d*u) k m l<G) :
    covers pos nr ⟨d*u,k,a,1⟩ ∨ ∃ i<rn, covered rows i d u k a m w l := by
  let D:=min d 9
  have dpos : 0<D := by dsimp [D];omega
  have dlow : D≤d := min_le_left _ _
  have dhigh : D≤9 := min_le_right _ _
  have smallD (h : D<9) : D=d := by dsimp [D] at *;omega
  let x : Pt := ⟨d*u,k,a,1⟩
  have in0 : dom ⟨1,1,1,1⟩ x := ⟨Nat.mul_pos hd hu,hk,ha,le_rfl⟩
  rcases partition_ok x nr le_rfl _ in0 part with ok|⟨i,hi,ins⟩
  · exact Or.inl ok
  have B := sm
  change 32+4*d+16*(d*u+k+m+d*l)<G at B
  have dl := Nat.mul_le_mul_right l dlow
  have ll : l≤G/(16*D) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).2
    rw [show l*(16*D)=16*(D*l) by ring]
    omega
  have ll' : l≤240 := by
    have : 1*l≤d*l := Nat.mul_le_mul_right l hd
    omega
  have wmin:=minw hl ll' cap
  have hh (p : Pt) (pp : dom p x) : heightStep D p≤u := by
    by_cases lt : D<9
    · have press : p.h≤D*u := by simpa only [smallD lt,x] using pp.1
      simp only [heightStep,if_pos lt]
      apply Nat.lt_succ_iff.mp
      apply (Nat.div_lt_iff_lt_mul dpos).2
      rw [Nat.succ_mul,Nat.mul_comm u D]
      omega
    · simp only [heightStep,if_neg lt];omega
  have cl (p : Pt) (pp : dom p x) : dom (adjust D p) x := by
    exact ⟨max_le pp.1 (Nat.mul_le_mul dlow (hh p pp)),pp.2.1,pp.2.2.1,
      pp.2.2.2⟩
  have ff (p : Pt) (pp : dom p x) :=
    fit dlow (hh p pp) pp.1 pp.2.1 pp.2.2.1 pp.2.2.2 wmin hl hw live sg hz sm
  have ct:=List.all_eq_true.mp (cost D (by simp [D,one])) i (List.mem_range.mpr hi)
  have yes:=List.all_eq_true.mp ct (l-1) (List.mem_range.mpr (by omega))
  rw [show l-1+1=l by omega] at yes
  obtain ⟨j,hj,hit⟩ := last_ok x cl (fun p pp ↦ ff p pp) 4 _ ins yes
  rcases hit with ⟨sd,dd,uu,du,kk,aa,ls,ww,zl,zh⟩
  have eq:=smallD sd
  rw [eq] at dd uu zh
  have ueq : u=field rows j 1 := Nat.eq_of_mul_eq_mul_left hd uu
  have mb : m≤maxM G d (d*u) k l := by unfold maxM;omega
  exact Or.inr ⟨j,hj,dd,ueq,du,kk,aa,ls,ww.trans wmin,zl.trans_le hz,mb.trans_eq zh.symm⟩
private theorem part16 : partition boxes16 27 neg16 34 27 ⟨1,1,1,1⟩=true := by decide +kernel
private theorem cost16_1 : checkCost 2932 1 neg16 34 rows16 5=true := by decide +kernel
private theorem cost16 (D : ℕ) (h : D=1) : checkCost 2932 D neg16 34 rows16 5=true := by subst D; exact cost16_1
private theorem part20 : partition boxes20 21 neg20 28 21 ⟨1,1,1,1⟩=true := by decide +kernel
private theorem cost20_1 : checkCost 3764 1 neg20 28 rows20 0=true := by decide +kernel
private theorem cost20 (D : ℕ) (h : D=1) : checkCost 3764 D neg20 28 rows20 0=true := by subst D; exact cost20_1
theorem geometry (high : Bool) (d u k a m o w l s : ℕ) (hd : 0<d) (one : d=1) (hu : 0<u)
    (hk : 0<k) (ha : 0<a) (hz : start k a≤m) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l)
    (live : 0<Fintype.card (layer w l s)) (sg : signer d u k a w l s o≤10000000)
    (sm : bytes d u k m l<(if high then 3764 else 2932)) :
    covers (if high then boxes20 else boxes16) (if high then 21 else 27) ⟨d*u,k,a,1⟩ ∨
    ∃ i<(if high then 0 else 5), covered (if high then rows20 else rows16) i d u k a m w l := by
  have eq : size d (d*u) k m l=bytes d u k m l := by unfold size bytes;ring
  rw [←eq] at sm
  cases high
  · exact useTables (by decide) part16 cost16 d u k a m o w l s hd one hu hk ha hz hl hw cap live sg sm
  · exact useTables (by decide) part20 cost20 d u k a m o w l s hd one hu hk ha hz hl hw cap live sg sm
end SingleSignerContour
end

section
open Finset
namespace PorsLower
theorem scale_mul {S a b A B C D : ℕ} (hS : 0<S)
    (ha : a*A ≤ S*B) (hb : b*C ≤ S*D) :
    (a*b/S)*(A*C) ≤ S*(B*D) := by
  refine Nat.le_of_mul_le_mul_left ?_ hS
  calc
    S*((a*b/S)*(A*C)) = (a*b/S*S)*(A*C) := by ac_rfl
    _ ≤ (a*b)*(A*C) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
    _ = (a*A)*(b*C) := by ac_rfl
    _ ≤ (S*B)*(S*D) := Nat.mul_le_mul ha hb
    _ = S*(S*(B*D)) := by ac_rfl
def exponent : List Bool → ℕ
  | [] => 0
  | b :: bs => exponent bs + exponent bs + (if b then 1 else 0)
def powLower (S a : ℕ) : List Bool → ℕ
  | [] => S
  | b :: bs =>
    let x := powLower S a bs
    let y := x*x/S
    if b then y*a/S else y
theorem pow_lower {S H num a : ℕ} (hS : 0<S) (ha : a*H ≤ S*num) (bs : List Bool) :
    powLower S a bs * H^(exponent bs) ≤ S*num^(exponent bs) := by
  induction bs with
  | nil => simp [powLower,exponent]
  | cons b bs ih =>
    have pair := scale_mul hS ih ih
    cases b with
    | false => simpa [powLower,exponent,pow_add] using pair
    | true => simpa [powLower,exponent,pow_add] using scale_mul hS pair ha
def weight (q H r : ℕ) := q.choose r * (H-1)^(q-r)
theorem weight_step {q H r : ℕ} (hr : r<q) :
    weight q H (r+1) * ((H-1)*(r+1)) = weight q H r * (q-r) := by
  have e : q-r = (q-(r+1))+1 := by omega
  calc
    _ = (q.choose (r+1)*(r+1))*((H-1)^(q-(r+1))*(H-1)) := by unfold weight; ac_rfl
    _ = (q.choose r*(q-r))*((H-1)^(q-r)) := by rw [Nat.choose_succ_right_eq, ← pow_succ, ← e]
    _ = _ := by unfold weight; ac_rfl
def lowerMass (b q H : ℕ) : ℕ → ℕ
  | 0 => b
  | r+1 => lowerMass b q H r*(q-r)/((H-1)*(r+1))
theorem mass_lower {b S q H : ℕ} (hH : 1<H)
    (h0 : b*H^q ≤ S*(H-1)^q) {r : ℕ} (hr : r≤q) :
    lowerMass b q H r * H^q ≤ S * weight q H r := by
  induction r with
  | zero => simpa [lowerMass,weight] using h0
  | succ r ih =>
    have hr' : r<q := by omega
    have last := ih hr'.le
    let den := (H-1)*(r+1)
    have hden : 0<den := Nat.mul_pos (by omega) (by omega)
    refine Nat.le_of_mul_le_mul_left ?_ hden
    calc
      den*(lowerMass b q H (r+1)*H^q)
          = (lowerMass b q H r*(q-r)/den*den)*H^q := by
            change den*((lowerMass b q H r*(q-r)/den)*H^q)=_
            ac_rfl
      _ ≤ (lowerMass b q H r*(q-r))*H^q := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
      _ = (lowerMass b q H r*H^q)*(q-r) := by ac_rfl
      _ ≤ (S*weight q H r)*(q-r) := Nat.mul_le_mul_right _ last
      _ = den*(S*weight q H (r+1)) := by
        dsimp [den]
        calc
          _ = S*(weight q H r*(q-r)) := by ac_rfl
          _ = _ := by rw [← weight_step hr']; ac_rfl
theorem clipped_sum_lower {b S q H : ℕ} (hH : 1<H) (h0 : b*H^q ≤ S*(H-1)^q)
    (k t m : ℕ) (hm : m≤q+1) :
    (∑ r ∈ range m, lowerMass b q H r*(min (r*k) t).choose k)*H^q ≤
      S * (∑ r ∈ range (q+1), weight q H r*(min (r*k) t).choose k) := by
  let f := fun r ↦ weight q H r*(min (r*k) t).choose k
  have hprefix : (∑ r ∈ range m, f r) ≤ ∑ r ∈ range (q+1), f r := by
    have e : m+(q+1-m)=q+1 := by omega
    have split := sum_range_add f m (q+1-m)
    rw [e] at split
    omega
  calc
    _ = ∑ r ∈ range m, (lowerMass b q H r*H^q)*(min (r*k) t).choose k := by
      rw [sum_mul]
      apply sum_congr rfl
      intro r _
      ac_rfl
    _ ≤ ∑ r ∈ range m, S*f r := by
      apply sum_le_sum
      intro r hr
      have h := mem_range.mp hr
      dsimp [f]
      rw [← Nat.mul_assoc]
      apply Nat.mul_le_mul_right
      apply mass_lower hH h0
      omega
    _ = S*(∑ r ∈ range m, f r) := by rw [mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left S hprefix
theorem result (S H a k t m : ℕ) (bits : List Bool) (hS : 0<S) (hH : 1<H)
    (ha : a*H ≤ S*(H-1)) (hm : m≤exponent bits+1)
    (hcert : S*t.choose k < 2^128 *
      ∑ r ∈ range m, lowerMass (powLower S a bits) (exponent bits) H r *
        (min (r*k) t).choose k) :
    H^(exponent bits)*t.choose k <
      2^128 * ∑ r ∈ range (exponent bits+1), weight (exponent bits) H r *
        (min (r*k) t).choose k := by
  let q := exponent bits
  let head := ∑ r ∈ range m, lowerMass (powLower S a bits) q H r *
    (min (r*k) t).choose k
  let whole := ∑ r ∈ range (q+1), weight q H r * (min (r*k) t).choose k
  have hh : head*H^q ≤ S*whole :=
    clipped_sum_lower hH (pow_lower hS ha bits) k t m hm
  have h : S*(H^q*t.choose k) < S*(2^128*whole) := calc
    _ = (S*t.choose k)*H^q := by ac_rfl
    _ < (2^128*head)*H^q := Nat.mul_lt_mul_of_pos_right hcert (by positivity)
    _ = 2^128*(head*H^q) := by ac_rfl
    _ ≤ 2^128*(S*whole) := Nat.mul_le_mul_left _ hh
    _ = _ := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_left h
end PorsLower
open Finset
namespace PorsMonotone
def mass (q r : ℕ) (p : ℚ) :=
  (q.choose r : ℚ) * p^r * (1-p)^(q-r)
def average (q : ℕ) (p : ℚ) (f : ℕ → ℚ) :=
  ∑ r ∈ range (q+1), mass q r p * f r
theorem succ_mass (q r : ℕ) (p : ℚ) (hr : r≤q) :
    mass (q+1) (r+1) p = (1-p)*mass q (r+1) p + p*mass q r p := by
  rcases hr.eq_or_lt with e|lt
  · subst r
    simp [mass,pow_succ]
    ring
  · have e : q-r=(q-(r+1))+1 := by omega
    unfold mass
    rw [Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ]
    rw [e,pow_succ (1-p),pow_succ p]
    ring
theorem avg_step (q : ℕ) (p : ℚ) (f : ℕ → ℚ) :
    average (q+1) p f = (1-p)*average q p f + p*average q p (fun r ↦ f (r+1)) := by
  have shift : (∑ i ∈ range (q+1), mass q (i+1) p*f (i+1)) + mass q 0 p*f 0 =
      average q p f := by
    rw [sum_range_succ]
    simp only [mass, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self q), Nat.cast_zero, zero_mul,add_zero]
    exact (sum_range_succ' (fun r ↦ mass q r p*f r) q).symm
  have zer : mass (q+1) 0 p = (1-p)*mass q 0 p := by
    simp [mass,pow_succ,mul_comm]
  unfold average
  rw [sum_range_succ',zer]
  calc
    _ = (∑ i ∈ range (q+1), ((1-p)*(mass q (i+1) p*f (i+1)) +
      p*(mass q i p*f (i+1)))) + ((1-p)*mass q 0 p)*f 0 := by
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [succ_mass q i p (by have := mem_range.mp hi; omega)]
      ring
    _ = _ := by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
      change _ = (1-p)*average q p f + _
      rw [←shift]
      ring
theorem pointwise {p : ℚ} (hp : 0≤p) (hp' : p≤1)
    (q : ℕ) {f g : ℕ→ℚ} (hh : ∀ r, f r≤g r) :
    average q p f≤average q p g := by
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left (hh i)
  unfold mass
  have : 0≤1-p := by linarith
  positivity
theorem monotone_probability {p v : ℚ} (hp : 0≤p) (hpv : p≤v) (hv : v≤1)
    (q : ℕ) (f : ℕ→ℚ) (hf : Monotone f) :
    average q p f ≤ average q v f := by
  induction q generalizing f with
  | zero => simp [average,mass]
  | succ q ih =>
    rw [avg_step,avg_step]
    have hi := ih f hf
    have hj := ih (fun r ↦ f (r+1)) (hf.comp (fun _ _ h ↦ Nat.succ_le_succ h))
    have hk := pointwise (hp.trans hpv) hv q (fun r ↦ hf (Nat.le_succ r))
    have hp' : 0≤1-p := by linarith
    have h1 := mul_le_mul_of_nonneg_left hi hp'
    have h2 := mul_le_mul_of_nonneg_left hj hp
    have h3 := mul_nonneg (sub_nonneg.mpr hpv) (sub_nonneg.mpr hk)
    nlinarith
theorem scaled_clipped (q H k t : ℕ) (hH : 1≤H) :
    (H:ℚ)^q * average q (1/H) (fun r ↦ ((min (r*k) t).choose k : ℚ)) =
    ((∑ r ∈ range (q+1), q.choose r*(H-1)^(q-r)*(min (r*k) t).choose k : ℕ) : ℚ) := by
  have h0 : (H:ℚ) ≠ 0 := by exact_mod_cast (by omega : H≠0)
  have hfrac : 1-(1:ℚ)/H = ((H-1:ℕ):ℚ)/H := by
    rw [Nat.cast_sub hH,Nat.cast_one]
    field_simp
  unfold average
  rw [mul_sum,Nat.cast_sum]
  apply sum_congr rfl
  intro r hr
  have e : r+(q-r)=q := by have := mem_range.mp hr; omega
  have he : (H:ℚ)^q = (H:ℚ)^r*(H:ℚ)^(q-r) := by rw [←pow_add,e]
  simp only [mass,hfrac,he,div_pow,one_pow,Nat.cast_mul,Nat.cast_pow]
  field_simp
end PorsMonotone
open Finset PorsMonotone
namespace PorsTail
theorem quadratic (q : ℕ) (p A B C : ℚ) :
    average q p (fun r ↦ A*(r:ℚ)^2+B*r+C) =
      A*((q*p)^2+q*p*(1-p))+B*(q*p)+C := by
  induction q generalizing B C with
  | zero => simp [average,mass]
  | succ q ih =>
    rw [avg_step]
    have e : (fun r : ℕ ↦ A*((r+1:ℕ):ℚ)^2+B*(r+1:ℕ)+C) =
        (fun r : ℕ ↦ A*(r:ℚ)^2+(B+2*A)*r+(C+B+A)) := by
      funext r
      push_cast
      ring
    rw [e,ih,ih]
    push_cast
    ring
theorem tail_lower (q u : ℕ) (p : ℚ) (hp : 0≤p) (hp' : p≤1)
    (hu : (4:ℚ)≤u) (hmean : (q:ℚ)*p=2*u) :
    (1/8:ℚ) ≤ average q p (fun r ↦ if u≤r then 1 else 0) := by
  let A : ℚ := -1/(u:ℚ)^2
  let B : ℚ := 4/u
  let C : ℚ := -3
  have hu' : (0:ℚ)<u := by linarith
  have hu0 := ne_of_gt hu'
  have hh := pointwise hp hp' q (f:=fun r ↦ A*(r:ℚ)^2+B*r+C)
    (g:=fun r ↦ if u≤r then 1 else 0) (by
      intro r
      dsimp [A,B,C]
      split_ifs with hr
      · field_simp
        nlinarith [sq_nonneg ((r:ℚ)-2*u)]
      · have hru : (r:ℚ)≤u := by exact_mod_cast (by omega : r≤u)
        field_simp
        nlinarith [mul_nonneg (sub_nonneg.mpr hru) (show 0≤3*(u:ℚ)-r by linarith)])
  apply le_trans _ hh
  rw [quadratic,hmean]
  dsimp [A,B,C]
  field_simp
  nlinarith [mul_nonneg hp hu'.le, mul_nonneg (show (0:ℚ)≤u-4 by linarith) hu'.le]
end PorsTail
open Finset PorsLower PorsMonotone
namespace PorsCut
abbrev scale : ℕ := 2^160
def bits : ℕ → List Bool
  | 0 => [true]
  | n+1 => false :: bits n
theorem exp_bits (n : ℕ) : exponent (bits n)=2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp [bits,exponent,ih,pow_succ]
    omega
def fast (n k : ℕ) := n.descFactorial k / k.factorial
theorem fast_eq (n k : ℕ) : fast n k=n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial ..).symm
def prefixLower (b q H k t : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => prefixLower b q H k t m + lowerMass b q H m * fast (min (m*k) t) k
theorem prefix_eq (b q H k t m : ℕ) :
    prefixLower b q H k t m = ∑ r ∈ range m, lowerMass b q H r * (min (r*k) t).choose k := by
  induction m with
  | zero => simp [prefixLower]
  | succ m ih => rw [prefixLower,ih,sum_range_succ,fast_eq]
def valid (p h k a m : ℕ) : Bool :=
  let H := 2^h
  let t := k*2^a
  let b := powLower scale (scale*(H-1)/H) (bits p)
  decide (1<H ∧ m≤2^p+1 ∧ scale*fast t k < 2^128*prefixLower b (2^p) H k t m)
def risk (p h k a : ℕ) : ℚ :=
  let t := k*2^a
  average (2^p) (1/(2:ℚ)^h) (fun r ↦ ((min (r*k) t).choose k : ℚ)) / t.choose k
theorem exact_bad (p h k a m : ℕ) (hv : valid p h k a m=true) :
    (1/(2:ℚ)^128)<risk p h k a := by
  simp only [valid,decide_eq_true_iff] at hv
  obtain ⟨hH,hm,cert⟩ := hv
  let H := 2^h
  let t := k*2^a
  let q := 2^p
  let f := fun r : ℕ ↦ ((min (r*k) t).choose k : ℚ)
  have hi := PorsLower.result scale H (scale*(H-1)/H) k t m (bits p)
    (by decide) hH (Nat.div_mul_le_self ..) (by simpa [exp_bits] using hm)
    (by simpa only [exp_bits,fast_eq,prefix_eq,H,t] using cert)
  rw [exp_bits] at hi
  have hmQ := scaled_clipped q H k t (by omega)
  have hcoef : (0:ℚ)<t.choose k := by
    dsimp [t]
    exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_right k (by positivity))
  have hHq : (0:ℚ)<(H:ℚ)^q := by
    have : (0:ℚ)<H := by exact_mod_cast (by omega : 0<H)
    positivity
  have hcast : (H:ℚ)^q*(t.choose k:ℚ) <
      (2:ℚ)^128*((∑ r ∈ range (q+1), weight q H r*(min (r*k) t).choose k : ℕ):ℚ) := by
    exact_mod_cast hi
  unfold weight at hcast
  rw [←hmQ] at hcast
  change _ < (2:ℚ)^128*((H:ℚ)^q*average q (1/H) f) at hcast
  have h' : (t.choose k:ℚ) < (2:ℚ)^128*average q (1/H) f :=
    lt_of_mul_lt_mul_left (by simpa [mul_left_comm,mul_comm,mul_assoc] using hcast) hHq.le
  have goal : 1/(2:ℚ)^128 < average q (1/H) f / t.choose k := by
    rw [div_lt_div_iff₀ (by positivity) hcoef]
    linarith
  simpa only [risk,q,H,t,f,Nat.cast_pow,Nat.cast_ofNat] using goal
theorem avg_scale (q : ℕ) (p c : ℚ) (f : ℕ→ℚ) :
    average q p (fun x ↦ c*f x) = c*average q p f := by
  unfold average
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  ring
theorem at_tail (p h k a r : ℕ) (ht : (1/8:ℚ) ≤
      average (2^p) (1/(2:ℚ)^h) (fun j ↦ if r≤j then 1 else 0))
    (he : 8*fast (k*2^a) k < 2^128*fast (min (r*k) (k*2^a)) k) :
    (1/(2:ℚ)^128) < risk p h k a := by
  let t := k*2^a
  let prob := 1/(2:ℚ)^h
  let c : ℚ := (min (r*k) t).choose k
  let ind := fun j : ℕ ↦ if r≤j then (1:ℚ) else 0
  let f := fun j : ℕ ↦ ((min (j*k) t).choose k : ℚ)
  have hpos : (0:ℚ)<t.choose k := by
    dsimp [t];exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_right k (by positivity))
  have hp : 0≤prob := by dsimp [prob];positivity
  have hp' : prob≤1 := by
    exact (one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num) : (1:ℚ)≤2^h)).trans_eq (by norm_num)
  have hw := pointwise hp hp' (2^p) (f:=fun j ↦ c*ind j) (g:=f) (by
    intro j
    by_cases hj : r≤j
    · simp only [ind,ite_eq_left hj,mul_one]
      dsimp [c,f]
      exact_mod_cast Nat.choose_le_choose k (min_le_min_right t (Nat.mul_le_mul_right k hj))
    · simp only [ind,ite_eq_right hj,mul_zero];dsimp [f];positivity)
  rw [avg_scale] at hw
  have h1 : c*(1/8)≤average (2^p) prob f :=
    (mul_le_mul_of_nonneg_left ht (by dsimp [c];positivity)).trans hw
  simp only [fast_eq] at he
  have heQ : (8:ℚ)*(t.choose k:ℚ)<2^128*c := by dsimp [t,c];exact_mod_cast he
  change _ < average (2^p) prob f / (t.choose k:ℚ)
  rw [div_lt_div_iff₀ (by positivity) hpos]
  linarith
end PorsCut
namespace PorsOrder
theorem choose_cross (n d N D j : ℕ)
    (hs : ∀ i < j, (N-i)*(d-i) ≤ (n-i)*(D-i)) :
    N.choose j * d.choose j ≤ n.choose j * D.choose j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have prev := ih (fun i hi ↦ hs i (by omega))
    have prod := Nat.mul_le_mul prev (hs j (by omega))
    apply Nat.le_of_mul_le_mul_right (c := (j+1)*(j+1)) _ (by positivity)
    calc
      (N.choose (j+1)*d.choose (j+1))*((j+1)*(j+1))
          = (N.choose (j+1)*(j+1))*(d.choose (j+1)*(j+1)) := by ring
      _ = (N.choose j*d.choose j)*((N-j)*(d-j)) := by
        rw [Nat.choose_succ_right_eq, Nat.choose_succ_right_eq]; ring
      _ ≤ (n.choose j*D.choose j)*((n-j)*(D-j)) := prod
      _ = (n.choose (j+1)*(j+1))*(D.choose (j+1)*(j+1)) := by
        rw [Nat.choose_succ_right_eq, Nat.choose_succ_right_eq]; ring
      _ = (n.choose (j+1)*D.choose (j+1))*((j+1)*(j+1)) := by ring
theorem paired (r A k i : ℕ) (hr : 1 ≤ r) (hA : r ≤ A) (hi : i < k) :
    (r*(k+1)-1-i)*(A*k-i) ≤ (r*k-i)*(A*(k+1)-1-i) := by
  have x : k ≤ r*k := by simpa using Nat.mul_le_mul_right k hr
  have y : r*k ≤ A*k := Nat.mul_le_mul_right k hA
  have x' : i+1 ≤ r*(k+1) := by rw [Nat.mul_add]; omega
  have y' : i+1 ≤ A*(k+1) := x'.trans (Nat.mul_le_mul_right _ hA)
  zify [show i≤r*k by omega, show i≤A*k by omega, show 1≤r*(k+1) by omega,
    show i≤r*(k+1)-1 by omega, show 1≤A*(k+1) by omega, show i≤A*(k+1)-1 by omega] at *
  nlinarith [mul_nonneg (show (0:ℤ) ≤ (A:ℤ)-r by omega) (show (0:ℤ) ≤ (k:ℤ)-i by omega)]
theorem choose_start (n j : ℕ) (hn : 0 < n) :
    n.choose (j+1)*(j+1) = n*((n-1).choose j) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  simp only [Nat.succ_sub_one]
  exact (Nat.add_one_mul_choose_eq n j).symm
theorem more_leaves (r A k : ℕ) (ha : 0 < A) (hk : 0 < k) :
    ((min r A)*(k+1)).choose (k+1) * (A*k).choose k ≤
      ((min r A)*k).choose k * (A*(k+1)).choose (k+1) := by
  let t := min r A
  change (t*(k+1)).choose (k+1) * (A*k).choose k ≤
    (t*k).choose k * (A*(k+1)).choose (k+1)
  by_cases hz : t=0
  · simp [hz,Nat.choose_eq_zero_of_lt hk]
  have ht : 0<t := by omega
  have bound : t≤A := min_le_right ..
  have ratios := choose_cross (t*k) (A*k) (t*(k+1)-1) (A*(k+1)-1) k
    (fun i hi ↦ paired t A k i ht bound hi)
  apply Nat.le_of_mul_le_mul_right (c:=k+1) _ (by omega)
  calc
    (t*(k+1)).choose (k+1) * (A*k).choose k * (k+1)
        = ((t*(k+1)).choose (k+1)*(k+1)) * (A*k).choose k := by ring
    _ = (t*(k+1))*(((t*(k+1)-1).choose k)*(A*k).choose k) := by
      rw [choose_start _ _ (by positivity)]; ring
    _ ≤ (A*(k+1))*(((t*k).choose k)*((A*(k+1)-1).choose k)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ bound) ratios
    _ = (t*k).choose k * ((A*(k+1)).choose (k+1)*(k+1)) := by
      rw [choose_start _ _ (by positivity)]; ring
    _ = (t*k).choose k * (A*(k+1)).choose (k+1)*(k+1) := by ring
def clip (r k A : ℕ) : ℚ :=
  (((min r A)*k).choose k : ℚ) / (A*k).choose k
theorem denom_pos (A k : ℕ) (hA : 0<A) :
    (0:ℚ)< (A*k).choose k := by
  exact_mod_cast Nat.choose_pos (show k ≤ A*k by simpa using Nat.mul_le_mul_right k hA)
theorem count_anti (r k K A : ℕ) (hA : 0<A) (hk : 0<k) (hle : k≤K) :
    clip r K A ≤ clip r k A := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction j with
  | zero => simp
  | succ j ih =>
    apply le_trans _ ih
    unfold clip
    apply (div_le_div_iff₀ (denom_pos A _ hA) (denom_pos A _ hA)).mpr
    exact_mod_cast more_leaves r A (k+j) hA (by omega)
theorem population_anti (r k a b : ℕ) (ha : 0<a) (hab : a≤b) :
    clip r k b ≤ clip r k a := by
  have hb : 0<b := ha.trans_le hab
  unfold clip
  by_cases hr : a≤r
  · rw [min_eq_right hr, div_self (denom_pos a k ha).ne']
    apply (div_le_one (denom_pos b k hb)).mpr
    exact_mod_cast Nat.choose_le_choose k (Nat.mul_le_mul_right k (min_le_right r b))
  · have h1 : r≤a := by omega
    rw [min_eq_left h1, min_eq_left (h1.trans hab)]
    apply div_le_div_of_nonneg_left (by positivity) (denom_pos a k ha)
    exact_mod_cast Nat.choose_le_choose k (Nat.mul_le_mul_right k hab)
theorem clip_mono (k A : ℕ) : Monotone (fun r ↦ clip r k A) := by
  intro r s h
  unfold clip
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.choose_le_choose k (Nat.mul_le_mul_right k (min_le_min_right A h))
end PorsOrder
open Finset PorsMonotone
namespace PorsOrder
def expectation (p h k a : ℕ) : ℚ :=
  let t := k*2^a
  average (2^p) (1/(2:ℚ)^h) (fun r ↦ ((min (r*k) t).choose k : ℚ)) / t.choose k
theorem normalized (p h k a : ℕ) :
    expectation p h k a = average (2^p) (1/(2:ℚ)^h) (fun r ↦ clip r k (2^a)) := by
  unfold expectation average clip
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  rw [Nat.mul_comm k (2^a)]
  have c : min (r*k) (2^a*k) = min r (2^a)*k := by
    by_cases hr : r≤2^a
    · rw [min_eq_left hr, min_eq_left (Nat.mul_le_mul_right k hr)]
    · have hr' : 2^a≤r := by omega
      rw [min_eq_right hr', min_eq_right (Nat.mul_le_mul_right k hr')]
  simp only [c, mul_div_assoc]
theorem risk_antitone (p h H k K a A : ℕ) (hk : 0<k) (hh : h≤H) (hK : k≤K) (hA : a≤A) :
    expectation p H K A ≤ expectation p h k a := by
  rw [normalized, normalized]
  have hp : 0 ≤ 1/(2:ℚ)^H := by positivity
  have hle : (1/(2:ℚ)^H) ≤ 1/(2:ℚ)^h :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hh)
  have hp' : 1/(2:ℚ)^h ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    exact one_le_pow₀ (by norm_num)
  apply le_trans (pointwise hp (hle.trans hp') (2^p) (f:=fun r ↦ clip r K (2^A))
    (g:=fun r ↦ clip r k (2^a)) (fun r ↦ ?_))
  · exact monotone_probability hp hle hp' (2^p) _ (clip_mono k (2^a))
  · exact (count_anti r k K (2^A) (by positivity) hk hK).trans
      (population_anti r k (2^a) (2^A) (by positivity) (Nat.pow_le_pow_right (by decide) hA))
end PorsOrder
open Finset
open Finset PorsLower PorsMonotone
namespace PorsCutWide
abbrev scale : ℕ := 2^768
def bits : ℕ → List Bool
  | 0 => [true]
  | n+1 => false :: bits n
theorem exp_bits (n : ℕ) : exponent (bits n)=2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp [bits,exponent,ih,pow_succ]
    omega
def fast (n k : ℕ) := n.descFactorial k / k.factorial
theorem fast_eq (n k : ℕ) : fast n k=n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial ..).symm
def prefixLower (b q H k t : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => prefixLower b q H k t m + lowerMass b q H m * fast (min (m*k) t) k
theorem prefix_eq (b q H k t m : ℕ) :
    prefixLower b q H k t m = ∑ r ∈ range m, lowerMass b q H r * (min (r*k) t).choose k := by
  induction m with
  | zero => simp [prefixLower]
  | succ m ih => rw [prefixLower,ih,sum_range_succ,fast_eq]
def valid (p h k a m : ℕ) : Bool :=
  let H := 2^h
  let t := k*2^a
  let b := powLower scale (scale*(H-1)/H) (bits p)
  decide (1<H ∧ m≤2^p+1 ∧ scale*fast t k < 2^128*prefixLower b (2^p) H k t m)
def risk (p h k a : ℕ) : ℚ :=
  let t := k*2^a
  average (2^p) (1/(2:ℚ)^h) (fun r ↦ ((min (r*k) t).choose k : ℚ)) / t.choose k
theorem exact_bad (p h k a m : ℕ) (hv : valid p h k a m=true) :
    (1/(2:ℚ)^128)<risk p h k a := by
  simp only [valid,decide_eq_true_iff] at hv
  obtain ⟨hH,hm,cert⟩ := hv
  let H := 2^h
  let t := k*2^a
  let q := 2^p
  let f := fun r : ℕ ↦ ((min (r*k) t).choose k : ℚ)
  have hi := PorsLower.result scale H (scale*(H-1)/H) k t m (bits p)
    (by decide) hH (Nat.div_mul_le_self ..) (by simpa [exp_bits] using hm)
    (by simpa only [exp_bits,fast_eq,prefix_eq,H,t] using cert)
  rw [exp_bits] at hi
  have hmQ := scaled_clipped q H k t (by omega)
  have hcoef : (0:ℚ)<t.choose k := by
    dsimp [t]
    exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_right k (by positivity))
  have hHq : (0:ℚ)<(H:ℚ)^q := by
    have : (0:ℚ)<H := by exact_mod_cast (by omega : 0<H)
    positivity
  have hcast : (H:ℚ)^q*(t.choose k:ℚ) <
      (2:ℚ)^128*((∑ r ∈ range (q+1), weight q H r*(min (r*k) t).choose k : ℕ):ℚ) := by
    exact_mod_cast hi
  unfold weight at hcast
  rw [←hmQ] at hcast
  change _ < (2:ℚ)^128*((H:ℚ)^q*average q (1/H) f) at hcast
  have h' : (t.choose k:ℚ) < (2:ℚ)^128*average q (1/H) f :=
    lt_of_mul_lt_mul_left (by simpa [mul_left_comm,mul_comm,mul_assoc] using hcast) hHq.le
  have goal : 1/(2:ℚ)^128 < average q (1/H) f / t.choose k := by
    rw [div_lt_div_iff₀ (by positivity) hcoef]
    linarith
  simpa only [risk,q,H,t,f,Nat.cast_pow,Nat.cast_ofNat] using goal
theorem avg_scale (q : ℕ) (p c : ℚ) (f : ℕ→ℚ) :
    average q p (fun x ↦ c*f x) = c*average q p f := by
  unfold average
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  ring
theorem at_tail (p h k a r : ℕ) (ht : (1/8:ℚ) ≤
      average (2^p) (1/(2:ℚ)^h) (fun j ↦ if r≤j then 1 else 0))
    (he : 8*fast (k*2^a) k < 2^128*fast (min (r*k) (k*2^a)) k) :
    (1/(2:ℚ)^128) < risk p h k a := by
  let t := k*2^a
  let prob := 1/(2:ℚ)^h
  let c : ℚ := (min (r*k) t).choose k
  let ind := fun j : ℕ ↦ if r≤j then (1:ℚ) else 0
  let f := fun j : ℕ ↦ ((min (j*k) t).choose k : ℚ)
  have hpos : (0:ℚ)<t.choose k := by
    dsimp [t];exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_right k (by positivity))
  have hp : 0≤prob := by dsimp [prob];positivity
  have hp' : prob≤1 := by
    exact (one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num) : (1:ℚ)≤2^h)).trans_eq (by norm_num)
  have hw := pointwise hp hp' (2^p) (f:=fun j ↦ c*ind j) (g:=f) (by
    intro j
    by_cases hj : r≤j
    · simp only [ind,ite_eq_left hj,mul_one]
      dsimp [c,f]
      exact_mod_cast Nat.choose_le_choose k (min_le_min_right t (Nat.mul_le_mul_right k hj))
    · simp only [ind,ite_eq_right hj,mul_zero];dsimp [f];positivity)
  rw [avg_scale] at hw
  have h1 : c*(1/8)≤average (2^p) prob f :=
    (mul_le_mul_of_nonneg_left ht (by dsimp [c];positivity)).trans hw
  simp only [fast_eq] at he
  have heQ : (8:ℚ)*(t.choose k:ℚ)<2^128*c := by dsimp [t,c];exact_mod_cast he
  change _ < average (2^p) prob f / (t.choose k:ℚ)
  rw [div_lt_div_iff₀ (by positivity) hpos]
  linarith
end PorsCutWide

namespace SingleSignerRisk
open SingleSignerContour
private def cut (packed i : ℕ) := packed/(128^i)%128
private def test (p box witness i : ℕ) :=
  let c := cut witness i
  c=0 || PorsCut.valid p (coord box i 0) (coord box i 1) (coord box i 2) c
private theorem sparse {p b w n i : ℕ} (hi : i<n) (hc : cut w i≠0)
    (whole : (List.range n).all (test p b w)=true) :
    1/(2:ℚ)^128<PorsOrder.expectation p (coord b i 0) (coord b i 1) (coord b i 2) := by
  apply PorsCut.exact_bad _ _ _ _ (cut w i)
  have ok := (List.all_eq_true.mp whole) i (List.mem_range.mpr hi)
  simpa [test,hc] using ok
private def cs16 : ℕ := 0xd4e1a244078e1420408060000024243870030480181cb92
private theorem checked16 : (List.range 27).all (test 16 boxes16 cs16)=true := by decide +kernel
theorem box16 (i : ℕ) (hi : i<27) :
    1/(2:ℚ)^128<PorsOrder.expectation 16 (coord boxes16 i 0) (coord boxes16 i 1) (coord boxes16 i 2) := by
  by_cases zero : cut cs16 i=0
  · have dense : ∀ j : Fin 27, cut cs16 j=0 → j.val=4 ∨ j.val=7 ∨ j.val=12 ∨ j.val=13 ∨ j.val=14 := by decide +kernel
    rcases dense ⟨i,hi⟩ zero with eq | eq | eq | eq | eq
    · have x : i=4 := eq
      subst i
      exact PorsCut.at_tail 16 8 17 14 128 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=7 := eq
      subst i
      exact PorsCut.at_tail 16 5 13 18 1024 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=12 := eq
      subst i
      exact PorsCut.at_tail 16 8 11 18 128 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=13 := eq
      subst i
      exact PorsCut.at_tail 16 10 12 15 32 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=14 := eq
      subst i
      exact PorsCut.at_tail 16 13 1 21 4 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
  · exact sparse hi zero checked16
private def cs20 : ℕ := 0x6ed80000001bb25c0130058010a2
private theorem checked20 : (List.range 21).all (test 20 boxes20 cs20)=true := by decide +kernel
theorem box20 (i : ℕ) (hi : i<21) :
    1/(2:ℚ)^128<PorsOrder.expectation 20 (coord boxes20 i 0) (coord boxes20 i 1) (coord boxes20 i 2) := by
  by_cases zero : cut cs20 i=0
  · have dense : ∀ j : Fin 21, cut cs20 j=0 → j.val=2 ∨ j.val=4 ∨ j.val=6 ∨ j.val=10 ∨ j.val=11 ∨ j.val=12 ∨ j.val=13 ∨ j.val=16 ∨ j.val=17 ∨ j.val=18 ∨ j.val=19 ∨ j.val=20 := by decide +kernel
    rcases dense ⟨i,hi⟩ zero with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
    · have x : i=2 := eq
      subst i
      exact PorsCut.at_tail 20 15 7 21 16 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=4 := eq
      subst i
      exact PorsCut.at_tail 20 7 23 17 4096 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=6 := eq
      subst i
      exact PorsCut.at_tail 20 11 17 15 256 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=10 := eq
      subst i
      exact PorsCut.at_tail 20 10 12 18 512 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=11 := eq
      subst i
      exact PorsCut.at_tail 20 12 11 18 128 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=12 := eq
      subst i
      exact PorsCut.at_tail 20 13 10 18 64 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=13 := eq
      subst i
      exact PorsCut.at_tail 20 15 10 16 16 (by apply PorsTail.tail_lower <;> norm_num) (by decide +kernel)
    · have x : i=16 := eq
      subst i
      exact PorsCutWide.exact_bad 20 13 14 15 97 (by decide +kernel)
    · have x : i=17 := eq
      subst i
      exact PorsCutWide.exact_bad 20 13 13 16 104 (by decide +kernel)
    · have x : i=18 := eq
      subst i
      exact PorsCutWide.exact_bad 20 13 12 17 110 (by decide +kernel)
    · have x : i=19 := eq
      subst i
      exact PorsCutWide.exact_bad 20 12 14 16 206 (by decide +kernel)
    · have x : i=20 := eq
      subst i
      exact PorsCutWide.exact_bad 20 12 13 17 218 (by decide +kernel)
  · exact sparse hi zero checked20
end SingleSignerRisk
end

section
namespace PorsOctopus


def join (B cut left right : ℕ) :=
  (left*right+B*(left+right)) % cut

def perfect (B X cut : ℕ) : ℕ → ℕ
  | 0 => X % cut
  | h+1 =>
    let s := perfect B X cut h
    join B cut s s

def readCount (B X k m p : ℕ) :=
  ((p / X^k) % B^(m+1)) % (B-1)

inductive Shape
  | leaf
  | fork (left right : Shape)


def choices : Shape → List (ℕ×ℕ)
  | .leaf => [(1,0)]
  | .fork L R =>
    let ls := choices L
    let rs := choices R
    ls.map (fun x ↦ (x.1,x.2+1)) ++ rs.map (fun x ↦ (x.1,x.2+1)) ++
      ls.flatMap (fun x ↦ rs.map (fun y ↦ (x.1+y.1,x.2+y.2)))

def eval (X B : ℕ) (l : List (ℕ×ℕ)) :=
  (l.map (fun x ↦ X^x.1*B^x.2)).sum

private theorem single (X B : ℕ) (l : List (ℕ×ℕ)) :
    eval X B (l.map fun x ↦ (x.1,x.2+1)) = B*eval X B l := by
  induction l with
  | nil => simp [eval]
  | cons x l ih =>
    simp only [eval,List.map_cons,List.sum_cons] at *
    rw [ih,Nat.mul_add,pow_succ]
    ring

private theorem shift (X B : ℕ) (x : ℕ×ℕ) (l : List (ℕ×ℕ)) :
    eval X B (l.map fun y ↦ (x.1+y.1,x.2+y.2)) = (X^x.1*B^x.2)*eval X B l := by
  induction l with
  | nil => simp [eval]
  | cons y l ih =>
    simp only [eval,List.map_cons,List.sum_cons] at *
    rw [ih,Nat.mul_add,pow_add,pow_add]
    ring

private theorem append_eval (X B : ℕ) (l r : List (ℕ×ℕ)) :
    eval X B (l++r)=eval X B l+eval X B r := by simp [eval]

private theorem both (X B : ℕ) (l r : List (ℕ×ℕ)) :
    eval X B (l.flatMap fun x ↦ r.map fun y ↦ (x.1+y.1,x.2+y.2)) =
       eval X B l*eval X B r := by
  induction l with
  | nil => simp [eval]
  | cons x l ih =>
    rw [List.flatMap_cons,append_eval,shift,ih]
    unfold eval
    simp only [List.map_cons,List.sum_cons]
    ring

def pack (B X cut : ℕ) : Shape → ℕ
  | .leaf => X%cut
  | .fork L R => join B cut (pack B X cut L) (pack B X cut R)

theorem packing_semantics (B X cut : ℕ) (T : Shape) :
    pack B X cut T = (eval X B (choices T))%cut := by
  induction T with
  | leaf => simp [pack,choices,eval]
  | fork L R hl hr =>
    rw [pack,choices,append_eval,append_eval,single,single,both,hl,hr,join]
    generalize eval X B (choices L)=l
    generalize eval X B (choices R)=r
    have el : l%cut ≡ l [MOD cut] := Nat.mod_modEq .. 
    have er : r%cut ≡ r [MOD cut] := Nat.mod_modEq .. 
    calc
      _ = (l*r+B*(l+r))%cut := (el.mul er).add ((Nat.ModEq.refl B).mul (el.add er))
      _ = _ := by congr 1; ring

def full : ℕ → Shape
  | 0 => .leaf
  | n+1 => .fork (full n) (full n)

theorem pack_full (B X cut h : ℕ) :
    pack B X cut (full h) = perfect B X cut h := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [full,pack,perfect,ih]

end PorsOctopus

namespace PorsDecode

def value (B : ℕ) (xs : List ℕ) := (xs.map (B^·)).sum

def bucket (L U : ℕ) (xs : List ℕ) := xs.filter (fun e ↦ decide (L≤e ∧ e<L+U))

def segment (B L U : ℕ) (xs : List ℕ) :=
  ((bucket L U xs).map fun e ↦ B^(e-L)).sum

private theorem bound {B : ℕ} (hB : 1<B) (L U : ℕ) (xs : List ℕ)
    (hc : (bucket L U xs).length<B) :
    segment B L U xs < B^U := by
  by_cases hU : U=0
  · have hf : (fun e : ℕ ↦ decide (L≤e ∧ e<L+0)) = fun _ ↦ false := by
      funext e
      exact decide_eq_false (by omega)
    rw [hU]
    unfold segment bucket
    rw [hf]
    simp
  have h : segment B L U xs ≤ (bucket L U xs).length*B^(U-1) := by
    clear hc
    induction xs with
    | nil => simp [segment,bucket]
    | cons x xs ih =>
      by_cases hx : L≤x ∧ x<L+U
      · simp [segment,bucket,hx] at ih ⊢
        have xpow : B^(x-L) ≤ B^(U-1) := Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
      · simpa [segment,bucket,hx] using ih
  apply lt_of_le_of_lt h
  have he : B^(U-1)*B=B^U := by rw [←pow_succ]; congr 1;omega
  rw [←he,Nat.mul_comm (B^(U-1)) B]
  exact Nat.mul_lt_mul_of_pos_right hc (by positivity)

private theorem split_mod (B L U : ℕ) (xs : List ℕ) :
    value B xs ≡ (segment B 0 L xs+B^L*segment B L U xs) [MOD B^(L+U)] := by
  induction xs with
  | nil => simp [value,segment,bucket,Nat.ModEq]
  | cons x xs ih =>
    by_cases h1 : x<L
    · have h2 : ¬(L≤x ∧ x<L+U) := by omega
      have eq := (Nat.ModEq.refl (B^x)).add ih
      simpa [value,segment,bucket,h1,h2,Nat.add_assoc] using eq
    · by_cases h2 : x<L+U
      · have hin : L≤x ∧ x<L+U := by omega
        have he : B^x = B^L*B^(x-L) := by rw [←pow_add];congr 1;omega
        have eq := (Nat.ModEq.refl (B^x)).add ih
        simp only [value,List.map_cons,List.sum_cons]
        calc
          _ ≡ B^x+(segment B 0 L xs+B^L*segment B L U xs) [MOD B^(L+U)] := eq
          _ = _ := by simp [segment,bucket,h1,hin,he,Nat.mul_add,Nat.add_left_comm]
      · have hin : ¬(L≤x ∧ x<L+U) := by omega
        have he : B^x ≡ 0 [MOD B^(L+U)] :=
          Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow B (by omega))
        simpa [value,segment,bucket,h1,hin] using he.add ih

private theorem sum_digits {B : ℕ} (hB : 1<B) (L U : ℕ) (xs : List ℕ) :
    segment B L U xs ≡ (bucket L U xs).length [MOD B-1] := by
  have hb : B ≡ 1 [MOD B-1] := by
    have h := (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (B-1))).add (Nat.ModEq.refl 1)
    simpa [Nat.sub_add_cancel (show 1≤B by omega)] using h
  induction xs with
  | nil => simp [segment,bucket,Nat.ModEq]
  | cons x xs ih =>
    by_cases hx : L≤x ∧ x<L+U
    · simpa [segment,bucket,hx,Nat.add_comm] using (hb.pow (x-L)).add ih
    · simpa [segment,bucket,hx] using ih


theorem decode {B L U cut : ℕ} (hB : 1<B) (xs : List ℕ)
    (hc : B^(L+U) ∣ cut)
    (hl : (bucket 0 L xs).length < B)
    (hm : (bucket L U xs).length < B-1) :
    ((value B xs%cut/B^L)%B^U)%(B-1) = (bucket L U xs).length := by
  let low := segment B 0 L xs
  let mid := segment B L U xs
  have ll : low<B^L := bound hB 0 L xs hl
  have ml : mid<B^U := bound hB L U xs (by omega)
  have mx : low+B^L*mid < B^(L+U) := by
    rw [pow_add]
    calc
      _ < B^L+B^L*mid := Nat.add_lt_add_right ll _
      _ = B^L*(mid+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ml
  have he : value B xs%B^(L+U) = low+B^L*mid :=
    Eq.trans (split_mod B L U xs) (Nat.mod_eq_of_lt mx)
  rw [←Nat.mod_mul_right_div_self,←pow_add,Nat.mod_mod_of_dvd _ hc,he,
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt ll,Nat.zero_add]
  exact Eq.trans (sum_digits hB L U xs) (Nat.mod_eq_of_lt hm)

end PorsDecode

open PorsOctopus

namespace PorsCapacity

def leaves : Shape → ℕ
  | .leaf => 1
  | .fork l r => leaves l+leaves r

def height : Shape → ℕ
  | .leaf => 0
  | .fork l r => max (height l) (height r)+1

theorem leaves_pos (t : Shape) : 0<leaves t := by
  induction t with
  | leaf => decide
  | fork l r hl hr => simp [leaves];omega

private def score (x : ℚ) (xs : List (ℕ×ℕ)) := (xs.map fun z ↦ x^z.1).sum

private theorem lifted (x : ℚ) (xs : List (ℕ×ℕ)) :
    score x (xs.map fun z ↦ (z.1,z.2+1))=score x xs := by simp [score,List.map_map,Function.comp_def]

private theorem shifted (x : ℚ) (z : ℕ×ℕ) (xs : List (ℕ×ℕ)) :
    score x (xs.map fun v ↦ (z.1+v.1,z.2+v.2))=x^z.1*score x xs := by
  induction xs with
  | nil => simp [score]
  | cons w xs ih =>
    simp only [score,List.map_cons,List.sum_cons] at *
    rw [ih,pow_add,mul_add]

private theorem add_score (x : ℚ) (l r : List (ℕ×ℕ)) :
    score x (l++r) = score x l+score x r := by simp [score]

private theorem pairs (x : ℚ) (l r : List (ℕ×ℕ)) :
    score x (l.flatMap fun u ↦ r.map fun v ↦ (u.1+v.1,u.2+v.2)) =
      score x l*score x r := by
  induction l with
  | nil => simp [score]
  | cons z l ih =>
    rw [List.flatMap_cons,add_score,shifted,ih]
    simp [score,add_mul]

private theorem mass (t : Shape) (x : ℚ) : score x (choices t)+1 = (1+x)^(leaves t) := by
  induction t with
  | leaf => simp [choices,score,leaves,add_comm]
  | fork l r hl hr =>
    rw [choices,add_score,add_score,lifted,lifted,pairs,leaves,pow_add,←hl,←hr]
    ring

private theorem geometric (i : ℕ) (x : ℚ) (hx : 0≤x) :
    (1+x)^i*(1-i*x)≤1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : (1+x)*(1-(i+1:ℕ)*x) ≤ 1-i*x := by
      push_cast
      nlinarith [mul_nonneg (show 0≤(i:ℚ)+1 by positivity) (sq_nonneg x)]
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left e (by positivity)).trans ih

def small (k : ℕ) (xs : List (ℕ×ℕ)) := xs.filter (fun z ↦ decide (z.1≤k))

private theorem small_score (k : ℕ) (xs : List (ℕ×ℕ)) (x : ℚ) (hx : 0≤x) (hx' : x≤1) :
    ((small k xs).length:ℚ)*x^k ≤ score x xs := by
  induction xs with
  | nil => simp [small,score]
  | cons z xs ih =>
    by_cases hz : z.1≤k
    · have d : x^k≤x^z.1 := pow_le_pow_of_le_one hx hx' hz
      simp [small,score,hz] at ih ⊢
      linarith
    · simp [small,score,hz] at ih ⊢
      linarith [pow_nonneg hx z.1]

theorem few (t : Shape) (k : ℕ) : (small k (choices t)).length ≤ (2*leaves t)^k := by
  let n : ℚ := leaves t
  let x : ℚ := 1/(2*n)
  have hn : 0<n := by dsimp [n]; exact_mod_cast leaves_pos t
  have hn1 : 1≤n := by dsimp [n]; exact_mod_cast leaves_pos t
  have hx : 0≤x := by dsimp [x]; positivity
  have hx' : x≤1 := by dsimp [x]; rw [div_le_iff₀ (by positivity)];linarith
  have eq : n*x=1/2 := by dsimp [x];field_simp
  have g : (1+x)^(leaves t)*(1-n*x)≤1 := geometric (leaves t) x hx
  rw [eq] at g
  have sc : score x (choices t)≤1 := by linarith [mass t x]
  have h := (small_score k (choices t) x hx hx').trans sc
  dsimp [x] at h
  rw [div_pow,one_pow,mul_one_div,div_le_iff₀ (by positivity),one_mul] at h
  dsimp [n] at h
  exact_mod_cast h

theorem support (t : Shape) (z : ℕ×ℕ) (hz : z∈choices t) :
    1≤z.1 ∧ z.2≤z.1*height t := by
  induction t generalizing z with
  | leaf => simp [choices] at hz;subst z; simp [height]
  | fork l r hl hr =>
    simp only [choices,List.mem_append,List.mem_map,List.mem_flatMap] at hz
    rcases hz with ((⟨x,hx,rfl⟩|⟨y,hy,rfl⟩)|⟨x,hx,y,hy,rfl⟩)
    · obtain ⟨p,b⟩ := hl x hx
      have := Nat.mul_le_mul_left x.1 (le_max_left (height l) (height r))
      exact ⟨p,by dsimp [height]; rw [Nat.mul_succ];omega⟩
    · obtain ⟨p,b⟩ := hr y hy
      have := Nat.mul_le_mul_left y.1 (le_max_right (height l) (height r))
      exact ⟨p,by dsimp [height]; rw [Nat.mul_succ];omega⟩
    · obtain ⟨px,bx⟩ := hl x hx
      obtain ⟨py,byy⟩ := hr y hy
      have lx := Nat.mul_le_mul_left x.1 (le_max_left (height l) (height r))
      have ly := Nat.mul_le_mul_left y.1 (le_max_right (height l) (height r))
      exact ⟨by omega,by dsimp [height]; rw [Nat.mul_succ,Nat.add_mul];omega⟩

end PorsCapacity

open PorsOctopus PorsDecode PorsCapacity

namespace PorsCdf

def entries (xs : List (ℕ×ℕ)) (s : ℕ) := xs.map (fun z ↦ z.1*s+z.2)
def count (T : Shape) (k M : ℕ) :=
  ((choices T).filter (fun z ↦ decide (z.1=k ∧ z.2≤M))).length

private theorem eval_entries (B s : ℕ) (xs : List (ℕ×ℕ)) :
    value B (entries xs s) = eval (B^s) B xs := by
  induction xs with
  | nil => simp [value,entries,eval]
  | cons z xs ih =>
    simp only [value,entries,eval,List.map_cons,List.sum_cons] at *
    rw [ih,pow_add,show z.1*s=s*z.1 by ac_rfl,pow_mul]

private theorem limited (xs : List (ℕ×ℕ)) (s L U k : ℕ)
    (h : ∀ z ∈ xs, L≤z.1*s+z.2 → z.1*s+z.2<L+U → z.1≤k) :
    (bucket L U (entries xs s)).length ≤ (small k xs).length := by
  induction xs with
  | nil => simp [bucket,entries,small]
  | cons x xs ih =>
    have it := ih (fun z hz ↦ h z (by simp [hz]))
    by_cases inside : L≤x.1*s+x.2 ∧ x.1*s+x.2<L+U
    · have keep:=h x (by simp) inside.1 inside.2
      simpa [bucket,entries,small,inside,keep] using it
    · by_cases keep : x.1≤k <;> simp [bucket,entries,small,inside,keep] at it ⊢ <;> omega

private theorem equals_count (xs : List (ℕ×ℕ)) (s L U k M : ℕ)
    (h : ∀ z ∈ xs, (L≤z.1*s+z.2 ∧ z.1*s+z.2<L+U) ↔ (z.1=k ∧ z.2≤M)) :
    (bucket L U (entries xs s)).length =
      (xs.filter (fun z ↦ decide (z.1=k ∧ z.2≤M))).length := by
  induction xs with
  | nil => simp [bucket,entries]
  | cons x xs ih =>
    have it := ih (fun z hz ↦ h z (by simp [hz]))
    have eq := h x (by simp)
    by_cases hin : L≤x.1*s+x.2 ∧ x.1*s+x.2<L+U
    · have hx := eq.mp hin
      simp only [bucket,entries,List.map_cons,List.filter_cons,decide_eq_true hin,
        decide_eq_true hx,ite_true,List.length_cons,Nat.add_right_cancel_iff] at it ⊢
      exact it
    · have hx : ¬(x.1=k ∧ x.2≤M) := fun e ↦ hin (eq.mpr e)
      simpa [bucket,entries,hin,hx] using it

theorem correct (T : Shape) (k M s B : ℕ) (hs : k*height T<s) (hm : M<s)
    (hB : (2*leaves T)^k<B-1) :
    readCount B (B^s) k M (pack B (B^s) ((B^s)^(k+1)) T) = count T k M := by
  let L := k*s
  let U := M+1
  let xs := choices T
  have hb : 1<B := by
    have := leaves_pos T
    have : 0<(2*leaves T)^k := by positivity
    omega
  have enough (z : ℕ×ℕ) (h : z.1*s+z.2<L+U) : z.1≤k := by
    by_contra bad
    have e := Nat.mul_le_mul_right s (show k+1≤z.1 by omega)
    rw [Nat.add_mul,Nat.one_mul] at e
    dsimp [L,U] at h
    omega
  have lo := limited xs s 0 L k (fun z _ _ bound ↦ enough z (by dsimp [L,U] at *; omega))
  have mid := limited xs s L U k (fun z _ _ bound ↦ enough z bound)
  have smallN := few T k
  have lowCount : (bucket 0 L (entries xs s)).length<B := lt_trans (lo.trans_lt (smallN.trans_lt hB)) (by omega)
  have midCount := mid.trans_lt (smallN.trans_lt hB)
  have dvd : B^(L+U) ∣ (B^s)^(k+1) := by
    rw [←pow_mul]
    apply pow_dvd_pow
    dsimp [L,U]
    rw [Nat.mul_succ,Nat.mul_comm s k]
    omega
  have he := decode hb (entries xs s) dvd lowCount midCount
  have e : (B^s)^k=B^L := by rw [←pow_mul,Nat.mul_comm s k]
  rw [readCount,packing_semantics,←eval_entries,e]
  apply he.trans
  apply equals_count
  intro z hz
  have hz' := (support T z hz).2
  constructor
  · rintro ⟨left,right⟩
    have upper := enough z right
    have equal : z.1=k := by
      by_contra bad
      have p := Nat.mul_le_mul_right s (show z.1+1≤k by omega)
      rw [Nat.add_mul,Nat.one_mul] at p
      have b := Nat.mul_le_mul_right (height T) upper
      dsimp [L] at left
      omega
    exact ⟨equal,by dsimp [L,U] at right;rw [equal] at right;omega⟩
  · rintro ⟨eq,le⟩
    dsimp [L,U]
    rw [eq]
    omega

theorem full_leaves (h : ℕ) : leaves (full h)=2^h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [full,leaves,ih,pow_succ]; omega

theorem full_height (h : ℕ) : height (full h)=h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [full,height,ih]

def shape16 : Shape :=
  let x := full 13
  let p2 := Shape.fork x x
  let p3 := Shape.fork p2 x
  let p4 := Shape.fork p2 p2
  Shape.fork (Shape.fork p3 p2) p4

end PorsCdf

open Finset


open PorsOctopus PorsCdf PorsCapacity PorsRadix

namespace PorsBaseAux
private theorem filter_mono {I : Type} (p q : I→Bool) (xs : List I)
    (h : ∀ z, p z=true → q z=true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    cases hp : p z <;> cases hq : q z <;>
      simp [List.filter_cons,hp,hq] <;> first | omega | have := h z hp; simp [hq] at this

theorem counts_mono (T : Shape) (k : ℕ) {i j : ℕ} (h : i≤j) :
    count T k i≤count T k j := by
  apply filter_mono
  intro z hz
  simpa [decide_eq_true_iff] using
    (show z.1=k ∧ z.2 ≤ j from by
      have p := of_decide_eq_true hz
      exact ⟨p.1,p.2.trans h⟩)

def binom (t k : ℕ) := t.descFactorial k / k.factorial
def th (l : ℕ) := 30+6*((28+16*l+31)/32)
def gas (d u w l s : ℕ) :=
  42*(d*(2^u*(l*w+2)-1+attempts w l s))+(th l-42)*(d*2^u)
end PorsBaseAux

open PorsBaseAux
namespace PorsModel

def grow (a : ℕ) : ℕ → ℕ → Shape
  | 0,e => if e=0 then full a else full (a+1)
  | n+1,e => if e=0 then full (a+(n+1)) else
    if 2^(n+1)≤e then full (a+(n+2)) else
    Shape.fork (grow a n (min e (2^n))) (grow a n (e-2^n))

def tree (k a : ℕ) := grow a k.log2 (k-2^k.log2)

def cost (T : Shape) (k a m : ℕ) :=
  let c := count T k m
  (binom (k*2^a) k+c-1)/c

def accepts (T : Shape) (d u k a w l s m : ℕ) :=
  0<count T k m ∧
  100*(gas d u w l s+42*(3*(k*2^a)-1)+96*cost T k a m) <
    111*(gas d u w l s+42*(k-1)*(3*2^a-1)+th (k-1)+96*2^a)

def choice (T : Shape) (d u k a w l s m : ℕ) :=
  let b := (k-1)*a-22
  b≤m ∧ m≤b+19 ∧ 0<count T k b ∧
    (accepts T d u k a w l s m ∨ m=b+19) ∧
    ∀ j, b≤j → j<m → ¬accepts T d u k a w l s j

theorem pos {T : Shape} {d u k a w l s m : ℕ} (ch : choice T d u k a w l s m) :
    0<cost T k a m := by
  let c := count T k m
  let n := binom (k*2^a) k
  have live : 0<c := lt_of_lt_of_le ch.2.2.1 (counts_mono _ _ ch.1)
  have npos : 0<n := by
    rw [show n=(k*2^a).choose k by rw [Nat.choose_eq_descFactorial_div_factorial];rfl]
    exact Nat.choose_pos (Nat.le_mul_of_pos_right _ (by positivity))
  change 0<(n+c-1)/c
  rw [show n+c-1=n-1+c by omega,Nat.add_div_right _ live]
  exact Nat.zero_lt_succ _


theorem canonical_pos {d u k a w l s m : ℕ}
    (ch : choice (tree k a) d u k a w l s m) : 0<cost (tree k a) k a m :=
  pos ch
end PorsModel

end

section

open PorsOctopus PorsCdf PorsCapacity PorsBaseAux PorsModel

namespace PorsCdfBounds

/-- Earlier cutoffs have fewer acceptable subsets and require at least as
    many expected trials, with the source convention of rounding upward. -/
theorem earlier {k a m j : ℕ} (le : m ≤ j)
    (live : 0 < count (tree k a) k m) :
    cost (tree k a) k a j ≤ cost (tree k a) k a m := by
  let n := binom (k*2^a) k
  have pos : 0 < n := by
    rw [show n=(k*2^a).choose k by rw [Nat.choose_eq_descFactorial_div_factorial];rfl]
    exact Nat.choose_pos (Nat.le_mul_of_pos_right _ (by positivity))
  have form (v : ℕ) (hv : 0 < v) : (n+v-1)/v=(n-1)/v+1 := by
    rw [show n+v-1=n-1+v by omega,Nat.add_div_right _ hv]
  have mono := counts_mono (tree k a) k le
  unfold cost
  rw [form _ (live.trans_le mono),form _ live]
  exact Nat.add_le_add_right (Nat.div_le_div_left mono live) 1

private theorem evaluated (k a j c L : ℕ) (h : count (tree k a) k j=c)
    (v : (binom (k*2^a) k+c-1)/c=L) : cost (tree k a) k a j=L := by
  unfold cost
  rw [h]
  exact v

/-- A right-hand digit window and its cumulative starting count suffice to
    recover every cumulative count in the window. -/
theorem project (B z l u m : ℕ) (hB : 1<B) (h1 : l≤m) (h2 : m≤u) :
    (z % B^(m+1)) % (B-1) =
      ((z % B^(l+1)) % (B-1) + (z / B^(l+1) % B^(u-l)) % B^(m-l)) % (B-1) := by
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow B (by omega : m-l≤u-l))]
  rw [show m+1=l+1+(m-l) by omega,pow_add,Nat.mod_mul]
  have base : B ≡ 1 [MOD B-1] := by
    have t := (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (B-1))).add (Nat.ModEq.refl 1)
    simpa [Nat.sub_add_cancel (show 1≤B by omega)] using t
  let x := z % B^(l+1)
  let y := z / B^(l+1) % B^(m-l)
  have hi : B^(l+1)*y ≡ y [MOD B-1] := by
    simpa using (base.pow (l+1)).mul (Nat.ModEq.refl y)
  exact (Nat.mod_modEq x (B-1)).symm.add hi


private def g9_17 : Shape := (Shape.fork (Shape.fork (Shape.fork (full 18) (full 17)) (full 18)) (full 19))
private def window_g9_17 : ℕ := 0x13f60d44000000000000000000000000000000000000000017008d3400000000000000000000000000000000000000001a5aa2f200000000000000000000000000000000000000001e059e0c0000000000000000000000000000

private theorem raw_g9_17 :
    let b : ℕ := 2^191
    let x := b^190
    let z := pack b x (x^(9+1)) g9_17 / x^9
    (z % b^(114+1) % (b-1), z / b^(114+1) % b^(118-114)) =
      (3364940236800263238778741881208277261484032,window_g9_17) := by
  dsimp only
  simp only [g9_17,pack,pack_full]
  decide +kernel

private theorem counts_g9_17 (m : ℕ) (lower : 114≤m) (upper : m≤118) :
    count (tree 9 17) 9 m = (3364940236800263238778741881208277261484032 + window_g9_17 % (2^191)^(m-114)) % (2^191-1) := by
  have shape : tree 9 17 = g9_17 := rfl
  rw [shape,←correct g9_17 9 m 190 (2^191) (by simp [g9_17,height,full_height])
    (by omega) (by simp [g9_17,leaves,full_leaves]),readCount,
    project _ _ 114 118 m (by decide) lower upper]
  have vals := Prod.mk.inj raw_g9_17
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^191)^(m-114)) % (2^191-1)) vals.1 vals.2

private theorem cost_9_17_114 : cost (tree 9 17) 9 17 114 = 3622583 :=
  evaluated 9 17 114 3364940236800263238778741881208277261484032 3622583
    ((counts_g9_17 114 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_9_17_118 : cost (tree 9 17) 9 17 118 = 375097 :=
  evaluated 9 17 118 32497708478716516262133498433013263338962944 375097
    ((counts_g9_17 118 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private def g10_16 : Shape := (Shape.fork (Shape.fork (full 18) (full 17)) (full 18))
private def window_g10_16 : ℕ := 0x0

private theorem raw_g10_16 :
    let b : ℕ := 2^204
    let x := b^201
    let z := pack b x (x^(10+1)) g10_16 / x^10
    (z % b^(122+1) % (b-1), z / b^(122+1) % b^(122-122)) =
      (5453124361475206400421020086208498295556210688,window_g10_16) := by
  dsimp only
  simp only [g10_16,pack,pack_full]
  decide +kernel

private theorem counts_g10_16 (m : ℕ) (lower : 122≤m) (upper : m≤122) :
    count (tree 10 16) 10 m = (5453124361475206400421020086208498295556210688 + window_g10_16 % (2^204)^(m-122)) % (2^204-1) := by
  have shape : tree 10 16 = g10_16 := rfl
  rw [shape,←correct g10_16 10 m 201 (2^204) (by simp [g10_16,height,full_height])
    (by omega) (by simp [g10_16,leaves,full_leaves]),readCount,
    project _ _ 122 122 m (by decide) lower upper]
  have vals := Prod.mk.inj raw_g10_16
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^204)^(m-122)) % (2^204-1)) vals.1 vals.2

private theorem cost_10_16_122 : cost (tree 10 16) 10 16 122 = 738518 :=
  evaluated 10 16 122 5453124361475206400421020086208498295556210688 738518
    ((counts_g10_16 122 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

/-- Tuples (selected leaves, base depth, final cutoff, rounded trials). -/
def known (k a j L : ℕ) : Bool :=
  ([(9,17,114,3622583),
    (9,17,118,375097),
    (10,16,122,738518)] :
    List (ℕ×ℕ×ℕ×ℕ)).contains (k,a,j,L)

theorem work_lower (k a j L m : ℕ) (entry : known k a j L=true)
    (le : m≤j) (live : 0<count (tree k a) k m) :
    L ≤ cost (tree k a) k a m := by
  apply le_trans _ (earlier le live)
  simp only [known,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq] at entry
  rcases entry with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact (cost_9_17_114).ge
  · exact (cost_9_17_118).ge
  · exact (cost_10_16_122).ge

end PorsCdfBounds
end

section
namespace SignerSinglePors
open PorsRadix PorsModel PorsBaseAux SingleSignerContour

private def observations : List (ℕ×ℕ) := [(118,375097),(118,375097),(118,375097),(114,3622583),(122,738518)]
private def obs (i : ℕ) := observations[i]?.getD (0,0)
private def field16 (i j : ℕ) := field rows16 i j

private def checked (i : ℕ) : Bool :=
  let u := field16 i 1
  let k := field16 i 3
  let a := field16 i 4
  let l := field16 i 5
  let w := field16 i 6
  let j := (obs i).1
  let L := (obs i).2
  decide (field16 i 8≤j ∧ PorsCdfBounds.known k a j L=true ∧
    10000000<2^u*(l*w+2)-1+w+(3*(k*2^a)-1)+2*L)

private theorem work : (List.range 5).all checked=true := by decide +kernel

private theorem terminal16 {u k a w l s m : ℕ} (hw : 0<w) (hl : 0<l)
    (live : 0<Fintype.card (layer w l s))
    (select : choice (tree k a) 1 u k a w l s m)
    (sign : signer 1 u k a w l s (cost (tree k a) k a m)≤10000000)
    (region : ∃ i<5, covered rows16 i 1 u k a m w l) : False := by
  obtain ⟨i,hi,_,eu,_,ek,ea,el,wr,_,mmax⟩ := region
  change u=field16 i 1 at eu
  change k=field16 i 3 at ek
  change a=field16 i 4 at ea
  change l=field16 i 5 at el
  change field16 i 6≤w at wr
  change m≤field16 i 8 at mmax
  have check := List.all_eq_true.mp work i (List.mem_range.mpr hi)
  unfold checked at check
  simp only [←eu,←ek,←ea,←el,decide_eq_true_eq] at check
  have earlier := mmax.trans check.1
  have pos := select.2.2.1.trans_le (counts_mono _ _ select.1)
  have lo := PorsCdfBounds.work_lower k a (obs i).1 (obs i).2 m check.2.1 earlier pos
  have draws := wr.trans (radix_le_attempts w l s hw hl live)
  have treeLe := Nat.mul_le_mul_left (2^u) (Nat.add_le_add_right (Nat.mul_le_mul_left l wr) 2)
  simp only [PorsRadix.signer, one_mul] at sign
  have impossible := check.2.2
  omega

/-- One full-word tree under the signing cap and clipped PORS+FP risk, with
    the canonical positive-start chooser including its forced last return. -/
theorem lower (high : Bool) (u k a w l s m : ℕ)
    (hu : 0<u) (hk : 0<k) (ha : 0<a) (hw : 2≤w) (hl : 0<l)
    (full : 2^128≤w^l) (live : 0<Fintype.card (layer w l s))
    (select : choice (tree k a) 1 u k a w l s m)
    (sign : signer 1 u k a w l s (cost (tree k a) k a m)≤10000000)
    (safe : PorsOrder.expectation (if high then 20 else 16) u k a≤1/(2:ℚ)^128) :
    (if high then 3764 else 2932)≤bytes 1 u k m l := by
  by_contra! cheap
  rcases geometry high 1 u k a m _ w l s (by decide) rfl hu hk ha select.1 hl (by omega)
      full live sign cheap with ⟨i,hi,hh,kk,aa,_⟩|ok
  · simp only [one_mul] at hh
    cases high with
    | false => exact not_lt_of_ge safe ((SingleSignerRisk.box16 i hi).trans_le
        (PorsOrder.risk_antitone 16 _ _ _ _ _ _ hk hh kk aa))
    | true => exact not_lt_of_ge safe ((SingleSignerRisk.box20 i hi).trans_le
        (PorsOrder.risk_antitone 20 _ _ _ _ _ _ hk hh kk aa))
  · cases high with
    | false => exact terminal16 (by omega) hl live select sign ok
    | true => obtain ⟨i,lim,_⟩ := ok; exact (Nat.not_lt_zero i) lim

end SignerSinglePors

end

namespace ForsSide

section

open Finset

namespace PorsLower

private theorem scale_mul {S a b A B C D : ℕ} (hS : 0<S)
    (ha : a*A ≤ S*B) (hb : b*C ≤ S*D) :
    (a*b/S)*(A*C) ≤ S*(B*D) := by
  refine Nat.le_of_mul_le_mul_left ?_ hS
  calc
    S*((a*b/S)*(A*C)) = (a*b/S*S)*(A*C) := by ac_rfl
    _ ≤ (a*b)*(A*C) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
    _ = (a*A)*(b*C) := by ac_rfl
    _ ≤ (S*B)*(S*D) := Nat.mul_le_mul ha hb
    _ = S*(S*(B*D)) := by ac_rfl

def exponent : List Bool → ℕ
  | [] => 0
  | b :: bs => exponent bs + exponent bs + (if b then 1 else 0)

def powLower (S a : ℕ) : List Bool → ℕ
  | [] => S
  | b :: bs =>
    let x := powLower S a bs
    let y := x*x/S
    if b then y*a/S else y

theorem pow_lower {S H num a : ℕ} (hS : 0<S) (ha : a*H ≤ S*num) (bs : List Bool) :
    powLower S a bs * H^(exponent bs) ≤ S*num^(exponent bs) := by
  induction bs with
  | nil => simp [powLower,exponent]
  | cons b bs ih =>
    have pair := scale_mul hS ih ih
    cases b with
    | false => simpa [powLower,exponent,pow_add] using pair
    | true => simpa [powLower,exponent,pow_add] using scale_mul hS pair ha

/-- Binomial numerator with denominator H^q for R ~ Bin(q, 1/H). -/
def weight (q H r : ℕ) := q.choose r * (H-1)^(q-r)

private theorem weight_step {q H r : ℕ} (hr : r<q) :
    weight q H (r+1) * ((H-1)*(r+1)) = weight q H r * (q-r) := by
  have e : q-r = (q-(r+1))+1 := by omega
  calc
    _ = (q.choose (r+1)*(r+1))*((H-1)^(q-(r+1))*(H-1)) := by unfold weight; ac_rfl
    _ = (q.choose r*(q-r))*((H-1)^(q-r)) := by rw [Nat.choose_succ_right_eq, ← pow_succ, ← e]
    _ = _ := by unfold weight; ac_rfl

def lowerMass (b q H : ℕ) : ℕ → ℕ
  | 0 => b
  | r+1 => lowerMass b q H r*(q-r)/((H-1)*(r+1))

theorem mass_lower {b S q H : ℕ} (hH : 1<H)
    (h0 : b*H^q ≤ S*(H-1)^q) {r : ℕ} (hr : r≤q) :
    lowerMass b q H r * H^q ≤ S * weight q H r := by
  induction r with
  | zero => simpa [lowerMass,weight] using h0
  | succ r ih =>
    have hr' : r<q := by omega
    have last := ih hr'.le
    let den := (H-1)*(r+1)
    have hden : 0<den := Nat.mul_pos (by omega) (by omega)
    refine Nat.le_of_mul_le_mul_left ?_ hden
    calc
      den*(lowerMass b q H (r+1)*H^q)
          = (lowerMass b q H r*(q-r)/den*den)*H^q := by
            change den*((lowerMass b q H r*(q-r)/den)*H^q)=_
            ac_rfl
      _ ≤ (lowerMass b q H r*(q-r))*H^q := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
      _ = (lowerMass b q H r*H^q)*(q-r) := by ac_rfl
      _ ≤ (S*weight q H r)*(q-r) := Nat.mul_le_mul_right _ last
      _ = den*(S*weight q H (r+1)) := by
        dsimp [den]
        calc
          _ = S*(weight q H r*(q-r)) := by ac_rfl
          _ = _ := by rw [← weight_step hr']; ac_rfl

end PorsLower

namespace PorsMonotone

def mass (q r : ℕ) (p : ℚ) :=
  (q.choose r : ℚ) * p^r * (1-p)^(q-r)

def average (q : ℕ) (p : ℚ) (f : ℕ → ℚ) :=
  ∑ r ∈ range (q+1), mass q r p * f r

private theorem succ_mass (q r : ℕ) (p : ℚ) (hr : r≤q) :
    mass (q+1) (r+1) p = (1-p)*mass q (r+1) p + p*mass q r p := by
  rcases hr.eq_or_lt with e|lt
  · subst r
    simp [mass,pow_succ]
    ring
  · have e : q-r=(q-(r+1))+1 := by omega
    unfold mass
    rw [Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ]
    rw [e,pow_succ (1-p),pow_succ p]
    ring

theorem avg_step (q : ℕ) (p : ℚ) (f : ℕ → ℚ) :
    average (q+1) p f = (1-p)*average q p f + p*average q p (fun r ↦ f (r+1)) := by
  have shift : (∑ i ∈ range (q+1), mass q (i+1) p*f (i+1)) + mass q 0 p*f 0 =
      average q p f := by
    rw [sum_range_succ]
    simp only [mass, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self q), Nat.cast_zero, zero_mul,add_zero]
    exact (sum_range_succ' (fun r ↦ mass q r p*f r) q).symm
  have zer : mass (q+1) 0 p = (1-p)*mass q 0 p := by
    simp [mass,pow_succ,mul_comm]
  unfold average
  rw [sum_range_succ',zer]
  calc
    _ = (∑ i ∈ range (q+1), ((1-p)*(mass q (i+1) p*f (i+1)) +
      p*(mass q i p*f (i+1)))) + ((1-p)*mass q 0 p)*f 0 := by
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [succ_mass q i p (by have := mem_range.mp hi; omega)]
      ring
    _ = _ := by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
      change _ = (1-p)*average q p f + _
      rw [←shift]
      ring

theorem pointwise {p : ℚ} (hp : 0≤p) (hp' : p≤1)
    (q : ℕ) {f g : ℕ→ℚ} (hh : ∀ r, f r≤g r) :
    average q p f≤average q p g := by
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left (hh i)
  unfold mass
  have : 0≤1-p := by linarith
  positivity

theorem monotone_probability {p v : ℚ} (hp : 0≤p) (hpv : p≤v) (hv : v≤1)
    (q : ℕ) (f : ℕ→ℚ) (hf : Monotone f) :
    average q p f ≤ average q v f := by
  induction q generalizing f with
  | zero => simp [average,mass]
  | succ q ih =>
    rw [avg_step,avg_step]
    have hi := ih f hf
    have hj := ih (fun r ↦ f (r+1)) (hf.comp (fun _ _ h ↦ Nat.succ_le_succ h))
    have hk := pointwise (hp.trans hpv) hv q (fun r ↦ hf (Nat.le_succ r))
    have hp' : 0≤1-p := by linarith
    have h1 := mul_le_mul_of_nonneg_left hi hp'
    have h2 := mul_le_mul_of_nonneg_left hj hp
    have h3 := mul_nonneg (sub_nonneg.mpr hpv) (sub_nonneg.mpr hk)
    nlinarith

end PorsMonotone
open Finset PorsLower PorsMonotone

namespace ForsRisk

def miss (A : ℕ) : ℚ := 1 - 1/(A:ℚ)
def hit (A r : ℕ) : ℚ := 1 - (miss A)^r
def risk (q h k a : ℕ) := average q (1/(2:ℚ)^h) (fun r ↦ hit (2^a) r ^ (k-1))

private theorem hit_lower {A : ℕ} (hA : 2 ≤ A) (r : ℕ) :
    (r:ℚ) / ((A:ℚ)-1+r) ≤ hit A r := by
  have ha : (2:ℚ) ≤ A := by exact_mod_cast hA
  have hp : 0 ≤ miss A := by
    unfold miss
    rw [sub_nonneg, div_le_iff₀ (by linarith : 0 < (A:ℚ))]
    linarith
  have aux (i : ℕ) : ((A:ℚ)-1+i) * (miss A)^i ≤ A-1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have lc : ((A:ℚ)-1+(i+1:ℕ)) * miss A ≤ (A:ℚ)-1+i := by
        unfold miss
        push_cast
        field_simp
        nlinarith
      rw [pow_succ, ← mul_assoc, mul_comm _ (miss A), ← mul_assoc]
      calc
        miss A * ((A:ℚ)-1+↑(i+1)) * miss A ^ i ≤ ((A:ℚ)-1+i) * miss A ^ i :=
          mul_le_mul_of_nonneg_right (by simpa [mul_comm] using lc) (pow_nonneg hp i)
        _ ≤ _ := ih
  apply (div_le_iff₀ (by linarith [Nat.cast_nonneg (α:=ℚ) r] : 0 < (A:ℚ)-1+r)).2
  unfold hit
  nlinarith [aux r]

private theorem mass_eq {q H r : ℕ} (hH : 1 < H) (hr : r ≤ q) :
    mass q r (1/(H:ℚ)) = (weight q H r : ℚ)/(H:ℚ)^q := by
  have hh : 0 < (H:ℚ) := by exact_mod_cast (by omega : 0 < H)
  have hg : (1:ℚ) - 1/H = ((H-1 : ℕ):ℚ)/H := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp
  have hn : q = r+(q-r) := by omega
  have ep : (H:ℚ)^q = (H:ℚ)^r * (H:ℚ)^(q-r) :=
    (congrArg (fun n : ℕ ↦ (H:ℚ)^n) hn).trans (pow_add ..)
  unfold mass weight
  rw [hg, ep]; push_cast
  rw [div_pow,div_pow,one_pow]
  field_simp

def term (_S b q H A K r : ℕ) :=
  lowerMass b q H r * r^K / (A-1+r)^K

private theorem term_le {S b q H A : ℕ} (_hS : 0<S) (hh : 1<H) (hA : 2≤A)
    (init : b*H^q ≤ S*(H-1)^q) (K r : ℕ) (hr : r≤q) :
    (term S b q H A K r : ℚ) ≤ S * (mass q r (1/(H:ℚ)) * hit A r ^ K) := by
  let m := lowerMass b q H r
  have h1 := mass_lower hh init hr
  have h1q : (m:ℚ)*(H:ℚ)^q ≤ (S:ℚ)*(weight q H r : ℚ) := by exact_mod_cast h1
  have hHq : (0:ℚ)<H := by exact_mod_cast (by omega : 0<H)
  have hm : (m:ℚ) ≤ (S:ℚ)*mass q r (1/(H:ℚ)) := by
    rw [mass_eq hh hr, ← mul_div_assoc]
    exact (le_div_iff₀ (pow_pos hHq _)).2 h1q
  have dpos : 0 < (A-1+r)^K := Nat.pow_pos (by omega)
  have tail : (term S b q H A K r : ℚ) * ((A-1+r : ℕ):ℚ)^K ≤ (m:ℚ)*(r:ℚ)^K := by
    exact_mod_cast (Nat.div_mul_le_self (m*r^K) ((A-1+r)^K))
  have first : (term S b q H A K r : ℚ) ≤ (m:ℚ)*((r:ℚ)/((A-1+r : ℕ):ℚ))^K := by
    rw [div_pow, ← mul_div_assoc]
    exact (le_div_iff₀ (by exact_mod_cast dpos)).2 tail
  have pos : 0 ≤ (r:ℚ) / ((A-1+r : ℕ):ℚ) := by positivity
  have hc : (r:ℚ) / ((A-1+r : ℕ):ℚ) ≤ hit A r := by
    simpa [Nat.cast_sub (by omega : 1≤A)] using hit_lower hA r
  calc
    _ ≤ _ := first
    _ ≤ ((S:ℚ)*mass q r (1/H)) * hit A r ^ K :=
      mul_le_mul hm (pow_le_pow_left₀ pos hc _) (pow_nonneg pos _) (by linarith [Nat.cast_nonneg (α:=ℚ) m])
    _ = _ := by ring

def bits (n : ℕ) := List.replicate n false ++ [true]

private theorem bits_eq (n : ℕ) : exponent (bits n) = 2^n := by
  induction n with
  | zero => simp [bits,exponent]
  | succ n ih =>
    simpa [bits,List.replicate_succ,exponent,pow_succ,two_mul, Nat.mul_comm] using
      congrArg (fun x : ℕ ↦ x+x) ih

def initMass (S t h : ℕ) :=
  powLower S (S*(2^h-1)/2^h) (bits t)

private theorem init_ok (S t h : ℕ) (hs : 0<S) :
    initMass S t h * (2^h)^(2^t) ≤ S*(2^h-1)^(2^t) := by
  simpa [initMass,bits_eq] using
    pow_lower hs (Nat.div_mul_le_self (S*(2^h-1)) (2^h)) (bits t)

def testSum (S t h k a : ℕ) (rs : Finset ℕ) :=
  ∑ r ∈ rs, term S (initMass S t h) (2^t) (2^h) (2^a) (k-1) r

theorem certificate (S t h k a z : ℕ) (rs : Finset ℕ) (hs : 0<S) (hh : 1<2^h)
    (ha : 2≤2^a) (hr : ∀ r ∈ rs, r ≤ 2^t)
    (observed : S * 2^z < testSum S t h k a rs * 2^128) :
    (2:ℚ)^z < risk (2^t) h k a * 2^128 := by
  have hpart : (testSum S t h k a rs : ℚ) ≤ (S:ℚ) * risk (2^t) h k a := by
    unfold testSum risk average
    rw [Nat.cast_sum, Finset.mul_sum]
    refine (sum_le_sum (fun r hr' ↦ ?_)).trans
      (sum_le_sum_of_subset_of_nonneg (s := rs) (t := range (2^t+1))
        (fun r hr' ↦ mem_range.mpr (by have := hr r hr'; omega)) ?_)
    · simpa only [Nat.cast_pow,Nat.cast_ofNat] using
        term_le hs hh ha (init_ok S t h hs) (k-1) r (hr r hr')
    · intro r _ _
      have hHq : (1:ℚ) < (2:ℚ)^h := by exact_mod_cast hh
      have h1 : 0 ≤ 1-1/(2:ℚ)^h := by rw [sub_nonneg,div_le_iff₀ (by positivity)]; linarith
      have h2 : 0 ≤ miss (2^a) := by
        unfold miss; rw [sub_nonneg, div_le_iff₀ (by positivity), one_mul]
        exact_mod_cast (show 1 ≤ (2:ℕ)^a by omega)
      have h3 : 0 ≤ hit (2^a) r := by
        apply sub_nonneg.mpr
        exact pow_le_one₀ h2 (sub_le_self _ (by positivity))
      unfold mass
      positivity
  have obs : (S:ℚ)*2^z < (testSum S t h k a rs : ℚ)*2^128 := by exact_mod_cast observed
  have fin := lt_of_lt_of_le obs (mul_le_mul_of_nonneg_right hpart (by positivity : (0:ℚ) ≤ 2^128))
  rw [mul_assoc] at fin
  exact (mul_lt_mul_iff_right₀ (by exact_mod_cast hs : (0:ℚ)<S)).mp fin

private theorem miss_bounds (a : ℕ) : 0 ≤ miss (2^a) ∧ miss (2^a) ≤ 1 := by
  constructor
  · unfold miss
    rw [sub_nonneg,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast Nat.one_le_two_pow
  · exact sub_le_self _ (by positivity)

private theorem hit_bounds (a r : ℕ) : 0 ≤ hit (2^a) r ∧ hit (2^a) r ≤ 1 := by
  have am := miss_bounds a
  exact ⟨sub_nonneg.mpr (pow_le_one₀ am.1 am.2), sub_le_self _ (pow_nonneg am.1 _)⟩

theorem risk_antitone {q h H k K a A : ℕ} (hh : h≤H) (hk : k≤K) (ha : a≤A) :
    risk q H K A ≤ risk q h k a := by
  have hw (n : ℕ) : (1:ℚ)/(2:ℚ)^n ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact one_le_pow₀ (by norm_num)
  have p1 : (1:ℚ)/(2:ℚ)^H ≤ (1:ℚ)/(2:ℚ)^h :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hh)
  have am := miss_bounds A
  have inc : Monotone (fun r ↦ hit (2^A) r ^ (K-1)) := by
    intro i j hij
    apply pow_le_pow_left₀ (hit_bounds A i).1
    apply sub_le_sub_left
    exact pow_le_pow_of_le_one am.1 am.2 hij
  have hmove := monotone_probability (by positivity) p1 (hw h) q _ inc
  refine hmove.trans (pointwise (by positivity) (hw h) q (fun r ↦ ?_))
  have miss_order : miss (2^a) ≤ miss (2^A) := by
    unfold miss
    apply sub_le_sub_left
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ha)
  have ht : hit (2^A) r ≤ hit (2^a) r :=
    sub_le_sub_left (pow_le_pow_left₀ (miss_bounds a).1 miss_order r) _
  exact (pow_le_pow_left₀ (hit_bounds A r).1 ht _).trans
    (pow_le_pow_of_le_one (hit_bounds a r).1 (hit_bounds a r).2 (by omega))

def coord (packed index digit : ℕ) :=
  packed / (128^(4*index+digit)) % 128

def covers (packed count h k a z : ℕ) : Prop :=
  ∃ i < count, h ≤ coord packed i 0 ∧ k ≤ coord packed i 1 ∧
    a ≤ coord packed i 2 ∧ z ≤ coord packed i 3

theorem spread {q packed count : ℕ}
    (endpoints : ∀ i < count, (2:ℚ)^(coord packed i 3) <
      risk q (coord packed i 0) (coord packed i 1) (coord packed i 2)*2^128)
    {h k a z : ℕ} (c : covers packed count h k a z) :
    (2:ℚ)^z < risk q h k a * 2^128 := by
  obtain ⟨i,hi,hh,hk,ha,hz⟩ := c
  exact lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) hz)
    (lt_of_lt_of_le (endpoints i hi)
      (mul_le_mul_of_nonneg_right (risk_antitone hh hk ha) (by positivity)))

theorem at_list (t h k a z : ℕ) (rs : List ℕ) (hh : 1<2^h) (ha : 2≤2^a)
    (hr : rs.all (fun r ↦ decide (r ≤ 2^t)) = true)
    (test : 2^512*2^z < testSum (2^512) t h k a rs.toFinset * 2^128) :
    (2:ℚ)^z < risk (2^t) h k a * 2^128 := by
  apply certificate (2^512) t h k a z rs.toFinset (by positivity) hh ha _ test
  simp only [List.all_eq_true,decide_eq_true_eq] at hr
  simpa using hr

end ForsRisk
end

section
namespace ForsRisk
open PorsMonotone

private theorem risk_queries (h k a : ℕ) : Monotone (fun q ↦ risk q h k a) := by
  apply monotone_nat_of_le_succ
  intro q
  let p := 1/(2:ℚ)^h
  let f := fun r ↦ hit (2^a) r ^ (k-1)
  have pn : 0≤p := by dsimp [p]; positivity
  have pl : p≤1 := by
    dsimp [p]
    rw [div_le_iff₀ (by positivity),one_mul]
    exact one_le_pow₀ (by norm_num)
  have fs (r : ℕ) : f r≤f (r+1) := by
    have m := miss_bounds a
    apply pow_le_pow_left₀ (hit_bounds a r).1
    apply sub_le_sub_left
    exact pow_le_pow_of_le_one m.1 m.2 (by omega)
  change average q p f≤average (q+1) p f
  rw [avg_step]
  have eq : average q p f = (1-p)*average q p f + p*average q p f := by ring
  exact eq.le.trans (add_le_add_right (mul_le_mul_of_nonneg_left (pointwise pn pl q fs) pn) _)

theorem thin_signer_single_6 : (2:ℚ)^19 < risk 1048576 6 12 18 * 2^128 := by
  have early := certificate (2^1024) 15 6 12 18 19 ({522} : Finset ℕ)
    (by positivity) (by decide) (by decide) (by intro r hr; simp at hr; subst r; decide)
    (by decide +kernel)
  exact early.trans_le (mul_le_mul_of_nonneg_right (risk_queries 6 12 18 (by decide : 2^15≤1048576)) (by positivity))
theorem thin_signer_single_4 : (2:ℚ)^21 < risk 1048576 4 13 17 * 2^128 := by
  have early := certificate (2^1024) 13 4 13 17 21 ({520} : Finset ℕ)
    (by positivity) (by decide) (by decide) (by intro r hr; simp at hr; subst r; decide)
    (by decide +kernel)
  exact early.trans_le (mul_le_mul_of_nonneg_right (risk_queries 4 13 17 (by decide : 2^13≤1048576)) (by positivity))
end ForsRisk
end

section
namespace SignerSingleFors
def roots : ℕ := 115588921703476614983852299649642115063051904501145569411840609656140756259287548202637155143117005322098485877208957426460541614582052079690741605449755225304901303685217202930866241525921417340230648297145989263149452427089050093715373666690529938397919254874403450220577007065304272943274600067902933344349739250880706598219288141716349551607486782856537306092507582737754801713306053739583716194004137404355524467994319339924919809210478876706160564201998390469698833961271111078828636171861631324447846487966670261504576950263511004617643273235959257233400824306220076026716155490174078058639510070437032133436002332249679078345600817906859274618963873994053784643438427565812418674875708951062782912698655359186900304658728806564337569455931916718529941753525466546076009662543529777973446263328070859317262649732254020871787928408429916494087431540508988390383588709467611880867884829553593566953856201539092307552446902706791701172858796632545886490343130042015376179742528544813848961037775321481602357661958494395053642046469953065658595618246400243595963955999114113273343557335338430247987418623681428001462451411336261489736956148233196689626604317519907020985962438319146207857757245641531609268605881777337309937725694499846398422418265581309304072322550707398649845643061486643149106055037850738506414175840792157617114403531616132117235470349676576605384209969578287030133228833888275624539908164038303641619070273620467937775775290118031728395017169352040687406480066115909487567231380481002767427849277938994921581719786894433440624451947269895844434487689607979393477407837073735075102470112810824321567171394204393455624706550483667777
@[ext] structure Pt where
  h : ℕ
  k : ℕ
  a : ℕ
  z : ℕ

def dom (p x : Pt) := p.h≤x.h ∧ p.k≤x.k ∧ p.a≤x.a ∧ p.z≤x.z
instance (p x : Pt) : Decidable (dom p x) := by unfold dom;infer_instance
def coord (b i j : ℕ) := b / (128^(4*i+j)) % 128
def point (b i : ℕ) : Pt := ⟨coord b i 0,coord b i 1,coord b i 2,coord b i 3⟩
def covers (b n : ℕ) (x : Pt) : Prop := ∃ i<n, dom x (point b i)
def outside (b n : ℕ) (x : Pt) : Prop := ∃ i<n, dom (point b i) x

private theorem trans {p q x : Pt} (pq : dom p q) (qx : dom q x) : dom p x :=
  ⟨pq.1.trans qx.1,pq.2.1.trans qx.2.1,pq.2.2.1.trans qx.2.2.1,pq.2.2.2.trans qx.2.2.2⟩

def partition (b count neg nneg : ℕ) : ℕ → Pt → Bool
  | 0,p => (List.range nneg).any (fun i ↦ decide (dom (point neg i) p))
  | n+1,p =>
    let e:=point b (count-(n+1))
    if dom p e then
      partition b count neg nneg n {p with h:=e.h+1} &&
      partition b count neg nneg n {p with k:=e.k+1} &&
      partition b count neg nneg n {p with a:=e.a+1} &&
      partition b count neg nneg n {p with z:=e.z+1}
    else partition b count neg nneg n p

private theorem partition_ok {b count neg nneg : ℕ} (x : Pt) (n : ℕ) (hn : n≤count)
    (p : Pt) (inside : dom p x) (cert : partition b count neg nneg n p=true) :
    covers b count x ∨ outside neg nneg x := by
  induction n generalizing p with
  | zero =>
    obtain ⟨i,hi,hit⟩ := List.any_eq_true.mp cert
    exact Or.inr ⟨i,List.mem_range.mp hi,trans (of_decide_eq_true hit) inside⟩
  | succ n ih =>
    let e:=point b (count-(n+1))
    have next:=ih (by omega)
    change (if dom p e then _ else _)=true at cert
    split at cert
    · simp only [Bool.and_eq_true] at cert
      rcases cert with ⟨⟨⟨h,k⟩,a⟩,z⟩
      by_cases hh : x.h≤e.h
      · by_cases hk : x.k≤e.k
        · by_cases ha : x.a≤e.a
          · by_cases hz : x.z≤e.z
            · exact Or.inl ⟨count-(n+1),by omega,hh,hk,ha,hz⟩
            · apply next _ _ z
              exact ⟨inside.1,inside.2.1,inside.2.2.1,Nat.lt_of_not_ge hz⟩
          · apply next _ _ a
            exact ⟨inside.1,inside.2.1,Nat.lt_of_not_ge ha,inside.2.2.2⟩
        · apply next _ _ k
          exact ⟨inside.1,Nat.lt_of_not_ge hk,inside.2.2.1,inside.2.2.2⟩
      · apply next _ _ h
        exact ⟨Nat.lt_of_not_ge hh,inside.2.1,inside.2.2.1,inside.2.2.2⟩
    · exact next p inside cert

def low (l : ℕ) := roots/(8388608^(l-1))%8388608
private theorem root_test : (List.range 240).all
    (fun i ↦ decide ((low (i+1)-1)^(i+1)<2^128))=true := by decide +kernel
private theorem minw {l w : ℕ} (hl : 0<l) (bl : l≤240) (cap : 2^128≤w^l) : low l≤w := by
  by_contra! wrong
  have hm := List.all_eq_true.mp root_test (l-1) (List.mem_range.mpr (by omega))
  rw [show l-1+1=l by omega] at hm
  exact (not_lt_of_ge cap) (lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : w≤low l-1) _) (of_decide_eq_true hm))

def size (d h k a l : ℕ) := 32+4*d+16*((k-1)*(a+1)+h+d*l)
def signer (d u k a z w l s : ℕ) :=
  d*(2^u*(l*w+2)-1+PorsRadix.attempts w l s)+(k-1)*(3*2^a-1)+1+2*2^z

private def ceilHeight (p : Pt) (d : ℕ) := (p.h+d-1)/d
private def impossible (B d l : ℕ) (p : Pt) : Bool :=
  let u := ceilHeight p d
  decide (B≤size d (d*u) p.k p.a l ∨ 10000000 <
    d*(2^u*(l*low l+2)-1)+(p.k-1)*(3*2^p.a-1)+1+2*2^(max p.a p.z))
private def checkD (B neg nn d : ℕ) :=
  (List.range nn).all fun i ↦ (List.range (B/(16*d))).all fun j ↦
    impossible B d (j+1) (point neg i)

private theorem useCost {B pos nr neg nn : ℕ} (smallB : B≤3764)
    (part : partition pos nr neg nn nr ⟨1,2,1,1⟩=true)
    (cost : checkD B neg nn 1=true)
    (d u k a z w l s : ℕ) (hd : 0<d) (one : d=1) (hu : 0<u) (hk : 2≤k) (ha : 0<a)
    (hz : a≤z) (hl : 0<l) (cap : 2^128≤w^l)
    (sg : signer d u k a z w l s≤10000000) (sm : size d (d*u) k a l<B) :
    covers pos nr ⟨d*u,k,a,z⟩ := by
  rcases partition_ok ⟨d*u,k,a,z⟩ nr le_rfl ⟨1,2,1,1⟩
    ⟨Nat.mul_pos hd hu,hk,ha,ha.trans_le hz⟩ part with yes|⟨i,hi,ins⟩
  · exact yes
  exfalso
  let p := point neg i
  obtain ⟨hh,hk',ha',hz'⟩ : dom p ⟨d*u,k,a,z⟩ := ins
  change p.h≤d*u at hh
  change p.k≤k at hk'
  change p.a≤a at ha'
  change p.z≤z at hz'
  have bound := sm
  unfold size at bound
  have dl := Nat.mul_le_mul_left d hl
  have ld := Nat.mul_le_mul_right l hd
  simp only [Nat.mul_one,Nat.one_mul] at dl ld
  have ll : l≤B/(16*d) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).2
    rw [show l*(16*d)=16*(d*l) by ring]
    omega
  have lmin := minw hl (by omega : l≤240) cap
  have upper : ceilHeight p d≤u := by
    unfold ceilHeight
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul hd).2
    rw [Nat.succ_mul,Nat.mul_comm u d]
    omega
  have checked : checkD B neg nn d=true := by simpa only [one] using cost
  have ck := List.all_eq_true.mp checked i (List.mem_range.mpr hi)
  have ok := List.all_eq_true.mp ck (l-1) (List.mem_range.mpr (by omega))
  rw [show l-1+1=l by omega] at ok
  change impossible B d l p=true at ok
  have ok' := of_decide_eq_true (show decide (_ ∨ _)=true from ok)
  have inodes := Nat.mul_le_mul (Nat.sub_le_sub_right hk' 1) (Nat.add_le_add_right ha' 1)
  have ih := Nat.mul_le_mul_left d upper
  rcases ok' with large|expensive
  · unfold size at large
    omega
  · have iw := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) upper)
        (Nat.add_le_add_right (Nat.mul_le_mul_left l lmin) 2)
    have iz := Nat.pow_le_pow_right (by decide : 0<2) (max_le (ha'.trans hz) hz')
    have ia := Nat.pow_le_pow_right (by decide : 0<2) ha'
    have it := Nat.mul_le_mul_left d (show 2^ceilHeight p d*(l*low l+2)-1 ≤
        2^u*(l*w+2)-1+PorsRadix.attempts w l s by omega)
    have ifor := Nat.mul_le_mul (Nat.sub_le_sub_right hk' 1)
        (show 3*2^p.a-1 ≤ 3*2^a-1 by omega)
    unfold signer at sg
    omega

def boxes16 : ℕ := 12605020053106902032454067415875974454428414342793661489688352504760608873647038970972925620331385174957104707446483843696391184031462543635982524015628927685321215504463824936409034593444899087
def neg16 : ℕ := 5798306495592347929377662436023329294075543864567272052024717649439428874134780470556611537999764796065342472640163757249606042162904153855176301281972745088334758209805585779705819853181923542697006494139754100137492888238199561592804736896770824316954421474373230478301269394194746055054824927785839453290753
private theorem part16 : partition boxes16 23 neg16 37 23 ⟨1,2,1,1⟩=true := by decide +kernel
private theorem cost16 : checkD 2932 neg16 37 1=true := by decide +kernel
private theorem risk16 (i : ℕ) (hi : i<23) : (2:ℚ)^(ForsRisk.coord boxes16 i 3) < ForsRisk.risk 65536 (ForsRisk.coord boxes16 i 0) (ForsRisk.coord boxes16 i 1) (ForsRisk.coord boxes16 i 2)*2^128 := by
  interval_cases i
  · apply ForsRisk.at_list 16 15 82 4 22 [14,15,16,17,18,19,20] <;> decide +kernel
  · apply ForsRisk.at_list 16 15 26 7 22 [10,11,12,13,14,15] <;> decide +kernel
  · apply ForsRisk.at_list 16 15 7 19 22 [5] <;> decide +kernel
  · apply ForsRisk.at_list 16 12 17 11 22 [25,26,27,28,29,30] <;> decide +kernel
  · apply ForsRisk.at_list 16 8 87 8 22 [293] <;> decide +kernel
  · apply ForsRisk.at_list 16 15 13 11 22 [8,9] <;> decide +kernel
  · apply ForsRisk.at_list 16 9 14 15 22 [138,139,140,141,142] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 19 9 22 [11,12,13,14,15,16] <;> decide +kernel
  · apply ForsRisk.at_list 16 12 10 16 22 [19,20,21,22,23,24,25,26,27] <;> decide +kernel
  · apply ForsRisk.at_list 16 13 12 13 22 [15,16] <;> decide +kernel
  · apply ForsRisk.at_list 16 15 10 14 21 [5,6,7,8,9,10] <;> decide +kernel
  · apply ForsRisk.at_list 16 9 10 18 22 [136] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 9 16 21 [7,8,9,10,11] <;> decide +kernel
  · apply ForsRisk.at_list 16 13 8 18 22 [13] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 7 20 22 [7,8,9] <;> decide +kernel
  · apply ForsRisk.at_list 16 10 28 10 22 [81,82,83,84,85,86,87,88,89] <;> decide +kernel
  · apply ForsRisk.at_list 16 11 9 18 22 [38,39] <;> decide +kernel
  · apply ForsRisk.at_list 16 11 13 14 22 [36,37,38,39,40,41,42,43,44,45,46,47,48] <;> decide +kernel
  · apply ForsRisk.at_list 16 8 11 18 22 [265] <;> decide +kernel
  · apply ForsRisk.at_list 16 12 9 17 22 [22] <;> decide +kernel
  · apply ForsRisk.at_list 16 13 14 12 19 [12,13,14,15,16,17,18,19,20,21,22] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 8 18 20 [7,8,9,10,11] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 11 13 22 [10] <;> decide +kernel
theorem lower16 (u k a z w l s : ℕ) (hu : 0<u) (hk : 2≤k) (ha : 0<a)
    (hz : a≤z) (hl : 0<l) (cap : 2^128≤w^l)
    (sg : signer 1 u k a z w l s≤10000000)
    (sec : ForsRisk.risk 65536 u k a*2^128≤(2:ℚ)^z) : 2932≤size 1 u k a l := by
  by_contra! cheap
  have sec' : ForsRisk.risk 65536 (1*u) k a*2^128≤(2:ℚ)^z := by simpa only [one_mul] using sec
  have cheap' : size 1 (1*u) k a l<2932 := by simpa only [one_mul] using cheap
  obtain ⟨i,hi,hh,hk',ha',hz'⟩ :=
    useCost (by decide) part16 cost16 1 u k a z w l s (by decide) rfl hu hk ha hz hl cap sg cheap'
  exact (not_lt_of_ge sec') (ForsRisk.spread risk16 ⟨i,hi,hh,hk',ha',hz'⟩)

def boxes20 : ℕ := 3235346225316020272942132655210465917625464576860736367907597006810370633192648802150874312974242162167757661607607801956923283741756061354261118000918631108210096197438928616895013766537924336353917070
def neg20 : ℕ := 80467667175618164480247272994832551143836341316288152955167153581022382868688721994406520302327771483873642616874743174620272044192960306252929790921777961026404176899579801096000548969378402097157847696578337849902296831508216469488129186995814490605370328587245104061097664939095224991367425
private theorem part20 : partition boxes20 24 neg20 35 24 ⟨1,2,1,1⟩=true := by decide +kernel
private theorem cost20 : checkD 3764 neg20 35 1=true := by decide +kernel
private theorem risk20 (i : ℕ) (hi : i<24) : (2:ℚ)^(ForsRisk.coord boxes20 i 3) < ForsRisk.risk 1048576 (ForsRisk.coord boxes20 i 0) (ForsRisk.coord boxes20 i 1) (ForsRisk.coord boxes20 i 2)*2^128 := by
  interval_cases i
  · apply ForsRisk.at_list 20 14 113 6 22 [99] <;> decide +kernel
  · apply ForsRisk.at_list 20 12 27 12 22 [270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287] <;> decide +kernel
  · apply ForsRisk.at_list 20 15 8 20 22 [36,37,38,39,40] <;> decide +kernel
  · apply ForsRisk.at_list 20 15 29 9 22 [50,51,52,53] <;> decide +kernel
  · apply ForsRisk.at_list 20 12 16 15 22 [263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278] <;> decide +kernel
  · apply ForsRisk.at_list 20 15 16 12 22 [44] <;> decide +kernel
  · apply ForsRisk.at_list 20 15 89 6 22 [59,60,61,62,63,64,65,66,67,68,69] <;> decide +kernel
  · apply ForsRisk.at_list 20 12 11 18 22 [265] <;> decide +kernel
  · apply ForsRisk.at_list 20 14 13 15 21 [65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85] <;> decide +kernel
  · apply ForsRisk.at_list 20 15 10 17 21 [33,34,35,36,37,38,39,40,41,42,43,44,45,46] <;> decide +kernel
  · apply ForsRisk.at_list 20 12 13 17 20 [248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288] <;> decide +kernel
  · apply ForsRisk.at_list 20 13 18 13 22 [143] <;> decide +kernel
  · apply ForsRisk.at_list 20 12 14 16 22 [265,266,267,268,269,270,271,272] <;> decide +kernel
  · apply ForsRisk.at_list 20 13 11 17 22 [137] <;> decide +kernel
  · apply ForsRisk.at_list 20 14 14 14 22 [75,76] <;> decide +kernel
  · apply ForsRisk.at_list 20 14 19 12 22 [71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88] <;> decide +kernel
  · apply ForsRisk.at_list 20 15 12 15 20 [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53] <;> decide +kernel
  · apply ForsRisk.at_list 20 12 12 17 22 [266] <;> decide +kernel
  · apply ForsRisk.at_list 20 12 12 18 18 [246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288] <;> decide +kernel
  · apply ForsRisk.at_list 20 13 9 20 22 [133,134,135,136,137,138] <;> decide +kernel
  · apply ForsRisk.at_list 20 13 12 16 22 [138] <;> decide +kernel
  · apply ForsRisk.at_list 20 14 11 16 22 [73] <;> decide +kernel
  · exact ForsRisk.thin_signer_single_6
  · exact ForsRisk.thin_signer_single_4
theorem lower20 (u k a z w l s : ℕ) (hu : 0<u) (hk : 2≤k) (ha : 0<a)
    (hz : a≤z) (hl : 0<l) (cap : 2^128≤w^l)
    (sg : signer 1 u k a z w l s≤10000000)
    (sec : ForsRisk.risk 1048576 u k a*2^128≤(2:ℚ)^z) : 3764≤size 1 u k a l := by
  by_contra! cheap
  have sec' : ForsRisk.risk 1048576 (1*u) k a*2^128≤(2:ℚ)^z := by simpa only [one_mul] using sec
  have cheap' : size 1 (1*u) k a l<3764 := by simpa only [one_mul] using cheap
  obtain ⟨i,hi,hh,hk',ha',hz'⟩ :=
    useCost (by decide) part20 cost20 1 u k a z w l s (by decide) rfl hu hk ha hz hl cap sg cheap'
  exact (not_lt_of_ge sec') (ForsRisk.spread risk20 ⟨i,hi,hh,hk',ha',hz'⟩)

theorem lower (high : Bool) (u k a z w l s : ℕ) (hu : 0<u) (hk : 2≤k) (ha : 0<a)
    (hz : a≤z) (hl : 0<l) (cap : 2^128≤w^l)
    (sg : signer 1 u k a z w l s≤10000000)
    (sec : ForsRisk.risk (if high then 1048576 else 65536) u k a*2^128≤(2:ℚ)^z) :
    (if high then 3764 else 2932)≤size 1 u k a l := by
  cases high
  · exact lower16 u k a z w l s hu hk ha hz hl cap sg sec
  · exact lower20 u k a z w l s hu hk ha hz hl cap sg sec

end SignerSingleFors
end

end ForsSide

section

open Finset PorsOctopus PorsCdf PorsCapacity PorsBaseAux PorsModel PorsRadix

namespace FastOctopus

open PorsOctopus

def low (n bits : ℕ) := n &&& (2^bits - 1)

theorem low_eq_mod (n bits : ℕ) : low n bits = n % 2^bits :=
  Nat.and_two_pow_sub_one_eq_mod n bits

def join (B bits left right : ℕ) :=
  low (left*right + B*(left+right)) bits

def perfect (B X bits : ℕ) : ℕ → ℕ
  | 0 => low X bits
  | h+1 =>
    let s := perfect B X bits h
    join B bits s s

theorem perfect_eq (B X bits h : ℕ) :
    perfect B X bits h = PorsOctopus.perfect B X (2^bits) h := by
  induction h with
  | zero => simp only [perfect,PorsOctopus.perfect,low_eq_mod]
  | succ h ih =>
    simp only [perfect,PorsOctopus.perfect,ih,join,PorsOctopus.join,low_eq_mod]

def pack (B X bits : ℕ) : Shape → ℕ
  | .leaf => low X bits
  | .fork L R => join B bits (pack B X bits L) (pack B X bits R)

theorem pack_eq (B X bits : ℕ) (T : Shape) :
    pack B X bits T = PorsOctopus.pack B X (2^bits) T := by
  induction T with
  | leaf => simp only [pack,PorsOctopus.pack,low_eq_mod]
  | fork L R hl hr =>
    simp only [pack,PorsOctopus.pack,hl,hr,join,PorsOctopus.join,low_eq_mod]

theorem pack_full (B X bits h : ℕ) : pack B X bits (full h) = perfect B X bits h := by
  rw [pack_eq,perfect_eq,PorsOctopus.pack_full]

def decoded (x bits stride k first last : ℕ) :=
  let z := x >>> (bits*stride*k)
  (low z (bits*(first+1)) % (2^bits-1),
    low (z >>> (bits*(first+1))) (bits*(last-first)))

theorem decoded_eq (x bits stride k first last : ℕ) :
    decoded x bits stride k first last =
      let b := 2^bits
      let z := x / (b^stride)^k
      (z % b^(first+1) % (b-1), z / b^(first+1) % b^(last-first)) := by
  simp only [decoded,Nat.shiftRight_eq_div_pow,low_eq_mod,←pow_mul]

end FastOctopus


namespace SingleUpper
open Finset PorsMonotone

namespace GasMoment

private theorem total (q : ℕ) (p : ℚ) : average q p (fun _ ↦ 1)=1 := by
  induction q with
  | zero => simp [average,PorsMonotone.mass]
  | succ q ih => rw [avg_step,ih]; ring

private theorem avg_add (q : ℕ) (p : ℚ) (f g : ℕ → ℚ) :
    average q p (fun r ↦ f r+g r)=average q p f+average q p g := by
  simp only [average,mul_add,sum_add_distrib]

theorem chooseMoment (q j : ℕ) (p : ℚ) :
    average q p (fun r ↦ (r.choose j : ℚ))=q.choose j*p^j := by
  induction q generalizing j with
  | zero => simp [average,PorsMonotone.mass]; cases j <;> simp [Nat.choose]
  | succ q ih =>
    cases j with
    | zero => simpa using total (q+1) p
    | succ j =>
      rw [avg_step]
      simp only [Nat.choose_succ_succ,Nat.cast_add]
      rw [avg_add,ih,ih,pow_succ]
      ring

def moment (q k : ℕ) (p : ℚ) : ℚ :=
  ∑ j ∈ range (k+1), (k.stirlingSecond j : ℚ)*j.factorial*q.choose j*p^j

theorem exactMoment (q k : ℕ) (p : ℚ) :
    average q p (fun r ↦ (r:ℚ)^k) = moment q k p := by
  have atR (r : ℕ) : (r:ℚ)^k =
      ∑ j ∈ range (k+1), (k.stirlingSecond j:ℚ)*j.factorial*r.choose j := by
    exact_mod_cast (by
      rw [Nat.pow_eq_sum_stirlingSecond_mul_descFactorial]
      simp only [Nat.descFactorial_eq_factorial_mul_choose,Nat.mul_assoc]
      : r^k = ∑ j ∈ range (k+1), k.stirlingSecond j*j.factorial*r.choose j)
  unfold average moment
  simp_rw [atR,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have localMoment := chooseMoment q j p
  unfold average at localMoment
  calc
    _ = ((k.stirlingSecond j : ℚ)*j.factorial)*
        ∑ r ∈ range (q+1), PorsMonotone.mass q r p*r.choose j := by
      rw [mul_sum];apply sum_congr rfl;intro r _;ring
    _ = _ := by rw [localMoment];ring

private theorem avg_scale (q : ℕ) (p c : ℚ) (f : ℕ → ℚ) :
    average q p (fun r ↦ f r*c) = average q p f*c := by
  unfold average
  rw [sum_mul]
  apply sum_congr rfl
  intro r _
  ring

theorem pors_upper (q h k a : ℕ) :
    let t := k*2^a
    let p := 1/(2:ℚ)^h
    average q p (fun r ↦ ((min (r*k) t).choose k : ℚ)) / t.choose k ≤
      moment q k p * k^k /(k.factorial * (t.choose k:ℚ)) := by
  intro t p
  have hpos : (0:ℚ)<t.choose k := by
    exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_right k (by positivity))
  have nn : 0≤p := by dsimp [p]; positivity
  have small : p≤1 := by
    exact (one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num) : (1:ℚ)≤2^h)).trans_eq (by norm_num)
  have main := pointwise nn small q
    (f:=fun r ↦ ((min (r*k) t).choose k : ℚ) * k.factorial)
    (g:=fun r ↦ (r:ℚ)^k * k^k) (by
      intro r
      exact_mod_cast (by
        rw [Nat.mul_comm _ k.factorial,←Nat.descFactorial_eq_factorial_mul_choose,←Nat.mul_pow]
        exact (Nat.descFactorial_le_pow ..).trans (Nat.pow_le_pow_left (min_le_left ..) _)
        : (min (r*k) t).choose k * k.factorial ≤ r^k*k^k))
  rw [avg_scale,avg_scale,exactMoment] at main
  have fact : (0:ℚ)<k.factorial := by positivity
  rw [div_le_div_iff₀ hpos (mul_pos fact hpos)]
  exact (by simpa [mul_assoc] using mul_le_mul_of_nonneg_right main hpos.le)

end GasMoment

open Finset PorsDecode

namespace GasWitness

def words (w l s : ℕ) :=
  Fintype.card {x : Fin l → Fin w // ∑ i, (x i).val = s}

private theorem indicator (xs : List ℕ) (s : ℕ) :
    (xs.map (fun x ↦ if x=s then 1 else 0)).sum = (bucket s 1 xs).length := by
  unfold bucket
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x=s
    · subst x; simp [ih,Nat.add_comm]
    · by_cases h1 : s≤x
      · have h2 : ¬x≤s := by omega
        simp [h,h1,h2,ih]
      · simp [h,h1,ih]

theorem wordValue (w l s : ℕ) (hc : w^l<2^160-1) :
    words w l s = (((∑ d : Fin w,(2^160)^d.val)^l / (2^160)^s)
      % (2^160)) % (2^160-1) := by
  classical
  let W := Fin l → Fin w
  let e := (Fintype.equivFin W).symm
  let f := fun x : W ↦ ∑ j, (x j).val
  let xs := List.ofFn (fun i ↦ f (e i))
  have sum (g : ℕ→ℕ) : (xs.map g).sum = ∑ x : W, g (f x) := by
    rw [← e.sum_comp (fun x ↦ g (f x))]
    simp [xs,List.map_ofFn,List.sum_ofFn]
  have co : words w l s = (bucket s 1 xs).length := by
    rw [words,Fintype.card_subtype,Finset.card_filter,←indicator,sum]
  have val : value (2^160) xs=(∑ d : Fin w,(2^160)^d.val)^l := by
    rw [value,sum]
    have eq := Fintype.prod_sum (fun _ : Fin l ↦ fun d : Fin w ↦ (2^160:ℕ)^d.val)
    simpa [f,W,Finset.prod_pow_eq_pow_sum] using eq.symm
  have sz (L U : ℕ) : (bucket L U xs).length ≤ w^l := by
    have h := List.length_filter_le (fun j : ℕ ↦ decide (L≤j ∧ j<L+U)) xs
    simpa [bucket,xs,W] using h
  have hd := decode (B:=2^160) (L:=s) (U:=1) (cut:=0) (by decide) xs
    (dvd_zero _) (by have := sz 0 s;omega) ((sz s 1).trans_lt hc)
  simpa only [co,val,pow_one,Nat.mod_zero] using hd.symm

end GasWitness

end SingleUpper

open SingleUpper

open PorsOctopus PorsCdf PorsCapacity PorsBaseAux PorsModel PorsRadix
open SingleUpper

namespace SignerSingleUpper

private def trialPasses (d u k a w l c favorable : ℕ) : Prop :=
  let grind := (w^l+c-1)/c
  let g := 42*(d*(2^u*(l*w+2)-1+grind))+(th l-42)*(d*2^u)
  let trials := (binom (k*2^a) k+favorable-1)/favorable
  0<favorable ∧ 100*(g+42*(3*(k*2^a)-1)+96*trials) <
    111*(g+42*(k-1)*(3*2^a-1)+th (k-1)+96*2^a)

private theorem accepts_eq (d u k a w l s m c favorable : ℕ)
    (word : Fintype.card (layer w l s)=c) (cdf : count (tree k a) k m=favorable) :
    accepts (tree k a) d u k a w l s m ↔ trialPasses d u k a w l c favorable := by
  simp only [accepts,cost,gas,attempts,trialPasses,word,cdf]

private theorem signer_value (d u k a w l s m c favorable : ℕ)
    (word : Fintype.card (layer w l s)=c) (cdf : count (tree k a) k m=favorable) :
    signer d u k a w l s (cost (tree k a) k a m) =
      d*(2^u*(l*w+2)-1+(w^l+c-1)/c)+(3*(k*2^a)-1)+
        2*((binom (k*2^a) k+favorable-1)/favorable) := by
  unfold signer attempts cost
  rw [word,cdf]

private theorem first_acceptance (d u k a w l s m : ℕ)
    (lo : (k-1)*a-22≤m) (hi : m≤(k-1)*a-22+19)
    (live : 0<count (tree k a) k ((k-1)*a-22))
    (accept : accepts (tree k a) d u k a w l s m)
    (prior : m=(k-1)*a-22 ∨ ¬accepts (tree k a) d u k a w l s (m-1)) :
    choice (tree k a) d u k a w l s m := by
  refine ⟨lo,hi,live,Or.inl accept,?_⟩
  intro j jlo jhi ok
  rcases prior with eq|bad
  · omega
  · have hj : j≤m-1 := by omega
    have hc := PorsCdfBounds.earlier hj ok.1
    exact bad ⟨ok.1.trans_le (counts_mono _ _ hj),by have := ok.2; omega⟩

/-- Constructive full-word witnesses with exact sizes and work. -/
structure Fits (p d u k a w l s m B S V : ℕ) : Prop where
  layerCount : 0<d
  layerHeight : 0<u
  fewTimeCount : 0<k
  fewTimeHeight : 0<a
  radix : 2≤w
  length : 0<l
  capacity : 2^128≤w^l
  nonempty : 0<Fintype.card (layer w l s)
  cutoff : choice (tree k a) d u k a w l s m
  accepted : accepts (tree k a) d u k a w l s m
  signerExact : signer d u k a w l s (cost (tree k a) k a m)=S
  signerBudget : S≤10000000
  verifierExact : verifier d u k m w l s=V
  risk : PorsOrder.expectation p (d*u) k a≤1/(2:ℚ)^128
  sizeExact : bytes d u k m l=B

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

private def g11_16 : Shape := Shape.fork (Shape.fork (full 18) (Shape.fork (full 17) (full 16))) (full 18)
private def window_g11_16 : ℕ := 0x0

private theorem raw_g11_16 :
    let b : ℕ := 2^233
    let x := b^221
    let z := pack b x (x^(11+1)) g11_16 / x^11
    (z % b^(138+1) % (b-1), z / b^(138+1) % b^(138-138)) =
      (2514062771158769956682633054183478567026163284246528,window_g11_16) := by
  have valueFast :
      FastOctopus.decoded
        (FastOctopus.pack (2^233) ((2^233)^221) (233*221*(11+1)) g11_16)
        233 221 11 138 138 = (2514062771158769956682633054183478567026163284246528,window_g11_16) := by
    simp only [g11_16,FastOctopus.pack,FastOctopus.pack_full]
    decide +kernel
  simp only [FastOctopus.pack_eq,FastOctopus.decoded_eq,←pow_mul] at valueFast ⊢
  exact valueFast

private theorem counts_g11_16 (m : ℕ) (lower : 138≤m) (upper : m≤138) :
    count (tree 11 16) 11 m =
      (2514062771158769956682633054183478567026163284246528 + window_g11_16 % (2^233)^(m-138)) % (2^233-1) := by
  have shape : tree 11 16 = g11_16 := rfl
  rw [shape,←correct g11_16 11 m 221 (2^233) (by simp [g11_16,height,full_height])
    (by omega) (by decide +kernel),readCount,
    PorsCdfBounds.project _ _ 138 138 m (by decide +kernel) lower upper]
  have vals := Prod.mk.inj raw_g11_16
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^233)^(m-138)) % (2^233-1)) vals.1 vals.2

private theorem c_11_16_138 : count (tree 11 16) 11 138=2514062771158769956682633054183478567026163284246528 :=
  (counts_g11_16 138 (by decide) (by decide)).trans (by decide +kernel)


theorem at16 : Fits 16 1 12 11 16 85 20 1243 138 2932 9994974 601 := by
  have word : Fintype.card (layer 85 20 1243)=1225359435963975904489163117737400 :=
    (GasWitness.wordValue 85 20 1243 (by decide)).trans (by
      rw [geometric _ _ (by decide)]
      decide +kernel)
  have acceptsM : accepts (tree 11 16) 1 12 11 16 85 20 1243 138 := by
    apply (accepts_eq _ _ _ _ _ _ _ _ _ _ word c_11_16_138).mpr
    simp only [trialPasses]; decide +kernel
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by rw [word]; decide,?_,acceptsM,?_,by decide,by decide,?_,by decide⟩
  · apply first_acceptance 1 12 11 16 85 20 1243 138 (by decide) (by decide)
      (by change 0<count (tree 11 16) 11 138; rw [c_11_16_138]; decide) acceptsM
    exact Or.inl (by decide)
  · rw [signer_value 1 12 11 16 85 20 1243 138 _ _ word c_11_16_138]
    decide +kernel
  · apply (GasMoment.pors_upper (2^16) 12 11 16).trans
    simp only [GasMoment.moment,Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel


private def g13_16 : Shape := Shape.fork (full 19) (Shape.fork (Shape.fork (full 17) (full 16)) (full 17))
private def window_g13_16 : ℕ := 0x0

private theorem raw_g13_16 :
    let b : ℕ := 2^275
    let x := b^261
    let z := pack b x (x^(13+1)) g13_16 / x^13
    (z % b^(170+1) % (b-1), z / b^(170+1) % b^(170-170)) =
      (420047432302720056733799010927963599788386183274467648954499072,window_g13_16) := by
  have valueFast :
      FastOctopus.decoded
        (FastOctopus.pack (2^275) ((2^275)^261) (275*261*(13+1)) g13_16)
        275 261 13 170 170 = (420047432302720056733799010927963599788386183274467648954499072,window_g13_16) := by
    simp only [g13_16,FastOctopus.pack,FastOctopus.pack_full]
    decide +kernel
  simp only [FastOctopus.pack_eq,FastOctopus.decoded_eq,←pow_mul] at valueFast ⊢
  exact valueFast

private theorem counts_g13_16 (m : ℕ) (lower : 170≤m) (upper : m≤170) :
    count (tree 13 16) 13 m =
      (420047432302720056733799010927963599788386183274467648954499072 + window_g13_16 % (2^275)^(m-170)) % (2^275-1) := by
  have shape : tree 13 16 = g13_16 := rfl
  rw [shape,←correct g13_16 13 m 261 (2^275) (by simp [g13_16,height,full_height])
    (by omega) (by decide +kernel),readCount,
    PorsCdfBounds.project _ _ 170 170 m (by decide +kernel) lower upper]
  have vals := Prod.mk.inj raw_g13_16
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^275)^(m-170)) % (2^275-1)) vals.1 vals.2

private theorem c_13_16_170 : count (tree 13 16) 13 170=420047432302720056733799010927963599788386183274467648954499072 :=
  (counts_g13_16 170 (by decide) (by decide)).trans (by decide +kernel)


theorem at20 : Fits 20 1 14 13 16 12 36 281 170 3764 9967629 315 := by
  have word : Fintype.card (layer 12 36 281)=3443989510570975451528193759454452 :=
    (GasWitness.wordValue 12 36 281 (by decide)).trans (by
      rw [geometric _ _ (by decide)]
      decide +kernel)
  have acceptsM : accepts (tree 13 16) 1 14 13 16 12 36 281 170 := by
    apply (accepts_eq _ _ _ _ _ _ _ _ _ _ word c_13_16_170).mpr
    simp only [trialPasses]; decide +kernel
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by rw [word]; decide,?_,acceptsM,?_,by decide,by decide,?_,by decide⟩
  · apply first_acceptance 1 14 13 16 12 36 281 170 (by decide) (by decide)
      (by change 0<count (tree 13 16) 13 170; rw [c_13_16_170]; decide) acceptsM
    exact Or.inl (by decide)
  · rw [signer_value 1 14 13 16 12 36 281 170 _ _ word c_13_16_170]
    decide +kernel
  · apply (GasMoment.pors_upper (2^20) 14 13 16).trans
    simp only [GasMoment.moment,Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel


theorem witnesses :
    Fits 16 1 12 11 16 85 20 1243 138 2932 9994974 601 ∧
    Fits 20 1 14 13 16 12 36 281 170 3764 9967629 315 :=
  ⟨at16,at20⟩

end SignerSingleUpper

end

namespace SignerOneBytes

open PorsRadix PorsModel

def target (high : Bool) : ℕ := if high then 3764 else 2932

/-- A canonical single-tree PORS+FP profile under the signer and clipped-risk constraints. -/
def pors (high : Bool) (b : ℕ) : Prop :=
  ∃ u k a w l s m : ℕ,
    0<u ∧ 0<k ∧ 0<a ∧ 2≤w ∧ 0<l ∧ 2^128≤w^l ∧
    0<Fintype.card (layer w l s) ∧ choice (tree k a) 1 u k a w l s m ∧
    signer 1 u k a w l s (cost (tree k a) k a m)≤10000000 ∧
    PorsOrder.expectation (if high then 20 else 16) u k a≤1/(2:ℚ)^128 ∧
    b=bytes 1 u k m l

/-- A single-tree FORS+C profile with at least a forced-zero bits and the signer limit. -/
def fors (high : Bool) (b : ℕ) : Prop :=
  ∃ u k a z w l s : ℕ,
    0<u ∧ 2≤k ∧ 0<a ∧ a≤z ∧ 2≤w ∧ 0<l ∧ 2^128≤w^l ∧
    0<Fintype.card (layer w l s) ∧
    ForsSide.SignerSingleFors.signer 1 u k a z w l s≤10000000 ∧
    ForsSide.ForsRisk.risk (if high then 1048576 else 65536) u k a*2^128≤(2:ℚ)^z ∧
    b=ForsSide.SignerSingleFors.size 1 u k a l

private theorem fits_to_pors (high : Bool) (u k a w l s m b signerHashes verifierHashes : ℕ)
    (fit : SignerSingleUpper.Fits (if high then 20 else 16) 1 u k a w l s m b signerHashes verifierHashes) :
    pors high b := by
  refine ⟨u,k,a,w,l,s,m,fit.layerHeight,fit.fewTimeCount,fit.fewTimeHeight,fit.radix,fit.length,
    fit.capacity,fit.nonempty,fit.cutoff,?_,?_,fit.sizeExact.symm⟩
  · exact fit.signerExact.le.trans fit.signerBudget
  · simpa only [one_mul] using fit.risk

theorem attain (high : Bool) : pors high (target high) := by
  cases high
  · exact fits_to_pors false 12 11 16 85 20 1243 138 2932 9994974 601 SignerSingleUpper.at16
  · exact fits_to_pors true 14 13 16 12 36 281 170 3764 9967629 315 SignerSingleUpper.at20

theorem lower (high : Bool) {b : ℕ} (feasible : pors high b ∨ fors high b) : target high≤b := by
  rcases feasible with hp | hf
  · obtain ⟨u,k,a,w,l,s,m,hu,hk,ha,hw,hl,cap,live,cut,sign,risk,rfl⟩ := hp
    exact SignerSinglePors.lower high u k a w l s m hu hk ha hw hl cap live cut sign risk
  · obtain ⟨u,k,a,z,w,l,s,hu,hk,ha,hz,hw,hl,cap,live,sign,risk,rfl⟩ := hf
    exact ForsSide.SignerSingleFors.lower high u k a z w l s hu hk ha hz hl cap sign risk

/-- Exact full-word single-tree Regime B minima across PORS+FP and FORS+C. -/
theorem minima (high : Bool) : IsLeast {b : ℕ | pors high b ∨ fors high b} (target high) :=
  ⟨Or.inl (attain high),fun _ feasible ↦ lower high feasible⟩

end SignerOneBytes

#print axioms SignerOneBytes.minima
