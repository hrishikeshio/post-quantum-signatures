import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Sym.Card
import Mathlib.Tactic
namespace BSF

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
namespace SingleFors
def execLow (H : ℕ) := (3611758115183245000+19420418848167540*(H+1)+49999999999999)/100000000000000
def gasLow (B _H : ℕ) := 40*B
def hashLimit (_G _B : ℕ) := 450
def nodes (K A : ℕ) := (K-1)*(A+1)
def size (D H K A l : ℕ) := 32+4*D+16*(nodes K A+H+D*l)
def maxD (G D H K A l : ℕ) := (hashLimit G (size D H K A l)-(2+H+nodes K A+2*D))/D
def fixed (D U K A Z l W : ℕ) := D*(2^U*(l*W+2)-1)+(K-1)*(3*2^A-1)+1+2*2^Z
def sign (d u k a z w l s : ℕ) := d*(2^u*(l*w+2)-1+attempts w l s)+(k-1)*(3*2^a-1)+1+2*2^z
def verify (d u k a w l s : ℕ) := 2+d*u+nodes k a+d*((w-1)*l-s+2)

def gate (G D U H K A Z l W : ℕ) : Bool :=
  let F:=fixed D U K A Z l W
  let V:=maxD G D H K A l
  decide (40*size D H K A l<G ∧ F+D*W≤10000000 ∧
    W^l≤((10000000-F)/D)*((V+(l-1)).descFactorial (l-1)/(l-1).factorial))

private theorem fit {G d u k a z w l s D U H K A Z W : ℕ}
    (hd : 0<D) (lowD : D≤d) (lowU : U≤u) (lowH : H≤d*u) (lowK : K≤k)
    (lowA : A≤a) (lowZ : Z≤z) (lowW : W≤w) (hl : 0<l) (hw : 0<w)
    (live : 0<Fintype.card (layer w l s)) (sg : sign d u k a z w l s≤10000000)
    (ve : verify d u k a w l s≤450) (sm : gasLow (size d (d*u) k a l) (verify d u k a w l s)<G) :
    gate G D U H K A Z l W = true ∧ (w-1)*l-s≤maxD G D H K A l := by
  let v:=(w-1)*l-s
  let g:=attempts w l s
  let f:=fixed D U K A Z l W
  have ne : nodes K A ≤ nodes k a := Nat.mul_le_mul (by omega) (by omega)
  have sz : size D H K A l ≤ size d (d*u) k a l := by
    have dl := Nat.mul_le_mul_right l lowD
    unfold size
    omega
  have B := sm
  change 40*size d (d*u) k a l < G at B
  have hh : verify d u k a w l s≤hashLimit G (size D H K A l) := ve
  have hv : v≤maxD G D H K A l := by
    apply (Nat.le_div_iff_mul_le hd).2
    change 2+d*u+nodes k a+d*(v+2)≤hashLimit G (size D H K A l) at hh
    rw [Nat.mul_add] at hh
    have x := Nat.mul_le_mul_right v lowD
    rw [Nat.mul_comm v D]
    omega
  have t : D*(2^U*(l*W+2)-1)≤d*(2^u*(l*w+2)-1) := by
    apply Nat.mul_le_mul lowD
    have raw := Nat.mul_le_mul (Nat.pow_le_pow_right (show 0<2 by decide) lowU)
      (Nat.add_le_add_right (Nat.mul_le_mul_left l lowW) 2)
    omega
  have forscost : (K-1)*(3*2^A-1)≤(k-1)*(3*2^a-1) := by
    apply Nat.mul_le_mul (by omega)
    have step := Nat.pow_le_pow_right (show 0<2 by decide) lowA
    omega
  have zcost := Nat.pow_le_pow_right (show 0<2 by decide) lowZ
  have fg : f+D*g≤10000000 := by
    change d*(2^u*(l*w+2)-1+g)+(k-1)*(3*2^a-1)+1+2*2^z≤10000000 at sg
    rw [Nat.mul_add] at sg
    have mul:=Nat.mul_le_mul_right g lowD
    dsimp [f,fixed]
    omega
  have wl := lowW.trans (radix_le_attempts w l s hw hl live)
  have floor : D*W ≤ D*g := Nat.mul_le_mul_left D wl
  have gg : g≤(10000000-f)/D := by
    apply (Nat.le_div_iff_mul_le hd).2
    rw [Nat.mul_comm g D];omega
  have mass : w^l≤g*Fintype.card (layer w l s) := by
    have h : attempts w l s≤g := le_rfl
    rw [attempts,←Nat.ceilDiv_eq_add_pred_div] at h
    simpa [Nat.mul_comm] using (ceilDiv_le_iff_le_mul live).mp h
  have c:=layer_bound w l s hl
  rw [show l+((w-1)*l-s)-1=v+(l-1) by dsimp [v];omega] at c
  have cc := c.trans (Nat.choose_le_choose (l-1) (Nat.add_le_add_right hv _))
  rw [Nat.choose_eq_descFactorial_div_factorial] at cc
  have vol := (Nat.pow_le_pow_left lowW l).trans (mass.trans (Nat.mul_le_mul gg cc))
  exact ⟨decide_eq_true ⟨by omega,by omega,vol⟩,hv⟩
end SingleFors

namespace SingleFors
def roots : ℕ := 115588921703476614983852299649642115063051904501145569411840609656140756259287548202637155143117005322098485877208957426460541614582052079690741605449755225304901303685217202930866241525921417340230648297145989263149452427089050093715373666690529938397919254874403450220577007065304272943274600067902933344349739250880706598219288141716349551607486782856537306092507582737754801713306053739583716194004137404355524467994319339924919809210478876706160564201998390469698833961271111078828636171861631324447846487966670261504576950263511004617643273235959257233400824306220076026716155490174078058639510070437032133436002332249679078345600817906859274618963873994053784643438427565812418674875708951062782912698655359186900304658728806564337569455931916718529941753525466546076009662543529777973446263328070859317262649732254020871787928408429916494087431540508988390383588709467611880867884829553593566953856201539092307552446902706791701172858796632545886490343130042015376179742528544813848961037775321481602357661958494395053642046469953065658595618246400243595963955999114113273343557335338430247987418623681428001462451411336261489736956148233196689626604317519907020985962438319146207857757245641531609268605881777337309937725694499846398422418265581309304072322550707398649845643061486643149106055037850738506414175840792157617114403531616132117235470349676576605384209969578287030133228833888275624539908164038303641619070273620467937775775290118031728395017169352040687406480066115909487567231380481002767427849277938994921581719786894433440624451947269895844434487689607979393477407837073735075102470112810824321567171394204393455624706550483667777
def boxes16 : ℕ := 593842423609831709096764152164629849732681340906955208555104153795138530303860238844246619111857079140220294578850332485277438188140075600929185425976093671076036421775
def neg16 : ℕ := 57732719852494331537929099378884227823882181673313746087452642461634168314264902680061691618335623871395080032354223203364920048751552722061137876884977735302144946287487752500066702181933658796847809028702124597051117761298253412437353120909385285889
def rows16 : ℕ := 0
def boxes20 : ℕ := 9050076682564126309714382342337654336633361944873500405735434203202351157518432735405734661386194040959517059179411191178970773383914681864302933144591
def neg20 : ℕ := 11118917394128442186017954267427621223199460275707071248135037134273117758263993691553678302869629745232764052673094295798341402689437203573115593410664023300839457586008974710835809561931419591741708593472742325502209
def rows20 : ℕ := 0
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

def heightStep (D : ℕ) (p : Pt) := if D<5 then (p.h+D-1)/D else 1
def adjust (D : ℕ) (p : Pt) : Pt := ⟨max p.h (D*heightStep D p),p.k,p.a,max p.z p.a⟩
def field (rows i j : ℕ) := rows / (128^(9*i+j)) % 128
def row (rows i D l : ℕ) (x : Pt) (W V : ℕ) :=
  D<5 ∧ D=field rows i 0 ∧ x.h=D*field rows i 1 ∧ x.k=field rows i 2 ∧
  x.a=field rows i 3 ∧ field rows i 4≤x.z ∧ x.z≤field rows i 8 ∧
  l=field rows i 5 ∧ field rows i 6≤W ∧ V≤field rows i 7

instance (r i D l : ℕ) (x : Pt) (w v : ℕ) : Decidable (row r i D l x w v) := by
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
 (List.range nr).any (fun i ↦ decide (row rows i D l p (low l) (maxD G D p.h p.k p.a l)))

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
    ∃ i<nr, row rows i D l x (low l) (maxD G D x.h x.k x.a l) := by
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
            have actual : row rows i D l c (low l) (maxD G D c.h c.k c.a l) :=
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
  (List.range nneg).all (fun i ↦ (List.range (G/(640*D))).all
    (fun j ↦ last G D (j+1) rows nr 4 (point neg i)))


private theorem useTables {G pos nr neg nn rows rn : ℕ}
    (bounds : G≤153705) (part : partition pos nr neg nn nr ⟨1,2,1,1⟩=true)
    (cost : checkCost G 1 neg nn rows rn=true)
    (d u k a z w l s : ℕ) (one : d=1) (hd : 0<d) (hu : 0<u) (hk : 2≤k) (ha : 0<a)
    (hz : a≤z) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l)
    (live : 0<Fintype.card (layer w l s)) (sg : sign d u k a z w l s≤10000000)
    (ve : verify d u k a w l s≤450) (sm : gasLow (size d (d*u) k a l) (verify d u k a w l s)<G) :
    covers pos nr ⟨d*u,k,a,z⟩ ∨ ∃ i<rn, row rows i d l ⟨d*u,k,a,z⟩ w ((w-1)*l-s) := by
  let D:=min d 5
  have dpos : 0<D := by dsimp [D];omega
  have dlow : D≤d := min_le_left _ _
  have dhigh : D≤5 := min_le_right _ _
  have smallD (h : D<5) : D=d := by dsimp [D] at *;omega
  let x : Pt := ⟨d*u,k,a,z⟩
  have in0 : dom ⟨1,2,1,1⟩ x := ⟨Nat.mul_pos hd hu,hk,ha,by dsimp [x];omega⟩
  rcases partition_ok x nr le_rfl _ in0 part with ok|⟨i,hi,ins⟩
  · exact Or.inl ok
  have B := sm
  change 40*(32+4*d+16*(nodes k a+d*u+d*l))<G at B
  have m := Nat.mul_le_mul_right l dlow
  have ll : l≤G/(640*D) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).2
    rw [show l*(640*D)=640*(D*l) by ring]
    omega
  have ll' : l≤240 := by
    have : 1*l≤d*l := Nat.mul_le_mul_right l hd
    omega
  have wmin:=minw hl ll' cap
  have hh (p : Pt) (pp : dom p x) : heightStep D p≤u := by
    by_cases lt : D<5
    · have press : p.h≤D*u := by simpa only [smallD lt,x] using pp.1
      simp only [heightStep,if_pos lt]
      apply Nat.lt_succ_iff.mp
      apply (Nat.div_lt_iff_lt_mul dpos).2
      rw [Nat.succ_mul,Nat.mul_comm u D]
      omega
    · simp only [heightStep,if_neg lt];omega
  have cl (p : Pt) (pp : dom p x) : dom (adjust D p) x := by
    exact ⟨max_le pp.1 (Nat.mul_le_mul dlow (hh p pp)),pp.2.1,pp.2.2.1,
      max_le pp.2.2.2 (pp.2.2.1.trans hz)⟩
  have ff (p : Pt) (pp : dom p x) :=
    fit dpos dlow (hh p pp) pp.1 pp.2.1 pp.2.2.1 pp.2.2.2 wmin hl hw live sg ve sm
  have cD : D=1 := by dsimp [D];omega
  have ct:=List.all_eq_true.mp (cD ▸ cost : checkCost G D neg nn rows rn=true) i (List.mem_range.mpr hi)
  have yes:=List.all_eq_true.mp ct (l-1) (List.mem_range.mpr (by omega))
  rw [show l-1+1=l by omega] at yes
  obtain ⟨j,hj,hit⟩ := last_ok x cl (fun p pp ↦ (ff p pp).1) 4 _ ins yes
  rcases hit with ⟨sd,dd,uu,kk,aa,zm,zM,ls,ww,vv⟩
  have vv' := (ff x ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩).2
  have eq := smallD sd
  rw [eq] at sd dd uu
  exact Or.inr ⟨j,hj,sd,dd,uu,kk,aa,zm,zM,ls,ww.trans wmin,vv'.trans vv⟩
private theorem part16 : partition boxes16 20 neg16 30 20 ⟨1,2,1,1⟩=true := by decide +kernel
private theorem cost16 : checkCost 119200 1 neg16 30 rows16 0=true := by decide +kernel
private theorem part20 : partition boxes20 18 neg20 26 18 ⟨1,2,1,1⟩=true := by decide +kernel
private theorem cost20 : checkCost 150560 1 neg20 26 rows20 0=true := by decide +kernel

theorem geometry (high : Bool) (u k a z w l s : ℕ) (hu : 0<u)
    (hk : 2≤k) (ha : 0<a) (hz : a≤z) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l)
    (live : 0<Fintype.card (layer w l s)) (sg : sign 1 u k a z w l s≤10000000)
    (ve : verify 1 u k a w l s≤450) (sm : size 1 u k a l<(if high then 3764 else 2980)) :
    covers (if high then boxes20 else boxes16) (if high then 18 else 20) ⟨u,k,a,z⟩ := by
  cases high <;> simp at sm ⊢
  · obtain already|⟨i,hi,_⟩:=useTables (by decide) part16 cost16 1 u k a z w l s rfl (by decide) hu hk ha hz hl hw cap live sg ve (by change 40*_ < 119200;rw [one_mul];omega)
    · simpa only [one_mul] using already
    · omega
  · obtain already|⟨i,hi,_⟩:=useTables (by decide) part20 cost20 1 u k a z w l s rfl (by decide) hu hk ha hz hl hw cap live sg ve (by change 40*_ < 150560;rw [one_mul];omega)
    · simpa only [one_mul] using already
    · omega
end SingleFors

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

private theorem spread {q packed count : ℕ}
    (endpoints : ∀ i < count, (2:ℚ)^(coord packed i 3) <
      risk q (coord packed i 0) (coord packed i 1) (coord packed i 2)*2^128)
    {h k a z : ℕ} (c : covers packed count h k a z) :
    (2:ℚ)^z < risk q h k a * 2^128 := by
  obtain ⟨i,hi,hh,hk,ha,hz⟩ := c
  exact lt_of_le_of_lt (pow_le_pow_right₀ (by norm_num) hz)
    (lt_of_lt_of_le (endpoints i hi)
      (mul_le_mul_of_nonneg_right (risk_antitone hh hk ha) (by positivity)))

private theorem at_list (t h k a z : ℕ) (rs : List ℕ) (hh : 1<2^h) (ha : 2≤2^a)
    (hr : rs.all (fun r ↦ decide (r ≤ 2^t)) = true)
    (test : 2^512*2^z < testSum (2^512) t h k a rs.toFinset * 2^128) :
    (2:ℚ)^z < risk (2^t) h k a * 2^128 := by
  apply certificate (2^512) t h k a z rs.toFinset (by positivity) hh ha _ test
  simp only [List.all_eq_true,decide_eq_true_eq] at hr
  simpa using hr

end ForsRisk

namespace ForsRisk
def gasBoxes16 : ℕ := 593842423609831709096764152164629849732681340906955208555104153795138530303860238844246619111857079140220294578850332485277438188140075600929185425976093671076036421775
private theorem endpoints16 (i : ℕ) (hi : i < 20) :
    (2:ℚ)^(coord gasBoxes16 i 3) < risk 65536 (coord gasBoxes16 i 0) (coord gasBoxes16 i 1) (coord gasBoxes16 i 2)*2^128 := by
  interval_cases i
  · apply at_list 16 15 81 4 22 [16,17,18] <;> decide +kernel
  · apply at_list 16 15 7 19 22 [5] <;> decide +kernel
  · apply at_list 16 15 26 7 22 [10,11,12,13,14,15] <;> decide +kernel
  · apply at_list 16 15 15 10 22 [6,7,8,9,10,11,12] <;> decide +kernel
  · apply at_list 16 12 13 13 22 [24,25,26] <;> decide +kernel
  · apply at_list 16 14 19 9 22 [11,12,13,14,15,16] <;> decide +kernel
  · apply at_list 16 15 9 15 22 [6] <;> decide +kernel
  · apply at_list 16 10 11 16 22 [73] <;> decide +kernel
  · apply at_list 16 14 12 12 22 [11] <;> decide +kernel
  · apply at_list 16 8 27 12 22 [270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287] <;> decide +kernel
  · apply at_list 16 13 8 18 22 [13] <;> decide +kernel
  · apply at_list 16 13 10 15 22 [14,15] <;> decide +kernel
  · apply at_list 16 14 7 20 22 [7,8,9] <;> decide +kernel
  · apply at_list 16 14 9 16 21 [7,8,9,10,11] <;> decide +kernel
  · apply at_list 16 15 10 14 21 [5,6,7,8,9,10] <;> decide +kernel
  · apply at_list 16 11 9 18 22 [38,39] <;> decide +kernel
  · apply at_list 16 13 11 14 22 [14,15,16,17] <;> decide +kernel
  · apply at_list 16 12 9 17 22 [22] <;> decide +kernel
  · apply at_list 16 13 13 12 22 [16] <;> decide +kernel
  · apply at_list 16 14 8 18 20 [7,8,9,10,11] <;> decide +kernel
def gasBoxes20 : ℕ := 9050076682564126309714382342337654336633361944873500405735434203202351157518432735405734661386194040959517059179411191178970773383914681864302933144591
private theorem endpoints20 (i : ℕ) (hi : i < 18) :
    (2:ℚ)^(coord gasBoxes20 i 3) < risk 1048576 (coord gasBoxes20 i 0) (coord gasBoxes20 i 1) (coord gasBoxes20 i 2)*2^128 := by
  interval_cases i
  · apply at_list 20 15 104 5 22 [58] <;> decide +kernel
  · apply at_list 20 15 8 20 22 [36,37,38,39,40] <;> decide +kernel
  · apply at_list 20 15 29 9 22 [50,51,52,53] <;> decide +kernel
  · apply at_list 20 14 19 12 22 [71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88] <;> decide +kernel
  · apply at_list 20 13 14 15 22 [138,139,140,141,142] <;> decide +kernel
  · apply at_list 20 12 11 18 22 [265] <;> decide +kernel
  · apply at_list 20 15 13 14 22 [36,37,38,39,40,41,42,43,44,45,46,47,48] <;> decide +kernel
  · apply at_list 20 15 10 17 21 [33,34,35,36,37,38,39,40,41,42,43,44,45,46] <;> decide +kernel
  · apply at_list 20 15 16 12 22 [44] <;> decide +kernel
  · apply at_list 20 12 12 17 22 [266] <;> decide +kernel
  · apply at_list 20 14 11 16 22 [73] <;> decide +kernel
  · apply at_list 20 14 16 13 22 [76,77,78] <;> decide +kernel
  · apply at_list 20 12 14 16 22 [265,266,267,268,269,270,271,272] <;> decide +kernel
  · apply at_list 20 12 35 11 22 [268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300] <;> decide +kernel
  · apply at_list 20 13 9 20 22 [133,134,135,136,137,138] <;> decide +kernel
  · apply at_list 20 13 11 17 22 [137] <;> decide +kernel
  · apply at_list 20 13 12 16 22 [138] <;> decide +kernel
  · apply at_list 20 14 12 15 22 [74] <;> decide +kernel

theorem gas_risk (h k a z : ℕ) :
    (covers gasBoxes16 20 h k a z → (2:ℚ)^z < risk 65536 h k a * 2^128) ∧
    (covers gasBoxes20 18 h k a z → (2:ℚ)^z < risk 1048576 h k a * 2^128) :=
  ⟨spread endpoints16,spread endpoints20⟩
end ForsRisk

namespace SingleFors
theorem lower (high : Bool) (u k a z w l s : ℕ) (hu : 0<u)
    (hk : 2≤k) (ha : 0<a) (hz : a≤z) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l)
    (live : 0<Fintype.card (PorsRadix.layer w l s)) (sg : sign 1 u k a z w l s≤10000000)
    (ve : verify 1 u k a w l s≤450)
    (safe : ForsRisk.risk (if high then 1048576 else 65536) u k a*2^128≤(2:ℚ)^z) :
    (if high then 3764 else 2980)≤size 1 u k a l := by
  by_contra! sm
  have hit:=geometry high u k a z w l s hu hk ha hz hl hw cap live sg ve sm
  have bad:=ForsRisk.gas_risk u k a z
  cases high
  · exact not_lt_of_ge safe (bad.1 hit)
  · exact not_lt_of_ge safe (bad.2 hit)
end SingleFors
end BSF

namespace BSP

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
namespace SinglePors
def lowPrice (b _v : ℕ) := 40*b
def hashLimit (_G _B : ℕ) := 450
private theorem hash_ok {G B b H : ℕ} (small : lowPrice B H<G) (hb : b≤B) (limit : H≤450) :
    H≤hashLimit G b := by
  exact limit
def start (K A : ℕ) := (K-1)*A-22
def size (D H K M l : ℕ) := 32+4*D+16*(H+K+M+D*l)
def maxD (G D H K A l : ℕ) := (hashLimit G (size D H K (start K A) l)-(1+H+K+start K A+2*D))/D
def maxM (G D H K l : ℕ) := (G-1-40*(32+4*D))/640-H-K-D*l
def fixed (D U K A l W : ℕ) := D*(2^U*(l*W+2)-1)+(3*(K*2^A)-1)
def gate (G D U H K A Z l W : ℕ) : Bool :=
  let F:=fixed D U K A l W
  let V:=maxD G D H K A l
  decide (Z≤1 ∧ 40*size D H K (start K A) l<G ∧ F+D*W≤10000000 ∧
    W^l≤((10000000-F)/D)*((V+(l-1)).descFactorial (l-1)/(l-1).factorial))
private theorem fit {G d u k a m o w l s D U H K A Z W : ℕ}
    (hd : 0<D) (lowD : D≤d) (lowU : U≤u) (lowH : H≤d*u) (lowK : K≤k)
    (lowA : A≤a) (lowZ : Z≤1) (lowW : W≤w) (hl : 0<l) (hw : 0<w)
    (live : 0<Fintype.card (layer w l s)) (sg : signer d u k a w l s o≤10000000)
    (hz : start k a≤m) (ve : verifier d u k m w l s≤450)
    (sm : lowPrice (size d (d*u) k m l) (verifier d u k m w l s)<G) :
    gate G D U H K A Z l W = true ∧ (w-1)*l-s≤maxD G D H K A l := by
  let v:=(w-1)*l-s
  let g:=attempts w l s
  let f:=fixed D U K A l W
  have ne : start K A≤m := by
    have c:=Nat.mul_le_mul (by omega : K-1≤k-1) lowA
    unfold start at *
    omega
  have sz : size D H K (start K A) l ≤ size d (d*u) k m l := by
    have dl := Nat.mul_le_mul_right l lowD
    unfold size
    omega
  have B := sm
  change 40*size d (d*u) k m l<G at B
  have hh := hash_ok sm sz ve
  have hv : v≤maxD G D H K A l := by
    apply (Nat.le_div_iff_mul_le hd).2
    change 1+k+m+d*(v+2)+d*u≤hashLimit G (size D H K (start K A) l) at hh
    rw [Nat.mul_add] at hh
    have x:=Nat.mul_le_mul_right v lowD
    rw [Nat.mul_comm v D]
    omega
  have t : D*(2^U*(l*W+2)-1)≤d*(2^u*(l*w+2)-1) := by
    apply Nat.mul_le_mul lowD
    have raw := Nat.mul_le_mul (Nat.pow_le_pow_right (show 0<2 by decide) lowU)
      (Nat.add_le_add_right (Nat.mul_le_mul_left l lowW) 2)
    omega
  have pp:=Nat.mul_le_mul lowK (Nat.pow_le_pow_right (by decide : 0<2) lowA)
  have fg : f+D*g≤10000000 := by
    change d*(2^u*(l*w+2)-1+g)+(3*(k*2^a)-1)+2*o≤10000000 at sg
    rw [Nat.mul_add] at sg
    have mul:=Nat.mul_le_mul_right g lowD
    dsimp [f,fixed]
    omega

  have wl := lowW.trans (radix_le_attempts w l s hw hl live)
  have floor : D*W ≤ D*g := Nat.mul_le_mul_left D wl
  have gg : g≤(10000000-f)/D := by
    apply (Nat.le_div_iff_mul_le hd).2
    rw [Nat.mul_comm g D];omega
  have mass : w^l≤g*Fintype.card (layer w l s) := by
    have h : attempts w l s≤g := le_rfl
    rw [attempts,←Nat.ceilDiv_eq_add_pred_div] at h
    simpa [Nat.mul_comm] using (ceilDiv_le_iff_le_mul live).mp h
  have c:=layer_bound w l s hl
  rw [show l+((w-1)*l-s)-1=v+(l-1) by dsimp [v];omega] at c
  have cc := c.trans (Nat.choose_le_choose (l-1) (Nat.add_le_add_right hv _))
  rw [Nat.choose_eq_descFactorial_div_factorial] at cc
  have vol := (Nat.pow_le_pow_left lowW l).trans (mass.trans (Nat.mul_le_mul gg cc))
  exact ⟨decide_eq_true ⟨lowZ,by omega,by omega,vol⟩,hv⟩
end SinglePors

namespace SinglePors
def roots : ℕ := 115588921703476614983852299649642115063051904501145569411840609656140756259287548202637155143117005322098485877208957426460541614582052079690741605449755225304901303685217202930866241525921417340230648297145989263149452427089050093715373666690529938397919254874403450220577007065304272943274600067902933344349739250880706598219288141716349551607486782856537306092507582737754801713306053739583716194004137404355524467994319339924919809210478876706160564201998390469698833961271111078828636171861631324447846487966670261504576950263511004617643273235959257233400824306220076026716155490174078058639510070437032133436002332249679078345600817906859274618963873994053784643438427565812418674875708951062782912698655359186900304658728806564337569455931916718529941753525466546076009662543529777973446263328070859317262649732254020871787928408429916494087431540508988390383588709467611880867884829553593566953856201539092307552446902706791701172858796632545886490343130042015376179742528544813848961037775321481602357661958494395053642046469953065658595618246400243595963955999114113273343557335338430247987418623681428001462451411336261489736956148233196689626604317519907020985962438319146207857757245641531609268605881777337309937725694499846398422418265581309304072322550707398649845643061486643149106055037850738506414175840792157617114403531616132117235470349676576605384209969578287030133228833888275624539908164038303641619070273620467937775775290118031728395017169352040687406480066115909487567231380481002767427849277938994921581719786894433440624451947269895844434487689607979393477407837073735075102470112810824321567171394204393455624706550483667777
def boxes16 : ℕ := 3379432564482755360998371303611909945558127149558536834481817257796748240821115772781694139597518462983686473950719524404883900767823209608868958569792087480096421658823954748857706241568321065352909943463389400730293231512975
def neg16 : ℕ := 299747267888738017525644566918405253746656124480408758699428147605226038553532931811226252188228423648633678322305494719481332821532045361135699264395005995530319811724011194550352286675559821416355028693414193732382287619892124260543665528537943925641476426375816723008981458640453761
def rows16 : ℕ := 134705734829119731014414153338306956124459790494045463502115037990023963446991031713224110810987571036506337148636864141393228682240371920507213134611748723596011501872985228699050756284539639056824191567749589044672994345557554018328406982340683574480499205914476360848745979394543012125661712683938947668042339484292365767706902143884826524899139997215482736023553
def boxes20 : ℕ := 124498934233601129445849261797500798458704367392985609814323784836356977913532785969511962211748640654890760302892780630586512752825957724740066744311228774799
def neg20 : ℕ := 11118244097054097212052283452391843467153729147962106661370426864489121452732068209827947422924876179746844238232224819438509706342909518362590367517761885666995675845773013265713353267023901396186569900706705275109505
def rows20 : ℕ := 52062247479461926898598619322073959260215180616453412357419894865384838019835559304919426075706635654401074715848378150339334226873905813434200105723612198497793649291712511220635672751428866842138777553914236917687907081119883674368289850550507700443452458838154976485705716527781999170056534688972314094107487909334418769469129918786039143501785754040503662492844073259688477118759200181341378930962718219884373163513168976966837300873195166739508578848172994067904360890870265351364830850193578066474632394253430868267578472262473751746212022178247245951919730194243432621368847526677785291374711272441551474669265716975298051206973496798985057625593031967031140452909263778866778782216188148172347901053866738463357082775364563240742472171340274620108869134123370005440749304219970865944513590762854395657671611117786452740815457099508378451794385043439059325415659047584171853263577688654367430657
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

def heightStep (D : ℕ) (p : Pt) := if D<5 then (p.h+D-1)/D else 1
def adjust (D : ℕ) (p : Pt) : Pt := ⟨max p.h (D*heightStep D p),p.k,p.a,p.z⟩
def field (rows i j : ℕ) := rows / (512^(9*i+j)) % 512
def row (G rows i D l : ℕ) (x : Pt) (W V : ℕ) :=
  D<5 ∧ D=field rows i 0 ∧ x.h=D*field rows i 1 ∧ x.k=field rows i 2 ∧
  x.a=field rows i 3 ∧ l=field rows i 4 ∧ field rows i 5≤W ∧ V≤field rows i 6 ∧
  field rows i 7=start x.k x.a ∧ field rows i 8=maxM G D x.h x.k l
instance (G r i D l : ℕ) (x : Pt) (w v : ℕ) : Decidable (row G r i D l x w v) := by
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
 (List.range nr).any (fun i ↦ decide (row G rows i D l p (low l) (maxD G D p.h p.k p.a l)))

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
    ∃ i<nr, row G rows i D l x (low l) (maxD G D x.h x.k x.a l) := by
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
            have actual : row G rows i D l c (low l) (maxD G D c.h c.k c.a l) :=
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
  (List.range nneg).all (fun i ↦ (List.range (G/(640*D))).all
    (fun j ↦ last G D (j+1) rows nr 4 (point neg i)))


def covered (r i d u k a m w l s : ℕ) := d=field r i 0 ∧ u=field r i 1 ∧ k=field r i 2 ∧ a=field r i 3 ∧ l=field r i 4 ∧ field r i 5≤w ∧ (w-1)*l-s≤field r i 6 ∧ field r i 7≤m ∧ m≤field r i 8

private theorem useTables {G pos nr neg nn rows rn : ℕ}
    (bounds : G≤153705) (part : partition pos nr neg nn nr ⟨1,1,1,1⟩=true)
    (cost : checkCost G 1 neg nn rows rn=true)
    (d u k a m o w l s : ℕ) (one : d=1) (hd : 0<d) (hu : 0<u) (hk : 0<k) (ha : 0<a)
    (hz : start k a≤m) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l)
    (live : 0<Fintype.card (layer w l s)) (sg : signer d u k a w l s o≤10000000)
    (ve : verifier d u k m w l s≤450) (sm : lowPrice (size d (d*u) k m l) (verifier d u k m w l s)<G) :
    covers pos nr ⟨d*u,k,a,1⟩ ∨ ∃ i<rn, covered rows i d u k a m w l s := by
  let D:=min d 5
  have dpos : 0<D := by dsimp [D];omega
  have dlow : D≤d := min_le_left _ _
  have dhigh : D≤5 := min_le_right _ _
  have smallD (h : D<5) : D=d := by dsimp [D] at *;omega
  let x : Pt := ⟨d*u,k,a,1⟩
  have in0 : dom ⟨1,1,1,1⟩ x := ⟨Nat.mul_pos hd hu,hk,ha,le_rfl⟩
  rcases partition_ok x nr le_rfl _ in0 part with ok|⟨i,hi,ins⟩
  · exact Or.inl ok
  have B := sm
  change 40*(32+4*d+16*(d*u+k+m+d*l))<G at B
  have dl := Nat.mul_le_mul_right l dlow
  have ll : l≤G/(640*D) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).2
    rw [show l*(640*D)=640*(D*l) by ring]
    omega
  have ll' : l≤240 := by
    have : 1*l≤d*l := Nat.mul_le_mul_right l hd
    omega
  have wmin:=minw hl ll' cap
  have hh (p : Pt) (pp : dom p x) : heightStep D p≤u := by
    by_cases lt : D<5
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
    fit dpos dlow (hh p pp) pp.1 pp.2.1 pp.2.2.1 pp.2.2.2 wmin hl hw live sg hz ve sm
  have cD : D=1 := by dsimp [D];omega
  have ct:=List.all_eq_true.mp (cD ▸ cost : checkCost G D neg nn rows rn=true) i (List.mem_range.mpr hi)
  have yes:=List.all_eq_true.mp ct (l-1) (List.mem_range.mpr (by omega))
  rw [show l-1+1=l by omega] at yes
  obtain ⟨j,hj,hit⟩ := last_ok x cl (fun p pp ↦ (ff p pp).1) 4 _ ins yes
  rcases hit with ⟨sd,dd,uu,kk,aa,ls,ww,vv,zl,zh⟩
  have vv' := (ff x ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩).2
  have eq:=smallD sd
  rw [eq] at dd uu zh
  have ueq : u=field rows j 1 := Nat.eq_of_mul_eq_mul_left hd uu
  have mb : m≤maxM G d (d*u) k l := by unfold maxM;omega
  exact Or.inr ⟨j,hj,dd,ueq,kk,aa,ls,ww.trans wmin,vv'.trans vv,zl.trans_le hz,mb.trans_eq zh.symm⟩
private theorem part16 : partition boxes16 27 neg16 34 27 ⟨1,1,1,1⟩=true := by decide +kernel
private theorem cost16 : checkCost 119200 1 neg16 34 rows16 15=true := by decide +kernel
private theorem part20 : partition boxes20 19 neg20 26 19 ⟨1,1,1,1⟩=true := by decide +kernel
private theorem cost20 : checkCost 150560 1 neg20 26 rows20 37=true := by decide +kernel

theorem geometry (high : Bool) (u k a m o w l s : ℕ) (hu : 0<u)
    (hk : 0<k) (ha : 0<a) (hz : start k a≤m) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l)
    (live : 0<Fintype.card (layer w l s)) (sg : signer 1 u k a w l s o≤10000000)
    (ve : verifier 1 u k m w l s≤450) (sm : bytes 1 u k m l<(if high then 3764 else 2980)) :
    covers (if high then boxes20 else boxes16) (if high then 19 else 27) ⟨u,k,a,1⟩ ∨
    ∃ i<(if high then 37 else 15), covered (if high then rows20 else rows16) i 1 u k a m w l s := by
  have eq : size 1 (1*u) k m l=bytes 1 u k m l := by unfold size bytes;ring
  cases high <;> simp at sm ⊢
  · have res:=useTables (by decide) part16 cost16 1 u k a m o w l s rfl (by decide) hu hk ha hz hl hw cap live sg ve (by change 40*_ < 119200;rw [eq];omega)
    simpa only [one_mul] using res
  · have res:=useTables (by decide) part20 cost20 1 u k a m o w l s rfl (by decide) hu hk ha hz hl hw cap live sg ve (by change 40*_ < 150560;rw [eq];omega)
    simpa only [one_mul] using res
end SinglePors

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
    (by unfold scale;positivity) hH (Nat.div_mul_le_self ..) (by simpa [exp_bits] using hm)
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
namespace SingleRisk

def coord (packed i j : ℕ) := packed/(128^(4*i+j))%128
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

def boxes16 : ℕ := 3379432564482755360998371303611909945558127149558536834481817257796748240821115772781694139597518462983686473950719524404883900767823209608868958569792087480096421658823954748857706241568321065352909943463389400730293231512975
private def cs16 : ℕ := 326239768998854263533889014644733875430164494832820700049

private theorem checked16 : (List.range 27).all (test 16 boxes16 cs16)=true := by
  decide +kernel

theorem box16 (i : ℕ) (hi : i<27) :
    1/(2:ℚ)^128<PorsOrder.expectation 16 (coord boxes16 i 0) (coord boxes16 i 1) (coord boxes16 i 2) := by
  by_cases zero : cut cs16 i=0
  · have dense : ∀ j : Fin 27, cut cs16 j=0 → j.val=4 ∨ j.val=10 ∨ j.val=11 ∨ j.val=12 := by decide +kernel
    rcases dense ⟨i,hi⟩ zero with eq | eq | eq | eq
    · have fixed : i=4 := eq
      subst i
      apply PorsCut.at_tail 16 2 19 17 8192
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=10 := eq
      subst i
      apply PorsCut.at_tail 16 6 12 17 512
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=11 := eq
      subst i
      apply PorsCut.at_tail 16 13 1 21 4
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=12 := eq
      subst i
      apply PorsCut.at_tail 16 12 18 9 8
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
  · exact sparse hi zero checked16

def boxes20 : ℕ := 124498934233601129445849261797500798458704367392985609814323784836356977913532785969511962211748640654890760302892780630586512752825957724740066744311228774799
private def cs20 : ℕ := 4714771701049096601193767031979542320928

private theorem checked20 : (List.range 19).all (test 20 boxes20 cs20)=true := by
  decide +kernel

theorem box20 (i : ℕ) (hi : i<19) :
    1/(2:ℚ)^128<PorsOrder.expectation 20 (coord boxes20 i 0) (coord boxes20 i 1) (coord boxes20 i 2) := by
  by_cases zero : cut cs20 i=0
  · have dense : ∀ j : Fin 19, cut cs20 j=0 → j.val=2 ∨ j.val=3 ∨ j.val=7 ∨ j.val=9 ∨ j.val=10 ∨ j.val=11 ∨ j.val=12 ∨ j.val=13 ∨ j.val=14 ∨ j.val=15 ∨ j.val=16 := by decide +kernel
    rcases dense ⟨i,hi⟩ zero with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
    · have fixed : i=2 := eq
      subst i
      apply PorsCut.at_tail 20 15 7 21 16
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=3 := eq
      subst i
      apply PorsCut.at_tail 20 8 20 16 2048
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=7 := eq
      subst i
      apply PorsCut.at_tail 20 13 29 10 64
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=9 := eq
      subst i
      apply PorsCut.at_tail 20 10 12 18 512
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=10 := eq
      subst i
      apply PorsCut.at_tail 20 11 13 17 256
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=11 := eq
      subst i
      apply PorsCut.at_tail 20 12 11 18 128
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=12 := eq
      subst i
      apply PorsCut.at_tail 20 12 12 17 128
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=13 := eq
      subst i
      apply PorsCut.at_tail 20 12 13 16 128
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=14 := eq
      subst i
      apply PorsCut.at_tail 20 12 14 15 128
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=15 := eq
      subst i
      apply PorsCut.at_tail 20 13 10 18 64
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=16 := eq
      subst i
      apply PorsCut.at_tail 20 15 10 16 16
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
  · exact sparse hi zero checked20


/-- Every coordinatewise dominated nonempty PORS parameter triple violates
    the exact clipped occupancy risk, at the original signing-query budget. -/
theorem rejects (p boxes n i h k a : ℕ)
    (mode : (p=16 ∧ boxes=boxes16 ∧ n=27) ∨ (p=20 ∧ boxes=boxes20 ∧ n=19))
    (index : i<n) (hk : 0<k)
    (hh : h≤coord boxes i 0) (kk : k≤coord boxes i 1) (aa : a≤coord boxes i 2) :
    1/(2:ℚ)^128 < PorsOrder.expectation p h k a := by
  have transfer := PorsOrder.risk_antitone p _ _ _ _ _ _ hk hh kk aa
  rcases mode with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact (box16 i index).trans_le transfer
  · exact (box20 i index).trans_le transfer

end SingleRisk

open PorsRadix
namespace SinglePors
theorem residual (high : Bool) (u k a m o w l s : ℕ) (hu : 0<u)
    (hk : 0<k) (ha : 0<a) (hz : start k a≤m) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l)
    (live : 0<Fintype.card (layer w l s)) (sg : signer 1 u k a w l s o≤10000000)
    (ve : verifier 1 u k m w l s≤450) (safe : PorsOrder.expectation (if high then 20 else 16) u k a≤1/(2:ℚ)^128)
    (sm : bytes 1 u k m l<(if high then 3764 else 2980)) :
    ∃ i<(if high then 37 else 15), covered (if high then rows20 else rows16) i 1 u k a m w l s := by
  rcases geometry high u k a m o w l s hu hk ha hz hl hw cap live sg ve sm with ⟨i,hi,hh,kk,aa,_⟩|ok
  · exfalso
    apply not_lt_of_ge safe
    apply SingleRisk.rejects (if high then 20 else 16) (if high then boxes20 else boxes16)
      (if high then 19 else 27) i u k a _ hi hk hh kk aa
    cases high <;> decide +kernel
  · exact ok
end SinglePors

open PorsRadix
namespace SinglePors
private theorem insecure20a : 1/(2:ℚ)^128<PorsOrder.expectation 20 12 13 17 :=
  PorsCut.exact_bad 20 12 13 17 218 (by decide +kernel)
private theorem insecure20b : 1/(2:ℚ)^128<PorsOrder.expectation 20 13 12 17 :=
  PorsCut.exact_bad 20 13 12 17 110 (by decide +kernel)
private theorem insecure20c : 1/(2:ℚ)^128<PorsOrder.expectation 20 13 13 16 :=
  PorsCut.exact_bad 20 13 13 16 104 (by decide +kernel)
private theorem insecure20d : 1/(2:ℚ)^128<PorsOrder.expectation 20 13 14 15 :=
  PorsCut.exact_bad 20 13 14 15 97 (by decide +kernel)
private def oneOfFour (h k a : ℕ) : Prop :=
  (h=12 ∧ k=13 ∧ a=17) ∨ (h=13 ∧ k=12 ∧ a=17) ∨ (h=13 ∧ k=13 ∧ a=16) ∨ (h=13 ∧ k=14 ∧ a=15)
private instance (h k a : ℕ) : Decidable (oneOfFour h k a) := by unfold oneOfFour;infer_instance
private theorem allFour : (List.range 37).all (fun i ↦ decide (oneOfFour (field rows20 i 1)
  (field rows20 i 2) (field rows20 i 3))) = true := by decide +kernel
theorem lower20 (u k a m o w l s : ℕ) (hu : 0<u) (hk : 0<k) (ha : 0<a) (hz : start k a≤m)
    (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l) (live : 0<Fintype.card (layer w l s))
    (sg : signer 1 u k a w l s o≤10000000) (ve : verifier 1 u k m w l s≤450)
    (safe : PorsOrder.expectation 20 u k a≤1/(2:ℚ)^128) : 3764≤bytes 1 u k m l := by
  by_contra! small
  obtain ⟨i,hi,_,hh,kk,aa,_⟩ := residual true u k a m o w l s hu hk ha hz hl hw cap live sg ve safe small
  have in4 : oneOfFour u k a := by
    rw [hh,kk,aa]
    exact of_decide_eq_true (List.all_eq_true.mp allFour i (List.mem_range.mpr hi))
  rcases in4 with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact not_lt_of_ge safe insecure20a
  · exact not_lt_of_ge safe insecure20b
  · exact not_lt_of_ge safe insecure20c
  · exact not_lt_of_ge safe insecure20d
end SinglePors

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
end PorsCdf
open PorsOctopus PorsCdf PorsCapacity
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
end PorsModel
open PorsOctopus PorsCdf PorsCapacity PorsBaseAux PorsModel
namespace SingleCdf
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
private def window_g9_17 : ℕ := 0xc93637200000000000000000000000000000000000000000ec3038800000000000000000000000000000000000000001137ceba000000000000000000000000000000000000000013f60d44000000000000000000000000000000000000000017008d3400000000000000000000000000000000000000001a5aa2f200000000000000000000000000000000000000001e059e0c0000000000000000000000000000
private theorem raw_g9_17 :
    let b : ℕ := 2^191
    let x := b^190
    let z := pack b x (x^(9+1)) g9_17 / x^9
    (z % b^(114+1) % (b-1), z / b^(114+1) % b^(121-114)) =
      (3364940236800263238778741881208277261484032,window_g9_17) := by
  dsimp only
  simp only [g9_17,pack,pack_full]
  decide +kernel
private theorem counts_g9_17 (m : ℕ) (lower : 114≤m) (upper : m≤121) :
    count (tree 9 17) 9 m = (3364940236800263238778741881208277261484032 + window_g9_17 % (2^191)^(m-114)) % (2^191-1) := by
  have shape : tree 9 17 = g9_17 := rfl
  rw [shape,←correct g9_17 9 m 190 (2^191) (by simp [g9_17,height,full_height])
    (by omega) (by simp [g9_17,leaves,full_leaves]),readCount,
    project _ _ 114 121 m (by decide) lower upper]
  have vals := Prod.mk.inj raw_g9_17
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^191)^(m-114)) % (2^191-1)) vals.1 vals.2
theorem cost_9_17_114 : cost (tree 9 17) 9 17 114 = 3622583 :=
  evaluated 9 17 114 3364940236800263238778741881208277261484032 3622583
    ((counts_g9_17 114 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)
theorem cost_9_17_115 : cost (tree 9 17) 9 17 115 = 2038349 :=
  evaluated 9 17 115 5980220306918571649620626083202896211607552 2038349
    ((counts_g9_17 115 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)
theorem cost_9_17_116 : cost (tree 9 17) 9 17 116 = 1153053 :=
  evaluated 9 17 116 10571743184358187242267869328920067094740992 1153053
    ((counts_g9_17 116 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)
theorem cost_9_17_117 : cost (tree 9 17) 9 17 117 = 655829 :=
  evaluated 9 17 117 18586824254667499201553732564678306603073536 655829
    ((counts_g9_17 117 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)
theorem cost_9_17_118 : cost (tree 9 17) 9 17 118 = 375097 :=
  evaluated 9 17 118 32497708478716516262133498433013263338962944 375097
    ((counts_g9_17 118 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)
theorem cost_9_17_119 : cost (tree 9 17) 9 17 119 = 215764 :=
  evaluated 9 17 119 56496095322795287280227082207069863239876608 215764
    ((counts_g9_17 119 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)
theorem cost_9_17_121 : cost (tree 9 17) 9 17 121 = 72663 :=
  evaluated 9 17 121 167757983567737289071363364269474855298138112 72663
    ((counts_g9_17 121 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)
private def g10_16 : Shape := (Shape.fork (Shape.fork (full 18) (full 17)) (full 18))
private def window_g10_16 : ℕ := 0x20be6cc40000000000000000000000000000000000000000000133e917480000000000000000000000000000000000000000000b3d931f0000000000000000000000000000000
private theorem raw_g10_16 :
    let b : ℕ := 2^204
    let x := b^201
    let z := pack b x (x^(10+1)) g10_16 / x^10
    (z % b^(122+1) % (b-1), z / b^(122+1) % b^(125-122)) =
      (5453124361475206400421020086208498295556210688,window_g10_16) := by
  dsimp only
  simp only [g10_16,pack,pack_full]
  decide +kernel
private theorem counts_g10_16 (m : ℕ) (lower : 122≤m) (upper : m≤125) :
    count (tree 10 16) 10 m = (5453124361475206400421020086208498295556210688 + window_g10_16 % (2^204)^(m-122)) % (2^204-1) := by
  have shape : tree 10 16 = g10_16 := rfl
  rw [shape,←correct g10_16 10 m 201 (2^204) (by simp [g10_16,height,full_height])
    (by omega) (by simp [g10_16,leaves,full_leaves]),readCount,
    project _ _ 122 125 m (by decide) lower upper]
  have vals := Prod.mk.inj raw_g10_16
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^204)^(m-122)) % (2^204-1)) vals.1 vals.2
theorem cost_10_16_122 : cost (tree 10 16) 10 16 122 = 738518 :=
  evaluated 10 16 122 5453124361475206400421020086208498295556210688 738518
    ((counts_g10_16 122 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)
theorem cost_10_16_123 : cost (tree 10 16) 10 16 123 = 425537 :=
  evaluated 10 16 123 9463878110910078030642750245474063216734568448 425537
    ((counts_g10_16 123 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)
theorem cost_10_16_125 : cost (tree 10 16) 10 16 125 = 143759 :=
  evaluated 10 16 125 28013907038949198712094548178195523098776633344 143759
    ((counts_g10_16 125 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)
private def g10_17 : Shape := (Shape.fork (Shape.fork (full 19) (full 18)) (full 19))
private def window_g10_17 : ℕ := 0xbdfef6140000000000000000000000000000000000000000000001bbd9c54000000000000000000000000000000000
private theorem raw_g10_17 :
    let b : ℕ := 2^214
    let x := b^211
    let z := pack b x (x^(10+1)) g10_17 / x^10
    (z % b^(131+1) % (b-1), z / b^(131+1) % b^(133-131)) =
      (3452104433883850980224771290747296360094175723520,window_g10_17) := by
  dsimp only
  simp only [g10_17,pack,pack_full]
  decide +kernel
private theorem counts_g10_17 (m : ℕ) (lower : 131≤m) (upper : m≤133) :
    count (tree 10 17) 10 m = (3452104433883850980224771290747296360094175723520 + window_g10_17 % (2^214)^(m-131)) % (2^214-1) := by
  have shape : tree 10 17 = g10_17 := rfl
  rw [shape,←correct g10_17 10 m 211 (2^214) (by simp [g10_17,height,full_height])
    (by omega) (by simp [g10_17,leaves,full_leaves]),readCount,
    project _ _ 131 133 m (by decide) lower upper]
  have vals := Prod.mk.inj raw_g10_17
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^214)^(m-131)) % (2^214-1)) vals.1 vals.2
theorem cost_10_17_131 : cost (tree 10 17) 10 17 131 = 1194641 :=
  evaluated 10 17 131 3452104433883850980224771290747296360094175723520 1194641
    ((counts_g10_17 131 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)
theorem cost_10_17_132 : cost (tree 10 17) 10 17 132 = 688941 :=
  evaluated 10 17 132 5986043789965293074390418326041143310778806173696 688941
    ((counts_g10_17 132 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)
theorem cost_10_17_133 : cost (tree 10 17) 10 17 133 = 399430 :=
  evaluated 10 17 133 10324784115541769073580252742408506425171303596032 399430
    ((counts_g10_17 133 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)
def known (k a j L : ℕ) : Bool :=
  ([(9,17,114,3622583),
    (9,17,115,2038349),
    (9,17,116,1153053),
    (9,17,117,655829),
    (9,17,118,375097),
    (9,17,119,215764),
    (9,17,121,72663),
    (10,16,122,738518),
    (10,16,123,425537),
    (10,16,125,143759),
    (10,17,131,1194641),
    (10,17,132,688941),
    (10,17,133,399430)] :
    List (ℕ×ℕ×ℕ×ℕ)).contains (k,a,j,L)
theorem work_lower (k a j L m : ℕ) (entry : known k a j L=true)
    (le : m≤j) (live : 0<count (tree k a) k m) :
    L ≤ cost (tree k a) k a m := by
  apply le_trans _ (earlier le live)
  simp only [known,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq] at entry
  rcases entry with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact (cost_9_17_114).ge
  · exact (cost_9_17_115).ge
  · exact (cost_9_17_116).ge
  · exact (cost_9_17_117).ge
  · exact (cost_9_17_118).ge
  · exact (cost_9_17_119).ge
  · exact (cost_9_17_121).ge
  · exact (cost_10_16_122).ge
  · exact (cost_10_16_123).ge
  · exact (cost_10_16_125).ge
  · exact (cost_10_17_131).ge
  · exact (cost_10_17_132).ge
  · exact (cost_10_17_133).ge
end SingleCdf

open PorsRadix PorsCdf PorsOctopus
namespace PorsBaseAux
def th (l : ℕ) := 30+6*((28+16*l+31)/32)
def gas (d u w l s : ℕ) :=
  42*(d*(2^u*(l*w+2)-1+attempts w l s))+(th l-42)*(d*2^u)
end PorsBaseAux
open PorsBaseAux
namespace PorsModel
def accepts (T : Shape) (d u k a w l s m : ℕ) :=
  0<count T k m ∧
  100*(gas d u w l s+42*(3*(k*2^a)-1)+96*cost T k a m) <
    111*(gas d u w l s+42*(k-1)*(3*2^a-1)+th (k-1)+96*2^a)

def choice (T : Shape) (d u k a w l s m : ℕ) :=
  let b := (k-1)*a-22
  b≤m ∧ m≤b+19 ∧ 0<count T k b ∧
    (accepts T d u k a w l s m ∨ m=b+19) ∧
    ∀ j, b≤j → j<m → ¬accepts T d u k a w l s j

end PorsModel

namespace PorsWords

/-- Enumerates sums of length-l words of radix w, with multiplicities. -/
def sums (w : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | l+1 => (List.range w).flatMap fun d ↦ (sums w l).map (d+·)

def target (w l s : ℕ) := (bucket s 1 (sums w l)).length

private theorem len (w l : ℕ) : (sums w l).length=w^l := by
  induction l with
  | zero => simp [sums]
  | succ l ih =>
    rw [sums,List.length_flatMap]
    simp [ih,pow_succ,Nat.mul_comm]

private theorem shift (B d : ℕ) (xs : List ℕ) :
    value B (xs.map (d+·))=B^d*value B xs := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    simp only [value,List.map_cons,List.sum_cons] at *
    rw [ih,pow_add,Nat.mul_add]

private theorem concat_value (B : ℕ) (xs ds : List ℕ) :
    value B (ds.flatMap fun d ↦ xs.map (d+·))=value B ds*value B xs := by
  induction ds with
  | nil => simp [value]
  | cons d ds ih =>
    rw [List.flatMap_cons]
    have add (a b : List ℕ) : value B (a++b) = value B a+value B b := by simp [value]
    rw [add,shift,ih]
    simp [value,Nat.add_mul]

private theorem evaluated (B w l : ℕ) : value B (sums w l)=(value B (List.range w))^l := by
  induction l with
  | zero => simp [sums,value]
  | succ l ih => rw [sums,concat_value,ih,pow_succ,Nat.mul_comm]

theorem coeff (B w l s : ℕ) (hs : w^l<B-1) (hb : 1<B) :
    target w l s = ((value B (List.range w))^l / B^s % B) % (B-1) := by
  have less (L U : ℕ) : (bucket L U (sums w l)).length ≤ w^l := by
    rw [← len]
    exact List.length_filter_le ..
  have eq := decode (B:=B) (L:=s) (U:=1) (cut:=0) hb (sums w l)
    (dvd_zero _) (by have := less 0 s;omega) ((less s 1).trans_lt hs)
  simpa [target,evaluated] using eq.symm


end PorsWords
namespace PorsWords
open Finset

private theorem mapped_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]

private theorem flatten_sum (L : List ℕ) (g : ℕ → List ℕ) :
    (L.flatMap g).sum = (L.map (fun x ↦ (g x).sum)).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem word_sum (w l : ℕ) (f : ℕ → ℕ) :
    (∑ x : Fin l → Fin w, f (∑ i, (x i).val)) = ((sums w l).map f).sum := by
  induction l generalizing f with
  | zero => simp [sums]
  | succ l ih =>
    let e := Fin.consEquiv (fun _ : Fin (l+1) ↦ Fin w)
    rw [← e.sum_comp (fun x ↦ f (∑ i, (x i).val)), Fintype.sum_prod_type]
    simp only [e, Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [sums, List.map_flatMap, flatten_sum, mapped_range, Finset.sum_range]
    apply Finset.sum_congr rfl
    intro d _
    simpa only [List.map_map, Function.comp_def] using ih (fun s ↦ f (d.val+s))

private theorem count_indicator (xs : List ℕ) (s : ℕ) :
    (xs.map (fun x ↦ if x=s then 1 else 0)).sum =
      (PorsDecode.bucket s 1 xs).length := by
  unfold PorsDecode.bucket
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x=s
    · subst x; simp [ih,Nat.add_comm]
    · by_cases h1 : s≤x
      · have h2 : ¬x≤s := by omega
        simp [h,h1,h2,ih]
      · simp [h,h1,ih]

theorem actual_card (w l s : ℕ) :
    Fintype.card {x : Fin l → Fin w // ∑ i, (x i).val = s} = target w l s := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter]
  exact (word_sum w l (fun v ↦ if v=s then 1 else 0)).trans (count_indicator _ s)


end PorsWords

open PorsRadix
namespace HeadTerminal

structure Row where
  d : ℕ
  u : ℕ
  k : ℕ
  a : ℕ
  l : ℕ
  w : ℕ
  v : ℕ
  lo : ℕ
  hi : ℕ

def f (r : Row) := 3*(r.k*2^r.a)-1
def th (n : ℕ) := 30+6*((28+16*n+31)/32)
def adjustment (r : Row) := (th r.l-42)*(r.d*2^r.u)
def reference (r : Row) := 42*(r.k-1)*(3*2^r.a-1)+th (r.k-1)+96*2^r.a
def treeWork (r : Row) (w : ℕ) := r.d*(2^r.u*(r.l*w+2)-1)
def hyper (r : Row) (w s : ℕ) := treeWork r w+r.d*attempts w r.l s
def badRatio (r : Row) (m L h : ℕ) : Prop :=
  m≠(r.k-1)*r.a-22+19 ∧ 111*reference r+11*(42*h+adjustment r)≤100*(42*f r+96*L)
instance (r : Row) (m L h : ℕ) : Decidable (badRatio r m L h) := by unfold badRatio; infer_instance
def invalid (r : Row) (m L h : ℕ) : Bool :=
  decide (10000000<h+f r+2*L ∨ badRatio r m L h)

def size (r : Row) (m : ℕ) := 32+16*(r.k+m)+r.d*((r.l+r.u)*16+4)
def raw (r : Row) (m v : ℕ) := 1+r.k+m+r.d*(v+2)+r.d*r.u
def price (b v : ℕ) := max (40*b) (16*b+(36117580+194204*v+499)/1000)
def capV (G : ℕ) (r : Row) (m : ℕ) :=
  min r.v ((min 450 (((G-16*size r m)*1000-36117580-500)/194204)-raw r m 0)/r.d)
def base := 2^160
def wordPoly (r : Row) := PorsDecode.value base (List.range r.w)^r.l
def ceil (n c : ℕ) := (n+c-1)/c
def capH (r : Row) (L : ℕ) := 10000000-f r-2*L
def capA (r : Row) (L : ℕ) := (capH r L-treeWork r r.w)/r.d

def digitTest (r : Row) (m L c : ℕ) : Bool :=
  decide (c=0) || invalid r m L (treeWork r r.w+r.d*ceil (r.w^r.l) c)

def digits (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0,_ => true
  | n+1,x => test ((x%base)%(base-1)) && digits test n (x/base)

private theorem atDigit {test : ℕ → Bool} {n x j : ℕ} (ok : digits test n x=true) (idx : j<n) :
    test (((x/base^j)%base)%(base-1))=true := by
  induction n generalizing x j with
  | zero => omega
  | succ n ih =>
    simp only [digits,Bool.and_eq_true] at ok
    cases j with
    | zero => simpa using ok.1
    | succ j =>
      have bound := ih ok.2 (by omega : j<n)
      simpa only [Nat.div_div_eq_div_mul,pow_succ',Nat.mul_comm (base^j) base] using bound

def test (G : ℕ) (r : Row) (m L : ℕ) : Bool :=
  let V := capV G r m
  let start := (r.w-1)*r.l-V
  decide (capH r L<treeWork r r.w ∨ badRatio r m L (capH r L)) ||
    (decide (0<r.d ∧ 0<r.l ∧ r.w^r.l<base-1 ∧
       (r.v≤V ∨ G≤price (size r m) (raw r m (V+1)) ∨ 450<raw r m (V+1)) ∧
       capA r L*((r.l+V-1).descFactorial (r.l-1)/(r.l-1).factorial)<(r.w+1)^r.l) &&
     (decide (capA r L*((r.l+V-1).descFactorial (r.l-1)/(r.l-1).factorial)<r.w^r.l) ||
       digits (digitTest r m L) (V+1) (wordPoly r/base^start)))

private theorem mPrice {b v v' : ℕ} (le : v≤v') : price b v≤price b v' := by
  unfold price
  omega

theorem sound {G : ℕ} {r : Row} {m L w s : ℕ} (ok : test G r m L=true)
    (hw : r.w≤w) (live : 0<Fintype.card (layer w r.l s))
    (hv : (w-1)*r.l-s≤r.v) (budget : hyper r w s+f r+2*L≤10000000)
    (choose : ¬badRatio r m L (hyper r w s)) (ve : raw r m ((w-1)*r.l-s)≤450)
    (cheap : price (size r m) (raw r m ((w-1)*r.l-s))<G) : False := by
  let v := (w-1)*r.l-s
  let V := capV G r m
  have ht : treeWork r r.w≤treeWork r w := by
    apply Nat.mul_le_mul_left
    apply Nat.sub_le_sub_right
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left r.l hw) 2)
  have hh : hyper r w s≤capH r L := by unfold capH; omega
  have hbase : treeWork r r.w≤hyper r w s := ht.trans (by unfold hyper; omega)
  simp only [test,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with (no|ratio)|⟨⟨hd,hl,small,vc,num⟩,scan⟩
  · omega
  · apply choose
    exact ⟨ratio.1,by have := ratio.2; omega⟩
  have bound : v≤V := by
    by_contra! fail
    have le : raw r m (V+1)≤raw r m v := by
      unfold raw
      have mul := Nat.mul_le_mul_left r.d (by omega : V+1+2≤v+2)
      omega
    rcases vc with x|x|x
    · exact (not_lt_of_ge (hv.trans x)) fail
    · exact (not_lt_of_ge (x.trans (mPrice le))) cheap
    · exact (not_lt_of_ge (le.trans ve)) x
  have attemptsMax : attempts w r.l s≤capA r L := by
    apply (Nat.le_div_iff_mul_le hd).2
    rw [Nat.mul_comm]
    unfold hyper at hh
    omega
  have vol : w^r.l ≤ capA r L*Fintype.card (layer w r.l s) := by
    rw [attempts,← Nat.ceilDiv_eq_add_pred_div] at attemptsMax
    simpa only [Nat.mul_comm] using (ceilDiv_le_iff_le_mul live).mp attemptsMax
  have cb := layer_bound w r.l s hl
  have cc := Nat.choose_le_choose (r.l-1) (by omega : r.l+v-1≤r.l+V-1)
  have upper := vol.trans (Nat.mul_le_mul_left (capA r L) (cb.trans cc))
  have aw : w=r.w := by
    by_contra ne
    rw [← Nat.choose_eq_descFactorial_div_factorial] at num
    have pw := Nat.pow_le_pow_left (by omega : r.w+1≤w) r.l
    exact (not_lt_of_ge (pw.trans upper)) num
  subst w
  rcases scan with impossible|scan
  · rw [← Nat.choose_eq_descFactorial_div_factorial] at impossible
    exact (not_lt_of_ge upper) impossible
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp live
  have hs : s≤(r.w-1)*r.l := by
    rw [← x.property]
    calc
      _ ≤ ∑ i : Fin r.l, (r.w-1) :=
        Finset.sum_le_sum fun i _ ↦ by have := (x.val i).isLt; omega
      _ = _ := by simp [Nat.mul_comm]
  let first := (r.w-1)*r.l-V
  have startle : first≤s := by dsimp [first,v,V] at *; omega
  have idx : s-first<V+1 := by dsimp [first]; omega
  have atS := atDigit scan idx
  change digitTest r m L ((((wordPoly r/base^first)/base^(s-first))%base)%(base-1))=true at atS
  rw [Nat.div_div_eq_div_mul,←pow_add,show first+(s-first)=s by omega] at atS
  have cardEq : Fintype.card (layer r.w r.l s) = (wordPoly r/base^s%base)%(base-1) :=
    (PorsWords.actual_card ..).trans (PorsWords.coeff base _ _ _ small (by decide))
  rw [←cardEq] at atS
  simp only [digitTest,invalid,Bool.or_eq_true,decide_eq_true_eq] at atS
  rcases atS with dead|tooMuch|fails
  · omega
  · exact (not_lt_of_ge budget) tooMuch
  · exact choose fails

end HeadTerminal

open PorsRadix PorsModel PorsBaseAux PorsOctopus PorsCdf HeadTerminal
namespace SinglePors
def rowOf (i : ℕ) : HeadTerminal.Row := ⟨field rows16 i 0,field rows16 i 1,field rows16 i 2,
  field rows16 i 3,field rows16 i 4,field rows16 i 5,field rows16 i 6,field rows16 i 7,field rows16 i 8⟩
def trials : List (List (ℕ×ℕ)) := [[(0,0)],[(133,399430),(133,399430),(133,399430)],[(132,688941),(132,688941)],[(131,1194641)],[(121,72663),(121,72663),(121,72663),(121,72663),(121,72663),(121,72663),(121,72663),(121,72663)],[(119,215764),(119,215764),(119,215764),(119,215764),(119,215764),(119,215764)],[(118,375097),(118,375097),(118,375097),(118,375097),(118,375097)],[(117,655829),(117,655829),(117,655829),(117,655829)],[(116,1153053),(116,1153053),(116,1153053)],[(115,2038349),(115,2038349)],[(114,3622583)],[(125,143759),(125,143759),(125,143759),(125,143759)],[(123,425537),(123,425537),(0,0)],[(123,425537),(123,425537)],[(122,738518)]]
def entry (i m : ℕ) := (((trials[i]?).getD [])[m-(rowOf i).lo]?).getD (0,0)
private def skipped (r : HeadTerminal.Row) (m : ℕ) : Prop :=
  r.k=10 ∧ r.a=16 ∧ 123<m ∧ 100*(42*HeadTerminal.f r+96*425537) <
    111*HeadTerminal.reference r+11*(42*treeWork r r.w+adjustment r)
private instance (r : HeadTerminal.Row) (m : ℕ) : Decidable (skipped r m) := by unfold skipped;infer_instance
def rowPass (i m : ℕ) : Bool :=
  let r:=rowOf i
  let (j,L):=entry i m
  decide (skipped r m) || ((decide (L=0) || (decide (m≤j) && SingleCdf.known r.k r.a j L)) &&
    HeadTerminal.test 1000000 r m L)
private theorem all_pass : (List.range 15).all (fun i ↦
    (List.range ((rowOf i).hi-(rowOf i).lo+1)).all (fun j ↦ rowPass i ((rowOf i).lo+j)))=true := by decide +kernel

private theorem shift {x y A F U V E C : ℕ} (xy : x≤y)
    (h : 100*(42*F+96*C)<111*(U+V+E)+11*(42*x+A)) :
    100*(42*y+A+42*F+96*C)<111*(42*y+A+U+V+E) := by omega
private theorem unshift {y A F U V E C L : ℕ} (low : L≤C)
    (hit : 100*(42*y+A+42*F+96*C)<111*(42*y+A+U+V+E))
    (bad : 111*(U+V+E)+11*(42*y+A)≤100*(42*F+96*L)) : False := by omega
private theorem endrow {r : HeadTerminal.Row} {w s m j L : ℕ}
    (test : skipped r m ∨ ((L=0 ∨ (m≤j ∧ SingleCdf.known r.k r.a j L=true)) ∧ HeadTerminal.test 1000000 r m L=true))
    (hw : r.w≤w) (live : 0<Fintype.card (layer w r.l s)) (hv : (w-1)*r.l-s≤r.v)
    (ch : choice (tree r.k r.a) r.d r.u r.k r.a w r.l s m)
    (sg : signer r.d r.u r.k r.a w r.l s (cost (tree r.k r.a) r.k r.a m)≤10000000)
    (ve : verifier r.d r.u r.k m w r.l s≤450)
    (bs : bytes r.d r.u r.k m r.l<2980) : False := by
  have nonempty : 0<count (tree r.k r.a) r.k m := ch.2.2.1.trans_le (counts_mono _ _ ch.1)
  have gasEq : PorsBaseAux.gas r.d r.u w r.l s=42*hyper r w s+adjustment r := by
    simp only [PorsBaseAux.gas,hyper,treeWork,adjustment,HeadTerminal.th,PorsBaseAux.th,Nat.mul_add]
  have use : hyper r w s+HeadTerminal.f r+2*cost (tree r.k r.a) r.k r.a m≤10000000 := by
    simpa only [hyper,treeWork,HeadTerminal.f,signer,Nat.mul_add] using sg
  rcases test with earlier|⟨entry,passed⟩
  · obtain ⟨k,a,lt,h⟩:=earlier
    have st : (r.k-1)*r.a-22≤123 := by rw [k,a];decide
    have countLive := ch.2.2.1.trans_le (counts_mono _ _ st)
    have eq : cost (tree r.k r.a) r.k r.a 123=425537 := by rw [k,a];exact SingleCdf.cost_10_16_123
    apply ch.2.2.2.2 123 st lt
    refine ⟨countLive,?_⟩
    have treeLe : treeWork r r.w≤hyper r w s := by
      have t:=Nat.mul_le_mul_left r.d (Nat.sub_le_sub_right
        (Nat.mul_le_mul_left (2^r.u) (Nat.add_le_add_right (Nat.mul_le_mul_left r.l hw) 2)) 1)
      unfold treeWork hyper;exact t.trans (Nat.le_add_right ..)
    rw [gasEq,eq]
    unfold HeadTerminal.f HeadTerminal.reference at h
    change 100*(_+42*(3*(r.k*2^r.a)-1)+96*425537)<111*(_+42*(r.k-1)*(3*2^r.a-1)+HeadTerminal.th (r.k-1)+96*2^r.a)
    exact shift treeLe h
  have lb : L≤cost (tree r.k r.a) r.k r.a m := by
    rcases entry with rfl|⟨le,known⟩
    · exact Nat.zero_le _
    · exact SingleCdf.work_lower _ _ _ _ _ known le nonempty
  refine HeadTerminal.sound passed hw live hv (by omega) ?_ ve ?_
  · rintro ⟨notFinal,reject⟩
    have pass := ch.2.2.2.1.resolve_right notFinal
    have yes := pass.2
    rw [gasEq] at yes
    unfold HeadTerminal.reference HeadTerminal.f at reject
    change 100*(_+42*(3*(r.k*2^r.a)-1)+96*_)<111*(_+42*(r.k-1)*(3*2^r.a-1)+HeadTerminal.th (r.k-1)+96*2^r.a) at yes
    exact unshift lb yes reject
  · change HeadTerminal.price (bytes r.d r.u r.k m r.l) (verifier r.d r.u r.k m w r.l s)<1000000
    unfold HeadTerminal.price
    omega

theorem lower16 (u k a m w l s : ℕ) (hu : 0<u) (hk : 0<k) (ha : 0<a)
    (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l) (live : 0<Fintype.card (layer w l s))
    (ch : choice (tree k a) 1 u k a w l s m) (sg : signer 1 u k a w l s (cost (tree k a) k a m)≤10000000)
    (ve : verifier 1 u k m w l s≤450) (safe : PorsOrder.expectation 16 u k a≤1/(2:ℚ)^128) :
    2980≤bytes 1 u k m l := by
  by_contra! small
  obtain ⟨i,hi,dd,uu,kk,aa,ll,ww,vv,lo,up⟩ := residual false _ _ _ _ _ _ _ _ hu hk ha ch.1 hl hw cap live sg ve safe small
  let r:=rowOf i
  change 1=r.d at dd
  change u=r.u at uu
  change k=r.k at kk
  change a=r.a at aa
  change l=r.l at ll
  change r.lo≤m at lo
  change m≤r.hi at up
  have line := List.all_eq_true.mp all_pass i (List.mem_range.mpr hi)
  have off : m-r.lo<r.hi-r.lo+1 := by omega
  have checked:=List.all_eq_true.mp line (m-r.lo) (List.mem_range.mpr off)
  change rowPass i (r.lo+(m-r.lo))=true at checked
  rw [show r.lo+(m-r.lo)=m by omega] at checked
  simp only [rowPass,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at checked
  simp only [dd,uu,kk,aa,ll] at sg ve ch small
  rw [ll] at vv live
  exact endrow (r:=r) checked ww live vv ch sg ve small
end SinglePors
end BSP

namespace SingleBytes
def pors (p b : ℕ) : Prop :=
  ∃ u k a w l s m : ℕ, 0<u ∧ 0<k ∧ 0<a ∧ 2≤w ∧ 0<l ∧ 2^128≤w^l ∧
    0<Fintype.card (BSP.PorsRadix.layer w l s) ∧
    BSP.PorsModel.choice (BSP.PorsModel.tree k a) 1 u k a w l s m ∧
    BSP.PorsRadix.signer 1 u k a w l s (BSP.PorsModel.cost (BSP.PorsModel.tree k a) k a m)≤10000000 ∧
    BSP.PorsRadix.verifier 1 u k m w l s≤450 ∧
    BSP.PorsOrder.expectation p u k a≤1/(2:ℚ)^128 ∧ BSP.PorsRadix.bytes 1 u k m l=b
def fors (p b : ℕ) : Prop :=
  ∃ u k a z w l s : ℕ, 0<u ∧ 2≤k ∧ 0<a ∧ a≤z ∧ 2≤w ∧ 0<l ∧ 2^128≤w^l ∧
    0<Fintype.card (BSF.PorsRadix.layer w l s) ∧
    BSF.SingleFors.sign 1 u k a z w l s≤10000000 ∧ BSF.SingleFors.verify 1 u k a w l s≤450 ∧
    BSF.ForsRisk.risk (2^p) u k a*2^128≤(2:ℚ)^z ∧ BSF.SingleFors.size 1 u k a l=b
theorem lower (p b : ℕ) (query : p=16 ∨ p=20) (good : pors p b ∨ fors p b) :
    (if p=16 then 2980 else 3764)≤b := by
  rcases good with ⟨u,k,a,w,l,s,m,hu,hk,ha,hw,hl,cap,live,ch,sg,ve,safe,rfl⟩ |
    ⟨u,k,a,z,w,l,s,hu,hk,ha,hz,hw,hl,cap,live,sg,ve,safe,rfl⟩
  · rcases query with rfl|rfl
    · exact BSP.SinglePors.lower16 _ _ _ _ _ _ _ hu hk ha hl (by omega) cap live ch sg ve safe
    · exact BSP.SinglePors.lower20 _ _ _ _ _ _ _ _ hu hk ha ch.1 hl (by omega) cap live sg ve safe
  · rcases query with rfl|rfl
    · exact BSF.SingleFors.lower false _ _ _ _ _ _ _ hu hk ha hz hl (by omega) cap live sg ve safe
    · exact BSF.SingleFors.lower true _ _ _ _ _ _ _ hu hk ha hz hl (by omega) cap live sg ve safe
end SingleBytes

namespace BSP
namespace SingleCdf
open PorsCdf PorsModel
theorem at114 : count (tree 9 17) 9 114=3364940236800263238778741881208277261484032 :=
  (counts_g9_17 114 (by decide) (by decide)).trans (by decide +kernel)
theorem at117 : count (tree 9 17) 9 117=18586824254667499201553732564678306603073536 :=
  (counts_g9_17 117 (by decide) (by decide)).trans (by decide +kernel)
theorem at118 : count (tree 9 17) 9 118=32497708478716516262133498433013263338962944 :=
  (counts_g9_17 118 (by decide) (by decide)).trans (by decide +kernel)
end SingleCdf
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
open PorsOctopus PorsCdf PorsCapacity PorsBaseAux PorsModel PorsRadix
namespace SingleUpper

private def numericalTest (k a w l c f : ℕ) : Prop :=
  let grind := (w^l+c-1)/c
  let g := 42*(2^14*(l*w+2)-1+grind)+(th l-42)*2^14
  let trials := (binom (k*2^a) k+f-1)/f
  0<f ∧ 100*(g+42*(3*(k*2^a)-1)+96*trials) <
    111*(g+42*(k-1)*(3*2^a-1)+th (k-1)+96*2^a)

private theorem test_equal (k a w l s m c f : ℕ)
    (wordsEq : Fintype.card (layer w l s)=c) (countEq : count (tree k a) k m=f) :
    accepts (tree k a) 1 14 k a w l s m ↔ numericalTest k a w l c f := by
  simp only [accepts,cost,gas,attempts,numericalTest,one_mul,wordsEq,countEq]

private theorem acceptance_mono (k a w l s i j : ℕ) (le : i≤j)
    (ok : accepts (tree k a) 1 14 k a w l s i) : accepts (tree k a) 1 14 k a w l s j := by
  have e := SingleCdf.earlier le ok.1
  exact ⟨ok.1.trans_le (counts_mono _ _ le),by have := ok.2;omega⟩

private def fits (p k a w l s m B : ℕ) :=
  2^128≤w^l ∧ 0<Fintype.card (layer w l s) ∧
  choice (tree k a) 1 14 k a w l s m ∧
  signer 1 14 k a w l s (cost (tree k a) k a m)≤10000000 ∧
  verifier 1 14 k m w l s≤450 ∧ PorsOrder.expectation p 14 k a≤1/(2:ℚ)^128 ∧
  bytes 1 14 k m l=B

private theorem fit (p k a w l s m B c cs f : ℕ)
    (word : Fintype.card (layer w l s)=c)
    (first : count (tree k a) k ((k-1)*a-22)=cs) (found : count (tree k a) k m=f)
    (prior : m=(k-1)*a-22 ∨ ¬accepts (tree k a) 1 14 k a w l s (m-1))
    (risk : GasMoment.moment (2^p) k (1/(2:ℚ)^14)*k^k /
      ((k.factorial:ℚ)*((k*2^a).choose k:ℚ)) ≤ 1/(2:ℚ)^128)
    (arith : 2^128≤w^l ∧ 0<c ∧ (k-1)*a-22≤m ∧ m≤(k-1)*a-22+19 ∧
      0<cs ∧ numericalTest k a w l c f ∧
      (2^14*(l*w+2)-1+(w^l+c-1)/c)+(3*(k*2^a)-1)+2*((binom (k*2^a) k+f-1)/f)≤10000000 ∧
      verifier 1 14 k m w l s≤450 ∧ bytes 1 14 k m l=B) : fits p k a w l s m B := by
  obtain ⟨cap,pos,lo,hi,live,ok,sign,ver,byte⟩ := arith
  refine ⟨cap,word ▸ pos,⟨lo,hi,first ▸ live,Or.inl ((test_equal _ _ _ _ _ _ _ _ word found).mpr ok),?_⟩,
    ?_,ver,(GasMoment.pors_upper (2^p) 14 k a).trans risk,byte⟩
  · intro j jlo jhi good
    rcases prior with eq|bad
    · omega
    · exact bad (acceptance_mono _ _ _ _ _ _ _ (by omega) good)
  · simpa only [signer,cost,attempts,one_mul,word,found] using sign

private def tree13 : Shape := Shape.fork (full 19) (Shape.fork (Shape.fork (full 17) (full 16)) (full 17))

private theorem c13 : count (tree 13 16) 13 170=420047432302720056733799010927963599788386183274467648954499072 := by
  have eq : tree 13 16=tree13 := rfl
  have val := correct tree13 13 170 261 (2^272)
    (by simp [tree13,height,full_height]) (by decide) (by simp only [tree13,leaves,full_leaves];decide)
  rw [eq,←val]
  simp only [tree13,pack,pack_full]
  decide +kernel

private theorem sig16 : fits 16 9 17 8 43 206 118 2980 := by
  have wc : Fintype.card (layer 8 43 206)=17144737830330203553126801087441600 :=
    (GasWitness.wordValue 8 43 206 (by decide)).trans (by decide +kernel)
  apply fit 16 9 17 8 43 206 118 2980 17144737830330203553126801087441600
    3364940236800263238778741881208277261484032 32497708478716516262133498433013263338962944
    wc SingleCdf.at114 SingleCdf.at118
  · apply Or.inr
    apply mt (test_equal 9 17 8 43 206 117 _ _ wc SingleCdf.at117).mp
    simp only [numericalTest];decide +kernel
  · simp only [GasMoment.moment,Nat.choose_eq_descFactorial_div_factorial];decide +kernel
  · simp only [numericalTest];decide +kernel

private theorem sig20 : fits 20 13 16 12 36 281 170 3764 := by
  apply fit 20 13 16 12 36 281 170 3764 3443989510570975451528193759454452
    420047432302720056733799010927963599788386183274467648954499072
    420047432302720056733799010927963599788386183274467648954499072
    ((GasWitness.wordValue 12 36 281 (by decide)).trans (by decide +kernel)) c13 c13 (Or.inl (by decide))
  · simp only [GasMoment.moment,Nat.choose_eq_descFactorial_div_factorial];decide +kernel
  · simp only [numericalTest];decide +kernel

theorem attain (p : ℕ) (regime : p=16 ∨ p=20) :
    ∃ u k a w l s m : ℕ, 0<u ∧ 0<k ∧ 0<a ∧ 2≤w ∧ 0<l ∧ 2^128≤w^l ∧
      0<Fintype.card (layer w l s) ∧ choice (tree k a) 1 u k a w l s m ∧
      signer 1 u k a w l s (cost (tree k a) k a m)≤10000000 ∧
      verifier 1 u k m w l s≤450 ∧ PorsOrder.expectation p u k a≤1/(2:ℚ)^128 ∧
      bytes 1 u k m l=(if p=16 then 2980 else 3764) := by
  rcases regime with rfl|rfl
  · exact ⟨14,9,17,8,43,206,118,by decide,by decide,by decide,by decide,by decide,sig16⟩
  · exact ⟨14,13,16,12,36,281,170,by decide,by decide,by decide,by decide,by decide,sig20⟩
end SingleUpper

end BSP

namespace SingleBytes
/-- Least feasible full-word byte size with exactly one hypertree layer. -/
theorem minima (p : ℕ) (query : p=16 ∨ p=20) :
    IsLeast {b : ℕ | pors p b ∨ fors p b} (if p=16 then 2980 else 3764) :=
  ⟨Or.inl (BSP.SingleUpper.attain p query), fun b good ↦ lower p b query good⟩
end SingleBytes
