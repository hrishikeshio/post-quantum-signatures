import FullWordPors
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Tactic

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

theorem geometry16 (u k a m o w l s : ℕ) (hu : 0<u)
    (hk : 0<k) (ha : 0<a) (hz : start k a≤m) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l)
    (live : 0<Fintype.card (layer w l s)) (sg : signer 1 u k a w l s o≤10000000)
    (ve : verifier 1 u k m w l s≤450) (sm : bytes 1 u k m l<2980) :
    covers boxes16 27 ⟨u,k,a,1⟩ ∨
    ∃ i<15, covered rows16 i 1 u k a m w l s := by
  have eq : size 1 (1*u) k m l=bytes 1 u k m l := by unfold size bytes;ring
  have res := useTables (by decide) part16 cost16 1 u k a m o w l s rfl (by decide)
    hu hk ha hz hl hw cap live sg ve (by change 40*_ < 119200; rw [eq];omega)
  simpa only [one_mul] using res
end SinglePors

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

end SingleRisk

open PorsRadix
namespace SinglePors
theorem residual16 (u k a m o w l s : ℕ) (hu : 0<u)
    (hk : 0<k) (ha : 0<a) (hz : start k a≤m) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l)
    (live : 0<Fintype.card (layer w l s)) (sg : signer 1 u k a w l s o≤10000000)
    (ve : verifier 1 u k m w l s≤450) (safe : PorsOrder.expectation 16 u k a≤1/(2:ℚ)^128)
    (sm : bytes 1 u k m l<2980) :
    ∃ i<15, covered rows16 i 1 u k a m w l s := by
  rcases geometry16 u k a m o w l s hu hk ha hz hl hw cap live sg ve sm with ⟨i,hi,hh,kk,aa,_⟩|ok
  · exact False.elim ((not_lt_of_ge safe)
      ((SingleRisk.box16 i hi).trans_le (PorsOrder.risk_antitone 16 _ _ _ _ _ _ hk hh kk aa)))
  · exact ok
end SinglePors
