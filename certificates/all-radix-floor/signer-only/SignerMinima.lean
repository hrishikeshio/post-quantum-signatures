import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Sym.Card
import Mathlib.Tactic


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
namespace SignerContour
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
end SignerContour
namespace SignerContour
def roots : ℕ := 115588921703476614983852299649642115063051904501145569411840609656140756259287548202637155143117005322098485877208957426460541614582052079690741605449755225304901303685217202930866241525921417340230648297145989263149452427089050093715373666690529938397919254874403450220577007065304272943274600067902933344349739250880706598219288141716349551607486782856537306092507582737754801713306053739583716194004137404355524467994319339924919809210478876706160564201998390469698833961271111078828636171861631324447846487966670261504576950263511004617643273235959257233400824306220076026716155490174078058639510070437032133436002332249679078345600817906859274618963873994053784643438427565812418674875708951062782912698655359186900304658728806564337569455931916718529941753525466546076009662543529777973446263328070859317262649732254020871787928408429916494087431540508988390383588709467611880867884829553593566953856201539092307552446902706791701172858796632545886490343130042015376179742528544813848961037775321481602357661958494395053642046469953065658595618246400243595963955999114113273343557335338430247987418623681428001462451411336261489736956148233196689626604317519907020985962438319146207857757245641531609268605881777337309937725694499846398422418265581309304072322550707398649845643061486643149106055037850738506414175840792157617114403531616132117235470349676576605384209969578287030133228833888275624539908164038303641619070273620467937775775290118031728395017169352040687406480066115909487567231380481002767427849277938994921581719786894433440624451947269895844434487689607979393477407837073735075102470112810824321567171394204393455624706550483667777
def boxes16 : ℕ := 24773901837678347257802410061754636078880058630925307772110506361754176863630637938112631223942240165173429921043920364185948851158225726117958130865886984328596441995289132637263639019604728435440336559171526864929668499361867649584803950690198864850331640910948427376967685782768712908062593904275214492650814485879728079902861219081249896337769299244782216995201242125558261991590523371805441679605427854394259656264638329281662956318544850993010708700869749207027490792467102
def neg16 : ℕ := 1597354685270761258631304760043961469899480306642058372882947681140054384619306169168005905043024419997783311254727967246563833891554927554252604640225847587099972269745486367214566314437374254586401017555822534307960275842888594260236989669254325054369682194642446352109320103078320571808967530528854692167269844420406216343612186785707350293845236089603635508875639760159054844769033178641849702551131203580253977109880415399108033021346895866791164146457480471941505367853111833413149237843936677770987404443419682058076561350559985058532907732120557382243474673167931180255209082532868615912325780605656646383491112509952289689965242491303383136339412810246011991638145
def rows16 : ℕ := 43401256406679822088876823578856905308954997481389362439497165996352511125319435796195421768809587134409593596224576443058248096211217442933682584105604823235620839797448033932481438394572385782866127206928980517710543902072016643258291035681961176089109810890079428465351817599342015147366911157125842174161379626714052600391779926418657321541471992913323884543240582949422463385327332231577821407161497824991367158948809842943223295572124389378
def boxes20 : ℕ := 9269032606194551307427445134779504221454118293250938962492246062453574094831896756611838823902718840213447125130870359896526015779705393867533455803529391775935083429531464610867322886041894763290995296825895095519952617472384712783216676067125840955591085084259284785594055681841343877542407620815541116063709775318839950837990736179121435079835263178728421108206980687303462861297314730114039631066887930992043414780461431281557753745519834826771930693527887232325265796823025019646376233767814906625914921522777513712047680929
def neg20 : ℕ := 3103148873863803824894175241570376644522767320299967303912807328352101206690903527601438735126928328598419288702035645389511609688585263247125648971888134790178426549444742667475564228242406103799169482367896522592239808349865826417569311321621772546564405790279557776874613376915279244198624510018986209449723988958964852948492966424476916789836605462072696076593093095069477359604178747563555600839101015112508186083224618936361737379261202065573315132640136807974864399888368677617550102649830998683525568995740140593345914779651591590033226357614115262880097809513133405113322814675869336620509284425423767685321099820730498003543227898734492483583236473152832580132161308352830687568226546811571493263255475715916569643337997991242332285931144871952513
def rows20 : ℕ := 259202096753738627326657557248295255386841436439370000303512057485414029180216952328529114199139579491126435932109239362224810975516402875425650945702260925692374611124474914129753350882307837558868483205086962972699661493544524575203475219365763006954799563265998055629756102376096517257372295644828291265388014240090692802562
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
    (bounds : G≤2732) (part : partition pos nr neg nn nr ⟨1,1,1,1⟩=true)
    (cost : ∀ D, 0<D → D≤9 → checkCost G D neg nn rows rn=true)
    (d u k a m o w l s : ℕ) (hd : 0<d) (hu : 0<u) (hk : 0<k) (ha : 0<a)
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
  have ct:=List.all_eq_true.mp (cost D dpos dhigh) i (List.mem_range.mpr hi)
  have yes:=List.all_eq_true.mp ct (l-1) (List.mem_range.mpr (by omega))
  rw [show l-1+1=l by omega] at yes
  obtain ⟨j,hj,hit⟩ := last_ok x cl (fun p pp ↦ ff p pp) 4 _ ins yes
  rcases hit with ⟨sd,dd,uu,du,kk,aa,ls,ww,zl,zh⟩
  have eq:=smallD sd
  rw [eq] at dd uu zh
  have ueq : u=field rows j 1 := Nat.eq_of_mul_eq_mul_left hd uu
  have mb : m≤maxM G d (d*u) k l := by unfold maxM;omega
  exact Or.inr ⟨j,hj,dd,ueq,du,kk,aa,ls,ww.trans wmin,zl.trans_le hz,mb.trans_eq zh.symm⟩
private theorem part16 : partition boxes16 57 neg16 80 57 ⟨1,1,1,1⟩=true := by decide +kernel
private theorem cost16_1 : checkCost 2536 1 neg16 80 rows16 15=true := by decide +kernel
private theorem cost16_2 : checkCost 2536 2 neg16 80 rows16 15=true := by decide +kernel
private theorem cost16_3 : checkCost 2536 3 neg16 80 rows16 15=true := by decide +kernel
private theorem cost16_4 : checkCost 2536 4 neg16 80 rows16 15=true := by decide +kernel
private theorem cost16_5 : checkCost 2536 5 neg16 80 rows16 15=true := by decide +kernel
private theorem cost16_6 : checkCost 2536 6 neg16 80 rows16 15=true := by decide +kernel
private theorem cost16_7 : checkCost 2536 7 neg16 80 rows16 15=true := by decide +kernel
private theorem cost16_8 : checkCost 2536 8 neg16 80 rows16 15=true := by decide +kernel
private theorem cost16_9 : checkCost 2536 9 neg16 80 rows16 15=true := by decide +kernel
private theorem cost16 (D : ℕ) (hl : 0<D) (hh : D≤9) : checkCost 2536 D neg16 80 rows16 15=true := by
  interval_cases D
  · exact cost16_1
  · exact cost16_2
  · exact cost16_3
  · exact cost16_4
  · exact cost16_5
  · exact cost16_6
  · exact cost16_7
  · exact cost16_8
  · exact cost16_9
private theorem part20 : partition boxes20 63 neg20 90 63 ⟨1,1,1,1⟩=true := by decide +kernel
private theorem cost20_1 : checkCost 2732 1 neg20 90 rows20 11=true := by decide +kernel
private theorem cost20_2 : checkCost 2732 2 neg20 90 rows20 11=true := by decide +kernel
private theorem cost20_3 : checkCost 2732 3 neg20 90 rows20 11=true := by decide +kernel
private theorem cost20_4 : checkCost 2732 4 neg20 90 rows20 11=true := by decide +kernel
private theorem cost20_5 : checkCost 2732 5 neg20 90 rows20 11=true := by decide +kernel
private theorem cost20_6 : checkCost 2732 6 neg20 90 rows20 11=true := by decide +kernel
private theorem cost20_7 : checkCost 2732 7 neg20 90 rows20 11=true := by decide +kernel
private theorem cost20_8 : checkCost 2732 8 neg20 90 rows20 11=true := by decide +kernel
private theorem cost20_9 : checkCost 2732 9 neg20 90 rows20 11=true := by decide +kernel
private theorem cost20 (D : ℕ) (hl : 0<D) (hh : D≤9) : checkCost 2732 D neg20 90 rows20 11=true := by
  interval_cases D
  · exact cost20_1
  · exact cost20_2
  · exact cost20_3
  · exact cost20_4
  · exact cost20_5
  · exact cost20_6
  · exact cost20_7
  · exact cost20_8
  · exact cost20_9

theorem geometry (high : Bool) (d u k a m o w l s : ℕ) (hd : 0<d) (hu : 0<u)
    (hk : 0<k) (ha : 0<a) (hz : start k a≤m) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l)
    (live : 0<Fintype.card (layer w l s)) (sg : signer d u k a w l s o≤10000000)
    (sm : bytes d u k m l<(if high then 2732 else 2536)) :
    covers (if high then boxes20 else boxes16) (if high then 63 else 57) ⟨d*u,k,a,1⟩ ∨
    ∃ i<(if high then 11 else 15), covered (if high then rows20 else rows16) i d u k a m w l := by
  have eq : size d (d*u) k m l=bytes d u k m l := by unfold size bytes;ring
  rw [←eq] at sm
  cases high
  · exact useTables (by decide) part16 cost16 d u k a m o w l s hd hu hk ha hz hl hw cap live sg sm
  · exact useTables (by decide) part20 cost20 d u k a m o w l s hd hu hk ha hz hl hw cap live sg sm
end SignerContour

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
namespace SignerRisk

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

def boxes16 : ℕ := 24773901837678347257802410061754636078880058630925307772110506361754176863630637938112631223942240165173429921043920364185948851158225726117958130865886984328596441995289132637263639019604728435440336559171526864929668499361867649584803950690198864850331640910948427376967685782768712908062593904275214492650814485879728079902861219081249896337769299244782216995201242125558261991590523371805441679605427854394259656264638329281662956318544850993010708700869749207027490792467102
private def cs16 : ℕ := 71084316850780814719332498987547954172350023062419955830622595448163092129835355611132394622161060298201022382299185544

private theorem checked16 : (List.range 57).all (test 16 boxes16 cs16)=true := by
  decide +kernel

theorem box16 (i : ℕ) (hi : i<57) :
    1/(2:ℚ)^128<PorsOrder.expectation 16 (coord boxes16 i 0) (coord boxes16 i 1) (coord boxes16 i 2) := by
  by_cases zero : cut cs16 i=0
  · have dense : ∀ j : Fin 57, cut cs16 j=0 → j.val=26 ∨ j.val=31 := by decide +kernel
    rcases dense ⟨i,hi⟩ zero with eq | eq
    · have fixed : i=26 := eq
      subst i
      apply PorsCut.at_tail 16 6 14 17 512
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=31 := eq
      subst i
      apply PorsCut.at_tail 16 9 9 18 64
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
  · exact sparse hi zero checked16

def boxes20 : ℕ := 9269032606194551307427445134779504221454118293250938962492246062453574094831896756611838823902718840213447125130870359896526015779705393867533455803529391775935083429531464610867322886041894763290995296825895095519952617472384712783216676067125840955591085084259284785594055681841343877542407620815541116063709775318839950837990736179121435079835263178728421108206980687303462861297314730114039631066887930992043414780461431281557753745519834826771930693527887232325265796823025019646376233767814906625914921522777513712047680929
private def cs20 : ℕ := 312632153040133957183949531855524346281182095499810466891890296916735706271952380450430131482868727430342338717793252411672077831816

private theorem checked20 : (List.range 63).all (test 20 boxes20 cs20)=true := by
  decide +kernel

theorem box20 (i : ℕ) (hi : i<63) :
    1/(2:ℚ)^128<PorsOrder.expectation 20 (coord boxes20 i 0) (coord boxes20 i 1) (coord boxes20 i 2) := by
  by_cases zero : cut cs20 i=0
  · have dense : ∀ j : Fin 63, cut cs20 j=0 → j.val=5 ∨ j.val=12 ∨ j.val=23 := by decide +kernel
    rcases dense ⟨i,hi⟩ zero with eq | eq | eq
    · have fixed : i=5 := eq
      subst i
      apply PorsCut.at_tail 20 12 17 14 128
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=12 := eq
      subst i
      apply PorsCut.at_tail 20 12 11 18 128
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=23 := eq
      subst i
      apply PorsCut.at_tail 20 8 19 17 2048
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
  · exact sparse hi zero checked20


/-- Every coordinatewise dominated nonempty PORS parameter triple violates
    the exact clipped occupancy risk, at the original signing-query budget. -/
theorem rejects (p boxes n i h k a : ℕ)
    (mode : (p=16 ∧ boxes=boxes16 ∧ n=57) ∨ (p=20 ∧ boxes=boxes20 ∧ n=63))
    (index : i<n) (hk : 0<k)
    (hh : h≤coord boxes i 0) (kk : k≤coord boxes i 1) (aa : a≤coord boxes i 2) :
    1/(2:ℚ)^128 < PorsOrder.expectation p h k a := by
  have transfer := PorsOrder.risk_antitone p _ _ _ _ _ _ hk hh kk aa
  rcases mode with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact (box16 i index).trans_le transfer
  · exact (box20 i index).trans_le transfer

end SignerRisk

open PorsRadix
namespace SignerContour
theorem residual (high : Bool) (d u k a m o w l s : ℕ) (hd : 0<d) (hu : 0<u)
    (hk : 0<k) (ha : 0<a) (hz : start k a≤m) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l)
    (live : 0<Fintype.card (layer w l s)) (sg : signer d u k a w l s o≤10000000)
    (secure : PorsOrder.expectation (if high then 20 else 16) (d*u) k a≤1/(2:ℚ)^128)
    (sm : bytes d u k m l<(if high then 2732 else 2536)) :
    ∃ i<(if high then 11 else 15), covered (if high then rows20 else rows16) i d u k a m w l := by
  rcases geometry high d u k a m o w l s hd hu hk ha hz hl hw cap live sg sm with ⟨i,hi,hh,kk,aa,_⟩|ok
  · exfalso
    apply not_lt_of_ge secure
    apply SignerRisk.rejects (if high then 20 else 16) (if high then boxes20 else boxes16)
      (if high then 63 else 57) i (d*u) k a _ hi hk hh kk aa
    cases high <;> decide +kernel
  · exact ok
end SignerContour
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


private def g7_16 : Shape := (Shape.fork (full 18) (Shape.fork (full 17) (full 16)))
private def window_g7_16 : ℕ := 0x0

private theorem raw_g7_16 :
    let b : ℕ := 2^139
    let x := b^134
    let z := pack b x (x^(7+1)) g7_16 / x^7
    (z % b^(76+1) % (b-1), z / b^(76+1) % b^(76-76)) =
      (96448174345826651370193747968,window_g7_16) := by
  dsimp only
  simp only [g7_16,pack,pack_full]
  decide +kernel

private theorem counts_g7_16 (m : ℕ) (lower : 76≤m) (upper : m≤76) :
    count (tree 7 16) 7 m = (96448174345826651370193747968 + window_g7_16 % (2^139)^(m-76)) % (2^139-1) := by
  have shape : tree 7 16 = g7_16 := rfl
  rw [shape,←correct g7_16 7 m 134 (2^139) (by simp [g7_16,height,full_height])
    (by omega) (by simp [g7_16,leaves,full_leaves]),readCount,
    project _ _ 76 76 m (by decide) lower upper]
  have vals := Prod.mk.inj raw_g7_16
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^139)^(m-76)) % (2^139-1)) vals.1 vals.2

private theorem cost_7_16_76 : cost (tree 7 16) 7 16 76 = 8796328 :=
  evaluated 7 16 76 96448174345826651370193747968 8796328
    ((counts_g7_16 76 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private def g7_17 : Shape := (Shape.fork (full 19) (Shape.fork (full 18) (full 17)))
private def window_g7_17 : ℕ := 0x117386000000000000000000000000000000026085c00000000000000000000000000000005264b00000000000000000000000000000000b1571000000000000000000000000000000017b98000000000000000000000

private theorem raw_g7_17 :
    let b : ℕ := 2^146
    let x := b^141
    let z := pack b x (x^(7+1)) g7_17 / x^7
    (z % b^(80+1) % (b-1), z / b^(80+1) % b^(85-80)) =
      (2107048904380045847533474414592,window_g7_17) := by
  dsimp only
  simp only [g7_17,pack,pack_full]
  decide +kernel

private theorem counts_g7_17 (m : ℕ) (lower : 80≤m) (upper : m≤85) :
    count (tree 7 17) 7 m = (2107048904380045847533474414592 + window_g7_17 % (2^146)^(m-80)) % (2^146-1) := by
  have shape : tree 7 17 = g7_17 := rfl
  rw [shape,←correct g7_17 7 m 141 (2^146) (by simp [g7_17,height,full_height])
    (by omega) (by simp [g7_17,leaves,full_leaves]),readCount,
    project _ _ 80 85 m (by decide) lower upper]
  have vals := Prod.mk.inj raw_g7_17
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^146)^(m-80)) % (2^146-1)) vals.1 vals.2

private theorem cost_7_17_80 : cost (tree 7 17) 7 17 80 = 51539556 :=
  evaluated 7 17 80 2107048904380045847533474414592 51539556
    ((counts_g7_17 80 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_7_17_82 : cost (tree 7 17) 7 17 82 = 14480890 :=
  evaluated 7 17 82 7499288437453074774709214773248 14480890
    ((counts_g7_17 82 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_7_17_85 : cost (tree 7 17) 7 17 85 = 2252930 :=
  evaluated 7 17 85 48202292701641646195789332086784 2252930
    ((counts_g7_17 85 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private def g7_18 : Shape := (Shape.fork (full 20) (Shape.fork (full 19) (full 18)))
private def window_g7_18 : ℕ := 0x5265d800000000000000000000000000000000167f1400000000000000000000000000000000061b4f0000000000000000000000000000000001a603a000000000000000000000000000000000714e80000000000000000000000

private theorem raw_g7_18 :
    let b : ℕ := 2^153
    let x := b^148
    let z := pack b x (x^(7+1)) g7_18 / x^7
    (z % b^(86+1) % (b-1), z / b^(86+1) % b^(91-86)) =
      (162598902306115185336239725477888,window_g7_18) := by
  dsimp only
  simp only [g7_18,pack,pack_full]
  decide +kernel

private theorem counts_g7_18 (m : ℕ) (lower : 86≤m) (upper : m≤91) :
    count (tree 7 18) 7 m = (162598902306115185336239725477888 + window_g7_18 % (2^153)^(m-86)) % (2^153-1) := by
  have shape : tree 7 18 = g7_18 := rfl
  rw [shape,←correct g7_18 7 m 148 (2^153) (by simp [g7_18,height,full_height])
    (by omega) (by simp [g7_18,leaves,full_leaves]),readCount,
    project _ _ 86 91 m (by decide) lower upper]
  have vals := Prod.mk.inj raw_g7_18
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^153)^(m-86)) % (2^153-1)) vals.1 vals.2

private theorem cost_7_18_86 : cost (tree 7 18) 7 18 86 = 85489469 :=
  evaluated 7 18 86 162598902306115185336239725477888 85489469
    ((counts_g7_18 86 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_7_18_88 : cost (tree 7 18) 7 18 88 = 24228902 :=
  evaluated 7 18 88 573715385017681939834482907676672 24228902
    ((counts_g7_18 88 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_7_18_90 : cost (tree 7 18) 7 18 90 = 7014394 :=
  evaluated 7 18 90 1981710009559655617716224927203328 7014394
    ((counts_g7_18 90 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_7_18_91 : cost (tree 7 18) 7 18 91 = 3805294 :=
  evaluated 7 18 91 3652936490235154701111692024348672 3805294
    ((counts_g7_18 91 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private def g8_15 : Shape := (full 18)
private def window_g8_15 : ℕ := 0x7368e400000000000000000000000000000000202b030000000000000000000000000000000008e750e000000000000000000000

private theorem raw_g8_15 :
    let b : ℕ := 2^153
    let x := b^145
    let z := pack b x (x^(8+1)) g8_15 / x^8
    (z % b^(84+1) % (b-1), z / b^(84+1) % b^(87-84)) =
      (216753119928143364587235609378816,window_g8_15) := by
  dsimp only
  simp only [g8_15,pack,pack_full]
  decide +kernel

private theorem counts_g8_15 (m : ℕ) (lower : 84≤m) (upper : m≤87) :
    count (tree 8 15) 8 m = (216753119928143364587235609378816 + window_g8_15 % (2^153)^(m-84)) % (2^153-1) := by
  have shape : tree 8 15 = g8_15 := rfl
  rw [shape,←correct g8_15 8 m 145 (2^153) (by simp [g8_15,height,full_height])
    (by omega) (by simp [g8_15,leaves,full_leaves]),readCount,
    project _ _ 84 87 m (by decide) lower upper]
  have vals := Prod.mk.inj raw_g8_15
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^153)^(m-84)) % (2^153-1)) vals.1 vals.2

private theorem cost_8_15_84 : cost (tree 8 15) 8 15 84 = 2551451 :=
  evaluated 8 15 84 216753119928143364587235609378816 2551451
    ((counts_g8_15 84 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_8_15_87 : cost (tree 8 15) 8 15 87 = 422565 :=
  evaluated 8 15 87 1308758404254235447439208621244416 422565
    ((counts_g8_15 87 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private def g8_16 : Shape := (full 19)
private def window_g8_16 : ℕ := 0x1f6306000000000000000000000000000000000008d3d6c0000000000000000000000000000000000277c3e80000000000000000000000000000000000af628a000000000000000000000000000000000030691880000000000000000000000

private theorem raw_g8_16 :
    let b : ℕ := 2^161
    let x := b^153
    let z := pack b x (x^(8+1)) g8_16 / x^8
    (z % b^(90+1) % (b-1), z / b^(90+1) % b^(95-90)) =
      (18793937082733727352415553788510208,window_g8_16) := by
  dsimp only
  simp only [g8_16,pack,pack_full]
  decide +kernel

private theorem counts_g8_16 (m : ℕ) (lower : 90≤m) (upper : m≤95) :
    count (tree 8 16) 8 m = (18793937082733727352415553788510208 + window_g8_16 % (2^161)^(m-90)) % (2^161-1) := by
  have shape : tree 8 16 = g8_16 := rfl
  rw [shape,←correct g8_16 8 m 153 (2^161) (by simp [g8_16,height,full_height])
    (by omega) (by simp [g8_16,leaves,full_leaves]),readCount,
    project _ _ 90 95 m (by decide) lower upper]
  have vals := Prod.mk.inj raw_g8_16
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^161)^(m-90)) % (2^161-1)) vals.1 vals.2

private theorem cost_8_16_90 : cost (tree 8 16) 8 16 90 = 7533519 :=
  evaluated 8 16 90 18793937082733727352415553788510208 7533519
    ((counts_g8_16 90 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_8_16_91 : cost (tree 8 16) 8 16 91 = 4103416 :=
  evaluated 8 16 91 34504052289486024292431136726908928 4103416
    ((counts_g8_16 91 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_8_16_93 : cost (tree 8 16) 8 16 93 = 1239612 :=
  evaluated 8 16 93 114216769293927445433176102266667008 1239612
    ((counts_g8_16 93 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_8_16_95 : cost (tree 8 16) 8 16 95 = 383848 :=
  evaluated 8 16 95 368856360913341826384007936050397184 383848
    ((counts_g8_16 95 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private def g8_17 : Shape := (full 20)
private def window_g8_17 : ℕ := 0x6a4cfb0000000000000000000000000000000000001d69ebc000000000000000000000000

private theorem raw_g8_17 :
    let b : ℕ := 2^169
    let x := b^161
    let z := pack b x (x^(8+1)) g8_17 / x^8
    (z % b^(97+1) % (b-1), z / b^(97+1) % b^(99-97)) =
      (2947805273298699152130296026308149248,window_g8_17) := by
  dsimp only
  simp only [g8_17,pack,pack_full]
  decide +kernel

private theorem counts_g8_17 (m : ℕ) (lower : 97≤m) (upper : m≤99) :
    count (tree 8 17) 8 m = (2947805273298699152130296026308149248 + window_g8_17 % (2^169)^(m-97)) % (2^169-1) := by
  have shape : tree 8 17 = g8_17 := rfl
  rw [shape,←correct g8_17 8 m 161 (2^169) (by simp [g8_17,height,full_height])
    (by omega) (by simp [g8_17,leaves,full_leaves]),readCount,
    project _ _ 97 99 m (by decide) lower upper]
  have vals := Prod.mk.inj raw_g8_17
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^169)^(m-97)) % (2^169-1)) vals.1 vals.2

private theorem cost_8_17_97 : cost (tree 8 17) 8 17 97 = 12296129 :=
  evaluated 8 17 97 2947805273298699152130296026308149248 12296129
    ((counts_g8_17 97 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_8_17_99 : cost (tree 8 17) 8 17 99 = 3696006 :=
  evaluated 8 17 99 9806962843648880470563589205220261888 3696006
    ((counts_g8_17 99 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private def g9_13 : Shape := (Shape.fork (Shape.fork (Shape.fork (full 14) (full 13)) (full 14)) (full 15))
private def window_g9_13 : ℕ := 0x0

private theorem raw_g9_13 :
    let b : ℕ := 2^155
    let x := b^154
    let z := pack b x (x^(9+1)) g9_13 / x^9
    (z % b^(83+1) % (b-1), z / b^(83+1) % b^(83-83)) =
      (548413957504506183422573325328384,window_g9_13) := by
  dsimp only
  simp only [g9_13,pack,pack_full]
  decide +kernel

private theorem counts_g9_13 (m : ℕ) (lower : 83≤m) (upper : m≤83) :
    count (tree 9 13) 9 m = (548413957504506183422573325328384 + window_g9_13 % (2^155)^(m-83)) % (2^155-1) := by
  have shape : tree 9 13 = g9_13 := rfl
  rw [shape,←correct g9_13 9 m 154 (2^155) (by simp [g9_13,height,full_height])
    (by omega) (by simp [g9_13,leaves,full_leaves]),readCount,
    project _ _ 83 83 m (by decide) lower upper]
  have vals := Prod.mk.inj raw_g9_13
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^155)^(m-83)) % (2^155-1)) vals.1 vals.2

private theorem cost_9_13_83 : cost (tree 9 13) 9 13 83 = 323303 :=
  evaluated 9 13 83 548413957504506183422573325328384 323303
    ((counts_g9_13 83 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private def g9_15 : Shape := (Shape.fork (Shape.fork (Shape.fork (full 16) (full 15)) (full 16)) (full 17))
private def window_g9_15 : ℕ := 0xf3b4f6e00000000000000000000000000000000000045a898f00000000000000000000000000000000000013c69e4c000000000000000000000000

private theorem raw_g9_15 :
    let b : ℕ := 2^173
    let x := b^172
    let z := pack b x (x^(9+1)) g9_15 / x^9
    (z % b^(98+1) % (b-1), z / b^(98+1) % b^(101-98)) =
      (33413927278535822742450427112393310208,window_g9_15) := by
  dsimp only
  simp only [g9_15,pack,pack_full]
  decide +kernel

private theorem counts_g9_15 (m : ℕ) (lower : 98≤m) (upper : m≤101) :
    count (tree 9 15) 9 m = (33413927278535822742450427112393310208 + window_g9_15 % (2^173)^(m-98)) % (2^173-1) := by
  have shape : tree 9 15 = g9_15 := rfl
  rw [shape,←correct g9_15 9 m 172 (2^173) (by simp [g9_15,height,full_height])
    (by omega) (by simp [g9_15,leaves,full_leaves]),readCount,
    project _ _ 98 101 m (by decide) lower upper]
  have vals := Prod.mk.inj raw_g9_15
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^173)^(m-98)) % (2^173-1)) vals.1 vals.2

private theorem cost_9_15_98 : cost (tree 9 15) 9 15 98 = 1391517 :=
  evaluated 9 15 98 33413927278535822742450427112393310208 1391517
    ((counts_g9_15 98 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_9_15_99 : cost (tree 9 15) 9 15 99 = 778822 :=
  evaluated 9 15 99 59700544618496848246088440305948852224 778822
    ((counts_g9_15 99 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_9_15_100 : cost (tree 9 15) 9 15 100 = 438656 :=
  evaluated 9 15 100 105996614379702750620739076793647005696 438656
    ((counts_g9_15 100 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_9_15_101 : cost (tree 9 15) 9 15 101 = 248666 :=
  evaluated 9 15 101 186982120287238182519463206034908151808 248666
    ((counts_g9_15 101 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private def g10_12 : Shape := (Shape.fork (Shape.fork (full 14) (full 13)) (full 14))
private def window_g10_12 : ℕ := 0x0

private theorem raw_g10_12 :
    let b : ℕ := 2^164
    let x := b^161
    let z := pack b x (x^(10+1)) g10_12 / x^10
    (z % b^(86+1) % (b-1), z / b^(86+1) % b^(86-86)) =
      (27730910993591991167398742008524800,window_g10_12) := by
  dsimp only
  simp only [g10_12,pack,pack_full]
  decide +kernel

private theorem counts_g10_12 (m : ℕ) (lower : 86≤m) (upper : m≤86) :
    count (tree 10 12) 10 m = (27730910993591991167398742008524800 + window_g10_12 % (2^164)^(m-86)) % (2^164-1) := by
  have shape : tree 10 12 = g10_12 := rfl
  rw [shape,←correct g10_12 10 m 161 (2^164) (by simp [g10_12,height,full_height])
    (by omega) (by simp [g10_12,leaves,full_leaves]),readCount,
    project _ _ 86 86 m (by decide) lower upper]
  have vals := Prod.mk.inj raw_g10_12
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^164)^(m-86)) % (2^164-1)) vals.1 vals.2

private theorem cost_10_12_86 : cost (tree 10 12) 10 12 86 = 131946 :=
  evaluated 10 12 86 27730910993591991167398742008524800 131946
    ((counts_g10_12 86 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

/-- Tuples (selected leaves, base depth, final cutoff, rounded trials). -/
def known (k a j L : ℕ) : Bool :=
  ([(7,16,76,8796328),
    (7,17,80,51539556),
    (7,17,82,14480890),
    (7,17,85,2252930),
    (7,18,86,85489469),
    (7,18,88,24228902),
    (7,18,90,7014394),
    (7,18,91,3805294),
    (8,15,84,2551451),
    (8,15,87,422565),
    (8,16,90,7533519),
    (8,16,91,4103416),
    (8,16,93,1239612),
    (8,16,95,383848),
    (8,17,97,12296129),
    (8,17,99,3696006),
    (9,13,83,323303),
    (9,15,98,1391517),
    (9,15,99,778822),
    (9,15,100,438656),
    (9,15,101,248666),
    (10,12,86,131946)] :
    List (ℕ×ℕ×ℕ×ℕ)).contains (k,a,j,L)

theorem work_lower (k a j L m : ℕ) (entry : known k a j L=true)
    (le : m≤j) (live : 0<count (tree k a) k m) :
    L ≤ cost (tree k a) k a m := by
  apply le_trans _ (earlier le live)
  simp only [known,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq] at entry
  rcases entry with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact (cost_7_16_76).ge
  · exact (cost_7_17_80).ge
  · exact (cost_7_17_82).ge
  · exact (cost_7_17_85).ge
  · exact (cost_7_18_86).ge
  · exact (cost_7_18_88).ge
  · exact (cost_7_18_90).ge
  · exact (cost_7_18_91).ge
  · exact (cost_8_15_84).ge
  · exact (cost_8_15_87).ge
  · exact (cost_8_16_90).ge
  · exact (cost_8_16_91).ge
  · exact (cost_8_16_93).ge
  · exact (cost_8_16_95).ge
  · exact (cost_8_17_97).ge
  · exact (cost_8_17_99).ge
  · exact (cost_9_13_83).ge
  · exact (cost_9_15_98).ge
  · exact (cost_9_15_99).ge
  · exact (cost_9_15_100).ge
  · exact (cost_9_15_101).ge
  · exact (cost_10_12_86).ge

end PorsCdfBounds
end

section
namespace SignerLast
open PorsRadix PorsBaseAux PorsModel

def n (high : Bool) := if high then 11 else 15
def data (high : Bool) := if high then SignerContour.rows20 else SignerContour.rows16
def price (k a : ℕ) := 42*(k-1)*(3*2^a-1)+th (k-1)+96*2^a
def token (high : Bool) (i j : ℕ) := SignerContour.field (data high) i j
def sample (observations : List (List (ℕ×ℕ))) (i j : ℕ) :=
  let obs := observations[i]?.getD []
  obs[j]?.getD (0,0)
def atM (high : Bool) (observations : List (List (ℕ×ℕ))) (i m : ℕ) :=
  let d := token high i 0
  let u := token high i 1
  let k := token high i 3
  let a := token high i 4
  let l := token high i 5
  let w := token high i 6
  let start := token high i 7
  let obs := sample observations i (m-start)
  let L := obs.2
  let fixed := 3*(k*2^a)-1
  let maxHyper := 10000000-fixed-2*L
  let minHyper := d*(2^u*(l*w+2)-1+w)
  decide (m≤obs.1 ∧ PorsCdfBounds.known k a obs.1 L=true ∧
    (maxHyper<minHyper ∨ (m≠(k-1)*a-22+19 ∧
       111*price k a+11*(42*maxHyper+(th l-42)*(d*2^u))≤100*(42*fixed+96*L))))
def rowsOK (high : Bool) (obs : List (List (ℕ×ℕ))) :=
  (List.range (n high)).all fun i ↦
    let lo := token high i 7
    let hi := min (token high i 8) ((token high i 3-1)*token high i 4-22+19)
    (List.range (hi+1-lo)).all (fun j ↦ atM high obs i (lo+j))

def evidence16 : List (List (ℕ×ℕ)) := [[(90,7014394),(90,7014394),(90,7014394),(90,7014394),(90,7014394)],[(88,24228902),(88,24228902),(88,24228902)],[(86,85489469)],[(95,383848),(95,383848),(95,383848),(95,383848),(95,383848),(95,383848)],[(93,1239612),(93,1239612),(93,1239612),(93,1239612)],[(91,4103416),(91,4103416)],[(99,3696006),(99,3696006),(99,3696006)],[(97,12296129)],[(100,438656),(100,438656),(100,438656)],[(98,1391517)],[(76,8796328),(76,8796328),(76,8796328)],[(82,14480890),(82,14480890),(82,14480890)],[(84,2551451),(84,2551451)],[(90,7533519)],[(83,323303),(83,323303)]]
def evidence20 : List (List (ℕ×ℕ)) := [[(99,778822),(99,778822)],[(85,2252930),(85,2252930),(85,2252930),(85,2252930),(85,2252930),(85,2252930)],[(82,14480890),(82,14480890),(82,14480890)],[(91,3805294),(91,3805294),(91,3805294),(91,3805294),(91,3805294),(91,3805294)],[(88,24228902),(88,24228902),(88,24228902)],[(87,422565),(87,422565),(87,422565),(87,422565),(87,422565)],[(84,2551451),(84,2551451)],[(93,1239612),(93,1239612),(93,1239612),(93,1239612)],[(90,7533519)],[(99,3696006),(99,3696006),(99,3696006)],[(80,51539556)]]
private theorem cert (high : Bool) : rowsOK high (if high then evidence20 else evidence16)=true := by cases high <;> decide +kernel

theorem lower (high : Bool) (d u k a w l s m : ℕ)
    (hd : 0<d) (hu : 0<u) (hk : 0<k) (ha : 0<a) (hw : 2≤w) (hl : 0<l)
    (full : 2^128≤w^l) (live : 0<Fintype.card (layer w l s))
    (sel : choice (tree k a) d u k a w l s m)
    (budget : signer d u k a w l s (cost (tree k a) k a m)≤10000000)
    (secure : PorsOrder.expectation (if high then 20 else 16) (d*u) k a≤1/(2:ℚ)^128) :
    (if high then 2732 else 2536) ≤ bytes d u k m l := by
  by_contra! cheap
  have reg := SignerContour.residual high d u k a m _ w l s hd hu hk ha sel.1 hl (by omega)
    full live budget secure cheap
  obtain ⟨i,lim,reg⟩ := reg
  change i<n high at lim
  change SignerContour.covered (data high) i d u k a m w l at reg
  obtain ⟨hd',hu',_,hk',ha',hl',hw',mlo,mhi⟩ := reg
  change d=token high i 0 at hd'
  change u=token high i 1 at hu'
  change k=token high i 3 at hk'
  change a=token high i 4 at ha'
  change l=token high i 5 at hl'
  change token high i 6≤w at hw'
  change token high i 7≤m at mlo
  change m≤token high i 8 at mhi
  let first := token high i 7
  let obs := if high then evidence20 else evidence16
  let q := sample obs i (m-first)
  let o := cost (tree k a) k a m
  have row := List.all_eq_true.mp (cert high) i (List.mem_range.mpr lim)
  have last := sel.2.1
  have index : m-first < min (token high i 8) ((token high i 3-1)*token high i 4-22+19)+1-first := by
    rw [←hk',←ha']
    dsimp [first]; omega
  have check := List.all_eq_true.mp row (m-first) (List.mem_range.mpr index)
  change atM high obs i (first+(m-first))=true at check
  rw [show first+(m-first)=m by dsimp [first];omega] at check
  unfold atM at check
  simp only [←hd',←hu',←hk',←ha',←hl',decide_eq_true_eq] at check
  have earlier : m≤q.1 := check.1
  have known : PorsCdfBounds.known k a q.1 q.2=true := check.2.1
  have lookup := PorsCdfBounds.work_lower k a q.1 q.2 m known earlier
    (lt_of_lt_of_le sel.2.2.1 (counts_mono _ _ sel.1))
  change q.2≤o at lookup
  let fixed := 3*(k*2^a)-1
  let hyper := d*(2^u*(l*w+2)-1+attempts w l s)
  have maxH : hyper≤10000000-fixed-2*q.2 := by
    change hyper+fixed+2*o≤10000000 at budget
    omega
  have minH : d*(2^u*(l*token high i 6+2)-1+token high i 6)≤hyper := by
    apply Nat.mul_le_mul_left
    have x:=Nat.mul_le_mul_left (2^u) (Nat.add_le_add_right (Nat.mul_le_mul_left l hw') 2)
    have draws := hw'.trans (radix_le_attempts w l s (by omega) hl live)
    omega
  rcases check.2.2 with impossible|⟨force,failed⟩
  · exact (not_lt_of_ge (minH.trans maxH)) impossible
  · rcases sel.2.2.2.1 with yes|forced
    · have pass := yes.2
      change 100*(42*hyper+(th l-42)*(d*2^u)+42*fixed+96*o) <
        111*(42*hyper+(th l-42)*(d*2^u)+42*(k-1)*(3*2^a-1)+th (k-1)+96*2^a) at pass
      change 111*price k a+11*(42*(10000000-fixed-2*q.2)+(th l-42)*(d*2^u))
        ≤100*(42*fixed+96*q.2) at failed
      unfold price at failed
      omega
    · exact force forced

end SignerLast
end

namespace FS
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
end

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
namespace SignerFors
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

private theorem useCost {B pos nr neg nn : ℕ} (smallB : B≤2732)
    (part : partition pos nr neg nn nr ⟨1,2,1,1⟩=true)
    (cost : ∀ d, 0<d → d≤B/16 → checkD B neg nn d=true)
    (d u k a z w l s : ℕ) (hd : 0<d) (hu : 0<u) (hk : 2≤k) (ha : 0<a)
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
  have ck := List.all_eq_true.mp (cost d hd (by omega)) i (List.mem_range.mpr hi)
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

def boxes16 : ℕ := 82743345444144133634546843200115071364334148052411367723511801790038878443043039371116790343778034675572394319784550439575974545013107658139937846587781276044797933417461469787142539420718237207187136508540078589906002072168347678105993887256700861228327760022246360753
def outside16 : ℕ := 113622788973859615516024244463017171625455224968582046917134171976174992901713804339503735128499221760075417604891341554810244956953403682458555234445491462371167748715418330492469266321218347235509222703379199470172486770399630472960523215881476483991844121413841606584893099604802169726301377572352434994560463551513255746915636281831172392951287868548682974124861257027520510352220696873887206838542560075953446029803857764437174932610320454985148430579688599580642706604104505327816936106168423683414642671873
private theorem part16 : partition boxes16 32 outside16 61 32 ⟨1,2,1,1⟩=true := by decide +kernel
private theorem cost16_0 : (List.range 10).all (fun i ↦ checkD 2536 outside16 61 (i+1))=true := by decide +kernel
private theorem cost16_10 : (List.range 10).all (fun i ↦ checkD 2536 outside16 61 (i+11))=true := by decide +kernel
private theorem cost16_20 : (List.range 10).all (fun i ↦ checkD 2536 outside16 61 (i+21))=true := by decide +kernel
private theorem cost16_30 : (List.range 10).all (fun i ↦ checkD 2536 outside16 61 (i+31))=true := by decide +kernel
private theorem cost16_40 : (List.range 10).all (fun i ↦ checkD 2536 outside16 61 (i+41))=true := by decide +kernel
private theorem cost16_50 : (List.range 10).all (fun i ↦ checkD 2536 outside16 61 (i+51))=true := by decide +kernel
private theorem cost16_60 : (List.range 10).all (fun i ↦ checkD 2536 outside16 61 (i+61))=true := by decide +kernel
private theorem cost16_70 : (List.range 10).all (fun i ↦ checkD 2536 outside16 61 (i+71))=true := by decide +kernel
private theorem cost16_80 : (List.range 10).all (fun i ↦ checkD 2536 outside16 61 (i+81))=true := by decide +kernel
private theorem cost16_90 : (List.range 10).all (fun i ↦ checkD 2536 outside16 61 (i+91))=true := by decide +kernel
private theorem cost16_100 : (List.range 10).all (fun i ↦ checkD 2536 outside16 61 (i+101))=true := by decide +kernel
private theorem cost16_110 : (List.range 10).all (fun i ↦ checkD 2536 outside16 61 (i+111))=true := by decide +kernel
private theorem cost16_120 : (List.range 10).all (fun i ↦ checkD 2536 outside16 61 (i+121))=true := by decide +kernel
private theorem cost16_130 : (List.range 10).all (fun i ↦ checkD 2536 outside16 61 (i+131))=true := by decide +kernel
private theorem cost16_140 : (List.range 10).all (fun i ↦ checkD 2536 outside16 61 (i+141))=true := by decide +kernel
private theorem cost16_150 : (List.range 8).all (fun i ↦ checkD 2536 outside16 61 (i+151))=true := by decide +kernel
private theorem cost16 (d : ℕ) (hd : 0<d) (hh : d≤2536/16) : checkD 2536 outside16 61 d=true := by
  by_cases stop : d≤10
  · have h := List.all_eq_true.mp cost16_0 (d-1) (List.mem_range.mpr (by omega))
    simpa only [show d-1+1=d by omega] using h
  by_cases stop : d≤20
  · have h := List.all_eq_true.mp cost16_10 (d-11) (List.mem_range.mpr (by omega))
    simpa only [show d-11+11=d by omega] using h
  by_cases stop : d≤30
  · have h := List.all_eq_true.mp cost16_20 (d-21) (List.mem_range.mpr (by omega))
    simpa only [show d-21+21=d by omega] using h
  by_cases stop : d≤40
  · have h := List.all_eq_true.mp cost16_30 (d-31) (List.mem_range.mpr (by omega))
    simpa only [show d-31+31=d by omega] using h
  by_cases stop : d≤50
  · have h := List.all_eq_true.mp cost16_40 (d-41) (List.mem_range.mpr (by omega))
    simpa only [show d-41+41=d by omega] using h
  by_cases stop : d≤60
  · have h := List.all_eq_true.mp cost16_50 (d-51) (List.mem_range.mpr (by omega))
    simpa only [show d-51+51=d by omega] using h
  by_cases stop : d≤70
  · have h := List.all_eq_true.mp cost16_60 (d-61) (List.mem_range.mpr (by omega))
    simpa only [show d-61+61=d by omega] using h
  by_cases stop : d≤80
  · have h := List.all_eq_true.mp cost16_70 (d-71) (List.mem_range.mpr (by omega))
    simpa only [show d-71+71=d by omega] using h
  by_cases stop : d≤90
  · have h := List.all_eq_true.mp cost16_80 (d-81) (List.mem_range.mpr (by omega))
    simpa only [show d-81+81=d by omega] using h
  by_cases stop : d≤100
  · have h := List.all_eq_true.mp cost16_90 (d-91) (List.mem_range.mpr (by omega))
    simpa only [show d-91+91=d by omega] using h
  by_cases stop : d≤110
  · have h := List.all_eq_true.mp cost16_100 (d-101) (List.mem_range.mpr (by omega))
    simpa only [show d-101+101=d by omega] using h
  by_cases stop : d≤120
  · have h := List.all_eq_true.mp cost16_110 (d-111) (List.mem_range.mpr (by omega))
    simpa only [show d-111+111=d by omega] using h
  by_cases stop : d≤130
  · have h := List.all_eq_true.mp cost16_120 (d-121) (List.mem_range.mpr (by omega))
    simpa only [show d-121+121=d by omega] using h
  by_cases stop : d≤140
  · have h := List.all_eq_true.mp cost16_130 (d-131) (List.mem_range.mpr (by omega))
    simpa only [show d-131+131=d by omega] using h
  by_cases stop : d≤150
  · have h := List.all_eq_true.mp cost16_140 (d-141) (List.mem_range.mpr (by omega))
    simpa only [show d-141+141=d by omega] using h
  have h := List.all_eq_true.mp cost16_150 (d-151) (List.mem_range.mpr (by omega))
  simpa only [show d-151+151=d by omega] using h
private theorem failures16 (i : ℕ) (hi : i<32) : (2:ℚ)^(ForsRisk.coord boxes16 i 3) < ForsRisk.risk 65536 (ForsRisk.coord boxes16 i 0) (ForsRisk.coord boxes16 i 1) (ForsRisk.coord boxes16 i 2)*2^128 := by
  interval_cases i
  · apply ForsRisk.at_list 16 49 13 6 22 [1] <;> decide +kernel
  · apply ForsRisk.at_list 16 28 69 2 22 [3,4] <;> decide +kernel
  · apply ForsRisk.at_list 16 45 5 19 22 [1] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 40 6 22 [18,19] <;> decide +kernel
  · apply ForsRisk.at_list 16 37 30 3 22 [2] <;> decide +kernel
  · apply ForsRisk.at_list 16 32 10 10 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 16 10 19 12 22 [71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88] <;> decide +kernel
  · apply ForsRisk.at_list 16 28 21 5 22 [2] <;> decide +kernel
  · apply ForsRisk.at_list 16 38 7 14 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 16 12 10 16 22 [19,20,21,22,23,24,25,26,27] <;> decide +kernel
  · apply ForsRisk.at_list 16 23 14 8 22 [2,3] <;> decide +kernel
  · apply ForsRisk.at_list 16 48 75 1 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 16 16 16 9 22 [7,8] <;> decide +kernel
  · apply ForsRisk.at_list 16 27 6 19 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 16 24 8 14 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 11 13 22 [10] <;> decide +kernel
  · apply ForsRisk.at_list 16 50 4 20 22 [1] <;> decide +kernel
  · apply ForsRisk.at_list 16 32 16 6 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 16 13 8 18 22 [13] <;> decide +kernel
  · apply ForsRisk.at_list 16 21 7 17 22 [1,2,3] <;> decide +kernel
  · apply ForsRisk.at_list 16 33 11 9 21 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 16 24 10 11 22 [1,2,3] <;> decide +kernel
  · apply ForsRisk.at_list 16 18 25 6 22 [6,7] <;> decide +kernel
  · apply ForsRisk.at_list 16 16 9 15 20 [2,3,4,5,6,7,8,9] <;> decide +kernel
  · apply ForsRisk.at_list 16 12 17 11 22 [25,26,27,28,29,30] <;> decide +kernel
  · apply ForsRisk.at_list 16 40 13 7 20 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 16 8 10 19 22 [264] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 7 20 22 [7,8,9] <;> decide +kernel
  · apply ForsRisk.at_list 16 14 9 16 21 [7,8,9,10,11] <;> decide +kernel
  · apply ForsRisk.at_list 16 16 11 12 22 [6] <;> decide +kernel
  · apply ForsRisk.at_list 16 19 10 12 22 [3] <;> decide +kernel
  · apply ForsRisk.at_list 16 40 15 6 20 [1,2] <;> decide +kernel
theorem lower16 (d u k a z w l s : ℕ) (hd : 0<d) (hu : 0<u) (hk : 2≤k) (ha : 0<a)
    (hz : a≤z) (hl : 0<l) (cap : 2^128≤w^l) (sg : signer d u k a z w l s≤10000000)
    (sec : ForsRisk.risk 65536 (d*u) k a * 2^128≤(2:ℚ)^z) : 2536≤size d (d*u) k a l := by
  by_contra! cheap
  obtain ⟨i,hi,hh,hk',ha',hz'⟩ := useCost (by decide) part16 cost16 d u k a z w l s hd hu hk ha hz hl cap sg cheap
  exact (not_lt_of_ge sec) (ForsRisk.spread failures16 ⟨i,hi,hh,hk',ha',hz'⟩)

def boxes20 : ℕ := 1263744734782289929662726236138603881333448370463520616395414688397473025657812310493414374572232326425756708564119295866526367048898183690896876653578731309538375386426975814312555366109092809976091056999287897975441737324837060555196174298801183516558
def outside20 : ℕ := 5874177184867517896518015315229313191164243639226309904867718906993658629926766772509235664971811784036216571018866539101863437954315995326264484743846308840326047735229243528906994721916116405338685425559090487481139423099237321346841976711837572579339161839317306596027068637784308843275135786567807301114561436155077324207528819044688156039768933006687505423099029006961095296134759894649535763190763656840208753595773358610032038344388598505129802918550147554725663043316845180371201
private theorem part20 : partition boxes20 30 outside20 58 30 ⟨1,2,1,1⟩=true := by decide +kernel
private theorem cost20_0 : (List.range 10).all (fun i ↦ checkD 2732 outside20 58 (i+1))=true := by decide +kernel
private theorem cost20_10 : (List.range 10).all (fun i ↦ checkD 2732 outside20 58 (i+11))=true := by decide +kernel
private theorem cost20_20 : (List.range 10).all (fun i ↦ checkD 2732 outside20 58 (i+21))=true := by decide +kernel
private theorem cost20_30 : (List.range 10).all (fun i ↦ checkD 2732 outside20 58 (i+31))=true := by decide +kernel
private theorem cost20_40 : (List.range 10).all (fun i ↦ checkD 2732 outside20 58 (i+41))=true := by decide +kernel
private theorem cost20_50 : (List.range 10).all (fun i ↦ checkD 2732 outside20 58 (i+51))=true := by decide +kernel
private theorem cost20_60 : (List.range 10).all (fun i ↦ checkD 2732 outside20 58 (i+61))=true := by decide +kernel
private theorem cost20_70 : (List.range 10).all (fun i ↦ checkD 2732 outside20 58 (i+71))=true := by decide +kernel
private theorem cost20_80 : (List.range 10).all (fun i ↦ checkD 2732 outside20 58 (i+81))=true := by decide +kernel
private theorem cost20_90 : (List.range 10).all (fun i ↦ checkD 2732 outside20 58 (i+91))=true := by decide +kernel
private theorem cost20_100 : (List.range 10).all (fun i ↦ checkD 2732 outside20 58 (i+101))=true := by decide +kernel
private theorem cost20_110 : (List.range 10).all (fun i ↦ checkD 2732 outside20 58 (i+111))=true := by decide +kernel
private theorem cost20_120 : (List.range 10).all (fun i ↦ checkD 2732 outside20 58 (i+121))=true := by decide +kernel
private theorem cost20_130 : (List.range 10).all (fun i ↦ checkD 2732 outside20 58 (i+131))=true := by decide +kernel
private theorem cost20_140 : (List.range 10).all (fun i ↦ checkD 2732 outside20 58 (i+141))=true := by decide +kernel
private theorem cost20_150 : (List.range 10).all (fun i ↦ checkD 2732 outside20 58 (i+151))=true := by decide +kernel
private theorem cost20_160 : (List.range 10).all (fun i ↦ checkD 2732 outside20 58 (i+161))=true := by decide +kernel
private theorem cost20 (d : ℕ) (hd : 0<d) (hh : d≤2732/16) : checkD 2732 outside20 58 d=true := by
  by_cases stop : d≤10
  · have h := List.all_eq_true.mp cost20_0 (d-1) (List.mem_range.mpr (by omega))
    simpa only [show d-1+1=d by omega] using h
  by_cases stop : d≤20
  · have h := List.all_eq_true.mp cost20_10 (d-11) (List.mem_range.mpr (by omega))
    simpa only [show d-11+11=d by omega] using h
  by_cases stop : d≤30
  · have h := List.all_eq_true.mp cost20_20 (d-21) (List.mem_range.mpr (by omega))
    simpa only [show d-21+21=d by omega] using h
  by_cases stop : d≤40
  · have h := List.all_eq_true.mp cost20_30 (d-31) (List.mem_range.mpr (by omega))
    simpa only [show d-31+31=d by omega] using h
  by_cases stop : d≤50
  · have h := List.all_eq_true.mp cost20_40 (d-41) (List.mem_range.mpr (by omega))
    simpa only [show d-41+41=d by omega] using h
  by_cases stop : d≤60
  · have h := List.all_eq_true.mp cost20_50 (d-51) (List.mem_range.mpr (by omega))
    simpa only [show d-51+51=d by omega] using h
  by_cases stop : d≤70
  · have h := List.all_eq_true.mp cost20_60 (d-61) (List.mem_range.mpr (by omega))
    simpa only [show d-61+61=d by omega] using h
  by_cases stop : d≤80
  · have h := List.all_eq_true.mp cost20_70 (d-71) (List.mem_range.mpr (by omega))
    simpa only [show d-71+71=d by omega] using h
  by_cases stop : d≤90
  · have h := List.all_eq_true.mp cost20_80 (d-81) (List.mem_range.mpr (by omega))
    simpa only [show d-81+81=d by omega] using h
  by_cases stop : d≤100
  · have h := List.all_eq_true.mp cost20_90 (d-91) (List.mem_range.mpr (by omega))
    simpa only [show d-91+91=d by omega] using h
  by_cases stop : d≤110
  · have h := List.all_eq_true.mp cost20_100 (d-101) (List.mem_range.mpr (by omega))
    simpa only [show d-101+101=d by omega] using h
  by_cases stop : d≤120
  · have h := List.all_eq_true.mp cost20_110 (d-111) (List.mem_range.mpr (by omega))
    simpa only [show d-111+111=d by omega] using h
  by_cases stop : d≤130
  · have h := List.all_eq_true.mp cost20_120 (d-121) (List.mem_range.mpr (by omega))
    simpa only [show d-121+121=d by omega] using h
  by_cases stop : d≤140
  · have h := List.all_eq_true.mp cost20_130 (d-131) (List.mem_range.mpr (by omega))
    simpa only [show d-131+131=d by omega] using h
  by_cases stop : d≤150
  · have h := List.all_eq_true.mp cost20_140 (d-141) (List.mem_range.mpr (by omega))
    simpa only [show d-141+141=d by omega] using h
  by_cases stop : d≤160
  · have h := List.all_eq_true.mp cost20_150 (d-151) (List.mem_range.mpr (by omega))
    simpa only [show d-151+151=d by omega] using h
  have h := List.all_eq_true.mp cost20_160 (d-161) (List.mem_range.mpr (by omega))
  simpa only [show d-161+161=d by omega] using h
private theorem failures20 (i : ℕ) (hi : i<30) : (2:ℚ)^(ForsRisk.coord boxes20 i 3) < ForsRisk.risk 1048576 (ForsRisk.coord boxes20 i 0) (ForsRisk.coord boxes20 i 1) (ForsRisk.coord boxes20 i 2)*2^128 := by
  interval_cases i
  · apply ForsRisk.at_list 20 14 79 7 22 [94,95,96,97,98,99,100,101,102,103,104] <;> decide +kernel
  · apply ForsRisk.at_list 20 50 16 5 22 [1] <;> decide +kernel
  · apply ForsRisk.at_list 20 49 5 19 22 [1] <;> decide +kernel
  · apply ForsRisk.at_list 20 36 57 2 22 [2,3] <;> decide +kernel
  · apply ForsRisk.at_list 20 36 11 9 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 20 12 18 14 22 [271,272] <;> decide +kernel
  · apply ForsRisk.at_list 20 30 29 4 22 [3] <;> decide +kernel
  · apply ForsRisk.at_list 20 42 7 14 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 20 22 20 7 22 [5,6] <;> decide +kernel
  · apply ForsRisk.at_list 20 16 10 16 22 [19,20,21,22,23,24,25,26,27] <;> decide +kernel
  · apply ForsRisk.at_list 20 49 81 1 22 [2] <;> decide +kernel
  · apply ForsRisk.at_list 20 18 14 11 22 [11,12,13] <;> decide +kernel
  · apply ForsRisk.at_list 20 30 9 12 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 20 30 13 8 22 [2] <;> decide +kernel
  · apply ForsRisk.at_list 20 56 4 20 22 [1] <;> decide +kernel
  · apply ForsRisk.at_list 20 31 6 19 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 20 36 34 3 22 [2] <;> decide +kernel
  · apply ForsRisk.at_list 20 19 8 17 22 [5,6,7] <;> decide +kernel
  · apply ForsRisk.at_list 20 12 11 18 22 [265] <;> decide +kernel
  · apply ForsRisk.at_list 20 21 12 11 21 [4,5,6] <;> decide +kernel
  · apply ForsRisk.at_list 20 22 7 18 21 [2,3] <;> decide +kernel
  · apply ForsRisk.at_list 20 24 8 15 21 [2,3] <;> decide +kernel
  · apply ForsRisk.at_list 20 24 22 6 22 [4,5] <;> decide +kernel
  · apply ForsRisk.at_list 20 48 14 6 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 20 16 15 12 21 [23,24,25,26,27,28,29,30] <;> decide +kernel
  · apply ForsRisk.at_list 20 23 10 12 22 [3] <;> decide +kernel
  · apply ForsRisk.at_list 20 21 9 14 22 [4] <;> decide +kernel
  · apply ForsRisk.at_list 20 36 10 10 22 [1,2] <;> decide +kernel
  · apply ForsRisk.at_list 20 54 19 4 21 [1] <;> decide +kernel
  · apply ForsRisk.at_list 20 24 15 8 22 [3] <;> decide +kernel
theorem lower20 (d u k a z w l s : ℕ) (hd : 0<d) (hu : 0<u) (hk : 2≤k) (ha : 0<a)
    (hz : a≤z) (hl : 0<l) (cap : 2^128≤w^l) (sg : signer d u k a z w l s≤10000000)
    (sec : ForsRisk.risk 1048576 (d*u) k a * 2^128≤(2:ℚ)^z) : 2732≤size d (d*u) k a l := by
  by_contra! cheap
  obtain ⟨i,hi,hh,hk',ha',hz'⟩ := useCost (by decide) part20 cost20 d u k a z w l s hd hu hk ha hz hl cap sg cheap
  exact (not_lt_of_ge sec) (ForsRisk.spread failures20 ⟨i,hi,hh,hk',ha',hz'⟩)
end SignerFors
end
end FS

section
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
open PorsOctopus PorsCdf PorsCapacity PorsBaseAux PorsModel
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


open Finset PorsMonotone
namespace ExactTen
def falling (r : ℚ) : ℕ → ℚ
  | 0 => 1
  | j+1 => (r-j)*falling r j

theorem falling_cast (n j : ℕ) (h : j≤n) : (n.descFactorial j : ℚ) = falling n j := by
  induction j with
  | zero => simp [falling]
  | succ j ih =>
    simp only [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by omega : j≤n),falling,ih (by omega)]

theorem choose_falling (n j : ℕ) (h : j≤n) :
    (n.choose j : ℚ) = falling n j/(j.factorial:ℚ) := by
  apply (eq_div_iff (by positivity : (j.factorial:ℚ)≠0)).2
  rw [← falling_cast _ _ h]
  exact_mod_cast ((Nat.mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose n j).symm)

def poly (r : ℕ) : ℚ := (r.choose 1:ℚ)*1 + (r.choose 2:ℚ)*184754 + (r.choose 3:ℚ)*29490750 + (r.choose 4:ℚ)*728589000 + (r.choose 5:ℚ)*6332578125 + (r.choose 6:ℚ)*25877137500 + (r.choose 7:ℚ)*56043750000 + (r.choose 8:ℚ)*66300000000 + (r.choose 9:ℚ)*40500000000 + (r.choose 10:ℚ)*10000000000

theorem identity (r : ℕ) : ((r*10).choose 10:ℚ) = poly r := by
  by_cases hr : r<10
  · interval_cases r <;> simp only [poly,Nat.choose_eq_descFactorial_div_factorial] <;> decide +kernel
  unfold poly
  rw [choose_falling (r*10) 10 (by omega),choose_falling r 1 (by omega),choose_falling r 2 (by omega),choose_falling r 3 (by omega),choose_falling r 4 (by omega),choose_falling r 5 (by omega),choose_falling r 6 (by omega),choose_falling r 7 (by omega),choose_falling r 8 (by omega),choose_falling r 9 (by omega),choose_falling r 10 (by omega)]
  norm_num [falling,Nat.factorial]
  ring

private theorem avg_add (q : ℕ) (p : ℚ) (f g : ℕ → ℚ) :
    average q p (fun r ↦ f r+g r)=average q p f+average q p g := by
  simp only [average,mul_add,sum_add_distrib]
private theorem avg_scale (q : ℕ) (p c : ℚ) (f : ℕ → ℚ) :
    average q p (fun r ↦ f r*c)=average q p f*c := by
  unfold average
  rw [sum_mul]
  apply sum_congr rfl
  intro r _
  ring
def expectation (q : ℕ) (p : ℚ) := ((q.choose 1:ℚ)*p^1)*1 + ((q.choose 2:ℚ)*p^2)*184754 + ((q.choose 3:ℚ)*p^3)*29490750 + ((q.choose 4:ℚ)*p^4)*728589000 + ((q.choose 5:ℚ)*p^5)*6332578125 + ((q.choose 6:ℚ)*p^6)*25877137500 + ((q.choose 7:ℚ)*p^7)*56043750000 + ((q.choose 8:ℚ)*p^8)*66300000000 + ((q.choose 9:ℚ)*p^9)*40500000000 + ((q.choose 10:ℚ)*p^10)*10000000000

theorem mean (q : ℕ) (p : ℚ) : average q p (fun r ↦ ((r*10).choose 10:ℚ))=expectation q p := by
  simp_rw [identity]
  unfold poly expectation
  simp only [avg_add,avg_scale,GasMoment.chooseMoment]

theorem safe : let p := 1/(2:ℚ)^27
    let t := 10*2^12
    average 1048576 p (fun r ↦ ((min (r*10) t).choose 10:ℚ))/(t.choose 10)≤1/(2:ℚ)^128 := by
  intro p t
  have order := pointwise (by norm_num [p] : 0≤p) (by norm_num [p] : p≤1) 1048576
    (f:=fun r ↦ ((min (r*10) t).choose 10:ℚ)) (g:=fun r ↦ ((r*10).choose 10:ℚ))
    (fun r ↦ by exact_mod_cast Nat.choose_le_choose 10 (min_le_left (r*10) t))
  rw [mean] at order
  apply (div_le_div_of_nonneg_right order (by positivity)).trans
  simp only [expectation,p,t,Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel
end ExactTen

namespace SignerUpper

open PorsOctopus PorsCdf PorsCapacity PorsBaseAux PorsModel PorsRadix

private def test (d u k a w l c f : ℕ) : Prop :=
  let grind := (w^l+c-1)/c
  let g := 42*(d*(2^u*(l*w+2)-1+grind))+(th l-42)*(d*2^u)
  let trials := (binom (k*2^a) k+f-1)/f
  0<f ∧ 100*(g+42*(3*(k*2^a)-1)+96*trials) <
    111*(g+42*(k-1)*(3*2^a-1)+th (k-1)+96*2^a)

private theorem test_eq (d u k a w l s m c f : ℕ)
    (word : Fintype.card (layer w l s)=c) (cdf : count (tree k a) k m=f) :
    accepts (tree k a) d u k a w l s m ↔ test d u k a w l c f := by
  simp only [accepts,cost,gas,attempts,test,word,cdf]

private theorem accepts_mono (d u k a w l s i j : ℕ) (le : i≤j)
    (ok : accepts (tree k a) d u k a w l s i) : accepts (tree k a) d u k a w l s j := by
  have e := PorsCdfBounds.earlier le ok.1
  exact ⟨ok.1.trans_le (counts_mono _ _ le),by have := ok.2;omega⟩

private theorem choose_cutoff (d u k a w l s m : ℕ)
    (lo : (k-1)*a-22≤m) (hi : m≤(k-1)*a-22+19)
    (live : 0<count (tree k a) k ((k-1)*a-22))
    (accepted : accepts (tree k a) d u k a w l s m)
    (prior : m=(k-1)*a-22 ∨ ¬accepts (tree k a) d u k a w l s (m-1)) :
    choice (tree k a) d u k a w l s m := by
  refine ⟨lo,hi,live,Or.inl accepted,?_⟩
  intro j jlo jhi good
  rcases prior with eq | bad
  · omega
  · exact bad (accepts_mono _ _ _ _ _ _ _ _ _ (by omega) good)

private theorem c16First : count (tree 9 15) 9 98=33413927278535822742450427112393310208 :=
  (PorsCdfBounds.counts_g9_15 98 (by decide) (by decide)).trans (by decide +kernel)

private theorem c16Prior : count (tree 9 15) 9 100=105996614379702750620739076793647005696 :=
  (PorsCdfBounds.counts_g9_15 100 (by decide) (by decide)).trans (by decide +kernel)

private theorem c16Final : count (tree 9 15) 9 101=186982120287238182519463206034908151808 :=
  (PorsCdfBounds.counts_g9_15 101 (by decide) (by decide)).trans (by decide +kernel)

private theorem c20 : count (tree 10 12) 10 86=27730910993591991167398742008524800 :=
  (PorsCdfBounds.counts_g10_12 86 (by decide) (by decide)).trans (by decide +kernel)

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

private theorem words16 : Fintype.card (layer 566 14 5809)=1990470500969033266717254457180500 :=
  (GasWitness.wordValue 566 14 5809 (by decide)).trans (by
    rw [geometric _ _ (by decide)]
    decide +kernel)

private theorem words20 : Fintype.card (layer 371 15 4161)=989093903675973842679601758556900 :=
  (GasWitness.wordValue 371 15 4161 (by decide)).trans (by
    rw [geometric _ _ (by decide)]
    decide +kernel)

private theorem risk16 : PorsOrder.expectation 16 (2*9) 9 15≤1/(2:ℚ)^128 := by
  apply (GasMoment.pors_upper (2^16) 18 9 15).trans
  simp only [GasMoment.moment,Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

private theorem risk20 : PorsOrder.expectation 20 (3*9) 10 12≤1/(2:ℚ)^128 := ExactTen.safe

/-- The canonical PORS signing profile, with the exact clipped risk and the signer limit. -/
def fits (p d u k a w l s m B : ℕ) : Prop :=
  0<d ∧ 0<u ∧ 0<k ∧ 0<a ∧ 2≤w ∧ 0<l ∧ 2^128≤w^l ∧
  0<Fintype.card (layer w l s) ∧ choice (tree k a) d u k a w l s m ∧
  signer d u k a w l s (cost (tree k a) k a m)≤10000000 ∧
  PorsOrder.expectation p (d*u) k a≤1/(2:ℚ)^128 ∧ bytes d u k m l=B

private theorem signer_value (d u k a w l s m o c : ℕ)
    (hc : Fintype.card (layer w l s)=c) (ho : cost (tree k a) k a m=o) :
    signer d u k a w l s (cost (tree k a) k a m) =
      d*(2^u*(l*w+2)-1+(w^l+c-1)/c)+(3*(k*2^a)-1)+2*o := by
  unfold signer attempts
  rw [hc,ho]

theorem sign16 : signer 2 9 9 15 566 14 5809 (cost (tree 9 15) 9 15 101)=9846229 := by
  exact (signer_value 2 9 9 15 566 14 5809 101 _ _ words16 PorsCdfBounds.cost_9_15_101).trans
    (by decide +kernel)

theorem sign20 : signer 3 9 10 12 371 15 4161 (cost (tree 10 12) 10 12 86)=9990836 := by
  exact (signer_value 3 9 10 12 371 15 4161 86 _ _ words20 PorsCdfBounds.cost_10_12_86).trans
    (by decide +kernel)

theorem at16 : fits 16 2 9 9 15 566 14 5809 101 2536 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by rw [words16];decide,?_,by rw [sign16];decide,risk16,by decide⟩
  apply choose_cutoff _ _ _ _ _ _ _ _ (by decide) (by decide) (by rw [c16First];decide)
  · apply (test_eq _ _ _ _ _ _ _ _ _ _ words16 c16Final).mpr
    simp only [test];decide +kernel
  · apply Or.inr
    apply mt (test_eq _ _ _ _ _ _ _ _ _ _ words16 c16Prior).mp
    simp only [test];decide +kernel

theorem at20 : fits 20 3 9 10 12 371 15 4161 86 2732 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by rw [words20];decide,?_,by rw [sign20];decide,risk20,by decide⟩
  apply choose_cutoff _ _ _ _ _ _ _ _ (by decide) (by decide) (by rw [c20];decide)
  · apply (test_eq _ _ _ _ _ _ _ _ _ _ words20 c20).mpr
    simp only [test];decide +kernel
  · exact Or.inl (by decide)

theorem attain (p : ℕ) (regime : p=16 ∨ p=20) :
    ∃ d u k a w l s m, fits p d u k a w l s m (if p=16 then 2536 else 2732) := by
  rcases regime with rfl | rfl
  · exact ⟨2,9,9,15,566,14,5809,101,at16⟩
  · exact ⟨3,9,10,12,371,15,4161,86,at20⟩

end SignerUpper

#print axioms SignerUpper.attain

end

namespace SignerBytes

def pors (p b : ℕ) : Prop :=
  ∃ d u k a w l s m, SignerUpper.fits p d u k a w l s m b

def fors (p b : ℕ) : Prop :=
  ∃ d u k a z w l s : ℕ, 0<d ∧ 0<u ∧ 0<k ∧ 0<a ∧ a≤z ∧ 2≤w ∧ 0<l ∧
    2^128≤w^l ∧ 0<Fintype.card (FS.PorsRadix.layer w l s) ∧
    FS.SignerFors.signer d u k a z w l s≤10000000 ∧
    FS.ForsRisk.risk (2^p) (d*u) k a*2^128≤(2:ℚ)^z ∧ FS.SignerFors.size d (d*u) k a l=b

private theorem total (q : ℕ) (prob : ℚ) :
    FS.PorsMonotone.average q prob (fun _ ↦ 1)=1 := by
  induction q with
  | zero => simp [FS.PorsMonotone.average,FS.PorsMonotone.mass]
  | succ q ih => rw [FS.PorsMonotone.avg_step,ih]; ring

/-- Exact minimum bytes for the study's full-word regime with a signer budget of ten
    million hashes and unrestricted verifier work. All positive layer counts are allowed. -/
theorem minima (p : ℕ) (regime : p=16 ∨ p=20) :
    IsLeast {b : ℕ | pors p b ∨ fors p b} (if p=16 then 2536 else 2732) := by
  refine ⟨Or.inl (SignerUpper.attain p regime),?_⟩
  intro b good
  rcases good with hg|hg
  · obtain ⟨d,u,k,a,w,l,s,m,hd,hu,hk,ha,hw,hl,cap,live,sel,sg,risk,rfl⟩ := hg
    rcases regime with rfl|rfl
    · exact SignerLast.lower false d u k a w l s m hd hu hk ha hw hl cap live sel sg risk
    · exact SignerLast.lower true d u k a w l s m hd hu hk ha hw hl cap live sel sg risk
  · obtain ⟨d,u,k,a,z,w,l,s,hd,hu,hk,ha,hz,hw,hl,cap,live,sg,risk,rfl⟩ := hg
    by_cases two : 2≤k
    · rcases regime with rfl|rfl
      · exact FS.SignerFors.lower16 d u k a z w l s hd hu two ha hz hl cap sg risk
      · exact FS.SignerFors.lower20 d u k a z w l s hd hu two ha hz hl cap sg risk
    · have eq : k=1 := by omega
      subst k
      have one : FS.ForsRisk.risk (2^p) (d*u) 1 a=1 := by
        unfold FS.ForsRisk.risk
        simp only [Nat.sub_self,pow_zero]
        exact total ..
      rw [one,one_mul] at risk
      have budget : 2^z ≤10000000 := by unfold FS.SignerFors.signer at sg; omega
      have tooSmall : (2:ℚ)^z ≤10000000 := by exact_mod_cast budget
      have impossible : ¬(2:ℚ)^128≤10000000 := by norm_num
      exact (impossible (risk.trans tooSmall)).elim

end SignerBytes
