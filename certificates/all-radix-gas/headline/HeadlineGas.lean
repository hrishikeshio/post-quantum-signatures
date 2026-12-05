import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Sym.Card
import Mathlib.Tactic

namespace SourceModel

namespace GFors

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
namespace GasContour
def execLow (H : ℕ) := (3611758115183245000+19420418848167540*(H+1)+49999999999999)/100000000000000
def gasLow (B H : ℕ) := max (40*B) (16*B+execLow H)
def hashLimit (G B : ℕ) := ((G-16*B)*100000000000000-3611758115183245000-50000000000000)/19420418848167540-1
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

private theorem hash_ok {G B b H : ℕ} (small : gasLow B H<G) (hb : b≤B) :
    H ≤ hashLimit G b := by
  have s := lt_of_le_of_lt (le_max_right _ _) small
  change 16*B+(3611758115183245000+19420418848167540*(H+1)+49999999999999)/100000000000000 < G at s
  unfold hashLimit
  omega

private theorem fit {G d u k a z w l s D U H K A Z W : ℕ}
    (hd : 0<D) (lowD : D≤d) (lowU : U≤u) (lowH : H≤d*u) (lowK : K≤k)
    (lowA : A≤a) (lowZ : Z≤z) (lowW : W≤w) (hl : 0<l) (hw : 0<w)
    (live : 0<Fintype.card (layer w l s)) (sg : sign d u k a z w l s≤10000000)
    (sm : gasLow (size d (d*u) k a l) (verify d u k a w l s)<G) :
    gate G D U H K A Z l W = true ∧ (w-1)*l-s≤maxD G D H K A l := by
  let v:=(w-1)*l-s
  let g:=attempts w l s
  let f:=fixed D U K A Z l W
  have ne : nodes K A ≤ nodes k a := Nat.mul_le_mul (by omega) (by omega)
  have sz : size D H K A l ≤ size d (d*u) k a l := by
    have dl := Nat.mul_le_mul_right l lowD
    unfold size
    omega
  have B := lt_of_le_of_lt (le_max_left _ _) sm
  change 40*size d (d*u) k a l < G at B
  have hh := hash_ok sm sz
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
end GasContour

namespace GasContour
def roots : ℕ := 115588921703476614983852299649642115063051904501145569411840609656140756259287548202637155143117005322098485877208957426460541614582052079690741605449755225304901303685217202930866241525921417340230648297145989263149452427089050093715373666690529938397919254874403450220577007065304272943274600067902933344349739250880706598219288141716349551607486782856537306092507582737754801713306053739583716194004137404355524467994319339924919809210478876706160564201998390469698833961271111078828636171861631324447846487966670261504576950263511004617643273235959257233400824306220076026716155490174078058639510070437032133436002332249679078345600817906859274618963873994053784643438427565812418674875708951062782912698655359186900304658728806564337569455931916718529941753525466546076009662543529777973446263328070859317262649732254020871787928408429916494087431540508988390383588709467611880867884829553593566953856201539092307552446902706791701172858796632545886490343130042015376179742528544813848961037775321481602357661958494395053642046469953065658595618246400243595963955999114113273343557335338430247987418623681428001462451411336261489736956148233196689626604317519907020985962438319146207857757245641531609268605881777337309937725694499846398422418265581309304072322550707398649845643061486643149106055037850738506414175840792157617114403531616132117235470349676576605384209969578287030133228833888275624539908164038303641619070273620467937775775290118031728395017169352040687406480066115909487567231380481002767427849277938994921581719786894433440624451947269895844434487689607979393477407837073735075102470112810824321567171394204393455624706550483667777
def boxes16 : ℕ := 87287534637540086773468898322863920540701163255528602761665549548346630740544536704135759306804822790204853123654582782447768899622259347714144893640674708027535472027875600138146496021562430029419962625321708143464986657858989195445492351376078058752386981951048853519
def neg16 : ℕ := 1131316275550680286019467962946539677534945825739973585461149686013976752223940991359131722590572681303144150823081089850304757368764751327224927679329792034484082654838422280941373926097660151383705058962633038806102923645550766827464915518378537313386829795288239297282470451871688477772096855809612731117013292037657048229638343692628381303196460718935872940099571259957135552660400242878448418700800608370155596178142103920787739121893961918345920769
def rows16 : ℕ := 1105629950870889480592137549707390964473477175483469612287767409994470934145
def boxes20 : ℕ := 24798418807061965865057035463097657706699984998703980256684049348545428094453284453128480949528422964638815653662084326659707868668601849295509015875052514918321551023683260545850571187434785542853374815420195124392376034982773843863255401074298024060452984048970112432314226027890089882619695535753595749332346437618772820010925101579815325692833525338209391407903042993786133278669246371405220245080838798827669145353111949016650649927848475047281914256
def neg20 : ℕ := 15905294997171685640143337820722261179219869465671136146554833595768508841263197127094379859213318545126160605595964217278245771719959792982072796285510701096499763968441114685118233872032646216464397902213703342637156998730391211461552284636009350947621242552801374390745135135668847978986943559895548304397030826527799982927479270785939178656960406449545392907173123998295612587038556857151743937251386506060741922459389630548033999333331100596629806851769150757741018118171562001422128244357941815241654532299470334568373258530768354488932019035530107423487515665616468127450570522623124317061507532778257793281
def rows20 : ℕ := 5185926337565959227892236960060087056178287322647393180622109971780237324065297553978910555744119442116962355001652705036100791373808314659317961476432822175767747748315182652182351719641071885461534670218321098469319665413761945280098595167939006608919005600286082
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
    (cost : ∀ D, 0<D → D≤5 → checkCost G D neg nn rows rn=true)
    (d u k a z w l s : ℕ) (hd : 0<d) (hu : 0<u) (hk : 2≤k) (ha : 0<a)
    (hz : a≤z) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l)
    (live : 0<Fintype.card (layer w l s)) (sg : sign d u k a z w l s≤10000000)
    (sm : gasLow (size d (d*u) k a l) (verify d u k a w l s)<G) :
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
  have B := lt_of_le_of_lt (le_max_left _ _) sm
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
    fit dpos dlow (hh p pp) pp.1 pp.2.1 pp.2.2.1 pp.2.2.2 wmin hl hw live sg sm
  have ct:=List.all_eq_true.mp (cost D dpos dhigh) i (List.mem_range.mpr hi)
  have yes:=List.all_eq_true.mp ct (l-1) (List.mem_range.mpr (by omega))
  rw [show l-1+1=l by omega] at yes
  obtain ⟨j,hj,hit⟩ := last_ok x cl (fun p pp ↦ (ff p pp).1) 4 _ ins yes
  rcases hit with ⟨sd,dd,uu,kk,aa,zm,zM,ls,ww,vv⟩
  have vv' := (ff x ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩).2
  have eq := smallD sd
  rw [eq] at sd dd uu
  exact Or.inr ⟨j,hj,sd,dd,uu,kk,aa,zm,zM,ls,ww.trans wmin,vv'.trans vv⟩
private theorem part16 : partition boxes16 32 neg16 54 32 ⟨1,2,1,1⟩=true := by decide +kernel
private theorem cost16_1 : checkCost 134547 1 neg16 54 rows16 4=true := by decide +kernel
private theorem cost16_2 : checkCost 134547 2 neg16 54 rows16 4=true := by decide +kernel
private theorem cost16_3 : checkCost 134547 3 neg16 54 rows16 4=true := by decide +kernel
private theorem cost16_4 : checkCost 134547 4 neg16 54 rows16 4=true := by decide +kernel
private theorem cost16_5 : checkCost 134547 5 neg16 54 rows16 4=true := by decide +kernel
private theorem cost16 (D : ℕ) (hl : 0<D) (hh : D≤5) : checkCost 134547 D neg16 54 rows16 4=true := by
  interval_cases D
  · exact cost16_1
  · exact cost16_2
  · exact cost16_3
  · exact cost16_4
  · exact cost16_5
private theorem part20 : partition boxes20 54 neg20 73 54 ⟨1,2,1,1⟩=true := by decide +kernel
private theorem cost20_1 : checkCost 153705 1 neg20 73 rows20 14=true := by decide +kernel
private theorem cost20_2 : checkCost 153705 2 neg20 73 rows20 14=true := by decide +kernel
private theorem cost20_3 : checkCost 153705 3 neg20 73 rows20 14=true := by decide +kernel
private theorem cost20_4 : checkCost 153705 4 neg20 73 rows20 14=true := by decide +kernel
private theorem cost20_5 : checkCost 153705 5 neg20 73 rows20 14=true := by decide +kernel
private theorem cost20 (D : ℕ) (hl : 0<D) (hh : D≤5) : checkCost 153705 D neg20 73 rows20 14=true := by
  interval_cases D
  · exact cost20_1
  · exact cost20_2
  · exact cost20_3
  · exact cost20_4
  · exact cost20_5

theorem geometry (high : Bool) (d u k a z w l s : ℕ) (hd : 0<d) (hu : 0<u)
    (hk : 2≤k) (ha : 0<a) (hz : a≤z) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l)
    (live : 0<Fintype.card (layer w l s)) (sg : sign d u k a z w l s≤10000000)
    (sm : gasLow (size d (d*u) k a l) (verify d u k a w l s)<(if high then 153705 else 134547)) :
    covers (if high then boxes20 else boxes16) (if high then 54 else 32) ⟨d*u,k,a,z⟩ ∨
    ∃ i<(if high then 14 else 4), row (if high then rows20 else rows16) i d l ⟨d*u,k,a,z⟩ w ((w-1)*l-s) := by
  cases high
  · exact useTables (by decide) part16 cost16 d u k a z w l s hd hu hk ha hz hl hw cap live sg sm
  · exact useTables (by decide) part20 cost20 d u k a z w l s hd hu hk ha hz hl hw cap live sg sm
end GasContour

open PorsRadix
namespace GasFixed
def execLow (H : ℕ) := (3611758115183245000+19420418848167540*(H+1)+49999999999999)/100000000000000
def gasLow (B H : ℕ) := max (40*B) (16*B+execLow H)
def hashLimit (G B : ℕ) := ((G-16*B)*100000000000000-3611758115183245000-50000000000000)/19420418848167540-1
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

private theorem hash_ok {G B b H : ℕ} (small : gasLow B H<G) (hb : b≤B) :
    H ≤ hashLimit G b := by
  have s := lt_of_le_of_lt (le_max_right _ _) small
  change 16*B+(3611758115183245000+19420418848167540*(H+1)+49999999999999)/100000000000000 < G at s
  unfold hashLimit
  omega

private theorem fit {G d u k a z w l s D U H K A Z W : ℕ}
    (hd : 0<D) (lowD : D≤d) (lowU : U≤u) (lowH : H≤d*u) (lowK : K≤k)
    (lowA : A≤a) (lowZ : Z≤z) (lowW : W≤w) (hl : 0<l) (hw : 0<w)
    (live : 0<Fintype.card (layer w l s)) (sg : sign d u k a z w l s≤10000000)
    (sm : gasLow (size d (d*u) k a l) (verify d u k a w l s)<G) :
    gate G D U H K A Z l W = true ∧ (w-1)*l-s≤maxD G D H K A l := by
  let v:=(w-1)*l-s
  let g:=attempts w l s
  let f:=fixed D U K A Z l W
  have ne : nodes K A ≤ nodes k a := Nat.mul_le_mul (by omega) (by omega)
  have sz : size D H K A l ≤ size d (d*u) k a l := by
    have dl := Nat.mul_le_mul_right l lowD
    unfold size
    omega
  have B := lt_of_le_of_lt (le_max_left _ _) sm
  change 40*size d (d*u) k a l < G at B
  have hh := hash_ok sm sz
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
end GasFixed

namespace GasFixed
def roots : ℕ := 115588921703476614983852299649642115063051904501145569411840609656140756259287548202637155143117005322098485877208957426460541614582052079690741605449755225304901303685217202930866241525921417340230648297145989263149452427089050093715373666690529938397919254874403450220577007065304272943274600067902933344349739250880706598219288141716349551607486782856537306092507582737754801713306053739583716194004137404355524467994319339924919809210478876706160564201998390469698833961271111078828636171861631324447846487966670261504576950263511004617643273235959257233400824306220076026716155490174078058639510070437032133436002332249679078345600817906859274618963873994053784643438427565812418674875708951062782912698655359186900304658728806564337569455931916718529941753525466546076009662543529777973446263328070859317262649732254020871787928408429916494087431540508988390383588709467611880867884829553593566953856201539092307552446902706791701172858796632545886490343130042015376179742528544813848961037775321481602357661958494395053642046469953065658595618246400243595963955999114113273343557335338430247987418623681428001462451411336261489736956148233196689626604317519907020985962438319146207857757245641531609268605881777337309937725694499846398422418265581309304072322550707398649845643061486643149106055037850738506414175840792157617114403531616132117235470349676576605384209969578287030133228833888275624539908164038303641619070273620467937775775290118031728395017169352040687406480066115909487567231380481002767427849277938994921581719786894433440624451947269895844434487689607979393477407837073735075102470112810824321567171394204393455624706550483667777
def boxes16 : ℕ := 241460715350554704632025841560356451546396256795963961518101212952562508229604600927700252992458310270185284634166092902421522503783984189799806514812757192017934513637472059820311861496521640712703727477141735407865481232421538588916777964142090953510683247563513584641420651721386713837283343
def neg16 : ℕ := 113622197704485944725966337113018472108779733344030068060213007036451704584584461428285017323262378199740705759219637619004435087094096801226234183864109742859469791022480179025961339069156426536697534578083505709545568796665085788976743558422810556507716767049919729993327786784299662089895308291239642303337373177291560587564732966481630983739290163922862868681062493500220418121026155304995715265368121036596825196593218284311200839158540757379451403176558165056716397148728383192388957975178213347871778947329
def rows16 : ℕ := 11656965724378600437922040072053606145
def boxes20 : ℕ := 2429258955868287463363291830128376025505110252961069633901567532468252665345903306873367870765137981996382679568654546915793431652100941264076095924120041578306743188427338669264357396472717237040289256296456712988708219345624855721494618137089461482973977178773859793587165688612864660823630622571834688146355911907584979830802432029722247726974978277984227977927418316305101366765190141131270187748020219455520233479808072390711374018237103049266167047434367376
def neg20 : ℕ := 4269545115503580213189842608650345190959683515884484977891750711230539381757647228031709512066271511644305698715763262625605668470232943230142761645447041770849622154871899987516015431092794472122510683209206351532124727800202669335221533956257180122057976479590755381693318854646862453319433899354336232166759219174154943976922094522488587072711797219895719236822962148583427628883824003078309955241794060613983072948905036149752098398545762561812205806518425348159852417821770723328832339072743974843776964788093700991979189088152348696407000893194699324967455755301945661808393218387743450090005797787818530014719131905
def rows20 : ℕ := 936012632232535011732031014479898002212670292341034656618617712569508546050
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
def adjust (D : ℕ) (p : Pt) : Pt := ⟨max p.h (D*heightStep D p),p.k,max p.a p.z,max p.z p.a⟩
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
    (bounds : G≤153920) (part : partition pos nr neg nn nr ⟨1,2,1,1⟩=true)
    (cost : ∀ D, 0<D → D≤5 → checkCost G D neg nn rows rn=true)
    (d u k a z w l s : ℕ) (hd : 0<d) (hu : 0<u) (hk : 2≤k) (ha : 0<a)
    (hz : a=z) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l)
    (live : 0<Fintype.card (layer w l s)) (sg : sign d u k a z w l s≤10000000)
    (sm : gasLow (size d (d*u) k a l) (verify d u k a w l s)<G) :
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
  have B := lt_of_le_of_lt (le_max_left _ _) sm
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
    exact ⟨max_le pp.1 (Nat.mul_le_mul dlow (hh p pp)),pp.2.1,max_le pp.2.2.1 (pp.2.2.2.trans hz.ge),
      max_le pp.2.2.2 (pp.2.2.1.trans hz.le)⟩
  have ff (p : Pt) (pp : dom p x) :=
    fit dpos dlow (hh p pp) pp.1 pp.2.1 pp.2.2.1 pp.2.2.2 wmin hl hw live sg sm
  have ct:=List.all_eq_true.mp (cost D dpos dhigh) i (List.mem_range.mpr hi)
  have yes:=List.all_eq_true.mp ct (l-1) (List.mem_range.mpr (by omega))
  rw [show l-1+1=l by omega] at yes
  obtain ⟨j,hj,hit⟩ := last_ok x cl (fun p pp ↦ (ff p pp).1) 4 _ ins yes
  rcases hit with ⟨sd,dd,uu,kk,aa,zm,zM,ls,ww,vv⟩
  have vv' := (ff x ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩).2
  have eq := smallD sd
  rw [eq] at sd dd uu
  exact Or.inr ⟨j,hj,sd,dd,uu,kk,aa,zm,zM,ls,ww.trans wmin,vv'.trans vv⟩
private theorem part16 : partition boxes16 35 neg16 61 35 ⟨1,2,1,1⟩=true := by decide +kernel
private theorem cost16_1 : checkCost 135191 1 neg16 61 rows16 2=true := by decide +kernel
private theorem cost16_2 : checkCost 135191 2 neg16 61 rows16 2=true := by decide +kernel
private theorem cost16_3 : checkCost 135191 3 neg16 61 rows16 2=true := by decide +kernel
private theorem cost16_4 : checkCost 135191 4 neg16 61 rows16 2=true := by decide +kernel
private theorem cost16_5 : checkCost 135191 5 neg16 61 rows16 2=true := by decide +kernel
private theorem cost16 (D : ℕ) (hl : 0<D) (hh : D≤5) : checkCost 135191 D neg16 61 rows16 2=true := by
  interval_cases D
  · exact cost16_1
  · exact cost16_2
  · exact cost16_3
  · exact cost16_4
  · exact cost16_5
private theorem part20 : partition boxes20 55 neg20 74 55 ⟨1,2,1,1⟩=true := by decide +kernel
private theorem cost20_1 : checkCost 153920 1 neg20 74 rows20 4=true := by decide +kernel
private theorem cost20_2 : checkCost 153920 2 neg20 74 rows20 4=true := by decide +kernel
private theorem cost20_3 : checkCost 153920 3 neg20 74 rows20 4=true := by decide +kernel
private theorem cost20_4 : checkCost 153920 4 neg20 74 rows20 4=true := by decide +kernel
private theorem cost20_5 : checkCost 153920 5 neg20 74 rows20 4=true := by decide +kernel
private theorem cost20 (D : ℕ) (hl : 0<D) (hh : D≤5) : checkCost 153920 D neg20 74 rows20 4=true := by
  interval_cases D
  · exact cost20_1
  · exact cost20_2
  · exact cost20_3
  · exact cost20_4
  · exact cost20_5

theorem geometry (high : Bool) (d u k a z w l s : ℕ) (hd : 0<d) (hu : 0<u)
    (hk : 2≤k) (ha : 0<a) (hz : a=z) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l)
    (live : 0<Fintype.card (layer w l s)) (sg : sign d u k a z w l s≤10000000)
    (sm : gasLow (size d (d*u) k a l) (verify d u k a w l s)<(if high then 153920 else 135191)) :
    covers (if high then boxes20 else boxes16) (if high then 55 else 35) ⟨d*u,k,a,z⟩ ∨
    ∃ i<(if high then 4 else 2), row (if high then rows20 else rows16) i d l ⟨d*u,k,a,z⟩ w ((w-1)*l-s) := by
  cases high
  · exact useTables (by decide) part16 cost16 d u k a z w l s hd hu hk ha hz hl hw cap live sg sm
  · exact useTables (by decide) part20 cost20 d u k a z w l s hd hu hk ha hz hl hw cap live sg sm
end GasFixed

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

/-- Decode the number of terms in a consecutive range of exponents,
    when the lower and selected ranges have too few terms to carry. -/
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
open PorsDecode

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
namespace GasTerminal
open Finset
open PorsRadix

structure Row where
  d : ℕ
  u : ℕ
  k : ℕ
  a : ℕ
  minZeros : ℕ
  chains : ℕ
  minRadix : ℕ
  maxDeficit : ℕ
  trials : ℕ

def covered (r : Row) (d u k a z w l s : ℕ) : Prop :=
  d=r.d ∧ u=r.u ∧ k=r.k ∧ a=r.a ∧ r.minZeros≤z ∧ l=r.chains ∧
  r.minRadix≤w ∧ (w-1)*l-s≤r.maxDeficit

def work (d u k a z w l s : ℕ) : ℕ :=
  d*(2^u*(l*w+2)-1+attempts w l s)+(k-1)*(3*2^a-1)+1+2*2^z

def digitsSmall (base A P : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, v => decide (A*(v%base)<P) && digitsSmall base A P n (v/base)

private theorem digit_lt (base A P n v j : ℕ) (ok : digitsSmall base A P n v = true)
    (hj : j<n) : A*(v/base^j%base)<P := by
  induction n generalizing v j with
  | zero => omega
  | succ n ih =>
    simp only [digitsSmall,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases j with _|j
    · simpa using ok.1
    · have bound := ih (v/base) j ok.2 (by omega)
      simpa only [Nat.div_div_eq_div_mul, pow_succ', Nat.mul_comm (base^j) base] using bound

def base := 2^160
def cut (r : Row) := (r.minRadix-1)*r.chains-r.maxDeficit
def packed (r : Row) := PorsDecode.value base (List.range r.minRadix)^r.chains
def test (r : Row) : Bool :=
  let w := r.minRadix
  let l := r.chains
  let A := r.trials
  let n := l+r.maxDeficit-1
  decide (0<l ∧ w^l<base-1 ∧
    10000000<r.d*(2^r.u*(l*w+2)-1+(A+1))+(r.k-1)*(3*2^r.a-1)+1+2*2^r.minZeros ∧
    A*(n.descFactorial (l-1)/(l-1).factorial)<(w+1)^l) &&
    digitsSmall base A (w^l) (r.maxDeficit+1) (packed r/base^(cut r))

private theorem sound (r : Row) (w s z : ℕ) (ok : test r=true)
    (hw : r.minRadix≤w) (hz : r.minZeros≤z) (hd : (w-1)*r.chains-s≤r.maxDeficit)
    (alive : 0<Fintype.card (layer w r.chains s)) :
    10000000<work r.d r.u r.k r.a z w r.chains s := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hl,hbase,hbudget,hcomb⟩,digits⟩ := ok
  by_contra! budget
  have wt := Nat.mul_le_mul_left r.chains hw
  have wt' := Nat.mul_le_mul_left (2^r.u) (Nat.add_le_add_right wt 2)
  have fz := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0<2) hz)
  have attempts_bound : attempts w r.chains s≤r.trials := by
    by_contra! exceed
    have use := Nat.mul_le_mul_left r.d (Nat.add_le_add
      (Nat.sub_le_sub_right wt' 1) (by omega : r.trials+1≤attempts w r.chains s))
    unfold work at budget
    omega
  rw [attempts, ← Nat.ceilDiv_eq_add_pred_div] at attempts_bound
  have volume : w^r.chains≤r.trials*Fintype.card (layer w r.chains s) := by
    simpa [Nat.mul_comm] using (ceilDiv_le_iff_le_mul alive).mp attempts_bound
  have cap := layer_bound w r.chains s hl
  have more := Nat.choose_le_choose (r.chains-1)
    (by omega : r.chains+((w-1)*r.chains-s)-1≤r.chains+r.maxDeficit-1)
  rw [← Nat.choose_eq_descFactorial_div_factorial] at hcomb
  have eq : w=r.minRadix := by
    by_contra ne
    have pw := Nat.pow_le_pow_left (by omega : r.minRadix+1≤w) r.chains
    have upper := volume.trans (Nat.mul_le_mul_left r.trials (cap.trans more))
    omega
  subst w
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp alive
  have hs : s≤(r.minRadix-1)*r.chains := by
    rw [← x.property]
    calc
      _ ≤ ∑ i : Fin r.chains, (r.minRadix-1) :=
        Finset.sum_le_sum fun i _ ↦ by have := (x.val i).isLt; omega
      _ = _ := by simp [Nat.mul_comm]
  have offset : cut r≤s := by unfold cut; omega
  have index : s-cut r<r.maxDeficit+1 := by unfold cut; omega
  have bound := digit_lt _ _ _ _ _ _ digits index
  rw [Nat.div_div_eq_div_mul, ←pow_add, show cut r+(s-cut r)=s by omega] at bound
  have cardEq : Fintype.card (layer r.minRadix r.chains s) =
      (packed r/base^s%base)%(base-1) :=
    (PorsWords.actual_card ..).trans (PorsWords.coeff base _ _ _ hbase (by decide))
  rw [cardEq] at volume
  exact (not_lt_of_ge (volume.trans (Nat.mul_le_mul_left r.trials (Nat.mod_le ..)))) bound

end GasTerminal
namespace GasTerminal
def row16_0 : Row := ⟨1,13,9,17,20,43,8,78,1922696⟩
private theorem checked_row16_0 : test row16_0=true := by decide +kernel

def row16_1 : Row := ⟨1,13,9,17,20,46,7,74,2102920⟩
private theorem checked_row16_1 : test row16_1=true := by decide +kernel

def row16_2 : Row := ⟨1,13,9,17,20,50,6,68,2283144⟩
private theorem checked_row16_2 : test row16_2=true := by decide +kernel

def row16_3 : Row := ⟨1,14,10,15,18,46,7,71,3282569⟩
private theorem checked_row16_3 : test row16_3=true := by decide +kernel
def rows16 : List Row := [row16_0,row16_1,row16_2,row16_3]
private theorem all16 : (rows16).all test=true := by simp [rows16,checked_row16_0,checked_row16_1,checked_row16_2,checked_row16_3]

def row20_0 : Row := ⟨2,11,8,16,20,43,8,77,2554692⟩
private theorem checked_row20_0 : test row20_0=true := by decide +kernel

def row20_1 : Row := ⟨2,11,8,16,20,46,7,73,2599748⟩
private theorem checked_row20_1 : test row20_1=true := by decide +kernel

def row20_2 : Row := ⟨2,11,9,14,21,46,7,72,2042692⟩
private theorem checked_row20_2 : test row20_2=true := by decide +kernel

def row20_3 : Row := ⟨2,12,7,18,18,43,8,80,961347⟩
private theorem checked_row20_3 : test row20_3=true := by decide +kernel

def row20_4 : Row := ⟨2,12,7,18,18,46,7,76,1051459⟩
private theorem checked_row20_4 : test row20_4=true := by decide +kernel

def row20_5 : Row := ⟨2,12,7,18,18,47,7,75,1022787⟩
private theorem checked_row20_5 : test row20_5=true := by decide +kernel

def row20_6 : Row := ⟨2,12,8,16,16,46,7,71,2919236⟩
private theorem checked_row20_6 : test row20_6=true := by decide +kernel

def row20_7 : Row := ⟨2,12,10,12,21,46,7,73,1520453⟩
private theorem checked_row20_7 : test row20_7=true := by decide +kernel

def row20_8 : Row := ⟨2,13,8,15,19,43,8,80,1297220⟩
private theorem checked_row20_8 : test row20_8=true := by decide +kernel

def row20_9 : Row := ⟨2,13,8,15,19,46,7,76,1477444⟩
private theorem checked_row20_9 : test row20_9=true := by decide +kernel

def row20_10 : Row := ⟨2,13,8,15,19,47,7,75,1420100⟩
private theorem checked_row20_10 : test row20_10=true := by decide +kernel

def row20_11 : Row := ⟨2,13,9,13,20,43,8,80,1018692⟩
private theorem checked_row20_11 : test row20_11=true := by decide +kernel

def row20_12 : Row := ⟨2,13,9,13,20,46,7,76,1198916⟩
private theorem checked_row20_12 : test row20_12=true := by decide +kernel

def row20_13 : Row := ⟨2,13,9,13,20,47,7,75,1141572⟩
private theorem checked_row20_13 : test row20_13=true := by decide +kernel
def rows20 : List Row := [row20_0,row20_1,row20_2,row20_3,row20_4,row20_5,row20_6,row20_7,row20_8,row20_9,row20_10,row20_11,row20_12,row20_13]
private theorem all20 : (rows20).all test=true := by simp [rows20,checked_row20_0,checked_row20_1,checked_row20_2,checked_row20_3,checked_row20_4,checked_row20_5,checked_row20_6,checked_row20_7,checked_row20_8,checked_row20_9,checked_row20_10,checked_row20_11,checked_row20_12,checked_row20_13]

def rows (p : ℕ) := if p=16 then rows16 else rows20

/-- No allowed WOTS word, in any radix, can put the surviving gas-search
    geometries below their budget's calibrated gas threshold. The narrowed
    deficit and length constraints come from the separate geometry argument. -/
theorem terminal (p d u k a z w l s : ℕ)
    (region : ∃ r ∈ rows p, covered r d u k a z w l s)
    (live : 0<Fintype.card (PorsRadix.layer w l s)) :
    10000000<work d u k a z w l s := by
  obtain ⟨r,mem,hd,hu,hk,ha,hz,hl,hw,he⟩ := region
  subst d; subst u; subst k; subst a; subst l
  have checks : (rows p).all test=true := by unfold rows; split <;> first | exact all16 | exact all20
  exact sound r w s z (List.all_eq_true.mp checks r mem) hw hz he live

end GasTerminal

namespace GasFixedTerminal
open Finset
open PorsRadix

structure Row where
  d : ℕ
  u : ℕ
  k : ℕ
  a : ℕ
  minZeros : ℕ
  chains : ℕ
  minRadix : ℕ
  maxDeficit : ℕ
  trials : ℕ

def covered (r : Row) (d u k a z w l s : ℕ) : Prop :=
  d=r.d ∧ u=r.u ∧ k=r.k ∧ a=r.a ∧ r.minZeros≤z ∧ l=r.chains ∧
  r.minRadix≤w ∧ (w-1)*l-s≤r.maxDeficit

def work (d u k a z w l s : ℕ) : ℕ :=
  d*(2^u*(l*w+2)-1+attempts w l s)+(k-1)*(3*2^a-1)+1+2*2^z

def digitsSmall (base A P : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, v => decide (A*(v%base)<P) && digitsSmall base A P n (v/base)

private theorem digit_lt (base A P n v j : ℕ) (ok : digitsSmall base A P n v = true)
    (hj : j<n) : A*(v/base^j%base)<P := by
  induction n generalizing v j with
  | zero => omega
  | succ n ih =>
    simp only [digitsSmall,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases j with _|j
    · simpa using ok.1
    · have bound := ih (v/base) j ok.2 (by omega)
      simpa only [Nat.div_div_eq_div_mul, pow_succ', Nat.mul_comm (base^j) base] using bound

def base := 2^160
def cut (r : Row) := (r.minRadix-1)*r.chains-r.maxDeficit
def packed (r : Row) := PorsDecode.value base (List.range r.minRadix)^r.chains
def test (r : Row) : Bool :=
  let w := r.minRadix
  let l := r.chains
  let A := r.trials
  let n := l+r.maxDeficit-1
  decide (0<l ∧ w^l<base-1 ∧
    10000000<r.d*(2^r.u*(l*w+2)-1+(A+1))+(r.k-1)*(3*2^r.a-1)+1+2*2^r.minZeros ∧
    A*(n.descFactorial (l-1)/(l-1).factorial)<(w+1)^l) &&
    digitsSmall base A (w^l) (r.maxDeficit+1) (packed r/base^(cut r))

private theorem sound (r : Row) (w s z : ℕ) (ok : test r=true)
    (hw : r.minRadix≤w) (hz : r.minZeros≤z) (hd : (w-1)*r.chains-s≤r.maxDeficit)
    (alive : 0<Fintype.card (layer w r.chains s)) :
    10000000<work r.d r.u r.k r.a z w r.chains s := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hl,hbase,hbudget,hcomb⟩,digits⟩ := ok
  by_contra! budget
  have wt := Nat.mul_le_mul_left r.chains hw
  have wt' := Nat.mul_le_mul_left (2^r.u) (Nat.add_le_add_right wt 2)
  have fz := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0<2) hz)
  have attempts_bound : attempts w r.chains s≤r.trials := by
    by_contra! exceed
    have use := Nat.mul_le_mul_left r.d (Nat.add_le_add
      (Nat.sub_le_sub_right wt' 1) (by omega : r.trials+1≤attempts w r.chains s))
    unfold work at budget
    omega
  rw [attempts, ← Nat.ceilDiv_eq_add_pred_div] at attempts_bound
  have volume : w^r.chains≤r.trials*Fintype.card (layer w r.chains s) := by
    simpa [Nat.mul_comm] using (ceilDiv_le_iff_le_mul alive).mp attempts_bound
  have cap := layer_bound w r.chains s hl
  have more := Nat.choose_le_choose (r.chains-1)
    (by omega : r.chains+((w-1)*r.chains-s)-1≤r.chains+r.maxDeficit-1)
  rw [← Nat.choose_eq_descFactorial_div_factorial] at hcomb
  have eq : w=r.minRadix := by
    by_contra ne
    have pw := Nat.pow_le_pow_left (by omega : r.minRadix+1≤w) r.chains
    have upper := volume.trans (Nat.mul_le_mul_left r.trials (cap.trans more))
    omega
  subst w
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp alive
  have hs : s≤(r.minRadix-1)*r.chains := by
    rw [← x.property]
    calc
      _ ≤ ∑ i : Fin r.chains, (r.minRadix-1) :=
        Finset.sum_le_sum fun i _ ↦ by have := (x.val i).isLt; omega
      _ = _ := by simp [Nat.mul_comm]
  have offset : cut r≤s := by unfold cut; omega
  have index : s-cut r<r.maxDeficit+1 := by unfold cut; omega
  have bound := digit_lt _ _ _ _ _ _ digits index
  rw [Nat.div_div_eq_div_mul, ←pow_add, show cut r+(s-cut r)=s by omega] at bound
  have cardEq : Fintype.card (layer r.minRadix r.chains s) =
      (packed r/base^s%base)%(base-1) :=
    (PorsWords.actual_card ..).trans (PorsWords.coeff base _ _ _ hbase (by decide))
  rw [cardEq] at volume
  exact (not_lt_of_ge (volume.trans (Nat.mul_le_mul_left r.trials (Nat.mod_le ..)))) bound

end GasFixedTerminal
namespace GasFixedTerminal
def row16_0 : Row := ⟨1,14,9,17,17,46,7,75,1283720⟩
private theorem checked_row16_0 : test row16_0=true := by decide +kernel

def row16_1 : Row := ⟨1,14,9,17,17,50,6,69,1644168⟩
private theorem checked_row16_1 : test row16_1=true := by decide +kernel
def rows16 : List Row := [row16_0,row16_1]
private theorem all16 : (rows16).all test=true := by simp [rows16,checked_row16_0,checked_row16_1]

def row20_0 : Row := ⟨2,12,7,18,18,43,8,81,961347⟩
private theorem checked_row20_0 : test row20_0=true := by decide +kernel

def row20_1 : Row := ⟨2,12,7,18,18,46,7,77,1051459⟩
private theorem checked_row20_1 : test row20_1=true := by decide +kernel

def row20_2 : Row := ⟨2,12,7,18,18,47,7,76,1022787⟩
private theorem checked_row20_2 : test row20_2=true := by decide +kernel

def row20_3 : Row := ⟨2,12,8,16,16,46,7,71,2919236⟩
private theorem checked_row20_3 : test row20_3=true := by decide +kernel
def rows20 : List Row := [row20_0,row20_1,row20_2,row20_3]
private theorem all20 : (rows20).all test=true := by simp [rows20,checked_row20_0,checked_row20_1,checked_row20_2,checked_row20_3]

def rows (p : ℕ) := if p=16 then rows16 else rows20

/-- No allowed WOTS word, in any radix, can put the surviving gas-search
    geometries below their budget's calibrated gas threshold. The narrowed
    deficit and length constraints come from the separate geometry argument. -/
theorem terminal (p d u k a z w l s : ℕ)
    (region : ∃ r ∈ rows p, covered r d u k a z w l s)
    (live : 0<Fintype.card (PorsRadix.layer w l s)) :
    10000000<work d u k a z w l s := by
  obtain ⟨r,mem,hd,hu,hk,ha,hz,hl,hw,he⟩ := region
  subst d; subst u; subst k; subst a; subst l
  have checks : (rows p).all test=true := by unfold rows; split <;> first | exact all16 | exact all20
  exact sound r w s z (List.all_eq_true.mp checks r mem) hw hz he live

end GasFixedTerminal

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
def gasBoxes16 : ℕ := 87287534637540086773468898322863920540701163255528602761665549548346630740544536704135759306804822790204853123654582782447768899622259347714144893640674708027535472027875600138146496021562430029419962625321708143464986657858989195445492351376078058752386981951048853519
private theorem endpoints16 (i : ℕ) (hi : i < 32) :
    (2:ℚ)^(coord gasBoxes16 i 3) < risk 65536 (coord gasBoxes16 i 0) (coord gasBoxes16 i 1) (coord gasBoxes16 i 2)*2^128 := by
  interval_cases i
  · apply at_list 16 15 80 4 22 [17,18] <;> decide +kernel
  · apply at_list 16 39 5 20 22 [1] <;> decide +kernel
  · apply at_list 16 33 55 2 22 [2,3] <;> decide +kernel
  · apply at_list 16 15 26 7 22 [10,11,12,13,14,15] <;> decide +kernel
  · apply at_list 16 28 17 6 22 [2] <;> decide +kernel
  · apply at_list 16 26 7 16 22 [1,2] <;> decide +kernel
  · apply at_list 16 8 18 14 22 [271,272] <;> decide +kernel
  · apply at_list 16 32 10 10 22 [1,2] <;> decide +kernel
  · apply at_list 16 15 17 9 22 [10] <;> decide +kernel
  · apply at_list 16 26 22 5 22 [2] <;> decide +kernel
  · apply at_list 16 15 13 11 22 [8,9] <;> decide +kernel
  · apply at_list 16 8 10 19 22 [264] <;> decide +kernel
  · apply at_list 16 13 8 18 22 [13] <;> decide +kernel
  · apply at_list 16 14 9 16 21 [7,8,9,10,11] <;> decide +kernel
  · apply at_list 16 15 10 14 21 [5,6,7,8,9,10] <;> decide +kernel
  · apply at_list 16 8 27 12 22 [270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287] <;> decide +kernel
  · apply at_list 16 13 10 15 22 [14,15] <;> decide +kernel
  · apply at_list 16 19 11 11 22 [3] <;> decide +kernel
  · apply at_list 16 12 13 13 22 [24,25,26] <;> decide +kernel
  · apply at_list 16 14 7 20 22 [7,8,9] <;> decide +kernel
  · apply at_list 16 14 14 11 22 [11,12,13] <;> decide +kernel
  · apply at_list 16 15 8 17 22 [5,6,7] <;> decide +kernel
  · apply at_list 16 22 17 7 21 [2,3,4] <;> decide +kernel
  · apply at_list 16 9 11 17 22 [137] <;> decide +kernel
  · apply at_list 16 12 9 17 22 [22] <;> decide +kernel
  · apply at_list 16 13 9 17 19 [11,12,13,14,15,16,17] <;> decide +kernel
  · apply at_list 16 14 10 15 17 [8,9,10,11] <;> decide +kernel
  · apply at_list 16 14 11 13 22 [10] <;> decide +kernel
  · apply at_list 16 14 12 12 22 [11] <;> decide +kernel
  · apply at_list 16 15 9 15 22 [6] <;> decide +kernel
  · apply at_list 16 15 11 13 20 [4,5,6,7,8,9,10,11] <;> decide +kernel
  · apply at_list 16 28 6 19 21 [1,2] <;> decide +kernel
def gasBoxes20 : ℕ := 24798418807061965865057035463097657706699984998703980256684049348545428094453284453128480949528422964638815653662084326659707868668601849295509015875052514918321551023683260545850571187434785542853374815420195124392376034982773843863255401074298024060452984048970112432314226027890089882619695535753595749332346437618772820010925101579815325692833525338209391407903042993786133278669246371405220245080838798827669145353111949016650649927848475047281914256
private theorem endpoints20 (i : ℕ) (hi : i < 54) :
    (2:ℚ)^(coord gasBoxes20 i 3) < risk 1048576 (coord gasBoxes20 i 0) (coord gasBoxes20 i 1) (coord gasBoxes20 i 2)*2^128 := by
  interval_cases i
  · apply at_list 20 16 99 5 22 [42] <;> decide +kernel
  · apply at_list 20 39 5 20 22 [1] <;> decide +kernel
  · apply at_list 20 33 65 2 22 [3] <;> decide +kernel
  · apply at_list 20 15 29 9 22 [50,51,52,53] <;> decide +kernel
  · apply at_list 20 39 13 7 22 [1] <;> decide +kernel
  · apply at_list 20 28 32 4 22 [3,4] <;> decide +kernel
  · apply at_list 20 12 18 14 22 [271,272] <;> decide +kernel
  · apply at_list 20 30 7 16 22 [1,2] <;> decide +kernel
  · apply at_list 20 28 19 6 22 [2,3,4] <;> decide +kernel
  · apply at_list 20 39 31 3 22 [2] <;> decide +kernel
  · apply at_list 20 12 11 18 22 [265] <;> decide +kernel
  · apply at_list 20 14 13 15 21 [65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85] <;> decide +kernel
  · apply at_list 20 15 16 12 22 [44] <;> decide +kernel
  · apply at_list 20 28 10 11 22 [1,2,3] <;> decide +kernel
  · apply at_list 20 16 9 17 22 [22] <;> decide +kernel
  · apply at_list 20 23 16 8 22 [3,4,5] <;> decide +kernel
  · apply at_list 20 26 26 5 22 [3,4,5] <;> decide +kernel
  · apply at_list 20 36 6 18 22 [1,2] <;> decide +kernel
  · apply at_list 20 23 12 10 22 [3] <;> decide +kernel
  · apply at_list 20 12 14 16 22 [265,266,267,268,269,270,271,272] <;> decide +kernel
  · apply at_list 20 15 12 15 20 [31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53] <;> decide +kernel
  · apply at_list 20 18 10 14 22 [10] <;> decide +kernel
  · apply at_list 20 28 14 8 20 [2,3] <;> decide +kernel
  · apply at_list 20 13 9 20 22 [133,134,135,136,137,138] <;> decide +kernel
  · apply at_list 20 26 17 7 21 [2,3,4] <;> decide +kernel
  · apply at_list 20 28 8 14 22 [1,2] <;> decide +kernel
  · apply at_list 20 13 11 17 22 [137] <;> decide +kernel
  · apply at_list 20 14 14 14 22 [75,76] <;> decide +kernel
  · apply at_list 20 18 14 11 22 [11,12,13] <;> decide +kernel
  · apply at_list 20 20 7 19 21 [3,4,5] <;> decide +kernel
  · apply at_list 20 21 8 16 22 [3,4,5] <;> decide +kernel
  · apply at_list 20 23 10 12 22 [3] <;> decide +kernel
  · apply at_list 20 24 9 13 22 [2] <;> decide +kernel
  · apply at_list 20 27 14 8 22 [2,3] <;> decide +kernel
  · apply at_list 20 28 11 10 21 [1,2] <;> decide +kernel
  · apply at_list 20 14 10 17 22 [72] <;> decide +kernel
  · apply at_list 20 14 11 16 22 [73] <;> decide +kernel
  · apply at_list 20 14 11 17 18 [67,68,69,70,71,72,73,74,75,76,77,78] <;> decide +kernel
  · apply at_list 20 14 19 12 22 [71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88] <;> decide +kernel
  · apply at_list 20 21 9 14 22 [4] <;> decide +kernel
  · apply at_list 20 22 7 18 21 [2,3] <;> decide +kernel
  · apply at_list 20 22 8 16 19 [2,3,4] <;> decide +kernel
  · apply at_list 20 22 9 14 20 [3,4] <;> decide +kernel
  · apply at_list 20 22 14 9 22 [4] <;> decide +kernel
  · apply at_list 20 23 11 11 22 [3] <;> decide +kernel
  · apply at_list 20 24 8 15 21 [2,3] <;> decide +kernel
  · apply at_list 20 24 10 12 20 [2,3] <;> decide +kernel
  · apply at_list 20 25 7 17 22 [1,2,3] <;> decide +kernel
  · apply at_list 20 26 7 17 20 [1,2] <;> decide +kernel
  · apply at_list 20 26 8 15 18 [1,2,3] <;> decide +kernel
  · apply at_list 20 26 9 13 19 [1,2] <;> decide +kernel
  · apply at_list 20 26 10 12 16 [1,2] <;> decide +kernel
  · apply at_list 20 28 12 9 22 [2] <;> decide +kernel
  · apply at_list 20 30 9 12 22 [1,2] <;> decide +kernel

theorem gas_risk (h k a z : ℕ) :
    (covers gasBoxes16 32 h k a z → (2:ℚ)^z < risk 65536 h k a * 2^128) ∧
    (covers gasBoxes20 54 h k a z → (2:ℚ)^z < risk 1048576 h k a * 2^128) :=
  ⟨spread endpoints16,spread endpoints20⟩
end ForsRisk

namespace ForsRisk
def fixedBoxes16 : ℕ := 241460715350554704632025841560356451546396256795963961518101212952562508229604600927700252992458310270185284634166092902421522503783984189799806514812757192017934513637472059820311861496521640712703727477141735407865481232421538588916777964142090953510683247563513584641420651721386713837283343
private theorem fixedEnds16 (i : ℕ) (hi : i < 35) :
    (2:ℚ)^(coord (fixedBoxes16) i 3) < risk 65536 (coord (fixedBoxes16) i 0) (coord (fixedBoxes16) i 1) (coord (fixedBoxes16) i 2)*2^128 := by
  interval_cases i
  · exact endpoints16 0 (by decide)
  · exact endpoints16 1 (by decide)
  · exact endpoints16 2 (by decide)
  · exact endpoints16 3 (by decide)
  · exact endpoints16 4 (by decide)
  · exact endpoints16 5 (by decide)
  · exact endpoints16 6 (by decide)
  · exact endpoints16 7 (by decide)
  · exact endpoints16 8 (by decide)
  · exact endpoints16 9 (by decide)
  · exact endpoints16 10 (by decide)
  · exact endpoints16 11 (by decide)
  · exact endpoints16 12 (by decide)
  · exact endpoints16 13 (by decide)
  · exact endpoints16 14 (by decide)
  · exact endpoints16 15 (by decide)
  · exact endpoints16 16 (by decide)
  · exact endpoints16 17 (by decide)
  · exact endpoints16 18 (by decide)
  · exact endpoints16 19 (by decide)
  · exact endpoints16 20 (by decide)
  · exact endpoints16 21 (by decide)
  · exact endpoints16 22 (by decide)
  · exact endpoints16 23 (by decide)
  · exact endpoints16 24 (by decide)
  · exact endpoints16 25 (by decide)
  · exact endpoints16 26 (by decide)
  · exact endpoints16 27 (by decide)
  · exact endpoints16 28 (by decide)
  · exact endpoints16 29 (by decide)
  · exact endpoints16 30 (by decide)
  · exact endpoints16 31 (by decide)
  · apply at_list 16 8 81 1 1 [256] <;> decide +kernel
  · apply at_list 16 10 11 14 14 [73] <;> decide +kernel
  · apply at_list 16 28 18 3 3 [2] <;> decide +kernel
def fixedBoxes20 : ℕ := 2429258955868287463363291830128376025505110252961069633901567532468252665345903306873367870765137981996382679568654546915793431652100941264076095924120041578306743188427338669264357396472717237040289256296456712988708219345624855721494618137089461482973977178773859793587165688612864660823630622571834688146355911907584979830802432029722247726974978277984227977927418316305101366765190141131270187748020219455520233479808072390711374018237103049266167047434367376
private theorem fixedEnds20 (i : ℕ) (hi : i < 55) :
    (2:ℚ)^(coord (fixedBoxes20) i 3) < risk 1048576 (coord (fixedBoxes20) i 0) (coord (fixedBoxes20) i 1) (coord (fixedBoxes20) i 2)*2^128 := by
  interval_cases i
  · exact endpoints20 0 (by decide)
  · exact endpoints20 1 (by decide)
  · exact endpoints20 2 (by decide)
  · exact endpoints20 3 (by decide)
  · exact endpoints20 4 (by decide)
  · exact endpoints20 5 (by decide)
  · exact endpoints20 6 (by decide)
  · exact endpoints20 7 (by decide)
  · exact endpoints20 8 (by decide)
  · exact endpoints20 9 (by decide)
  · exact endpoints20 10 (by decide)
  · exact endpoints20 11 (by decide)
  · exact endpoints20 12 (by decide)
  · exact endpoints20 13 (by decide)
  · exact endpoints20 14 (by decide)
  · exact endpoints20 15 (by decide)
  · exact endpoints20 16 (by decide)
  · exact endpoints20 17 (by decide)
  · exact endpoints20 18 (by decide)
  · exact endpoints20 19 (by decide)
  · exact endpoints20 20 (by decide)
  · exact endpoints20 21 (by decide)
  · exact endpoints20 22 (by decide)
  · exact endpoints20 23 (by decide)
  · exact endpoints20 24 (by decide)
  · exact endpoints20 25 (by decide)
  · exact endpoints20 26 (by decide)
  · exact endpoints20 27 (by decide)
  · exact endpoints20 28 (by decide)
  · exact endpoints20 29 (by decide)
  · exact endpoints20 30 (by decide)
  · exact endpoints20 31 (by decide)
  · exact endpoints20 32 (by decide)
  · exact endpoints20 33 (by decide)
  · exact endpoints20 34 (by decide)
  · exact endpoints20 35 (by decide)
  · exact endpoints20 36 (by decide)
  · exact endpoints20 37 (by decide)
  · exact endpoints20 38 (by decide)
  · exact endpoints20 39 (by decide)
  · exact endpoints20 40 (by decide)
  · exact endpoints20 41 (by decide)
  · exact endpoints20 42 (by decide)
  · exact endpoints20 43 (by decide)
  · exact endpoints20 44 (by decide)
  · exact endpoints20 45 (by decide)
  · exact endpoints20 46 (by decide)
  · exact endpoints20 47 (by decide)
  · exact endpoints20 48 (by decide)
  · exact endpoints20 49 (by decide)
  · exact endpoints20 50 (by decide)
  · exact endpoints20 51 (by decide)
  · exact endpoints20 52 (by decide)
  · exact endpoints20 53 (by decide)
  · apply at_list 20 39 6 8 8 [1] <;> decide +kernel
theorem fixed_risk (h k a : ℕ) :
    (covers fixedBoxes16 35 h k a a → (2:ℚ)^a < risk 65536 h k a * 2^128) ∧
    (covers fixedBoxes20 55 h k a a → (2:ℚ)^a < risk 1048576 h k a * 2^128) :=
  ⟨spread fixedEnds16,spread fixedEnds20⟩
end ForsRisk
namespace ForsGas
private def descFree (r : GasTerminal.Row) (b i : ℕ) :=
  r.d=GasContour.field b i 0 ∧ r.u=GasContour.field b i 1 ∧ r.k=GasContour.field b i 2 ∧
  r.a=GasContour.field b i 3 ∧ r.minZeros=GasContour.field b i 4 ∧ r.chains=GasContour.field b i 5 ∧
  r.minRadix=GasContour.field b i 6 ∧ r.maxDeficit=GasContour.field b i 7
private instance (r : GasTerminal.Row) (b i : ℕ) : Decidable (descFree r b i) := by unfold descFree;infer_instance
private theorem bridgeFree (high : Bool) (d u k a z w l s : ℕ) (hd : 0<d)
    (hit : ∃ i<(if high then 14 else 4), GasContour.row (if high then GasContour.rows20 else GasContour.rows16)
      i d l ⟨d*u,k,a,z⟩ w ((w-1)*l-s)) (live : 0<Fintype.card (PorsRadix.layer w l s)) :
    10000000<GasContour.sign d u k a z w l s := by
  let n:=if high then 14 else 4
  let b:=if high then GasContour.rows20 else GasContour.rows16
  let logq:=if high then 20 else 16
  have allRows : (List.range n).all (fun i ↦ (GasTerminal.rows logq).any (fun r ↦ decide (descFree r b i)))=true := by
    cases high <;> decide +kernel
  obtain ⟨i,hi,_,dd,uu,kk,aa,zm,_,ll,ww,vv⟩:=hit
  obtain ⟨r,mem,ok⟩:=List.any_eq_true.mp (List.all_eq_true.mp allRows i (List.mem_range.mpr hi))
  obtain ⟨rd,ru,rk,ra,rz,rl,rw,rv⟩:=of_decide_eq_true ok
  have ud : u=GasContour.field b i 1 := Nat.eq_of_mul_eq_mul_left hd uu
  exact GasTerminal.terminal logq d u k a z w l s
    ⟨r,mem,dd.trans rd.symm,ud.trans ru.symm,kk.trans rk.symm,aa.trans ra.symm,
      rz.trans_le zm,ll.trans rl.symm,rw.trans_le ww,vv.trans_eq rv.symm⟩ live
end ForsGas
namespace ForsGas
private def descFixed (r : GasFixedTerminal.Row) (b i : ℕ) :=
  r.d=GasFixed.field b i 0 ∧ r.u=GasFixed.field b i 1 ∧ r.k=GasFixed.field b i 2 ∧
  r.a=GasFixed.field b i 3 ∧ r.minZeros=GasFixed.field b i 4 ∧ r.chains=GasFixed.field b i 5 ∧
  r.minRadix=GasFixed.field b i 6 ∧ r.maxDeficit=GasFixed.field b i 7
private instance (r : GasFixedTerminal.Row) (b i : ℕ) : Decidable (descFixed r b i) := by unfold descFixed;infer_instance
private theorem bridgeFixed (high : Bool) (d u k a z w l s : ℕ) (hd : 0<d)
    (hit : ∃ i<(if high then 4 else 2), GasFixed.row (if high then GasFixed.rows20 else GasFixed.rows16)
      i d l ⟨d*u,k,a,z⟩ w ((w-1)*l-s)) (live : 0<Fintype.card (PorsRadix.layer w l s)) :
    10000000<GasFixed.sign d u k a z w l s := by
  let n:=if high then 4 else 2
  let b:=if high then GasFixed.rows20 else GasFixed.rows16
  let logq:=if high then 20 else 16
  have allRows : (List.range n).all (fun i ↦ (GasFixedTerminal.rows logq).any (fun r ↦ decide (descFixed r b i)))=true := by
    cases high <;> decide +kernel
  obtain ⟨i,hi,_,dd,uu,kk,aa,zm,_,ll,ww,vv⟩:=hit
  obtain ⟨r,mem,ok⟩:=List.any_eq_true.mp (List.all_eq_true.mp allRows i (List.mem_range.mpr hi))
  obtain ⟨rd,ru,rk,ra,rz,rl,rw,rv⟩:=of_decide_eq_true ok
  have ud : u=GasFixed.field b i 1 := Nat.eq_of_mul_eq_mul_left hd uu
  exact GasFixedTerminal.terminal logq d u k a z w l s
    ⟨r,mem,dd.trans rd.symm,ud.trans ru.symm,kk.trans rk.symm,aa.trans ra.symm,
      rz.trans_le zm,ll.trans rl.symm,rw.trans_le ww,vv.trans_eq rv.symm⟩ live
end ForsGas

namespace ForsGas
def price (B n : ℕ) := max (40*B)
  (16*B+(361175811518324500+1942041884816754*n+5000000000000)/10000000000000)
def target (high fixed : Bool) : ℕ :=
  if fixed then (if high then 153920 else 135191) else (if high then 153705 else 134547)
private theorem low_price (B H : ℕ) : GasContour.gasLow B H ≤ price B (H+1) := by
  apply max_le_max le_rfl
  apply Nat.add_le_add_left
  unfold GasContour.execLow
  omega
theorem lower (high fixed : Bool) (d u k a z w l s : ℕ) (hd : 0<d) (hu : 0<u)
    (hk : 2≤k) (ha : 0<a) (hz : a≤z) (hzf : fixed=true → a=z)
    (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l) (live : 0<Fintype.card (PorsRadix.layer w l s))
    (budget : GasContour.sign d u k a z w l s≤10000000)
    (sec : ForsRisk.risk (if high then 1048576 else 65536) (d*u) k a*2^128≤(2:ℚ)^z) :
    target high fixed ≤ price (GasContour.size d (d*u) k a l) (GasContour.verify d u k a w l s+1) := by
  by_contra! bad
  have sm := lt_of_le_of_lt (low_price _ _) bad
  cases fixed
  · rcases GasContour.geometry high d u k a z w l s hd hu hk ha hz hl hw cap live budget sm with c|r
    · have rr:=ForsRisk.gas_risk (d*u) k a z
      cases high
      · exact not_lt_of_ge sec (rr.1 c)
      · exact not_lt_of_ge sec (rr.2 c)
    · exact not_lt_of_ge budget (bridgeFree high d u k a z w l s hd r live)
  · obtain rfl := hzf rfl
    rcases GasFixed.geometry high d u k a a w l s hd hu hk ha rfl hl hw cap live budget sm with c|r
    · have rr:=ForsRisk.fixed_risk (d*u) k a
      cases high
      · exact not_lt_of_ge sec (rr.1 c)
      · exact not_lt_of_ge sec (rr.2 c)
    · exact not_lt_of_ge budget (bridgeFixed high d u k a a w l s hd r live)
end ForsGas
end GFors

namespace GUpper
open Finset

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


end PorsMonotone

open Finset PorsMonotone

namespace GasMoment

private theorem total (q : ℕ) (p : ℚ) : average q p (fun _ ↦ 1)=1 := by
  induction q with
  | zero => simp [average,mass]
  | succ q ih => rw [avg_step,ih]; ring

private theorem avg_add (q : ℕ) (p : ℚ) (f g : ℕ → ℚ) :
    average q p (fun r ↦ f r+g r)=average q p f+average q p g := by
  simp only [average,mul_add,sum_add_distrib]

theorem chooseMoment (q j : ℕ) (p : ℚ) :
    average q p (fun r ↦ (r.choose j : ℚ))=q.choose j*p^j := by
  induction q generalizing j with
  | zero => simp [average,mass]; cases j <;> simp [Nat.choose]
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
        ∑ r ∈ range (q+1), mass q r p*r.choose j := by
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

private theorem hit (b : ℚ) (hb : 0≤b) (hb' : b≤1) (r : ℕ) :
    1-(1-b)^r ≤ r*b := by
  induction r with
  | zero => simp
  | succ r ih =>
    have upper : (1-b)^r ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [pow_succ,Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_right upper hb]

theorem fors_upper (q h k a : ℕ) :
    let p := 1/(2:ℚ)^h
    let b := 1/(2:ℚ)^a
    average q p (fun r ↦ (1-(1-b)^r)^(k-1)) ≤ moment q (k-1) p * b^(k-1) := by
  intro p b
  have dy (n : ℕ) : 1/(2:ℚ)^n ≤1 :=
    (one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num) : (1:ℚ)≤2^n)).trans_eq (by norm_num)
  have bp : 0≤b := by dsimp [b]; positivity
  have bb : b≤1 := dy a
  have pp : 0≤p := by dsimp [p]; positivity
  have H := pointwise pp (dy h) q
    (f:=fun r ↦ (1-(1-b)^r)^(k-1)) (g:=fun r ↦ (r:ℚ)^(k-1)*b^(k-1)) (by
      intro r
      rw [←mul_pow]
      apply pow_le_pow_left₀ _ (hit _ bp bb _) _
      exact sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith)))
  rwa [avg_scale,exactMoment] at H

end GasMoment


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

/-- Decode the number of terms in a consecutive range of exponents,
    when the lower and selected ranges have too few terms to carry. -/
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

open PorsDecode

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

open Finset PorsMonotone GasMoment

namespace GasWitness

def words (w l s : ℕ) :=
  Fintype.card {x : Fin l → Fin w // ∑ i, (x i).val = s}

theorem wordValue (w l s : ℕ) (hc : w^l<2^160-1) :
    words w l s = (((PorsDecode.value (2^160) (List.range w))^l / (2^160)^s)
      % (2^160)) % (2^160-1) :=
  (PorsWords.actual_card ..).trans (PorsWords.coeff (2^160) w l s hc (by decide))

/-- All calldata bytes are nonzero. Operations and the decimal calibration
    determine execution gas; the transaction base cost is excluded. -/
def gas (bytes ops : ℕ) :=
  max (40*bytes) (16*bytes + (361175811518324500+1942041884816754*ops+
    5000000000000)/10000000000000)

/-- Omitted FORS index plus optional forced zeros. All roots, WOTS trials,
    authentication nodes and per-layer counters are charged at source costs. -/
def fors (q d u k a z w l s bytes hashes signing calibrated : ℕ) : Prop :=
  let c := words w l s
  let grind := (w^l+c-1)/c
  let n := (k-1)*(a+1)
  let p := 1/(2:ℚ)^(d*u)
  let b := 1/(2:ℚ)^a
  a≤z ∧ 2^128≤w^l ∧ 0<c ∧
    average q p (fun r ↦ (1-(1-b)^r)^(k-1))*2^128 ≤ (2:ℚ)^z ∧
    bytes=32+16*(n+d*u+d*l)+4*d ∧
    hashes=2+d*u+n+d*((w-1)*l-s+2) ∧
    signing=d*(2^u*(l*w+2)-1+grind)+(k-1)*(3*2^a-1)+1+2*2^z ∧
    calibrated=gas bytes (hashes+1)

private theorem frow (q d u k a z w l s bytes hashes signing calibrated c : ℕ)
    (wc : words w l s=c)
    (stat : moment q (k-1) (1/(2:ℚ)^(d*u))*(1/(2:ℚ)^a)^(k-1)*2^128≤(2:ℚ)^z)
    (arith : a≤z ∧ 2^128≤w^l ∧ 0<c ∧
      bytes=32+16*((k-1)*(a+1)+d*u+d*l)+4*d ∧
      hashes=2+d*u+(k-1)*(a+1)+d*((w-1)*l-s+2) ∧
      signing=d*(2^u*(l*w+2)-1+(w^l+c-1)/c)+(k-1)*(3*2^a-1)+1+2*2^z ∧
      calibrated=gas bytes (hashes+1)) :
    fors q d u k a z w l s bytes hashes signing calibrated := by
  obtain ⟨hz,cap,pos,hb,hv,hs,hg⟩ := arith
  obtain rfl := wc
  have sec := (mul_le_mul_of_nonneg_right (fors_upper q (d*u) k a)
    (by positivity : (0:ℚ)≤2^128)).trans stat
  exact ⟨hz,cap,pos,sec,hb,hv,hs,hg⟩

end GasWitness

namespace GasWitness
private theorem row0 : fors 65536 1 14 9 17 17 6 50 180 3364 232 9741510 135191 := by
  apply frow 65536 1 14 9 17 17 6 50 180 3364 232 9741510 135191 583311340952280327232898573684065
  · exact (wordValue 6 50 180 (by decide)).trans (by decide +kernel)
  · simp only [GasMoment.moment,Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · decide +kernel

private theorem row1 : fors 65536 1 13 9 17 20 6 50 181 3348 230 9813885 134547 := by
  apply frow 65536 1 13 9 17 20 6 50 181 3348 230 9813885 134547 385441265120671681841694499401950
  · exact (wordValue 6 50 181 (by decide)).trans (by decide +kernel)
  · simp only [GasMoment.moment,Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · decide +kernel

private theorem row2 : fors 1048576 2 12 7 18 18 6 50 179 3848 286 9564751 153920 := by
  apply frow 1048576 2 12 7 18 18 6 50 179 3848 286 9564751 153920 874814127386972701062949898145300
  · exact (wordValue 6 50 179 (by decide)).trans (by decide +kernel)
  · simp only [GasMoment.moment,Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · decide +kernel

private theorem row3 : fors 1048576 2 13 8 15 19 7 46 199 3720 298 9455908 153705 := by
  apply frow 1048576 2 13 8 15 19 7 46 199 3720 298 9455908 153705 621412017973903126928871240110408
  · exact (wordValue 7 46 199 (by decide)).trans (by decide +kernel)
  · simp only [GasMoment.moment,Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · decide +kernel

theorem calibrated :
    fors 65536 1 14 9 17 17 6 50 180 3364 232 9741510 135191 ∧
    fors 65536 1 13 9 17 20 6 50 181 3348 230 9813885 134547 ∧
    fors 1048576 2 12 7 18 18 6 50 179 3848 286 9564751 153920 ∧
    fors 1048576 2 13 8 15 19 7 46 199 3720 298 9455908 153705 :=
  ⟨row0,row1,row2,row3⟩
end GasWitness

end GUpper

namespace GLower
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
namespace PorsRadix
abbrev layer (w l s : ℕ) := {x : Fin l → Fin w // ∑ i, (x i).val = s}
def marks {w l : ℕ} (x : Fin l → Fin w) : Multiset (Fin l) :=
  ∑ i, Multiset.replicate (w - 1 - (x i).val) i
theorem marked {w l : ℕ} (x : Fin l → Fin w) (i : Fin l) :
    (marks x).count i = w - 1 - (x i).val := by
  simp [marks, Multiset.count_sum', Multiset.count_replicate]
theorem count_marks {w l s : ℕ} (x : layer w l s) :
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
open PorsRadix
namespace PorsGas
structure Pt where
  h : ℕ
  k : ℕ
  a : ℕ
  deriving DecidableEq
def dom (x y : Pt) := x.h≤y.h ∧ x.k≤y.k ∧ x.a≤y.a
instance (x y : Pt) : Decidable (dom x y) := by unfold dom; infer_instance
def lb (x : Pt) := 41867+21016*((x.h+15)/16)+450*(x.h+x.k)+
  644*((x.k-1)*x.a-22)+970*x.a
theorem lb_mono {x y : Pt} (le : dom x y) : lb x≤lb y := by
  obtain ⟨hh,hk,ha⟩ := le
  have step := Nat.mul_le_mul (show x.k-1≤y.k-1 by omega) ha
  unfold lb
  omega
theorem choose_bound (n k : ℕ) : n.choose k≤2^n := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => exact Nat.succ_le_of_lt (pow_pos (by decide : 0<(2:ℕ)) _)
    | succ k =>
      rw [Nat.choose_succ_succ,pow_succ]
      exact (Nat.add_le_add (ih k) (ih k.succ)).trans_eq (by omega)
theorem bounds (d u k a w l s m o : ℕ)
    (hd : 0<d) (hk : 0<k) (hl : 0<l) (cap : 2^128≤w^l)
    (live : 0<Fintype.card (layer w l s)) (start : (k-1)*a-22≤m)
    (sign : signer d u k a w l s o≤10000000) :
    a≤22 ∧ lb ⟨d*u,k,a⟩ ≤ 16*(bytes d u k m l)+36117+
      194*(verifier d u k m w l s+m+5*a+26) := by
  let v := (w-1)*l-s
  let g := attempts w l s
  have tree : 2^u*(l*w+2)-1+g≤10000000 := by
    have one := Nat.le_mul_of_pos_left (2^u*(l*w+2)-1+g) hd
    unfold signer at sign
    change d*(2^u*(l*w+2)-1+g)+(3*(k*2^a)-1)+2*o≤10000000 at sign
    omega
  have ag : g≤10000000 := by omega
  have t : w^l ≤ 10000000*Fintype.card (layer w l s) := by
    change attempts w l s ≤ 10000000 at ag
    rw [attempts,←Nat.ceilDiv_eq_add_pred_div] at ag
    simpa [Nat.mul_comm] using (ceilDiv_le_iff_le_mul live).mp ag
  have cov := layer_bound w l s hl
  change Fintype.card (layer w l s)≤(l+v-1).choose (l-1) at cov
  have vol := cap.trans (t.trans (Nat.mul_le_mul_left _ (cov.trans (choose_bound ..))))
  have sum : 106≤l+v := by
    by_contra! low
    have e : 2^(l+v-1)≤(2:ℕ)^104 := Nat.pow_le_pow_right (by decide) (by omega)
    exact (by decide : ¬(2^128≤10000000*(2:ℕ)^104)) (vol.trans (Nat.mul_le_mul_left _ e))
  have lw : 128≤l*w := by
    have z := cap.trans (Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n:=w))) l)
    rw [←pow_mul,Nat.mul_comm w l] at z
    exact (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp z
  have uh : u≤16 := by
    by_contra! big
    have exp := Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) (show 17≤u by omega)
    have it := Nat.mul_le_mul exp (show 130≤l*w+2 by omega)
    norm_num at it
    omega
  have ah : a≤22 := by
    by_contra! big
    have exp := Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) (show 23≤a by omega)
    have it := Nat.le_mul_of_pos_left (2^a) hk
    unfold signer at sign
    norm_num at exp
    omega
  have du := Nat.mul_le_mul_left d uh
  have hdiv : (d*u+15)/16≤d := by omega
  have slope := Nat.mul_le_mul_left d (show 20564≤256*l+194*v by omega)
  have alg : 16*(bytes d u k m l)+36117+194*(verifier d u k m w l s+m+5*a+26) =
      41867+452*d+d*(256*l+194*v)+450*(d*u+k)+644*m+970*a := by
    simp only [bytes,verifier]
    dsimp [v]
    ring
  refine ⟨ah,?_⟩
  rw [alg]
  change 41867+21016*((d*u+15)/16)+450*(d*u+k)+644*((k-1)*a-22)+970*a≤_
  omega
def judge (T : ℕ) : List Pt → Pt → Bool
  | [],x => decide (T≤lb x ∨ 22<x.a)
  | e::es,x => if T≤lb x ∨ 22<x.a then true else
    if dom x e then judge T es {x with h:=e.h+1} &&
      judge T es {x with k:=e.k+1} && judge T es {x with a:=e.a+1}
    else judge T es x
theorem judge_ok {T : ℕ} (y : Pt) (ba : y.a≤22) (good : lb y<T)
    (es : List Pt) (x : Pt) (inside : dom x y) (done : judge T es x=true) :
    ∃ e∈es, dom y e := by
  have real : ¬(T≤lb x ∨ 22<x.a) := by have := lb_mono inside; have := inside.2.2; omega
  induction es generalizing x with
  | nil => simp [judge,real] at done
  | cons e es ih =>
    simp only [judge,ite_eq_right real] at done
    have later {z : Pt} (d : dom z y) (ok : judge T es z=true) : ∃ a∈e::es, dom y a := by
      have hz : ¬(T≤lb z ∨ 22<z.a) := by have := lb_mono d; have := d.2.2; omega
      obtain ⟨a,ha,hit⟩ := ih z d ok hz
      exact ⟨a,List.mem_cons_of_mem e ha,hit⟩
    split at done
    · simp only [Bool.and_eq_true] at done
      by_cases h : y.h≤e.h
      · by_cases k : y.k≤e.k
        · by_cases a : y.a≤e.a
          · exact ⟨e,List.mem_cons_self ..,h,k,a⟩
          · exact later (z:={x with a:=e.a+1}) ⟨inside.1,inside.2.1,Nat.lt_of_not_ge a⟩ done.2
        · exact later (z:={x with k:=e.k+1}) ⟨inside.1,Nat.lt_of_not_ge k,inside.2.2⟩ done.1.2
      · exact later (z:={x with h:=e.h+1}) ⟨Nat.lt_of_not_ge h,inside.2⟩ done.1.1
    · exact later inside done
end PorsGas
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
open PorsRadix
namespace PorsGas
def s16 : List (Pt×ℕ) := [(⟨46,78,2⟩,5),(⟨48,5,18⟩,2),(⟨48,13,6⟩,2),(⟨21,35,5⟩,7),(⟨32,9,11⟩,2),(⟨16,18,9⟩,8),(⟨16,9,15⟩,4),(⟨18,6,21⟩,3),(⟨48,18,4⟩,2),(⟨19,12,11⟩,4),(⟨16,5,22⟩,2),(⟨38,25,3⟩,2),(⟨27,19,6⟩,3),(⟨27,6,18⟩,2),(⟨30,10,9⟩,2),(⟨32,3,22⟩,2)]
def t16 : List Pt := [⟨2,10,17⟩,⟨13,7,19⟩]
def b16 : List Pt := s16.map Prod.fst ++ t16
theorem cover16 : judge 135191 b16 ⟨1,1,1⟩=true := by decide +kernel
theorem valid16 : s16.all (fun (x,j) ↦ PorsCut.valid 16 x.h x.k x.a j)=true := by decide +kernel
theorem bad16 {x : Pt} (hx : x∈b16) : 1/(2:ℚ)^128<PorsOrder.expectation 16 x.h x.k x.a := by
  rcases List.mem_append.mp hx with hs|ht
  · obtain ⟨⟨e,j⟩,he,rfl⟩ := List.mem_map.mp hs
    exact PorsCut.exact_bad 16 _ _ _ j ((List.all_eq_true.mp valid16) _ he)
  · simp only [t16,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · apply PorsCut.at_tail 16 2 10 17 8192
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · apply PorsCut.at_tail 16 13 7 19 4
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
def s20 : List (Pt×ℕ) := [(⟨50,95,2⟩,5),(⟨58,11,7⟩,2),(⟨16,43,7⟩,19),(⟨48,4,22⟩,2),(⟨16,14,13⟩,18),(⟨48,7,13⟩,2),(⟨32,31,4⟩,4),(⟨48,19,4⟩,2),(⟨19,18,9⟩,6),(⟨34,10,10⟩,2),(⟨32,16,7⟩,3),(⟨38,20,5⟩,3),(⟨32,12,9⟩,3),(⟨20,9,15⟩,4),(⟨32,5,22⟩,2),(⟨32,6,17⟩,2),(⟨32,9,12⟩,3),(⟨16,7,22⟩,18),(⟨16,10,17⟩,26),(⟨29,7,15⟩,2),(⟨59,1,5⟩,2)]
def t20 : List Pt := [⟨11,9,21⟩]
def b20 : List Pt := s20.map Prod.fst ++ t20
theorem cover20 : judge 153920 b20 ⟨1,1,1⟩=true := by decide +kernel
theorem valid20 : s20.all (fun (x,j) ↦ PorsCut.valid 20 x.h x.k x.a j)=true := by decide +kernel
theorem bad20 {x : Pt} (hx : x∈b20) : 1/(2:ℚ)^128<PorsOrder.expectation 20 x.h x.k x.a := by
  rcases List.mem_append.mp hx with hs|ht
  · obtain ⟨⟨e,j⟩,he,rfl⟩ := List.mem_map.mp hs
    exact PorsCut.exact_bad 20 _ _ _ j ((List.all_eq_true.mp valid20) _ he)
  · simp only [t20,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl
    · apply PorsCut.at_tail 20 11 9 21 256
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
theorem lower (p d u k a w l s m o : ℕ) (regime : p=16 ∨ p=20)
    (hd : 0<d) (hu : 0<u) (hk : 0<k) (ha : 0<a) (hl : 0<l) (_hw : 2≤w)
    (cap : 2^128≤w^l) (live : 0<Fintype.card (layer w l s))
    (start : (k-1)*a-22≤m) (sign : signer d u k a w l s o≤10000000)
    (safe : PorsOrder.expectation p (d*u) k a≤1/(2:ℚ)^128) :
    (if p=16 then 135191 else 153920) ≤
    16*(bytes d u k m l)+36117+194*(verifier d u k m w l s+m+5*a+26) := by
  obtain ⟨ba,bd⟩ := bounds d u k a w l s m o hd hk hl cap live start sign
  let x : Pt := ⟨d*u,k,a⟩
  have ins : dom ⟨1,1,1⟩ x := ⟨Nat.mul_pos hd hu,hk,ha⟩
  rcases regime with rfl|rfl
  · change 135191≤_
    by_contra! low
    obtain ⟨e,mem,H,K,A⟩ := judge_ok x ba (lt_of_le_of_lt bd low) _ _ ins cover16
    have le := PorsOrder.risk_antitone 16 _ _ _ _ _ _ hk H K A
    exact (not_lt_of_ge (le.trans safe)) (bad16 mem)
  · change 153920≤_
    by_contra! low
    obtain ⟨e,mem,H,K,A⟩ := judge_ok x ba (lt_of_le_of_lt bd low) _ _ ins cover20
    have le := PorsOrder.risk_antitone 20 _ _ _ _ _ _ hk H K A
    exact (not_lt_of_ge (le.trans safe)) (bad20 mem)
end PorsGas

end GLower

namespace CalibratedFloor

def price (b n : ℕ) := max (40*b)
  (16*b+(361175811518324500+1942041884816754*n+5000000000000)/10000000000000)

theorem affine_le_price (b n : ℕ) : 16*b+36117+194*n≤price b n := by
  unfold price
  apply le_trans _ (le_max_right _ _)
  have r : 36117+194*n ≤
      (361175811518324500+1942041884816754*n+5000000000000)/10000000000000 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<10000000000000)).2
    omega
  omega

/-- A tree height can be characterized without rounded floating-point logs. -/
def heightOf (k a t : ℕ) : Prop :=
  k*2^a≤2^t ∧ (t=0 ∨ 2^(t-1)<k*2^a)

theorem height_bound {k a t : ℕ} (hk : 0<k) (valid : heightOf k a t) : a≤t := by
  have pow : (2:ℕ)^a≤2^t :=
    (by simpa using Nat.mul_le_mul_right (2^a) (show 1≤k by omega) : 2^a≤k*2^a).trans valid.1
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp pow

theorem calibrated_dominates (b raw m k a t : ℕ) (hk : 0<k) (height : heightOf k a t) :
    16*b+36117+194*(raw+m+5*a+26)≤price b (raw+m+5*t+26) := by
  have le := height_bound hk height
  have ops := Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 5 le) (raw+m)) 26
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left 194 ops) (16*b+36117)).trans
    (affine_le_price b (raw+m+5*t+26))

end CalibratedFloor

namespace GlobalGas

open GLower.PorsRadix
open CalibratedFloor

/-- Enumerating the nonempty leaf subsets records the number of selected leaves
    and sibling digests. A one-sided selection contributes one extra sibling. -/
inductive Tree
  | leaf
  | fork (left right : Tree)

def subsets : Tree → List (ℕ×ℕ)
  | .leaf => [(1,0)]
  | .fork L R =>
    let left := subsets L
    let right := subsets R
    left.map (fun x ↦ (x.1,x.2+1)) ++ right.map (fun x ↦ (x.1,x.2+1)) ++
      left.flatMap (fun x ↦ right.map (fun y ↦ (x.1+y.1,x.2+y.2)))

def full : ℕ → Tree
  | 0 => .leaf
  | n+1 => .fork (full n) (full n)

def grow (a : ℕ) : ℕ → ℕ → Tree
  | 0,e => if e=0 then full a else full (a+1)
  | n+1,e => if e=0 then full (a+(n+1)) else
      if 2^(n+1)≤e then full (a+(n+2)) else
      .fork (grow a n (min e (2^n))) (grow a n (e-2^n))

def tree (k a : ℕ) := grow a k.log2 (k-2^k.log2)
def count (k a m : ℕ) :=
  ((subsets (tree k a)).filter fun z ↦ decide (z.1=k ∧ z.2≤m)).length
def grind (k a m : ℕ) :=
  let c := count k a m
  ((k*2^a).choose k+c-1)/c
def th (n : ℕ) := 30+6*((28+16*n+31)/32)
def signingGas (d u w l s : ℕ) :=
  42*(d*(2^u*(l*w+2)-1+attempts w l s))+(th l-42)*(d*2^u)
def passes (d u k a w l s m : ℕ) :=
  0<count k a m ∧
    100*(signingGas d u w l s+42*(3*(k*2^a)-1)+96*grind k a m) <
    111*(signingGas d u w l s+42*(k-1)*(3*2^a-1)+th (k-1)+96*2^a)
def cutoff (d u k a w l s m : ℕ) :=
  let b := (k-1)*a-22
  b≤m ∧ m≤b+19 ∧ 0<count k a b ∧
    (passes d u k a w l s m ∨ m=b+19) ∧
    ∀ j, b≤j → j<m → ¬passes d u k a w l s j

def pors (p g : ℕ) : Prop :=
  ∃ d u k a w l s m t : ℕ, 0<d ∧ 0<u ∧ 0<k ∧ 0<a ∧ 2≤w ∧ 0<l ∧
    2^128≤w^l ∧ 0<Fintype.card (layer w l s) ∧ cutoff d u k a w l s m ∧
    heightOf k a t ∧ signer d u k a w l s (grind k a m)≤10000000 ∧
    verifier d u k m w l s≤450 ∧
    GLower.PorsOrder.expectation p (d*u) k a≤1/(2:ℚ)^128 ∧
    g=price (bytes d u k m l) (verifier d u k m w l s+m+5*t+26)

def fors (fixed : Bool) (p g : ℕ) : Prop :=
  ∃ d u k a z w l s b v t : ℕ, 0<d ∧ 0<u ∧ 0<k ∧ 0<a ∧ 2≤w ∧ 0<l ∧
    (fixed=true → z=a) ∧ v≤450 ∧ t≤10000000 ∧
    GUpper.GasWitness.fors (2^p) d u k a z w l s b v t g

def floor (fixed : Bool) (p : ℕ) :=
  if p=16 then (if fixed then 135191 else 134547) else (if fixed then 153920 else 153705)

theorem attained (fixed : Bool) (p : ℕ) (queries : p=16 ∨ p=20) : fors fixed p (floor fixed p) := by
  obtain ⟨a,b,c,d⟩ := GUpper.GasWitness.calibrated
  rcases queries with rfl|rfl <;> cases fixed
  · exact ⟨1,13,9,17,20,6,50,181,3348,230,9813885,by decide,by decide,by decide,
      by decide,by decide,by decide,by decide,by decide,by decide,b⟩
  · exact ⟨1,14,9,17,17,6,50,180,3364,232,9741510,by decide,by decide,by decide,
      by decide,by decide,by decide,by decide,by decide,by decide,a⟩
  · exact ⟨2,13,8,15,19,7,46,199,3720,298,9455908,by decide,by decide,by decide,
      by decide,by decide,by decide,by decide,by decide,by decide,d⟩
  · exact ⟨2,12,7,18,18,6,50,179,3848,286,9564751,by decide,by decide,by decide,
      by decide,by decide,by decide,by decide,by decide,by decide,c⟩

theorem pors_exclusion (fixed : Bool) (p g : ℕ) (query : p=16 ∨ p=20) (ok : pors p g) :
    floor fixed p≤g := by
  obtain ⟨d,u,k,a,w,l,s,m,t,hd,hu,hk,ha,hw,hl,cap,live,ch,height,sign,_ver,sec,rfl⟩ := ok
  have start : (k-1)*a-22≤m := ch.1
  have low := GLower.PorsGas.lower p d u k a w l s m (grind k a m) query
    hd hu hk ha hl hw cap live start sign sec
  have result := low.trans (calibrated_dominates _ _ _ _ _ _ hk height)
  have cmp : floor fixed p ≤ (if p=16 then 135191 else 153920) := by
    rcases query with rfl|rfl <;> cases fixed <;> decide
  exact cmp.trans result

end GlobalGas

namespace GlobalGas

private theorem total_mass (q : ℕ) (p : ℚ) :
    GUpper.PorsMonotone.average q p (fun _ ↦ 1)=1 := by
  induction q with
  | zero => simp [GUpper.PorsMonotone.average,GUpper.PorsMonotone.mass]
  | succ q ih => rw [GUpper.PorsMonotone.avg_step,ih]; ring

theorem fors_exclusion (fixed : Bool) (p g : ℕ) (query : p=16 ∨ p=20) (ok : fors fixed p g) :
    floor fixed p≤g := by
  obtain ⟨d,u,k,a,z,w,l,s,b,v,t,hd,hu,hk,ha,hw,hl,fixedZeros,_ver,budget,
    hz,cap,live,risk,hb,hv,hs,hg⟩ := ok
  have two : 2≤k := by
    by_contra! low
    have only : k=1 := by omega
    subst k
    simp only [Nat.sub_self,pow_zero,total_mass,one_mul] at risk
    have small : (2:ℕ)^z≤10000000 := by rw [hs] at budget; omega
    have cast : (2:ℚ)^z≤10000000 := by exact_mod_cast small
    have no : ¬(2:ℚ)^128≤10000000 := by norm_num
    exact no (risk.trans cast)
  let high := decide (p=20)
  have qq : (if high then 1048576 else 65536) = 2^p := by
    rcases query with rfl|rfl <;> decide
  have sec : GFors.ForsRisk.risk (if high then 1048576 else 65536) (d*u) k a*2^128≤(2:ℚ)^z := by
    rw [qq]
    simpa only [GFors.ForsRisk.risk,GFors.ForsRisk.hit,GFors.ForsRisk.miss,
      GFors.PorsMonotone.average,GFors.PorsMonotone.mass,
      GUpper.PorsMonotone.average,GUpper.PorsMonotone.mass,Nat.cast_pow,Nat.cast_ofNat] using risk
  have signerEq : t=GFors.GasContour.sign d u k a z w l s := hs
  rw [signerEq] at budget
  have res := GFors.ForsGas.lower high fixed d u k a z w l s hd hu two ha hz
    (fun f ↦ (fixedZeros f).symm) hl (by omega) cap live budget sec
  have goalTarget : floor fixed p = GFors.ForsGas.target high fixed := by
    rcases query with rfl|rfl <;> cases fixed <;> decide
  have sizeEq : GFors.GasContour.size d (d*u) k a l = b := by
    unfold GFors.GasContour.size GFors.GasContour.nodes
    omega
  have verifyEq : GFors.GasContour.verify d u k a w l s = v := hv.symm
  rw [sizeEq,verifyEq] at res
  rw [goalTarget,hg]
  exact res

/-- The same feasible set supplies the four attaining rows and excludes every
    smaller calibrated gas cost. Here fixed=true selects z=a in FORS+C.
    Both true PORS tree traversal costs and all full-word WOTS target sums enter
    the feasible set. The result concerns the study's classical predicate. -/
theorem calibrated_minima (p : ℕ) (query : p=16 ∨ p=20) (fixed : Bool) :
    IsLeast {g : ℕ | fors fixed p g ∨ pors p g} (floor fixed p) := by
  refine ⟨Or.inl (attained fixed p query),?_⟩
  intro g ok
  rcases ok with yes|yes
  · exact fors_exclusion fixed p g query yes
  · exact pors_exclusion fixed p g query yes

end GlobalGas
namespace GlobalGas
def shortRound (n den : ℕ) :=
  let q:=n/den
  let r:=n%den
  q+(if den<2*r ∨ (2*r=den ∧ q%2=1) then 1 else 0)
def shortPrice (b v : ℕ) := max (40*b) (16*b+shortRound (36117580+194204*v) 1000)
private def fullExecution (v : ℕ) :=
  (361175811518324500+1942041884816754*(v+1)+5000000000000)/10000000000000
private theorem executionGap : (List.range 451).all (fun v ↦ decide (
  (36117580+194204*v+499)/1000≤shortRound (36117580+194204*v) 1000 ∧
  fullExecution v≤shortRound (36117580+194204*v) 1000+195))=true := by decide +kernel
theorem shortPrice_interval (b v : ℕ) (hv : v≤450) :
    max (40*b) (16*b+(36117580+194204*v+499)/1000)≤shortPrice b v ∧
    CalibratedFloor.price b (v+1)≤shortPrice b v+195 := by
  have tab:=of_decide_eq_true (List.all_eq_true.mp executionGap v (List.mem_range.mpr (by omega)))
  obtain ⟨low,high⟩:=tab
  change _≤shortPrice b v ∧ max (40*b) (16*b+fullExecution v)≤shortPrice b v+195
  unfold shortPrice
  omega
def forsShort (fixed : Bool) (p g : ℕ) : Prop :=
  ∃ d u k a z w l s b v t : ℕ, 0<d ∧ 0<u ∧ 0<k ∧ 0<a ∧ 2≤w ∧ 0<l ∧
    (fixed=true → z=a) ∧ v≤450 ∧ t≤10000000 ∧
    GUpper.GasWitness.fors (2^p) d u k a z w l s b v t (CalibratedFloor.price b (v+1)) ∧
    g=shortPrice b v
theorem forsShort_gap (fixed : Bool) (p g : ℕ) (query : p=16 ∨ p=20) (ok : forsShort fixed p g) :
    floor fixed p≤g+195 := by
  obtain ⟨d,u,k,a,z,w,l,s,b,v,t,dd,uu,kk,aa,ww,ll,zs,hv,ht,fc,rfl⟩:=ok
  have good : fors fixed p (CalibratedFloor.price b (v+1)) :=
    ⟨d,u,k,a,z,w,l,s,b,v,t,dd,uu,kk,aa,ww,ll,zs,hv,ht,fc⟩
  exact (fors_exclusion fixed p _ query good).trans (shortPrice_interval b v hv).2
theorem forsShort_exclusion (fixed : Bool) (p g : ℕ) (query : p=16 ∨ p=20) (ok : forsShort fixed p g) :
    (if p=16 then 127520 else 147693)<g := by
  have gap:=forsShort_gap fixed p g query ok
  have margin : (if p=16 then 127520 else 147693)+195<floor fixed p := by
    rcases query with rfl|rfl <;> cases fixed <;> decide
  omega
end GlobalGas
end SourceModel
section
section
namespace TerminalCheck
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


def attempts (w l s : ℕ) := (w^l+Fintype.card (layer w l s)-1)/Fintype.card (layer w l s)
end PorsRadix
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

/-- Decode the number of terms in a consecutive range of exponents,
    when the lower and selected ranges have too few terms to carry. -/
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
open PorsDecode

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

namespace HeadTerminal
abbrev Entry := Row × List (ℕ × ℕ)
def offset (e : Entry) (m : ℕ) := e.2[m-e.1.lo]?.getD (0,0)
def rowTest (G : ℕ) (e : Entry) := ((List.range e.2.length).all fun j ↦ test G e.1 (e.1.lo+j) (offset e (e.1.lo+j)).2)
def cell16_0 : Entry := (⟨1,14,9,17,41,9,93,114,132⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell16_0 : rowTest 127520 cell16_0=true := by decide +kernel
def cell16_1 : Entry := (⟨1,14,9,17,43,8,90,114,130⟩,[(118,375097),(118,375097),(118,375097),(118,375097),(118,375097),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell16_1 : rowTest 127520 cell16_1=true := by decide +kernel
def cell16_2 : Entry := (⟨1,14,9,17,44,8,89,114,129⟩,[(120,124837),(120,124837),(120,124837),(120,124837),(120,124837),(120,124837),(120,124837),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell16_2 : rowTest 127520 cell16_2=true := by decide +kernel
def cell16_3 : Entry := (⟨1,14,9,17,45,8,87,114,128⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell16_3 : rowTest 127520 cell16_3=true := by decide +kernel
def cell16_4 : Entry := (⟨1,14,9,17,46,7,86,114,127⟩,[(117,655829),(117,655829),(117,655829),(117,655829),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell16_4 : rowTest 127520 cell16_4=true := by decide +kernel
def cell16_5 : Entry := (⟨1,14,9,17,47,7,85,114,126⟩,[(117,655829),(117,655829),(117,655829),(117,655829),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell16_5 : rowTest 127520 cell16_5=true := by decide +kernel
def cell16_6 : Entry := (⟨1,14,9,17,48,7,83,114,125⟩,[(120,124837),(120,124837),(120,124837),(120,124837),(120,124837),(120,124837),(120,124837),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell16_6 : rowTest 127520 cell16_6=true := by decide +kernel
def cell16_7 : Entry := (⟨1,14,9,17,49,7,82,114,124⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell16_7 : rowTest 127520 cell16_7=true := by decide +kernel
def cell16_8 : Entry := (⟨1,14,9,17,50,6,81,114,123⟩,[(117,655829),(117,655829),(117,655829),(117,655829),(118,375097),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell16_8 : rowTest 127520 cell16_8=true := by decide +kernel
def cell16_9 : Entry := (⟨1,14,9,17,51,6,79,114,122⟩,[(117,655829),(117,655829),(117,655829),(117,655829),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell16_9 : rowTest 127520 cell16_9=true := by decide +kernel
def cell16_10 : Entry := (⟨1,14,9,17,52,6,78,114,121⟩,[(117,655829),(117,655829),(117,655829),(117,655829),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell16_10 : rowTest 127520 cell16_10=true := by decide +kernel
def cell16_11 : Entry := (⟨1,14,9,17,53,6,77,114,120⟩,[(119,215764),(119,215764),(119,215764),(119,215764),(119,215764),(119,215764),(0,0)])
private theorem pass_cell16_11 : rowTest 127520 cell16_11=true := by decide +kernel
def cell16_12 : Entry := (⟨1,14,9,17,54,6,75,114,119⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell16_12 : rowTest 127520 cell16_12=true := by decide +kernel
def cell16_13 : Entry := (⟨1,14,9,17,56,5,73,114,117⟩,[(117,655829),(117,655829),(117,655829),(117,655829)])
private theorem pass_cell16_13 : rowTest 127520 cell16_13=true := by decide +kernel
def cell16_14 : Entry := (⟨1,14,9,17,57,5,71,114,116⟩,[(116,1153053),(116,1153053),(116,1153053)])
private theorem pass_cell16_14 : rowTest 127520 cell16_14=true := by decide +kernel
def cell16_15 : Entry := (⟨1,14,9,17,58,5,70,114,115⟩,[(115,2038349),(115,2038349)])
private theorem pass_cell16_15 : rowTest 127520 cell16_15=true := by decide +kernel
def cell16_16 : Entry := (⟨1,14,9,17,59,5,69,114,114⟩,[(114,3622583)])
private theorem pass_cell16_16 : rowTest 127520 cell16_16=true := by decide +kernel
def cells16 := [cell16_0,cell16_1,cell16_2,cell16_3,cell16_4,cell16_5,cell16_6,cell16_7,cell16_8,cell16_9,cell16_10,cell16_11,cell16_12,cell16_13,cell16_14,cell16_15,cell16_16]
theorem cells16_pass : cells16.all (rowTest 127520)=true := by simp [cells16,pass_cell16_0,pass_cell16_1,pass_cell16_2,pass_cell16_3,pass_cell16_4,pass_cell16_5,pass_cell16_6,pass_cell16_7,pass_cell16_8,pass_cell16_9,pass_cell16_10,pass_cell16_11,pass_cell16_12,pass_cell16_13,pass_cell16_14,pass_cell16_15,pass_cell16_16]
def cell20_0 : Entry := (⟨2,11,8,17,43,8,79,97,112⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_0 : rowTest 147693 cell20_0=true := by decide +kernel
def cell20_1 : Entry := (⟨2,11,8,17,46,7,75,97,106⟩,[(103,357264),(103,357264),(103,357264),(103,357264),(103,357264),(103,357264),(103,357264),(0,0),(0,0),(0,0)])
private theorem pass_cell20_1 : rowTest 147693 cell20_1=true := by decide +kernel
def cell20_2 : Entry := (⟨2,11,8,17,47,7,73,97,104⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_2 : rowTest 147693 cell20_2=true := by decide +kernel
def cell20_3 : Entry := (⟨2,11,8,17,50,6,69,97,98⟩,[(98,6723034),(98,6723034)])
private theorem pass_cell20_3 : rowTest 147693 cell20_3=true := by decide +kernel
def cell20_4 : Entry := (⟨2,11,9,15,43,8,76,98,111⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_4 : rowTest 147693 cell20_4=true := by decide +kernel
def cell20_5 : Entry := (⟨2,11,9,15,46,7,72,98,105⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_5 : rowTest 147693 cell20_5=true := by decide +kernel
def cell20_6 : Entry := (⟨2,12,7,18,39,10,96,86,119⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_6 : rowTest 147693 cell20_6=true := by decide +kernel
def cell20_7 : Entry := (⟨2,12,7,18,41,9,93,86,115⟩,[(96,194704),(96,194704),(96,194704),(96,194704),(96,194704),(96,194704),(96,194704),(96,194704),(96,194704),(96,194704),(96,194704),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_7 : rowTest 147693 cell20_7=true := by decide +kernel
def cell20_8 : Entry := (⟨2,12,7,18,42,9,92,86,113⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_8 : rowTest 147693 cell20_8=true := by decide +kernel
def cell20_9 : Entry := (⟨2,12,7,18,43,8,90,86,111⟩,[(95,348742),(95,348742),(95,348742),(95,348742),(95,348742),(95,348742),(95,348742),(95,348742),(95,348742),(95,348742),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_9 : rowTest 147693 cell20_9=true := by decide +kernel
def cell20_10 : Entry := (⟨2,12,7,18,44,8,89,86,109⟩,[(95,348742),(95,348742),(95,348742),(95,348742),(95,348742),(95,348742),(95,348742),(95,348742),(95,348742),(95,348742),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_10 : rowTest 147693 cell20_10=true := by decide +kernel
def cell20_11 : Entry := (⟨2,12,7,18,45,8,88,86,107⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_11 : rowTest 147693 cell20_11=true := by decide +kernel
def cell20_12 : Entry := (⟨2,12,7,18,46,7,86,86,105⟩,[(95,348742),(95,348742),(95,348742),(95,348742),(95,348742),(95,348742),(95,348742),(95,348742),(95,348742),(95,348742),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_12 : rowTest 147693 cell20_12=true := by decide +kernel
def cell20_13 : Entry := (⟨2,12,7,18,47,7,85,86,103⟩,[(94,628388),(94,628388),(94,628388),(94,628388),(94,628388),(94,628388),(94,628388),(94,628388),(94,628388),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_13 : rowTest 147693 cell20_13=true := by decide +kernel
def cell20_14 : Entry := (⟨2,12,7,18,48,7,84,86,101⟩,[(95,348742),(95,348742),(95,348742),(95,348742),(95,348742),(95,348742),(95,348742),(95,348742),(95,348742),(95,348742),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_14 : rowTest 147693 cell20_14=true := by decide +kernel
def cell20_15 : Entry := (⟨2,12,7,18,49,7,82,86,99⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_15 : rowTest 147693 cell20_15=true := by decide +kernel
def cell20_16 : Entry := (⟨2,12,7,18,50,6,81,86,97⟩,[(94,628388),(94,628388),(94,628388),(94,628388),(94,628388),(94,628388),(94,628388),(94,628388),(94,628388),(97,109378),(97,109378),(97,109378)])
private theorem pass_cell20_16 : rowTest 147693 cell20_16=true := by decide +kernel
def cell20_17 : Entry := (⟨2,12,7,18,51,6,80,86,95⟩,[(94,628388),(94,628388),(94,628388),(94,628388),(94,628388),(94,628388),(94,628388),(94,628388),(94,628388),(0,0)])
private theorem pass_cell20_17 : rowTest 147693 cell20_17=true := by decide +kernel
def cell20_18 : Entry := (⟨2,12,7,18,52,6,78,86,93⟩,[(93,1138794),(93,1138794),(93,1138794),(93,1138794),(93,1138794),(93,1138794),(93,1138794),(93,1138794)])
private theorem pass_cell20_18 : rowTest 147693 cell20_18=true := by decide +kernel
def cell20_19 : Entry := (⟨2,12,7,18,53,6,77,86,91⟩,[(91,3805294),(91,3805294),(91,3805294),(91,3805294),(91,3805294),(91,3805294)])
private theorem pass_cell20_19 : rowTest 147693 cell20_19=true := by decide +kernel
def cell20_20 : Entry := (⟨2,12,7,18,54,6,76,86,89⟩,[(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_20 : rowTest 147693 cell20_20=true := by decide +kernel
def cell20_21 : Entry := (⟨2,12,8,16,39,10,90,90,118⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_21 : rowTest 147693 cell20_21=true := by decide +kernel
def cell20_22 : Entry := (⟨2,12,8,16,41,9,87,90,114⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_22 : rowTest 147693 cell20_22=true := by decide +kernel
def cell20_23 : Entry := (⟨2,12,8,16,43,8,85,90,110⟩,[(95,383848),(95,383848),(95,383848),(95,383848),(95,383848),(95,383848),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_23 : rowTest 147693 cell20_23=true := by decide +kernel
def cell20_24 : Entry := (⟨2,12,8,16,44,8,83,90,108⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_24 : rowTest 147693 cell20_24=true := by decide +kernel
def cell20_25 : Entry := (⟨2,12,8,16,45,8,82,90,106⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_25 : rowTest 147693 cell20_25=true := by decide +kernel
def cell20_26 : Entry := (⟨2,12,8,16,46,7,81,90,104⟩,[(95,383848),(95,383848),(95,383848),(95,383848),(95,383848),(95,383848),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_26 : rowTest 147693 cell20_26=true := by decide +kernel
def cell20_27 : Entry := (⟨2,12,8,16,47,7,79,90,102⟩,[(95,383848),(95,383848),(95,383848),(95,383848),(95,383848),(95,383848),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_27 : rowTest 147693 cell20_27=true := by decide +kernel
def cell20_28 : Entry := (⟨2,12,8,16,48,7,78,90,100⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_28 : rowTest 147693 cell20_28=true := by decide +kernel
def cell20_29 : Entry := (⟨2,12,8,16,49,7,77,90,98⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_29 : rowTest 147693 cell20_29=true := by decide +kernel
def cell20_30 : Entry := (⟨2,12,8,16,50,6,75,90,96⟩,[(95,383848),(95,383848),(95,383848),(95,383848),(95,383848),(95,383848),(0,0)])
private theorem pass_cell20_30 : rowTest 147693 cell20_30=true := by decide +kernel
def cell20_31 : Entry := (⟨2,12,8,16,51,6,74,90,94⟩,[(94,687682),(94,687682),(94,687682),(94,687682),(94,687682)])
private theorem pass_cell20_31 : rowTest 147693 cell20_31=true := by decide +kernel
def cell20_32 : Entry := (⟨2,12,8,16,52,6,73,90,92⟩,[(92,2248734),(92,2248734),(92,2248734)])
private theorem pass_cell20_32 : rowTest 147693 cell20_32=true := by decide +kernel
def cell20_33 : Entry := (⟨2,12,8,16,53,6,71,90,90⟩,[(0,0)])
private theorem pass_cell20_33 : rowTest 147693 cell20_33=true := by decide +kernel
def cell20_34 : Entry := (⟨2,12,8,17,46,7,72,97,104⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_34 : rowTest 147693 cell20_34=true := by decide +kernel
def cell20_35 : Entry := (⟨2,12,10,13,46,7,72,95,102⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_35 : rowTest 147693 cell20_35=true := by decide +kernel
def cell20_36 : Entry := (⟨2,13,8,16,43,8,82,90,108⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_36 : rowTest 147693 cell20_36=true := by decide +kernel
def cell20_37 : Entry := (⟨2,13,8,16,44,8,81,90,106⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_37 : rowTest 147693 cell20_37=true := by decide +kernel
def cell20_38 : Entry := (⟨2,13,8,16,46,7,78,90,102⟩,[(94,687682),(94,687682),(94,687682),(94,687682),(94,687682),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_38 : rowTest 147693 cell20_38=true := by decide +kernel
def cell20_39 : Entry := (⟨2,13,8,16,47,7,77,90,100⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_39 : rowTest 147693 cell20_39=true := by decide +kernel
def cell20_40 : Entry := (⟨2,13,8,16,50,6,73,90,94⟩,[(94,687682),(94,687682),(94,687682),(94,687682),(94,687682)])
private theorem pass_cell20_40 : rowTest 147693 cell20_40=true := by decide +kernel
def cell20_41 : Entry := (⟨2,13,8,16,51,6,72,90,92⟩,[(92,2248734),(92,2248734),(92,2248734)])
private theorem pass_cell20_41 : rowTest 147693 cell20_41=true := by decide +kernel
def cell20_42 : Entry := (⟨2,13,8,16,52,6,70,90,90⟩,[(0,0)])
private theorem pass_cell20_42 : rowTest 147693 cell20_42=true := by decide +kernel
def cell20_43 : Entry := (⟨2,13,9,14,43,8,81,90,107⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_43 : rowTest 147693 cell20_43=true := by decide +kernel
def cell20_44 : Entry := (⟨2,13,9,14,46,7,77,90,101⟩,[(91,495270),(91,495270),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_44 : rowTest 147693 cell20_44=true := by decide +kernel
def cell20_45 : Entry := (⟨2,13,9,14,47,7,76,90,99⟩,[(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)])
private theorem pass_cell20_45 : rowTest 147693 cell20_45=true := by decide +kernel
def cell20_46 : Entry := (⟨2,13,9,14,50,6,72,90,93⟩,[(91,495270),(91,495270),(92,277832),(0,0)])
private theorem pass_cell20_46 : rowTest 147693 cell20_46=true := by decide +kernel
def cell20_47 : Entry := (⟨2,13,9,14,51,6,70,90,91⟩,[(0,0),(0,0)])
private theorem pass_cell20_47 : rowTest 147693 cell20_47=true := by decide +kernel
def cells20 := [cell20_0,cell20_1,cell20_2,cell20_3,cell20_4,cell20_5,cell20_6,cell20_7,cell20_8,cell20_9,cell20_10,cell20_11,cell20_12,cell20_13,cell20_14,cell20_15,cell20_16,cell20_17,cell20_18,cell20_19,cell20_20,cell20_21,cell20_22,cell20_23,cell20_24,cell20_25,cell20_26,cell20_27,cell20_28,cell20_29,cell20_30,cell20_31,cell20_32,cell20_33,cell20_34,cell20_35,cell20_36,cell20_37,cell20_38,cell20_39,cell20_40,cell20_41,cell20_42,cell20_43,cell20_44,cell20_45,cell20_46,cell20_47]
theorem cells20_pass : cells20.all (rowTest 147693)=true := by simp [cells20,pass_cell20_0,pass_cell20_1,pass_cell20_2,pass_cell20_3,pass_cell20_4,pass_cell20_5,pass_cell20_6,pass_cell20_7,pass_cell20_8,pass_cell20_9,pass_cell20_10,pass_cell20_11,pass_cell20_12,pass_cell20_13,pass_cell20_14,pass_cell20_15,pass_cell20_16,pass_cell20_17,pass_cell20_18,pass_cell20_19,pass_cell20_20,pass_cell20_21,pass_cell20_22,pass_cell20_23,pass_cell20_24,pass_cell20_25,pass_cell20_26,pass_cell20_27,pass_cell20_28,pass_cell20_29,pass_cell20_30,pass_cell20_31,pass_cell20_32,pass_cell20_33,pass_cell20_34,pass_cell20_35,pass_cell20_36,pass_cell20_37,pass_cell20_38,pass_cell20_39,pass_cell20_40,pass_cell20_41,pass_cell20_42,pass_cell20_43,pass_cell20_44,pass_cell20_45,pass_cell20_46,pass_cell20_47]
end HeadTerminal
end TerminalCheck
end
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
namespace HeadContour
def lowPrice (b v : ℕ) := max (40*b) (16*b+(36117580+194204*v+499)/1000)
def hashLimit (G B : ℕ) := min 450 (((G-16*B)*1000-36117580-500)/194204)
private theorem hash_ok {G B b H : ℕ} (small : lowPrice B H<G) (hb : b≤B) (limit : H≤450) :
    H≤hashLimit G b := by
  apply le_min limit
  have st:=lt_of_le_of_lt (le_max_right _ _) small
  change 16*B+(36117580+194204*H+499)/1000<G at st
  omega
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
  have B := lt_of_le_of_lt (le_max_left _ _) sm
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
end HeadContour

namespace HeadContour
def roots : ℕ := 115588921703476614983852299649642115063051904501145569411840609656140756259287548202637155143117005322098485877208957426460541614582052079690741605449755225304901303685217202930866241525921417340230648297145989263149452427089050093715373666690529938397919254874403450220577007065304272943274600067902933344349739250880706598219288141716349551607486782856537306092507582737754801713306053739583716194004137404355524467994319339924919809210478876706160564201998390469698833961271111078828636171861631324447846487966670261504576950263511004617643273235959257233400824306220076026716155490174078058639510070437032133436002332249679078345600817906859274618963873994053784643438427565812418674875708951062782912698655359186900304658728806564337569455931916718529941753525466546076009662543529777973446263328070859317262649732254020871787928408429916494087431540508988390383588709467611880867884829553593566953856201539092307552446902706791701172858796632545886490343130042015376179742528544813848961037775321481602357661958494395053642046469953065658595618246400243595963955999114113273343557335338430247987418623681428001462451411336261489736956148233196689626604317519907020985962438319146207857757245641531609268605881777337309937725694499846398422418265581309304072322550707398649845643061486643149106055037850738506414175840792157617114403531616132117235470349676576605384209969578287030133228833888275624539908164038303641619070273620467937775775290118031728395017169352040687406480066115909487567231380481002767427849277938994921581719786894433440624451947269895844434487689607979393477407837073735075102470112810824321567171394204393455624706550483667777
def boxes16 : ℕ := 650820772323147432756839344638861187609325187630713352525277262679186742713476115445597337876633664315646473853162668276694848863718002810734541804299861724181765625199610272057101545600248220
def neg16 : ℕ := 15496665851260534543301880685975459862147157564767559998441748237712081524500556531833396623059582537569253281648558956351908336476905231314249383346720954529263286349146827345436486284310408385299152439780872979037359072024895243382216913832782033444713545857
def rows16 : ℕ := 129144743271876225268340950532395554275797714192159597848882700190074947339267823502424992764961664981654337131202289195180952582121316374371367668232269767616480353612198859026812202489459529775094976711807308474146379573582752257014079145354239703342335926431123937362759962314000573097994526944413892898456103829491747340748354947253134703110685882100534609692921345
def boxes20 : ℕ := 12667246861996644744238786344704499503267187244576814566194305616011768415331531794770528507966001833152573898754765634402772011867551351681494978763439835434298216635963195553947301352562840309135946809581408193421296115175358708899994050656917807793020437934395191331610511098106177773732807022771981193931742860886643505200738788869681895646177693537666360255906057416837272004364221441700897
def neg20 : ℕ := 21881514219958039848466060433677775972487436904876331961096872647597092302272207616830594314361566463694417125161615346368922846516391098856374162346780167829650536205954945650750381923117409550119610199508320273341122037246751905763614789816621439302401733817829275824710692064635466193303254587626185581239393091268633583982947102943657068635956043542892005093051451928647266669372825683354965979722712912816239024166296866433684324382778949275651653940829867706003221712486529
def rows20 : ℕ := 81685713925893704190424245944103451778431380334890791487121197528199761443697714824123737270937070009265653678254130107100894896833632619947383322822115574982024463531115918772128608219648631119139505326809247579791065553189753192214176536823032743617647334273009158325663351627563477014456044945792416605807610031673567994083639200075582291183886506400342343866654102308368084621391729357777534739846949623351594087849783254385150888298210296524928211493310683605730840021570023811326264393204684317874632796408708353275468540397378688130504564860407561411729066275757284215627611387009681658909999858458233353503361260012238565103392613889945015142999510383940839186413588065980955868458189572490007936582357282192884870375786626597250682150294147388323249381031586983878067479216556961352831841178311945948485289500119181247284495139748330019553125121956785022031630119650946342367566673057872661370066991328311024000068140180987167485124190908509508681874193379138004883292134741951711926817699558442057679992326785660501197498100484866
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
def field (rows i j : ℕ) := rows / (256^(9*i+j)) % 256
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
    (cost : ∀ D, 0<D → D≤5 → checkCost G D neg nn rows rn=true)
    (d u k a m o w l s : ℕ) (hd : 0<d) (hu : 0<u) (hk : 0<k) (ha : 0<a)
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
  have B := lt_of_le_of_lt (le_max_left _ _) sm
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
  have ct:=List.all_eq_true.mp (cost D dpos dhigh) i (List.mem_range.mpr hi)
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
private theorem part16 : partition boxes16 23 neg16 31 23 ⟨1,1,1,1⟩=true := by decide +kernel
private theorem cost16_1 : checkCost 127520 1 neg16 31 rows16 17=true := by decide +kernel
private theorem cost16_2 : checkCost 127520 2 neg16 31 rows16 17=true := by decide +kernel
private theorem cost16_3 : checkCost 127520 3 neg16 31 rows16 17=true := by decide +kernel
private theorem cost16_4 : checkCost 127520 4 neg16 31 rows16 17=true := by decide +kernel
private theorem cost16_5 : checkCost 127520 5 neg16 31 rows16 17=true := by decide +kernel
private theorem cost16 (D : ℕ) (hl : 0<D) (hh : D≤5) : checkCost 127520 D neg16 31 rows16 17=true := by
  interval_cases D
  · exact cost16_1
  · exact cost16_2
  · exact cost16_3
  · exact cost16_4
  · exact cost16_5
private theorem part20 : partition boxes20 47 neg20 57 47 ⟨1,1,1,1⟩=true := by decide +kernel
private theorem cost20_1 : checkCost 147693 1 neg20 57 rows20 48=true := by decide +kernel
private theorem cost20_2 : checkCost 147693 2 neg20 57 rows20 48=true := by decide +kernel
private theorem cost20_3 : checkCost 147693 3 neg20 57 rows20 48=true := by decide +kernel
private theorem cost20_4 : checkCost 147693 4 neg20 57 rows20 48=true := by decide +kernel
private theorem cost20_5 : checkCost 147693 5 neg20 57 rows20 48=true := by decide +kernel
private theorem cost20 (D : ℕ) (hl : 0<D) (hh : D≤5) : checkCost 147693 D neg20 57 rows20 48=true := by
  interval_cases D
  · exact cost20_1
  · exact cost20_2
  · exact cost20_3
  · exact cost20_4
  · exact cost20_5

theorem geometry (high : Bool) (d u k a m o w l s : ℕ) (hd : 0<d) (hu : 0<u)
    (hk : 0<k) (ha : 0<a) (hz : start k a≤m) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l)
    (live : 0<Fintype.card (layer w l s)) (sg : signer d u k a w l s o≤10000000)
    (ve : verifier d u k m w l s≤450)
    (sm : lowPrice (size d (d*u) k m l) (verifier d u k m w l s)<(if high then 147693 else 127520)) :
    covers (if high then boxes20 else boxes16) (if high then 47 else 23) ⟨d*u,k,a,1⟩ ∨
    ∃ i<(if high then 48 else 17), covered (if high then rows20 else rows16) i d u k a m w l s := by
  cases high
  · exact useTables (by decide) part16 cost16 d u k a m o w l s hd hu hk ha hz hl hw cap live sg ve sm
  · exact useTables (by decide) part20 cost20 d u k a m o w l s hd hu hk ha hz hl hw cap live sg ve sm
end HeadContour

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
namespace HeadlineRisk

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

def boxes16 : ℕ := 650820772323147432756839344638861187609325187630713352525277262679186742713476115445597337876633664315646473853162668276694848863718002810734541804299861724181765625199610272057101545600248220
private def cs16 : ℕ := 413559044723500857093544013772971888634971160839

private theorem checked16 : (List.range 23).all (test 16 boxes16 cs16)=true := by
  decide +kernel

theorem box16 (i : ℕ) (hi : i<23) :
    1/(2:ℚ)^128<PorsOrder.expectation 16 (coord boxes16 i 0) (coord boxes16 i 1) (coord boxes16 i 2) := by
  by_cases zero : cut cs16 i=0
  · have dense : ∀ j : Fin 23, cut cs16 j=0 → j.val=9 ∨ j.val=14 := by decide +kernel
    rcases dense ⟨i,hi⟩ zero with eq | eq
    · have fixed : i=9 := eq
      subst i
      apply PorsCut.at_tail 16 6 12 17 512
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=14 := eq
      subst i
      apply PorsCut.at_tail 16 6 21 14 512
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
  · exact sparse hi zero checked16

def boxes20 : ℕ := 12667246861996644744238786344704499503267187244576814566194305616011768415331531794770528507966001833152573898754765634402772011867551351681494978763439835434298216635963195553947301352562840309135946809581408193421296115175358708899994050656917807793020437934395191331610511098106177773732807022771981193931742860886643505200738788869681895646177693537666360255906057416837272004364221441700897
private def cs20 : ℕ := 473524249856371499563807516518277395237508793611226018990217728000257805604146903796377608324699272

private theorem checked20 : (List.range 47).all (test 20 boxes20 cs20)=true := by
  decide +kernel

theorem box20 (i : ℕ) (hi : i<47) :
    1/(2:ℚ)^128<PorsOrder.expectation 20 (coord boxes20 i 0) (coord boxes20 i 1) (coord boxes20 i 2) := by
  by_cases zero : cut cs20 i=0
  · have dense : ∀ j : Fin 47, cut cs20 j=0 → j.val=13 ∨ j.val=19 ∨ j.val=20 ∨ j.val=21 ∨ j.val=22 ∨ j.val=23 ∨ j.val=24 := by decide +kernel
    rcases dense ⟨i,hi⟩ zero with eq | eq | eq | eq | eq | eq | eq
    · have fixed : i=13 := eq
      subst i
      apply PorsCut.at_tail 20 8 21 16 2048
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=19 := eq
      subst i
      apply PorsCut.at_tail 20 9 12 17 1024
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=20 := eq
      subst i
      apply PorsCut.at_tail 20 12 11 18 128
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=21 := eq
      subst i
      apply PorsCut.at_tail 20 12 15 14 128
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=22 := eq
      subst i
      apply PorsCut.at_tail 20 13 10 18 64
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=23 := eq
      subst i
      apply PorsCut.at_tail 20 14 20 11 32
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
    · have fixed : i=24 := eq
      subst i
      apply PorsCut.at_tail 20 16 8 18 8
      · apply PorsTail.tail_lower <;> norm_num
      · decide +kernel
  · exact sparse hi zero checked20


/-- Every coordinatewise dominated nonempty PORS parameter triple violates
    the exact clipped occupancy risk, at the original signing-query budget. -/
theorem rejects (p boxes n i h k a : ℕ)
    (mode : (p=16 ∧ boxes=boxes16 ∧ n=23) ∨ (p=20 ∧ boxes=boxes20 ∧ n=47))
    (index : i<n) (hk : 0<k)
    (hh : h≤coord boxes i 0) (kk : k≤coord boxes i 1) (aa : a≤coord boxes i 2) :
    1/(2:ℚ)^128 < PorsOrder.expectation p h k a := by
  have transfer := PorsOrder.risk_antitone p _ _ _ _ _ _ hk hh kk aa
  rcases mode with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact (box16 i index).trans_le transfer
  · exact (box20 i index).trans_le transfer

end HeadlineRisk

open PorsRadix
namespace HeadContour
theorem residual (high : Bool) (d u k a m o w l s : ℕ) (hd : 0<d) (hu : 0<u)
    (hk : 0<k) (ha : 0<a) (hz : start k a≤m) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l)
    (live : 0<Fintype.card (layer w l s)) (sg : signer d u k a w l s o≤10000000)
    (ve : verifier d u k m w l s≤450)
    (sec : PorsOrder.expectation (if high then 20 else 16) (d*u) k a≤1/(2:ℚ)^128)
    (sm : lowPrice (bytes d u k m l) (verifier d u k m w l s)<(if high then 147693 else 127520)) :
    ∃ i<(if high then 48 else 17), covered (if high then rows20 else rows16) i d u k a m w l s := by
  have same : size d (d*u) k m l=bytes d u k m l := by unfold size bytes;ring
  rw [←same] at sm
  rcases geometry high d u k a m o w l s hd hu hk ha hz hl hw cap live sg ve sm with ⟨i,hi,hh,kk,aa,_⟩|ok
  · exfalso
    apply not_lt_of_ge sec
    apply HeadlineRisk.rejects (if high then 20 else 16) (if high then boxes20 else boxes16)
      (if high then 47 else 23) i (d*u) k a _ hi hk hh kk aa
    cases high <;> decide +kernel
  · exact ok
end HeadContour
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


private def g7_18 : Shape := (Shape.fork (full 20) (Shape.fork (full 19) (full 18)))
private def window_g7_18 : ℕ := 0x1573d4000000000000000000000000000000000612c10000000000000000000000000000000001b54740000000000000000000000000000000007a34e00000000000000000000000000000000021f54c000000000000000000000000000000000960ca00000000000000000000000

private theorem raw_g7_18 :
    let b : ℕ := 2^153
    let x := b^148
    let z := pack b x (x^(7+1)) g7_18 / x^7
    (z % b^(91+1) % (b-1), z / b^(91+1) % b^(97-91)) =
      (3652936490235154701111692024348672,window_g7_18) := by
  dsimp only
  simp only [g7_18,pack,pack_full]
  decide +kernel

private theorem counts_g7_18 (m : ℕ) (lower : 91≤m) (upper : m≤97) :
    count (tree 7 18) 7 m = (3652936490235154701111692024348672 + window_g7_18 % (2^153)^(m-91)) % (2^153-1) := by
  have shape : tree 7 18 = g7_18 := rfl
  rw [shape,←correct g7_18 7 m 148 (2^153) (by simp [g7_18,height,full_height])
    (by omega) (by simp [g7_18,leaves,full_leaves]),readCount,
    project _ _ 91 97 m (by decide) lower upper]
  have vals := Prod.mk.inj raw_g7_18
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^153)^(m-91)) % (2^153-1)) vals.1 vals.2

private theorem cost_7_18_91 : cost (tree 7 18) 7 18 91 = 3805294 :=
  evaluated 7 18 91 3652936490235154701111692024348672 3805294
    ((counts_g7_18 91 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_7_18_93 : cost (tree 7 18) 7 18 93 = 1138794 :=
  evaluated 7 18 93 12206329687112618323373103358672896 1138794
    ((counts_g7_18 93 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_7_18_94 : cost (tree 7 18) 7 18 94 = 628388 :=
  evaluated 7 18 94 22120902330066400397660396531744768 628388
    ((counts_g7_18 94 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_7_18_95 : cost (tree 7 18) 7 18 95 = 348742 :=
  evaluated 7 18 95 39859018336816243016297374168645632 348742
    ((counts_g7_18 95 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_7_18_96 : cost (tree 7 18) 7 18 96 = 194704 :=
  evaluated 7 18 96 71393173896256191872266956649529344 194704
    ((counts_g7_18 96 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_7_18_97 : cost (tree 7 18) 7 18 97 = 109378 :=
  evaluated 7 18 97 127086927648308365040999050714021888 109378
    ((counts_g7_18 97 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private def g8_16 : Shape := (full 19)
private def window_g8_16 : ℕ := 0x7d8c180000000000000000000000000000000000234f5b000000000000000000000000000000000009df0fa00000000000000000000000

private theorem raw_g8_16 :
    let b : ℕ := 2^161
    let x := b^153
    let z := pack b x (x^(8+1)) g8_16 / x^8
    (z % b^(92+1) % (b-1), z / b^(92+1) % b^(95-92)) =
      (62961882285460388891586499142680576,window_g8_16) := by
  dsimp only
  simp only [g8_16,pack,pack_full]
  decide +kernel

private theorem counts_g8_16 (m : ℕ) (lower : 92≤m) (upper : m≤95) :
    count (tree 8 16) 8 m = (62961882285460388891586499142680576 + window_g8_16 % (2^161)^(m-92)) % (2^161-1) := by
  have shape : tree 8 16 = g8_16 := rfl
  rw [shape,←correct g8_16 8 m 153 (2^161) (by simp [g8_16,height,full_height])
    (by omega) (by simp [g8_16,leaves,full_leaves]),readCount,
    project _ _ 92 95 m (by decide) lower upper]
  have vals := Prod.mk.inj raw_g8_16
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^161)^(m-92)) % (2^161-1)) vals.1 vals.2

private theorem cost_8_16_92 : cost (tree 8 16) 8 16 92 = 2248734 :=
  evaluated 8 16 92 62961882285460388891586499142680576 2248734
    ((counts_g8_16 92 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_8_16_94 : cost (tree 8 16) 8 16 94 = 687682 :=
  evaluated 8 16 94 205886724379025568941566210703556608 687682
    ((counts_g8_16 94 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_8_16_95 : cost (tree 8 16) 8 16 95 = 383848 :=
  evaluated 8 16 95 368856360913341826384007936050397184 383848
    ((counts_g8_16 95 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private def g8_17 : Shape := (full 20)
private def window_g8_17 : ℕ := 0x21655c00000000000000000000000000000000000009765f80000000000000000000000000000000000002aa42f8000000000000000000000000000000000000befb6200000000000000000000000000000000000035267d8000000000000000000000000

private theorem raw_g8_17 :
    let b : ℕ := 2^169
    let x := b^161
    let z := pack b x (x^(8+1)) g8_17 / x^8
    (z % b^(98+1) % (b-1), z / b^(98+1) % b^(103-98)) =
      (5391404312421997783162080553007448064,window_g8_17) := by
  dsimp only
  simp only [g8_17,pack,pack_full]
  decide +kernel

private theorem counts_g8_17 (m : ℕ) (lower : 98≤m) (upper : m≤103) :
    count (tree 8 17) 8 m = (5391404312421997783162080553007448064 + window_g8_17 % (2^169)^(m-98)) % (2^169-1) := by
  have shape : tree 8 17 = g8_17 := rfl
  rw [shape,←correct g8_17 8 m 161 (2^169) (by simp [g8_17,height,full_height])
    (by omega) (by simp [g8_17,leaves,full_leaves]),readCount,
    project _ _ 98 103 m (by decide) lower upper]
  have vals := Prod.mk.inj raw_g8_17
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^169)^(m-98)) % (2^169-1)) vals.1 vals.2

private theorem cost_8_17_98 : cost (tree 8 17) 8 17 98 = 6723034 :=
  evaluated 8 17 98 5391404312421997783162080553007448064 6723034
    ((counts_g8_17 98 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_8_17_103 : cost (tree 8 17) 8 17 103 = 357264 :=
  evaluated 8 17 103 101456233990815730016866826310083543040 357264
    ((counts_g8_17 103 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private def g9_14 : Shape := (Shape.fork (Shape.fork (Shape.fork (full 15) (full 14)) (full 15)) (full 16))
private def window_g9_14 : ℕ := 0x1ba252a40000000000000000000000

private theorem raw_g9_14 :
    let b : ℕ := 2^164
    let x := b^163
    let z := pack b x (x^(9+1)) g9_14 / x^9
    (z % b^(91+1) % (b-1), z / b^(91+1) % b^(92-91)) =
      (183337577899101592991831407256944640,window_g9_14) := by
  dsimp only
  simp only [g9_14,pack,pack_full]
  decide +kernel

private theorem counts_g9_14 (m : ℕ) (lower : 91≤m) (upper : m≤92) :
    count (tree 9 14) 9 m = (183337577899101592991831407256944640 + window_g9_14 % (2^164)^(m-91)) % (2^164-1) := by
  have shape : tree 9 14 = g9_14 := rfl
  rw [shape,←correct g9_14 9 m 163 (2^164) (by simp [g9_14,height,full_height])
    (by omega) (by simp [g9_14,leaves,full_leaves]),readCount,
    project _ _ 91 92 m (by decide) lower upper]
  have vals := Prod.mk.inj raw_g9_14
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^164)^(m-91)) % (2^164-1)) vals.1 vals.2

private theorem cost_9_14_91 : cost (tree 9 14) 9 14 91 = 495270 :=
  evaluated 9 14 91 183337577899101592991831407256944640 495270
    ((counts_g9_14 91 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_9_14_92 : cost (tree 9 14) 9 14 92 = 277832 :=
  evaluated 9 14 92 326821890900201289947108204322242560 277832
    ((counts_g9_14 92 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private def g9_17 : Shape := (Shape.fork (Shape.fork (Shape.fork (full 18) (full 17)) (full 18)) (full 19))
private def window_g9_17 : ℕ := 0xec3038800000000000000000000000000000000000000001137ceba000000000000000000000000000000000000000013f60d44000000000000000000000000000000000000000017008d3400000000000000000000000000000000000000001a5aa2f200000000000000000000000000000000000000001e059e0c0000000000000000000000000000

private theorem raw_g9_17 :
    let b : ℕ := 2^191
    let x := b^190
    let z := pack b x (x^(9+1)) g9_17 / x^9
    (z % b^(114+1) % (b-1), z / b^(114+1) % b^(120-114)) =
      (3364940236800263238778741881208277261484032,window_g9_17) := by
  dsimp only
  simp only [g9_17,pack,pack_full]
  decide +kernel

private theorem counts_g9_17 (m : ℕ) (lower : 114≤m) (upper : m≤120) :
    count (tree 9 17) 9 m = (3364940236800263238778741881208277261484032 + window_g9_17 % (2^191)^(m-114)) % (2^191-1) := by
  have shape : tree 9 17 = g9_17 := rfl
  rw [shape,←correct g9_17 9 m 190 (2^191) (by simp [g9_17,height,full_height])
    (by omega) (by simp [g9_17,leaves,full_leaves]),readCount,
    project _ _ 114 120 m (by decide) lower upper]
  have vals := Prod.mk.inj raw_g9_17
  exact congrArg₂ (fun x y : ℕ ↦ (x + y % (2^191)^(m-114)) % (2^191-1)) vals.1 vals.2

private theorem cost_9_17_114 : cost (tree 9 17) 9 17 114 = 3622583 :=
  evaluated 9 17 114 3364940236800263238778741881208277261484032 3622583
    ((counts_g9_17 114 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_9_17_115 : cost (tree 9 17) 9 17 115 = 2038349 :=
  evaluated 9 17 115 5980220306918571649620626083202896211607552 2038349
    ((counts_g9_17 115 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_9_17_116 : cost (tree 9 17) 9 17 116 = 1153053 :=
  evaluated 9 17 116 10571743184358187242267869328920067094740992 1153053
    ((counts_g9_17 116 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_9_17_117 : cost (tree 9 17) 9 17 117 = 655829 :=
  evaluated 9 17 117 18586824254667499201553732564678306603073536 655829
    ((counts_g9_17 117 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_9_17_118 : cost (tree 9 17) 9 17 118 = 375097 :=
  evaluated 9 17 118 32497708478716516262133498433013263338962944 375097
    ((counts_g9_17 118 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_9_17_119 : cost (tree 9 17) 9 17 119 = 215764 :=
  evaluated 9 17 119 56496095322795287280227082207069863239876608 215764
    ((counts_g9_17 119 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

private theorem cost_9_17_120 : cost (tree 9 17) 9 17 120 = 124837 :=
  evaluated 9 17 120 97645911592574057485419684864776541193764864 124837
    ((counts_g9_17 120 (by decide) (by decide)).trans (by decide +kernel))
    (by decide +kernel)

/-- Tuples (selected leaves, base depth, final cutoff, rounded trials). -/
def known (k a j L : ℕ) : Bool :=
  ([(7,18,91,3805294),
    (7,18,93,1138794),
    (7,18,94,628388),
    (7,18,95,348742),
    (7,18,96,194704),
    (7,18,97,109378),
    (8,16,92,2248734),
    (8,16,94,687682),
    (8,16,95,383848),
    (8,17,98,6723034),
    (8,17,103,357264),
    (9,14,91,495270),
    (9,14,92,277832),
    (9,17,114,3622583),
    (9,17,115,2038349),
    (9,17,116,1153053),
    (9,17,117,655829),
    (9,17,118,375097),
    (9,17,119,215764),
    (9,17,120,124837)] :
    List (ℕ×ℕ×ℕ×ℕ)).contains (k,a,j,L)

theorem work_lower (k a j L m : ℕ) (entry : known k a j L=true)
    (le : m≤j) (live : 0<count (tree k a) k m) :
    L ≤ cost (tree k a) k a m := by
  apply le_trans _ (earlier le live)
  simp only [known,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq] at entry
  rcases entry with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact (cost_7_18_91).ge
  · exact (cost_7_18_93).ge
  · exact (cost_7_18_94).ge
  · exact (cost_7_18_95).ge
  · exact (cost_7_18_96).ge
  · exact (cost_7_18_97).ge
  · exact (cost_8_16_92).ge
  · exact (cost_8_16_94).ge
  · exact (cost_8_16_95).ge
  · exact (cost_8_17_98).ge
  · exact (cost_8_17_103).ge
  · exact (cost_9_14_91).ge
  · exact (cost_9_14_92).ge
  · exact (cost_9_17_114).ge
  · exact (cost_9_17_115).ge
  · exact (cost_9_17_116).ge
  · exact (cost_9_17_117).ge
  · exact (cost_9_17_118).ge
  · exact (cost_9_17_119).ge
  · exact (cost_9_17_120).ge

end PorsCdfBounds
end
section
namespace GlobalGas
def shortRound (n den : ℕ) :=
  let q:=n/den
  let r:=n%den
  q+(if den<2*r ∨ (2*r=den ∧ q%2=1) then 1 else 0)
def shortPrice (b v : ℕ) := max (40*b) (16*b+shortRound (36117580+194204*v) 1000)

end GlobalGas
end
section
namespace HeadProblem
def pors (high : Bool) (g : ℕ) : Prop :=
  ∃ d u k a w l s m : ℕ, 0<d ∧ 0<u ∧ 0<k ∧ 0<a ∧ 2≤w ∧ 0<l ∧
    2^128≤w^l ∧ 0<Fintype.card (PorsRadix.layer w l s) ∧
    PorsModel.choice (PorsModel.tree k a) d u k a w l s m ∧
    PorsRadix.signer d u k a w l s (PorsModel.cost (PorsModel.tree k a) k a m)≤10000000 ∧
    PorsRadix.verifier d u k m w l s≤450 ∧
    PorsOrder.expectation (if high then 20 else 16) (d*u) k a≤1/(2:ℚ)^128 ∧
    g=GlobalGas.shortPrice (PorsRadix.bytes d u k m l) (PorsRadix.verifier d u k m w l s)
end HeadProblem
end
section
open TerminalCheck.HeadTerminal
namespace HeadProof

def countRows (high : Bool) := if high then 48 else 17
def target (high : Bool) := if high then 147693 else 127520
def packed (high : Bool) := if high then HeadContour.rows20 else HeadContour.rows16
def book (high : Bool) := if high then cells20 else cells16
def pick (high : Bool) (i : ℕ) : Entry := ((book high)[i]?).getD (⟨0,0,0,0,0,0,0,0,0⟩,[])
def aligned (p i : ℕ) (r : Row) : Prop :=
  r.d=HeadContour.field p i 0 ∧ r.u=HeadContour.field p i 1 ∧ r.k=HeadContour.field p i 2 ∧
  r.a=HeadContour.field p i 3 ∧ r.l=HeadContour.field p i 4 ∧ r.w=HeadContour.field p i 5 ∧
  r.v=HeadContour.field p i 6 ∧ r.lo=HeadContour.field p i 7 ∧ r.hi=HeadContour.field p i 8
instance (p i : ℕ) (r : Row) : Decidable (aligned p i r) := by unfold aligned; infer_instance
def consistent (high : Bool) (i : ℕ) :=
  let e := pick high i
  let r := e.1
  decide (aligned (packed high) i r ∧ r.lo=(r.k-1)*r.a-22 ∧
    min (r.lo+19) r.hi + 1 = r.lo + e.2.length) &&
    (List.range e.2.length).all fun j ↦
      let m := r.lo+j
      let obs := offset e m
      decide (obs.2=0 ∨ (m≤obs.1 ∧ PorsCdfBounds.known r.k r.a obs.1 obs.2=true))
private theorem tables (high : Bool) :
    (List.range (countRows high)).all (consistent high)=true := by cases high <;> decide +kernel
private theorem okRows (high : Bool) : (book high).all (rowTest (target high))=true := by
  cases high
  · exact cells16_pass
  · exact cells20_pass

private theorem measured {r : Row} {w s m L : ℕ}
    (ch : PorsModel.choice (PorsModel.tree r.k r.a) r.d r.u r.k r.a w r.l s m)
    (sg : PorsRadix.signer r.d r.u r.k r.a w r.l s
      (PorsModel.cost (PorsModel.tree r.k r.a) r.k r.a m)≤10000000)
    (lo : L≤PorsModel.cost (PorsModel.tree r.k r.a) r.k r.a m) :
    hyper r w s+f r+2*L≤10000000 ∧ ¬badRatio r m L (hyper r w s) := by
  let o := PorsModel.cost (PorsModel.tree r.k r.a) r.k r.a m
  have same : r.d*(2^r.u*(r.l*w+2)-1+PorsRadix.attempts w r.l s)=hyper r w s := by
    unfold hyper treeWork
    rw [Nat.mul_add]
    rfl
  change r.d*(2^r.u*(r.l*w+2)-1+PorsRadix.attempts w r.l s)+f r+2*o≤10000000 at sg
  rw [same] at sg
  change L≤o at lo
  refine ⟨by omega,?_⟩
  rintro ⟨notEnd,tooLarge⟩
  rcases ch.2.2.2.1 with yes|last
  · have good := yes.2
    have gasEq : PorsBaseAux.gas r.d r.u w r.l s = 42*hyper r w s+adjustment r := by
      unfold PorsBaseAux.gas
      rw [same]
      rfl
    change 100*(PorsBaseAux.gas r.d r.u w r.l s+42*f r+96*o) <
      111*(PorsBaseAux.gas r.d r.u w r.l s+42*(r.k-1)*(3*2^r.a-1)+th (r.k-1)+96*2^r.a) at good
    rw [gasEq] at good
    unfold reference at tooLarge
    omega
  · exact notEnd last

theorem fromRows (high : Bool) (d u k a m w l s : ℕ)
    (region : ∃ i<countRows high, HeadContour.covered (packed high) i d u k a m w l s)
    (ch : PorsModel.choice (PorsModel.tree k a) d u k a w l s m)
    (live : 0<Fintype.card (PorsRadix.layer w l s))
    (sg : PorsRadix.signer d u k a w l s (PorsModel.cost (PorsModel.tree k a) k a m)≤10000000)
    (ve : PorsRadix.verifier d u k m w l s≤450)
    (cheap : HeadContour.lowPrice (PorsRadix.bytes d u k m l) (PorsRadix.verifier d u k m w l s)<target high)
    (work_lower : ∀ k a j L m : ℕ, PorsCdfBounds.known k a j L=true → m≤j →
       0<PorsCdf.count (PorsModel.tree k a) k m → L≤PorsModel.cost (PorsModel.tree k a) k a m) : False := by
  obtain ⟨i,hi,reg⟩ := region
  let e := pick high i
  let r := e.1
  have limit : i<(book high).length := by
    have eq : (book high).length=countRows high := by cases high <;> decide
    omega
  have mem : e∈book high := by
    simp [e,pick,List.getElem?_eq_getElem limit]
  have checked := List.all_eq_true.mp (tables high) i (List.mem_range.mpr hi)
  change (decide (aligned (packed high) i r ∧ r.lo=(r.k-1)*r.a-22 ∧
       min (r.lo+19) r.hi + 1 = r.lo+e.2.length) && _)=true at checked
  simp only [Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨al,start,enough⟩,observations⟩ := checked
  obtain ⟨cd,cu,ck,ca,cl,cw,cv,cmin,cmax⟩ := reg
  obtain ⟨ad,au,ak,aa,al',aw,av,amin,amax⟩ := al
  replace cd := cd.trans ad.symm
  replace cu := cu.trans au.symm
  replace ck := ck.trans ak.symm
  replace ca := ca.trans aa.symm
  replace cl := cl.trans al'.symm
  subst d; subst u; subst k; subst a; subst l
  have ml : r.lo≤m := by omega
  have mt := ch.2.1
  have j : m-r.lo<e.2.length := by omega
  have mid : r.lo+(m-r.lo)=m := by omega
  let L := (offset e m).2
  have entry := List.all_eq_true.mp observations (m-r.lo) (List.mem_range.mpr j)
  change decide ((offset e (r.lo+(m-r.lo))).2=0 ∨
    (r.lo+(m-r.lo)≤(offset e (r.lo+(m-r.lo))).1 ∧
    PorsCdfBounds.known r.k r.a (offset e (r.lo+(m-r.lo))).1 (offset e (r.lo+(m-r.lo))).2=true))=true at entry
  rw [mid] at entry
  have lo : L≤PorsModel.cost (PorsModel.tree r.k r.a) r.k r.a m := by
    rcases of_decide_eq_true entry with zero|⟨before,known⟩
    · change (offset e m).2≤_
      rw [zero]
      omega
    · exact work_lower _ _ _ _ _ known before
        (lt_of_lt_of_le ch.2.2.1 (PorsBaseAux.counts_mono _ _ ch.1))
  have result := List.all_eq_true.mp (okRows high) e mem
  have row := List.all_eq_true.mp result (m-r.lo) (List.mem_range.mpr j)
  change test (target high) r (r.lo+(m-r.lo)) (offset e (r.lo+(m-r.lo))).2=true at row
  rw [mid] at row
  have both := measured ch sg lo
  exact sound row (aw ▸ cw) live (av ▸ cv) both.1 both.2 ve cheap

theorem lower_from_cdf (high : Bool) (g : ℕ) (ok : HeadProblem.pors high g)
    (priceLower : ∀ b v : ℕ, v≤450 → HeadContour.lowPrice b v≤GlobalGas.shortPrice b v)
    (work_lower : ∀ k a j L m : ℕ, PorsCdfBounds.known k a j L=true → m≤j →
       0<PorsCdf.count (PorsModel.tree k a) k m → L≤PorsModel.cost (PorsModel.tree k a) k a m) :
    target high≤g := by
  by_contra! cheap
  obtain ⟨d,u,k,a,w,l,s,m,hd,hu,hk,ha,hw,hl,cap,live,ch,sg,ve,risk,rfl⟩ := ok
  have low := (priceLower _ _ ve).trans_lt cheap
  have reg := HeadContour.residual high d u k a m _ w l s hd hu hk ha ch.1 hl (by omega)
    cap live sg ve risk low
  exact fromRows high d u k a m w l s reg ch live sg ve low work_lower

end HeadProof
end
end
section
namespace PorsCdfBounds
open PorsCdf PorsModel
theorem actual_17_114 : count (tree 9 17) 9 114=3364940236800263238778741881208277261484032 :=
  (counts_g9_17 114 (by decide) (by decide)).trans (by decide +kernel)
theorem actual_17_117 : count (tree 9 17) 9 117=18586824254667499201553732564678306603073536 :=
  (counts_g9_17 117 (by decide) (by decide)).trans (by decide +kernel)
theorem actual_17_118 : count (tree 9 17) 9 118=32497708478716516262133498433013263338962944 :=
  (counts_g9_17 118 (by decide) (by decide)).trans (by decide +kernel)
theorem actual_14_91 : count (tree 9 14) 9 91=183337577899101592991831407256944640 :=
  (counts_g9_14 91 (by decide) (by decide)).trans (by decide +kernel)
theorem actual_14_92 : count (tree 9 14) 9 92=326821890900201289947108204322242560 :=
  (counts_g9_14 92 (by decide) (by decide)).trans (by decide +kernel)
end PorsCdfBounds
namespace HeadlineUpper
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

namespace GasWitness

def nearestEven (n den : ℕ) :=
  (2*n+den-1+n/den%2)/(2*den)

def gas (bytes ops : ℕ) := max (40*bytes) (16*bytes+
  nearestEven (361175811518324500+1942041884816754*ops) 10000000000000)

def printedGas (bytes hashes : ℕ) := max (40*bytes) (16*bytes+
  nearestEven (36117580+194204*hashes) 1000)

end GasWitness

open Finset PorsMonotone GasMoment PorsOctopus PorsCdf PorsCapacity

namespace GasWitness

def nine (a : ℕ) : Shape :=
  let x := full a
  let y := Shape.fork x x
  Shape.fork (Shape.fork (Shape.fork y x) y) (Shape.fork y y)

def mergeChoices (ls rs : List (ℕ×ℕ)) :=
  ls.map (fun x ↦ (x.1,x.2+1)) ++ rs.map (fun x ↦ (x.1,x.2+1)) ++
  ls.flatMap (fun x ↦ rs.map (fun y ↦ (x.1+y.1,x.2+y.2)))

def perfectChoices (a : ℕ) : List (ℕ×ℕ) :=
  Nat.rec [(1,0)] (fun _ c ↦ mergeChoices c c) a

def authentication (a m : ℕ) :=
  let x := perfectChoices a
  let y := mergeChoices x x
  ((mergeChoices (mergeChoices (mergeChoices y x) y) (mergeChoices y y)).filter
    (fun z ↦ decide (z.1=9 ∧ z.2≤m))).length

private theorem listAt (a : ℕ) : perfectChoices a=choices (full a) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change mergeChoices (perfectChoices a) (perfectChoices a) = _
    rw [ih];rfl

theorem authentication_eq (a : ℕ) : authentication a=count (nine a) 9 := by
  funext m
  unfold authentication
  rw [listAt]
  rfl

def ceiling (n f : ℕ) := (n+f-1)/f
def th (l : ℕ) := 30+6*((28+16*l+31)/32)

def hyper (d u w l c : ℕ) := d*(2^u*(l*w+2)-1+ceiling (w^l) c)

def qualifies (d u k a w l c f : ℕ) : Prop :=
  let t := k*2^a
  let g := 42*hyper d u w l c + (th l-42)*(d*2^u)
  0<f ∧ 100*(g+42*(3*t-1)+96*ceiling (t.choose k) f) <
    111*(g+42*(k-1)*(3*2^a-1)+th (k-1)+96*2^a)

def checkedAt (F : ℕ→ℕ) (d u k a w l c m : ℕ) : Prop :=
  let b := (k-1)*a-22
  b≤m ∧ m<b+19 ∧ 0<F b ∧ qualifies d u k a w l c (F m) ∧
    ∀ i, (b ≤ i) → (i < m) → ¬qualifies d u k a w l c (F i)

def pors (q d u a w l s m bytes hashes signing headline calibrated : ℕ) : Prop :=
  let k := 9
  let t := k*2^a
  let c := words w l s
  let F := authentication a
  let p := 1/(2:ℚ)^(d*u)
  2^128≤w^l ∧ 0<c ∧ checkedAt F d u k a w l c m ∧
    average q p (fun r ↦ ((min (r*k) t).choose k : ℚ)) / t.choose k ≤ 1/(2:ℚ)^128 ∧
    bytes=32+16*(k+m)+d*(4+16*(l+u)) ∧
    hashes=1+k+m+d*((w-1)*l-s+2+u) ∧
    signing=hyper d u w l c+(3*t-1)+2*ceiling (t.choose k) (F m) ∧
    headline=printedGas bytes hashes ∧ calibrated=gas bytes (hashes+m+5*(a+4)+26)

private theorem filter_mono {I : Type} (p q : I→Bool) (xs : List I)
    (h : ∀ z, p z=true → q z=true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    cases hp : p z <;> cases hq : q z <;>
      simp [hp,hq] <;> first | omega | have := h z hp; simp [hq] at this

private theorem monotoneCount (T : Shape) (k : ℕ) {i j : ℕ} (h : i≤j) :
    count T k i≤count T k j := by
  apply filter_mono
  intro z hz
  exact decide_eq_true (show z.1=k ∧ z.2≤j from
    ⟨(of_decide_eq_true hz).1,(of_decide_eq_true hz).2.trans h⟩)

private theorem monotoneTest (d u k a w l c : ℕ) {f g : ℕ} (le : f≤g)
    (ok : qualifies d u k a w l c f) : qualifies d u k a w l c g := by
  obtain ⟨pos,old⟩ := ok
  have N : 0<(k*2^a).choose k :=
    Nat.choose_pos (Nat.le_mul_of_pos_right _ (by positivity))
  have form (n v : ℕ) (hn : 0<n) (hv : 0<v) : ceiling n v=(n-1)/v+1 := by
    unfold ceiling
    rw [show n+v-1=n-1+v by omega,Nat.add_div_right _ hv]
  have work : ceiling ((k*2^a).choose k) g ≤ ceiling ((k*2^a).choose k) f := by
    rw [form _ _ N (pos.trans_le le),form _ _ N pos]
    exact Nat.add_le_add_right (Nat.div_le_div_left le pos) 1
  exact ⟨pos.trans_le le,by omega⟩

private theorem prow (q d u a w l s m bytes hashes signing headline calibrated c start prev f : ℕ)
    (wc : words w l s=c) (atstart : count (nine a) 9 (8*a-22)=start)
    (old : count (nine a) 9 (m-1)=prev) (found : count (nine a) 9 m=f)
    (bound : moment q 9 (1/(2:ℚ)^(d*u)) * 9^9 /
      ((Nat.factorial 9 : ℚ)*((9*2^a).choose 9 : ℚ)) ≤ 1/(2:ℚ)^128)
    (crit : ¬qualifies d u 9 a w l c prev ∧ qualifies d u 9 a w l c f)
    (arith : 2^128≤w^l ∧ 0<c ∧ 8*a-22≤m ∧ m<8*a-22+19 ∧ 0<start ∧
      bytes=32+16*(9+m)+d*(4+16*(l+u)) ∧ hashes=1+9+m+d*((w-1)*l-s+2+u) ∧
      signing=hyper d u w l c+(3*(9*2^a)-1)+2*ceiling ((9*2^a).choose 9) f ∧
      headline=printedGas bytes hashes ∧ calibrated=gas bytes (hashes+m+5*(a+4)+26)) :
    pors q d u a w l s m bytes hashes signing headline calibrated := by
  obtain ⟨cap,cp,lo,hi,sp,hb,hv,hs,hg,hg'⟩ := arith
  subst c;subst start;subst prev;subst f
  unfold pors
  rw [authentication_eq]
  refine ⟨cap,cp,⟨lo,hi,sp,crit.2,?_⟩,(pors_upper q (d*u) 9 a).trans bound,hb,hv,hs,hg,hg'⟩
  intro i _ im ok
  exact crit.1 (monotoneTest _ _ _ _ _ _ _ (monotoneCount _ _ (by omega : i≤m-1)) ok)

end GasWitness

namespace GasWitness
private theorem packedNine (a m stride B c : ℕ) (hs : 9*(a+4)<stride) (hm : m<stride)
    (hr : (2*(9*2^a))^9<B-1)
    (answer : let X := B^stride
      let f := join B (X^10)
      let x := perfect B X (X^10) a
      let y := f x x
      readCount B X 9 m (f (f (f y x) y) (f y y))=c) :
    count (nine a) 9 m=c := by
  have size : leaves (nine a)=9*2^a := by simp [nine,leaves,full_leaves];ring
  have depth : height (nine a)=a+4 := by simp [nine,height,full_height]
  have h := correct (nine a) 9 m stride B (by rwa [depth]) hm (by rwa [size])
  rw [←h]
  simpa only [nine,pack,pack_full] using answer

private theorem c00 : count (nine 17) 9 114=3364940236800263238778741881208277261484032 :=
  PorsCdfBounds.actual_17_114

private theorem c01 : count (nine 17) 9 117=18586824254667499201553732564678306603073536 :=
  PorsCdfBounds.actual_17_117

private theorem c02 : count (nine 17) 9 118=32497708478716516262133498433013263338962944 :=
  PorsCdfBounds.actual_17_118

private theorem p0 : pors 65536 1 14 17 5 56 160 118 3188 208 9980271 127520 175877 := by
  apply prow 65536 1 14 17 5 56 160 118 3188 208 9980271 127520 175877 1295964608183054071268961816955863 3364940236800263238778741881208277261484032 18586824254667499201553732564678306603073536 32497708478716516262133498433013263338962944
    ((wordValue 5 56 160 (by decide)).trans (by decide +kernel)) c00 c01 c02
  · simp only [GasMoment.moment,Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · simp only [qualifies,Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · simp only [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel

private theorem c10 : count (nine 14) 9 90=102131648953693871165841193784328192 :=
  packedNine _ _ 163 (2^173) _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem c11 : count (nine 14) 9 91=183337577899101592991831407256944640 :=
  PorsCdfBounds.actual_14_91

private theorem c12 : count (nine 14) 9 92=326821890900201289947108204322242560 :=
  PorsCdfBounds.actual_14_92

private theorem p1 : pors 1048576 2 13 14 6 50 180 92 3672 272 8717353 147693 188088 := by
  apply prow 1048576 2 13 14 6 50 180 92 3672 272 8717353 147693 188088 583311340952280327232898573684065 102131648953693871165841193784328192 183337577899101592991831407256944640 326821890900201289947108204322242560
    ((wordValue 6 50 180 (by decide)).trans (by decide +kernel)) c10 c11 c12
  · simp only [GasMoment.moment,Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · simp only [qualifies,Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · simp only [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel

theorem headline : pors 65536 1 14 17 5 56 160 118 3188 208 9980271 127520 175877 ∧ pors 1048576 2 13 14 6 50 180 92 3672 272 8717353 147693 188088 := ⟨p0,p1⟩
end GasWitness

end HeadlineUpper
end
section
open PorsOctopus PorsCdf PorsModel PorsRadix PorsBaseAux
namespace HeadProblem
open HeadlineUpper

private theorem tree_nine (a : ℕ) : tree 9 a = GasWitness.nine a := rfl

private theorem test_nine (d u a w l s j : ℕ) :
    GasWitness.qualifies d u 9 a w l (GasWitness.words w l s)
      (count (tree 9 a) 9 j) ↔ accepts (tree 9 a) d u 9 a w l s j := by
  simp only [GasWitness.qualifies,accepts,cost,Nat.choose_eq_descFactorial_div_factorial]
  rfl

private theorem checked_nine (d u a w l s m : ℕ) (h :
    GasWitness.checkedAt (GasWitness.authentication a) d u 9 a w l (GasWitness.words w l s) m) :
    choice (tree 9 a) d u 9 a w l s m := by
  rw [GasWitness.authentication_eq,←tree_nine] at h
  obtain ⟨start,last,live,found,early⟩ := h
  exact ⟨start,last.le,live,Or.inl ((test_nine ..).mp found),fun i lo hi ok ↦
    early i lo hi ((test_nine ..).mpr ok)⟩

private theorem witness (high : Bool) (q d u a w l s m B H S G A : ℕ)
    (actual : GasWitness.pors q d u a w l s m B H S G A)
    (params : 0<d ∧ 0<u ∧ 0<a ∧ 2≤w ∧ 0<l)
    (limits : S≤10000000 ∧ H≤450)
    (queries : 2^(if high then 20 else 16)=q)
    (price : G=GlobalGas.shortPrice B H) : pors high G := by
  obtain ⟨hd,hu,ha,hw,hl⟩ := params
  obtain ⟨cap,live,chosen,risk,bytesEq,hashEq,signEq,_,_⟩ := actual
  have sb : S=signer d u 9 a w l s (cost (tree 9 a) 9 a m) := by
    rw [signEq,GasWitness.authentication_eq,←tree_nine,Nat.choose_eq_descFactorial_div_factorial]
    rfl
  have vb : H=verifier d u 9 m w l s := by
    rw [hashEq];unfold verifier;ring
  have bb : B=bytes d u 9 m l := by
    rw [bytesEq];unfold bytes;ring
  refine ⟨d,u,9,a,w,l,s,m,hd,hu,by decide,ha,hw,hl,cap,live,checked_nine _ _ _ _ _ _ _ chosen,
    sb ▸ limits.1,vb ▸ limits.2,?_,?_⟩
  · unfold PorsOrder.expectation
    rw [queries]
    exact risk
  · rw [←bb,←vb];exact price

theorem attained (high : Bool) : pors high (if high then 147693 else 127520) := by
  cases high
  · exact witness false 65536 1 14 17 5 56 160 118 3188 208 9980271 127520 175877
      GasWitness.headline.1 (by decide) (by decide) (by decide) (by decide)
  · exact witness true 1048576 2 13 14 6 50 180 92 3672 272 8717353 147693 188088
      GasWitness.headline.2 (by decide) (by decide) (by decide) (by decide)
end HeadProblem
end
section
namespace HeadProblem

/-- Exact least cost for the short, raw-verifier-hash EIP-7623 formula.
    The two alternatives use the same budgets and the actual signing
    conditions. Here fixed selects z=a for FORS+C. -/
theorem headline_minima (high fixed : Bool) :
    IsLeast {g : ℕ | SourceModel.GlobalGas.forsShort fixed (if high then 20 else 16) g ∨ pors high g}
      (if high then 147693 else 127520) := by
  refine ⟨Or.inr (attained high),?_⟩
  intro g live
  rcases live with f|p
  · cases high
    · exact (SourceModel.GlobalGas.forsShort_exclusion fixed 16 g (Or.inl rfl) f).le
    · exact (SourceModel.GlobalGas.forsShort_exclusion fixed 20 g (Or.inr rfl) f).le
  · exact HeadProof.lower_from_cdf high g p
      (fun b v hv ↦ (SourceModel.GlobalGas.shortPrice_interval b v hv).1) PorsCdfBounds.work_lower

end HeadProblem
end
