import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Sym.Card
import Mathlib.Tactic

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
