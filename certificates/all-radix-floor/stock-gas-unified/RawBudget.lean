import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Sym.Card
import Mathlib.Tactic
namespace RawBudget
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
open PorsRadix
namespace GasCappedFors
def nodes (K A : ℕ) := (K-1)*(A+1)
def size (D H K A l : ℕ) := 32+4*D+16*(nodes K A+H+D*l)
def maxD (G D H K A l : ℕ) := (450-(2+H+nodes K A+2*D))/D
def fixed (D U K A Z l W : ℕ) := D*(2^U*(l*W+2)-1)+(K-1)*(3*2^A-1)+1+2*2^Z
def sign (d u k a z w l s : ℕ) := d*(2^u*(l*w+2)-1+attempts w l s)+(k-1)*(3*2^a-1)+1+2*2^z
def verify (d u k a w l s : ℕ) := 2+d*u+nodes k a+d*((w-1)*l-s+2)

def gate (G D U H K A Z l W : ℕ) : Bool :=
  let F:=fixed D U K A Z l W
  let V:=maxD G D H K A l
  decide (size D H K A l<G ∧ F+D*W≤10000000 ∧
    W^l≤((10000000-F)/D)*((V+(l-1)).descFactorial (l-1)/(l-1).factorial))

private theorem fit {G d u k a z w l s D U H K A Z W : ℕ}
    (hd : 0<D) (lowD : D≤d) (lowU : U≤u) (lowH : H≤d*u) (lowK : K≤k)
    (lowA : A≤a) (lowZ : Z≤z) (lowW : W≤w) (hl : 0<l) (hw : 0<w)
    (live : 0<Fintype.card (layer w l s)) (sg : sign d u k a z w l s≤10000000)
    (ve : verify d u k a w l s≤450) (sm : size d (d*u) k a l<G) :
    gate G D U H K A Z l W = true ∧ (w-1)*l-s≤maxD G D H K A l := by
  let v:=(w-1)*l-s
  let g:=attempts w l s
  let f:=fixed D U K A Z l W
  have ne : nodes K A ≤ nodes k a := Nat.mul_le_mul (by omega) (by omega)
  have sz : size D H K A l ≤ size d (d*u) k a l := by
    have dl := Nat.mul_le_mul_right l lowD
    unfold size
    omega
  have hh := ve
  have hv : v≤maxD G D H K A l := by
    apply (Nat.le_div_iff_mul_le hd).2
    change 2+d*u+nodes k a+d*(v+2)≤450 at hh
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
end GasCappedFors

end

section
namespace GasCappedFors
open PorsRadix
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
def adjust (F : Bool) (D : ℕ) (p : Pt) : Pt := ⟨max p.h (D*heightStep D p),p.k,(if F then max p.a p.z else p.a),max p.z p.a⟩
def field (rows i j : ℕ) := rows / (256^(9*i+j)) % 256
def row (rows i D l : ℕ) (x : Pt) (W V : ℕ) :=
  D<5 ∧ D=field rows i 0 ∧ x.h=D*field rows i 1 ∧ x.k=field rows i 2 ∧
  x.a=field rows i 3 ∧ field rows i 4≤x.z ∧ x.z≤field rows i 8 ∧
  l=field rows i 5 ∧ field rows i 6≤W ∧ V≤field rows i 7

instance (r i D l : ℕ) (x : Pt) (w v : ℕ) : Decidable (row r i D l x w v) := by
  unfold row;infer_instance
def roots : ℕ := 344123409996430257870505808055245563330588143819448818168796469019264908676160524610777416640262952413273758566141386416042784899276351475308490021040708719857097624166259188721276298375727938551835567241809394548335075376775852940092406098037611836576978074656059680050594604161759317574971833312289457223647078469470840829145211992417714057862899787584044184158322839232054964737812850133712086161669655941160930923752151408585629917103746771583969648256999302522505725288898176480315868239925378892405708328263084356845005650042131826665773180954272044738554449929119933210281076476670595658271960527529103655281784556010359663986996812836141477209421711905784730842189838252164732000484900390864903165527759990562646416316822856940518161005009751316177960282800588980316938666379737813704957623552101655475532082403492365826939613522538680663001385889525684492002571075048556056581953106410781172997877336769931582770721048610695786710177313857091463599729626173452368138103378709418713450454766829786900982564902050880715512544683449668225278436102181693185447040898040229015374487066549748381151237139270217006585023549097335239721734402330268725607999898536600705371030164914513548132404381065203666801757212265779145546824945787312770529797072371948680733141757149274952762110472671500765861182171309668612441015211855625915576478282755988606105099381934218583847654807741760043190393544824043342611482558505325388281119254860426007094964036595729937000483996839406297498427859488301371440745424268262997075799200469255620120330979701718449658569413980488109950043552020090773646193435206854852742309794668553878971210915695936149699935664783086481716158690559594819272524829195852104705516434295237544622585646977320796894455898826929744949905557636277872557361915032129207859864685377
def low (l : ℕ) := roots/(8388608^(l-1))%8388608
private theorem root_test : (List.range 260).all
    (fun i ↦ decide ((low (i+1)-1)^(i+1)<2^128))=true := by decide +kernel
private theorem minw {l w : ℕ} (hl : 0<l) (bl : l≤260) (cap : 2^128≤w^l) : low l≤w := by
  by_contra! wrong
  have hm := List.all_eq_true.mp root_test (l-1) (List.mem_range.mpr (by omega))
  rw [show l-1+1=l by omega] at hm
  exact (not_lt_of_ge cap) (lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : w≤low l-1) _) (of_decide_eq_true hm))

def testGate (G D l : ℕ) (p : Pt) := gate G D (heightStep D p) p.h p.k p.a p.z l (low l)
def inRows (G D l rows nr : ℕ) (p : Pt) :=
 (List.range nr).any (fun i ↦ decide (row rows i D l p (low l) (maxD G D p.h p.k p.a l)))

def last (F : Bool) (G D l rows nr : ℕ) : ℕ → Pt → Bool
  | 0,p => !(testGate G D l (adjust F D p))
  | n+1,p =>
    let c:=adjust F D p
    if testGate G D l c then
      inRows G D l rows nr c &&
      last F G D l rows nr n {c with h:=c.h+1} &&
      last F G D l rows nr n {c with k:=c.k+1} &&
      last F G D l rows nr n {c with a:=c.a+1} &&
      last F G D l rows nr n {c with z:=c.z+1}
    else true

private theorem last_ok {F : Bool} {G D l rows nr : ℕ} (x : Pt)
    (close : ∀ p, dom p x → dom (adjust F D p) x)
    (real : ∀ p, dom p x → testGate G D l p=true)
    (n : ℕ) (p : Pt) (inside : dom p x) (yes : last F G D l rows nr n p=true) :
    ∃ i<nr, row rows i D l x (low l) (maxD G D x.h x.k x.a l) := by
  induction n generalizing p with
  | zero => simp [last,real _ (close p inside)] at yes
  | succ n ih =>
    let c:=adjust F D p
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

def checkCost (F : Bool) (G D neg nneg rows nr : ℕ) :=
  (List.range nneg).all (fun i ↦ (List.range (G/(16*D))).all
    (fun j ↦ last F G D (j+1) rows nr 4 (point neg i)))


private theorem useTables {F S : Bool} {G pos nr neg nn rows rn : ℕ}
    (bounds : G≤4084) (part : partition pos nr neg nn nr ⟨1,2,1,1⟩=true)
    (cost : ∀ D, 0<D → D≤5 → (S=true → D=1) → checkCost F G D neg nn rows rn=true)
    (d u k a z w l s : ℕ) (hd : 0<d) (hu : 0<u) (hk : 2≤k) (ha : 0<a)
    (hz : a≤z) (hl : 0<l) (hw : 0<w) (cap : 2^128≤w^l)
    (live : 0<Fintype.card (layer w l s)) (sg : sign d u k a z w l s≤10000000)
    (zf : F=true → a=z) (one : S=true → d=1) (ve : verify d u k a w l s≤450)
    (sm : size d (d*u) k a l<G) :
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
  unfold size at B
  have m := Nat.mul_le_mul_right l dlow
  have ll : l≤G/(16*D) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).2
    rw [show l*(16*D)=16*(D*l) by ring]
    omega
  have ll' : l≤260 := by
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
  have cl (p : Pt) (pp : dom p x) : dom (adjust F D p) x := by
    refine ⟨max_le pp.1 (Nat.mul_le_mul dlow (hh p pp)),pp.2.1,?_,
      max_le pp.2.2.2 (pp.2.2.1.trans hz)⟩
    change (if F then max p.a p.z else p.a)≤a
    split
    · exact max_le pp.2.2.1 (pp.2.2.2.trans (zf (by assumption)).symm.le)
    · exact pp.2.2.1
  have ff (p : Pt) (pp : dom p x) :=
    fit dpos dlow (hh p pp) pp.1 pp.2.1 pp.2.2.1 pp.2.2.2 wmin hl hw live sg ve sm
  have ct:=List.all_eq_true.mp (cost D dpos dhigh (fun hs ↦ by simp [D,one hs])) i (List.mem_range.mpr hi)
  have yes:=List.all_eq_true.mp ct (l-1) (List.mem_range.mpr (by omega))
  rw [show l-1+1=l by omega] at yes
  obtain ⟨j,hj,hit⟩ := last_ok x cl (fun p pp ↦ (ff p pp).1) 4 _ ins yes
  rcases hit with ⟨sd,dd,uu,kk,aa,zm,zM,ls,ww,vv⟩
  have vv' := (ff x ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩).2
  have eq := smallD sd
  rw [eq] at sd dd uu
  exact Or.inr ⟨j,hj,sd,dd,uu,kk,aa,zm,zM,ls,ww.trans wmin,vv'.trans vv⟩

end GasCappedFors
end


namespace GasCappedFors

/-- The stock FORS predicate averages occupancy to the power k over the binomial
    hit count at one hypertree leaf. The FORS+C cost equations still omit a tree. -/
def vanillaRisk (q h k a : ℕ) : ℚ := ForsRisk.risk q h (k+1) a

private def stockBoxes : ℕ := 38797929151534561687294102823632916899892472324331988611216163877633833609683762715010148892277686759583517491640229189680338337466379729168368717340750579467588971434253356051968376329790577676995640424504677853488020371647759
private def stockOutside : ℕ := 82585208575657113648885501896332808487403077126920688762854563761555316509965427984514211424162097323296088414732143642455243656752426383455803775082473014708351021172205144209469716954994739152557771866170588002793767524550155691899241577319805104070349797926854716305135478097040431093566056294581261421018523107921525005802982208521678066805897960188759876967645244997335113172555130970454069585756009287597347430705653050297761838366408470858538280713443558463852772228768316992280160503563671550809354972478611248521808644228266820502484076205819066905385839268029522565283555853950462834863863760965233164270429358611315081806275803223179521

private theorem stockPart :
    partition stockBoxes 27 stockOutside 77 27 ⟨1,2,1,1⟩=true := by
  decide +kernel

private theorem stockCost1 :
    checkCost true 3288 1 stockOutside 77 0 0=true := by
  decide +kernel

private theorem stockCost2 :
    checkCost true 3288 2 stockOutside 77 0 0=true := by
  decide +kernel

private theorem stockCost3 :
    checkCost true 3288 3 stockOutside 77 0 0=true := by
  decide +kernel

private theorem stockCost4 :
    checkCost true 3288 4 stockOutside 77 0 0=true := by
  decide +kernel

private theorem stockCost5 :
    checkCost true 3288 5 stockOutside 77 0 0=true := by
  decide +kernel

private theorem stockCost (d : ℕ) (hd : 0<d) (hu : d≤5)
    (_ : false=true → d=1) : checkCost true 3288 d stockOutside 77 0 0=true := by
  interval_cases d
  · exact stockCost1
  · exact stockCost2
  · exact stockCost3
  · exact stockCost4
  · exact stockCost5

private theorem stockEndpoints (i : ℕ) (hi : i<27) :
    1 < vanillaRisk (2^20) (point stockBoxes i).h (point stockBoxes i).k
      (point stockBoxes i).a * (2:ℚ)^128 := by
  interval_cases i
  · have fields : (point stockBoxes 0).h=15 ∧
        (point stockBoxes 0).k=90 ∧ (point stockBoxes 0).a=6 := by decide +kernel
    rw [fields.1,fields.2.1,fields.2.2]
    simpa only [vanillaRisk,pow_zero] using
      (ForsRisk.at_list 20 15 91 6 0 [64]
        (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  · have fields : (point stockBoxes 1).h=40 ∧
        (point stockBoxes 1).k=40 ∧ (point stockBoxes 1).a=3 := by decide +kernel
    rw [fields.1,fields.2.1,fields.2.2]
    simpa only [vanillaRisk,pow_zero] using
      (ForsRisk.at_list 20 40 41 3 0 [2]
        (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  · have fields : (point stockBoxes 2).h=15 ∧
        (point stockBoxes 2).k=22 ∧ (point stockBoxes 2).a=11 := by decide +kernel
    rw [fields.1,fields.2.1,fields.2.2]
    simpa only [vanillaRisk,pow_zero] using
      (ForsRisk.at_list 20 15 23 11 0 [49, 50]
        (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  · have fields : (point stockBoxes 3).h=44 ∧
        (point stockBoxes 3).k=13 ∧ (point stockBoxes 3).a=8 := by decide +kernel
    rw [fields.1,fields.2.1,fields.2.2]
    simpa only [vanillaRisk,pow_zero] using
      (ForsRisk.at_list 20 44 14 8 0 [1, 2]
        (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  · have fields : (point stockBoxes 4).h=44 ∧
        (point stockBoxes 4).k=5 ∧ (point stockBoxes 4).a=20 := by decide +kernel
    rw [fields.1,fields.2.1,fields.2.2]
    simpa only [vanillaRisk,pow_zero] using
      (ForsRisk.at_list 20 44 6 20 0 [1]
        (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  · have fields : (point stockBoxes 5).h=22 ∧
        (point stockBoxes 5).k=66 ∧ (point stockBoxes 5).a=4 := by decide +kernel
    rw [fields.1,fields.2.1,fields.2.2]
    simpa only [vanillaRisk,pow_zero] using
      (ForsRisk.at_list 20 22 67 4 0 [9, 10, 11, 12]
        (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  · have fields : (point stockBoxes 6).h=14 ∧
        (point stockBoxes 6).k=14 ∧ (point stockBoxes 6).a=15 := by decide +kernel
    rw [fields.1,fields.2.1,fields.2.2]
    simpa only [vanillaRisk,pow_zero] using
      (ForsRisk.at_list 20 14 15 15 0 [76, 77]
        (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  · have fields : (point stockBoxes 7).h=26 ∧
        (point stockBoxes 7).k=24 ∧ (point stockBoxes 7).a=6 := by decide +kernel
    rw [fields.1,fields.2.1,fields.2.2]
    simpa only [vanillaRisk,pow_zero] using
      (ForsRisk.at_list 20 26 25 6 0 [4]
        (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  · have fields : (point stockBoxes 8).h=36 ∧
        (point stockBoxes 8).k=7 ∧ (point stockBoxes 8).a=16 := by decide +kernel
    rw [fields.1,fields.2.1,fields.2.2]
    simpa only [vanillaRisk,pow_zero] using
      (ForsRisk.at_list 20 36 8 16 0 [1, 2]
        (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  · have fields : (point stockBoxes 9).h=14 ∧
        (point stockBoxes 9).k=10 ∧ (point stockBoxes 9).a=18 := by decide +kernel
    rw [fields.1,fields.2.1,fields.2.2]
    simpa only [vanillaRisk,pow_zero] using
      (ForsRisk.at_list 20 14 11 18 0 [73]
        (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  · have fields : (point stockBoxes 10).h=24 ∧
        (point stockBoxes 10).k=18 ∧ (point stockBoxes 10).a=8 := by decide +kernel
    rw [fields.1,fields.2.1,fields.2.2]
    simpa only [vanillaRisk,pow_zero] using
      (ForsRisk.at_list 20 24 19 8 0 [3, 4, 5]
        (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  · have fields : (point stockBoxes 11).h=28 ∧
        (point stockBoxes 11).k=11 ∧ (point stockBoxes 11).a=11 := by decide +kernel
    rw [fields.1,fields.2.1,fields.2.2]
    simpa only [vanillaRisk,pow_zero] using
      (ForsRisk.at_list 20 28 12 11 0 [2]
        (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  · have fields : (point stockBoxes 12).h=31 ∧
        (point stockBoxes 12).k=13 ∧ (point stockBoxes 12).a=9 := by decide +kernel
    rw [fields.1,fields.2.1,fields.2.2]
    simpa only [vanillaRisk,pow_zero] using
      (ForsRisk.at_list 20 31 14 9 0 [2]
        (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  · have fields : (point stockBoxes 13).h=36 ∧
        (point stockBoxes 13).k=16 ∧ (point stockBoxes 13).a=7 := by decide +kernel
    rw [fields.1,fields.2.1,fields.2.2]
    simpa only [vanillaRisk,pow_zero] using
      (ForsRisk.at_list 20 36 17 7 0 [1, 2]
        (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  · have fields : (point stockBoxes 14).h=15 ∧
        (point stockBoxes 14).k=11 ∧ (point stockBoxes 14).a=16 := by decide +kernel
    rw [fields.1,fields.2.1,fields.2.2]
    simpa only [vanillaRisk,pow_zero] using
      (ForsRisk.at_list 20 15 12 16 0 [41]
        (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  · have fields : (point stockBoxes 15).h=19 ∧
        (point stockBoxes 15).k=10 ∧ (point stockBoxes 15).a=15 := by decide +kernel
    rw [fields.1,fields.2.1,fields.2.2]
    simpa only [vanillaRisk,pow_zero] using
      (ForsRisk.at_list 20 19 11 15 0 [4, 5, 6, 7, 8, 9, 10, 11]
        (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  · have fields : (point stockBoxes 16).h=26 ∧
        (point stockBoxes 16).k=75 ∧ (point stockBoxes 16).a=3 := by decide +kernel
    rw [fields.1,fields.2.1,fields.2.2]
    simpa only [vanillaRisk,pow_zero] using
      (ForsRisk.at_list 20 26 76 3 0 [5, 6, 7, 8]
        (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  · have fields : (point stockBoxes 17).h=28 ∧
        (point stockBoxes 17).k=6 ∧ (point stockBoxes 17).a=20 := by decide +kernel
    rw [fields.1,fields.2.1,fields.2.2]
    simpa only [vanillaRisk,pow_zero] using
      (ForsRisk.at_list 20 28 7 20 0 [1, 2]
        (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  · have fields : (point stockBoxes 18).h=12 ∧
        (point stockBoxes 18).k=25 ∧ (point stockBoxes 18).a=13 := by decide +kernel
    rw [fields.1,fields.2.1,fields.2.2]
    simpa only [vanillaRisk,pow_zero] using
      (ForsRisk.at_list 20 12 26 13 0 [277, 278, 279, 280]
        (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  · have fields : (point stockBoxes 19).h=19 ∧
        (point stockBoxes 19).k=8 ∧ (point stockBoxes 19).a=18 := by decide +kernel
    rw [fields.1,fields.2.1,fields.2.2]
    simpa only [vanillaRisk,pow_zero] using
      (ForsRisk.at_list 20 19 9 18 0 [5, 6, 7, 8]
        (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  · have fields : (point stockBoxes 20).h=23 ∧
        (point stockBoxes 20).k=8 ∧ (point stockBoxes 20).a=16 := by decide +kernel
    rw [fields.1,fields.2.1,fields.2.2]
    simpa only [vanillaRisk,pow_zero] using
      (ForsRisk.at_list 20 23 9 16 0 [3]
        (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  · have fields : (point stockBoxes 21).h=23 ∧
        (point stockBoxes 21).k=14 ∧ (point stockBoxes 21).a=10 := by decide +kernel
    rw [fields.1,fields.2.1,fields.2.2]
    simpa only [vanillaRisk,pow_zero] using
      (ForsRisk.at_list 20 23 15 10 0 [3, 4, 5]
        (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  · have fields : (point stockBoxes 22).h=24 ∧
        (point stockBoxes 22).k=7 ∧ (point stockBoxes 22).a=18 := by decide +kernel
    rw [fields.1,fields.2.1,fields.2.2]
    simpa only [vanillaRisk,pow_zero] using
      (ForsRisk.at_list 20 24 8 18 0 [2, 3]
        (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  · have fields : (point stockBoxes 23).h=24 ∧
        (point stockBoxes 23).k=10 ∧ (point stockBoxes 23).a=13 := by decide +kernel
    rw [fields.1,fields.2.1,fields.2.2]
    simpa only [vanillaRisk,pow_zero] using
      (ForsRisk.at_list 20 24 11 13 0 [2, 3]
        (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  · have fields : (point stockBoxes 24).h=25 ∧
        (point stockBoxes 24).k=9 ∧ (point stockBoxes 24).a=14 := by decide +kernel
    rw [fields.1,fields.2.1,fields.2.2]
    simpa only [vanillaRisk,pow_zero] using
      (ForsRisk.at_list 20 25 10 14 0 [2, 3]
        (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  · have fields : (point stockBoxes 25).h=28 ∧
        (point stockBoxes 25).k=8 ∧ (point stockBoxes 25).a=15 := by decide +kernel
    rw [fields.1,fields.2.1,fields.2.2]
    simpa only [vanillaRisk,pow_zero] using
      (ForsRisk.at_list 20 28 9 15 0 [1, 2]
        (by decide) (by decide) (by decide +kernel) (by decide +kernel))
  · have fields : (point stockBoxes 26).h=31 ∧
        (point stockBoxes 26).k=9 ∧ (point stockBoxes 26).a=13 := by decide +kernel
    rw [fields.1,fields.2.1,fields.2.2]
    simpa only [vanillaRisk,pow_zero] using
      (ForsRisk.at_list 20 31 10 13 0 [1, 2]
        (by decide) (by decide) (by decide +kernel) (by decide +kernel))

/-- At q=2^20 the stock risk excludes every full-word fixed-zero FORS+C
    signature below 3288 bytes under the two hash budgets, for all layer counts. -/
theorem stock_q20_lower (d u k a w l s : ℕ)
    (hd : 0<d) (hu : 0<u) (hk : 2≤k) (ha : 0<a) (hl : 0<l) (hw : 0<w)
    (cap : 2^128≤w^l) (live : 0<Fintype.card (PorsRadix.layer w l s))
    (verifier : verify d u k a w l s≤450)
    (signer : sign d u k a a w l s≤10000000)
    (secure : vanillaRisk (2^20) (d*u) k a≤1/(2:ℚ)^128) :
    3288≤size d (d*u) k a l := by
  by_contra! cheap
  rcases useTables (by decide) stockPart stockCost d u k a a w l s hd hu hk ha
    le_rfl hl hw cap live signer (fun _ ↦ rfl) (by intro impossible; cases impossible) verifier cheap with risk | ⟨i,hi,_⟩
  · obtain ⟨i,hi,hh,hk',ha',_⟩ := risk
    have mono := ForsRisk.risk_antitone (q := 2^20) hh (Nat.add_le_add_right hk' 1) ha'
    have bad : 1 < vanillaRisk (2^20) (d*u) k a * (2:ℚ)^128 :=
      (stockEndpoints i hi).trans_le (mul_le_mul_of_nonneg_right mono (by positivity))
    have threshold := (le_div_iff₀ (by positivity : (0:ℚ)<(2:ℚ)^128)).mp secure
    exact (not_lt_of_ge threshold) bad
  · omega

end GasCappedFors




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


end GasWitness

open Finset

namespace StockFors

/-- Vanilla FORS with eight trees of depth sixteen. The binomial hit parameter
    is the probability of one selected hypertree leaf. -/
def vanillaRisk (q h : ℕ) : ℚ :=
  PorsMonotone.average q (1/(2:ℚ)^h) (fun r ↦ (1-(1-1/(2:ℚ)^16)^r)^8)

private def momentEnvelope (p : ℚ) :=
  ∑ j ∈ range 9, (Nat.stirlingSecond 8 j : ℚ)*p^j

private theorem binomial_le_envelope (q : ℕ) (p : ℚ) (hp : 0≤p) :
    GasMoment.moment q 8 p≤momentEnvelope ((q:ℚ)*p) := by
  unfold GasMoment.moment momentEnvelope
  apply sum_le_sum
  intro j _
  have falling : (j.factorial:ℚ)*q.choose j≤(q:ℚ)^j := by
    exact_mod_cast (by
      rw [←Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow q j : j.factorial*q.choose j≤q^j)
  calc
    _ = (Nat.stirlingSecond 8 j : ℚ)*((j.factorial:ℚ)*q.choose j)*p^j := by ring
    _ ≤ (Nat.stirlingSecond 8 j : ℚ)*(q:ℚ)^j*p^j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left falling (by positivity)) (pow_nonneg hp _)
    _ = _ := by rw [mul_pow]; ring

private theorem envelope_mono {p r : ℚ} (hp : 0≤p) (hr : p≤r) :
    momentEnvelope p≤momentEnvelope r := by
  unfold momentEnvelope
  apply sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hr _) (by positivity)

private theorem envelope_value : momentEnvelope (1/16)=3527912385/4294967296 := by
  norm_num [momentEnvelope, Finset.sum_range_succ, Nat.stirlingSecond]

theorem risk_le_moment_fraction (q h : ℕ) (mean : 16*q≤2^h) :
    vanillaRisk q h≤(3527912385:ℚ)/(2:ℚ)^160 := by
  have cast : (16:ℚ)*(q:ℚ)≤(2:ℚ)^h := by exact_mod_cast mean
  have mean' : (q:ℚ)*(1/(2:ℚ)^h)≤1/16 := by
    calc
      _ = (q:ℚ)/(2:ℚ)^h := by ring
      _ ≤ 1/16 := (div_le_div_iff₀ (by positivity) (by norm_num)).2 (by simpa [mul_comm] using cast)
  have bound := (binomial_le_envelope q (1/(2:ℚ)^h) (by positivity)).trans
    (envelope_mono (by positivity) mean')
  have occ := GasMoment.fors_upper q h 9 16
  change vanillaRisk q h≤GasMoment.moment q 8 (1/(2:ℚ)^h)*(1/(2:ℚ)^16)^8 at occ
  have scaled : GasMoment.moment q 8 (1/(2:ℚ)^h)*(1/(2:ℚ)^16)^8 ≤
      momentEnvelope (1/16)*(1/(2:ℚ)^16)^8 :=
    mul_le_mul_of_nonneg_right bound (by positivity)
  refine occ.trans (scaled.trans ?_)
  rw [envelope_value]
  norm_num

theorem risk_le_128 (q h : ℕ) (mean : 16*q≤2^h) :
    vanillaRisk q h≤1/(2:ℚ)^128 :=
  (risk_le_moment_fraction q h mean).trans (by norm_num)

theorem stock_q20 : vanillaRisk (2^20) 24≤1/(2:ℚ)^128 :=
  risk_le_128 _ _ (by decide)

/-- All-nonzero EIP-7623 gas with the source regression and ties-to-even.
    The argument `ops` includes the extra FORS+C calibration operation. -/
def calibratedGas (bytes ops : ℕ) :=
  let n := 361175811518324500+1942041884816754*ops
  let den := 10000000000000
  let rounded := (2*n+den-1+n/den%2)/(2*den)
  max (40*bytes) (16*bytes+rounded)

/-- Exact FORS+C cost equations at `h=24`, `d=2`, `k=8`, and `a=z=16`.
    The WOTS word has full 128-bit capacity and a nonempty target layer. -/
def costs (w l s bytes hashes signing gas : ℕ) : Prop :=
  let c := GasWitness.words w l s
  let nodes := 7*17
  2≤w ∧ 0<l ∧ 2^128≤w^l ∧ 0<c ∧
    bytes=32+4*2+16*(24+nodes+2*l) ∧
    hashes=2+24+nodes+2*((w-1)*l-s+2) ∧
    signing=2*(2^12*(l*w+2)-1+(w^l+c-1)/c)+7*(3*2^16-1)+1+2*2^16 ∧
    gas=calibratedGas bytes (hashes+1)

theorem byteWitness : costs 20 30 422 3288 445 9532368 175341 := by
  have words : GasWitness.words 20 30 422=694200346091562779220213151609650 :=
    (GasWitness.wordValue 20 30 422 (by decide)).trans (by decide +kernel)
  unfold costs
  rw [words]
  decide +kernel

theorem gasWitness : costs 7 46 201 3800 299 9202786 155179 := by
  have words : GasWitness.words 7 46 201=297167295586408633705843842752924 :=
    (GasWitness.wordValue 7 46 201 (by decide)).trans (by decide +kernel)
  unfold costs
  rw [words]
  decide +kernel

/-- The stock security predicate is certified under a mean hit count of at
    most 1/16. The cost rows attest two concrete parameter sets. -/
theorem result :
    (∀ q h : ℕ, 16*q≤2^h → vanillaRisk q h≤1/(2:ℚ)^128) ∧
    costs 20 30 422 3288 445 9532368 175341 ∧
    costs 7 46 201 3800 299 9202786 155179 :=
  ⟨risk_le_128, byteWitness, gasWitness⟩

end StockFors


namespace StockMinimum

open GasCappedFors

/-- Full-word WOTS+C/FORS+C with the stock vanilla risk, the source signer
    rule z=a, and both hash caps. The flags restrict the layer count and add
    the calibrated gas limit independently. -/
def feasible (multiple gasCap : Bool) (bytes : ℕ) : Prop :=
  ∃ d u k a w l s : ℕ,
    0 < d ∧ (multiple = true → 2 ≤ d) ∧ 0 < u ∧ 2 ≤ k ∧ 0 < a ∧
    2 ≤ w ∧ 0 < l ∧ 2^128 ≤ w^l ∧ 0 < Fintype.card (PorsRadix.layer w l s) ∧
    GasCappedFors.vanillaRisk (2^20) (d*u) k a ≤ 1/(2:ℚ)^128 ∧
    sign d u k a a w l s ≤ 10000000 ∧ verify d u k a w l s ≤ 450 ∧
    (gasCap = true → StockFors.calibratedGas bytes (verify d u k a w l s + 1) ≤ 189168) ∧
    bytes = size d (d*u) k a l

private theorem risk_eq (q h : ℕ) :
    GasCappedFors.vanillaRisk q h 8 16 = StockFors.vanillaRisk q h := by
  unfold GasCappedFors.vanillaRisk StockFors.vanillaRisk ForsRisk.risk
  apply congrArg (PorsMonotone.average q (1/(2:ℚ)^h))
  funext r
  simp only [ForsRisk.hit, ForsRisk.miss, Nat.cast_pow, Nat.cast_ofNat,
    show (8+1:ℕ)-1=8 by decide]

private theorem transferred (multiple gasCap : Bool) (w l s bytes raw signing gas : ℕ)
    (row : StockFors.costs w l s bytes raw signing gas)
    (rawBound : raw≤450) (signerBound : signing≤10000000) (gasBound : gas≤189168) :
    feasible multiple gasCap bytes := by
  obtain ⟨hw, hl, capacity, live, sizeEq, rawEq, signingEq, gasEq⟩ := row
  have rawWork : verify 2 12 8 16 w l s = raw := rawEq.symm
  have signingWork : sign 2 12 8 16 16 w l s = signing := signingEq.symm
  refine ⟨2,12,8,16,w,l,s,by decide,fun _ ↦ by decide,by decide,by decide,by decide,
    hw,hl,capacity,live,?_,signingWork.le.trans signerBound,rawWork.le.trans rawBound,?_,sizeEq⟩
  · rw [show 2*12=24 by decide,risk_eq]
    exact StockFors.stock_q20
  · intro _
    rw [rawWork]
    exact gasEq.symm.le.trans gasBound

private theorem attained (multiple gasCap : Bool) : feasible multiple gasCap 3288 :=
  transferred multiple gasCap 20 30 422 3288 445 9532368 175341 StockFors.byteWitness
    (by decide) (by decide) (by decide)

/-- The 3,288-byte witness has two layers and fits all three budgets. Every
    smaller full-word stock-FORS signature already exceeds a hash budget or
    fails the study predicate. Both statements quantify over all radices. -/
theorem minimum (multiple gasCap : Bool) : IsLeast {b | feasible multiple gasCap b} 3288 := by
  refine ⟨attained multiple gasCap, ?_⟩
  rintro b ⟨d,u,k,a,w,l,s,hd,_,hu,hk,ha,hw,hl,capacity,live,risk,signer,verifier,_,rfl⟩
  exact stock_q20_lower d u k a w l s hd hu hk ha hl (by omega) capacity live verifier signer risk

end StockMinimum

#print axioms StockMinimum.minimum

end RawBudget
