import Init
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Sym.Card
import Mathlib.Tactic

namespace B_2c5d50c24b430886258ee33886fa350eba01e777ac4edc4db249971192b5594e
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

open Finset PorsMonotone

namespace PorsSingleBridge

private theorem quadratic (q : ℕ) (p A B C : ℚ) :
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

private theorem tail_lower (q u : ℕ) (p : ℚ) (hp : 0≤p) (hp' : p≤1)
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

private theorem choose_ratio (N L D k : ℕ)
    (hs : ∀ i<k, N-i≤D*(L-i)) : N.choose k ≤ D^k*L.choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (fun i hi ↦ hs i (by omega))
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos k)
    calc
      N.choose (k+1)*(k+1) = N.choose k*(N-k) := Nat.choose_succ_right_eq .. 
      _ ≤ (D^k*L.choose k)*(D*(L-k)) := Nat.mul_le_mul prev (hs k (by omega))
      _ = (D^k*D)*(L.choose k*(L-k)) := by ac_rfl
      _ = (D^(k+1)*L.choose (k+1))*(k+1) := by rw [pow_succ,←Nat.choose_succ_right_eq]; ac_rfl

private theorem covered {h r : ℕ} (hh : h≤16) (hr : 2^(19-h)≤r) (k a : ℕ) :
    (k*2^a).choose k ≤ (2^(a+h-18))^k*(min (r*k) (k*2^a)).choose k := by
  let D := 2^(a+h-18)
  have hD : 1≤D := by change 0<2^(a+h-18); positivity
  by_cases ht : k*2^a ≤ r*k
  · rw [min_eq_right ht]
    exact Nat.le_mul_of_pos_left _ (pow_pos hD k)
  rw [min_eq_left (by omega : r*k≤k*2^a)]
  apply choose_ratio
  intro i hi
  have ex : a≤(a+h-18)+(18-h) := by omega
  have powA : 2^a ≤ D*2^(18-h) := by
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) ex
  have eu : 19-h=18-h+1 := by omega
  rw [eu,pow_succ] at hr
  have one : 0<2^(18-h) := by positivity
  have rpos : 1≤r := by omega
  have low : 2^(18-h) ≤ r-1 := by omega
  have rk : k*2^(18-h) ≤ r*k-i := by
    have ha := Nat.mul_le_mul_left k low
    have hb : k*(r-1)+k=r*k := by
      calc
        _ = k*((r-1)+1) := by ring
        _ = _ := by rw [Nat.sub_add_cancel rpos,Nat.mul_comm]
    omega
  calc
    k*2^a-i ≤ k*2^a := Nat.sub_le .. 
    _ ≤ k*(D*2^(18-h)) := Nat.mul_le_mul_left k powA
    _ = D*(k*2^(18-h)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left D rk

private theorem avg_const_mul (q : ℕ) (p c : ℚ) (f : ℕ→ℚ) :
    average q p (fun r ↦ c*f r) = c*average q p f := by
  unfold average
  rw [mul_sum]
  apply sum_congr rfl
  intro r _
  ring

theorem required (h k a : ℕ) (hh : h≤16)
    (hsec : (∑ r ∈ range (2^20+1), ((2^20:ℕ).choose r : ℚ) *
      (1/(2:ℚ)^h)^r * (1-1/(2:ℚ)^h)^(2^20-r) *
      ((min (r*k) (k*2^a)).choose k : ℚ) / (k*2^a).choose k) ≤ 1/2^128) :
    125≤k*(a+h-18) := by
  let q : ℕ := 2^20
  let u : ℕ := 2^(19-h)
  let t := k*2^a
  let D : ℕ := 2^(a+h-18)
  let p : ℚ := 1/(2:ℚ)^h
  let C : ℚ := t.choose k
  let T := fun r : ℕ ↦ if u≤r then (1:ℚ) else 0
  let f := fun r : ℕ ↦ ((min (r*k) t).choose k : ℚ)
  have hc : 0<C := by
    dsimp [C,t]
    exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_right k (by positivity))
  have hp : 0≤p := by dsimp [p]; positivity
  have hp' : p≤1 := by
    dsimp [p]
    exact one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num) : (1:ℚ)≤2^h) |>.trans_eq (by norm_num)
  have hu : (4:ℚ)≤u := by
    dsimp [u]
    exact_mod_cast (Nat.pow_le_pow_right (n:=2) (by decide) (show 2≤19-h by omega))
  have hmean : (q:ℚ)*p=2*u := by
    dsimp [q,p,u]
    push_cast
    field_simp
    have e : h+(19-h)+1=20 := by omega
    calc
      (2:ℚ)^20 = 2^(h+(19-h)+1) := by rw [e]
      _ = _ := by rw [pow_succ,pow_add]; ring
  have ht : (1/8:ℚ) ≤ average q p T := tail_lower q u p hp hp' hu hmean
  have hw := pointwise hp hp' q (f:=fun r ↦ C*T r) (g:=fun r ↦ (D:ℚ)^k*f r) (by
    intro r
    by_cases hr : u≤r
    · simp only [T,ite_eq_left hr,mul_one]
      dsimp [D,C,f,t]
      exact_mod_cast covered hh hr k a
    · simp only [T,ite_eq_right hr,mul_zero]
      dsimp [f]; positivity)
  rw [avg_const_mul,avg_const_mul] at hw
  have hs : average q p f ≤ (1/(2:ℚ)^128)*C := by
    apply (div_le_iff₀ hc).mp
    simpa only [average,mass,C,q,p,f,t,sum_div] using hsec
  by_contra bad
  have small : D^k≤2^124 := by
    dsimp [D]
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (n:=2) (by decide) (j:=124)
      (by rw [Nat.mul_comm]; omega)
  have small' : (D:ℚ)^k≤2^124 := by exact_mod_cast small
  have bound := (mul_le_mul_of_nonneg_left ht hc.le).trans
    (hw.trans (mul_le_mul_of_nonneg_left hs (by positivity)))
  have cap := mul_le_mul_of_nonneg_right small' (show 0≤(1/(2:ℚ)^128)*C by positivity)
  have := bound.trans cap
  norm_num at this
  linarith

end PorsSingleBridge

open Finset PorsMonotone

namespace PorsThreshold

private theorem choose_ratio (N L D c k : ℕ)
    (hs : ∀ i<k, c*(N-i)≤D*(L-i)) :
    c^k*N.choose k ≤ D^k*L.choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (fun i hi ↦ hs i (by omega))
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos k)
    calc
      (c^(k+1)*N.choose (k+1))*(k+1) = (c^k*N.choose k)*(c*(N-k)) := by
        rw [pow_succ]
        calc
          _ = (c^k*c)*(N.choose (k+1)*(k+1)) := by ac_rfl
          _ = _ := by rw [Nat.choose_succ_right_eq]; ac_rfl
      _ ≤ (D^k*L.choose k)*(D*(L-k)) := Nat.mul_le_mul prev (hs k (by omega))
      _ = (D^k*D)*(L.choose k*(L-k)) := by ac_rfl
      _ = (D^(k+1)*L.choose (k+1))*(k+1) := by
        rw [pow_succ,← Nat.choose_succ_right_eq]
        ac_rfl

private theorem covers {r j : ℕ} (hr : 2≤r) (hj : r≤j) (A k : ℕ) :
    (min A (r-1))^k*(k*A).choose k ≤ A^k*(min (j*k) (k*A)).choose k := by
  let c := min A (r-1)
  by_cases ht : k*A≤j*k
  · rw [min_eq_right ht]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (min_le_left ..) _)
  rw [min_eq_left (by omega : j*k≤k*A)]
  apply choose_ratio
  intro i hi
  have hc : c≤j-1 := (min_le_right ..).trans (by omega)
  have rk : k*c ≤ j*k-i := by
    have ha := Nat.mul_le_mul_left k hc
    have hb : k*(j-1)+k=j*k := by
      calc
        _ = k*((j-1)+1) := by ring
        _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤j),Nat.mul_comm]
    omega
  calc
    _ ≤ c*(k*A) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
    _ = A*(k*c) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left A rk

private theorem avg_scale (q : ℕ) (p c : ℚ) (f : ℕ→ℚ) :
    average q p (fun x ↦ c*f x) = c*average q p f := by
  unfold average
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  ring

theorem necessary (h h0 k a r n d : ℕ) (hh : h≤h0) (hr : 2≤r) (hd : 0<d)
    (htail : (n:ℚ)/d ≤ average 65536 (1/(2:ℚ)^h0) (fun j ↦ if r≤j then 1 else 0))
    (hsec : (∑ j ∈ range (65536+1), ((65536:ℕ).choose j : ℚ) *
      (1/(2:ℚ)^h)^j * (1-1/(2:ℚ)^h)^(65536-j) *
      ((min (j*k) (k*2^a)).choose k : ℚ) / (k*2^a).choose k) ≤ 1/2^128) :
    2^128*n*(min (2^a) (r-1))^k ≤ d*(2^a)^k := by
  let A : ℕ := 2^a
  let c := min A (r-1)
  let t := k*A
  let C : ℚ := t.choose k
  let p : ℚ := 1/(2:ℚ)^h
  let p0 : ℚ := 1/(2:ℚ)^h0
  let T := fun j : ℕ ↦ if r≤j then (1:ℚ) else 0
  let f := fun j : ℕ ↦ ((min (j*k) t).choose k : ℚ)
  have hC : 0<C := by
    dsimp [C,t,A]
    exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_right k (by positivity))
  have hp0 : 0≤p0 := by dsimp [p0]; positivity
  have hp : 0≤p := by dsimp [p]; positivity
  have hpp : p0≤p := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hh)
  have hp1 : p≤1 := by
    dsimp [p]
    exact (one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num) : (1:ℚ)≤2^h)).trans_eq (by norm_num)
  have ht : Monotone T := by
    intro x y hxy
    dsimp [T]
    split_ifs <;> try norm_num <;> omega
  have hl : (n:ℚ)/d≤average 65536 p T :=
    htail.trans (monotone_probability hp0 hpp hp1 65536 T ht)
  have hw := pointwise hp hp1 65536
    (f:=fun j ↦ ((c:ℚ)^k*C)*T j) (g:=fun j ↦ (A:ℚ)^k*f j) (by
      intro j
      by_cases hj : r≤j
      · simp only [T,ite_eq_left hj,mul_one]
        dsimp [c,C,t,f]
        exact_mod_cast covers hr hj A k
      · simp only [T,ite_eq_right hj,mul_zero]
        dsimp [f]; positivity)
  rw [avg_scale,avg_scale] at hw
  have hs : average 65536 p f ≤ (1/(2:ℚ)^128)*C := by
    apply (div_le_iff₀ hC).mp
    simpa only [average,mass,p,f,C,t,A,sum_div] using hsec
  have hw' := (mul_le_mul_of_nonneg_left hl (show 0≤(c:ℚ)^k*C by positivity)).trans
    (hw.trans (mul_le_mul_of_nonneg_left hs (by positivity)))
  have den : (0:ℚ)<d := by exact_mod_cast hd
  have main : (2:ℚ)^128*n*(c:ℚ)^k ≤ d*(A:ℚ)^k := by
    field_simp at hw'
    apply le_of_mul_le_mul_right (a:=C) _ hC
    nlinarith
  exact_mod_cast main

end PorsThreshold
open Finset PorsMonotone PorsLower

namespace PorsTailData

private theorem mass_scaled {q H r : ℕ} (hp : 1≤H) (hr : r≤q) :
    (H:ℚ)^q * mass q r (1/H) = (weight q H r : ℕ) := by
  have h0 : (H:ℚ) ≠ 0 := by exact_mod_cast (by omega : H≠0)
  have hfrac : 1-(1:ℚ)/H = ((H-1:ℕ):ℚ)/H := by
    rw [Nat.cast_sub hp,Nat.cast_one]
    field_simp
  have e : r+(q-r)=q := by omega
  have he : (H:ℚ)^q = (H:ℚ)^r*(H:ℚ)^(q-r) := by rw [←pow_add,e]
  simp only [weight,mass,hfrac,he,div_pow,one_pow,Nat.cast_mul,Nat.cast_pow]
  field_simp

def bits := List.replicate 16 false ++ [true]
def scale : ℕ := 2^160
def startMass (H : ℕ) := powLower scale (scale - scale/H) bits

def block (b H : ℕ) : ℕ → ℕ → ℕ
  | _,0 => 0
  | r,j+1 => block b H r j + lowerMass b 65536 H (r+j)

private theorem partial_eq (b H r j : ℕ) :
    block b H r j = ∑ i ∈ range j, lowerMass b 65536 H (r+i) := by
  induction j with
  | zero => simp [block]
  | succ j ih => simp [block,ih,sum_range_succ]

theorem tail (H r j n d : ℕ) (hp : 1 < H) (hd : 0<d)
    (hlen : r+j≤65537) (hbase : (scale-scale/H)*H ≤ scale*(H-1))
    (cert : n*scale ≤ d * block (startMass H) H r j) :
    (n:ℚ)/d ≤ average 65536 (1/H) (fun i ↦ if r ≤ i then 1 else 0) := by
  have b0 := pow_lower (S:=scale) (by decide) hbase bits
  change startMass H * H^65536 ≤ scale*(H-1)^65536 at b0
  let f := fun i ↦ mass 65536 i (1/(H:ℚ)) * (if r ≤ i then 1 else 0)
  have hf (i : ℕ) : 0≤ f i := by
    have p : (1:ℚ)/H≤1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hp.le)
    dsimp [f,mass]
    split_ifs <;> positivity
  have localBound (i : ℕ) (hi : i<j) :
      (lowerMass (startMass H) 65536 H (r+i) : ℚ) ≤ (scale:ℚ)*f (r+i) := by
    have lim : r+i≤65536 := by omega
    have hh := mass_lower hp b0 lim
    have rat : (lowerMass (startMass H) 65536 H (r+i) : ℚ)*(H:ℚ)^65536 ≤
               (scale:ℚ)*(weight 65536 H (r+i) : ℕ) := by exact_mod_cast hh
    rw [← mass_scaled hp.le lim] at rat
    dsimp [f]
    rw [ite_eq_left (by omega : r≤r+i),mul_one]
    apply le_of_mul_le_mul_right (a:=((H:ℚ)^65536)) _ (by positivity)
    simpa only [mul_assoc, mul_comm (mass ..) ((H:ℚ)^65536)] using rat
  have hs : (block (startMass H) H r j : ℚ) ≤ (scale:ℚ)*∑ i ∈ range j, f (r+i) := by
    rw [partial_eq,Nat.cast_sum,mul_sum]
    exact sum_le_sum fun i hi ↦ localBound i (mem_range.mp hi)
  have split₁ := sum_range_add f r j
  have split₂ := sum_range_add f (r+j) (65537-(r+j))
  have e : r+j+(65537-(r+j))=65537 := by omega
  rw [e] at split₂
  have hzero : 0≤∑ i ∈ range r, f i := sum_nonneg fun _ _ ↦ hf _
  have hrest : 0≤∑ i ∈ range (65537-(r+j)), f (r+j+i) := sum_nonneg fun _ _ ↦ hf _
  have hincl : (∑ i ∈ range j, f (r+i)) ≤ ∑ i ∈ range 65537, f i := by linarith
  apply (div_le_iff₀ (by exact_mod_cast hd)).mpr
  have ratcert : (n:ℚ)*scale ≤ d*(block (startMass H) H r j : ℚ) := by exact_mod_cast cert
  apply le_of_mul_le_mul_right (a:=(scale:ℚ)) _ (by norm_num [scale])
  change (n:ℚ)*scale ≤ ((∑ i ∈ range 65537, f i)*(d:ℚ))*scale
  calc
    _ ≤ (d:ℚ)*(block (startMass H) H r j : ℚ) := ratcert
    _ ≤ (d:ℚ)*((scale:ℚ)*∑ i ∈ range j, f (r+i)) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ (d:ℚ)*((scale:ℚ)*∑ i ∈ range 65537, f i) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hincl (by positivity)) (by positivity)
    _ = _ := by ring

end PorsTailData
open Finset PorsMonotone
namespace PorsSmall
abbrev Cut := ℕ × ℕ × ℕ × ℕ
def cuts : List Cut := [(11,28,7,128),(15,6,3,256),(10,58,5,128),(13,14,1,32),(14,8,7,256),(12,20,7,128)]
def grid : List (List ℕ) := [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,93,62,47,38,31,27,24,21,19,17,16,15,14,13,12,11,523,522,6,3,1,0],[0,93,62,47,37,31,27,24,21,19,17,16,15,14,13,12,11,523,522,6,3,1,0],[0,92,61,46,37,31,27,23,21,19,17,16,15,14,13,12,11,523,522,6,3,1,0],[0,91,61,46,37,31,26,23,21,19,17,16,14,13,13,12,11,523,522,6,3,1,0],[0,90,60,45,36,30,26,23,20,18,17,15,14,13,12,12,11,10,522,6,3,1,0],[0,89,60,45,36,30,26,23,20,18,17,15,14,13,12,12,11,10,522,6,3,1,0],[0,89,59,45,36,30,26,23,20,18,17,15,14,13,12,11,11,10,522,6,3,1,0],[0,88,59,44,35,30,25,22,20,18,16,15,14,13,12,11,11,10,522,6,3,1,0],[0,87,58,44,35,29,25,22,20,18,16,15,14,13,12,11,11,10,9,6,3,1,0],[0,85,57,43,34,29,25,22,19,17,16,15,14,13,12,11,10,10,9,6,3,1,0],[0,84,56,42,34,28,24,21,19,17,16,14,13,12,12,11,10,10,9,6,3,1,0],[0,338,311,297,289,284,280,277,275,273,271,270,781,780,779,1291,778,777,1289,261,258,257,0],[0,335,309,296,288,283,279,276,274,272,271,270,781,780,779,778,778,777,776,261,258,257,0],[0,331,306,294,286,281,278,275,273,271,270,269,268,267,266,1034,1033,264,263,259,257,0,0],[0,321,299,289,282,278,275,273,271,269,268,267,266,265,265,264,263,261,258,257,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def entry (h a : ℕ) := (grid.getD h []).getD a 0
def lim (h a : ℕ) := entry h a % 256
def test (h a : ℕ) : Cut := cuts.getD (entry h a / 256) (0,0,0,0)
def lengthCap (h a : ℕ) :=
  if h=0 ∨ a=0 then 0 else
  let k := lim h a+1
  172 - (h+k+((k-1)*a-22))
def top (h a l : ℕ) := (((10000000-3*((lim h a+1)*2^a))/2^h)-2)/l
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem pairTable :
  ((List.range 17).all fun h => (List.range 23).all fun a =>
    (List.range (lengthCap h a)).all fun j => decide
      (top h a (j+1)^(j+1) < 2^128)) = true := by decide
set_option maxRecDepth 8000 in
theorem riskTable :
  ((List.range 17).all fun h => (List.range 23).all fun a => decide
    (lim h a=0 ∨ ((test h a) ∈ cuts ∧ h≤(test h a).1 ∧ 2≤(test h a).2.1 ∧
    0<(test h a).2.2.2 ∧ (test h a).2.2.2*(2^a)^lim h a <
      2^128*(test h a).2.2.1*(min (2^a) ((test h a).2.1-1))^lim h a))) = true := by decide
set_option maxRecDepth 8000 in
theorem tail_table (c : Cut) (hc : c ∈ cuts) :
    (c.2.2.1:ℚ)/c.2.2.2 ≤ average 65536 (1/(2:ℚ)^c.1)
      (fun j ↦ if c.2.1 ≤ j then 1 else 0) := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · have z := PorsTailData.tail 2048 28 1 7 128 (by decide)
        (by decide) (by decide) (by decide) (by decide)
    norm_num only [show (2:ℚ)^11=2048 by norm_num]
    exact z
  · have z := PorsTailData.tail 32768 6 1 3 256 (by decide)
        (by decide) (by decide) (by decide) (by decide)
    norm_num only [show (2:ℚ)^15=32768 by norm_num]
    exact z
  · have z := PorsTailData.tail 1024 58 1 5 128 (by decide)
        (by decide) (by decide) (by decide) (by decide)
    norm_num only [show (2:ℚ)^10=1024 by norm_num]
    exact z
  · have z := PorsTailData.tail 8192 14 4 1 32 (by decide)
        (by decide) (by decide) (by decide) (by decide)
    norm_num only [show (2:ℚ)^13=8192 by norm_num]
    exact z
  · have z := PorsTailData.tail 16384 8 1 7 256 (by decide)
        (by decide) (by decide) (by decide) (by decide)
    norm_num only [show (2:ℚ)^14=16384 by norm_num]
    exact z
  · have z := PorsTailData.tail 4096 20 1 7 128 (by decide)
        (by decide) (by decide) (by decide) (by decide)
    norm_num only [show (2:ℚ)^12=4096 by norm_num]
    exact z
end PorsSmall

namespace PorsSingleCost

private def minK (h a : ℕ) := (125 + (a+h-18) - 1) / (a+h-18)

private def lenLimit (h a : ℕ) :=
  if h = 0 ∨ a = 0 ∨ a+h ≤ 18 then 0 else
  let k := minK h a
  185 - (h+k+((k-1)*a-22))

private def maxRadix (h a l : ℕ) :=
  (((10000000-3*(minK h a*2^a))/2^h)-2)/l

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem table :
    ((List.range 17).all fun h => (List.range 23).all fun a =>
      (List.range (lenLimit h a)).all fun j =>
        decide (maxRadix h a (j+1) ^ (j+1) < 2^128)) = true := by decide

theorem height_bound (h k a l w : ℕ)
    (cap : 2^128 ≤ w^l)
    (fixedWork : 2^h * (l*w+2) + 3*(k*2^a) ≤ 10000000) : h ≤ 16 := by
  have one : w ≤ 2^w := Nat.le_of_lt Nat.lt_two_pow_self
  have powle := Nat.pow_le_pow_left one l
  rw [← pow_mul, Nat.mul_comm w l] at powle
  have length : 128 ≤ l*w := by
    by_contra! smaller
    have bad := Nat.pow_lt_pow_right (show 1 < (2:ℕ) by decide) smaller
    omega
  by_contra! tall
  have hb := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (show 17 ≤ h by omega)
  have costly := Nat.mul_le_mul hb (show 130 ≤ l*w+2 by omega)
  norm_num at costly
  omega

theorem cost_bound (h k a m l w : ℕ)
    (hh : 0<h) (hk : 0<k) (ha : 0<a) (hl : 0<l)
    (cap : 2^128 ≤ w^l)
    (start : (k-1)*a-22 ≤ m)
    (fixedWork : 2^h * (l*w+2) + 3*(k*2^a) ≤ 10000000)
    (risk : 125 ≤ k*(a+h-18)) :
    3000 ≤ 36 + 16*(h+l+k+m) := by
  by_contra! cheap
  have ht := height_bound h k a l w cap fixedWork
  have atMost : a ≤ 22 := by
    by_contra! big
    have hb := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (show 23 ≤ a by omega)
    have kc := Nat.mul_le_mul_right (2^a) (show 1 ≤ k by omega)
    simp only [one_mul] at kc
    norm_num at hb
    omega
  have positive : 0 < a+h-18 := by
    by_contra! z
    have z' : a+h-18 = 0 := by omega
    simp [z'] at risk
  have kk : minK h a ≤ k := by
    unfold minK
    rw [← Nat.ceilDiv_eq_add_pred_div, ceilDiv_le_iff_le_mul positive]
    simpa [Nat.mul_comm] using risk
  have start' := Nat.mul_le_mul_right a (show minK h a-1 ≤ k-1 by omega)
  have len : l ≤ lenLimit h a := by
    simp only [lenLimit, ite_eq_right (show ¬(h=0 ∨ a=0 ∨ a+h≤18) by omega)]
    omega
  have treeCost := Nat.mul_le_mul_right (2^a) kk
  have top : l*w+2 ≤ (10000000-3*(minK h a*2^a))/2^h := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [Nat.mul_comm (l*w+2)]
    omega
  have radix : w ≤ maxRadix h a l := by
    unfold maxRadix
    apply (Nat.le_div_iff_mul_le hl).mpr
    rw [Nat.mul_comm w l]
    omega
  have cert := table
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at cert
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  have lookup := cert h (by omega) a (by omega) j (by omega)
  have contradiction := Nat.pow_le_pow_left radix (j+1)
  exact (Nat.not_lt_of_ge (cap.trans contradiction)) lookup

end PorsSingleCost
open Finset
namespace PorsSmall

theorem result16 (h k a m l w : ℕ)
    (hh : 0<h) (hk : 0<k) (ha : 0<a) (hl : 0<l)
    (cap : 2^128 ≤ w^l)
    (start : (k-1)*a-22 ≤ m)
    (fixedWork : 2^h*(l*w+2)+3*(k*2^a) ≤ 10000000)
    (hsec : (∑ j ∈ range (65536+1), ((65536:ℕ).choose j : ℚ) *
      (1/(2:ℚ)^h)^j * (1-1/(2:ℚ)^h)^(65536-j) *
      ((min (j*k) (k*2^a)).choose k : ℚ) / (k*2^a).choose k) ≤ 1/2^128) :
    2792 ≤ 36 + 16*(h+l+k+m) := by
  by_contra! cheap
  have ht := PorsSingleCost.height_bound h k a l w cap fixedWork
  have atMost : a ≤ 22 := by
    by_contra! big
    have hb := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (show 23 ≤ a by omega)
    have kc := Nat.mul_le_mul_right (2^a) (show 1 ≤ k by omega)
    simp only [one_mul] at kc
    norm_num at hb
    omega
  have bounded : k≤lim h a := by
    by_contra! big
    have kk : lim h a+1≤k := by omega
    have start' := Nat.mul_le_mul_right a (show (lim h a+1)-1 ≤ k-1 by omega)
    have len : l ≤ lengthCap h a := by
      simp only [lengthCap,ite_eq_right (show ¬(h=0 ∨ a=0) by omega)]
      omega
    have treeCost := Nat.mul_le_mul_right (2^a) kk
    have tree : l*w+2 ≤ (10000000-3*((lim h a+1)*2^a))/2^h := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      rw [Nat.mul_comm (l*w+2)]
      omega
    have radix : w ≤ top h a l := by
      unfold top
      apply (Nat.le_div_iff_mul_le hl).mpr
      rw [Nat.mul_comm w l]
      omega
    have cert := pairTable
    simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at cert
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    exact (Nat.not_lt_of_ge (cap.trans (Nat.pow_le_pow_left radix (j+1))))
      (cert h (by omega) a (by omega) j (by omega))
  have cert := riskTable
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at cert
  have row := cert h (by omega) a (by omega)
  rcases row with zero|⟨valid,high,threshold,denom,fail⟩
  · omega
  let c := test h a
  have nec := PorsThreshold.necessary h c.1 k a c.2.1 c.2.2.1 c.2.2.2 high threshold denom
    (tail_table c valid) hsec
  have ratio := Nat.pow_le_pow_left (min_le_left (2^a) (c.2.1-1)) (lim h a-k)
  have scaled := Nat.mul_le_mul nec ratio
  have debt : k+(lim h a-k)=lim h a := by omega
  have ok : 2^128*c.2.2.1*(min (2^a) (c.2.1-1))^lim h a ≤ c.2.2.2*(2^a)^lim h a := by
    simpa only [Nat.mul_assoc,←pow_add,debt] using scaled
  exact (Nat.not_lt_of_ge ok) fail

end PorsSmall
open Finset
namespace SingleTree

theorem result (q h k a m l w : ℕ) (regime : q=65536 ∨ q=1048576)
    (hh : 0<h) (hk : 0<k) (ha : 0<a) (hl : 0<l)
    (cap : 2^128 ≤ w^l) (start : (k-1)*a-22 ≤ m)
    (fixedWork : 2^h*(l*w+2)+3*(k*2^a) ≤ 10000000)
    (hsec : (∑ j ∈ range (q+1), (q.choose j : ℚ) *
      (1/(2:ℚ)^h)^j * (1-1/(2:ℚ)^h)^(q-j) *
      ((min (j*k) (k*2^a)).choose k : ℚ) / (k*2^a).choose k) ≤ 1/2^128) :
    (if q=65536 then 2804 else 3012) ≤ 36 + 16*(h+l+k+m) := by
  rcases regime with rfl | rfl
  · have bound := PorsSmall.result16 h k a m l w hh hk ha hl cap start fixedWork hsec
    change 2804 ≤ 36 + 16*(h+l+k+m)
    omega
  · have req := PorsSingleBridge.required h k a
      (PorsSingleCost.height_bound h k a l w cap fixedWork) hsec
    have bound := PorsSingleCost.cost_bound h k a m l w hh hk ha hl cap start fixedWork req
    change 3012 ≤ 36 + 16*(h+l+k+m)
    omega

end SingleTree

end B_2c5d50c24b430886258ee33886fa350eba01e777ac4edc4db249971192b5594e

namespace B_802de09368b9fdcb21646c10bd23f89b4a8571e376fb9a9837542e12339027dd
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

private theorem cells_mono {v n V N : ℕ} (hv : v ≤ V) (hn : n ≤ N) :
    (v+n).choose n ≤ (V+N).choose N := by
  calc
    _ ≤ (V+n).choose n := Nat.choose_le_choose n (by omega)
    _ = (V+n).choose V := Nat.choose_symm_add.symm
    _ ≤ (V+N).choose V := Nat.choose_le_choose V (by omega)
    _ = _ := Nat.choose_symm_add

private theorem dominates {A V B W : ℕ} (hw : 1 ≤ W)
    (start : A*(V+B).choose B < W^(B+1)) (rate : V+B+1 ≤ W*(B+1))
    (n : ℕ) (hn : B ≤ n) : A*(V+n).choose n < W^(n+1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction j with
  | zero => simpa using start
  | succ j ih =>
    let n := B+j
    change A*(V+(n+1)).choose (n+1) < W^((n+1)+1)
    change A*(V+n).choose n < W^(n+1) at ih
    have grow : V+n+1 ≤ W*(n+1) := by
      dsimp [n]
      nlinarith [Nat.mul_le_mul_right j hw]
    have e := Nat.add_one_mul_choose_eq (V+n) n
    rw [← Nat.add_assoc V n 1]
    apply Nat.lt_of_mul_lt_mul_right (a := n+1)
    calc
      A * (V+n+1).choose (n+1) * (n+1) = A * (V+n).choose n * (V+n+1) := by
        rw [Nat.mul_assoc, ← e]; ring
      _ < W^(n+1) * (V+n+1) := Nat.mul_lt_mul_of_pos_right ih (by omega)
      _ ≤ W^(n+1) * (W*(n+1)) := Nat.mul_le_mul_left _ grow
      _ = W^((n+1)+1) * (n+1) := by rw [pow_succ]; ring

private theorem prune {A V w n C : ℕ} (cap : 2^128 ≤ w^(n+1)*C)
    (volume : w^(n+1) ≤ A*(V+n).choose n) (B W : ℕ) (hw : 1 ≤ W)
    (short : A*(V+(B-1)).choose (B-1)*C < 2^128)
    (base : A*(V+B).choose B < W^(B+1)) (rate : V+B+1 ≤ W*(B+1)) :
    B ≤ n ∧ w < W := by
  have hB : B ≤ n := by
    by_contra! h
    have a := cells_mono (v := V) (V := V) (n := n) (N := B-1) le_rfl (by omega)
    exact (not_le_of_gt short)
      (cap.trans (Nat.mul_le_mul_right C (volume.trans (Nat.mul_le_mul_left A a))))
  refine ⟨hB, ?_⟩
  by_contra! h
  have du := dominates hw base rate n hB
  exact (not_le_of_gt (lt_of_le_of_lt volume du)) (Nat.pow_le_pow_left h _)

def attempts (w l s : ℕ) :=
  (w^l + Fintype.card (layer w l s) - 1) / Fintype.card (layer w l s)

def signer (d u k a w l s o : ℕ) :=
  d * (2^u*(l*w+2)-1 + attempts w l s) + (3*(k*2^a)-1) + 2*o

def verifier (d u k m w l s : ℕ) :=
  1 + k + m + d*((w-1)*l-s+2) + d*u

def bytes (d u k m l : ℕ) := 32 + 16*(k+m) + d*((l+u)*16+4)

private theorem budget_bounds {d u k a m w l s o : ℕ}
    (hd : 1 ≤ d) (hu : 1 ≤ u) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hsign : signer d u k a w l s o ≤ 10000000)
    (hverify : verifier d u k m w l s ≤ 450) :
    d*attempts w l s ≤ 10000000 ∧ 2+d*((w-1)*l-s+3) ≤ 450 ∧ w ≤ 5000000 := by
  unfold signer at hsign
  unfold verifier at hverify
  let base := 2^u*(l*w+2)-1
  have h0 : d*(base+attempts w l s) ≤ 10000000 := by dsimp [base]; omega
  have h1 := Nat.mul_le_mul_right (base+attempts w l s) hd
  have hlw := Nat.mul_le_mul_right w hl
  have hp : 2^1 ≤ (2:ℕ)^u := Nat.pow_le_pow_right (by decide) hu
  have h2 := Nat.mul_le_mul_right (l*w+2) hp
  have hdu := Nat.mul_le_mul_left d hu
  dsimp [base] at h0 h1
  rw [Nat.mul_add] at h0
  simp only [one_mul, pow_one, Nat.mul_one] at *
  constructor
  · omega
  constructor
  · nlinarith
  · omega

private theorem row_volume {w n s d D V A : ℕ}
    (hD : D ≤ d) (g : d*attempts w (n+1) s ≤ 10000000)
    (v : 2+d*((w-1)*(n+1)-s+3) ≤ 450)
    (hA : 10000000 < D*(A+1)) (hV : 450 < 2+D*(V+1+3))
    (hword : 0 < Fintype.card (layer w (n+1) s)) :
    w^(n+1) ≤ A*(V+n).choose n := by
  have ga : attempts w (n+1) s ≤ A := by
    by_contra! h
    exact (not_le_of_gt hA) ((Nat.mul_le_mul hD h).trans g)
  have vv : (w-1)*(n+1)-s ≤ V := by
    by_contra! h
    exact (not_le_of_gt hV)
      ((Nat.add_le_add_left (Nat.mul_le_mul hD (Nat.add_le_add_right h 3)) 2).trans v)
  rw [attempts, ← Nat.ceilDiv_eq_add_pred_div] at ga
  have mass := (ceilDiv_le_iff_le_mul hword).mp ga
  have cnt := layer_bound w (n+1) s (by omega)
  rw [show n+1+((w-1)*(n+1)-s)-1 = ((w-1)*(n+1)-s)+n by omega] at cnt
  exact mass.trans (by simpa [Nat.mul_comm A] using
    Nat.mul_le_mul_right A (cnt.trans (cells_mono vv le_rfl)))



-- Numeric rows obtained from finite certificates and an induction on every larger chain count.
def band (w l relaxedL relaxedW fullL fullW : ℕ) : Prop :=
  relaxedL ≤ l ∧ w ≤ relaxedW ∧ (2^128 ≤ w^l → fullL ≤ l ∧ w ≤ fullW)

private theorem row1 {n w : ℕ} (hw : w ≤ 5000000)
    (vol : w^(n+1) ≤ 10000000*(445+n).choose n) (hcap : 2^128 ≤ w^(n+1)*w) :
    band w (n+1) 18 123 19 113 := by
  have first : 14 ≤ n ∧ w < 165 := by
    apply prune (hcap.trans (Nat.mul_le_mul_left _ hw)) vol
    all_goals norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]
  have hw1 : w ≤ 164 := by omega
  have second : 17 ≤ n ∧ w < 124 := by
    apply prune (hcap.trans (Nat.mul_le_mul_left _ hw1)) vol
    all_goals norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]
  refine ⟨by omega, by omega, ?_⟩
  intro full
  have c : 2^128 ≤ w^(n+1)*1 := by simpa using full
  have final : 18 ≤ n ∧ w < 114 := by
    apply prune c vol
    all_goals norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]
  omega

private theorem row2 {n w : ℕ} (hw : w ≤ 5000000)
    (vol : w^(n+1) ≤ 5000000*(221+n).choose n) (hcap : 2^128 ≤ w^(n+1)*w) :
    band w (n+1) 23 43 24 41 := by
  have first : 17 ≤ n ∧ w < 63 := by
    apply prune (hcap.trans (Nat.mul_le_mul_left _ hw)) vol
    all_goals norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]
  have hw1 : w ≤ 62 := by omega
  have second : 22 ≤ n ∧ w < 44 := by
    apply prune (hcap.trans (Nat.mul_le_mul_left _ hw1)) vol
    all_goals norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]
  refine ⟨by omega, by omega, ?_⟩
  intro full
  have c : 2^128 ≤ w^(n+1)*1 := by simpa using full
  have final : 23 ≤ n ∧ w < 42 := by
    apply prune c vol
    all_goals norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]
  omega

private theorem row3 {n w : ℕ} (hw : w ≤ 5000000)
    (vol : w^(n+1) ≤ 3333333*(146+n).choose n) (hcap : 2^128 ≤ w^(n+1)*w) :
    band w (n+1) 27 23 29 21 := by
  have first : 20 ≤ n ∧ w < 34 := by
    apply prune (hcap.trans (Nat.mul_le_mul_left _ hw)) vol
    all_goals norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]
  have hw1 : w ≤ 33 := by omega
  have second : 26 ≤ n ∧ w < 24 := by
    apply prune (hcap.trans (Nat.mul_le_mul_left _ hw1)) vol
    all_goals norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]
  refine ⟨by omega, by omega, ?_⟩
  intro full
  have c : 2^128 ≤ w^(n+1)*1 := by simpa using full
  have final : 28 ≤ n ∧ w < 22 := by
    apply prune c vol
    all_goals norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]
  omega

private theorem row4 {n w : ℕ} (hw : w ≤ 5000000)
    (vol : w^(n+1) ≤ 2500000*(109+n).choose n) (hcap : 2^128 ≤ w^(n+1)*w) :
    band w (n+1) 32 14 34 13 := by
  have first : 23 ≤ n ∧ w < 22 := by
    apply prune (hcap.trans (Nat.mul_le_mul_left _ hw)) vol
    all_goals norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]
  have hw1 : w ≤ 21 := by omega
  have second : 31 ≤ n ∧ w < 15 := by
    apply prune (hcap.trans (Nat.mul_le_mul_left _ hw1)) vol
    all_goals norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]
  refine ⟨by omega, by omega, ?_⟩
  intro full
  have c : 2^128 ≤ w^(n+1)*1 := by simpa using full
  have final : 33 ≤ n ∧ w < 14 := by
    apply prune c vol
    all_goals norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]
  omega

private theorem row5 {n w : ℕ} (hw : w ≤ 5000000)
    (vol : w^(n+1) ≤ 2000000*(86+n).choose n) (hcap : 2^128 ≤ w^(n+1)*w) :
    band w (n+1) 38 9 40 9 := by
  have first : 27 ≤ n ∧ w < 15 := by
    apply prune (hcap.trans (Nat.mul_le_mul_left _ hw)) vol
    all_goals norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]
  have hw1 : w ≤ 14 := by omega
  have second : 37 ≤ n ∧ w < 10 := by
    apply prune (hcap.trans (Nat.mul_le_mul_left _ hw1)) vol
    all_goals norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]
  refine ⟨by omega, by omega, ?_⟩
  intro full
  have c : 2^128 ≤ w^(n+1)*1 := by simpa using full
  have final : 39 ≤ n ∧ w < 10 := by
    apply prune c vol
    all_goals norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]
  omega

theorem result (d u k a w l s m o : ℕ)
    (hd : 1 ≤ d) (hu : 1 ≤ u) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (live : 0 < Fintype.card (layer w l s))
    (capacity : 2^128 ≤ w^(l+1))
    (sign : signer d u k a w l s o ≤ 10000000)
    (verify : verifier d u k m w l s ≤ 450) (size : bytes d u k m l ≤ 3096) :
    (d = 1 ∧ band w l 18 123 19 113) ∨
    (d = 2 ∧ band w l 23 43 24 41) ∨
    (d = 3 ∧ band w l 27 23 29 21) ∨
    (d = 4 ∧ band w l 32 14 34 13) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  obtain ⟨g,v,hw⟩ := budget_bounds hd hu hk hl sign verify
  rw [pow_succ] at capacity
  by_cases d1 : d = 1
  · subst d
    have vol := row_volume (D := 1) (V := 445) (A := 10000000) le_rfl g v
      (by norm_num) (by norm_num) live
    have h := row1 hw vol capacity
    left; exact ⟨rfl, h⟩
  by_cases d2 : d = 2
  · subst d
    have vol := row_volume (D := 2) (V := 221) (A := 5000000) le_rfl g v
      (by norm_num) (by norm_num) live
    have h := row2 hw vol capacity
    right; left; exact ⟨rfl, h⟩
  by_cases d3 : d = 3
  · subst d
    have vol := row_volume (D := 3) (V := 146) (A := 3333333) le_rfl g v
      (by norm_num) (by norm_num) live
    have h := row3 hw vol capacity
    right; right; left; exact ⟨rfl, h⟩
  by_cases d4 : d = 4
  · subst d
    have vol := row_volume (D := 4) (V := 109) (A := 2500000) le_rfl g v
      (by norm_num) (by norm_num) live
    have h := row4 hw vol capacity
    right; right; right; exact ⟨rfl, h⟩
  have h5 : 5 ≤ d := by omega
  have vol := row_volume (D := 5) (V := 86) (A := 2000000) h5 g v
    (by norm_num) (by norm_num) live
  have len := (row5 hw vol capacity).1
  unfold bytes at size
  have tooBig := Nat.mul_le_mul h5 (show 628 ≤ (n.succ+u)*16+4 by omega)
  omega

end PorsRadix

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

namespace PorsSingleBridge

private theorem quadratic (q : ℕ) (p A B C : ℚ) :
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

private theorem tail_lower (q u : ℕ) (p : ℚ) (hp : 0≤p) (hp' : p≤1)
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

private theorem choose_ratio (N L D k : ℕ)
    (hs : ∀ i<k, N-i≤D*(L-i)) : N.choose k ≤ D^k*L.choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (fun i hi ↦ hs i (by omega))
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos k)
    calc
      N.choose (k+1)*(k+1) = N.choose k*(N-k) := Nat.choose_succ_right_eq .. 
      _ ≤ (D^k*L.choose k)*(D*(L-k)) := Nat.mul_le_mul prev (hs k (by omega))
      _ = (D^k*D)*(L.choose k*(L-k)) := by ac_rfl
      _ = (D^(k+1)*L.choose (k+1))*(k+1) := by rw [pow_succ,←Nat.choose_succ_right_eq]; ac_rfl

private theorem covered {h r : ℕ} (hh : h≤16) (hr : 2^(19-h)≤r) (k a : ℕ) :
    (k*2^a).choose k ≤ (2^(a+h-18))^k*(min (r*k) (k*2^a)).choose k := by
  let D := 2^(a+h-18)
  have hD : 1≤D := by change 0<2^(a+h-18); positivity
  by_cases ht : k*2^a ≤ r*k
  · rw [min_eq_right ht]
    exact Nat.le_mul_of_pos_left _ (pow_pos hD k)
  rw [min_eq_left (by omega : r*k≤k*2^a)]
  apply choose_ratio
  intro i hi
  have ex : a≤(a+h-18)+(18-h) := by omega
  have powA : 2^a ≤ D*2^(18-h) := by
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) ex
  have eu : 19-h=18-h+1 := by omega
  rw [eu,pow_succ] at hr
  have one : 0<2^(18-h) := by positivity
  have rpos : 1≤r := by omega
  have low : 2^(18-h) ≤ r-1 := by omega
  have rk : k*2^(18-h) ≤ r*k-i := by
    have ha := Nat.mul_le_mul_left k low
    have hb : k*(r-1)+k=r*k := by
      calc
        _ = k*((r-1)+1) := by ring
        _ = _ := by rw [Nat.sub_add_cancel rpos,Nat.mul_comm]
    omega
  calc
    k*2^a-i ≤ k*2^a := Nat.sub_le .. 
    _ ≤ k*(D*2^(18-h)) := Nat.mul_le_mul_left k powA
    _ = D*(k*2^(18-h)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left D rk

private theorem avg_const_mul (q : ℕ) (p c : ℚ) (f : ℕ→ℚ) :
    average q p (fun r ↦ c*f r) = c*average q p f := by
  unfold average
  rw [mul_sum]
  apply sum_congr rfl
  intro r _
  ring


theorem required (h k a : ℕ) (hh : h≤16)
    (hsec : (∑ r ∈ range (2^20+1), ((2^20:ℕ).choose r : ℚ) *
      (1/(2:ℚ)^h)^r * (1-1/(2:ℚ)^h)^(2^20-r) *
      ((min (r*k) (k*2^a)).choose k : ℚ) / (k*2^a).choose k) ≤ 1/2^128) :
    125≤k*(a+h-18) := by
  let q : ℕ := 2^20
  let u : ℕ := 2^(19-h)
  let t := k*2^a
  let D : ℕ := 2^(a+h-18)
  let p : ℚ := 1/(2:ℚ)^h
  let C : ℚ := t.choose k
  let T := fun r : ℕ ↦ if u≤r then (1:ℚ) else 0
  let f := fun r : ℕ ↦ ((min (r*k) t).choose k : ℚ)
  have hc : 0<C := by
    dsimp [C,t]
    exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_right k (by positivity))
  have hp : 0≤p := by dsimp [p]; positivity
  have hp' : p≤1 := by
    dsimp [p]
    exact one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num) : (1:ℚ)≤2^h) |>.trans_eq (by norm_num)
  have hu : (4:ℚ)≤u := by
    dsimp [u]
    exact_mod_cast (Nat.pow_le_pow_right (n:=2) (by decide) (show 2≤19-h by omega))
  have hmean : (q:ℚ)*p=2*u := by
    dsimp [q,p,u]
    push_cast
    field_simp
    have e : h+(19-h)+1=20 := by omega
    calc
      (2:ℚ)^20 = 2^(h+(19-h)+1) := by rw [e]
      _ = _ := by rw [pow_succ,pow_add]; ring
  have ht : (1/8:ℚ) ≤ average q p T := tail_lower q u p hp hp' hu hmean
  have hw := pointwise hp hp' q (f:=fun r ↦ C*T r) (g:=fun r ↦ (D:ℚ)^k*f r) (by
    intro r
    by_cases hr : u≤r
    · simp only [T,ite_eq_left hr,mul_one]
      dsimp [D,C,f,t]
      exact_mod_cast covered hh hr k a
    · simp only [T,ite_eq_right hr,mul_zero]
      dsimp [f]; positivity)
  rw [avg_const_mul,avg_const_mul] at hw
  have hs : average q p f ≤ (1/(2:ℚ)^128)*C := by
    apply (div_le_iff₀ hc).mp
    simpa only [average,mass,C,q,p,f,t,sum_div] using hsec
  by_contra bad
  have small : D^k≤2^124 := by
    dsimp [D]
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (n:=2) (by decide) (j:=124)
      (by rw [Nat.mul_comm]; omega)
  have small' : (D:ℚ)^k≤2^124 := by exact_mod_cast small
  have bound := (mul_le_mul_of_nonneg_left ht hc.le).trans
    (hw.trans (mul_le_mul_of_nonneg_left hs (by positivity)))
  have cap := mul_le_mul_of_nonneg_right small' (show 0≤(1/(2:ℚ)^128)*C by positivity)
  have := bound.trans cap
  norm_num at this
  linarith

end PorsSingleBridge

theorem capacity_chain {w l : ℕ} (hw : 2 ≤ w) (full : 2^128 ≤ w^l) : 243 ≤ l*w := by
  have cube3 (n : ℕ) : (n+3)^3 ≤ 3^(n+3) := by
    induction n with
    | zero => decide
    | succ n ih =>
      have step : (n+3+1)^3 ≤ 3*(n+3)^3 := by
        nlinarith [Nat.zero_le (n^2), Nat.zero_le (n^3)]
      calc
        _ ≤ 3*(n+3)^3 := step
        _ ≤ 3*3^(n+3) := Nat.mul_le_mul_left 3 ih
        _ = _ := by rw [Nat.mul_comm 3, ←pow_succ]
  have cube : w^3 ≤ 3^w := by
    rcases (show w=2 ∨ 3≤w by omega) with rfl | ht
    · decide
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ht
      simpa [Nat.add_comm 3 n] using cube3 n
  by_contra! small
  have contradiction : 2^384 ≤ 3^242 := calc
    _ = ((2:ℕ)^128)^3 := by rw [←pow_mul]
    _ ≤ (w^l)^3 := Nat.pow_le_pow_left full 3
    _ = (w^3)^l := by rw [←pow_mul, ←pow_mul, Nat.mul_comm l 3]
    _ ≤ (3^w)^l := Nat.pow_le_pow_left cube l
    _ = 3^(l*w) := by rw [←pow_mul,Nat.mul_comm w l]
    _ ≤ 3^242 := Nat.pow_le_pow_right (by decide) (by omega)
  exact (by decide : ¬(2^384 ≤ (3:ℕ)^242)) contradiction

open Finset PorsMonotone
namespace PorsGeometry

private theorem avg_one (q : ℕ) (p : ℚ) : average q p (fun _ ↦ 1) = 1 := by
  induction q with
  | zero => simp [average,mass]
  | succ q ih => rw [avg_step,ih]; ring

private theorem avg_hit (q : ℕ) (p : ℚ) :
    average q p (fun i ↦ if i=0 then 0 else 1) = 1-(1-p)^q := by
  induction q with
  | zero => simp [average,mass]
  | succ q ih =>
    rw [avg_step,ih]
    simp only [Nat.add_eq_zero_iff,one_ne_zero,and_false,ite_false,avg_one]
    rw [pow_succ]
    ring

private theorem nohit (q : ℕ) {p : ℚ} (hp : 0≤p) (ht : p≤1) :
    (1+q*p)*(1-p)^q ≤ 1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    have step : (1+((q:ℚ)+1)*p)*(1-p) ≤ 1+q*p := by
      nlinarith [mul_nonneg (show 0≤(q:ℚ)+1 by positivity) (sq_nonneg p)]
    rw [Nat.cast_succ,pow_succ]
    calc
      _ = ((1+((q:ℚ)+1)*p)*(1-p))*(1-p)^q := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right step (pow_nonneg (by linarith) _)).trans ih

theorem one_hit (q h k a : ℕ)
    (hsec : (∑ j ∈ range (q+1), (q.choose j : ℚ) *
      (1/(2:ℚ)^h)^j * (1-1/(2:ℚ)^h)^(q-j) *
      ((min (j*k) (k*2^a)).choose k : ℚ) / (k*2^a).choose k) ≤ 1/2^128) :
    q*2^128 ≤ (2^h+q)*(k*2^a).choose k := by
  let H : ℚ := 2^h
  let p : ℚ := 1/H
  let t := k*2^a
  let C : ℚ := t.choose k
  have step : k ≤ t := Nat.le_mul_of_pos_right k (by positivity)
  have hc : 0<C := by dsimp [C]; exact_mod_cast Nat.choose_pos step
  have hH : 0<H := by positivity
  have hp : 0≤p := by dsimp [p]; positivity
  have ht : p≤1 := by
    apply (div_le_one hH).mpr
    exact one_le_pow₀ (by norm_num)
  have compare := pointwise hp ht q (f:=fun i ↦ if i=0 then (0:ℚ) else 1)
    (g:=fun i ↦ ((min (i*k) t).choose k : ℚ)) (by
      intro i
      split_ifs with hi
      · positivity
      · have h : k ≤ i*k := by
          simpa using (Nat.mul_le_mul_right k (show 1 ≤ i by omega))
        exact_mod_cast Nat.choose_pos (le_min h step))
  have bound : average q p (fun i ↦ ((min (i*k) t).choose k : ℚ)) ≤ 1/2^128*C := by
    apply (div_le_iff₀ hc).mp
    simpa only [average,mass,C,t,p,H,sum_div] using hsec
  rw [avg_hit] at compare
  have approx := nohit q hp ht
  have upper := mul_le_mul_of_nonneg_left (compare.trans bound)
    (show 0≤1+(q:ℚ)*p by positivity)
  have comb : (q:ℚ)*p ≤ (1+q*p)*(1/2^128*C) := by linarith
  dsimp [p] at comb
  field_simp [ne_of_gt hH] at comb
  change (q:ℕ)*2^128 ≤ (2^h+q)*t.choose k
  have last : (q:ℚ)*2^128 ≤ (H+q)*C := by linarith
  dsimp [H,C] at last
  exact_mod_cast last

theorem grow_choose (A : ℕ) (ha : 0<A) : Monotone (fun k ↦ (k*A).choose k) := by
  apply monotone_nat_of_le_succ
  intro k
  calc
    _ ≤ (k*A+1).choose (k+1) := by rw [Nat.choose_succ_succ]; omega
    _ ≤ _ := Nat.choose_le_choose _ (by rw [Nat.succ_mul]; omega)

end PorsGeometry

open Finset
namespace PorsGeometry
private def B (q : ℕ) := if q=65536 then 2792 else 3000
private def width (d : ℕ) := if d=3 then 29 else 34
private def space (q d u : ℕ) :=
  (B q-1-32-4*d-16*(d*(u+width d)))/16
private def maxK (q d u a : ℕ) :=
  let F := space q d u
  min (min F ((F+a+22)/(a+1))) ((10000001-d*(2^u*245-1))/(3*2^a))

private def rejects (q d u a : ℕ) :=
  let K := maxK q d u a
  let t := K*2^a
  decide (K=0 ∨ (2^(d*u)+q)*(t.descFactorial K / K.factorial) < q*2^128 ∨
    (q=1048576 ∧ d*u≤16 ∧ K*(a+d*u-18)<125))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem check : ([65536,1048576].all fun q => [3,4].all fun d =>
  (List.range 21).all fun i => (List.range 22).all fun j =>
  rejects q d (i+1) (j+1)) = true := by decide

theorem high (q d u k a m l w : ℕ) (qok : q=65536 ∨ q=1048576)
    (dok : d=3 ∨ d=4) (hu : 0<u) (hk : 0<k) (ha : 0<a)
    (hl : (if d=3 then 29 else 34)≤l) (hw : 2≤w)
    (cap : 2^128≤w^l) (start : (k-1)*a-22≤m)
    (fixedWork : d*(2^u*(l*w+2)-1)+3*(k*2^a)≤10000001)
    (hsec : (∑ r ∈ range (q+1), (q.choose r : ℚ) *
      (1/(2:ℚ)^(d*u))^r * (1-1/(2:ℚ)^(d*u))^(q-r) *
      ((min (r*k) (k*2^a)).choose k : ℚ) / (k*2^a).choose k) ≤ 1/2^128) :
    (if q=65536 then 2792 else 3000) ≤ 32+4*d+16*(d*u+d*l+k+m) := by
  by_contra! small
  change 32+4*d+16*(d*u+d*l+k+m) < B q at small
  have dd : 0<d := by omega
  have lw := capacity_chain hw cap
  have mult := Nat.mul_le_mul_left (2^u) (show 245 ≤ l*w+2 by omega)
  have node := Nat.mul_le_mul_left d (show 2^u*245-1 ≤ 2^u*(l*w+2)-1 by omega)
  have hu' : u≤21 := by
    by_contra! big
    have hb := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (show 22≤u by omega)
    have dc := Nat.mul_le_mul_right (2^u*245-1) (show 1≤d by omega)
    simp only [one_mul] at dc
    norm_num at hb
    omega
  have ha' : a≤22 := by
    by_contra! big
    have hb := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (show 23≤a by omega)
    have kc := Nat.mul_le_mul_right (2^a) (show 1≤k by omega)
    simp only [one_mul] at kc
    norm_num at hb
    omega
  have nodes : k+m ≤ space q d u := by
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    have wl := Nat.mul_le_mul_left d hl
    change d*width d ≤ d*l at wl
    rw [Nat.mul_add]
    omega
  have sizeK : k≤(space q d u+a+22)/(a+1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    have ident : (k-1)*a+a=k*a := calc
      _ = (k-1+1)*a := by ring
      _ = _ := by rw [Nat.sub_add_cancel (show 1≤k by omega)]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have workK : k≤(10000001-d*(2^u*245-1))/(3*2^a) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [show k*(3*2^a)=3*(k*2^a) by ring]
    omega
  have kbd : k≤maxK q d u a := le_min (le_min (by omega) sizeK) workK
  have cert := check
  simp only [List.all_eq_true,List.mem_range] at cert
  have yes := cert q (by simpa using qok) d (by simpa using dok)
    (u-1) (by omega) (a-1) (by omega)
  simp only [Nat.sub_add_cancel (show 1≤u by omega),
    Nat.sub_add_cancel (show 1≤a by omega),rejects,decide_eq_true_eq,
    ←Nat.choose_eq_descFactorial_div_factorial] at yes
  rcases yes with zero | hit | ⟨rfl,low,bad⟩
  · omega
  · have le := (one_hit q (d*u) k a hsec).trans (Nat.mul_le_mul_left _
      (grow_choose (2^a) (by positivity) kbd))
    exact (not_lt_of_ge le) hit
  · have req := PorsSingleBridge.required (d*u) k a low hsec
    have le := Nat.mul_le_mul_right (a+d*u-18) kbd
    omega
end PorsGeometry

open Finset PorsRadix
namespace PorsGeometry

theorem many_layers (q d u k a w l s m o : ℕ) (regime : q=65536 ∨ q=1048576)
    (hd : 3≤d) (hu : 1≤u) (hk : 1≤k) (ha : 1≤a) (hl : 1≤l) (hw : 2≤w)
    (live : 0<Fintype.card (layer w l s)) (capacity : 2^128≤w^l)
    (start : (k-1)*a-22≤m)
    (sign : signer d u k a w l s o ≤ 10000000)
    (verify : verifier d u k m w l s ≤ 450)
    (hsec : (∑ r ∈ range (q+1), (q.choose r : ℚ) *
      (1/(2:ℚ)^(d*u))^r * (1-1/(2:ℚ)^(d*u))^(q-r) *
      ((min (r*k) (k*2^a)).choose k : ℚ) / (k*2^a).choose k) ≤ 1/2^128) :
    (if q=65536 then 2792 else 3000) ≤ bytes d u k m l := by
  by_contra! small
  have sz : bytes d u k m l ≤ 3096 := by split_ifs at small <;> omega
  have weaker := capacity.trans
    (Nat.pow_le_pow_right (show 0<w by omega) (show l≤l+1 by omega))
  have banded := PorsRadix.result d u k a w l s m o (by omega) hu hk hl live weaker sign verify sz
  have fixedWork : d*(2^u*(l*w+2)-1)+3*(k*2^a)≤10000001 := by
    unfold signer at sign
    rw [Nat.mul_add] at sign
    omega
  have impossible (kind : d=3 ∨ d=4) (wd : (if d=3 then 29 else 34)≤l) : False := by
    have n := high q d u k a m l w regime kind hu hk ha wd hw capacity start fixedWork hsec
    rw [bytes] at small
    have e : 32+16*(k+m)+d*((l+u)*16+4) = 32+4*d+16*(d*u+d*l+k+m) := by ring
    rw [e] at small
    omega
  rcases banded with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,b⟩ | ⟨h,b⟩
  · omega
  · omega
  · apply impossible (Or.inl h)
    simpa only [ite_eq_left h] using (b.2.2 capacity).1
  · apply impossible (Or.inr h)
    simpa only [ite_eq_right (by omega : d≠3)] using (b.2.2 capacity).1

end PorsGeometry

end B_802de09368b9fdcb21646c10bd23f89b4a8571e376fb9a9837542e12339027dd

namespace B_5dd2893b54bc1e9f6eee0343a5457b1251d86f7b559d32ce97e38ad6a8dec444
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
namespace PorsDouble

def gate (B U K A l W : ℕ) : Bool :=
  let m := (K-1)*A-22
  let D := (450-(1+2*U+K+m+4))/2
  let fixed := 2*(2^U*(l*W+2)-1)+(3*(K*2^A)-1)+2
  let G := (10000000-fixed)/2
  decide (40+16*(2*U+2*l+K+m)<B ∧ fixed+2*W≤10000000 ∧
    W^l≤G*((D+(l-1)).descFactorial (l-1)/(l-1).factorial))

theorem fits {B u k a w l s m o U K A W : ℕ}
    (hU : U≤u) (hK : K≤k) (hA : A≤a) (hW : W≤w) (hl : 0<l) (hw : 0<w)
    (live : 0<Fintype.card (layer w l s)) (start : (k-1)*a-22≤m) (pos : 0<o)
    (sign : signer 2 u k a w l s o ≤ 10000000)
    (verify : verifier 2 u k m w l s ≤ 450) (size : bytes 2 u k m l < B) :
    gate B U K A l W = true := by
  let M := (K-1)*A-22
  let D := (450-(1+2*U+K+M+4))/2
  let F := 2*(2^U*(l*W+2)-1)+(3*(K*2^A)-1)+2
  let G := (10000000-F)/2
  let g := attempts w l s
  let deficit := (w-1)*l-s
  have raw := Nat.mul_le_mul (show K-1≤k-1 by omega) hA
  have hm : M≤m := by dsimp [M]; omega
  have cell := Nat.mul_le_mul_left l hW
  have tree := Nat.mul_le_mul (Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) hU)
    (show l*W+2≤l*w+2 by omega)
  have leaves := Nat.mul_le_mul hK (Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) hA)
  have fixed : F+2*g≤10000000 := by
    change 2*(2^u*(l*w+2)-1+g)+(3*(k*2^a)-1)+2*o≤10000000 at sign
    dsimp [F]
    omega
  have rad := radix_le_attempts w l s hw hl live
  change w≤g at rad
  have time : F+2*W≤10000000 := by omega
  have work : g≤G := by
    apply (Nat.le_div_iff_mul_le (show 0<(2:ℕ) by decide)).mpr
    omega
  have bLen : 40+16*(2*U+2*l+K+M)<B := by unfold bytes at size; omega
  have bVer : deficit≤D := by
    apply (Nat.le_div_iff_mul_le (show 0<(2:ℕ) by decide)).mpr
    change 1+k+m+2*(deficit+2)+2*u≤450 at verify
    omega
  have actual : w^l ≤ g*Fintype.card (layer w l s) := by
    have h : attempts w l s ≤ g := le_rfl
    rw [attempts, ← Nat.ceilDiv_eq_add_pred_div] at h
    simpa [Nat.mul_comm] using (ceilDiv_le_iff_le_mul live).mp h
  have count := layer_bound w l s hl
  rw [show l+((w-1)*l-s)-1 = deficit+(l-1) by dsimp [deficit]; omega] at count
  have vol := (Nat.pow_le_pow_left hW l).trans (actual.trans (Nat.mul_le_mul work
    (count.trans (Nat.choose_le_choose (l-1) (Nat.add_le_add_right bVer _)))))
  rw [Nat.choose_eq_descFactorial_div_factorial] at vol
  exact decide_eq_true ⟨bLen,time,vol⟩

end PorsDouble
namespace PorsDouble

structure Pt where
  u : ℕ
  k : ℕ
  a : ℕ

def dom (p x : Pt) := p.u≤x.u ∧ p.k≤x.k ∧ p.a≤x.a

instance (p x : Pt) : Decidable (dom p x) := by unfold dom;infer_instance

def coord (packed i j : ℕ) := packed / (256^(3*i+j)) % 256
def pt (packed i : ℕ) : Pt :=
  ⟨coord packed i 0/2,coord packed i 1,coord packed i 2⟩
def covers (packed count h k a : ℕ) : Prop :=
  ∃ i<count, h≤coord packed i 0 ∧ k≤coord packed i 1 ∧ a≤coord packed i 2

abbrev Row := ℕ×ℕ×ℕ×ℕ×ℕ
def roots : ℕ := 3411161105872239849956317658110101043222285509903914561030653849634982489550516818056828926726501535788274908728933452867911074930730364250409669925290976112539093033919225111223843061667788107885484672718304104849733660748076838159558301032691611174369083891313375180872988151310578873263371965888735214168387975877501863204092197354692528278197459890780238994764255838230970945282645459656203308525049169954271676502555088715653041080192932768839583117518924059950092579721873094993493479658090959635275951853497526873254502534350982173961812770080994353983530628738915575686369894573240684566780008639599331762176149844711459649
def boxes16 : ℕ := 195084837611680349957964472950141560959833940786285816402483134438599398843736016132849245173313588713374979562687422748711735559915782365518830330444010500038357888247697428923420
def boxes20 : ℕ := 11631736237025425646156193626541185595801639254180489477772676940569761057213838075010694852648833727072984762476071599617988308223376830692068136980407370381667667055692316
def rows16 : List Row := [(24,2,7,17,28),(24,2,7,17,29),(24,2,7,17,30),(20,2,7,18,28),(20,2,7,18,29),(22,2,7,18,28),(24,2,8,15,28),(24,2,9,13,28)]
def rows20 : List Row := [(24,2,7,18,32),(24,2,7,18,33),(24,2,8,16,28),(24,2,8,16,29),(24,2,8,16,30),(24,2,8,16,31),(22,2,8,17,28)]

def row (p : Pt) (l : ℕ) : Row := (2*p.u,2,p.k,p.a,l)
def low (l : ℕ) := roots/(8388608^(l-1))%8388608
def admitted (B l : ℕ) (p : Pt) := gate B p.u p.k p.a l (low l)

private theorem root_test : (List.range 92).all
    (fun i ↦ decide ((low (i+1)-1)^(i+1)<2^128))=true := by decide +kernel

private theorem low_le {l w : ℕ} (hl : 0<l) (bound : l≤92) (capacity : 2^128≤w^l) : low l≤w := by
  by_contra! small
  have test := List.all_eq_true.mp root_test (l-1) (List.mem_range.mpr (by omega))
  rw [show l-1+1=l by omega] at test
  exact (not_lt_of_ge capacity) (lt_of_le_of_lt
    (Nat.pow_le_pow_left (by omega : w≤low l-1) _) (of_decide_eq_true test))

def last (B l : ℕ) (rs : List Row) : ℕ → Pt → Bool
  | 0,p => !(admitted B l p)
  | n+1,p =>
    if admitted B l p then
      decide (row p l∈rs) &&
      last B l rs n {p with u:=p.u+1} &&
      last B l rs n {p with k:=p.k+1} &&
      last B l rs n {p with a:=p.a+1}
    else true

private theorem last_ok {B l : ℕ} {rs : List Row} (x : Pt)
    (real : ∀ p, dom p x → admitted B l p=true) (n : ℕ) (p : Pt) (inside : dom p x)
    (test : last B l rs n p=true) : row x l∈rs := by
  induction n generalizing p with
  | zero => simp [last,real p inside] at test
  | succ n ih =>
    simp only [last,real p inside,ite_true,Bool.and_eq_true,decide_eq_true_eq] at test
    rcases test with ⟨⟨⟨hit,u⟩,k⟩,a⟩
    rcases inside with ⟨hu,hk,ha⟩
    rcases hu.eq_or_lt with eu|lt
    · rcases hk.eq_or_lt with ek|lt
      · rcases ha.eq_or_lt with ea|lt
        · have e : p=x := by cases p;cases x;simp_all
          simpa [e] using hit
        · apply ih _ _ a
          exact ⟨hu,hk,lt⟩
      · apply ih _ _ k
        exact ⟨hu,lt,ha⟩
    · apply ih _ _ u
      exact ⟨lt,hk,ha⟩

def judge (B b count : ℕ) (rs : List Row) : ℕ → Pt → Bool
  | 0,p => (List.range 92).all (fun i ↦ last B (i+1) rs 3 p)
  | n+1,p =>
    let e := pt b (count-(n+1))
    if dom p e then
      judge B b count rs n {p with u:=e.u+1} &&
      judge B b count rs n {p with k:=e.k+1} &&
      judge B b count rs n {p with a:=e.a+1}
    else judge B b count rs n p

private theorem judge_ok {B l b count : ℕ} {rs : List Row} (x : Pt) (hl : 0<l) (bl : l≤92)
    (real : ∀ p, dom p x → admitted B l p=true) (n : ℕ) (bound : n≤count)
    (p : Pt) (inside : dom p x) (test : judge B b count rs n p=true) :
    covers b count (2*x.u) x.k x.a ∨ row x l∈rs := by
  induction n generalizing p with
  | zero =>
    have h := List.all_eq_true.mp test (l-1) (List.mem_range.mpr (by omega))
    rw [show l-1+1=l by omega] at h
    exact Or.inr (last_ok x real 3 p inside h)
  | succ n ih =>
    let e := pt b (count-(n+1))
    have next := ih (by omega)
    change (if dom p e then _ else _)=true at test
    split at test
    · simp only [Bool.and_eq_true] at test
      rcases test with ⟨⟨u,k⟩,a⟩
      by_cases hu : x.u≤e.u
      · by_cases hk : x.k≤e.k
        · by_cases ha : x.a≤e.a
          · left
            refine ⟨count-(n+1),by omega,?_,hk,ha⟩
            change x.u≤coord b (count-(n+1)) 0 / 2 at hu
            omega
          · apply next _ _ a
            exact ⟨inside.1,inside.2.1,Nat.lt_of_not_ge ha⟩
        · apply next _ _ k
          exact ⟨inside.1,Nat.lt_of_not_ge hk,inside.2.2⟩
      · apply next _ _ u
        exact ⟨Nat.lt_of_not_ge hu,inside.2.1,inside.2.2⟩
    · exact next p inside test

private theorem all16 : judge 2792 boxes16 25 rows16 25 ⟨1,1,1⟩=true := by decide +kernel
private theorem all20 : judge 3000 boxes20 24 rows20 24 ⟨1,1,1⟩=true := by decide +kernel

theorem geometry (u k a w l s m o : ℕ) (hu : 0<u) (hk : 0<k) (ha : 0<a)
    (hl : 0<l) (hw : 2≤w) (capacity : 2^128≤w^l)
    (live : 0<Fintype.card (layer w l s)) (start : (k-1)*a-22≤m) (pos : 0<o)
    (sg : signer 2 u k a w l s o≤10000000) (ve : verifier 2 u k m w l s≤450) :
    (bytes 2 u k m l<2792 → covers boxes16 25 (2*u) k a ∨ (2*u,2,k,a,l)∈rows16) ∧
    (bytes 2 u k m l<3000 → covers boxes20 24 (2*u) k a ∨ (2*u,2,k,a,l)∈rows20) := by
  let x : Pt := ⟨u,k,a⟩
  have base : dom ⟨1,1,1⟩ x := ⟨hu,hk,ha⟩
  have aux {B : ℕ} (ub : B≤3000) (sz : bytes 2 u k m l<B) :
      l≤92 ∧ ∀ p, dom p x → admitted B l p=true := by
    have bl : l≤92 := by unfold bytes at sz; omega
    refine ⟨bl,fun p hp ↦ ?_⟩
    exact fits hp.1 hp.2.1 hp.2.2 (low_le hl bl capacity) hl (by omega) live start pos sg ve sz
  constructor <;> intro sz
  · obtain ⟨bl,real⟩ := aux (by decide) sz
    exact judge_ok x hl bl real 25 le_rfl _ base all16
  · obtain ⟨bl,real⟩ := aux (by decide) sz
    exact judge_ok x hl bl real 24 le_rfl _ base all20

end PorsDouble


end B_5dd2893b54bc1e9f6eee0343a5457b1251d86f7b559d32ce97e38ad6a8dec444

namespace B_9eaa4ade9ffecbe4d5a9fa3285f179bc05eaa161c6a5286387e5f0d5e0488e3c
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

/-- A down-rounded partial sum exceeding the limit certifies failure of the
    full, clipped PORS+FP rational inequality after multiplication by its
    positive integer denominator. -/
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

/-- An externally supplied dyadic partial-sum certificate proves a genuine
    strict violation of the clipped mixture, without summing all q+1 terms. -/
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

theorem clipped_monotone {p v : ℚ} (hp : 0≤p) (hpv : p≤v) (hv : v≤1)
    (q k t : ℕ) : average q p (fun r ↦ ((min (r*k) t).choose k : ℚ)) ≤
      average q v (fun r ↦ ((min (r*k) t).choose k : ℚ)) := by
  apply monotone_probability hp hpv hv
  intro x y hxy
  change ((min (x*k) t).choose k : ℚ) ≤ ((min (y*k) t).choose k : ℚ)
  exact_mod_cast (Nat.choose_le_choose k (min_le_min_right t (Nat.mul_le_mul_right k hxy)))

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

namespace PorsSingleBridge

private theorem quadratic (q : ℕ) (p A B C : ℚ) :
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


end PorsSingleBridge

open Finset PorsLower PorsMonotone

namespace PorsEndpoints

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
private theorem fast_eq (n k : ℕ) : fast n k=n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial ..).symm

def prefixLower (b q H k t : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => prefixLower b q H k t m + lowerMass b q H m * fast (min (m*k) t) k

private theorem prefix_eq (b q H k t m : ℕ) :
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

private theorem avg_scale (q : ℕ) (p c : ℚ) (f : ℕ→ℚ) :
    average q p (fun x ↦ c*f x) = c*average q p f := by
  unfold average
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  ring

private theorem at_tail (p h k a r : ℕ) (ht : (1/8:ℚ) ≤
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

theorem dense : (1/(2:ℚ)^128)<risk 20 8 30 15 := by
  apply at_tail 20 8 30 15 2048
  · apply PorsSingleBridge.tail_lower <;> norm_num
  · decide +kernel

end PorsEndpoints
namespace PorsEndpoints

def table : List (ℕ×ℕ×ℕ×ℕ×ℕ) := [
  (16,28,68,3,5),
  (16,28,5,21,2),
  (16,16,27,7,9),
  (16,28,12,9,3),
  (16,28,24,5,4),
  (16,10,14,15,67),
  (16,24,15,8,4),
  (16,16,13,11,5),
  (16,28,6,18,2),
  (16,10,8,18,29),
  (16,26,8,14,3),
  (16,26,10,11,3),
  (16,26,16,7,3),
  (16,16,8,16,3),
  (16,16,9,14,3),
  (16,18,6,19,2),
  (16,18,7,18,3),
  (16,18,10,12,3),
  (16,22,7,17,3),
  (16,22,8,15,4),
  (16,22,9,13,3),
  (16,24,11,10,3),
  (16,24,17,6,3),
  (16,26,7,16,3),
  (16,26,9,12,3),
  (20,28,74,3,5),
  (20,28,5,21,2),
  (20,28,28,5,5),
  (20,28,18,7,6),
  (20,14,10,18,53),
  (20,18,14,12,13),
  (20,28,6,19,3),
  (20,22,19,8,6),
  (20,26,12,10,3),
  (20,28,9,11,2),
  (20,26,7,17,3),
  (20,26,14,9,4),
  (20,16,20,6,3),
  (20,20,8,17,5),
  (20,20,9,15,4),
  (20,22,7,18,3),
  (20,22,8,16,4),
  (20,22,10,13,4),
  (20,24,9,14,4),
  (20,24,11,11,3),
  (20,26,8,15,4),
  (20,26,9,13,3),
  (20,26,10,12,3)]


private theorem arithmetic : table.all (fun (p,h,k,a,m) ↦ valid p h k a m) = true := by
  decide +kernel

theorem endpoints (p h k a : ℕ) (row : (∃ m, (p,h,k,a,m) ∈ table) ∨
    (p=20 ∧ h=8 ∧ k=30 ∧ a=15)) : 1/(2:ℚ)^128 < risk p h k a := by
  rcases row with ⟨m,mem⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · apply exact_bad p h k a m
    exact (List.all_eq_true.mp arithmetic) _ mem
  · exact dense

end PorsEndpoints

namespace PorsEndpoints

def coord (packed i j : ℕ) := packed / (256^(3*i+j)) % 256
def boxes16 : ℕ := 195084837611680349957964472950141560959833940786285816402483134438599398843736016132849245173313588713374979562687422748711735559915782365518830330444010500038357888247697428923420
theorem box16 (i : ℕ) (hi : i<25) : 1/(2:ℚ)^128 < risk 16 (coord boxes16 i 0) (coord boxes16 i 1) (coord boxes16 i 2) := by
  interval_cases i
  · exact endpoints 16 28 68 3 (Or.inl ⟨5, by decide⟩)
  · exact endpoints 16 28 5 21 (Or.inl ⟨2, by decide⟩)
  · exact endpoints 16 16 27 7 (Or.inl ⟨9, by decide⟩)
  · exact endpoints 16 28 12 9 (Or.inl ⟨3, by decide⟩)
  · exact endpoints 16 28 24 5 (Or.inl ⟨4, by decide⟩)
  · exact endpoints 16 10 14 15 (Or.inl ⟨67, by decide⟩)
  · exact endpoints 16 24 15 8 (Or.inl ⟨4, by decide⟩)
  · exact endpoints 16 16 13 11 (Or.inl ⟨5, by decide⟩)
  · exact endpoints 16 28 6 18 (Or.inl ⟨2, by decide⟩)
  · exact endpoints 16 10 8 18 (Or.inl ⟨29, by decide⟩)
  · exact endpoints 16 26 8 14 (Or.inl ⟨3, by decide⟩)
  · exact endpoints 16 26 10 11 (Or.inl ⟨3, by decide⟩)
  · exact endpoints 16 26 16 7 (Or.inl ⟨3, by decide⟩)
  · exact endpoints 16 16 8 16 (Or.inl ⟨3, by decide⟩)
  · exact endpoints 16 16 9 14 (Or.inl ⟨3, by decide⟩)
  · exact endpoints 16 18 6 19 (Or.inl ⟨2, by decide⟩)
  · exact endpoints 16 18 7 18 (Or.inl ⟨3, by decide⟩)
  · exact endpoints 16 18 10 12 (Or.inl ⟨3, by decide⟩)
  · exact endpoints 16 22 7 17 (Or.inl ⟨3, by decide⟩)
  · exact endpoints 16 22 8 15 (Or.inl ⟨4, by decide⟩)
  · exact endpoints 16 22 9 13 (Or.inl ⟨3, by decide⟩)
  · exact endpoints 16 24 11 10 (Or.inl ⟨3, by decide⟩)
  · exact endpoints 16 24 17 6 (Or.inl ⟨3, by decide⟩)
  · exact endpoints 16 26 7 16 (Or.inl ⟨3, by decide⟩)
  · exact endpoints 16 26 9 12 (Or.inl ⟨3, by decide⟩)
def boxes20 : ℕ := 11631736237025425646156193626541185595801639254180489477772676940569761057213838075010694852648833727072984762476071599617988308223376830692068136980407370381667667055692316
theorem box20 (i : ℕ) (hi : i<24) : 1/(2:ℚ)^128 < risk 20 (coord boxes20 i 0) (coord boxes20 i 1) (coord boxes20 i 2) := by
  interval_cases i
  · exact endpoints 20 28 74 3 (Or.inl ⟨5, by decide⟩)
  · exact dense
  · exact endpoints 20 28 5 21 (Or.inl ⟨2, by decide⟩)
  · exact endpoints 20 28 28 5 (Or.inl ⟨5, by decide⟩)
  · exact endpoints 20 28 18 7 (Or.inl ⟨6, by decide⟩)
  · exact endpoints 20 14 10 18 (Or.inl ⟨53, by decide⟩)
  · exact endpoints 20 18 14 12 (Or.inl ⟨13, by decide⟩)
  · exact endpoints 20 28 6 19 (Or.inl ⟨3, by decide⟩)
  · exact endpoints 20 22 19 8 (Or.inl ⟨6, by decide⟩)
  · exact endpoints 20 26 12 10 (Or.inl ⟨3, by decide⟩)
  · exact endpoints 20 28 9 11 (Or.inl ⟨2, by decide⟩)
  · exact endpoints 20 26 7 17 (Or.inl ⟨3, by decide⟩)
  · exact endpoints 20 26 14 9 (Or.inl ⟨4, by decide⟩)
  · exact endpoints 20 16 20 6 (Or.inl ⟨3, by decide⟩)
  · exact endpoints 20 20 8 17 (Or.inl ⟨5, by decide⟩)
  · exact endpoints 20 20 9 15 (Or.inl ⟨4, by decide⟩)
  · exact endpoints 20 22 7 18 (Or.inl ⟨3, by decide⟩)
  · exact endpoints 20 22 8 16 (Or.inl ⟨4, by decide⟩)
  · exact endpoints 20 22 10 13 (Or.inl ⟨4, by decide⟩)
  · exact endpoints 20 24 9 14 (Or.inl ⟨4, by decide⟩)
  · exact endpoints 20 24 11 11 (Or.inl ⟨3, by decide⟩)
  · exact endpoints 20 26 8 15 (Or.inl ⟨4, by decide⟩)
  · exact endpoints 20 26 9 13 (Or.inl ⟨3, by decide⟩)
  · exact endpoints 20 26 10 12 (Or.inl ⟨3, by decide⟩)

theorem packed (p boxes n i : ℕ) (hp : (p=16 ∧ boxes=boxes16 ∧ n=25) ∨
    (p=20 ∧ boxes=boxes20 ∧ n=24)) (hi : i<n) :
    1/(2:ℚ)^128 < risk p (coord boxes i 0) (coord boxes i 1) (coord boxes i 2) := by
  rcases hp with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact box16 i hi
  · exact box20 i hi

end PorsEndpoints

end B_9eaa4ade9ffecbe4d5a9fa3285f179bc05eaa161c6a5286387e5f0d5e0488e3c

namespace B_00db9c0a8c30a3881a08a867fa6978973730dc80552d7783efcd4d1c97ce0dfa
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

theorem clipped_monotone {p v : ℚ} (hp : 0≤p) (hpv : p≤v) (hv : v≤1)
    (q k t : ℕ) : average q p (fun r ↦ ((min (r*k) t).choose k : ℚ)) ≤
      average q v (fun r ↦ ((min (r*k) t).choose k : ℚ)) := by
  apply monotone_probability hp hpv hv
  intro x y hxy
  change ((min (x*k) t).choose k : ℚ) ≤ ((min (y*k) t).choose k : ℚ)
  exact_mod_cast (Nat.choose_le_choose k (min_le_min_right t (Nat.mul_le_mul_right k hxy)))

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

namespace PorsOrder

/-- Multiplying the adjacent-binomial recurrences proves a ratio inequality
    from a factorwise comparison, including zero falling factorials. -/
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

/-- Pair factor i of the old ratio with factor i+1 of the new ratio. -/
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

/-- At a fixed number r of hits and population per block A, the conditional
    clipped PORS success probability is nonincreasing in the number of leaves k. -/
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

private theorem denom_pos (A k : ℕ) (hA : 0<A) :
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

/-- Each direction of dominance is proved for the exact clipped expectation. -/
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

end B_00db9c0a8c30a3881a08a867fa6978973730dc80552d7783efcd4d1c97ce0dfa

namespace B_08d089c996da458f432c1a9b2028ae633c4ff4fd87ee922889a50c7a293b0d84
open _root_.B_5dd2893b54bc1e9f6eee0343a5457b1251d86f7b559d32ce97e38ad6a8dec444.PorsRadix _root_.B_5dd2893b54bc1e9f6eee0343a5457b1251d86f7b559d32ce97e38ad6a8dec444.PorsDouble
namespace PorsTwo

private theorem bad {p b n h k a : ℕ} (hk : 0<k)
    (regime : (p=16 ∧ b=boxes16 ∧ n=25) ∨ (p=20 ∧ b=boxes20 ∧ n=24))
    (cover : covers b n h k a)
    (safe : _root_.B_00db9c0a8c30a3881a08a867fa6978973730dc80552d7783efcd4d1c97ce0dfa.PorsOrder.expectation p h k a ≤ 1/(2:ℚ)^128) : False := by
  rcases cover with ⟨i,hi,H,K,A⟩
  have abuse := _root_.B_9eaa4ade9ffecbe4d5a9fa3285f179bc05eaa161c6a5286387e5f0d5e0488e3c.PorsEndpoints.packed p b n i regime hi
  have less := _root_.B_00db9c0a8c30a3881a08a867fa6978973730dc80552d7783efcd4d1c97ce0dfa.PorsOrder.risk_antitone p _ _ _ _ _ _ hk H K A
  exact (not_lt_of_ge (less.trans safe)) abuse

theorem secure (p u k a w l s m o : ℕ) (regime : p=16 ∨ p=20)
    (hu : 0<u) (hk : 0<k) (ha : 0<a) (hl : 0<l) (hw : 2≤w)
    (capacity : 2^128≤w^l) (live : 0<Fintype.card (layer w l s))
    (start : (k-1)*a-22≤m) (pos : 0<o)
    (sg : signer 2 u k a w l s o≤10000000) (ve : verifier 2 u k m w l s≤450)
    (safe : _root_.B_00db9c0a8c30a3881a08a867fa6978973730dc80552d7783efcd4d1c97ce0dfa.PorsOrder.expectation p (2*u) k a ≤ 1/(2:ℚ)^128)
    (size : bytes 2 u k m l < (if p=16 then 2792 else 3000)) :
    (2*u,2,k,a,l)∈(if p=16 then rows16 else rows20) := by
  have G := _root_.B_5dd2893b54bc1e9f6eee0343a5457b1251d86f7b559d32ce97e38ad6a8dec444.PorsDouble.geometry u k a w l s m o hu hk ha hl hw
    capacity live start pos sg ve
  rcases regime with rfl|rfl
  · obtain cursed|row := G.1 size
    · exact (bad hk (Or.inl ⟨rfl,rfl,rfl⟩) cursed safe).elim
    · exact row
  · obtain cursed|row := G.2 size
    · exact (bad hk (Or.inr ⟨rfl,rfl,rfl⟩) cursed safe).elim
    · exact row

end PorsTwo

end B_08d089c996da458f432c1a9b2028ae633c4ff4fd87ee922889a50c7a293b0d84

namespace B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd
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

open PorsOctopus PorsCdf PorsCapacity PorsRadix

namespace TermPors

def tree7 (a : ℕ) := Shape.fork (full (a+2)) (Shape.fork (full (a+1)) (full a))

def profile (k a : ℕ) := if k=7 then tree7 a else if k=8 then full (a+3) else shape16

theorem c7_17_84 : count (profile 7 17) 7 84 = 26080188142733217678941210411008 := by
  have e := correct (profile 7 17) 7 84 141 (2^149)
    (by simp [profile,tree7,shape16,height,full_height]) (by decide)
    (by simp [profile,tree7,shape16,leaves,full_leaves])
  rw [←e]
  simp only [profile,ite_eq_left,tree7,pack,pack_full]
  decide +kernel

theorem c7_18_89 : count (profile 7 18) 7 89 = 1069147654319966123511036715991040 := by
  have e := correct (profile 7 18) 7 89 148 (2^156)
    (by simp [profile,tree7,shape16,height,full_height]) (by decide)
    (by simp [profile,tree7,shape16,leaves,full_leaves])
  rw [←e]
  simp only [profile,ite_eq_left,tree7,pack,pack_full]
  decide +kernel

theorem c8_15_83 : count (profile 8 15) 8 83 = 117469303608360833334785695776768 := by
  have e := correct (profile 8 15) 8 83 145 (2^154)
    (by simp [profile,tree7,shape16,height,full_height]) (by decide)
    (by simp [profile,tree7,shape16,leaves,full_leaves])
  rw [←e]
  simp only [profile,ite_eq_left,ite_eq_right,show 8≠7 by decide,pack_full]
  decide +kernel

theorem c8_17_98 : count (profile 8 17) 8 98 = 5391404312421997783162080553007448064 := by
  have e := correct (profile 8 17) 8 98 161 (2^170)
    (by simp [profile,tree7,shape16,height,full_height]) (by decide)
    (by simp [profile,tree7,shape16,leaves,full_leaves])
  rw [←e]
  simp only [profile,ite_eq_left,ite_eq_right,show 8≠7 by decide,pack_full]
  decide +kernel

theorem c8_16_92 : count (profile 8 16) 8 92 = 62961882285460388891586499142680576 := by
  have e := correct (profile 8 16) 8 92 153 (2^162)
    (by simp [profile,tree7,shape16,height,full_height]) (by decide)
    (by simp [profile,tree7,shape16,leaves,full_leaves])
  rw [←e]
  simp only [profile,ite_eq_left,ite_eq_right,show 8≠7 by decide,pack_full]
  decide +kernel

theorem c8_16_94 : count (profile 8 16) 8 94 = 205886724379025568941566210703556608 := by
  have e := correct (profile 8 16) 8 94 153 (2^162)
    (by simp [profile,tree7,shape16,height,full_height]) (by decide)
    (by simp [profile,tree7,shape16,leaves,full_leaves])
  rw [←e]
  simp only [profile,ite_eq_left,ite_eq_right,show 8≠7 by decide,pack_full]
  decide +kernel

theorem c9_13_82 : count (profile 9 13) 9 82 = 303488524140323976175996603736064 := by
  have e := correct (profile 9 13) 9 82 154 (2^164)
    (by simp [profile,tree7,shape16,height,full_height]) (by decide)
    (by simp [profile,tree7,shape16,leaves,full_leaves])
  rw [←e]
  simp only [profile,ite_eq_right,show 9≠7 by decide,show 9≠8 by decide,shape16,pack,pack_full]
  decide +kernel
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

end TermPors
namespace TermPors

def binom (t k : ℕ) := t.descFactorial k / k.factorial
def work (k a m : ℕ) :=
  let c := count (profile k a) k m
  (binom (k*2^a) k+c-1)/c
def th (l : ℕ) := 30+6*((28+16*l+31)/32)
def gas (d u w l s : ℕ) :=
  42*(d*(2^u*(l*w+2)-1+attempts w l s))+(th l-42)*(d*2^u)
def favorable (d u k a w l s m : ℕ) :=
  0<count (profile k a) k m ∧
  100*(gas d u w l s+42*(3*(k*2^a)-1)+96*work k a m) <
    111*(gas d u w l s+42*(k-1)*(3*2^a-1)+th (k-1)+96*2^a)

def chosen (d u k a w l s m : ℕ) :=
  let b := (k-1)*a-22
  b≤m ∧ m≤b+19 ∧ 0<count (profile k a) k b ∧
    (favorable d u k a w l s m ∨ m=b+19) ∧
    ∀ j, b≤j → j<m → ¬favorable d u k a w l s j

private theorem work_min {k a m M C Q : ℕ} (hm : m≤M)
    (live : 0<count (profile k a) k m) (cdf : count (profile k a) k M=C)
    (cost : Q≤(binom (k*2^a) k+C-1)/C) : Q≤work k a m := by
  let n := binom (k*2^a) k
  let c := count (profile k a) k m
  have hC : c≤C := cdf ▸ counts_mono (profile k a) k hm
  have npos : 0<n := by
    rw [show n=(k*2^a).choose k by rw [Nat.choose_eq_descFactorial_div_factorial];rfl]
    exact Nat.choose_pos (Nat.le_mul_of_pos_right _ (by positivity))
  have form (v : ℕ) (hv : 0<v) : (n+v-1)/v=(n-1)/v+1 := by
    rw [show n+v-1=n-1+v by omega,Nat.add_div_right _ hv]
  change Q≤(n+C-1)/C at cost
  change Q≤(n+c-1)/c
  rw [form C (lt_of_lt_of_le live hC)] at cost
  rw [form c live]
  exact cost.trans (Nat.add_le_add_right (Nat.div_le_div_left hC live) 1)

private theorem radix_min {w l W : ℕ} (cap : 2^128≤w^l)
    (small : (W-1)^l<2^128) : W≤w := by
  by_contra! lt
  exact (not_lt_of_ge cap) (lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : w≤W-1) l) small)

private theorem tree_min {w W d u l s : ℕ} (hw : W≤w) :
    d*(2^u*(l*W+2)-1) ≤ d*(2^u*(l*w+2)-1+attempts w l s) := by
  apply Nat.mul_le_mul_left
  have t := Nat.mul_le_mul_left (2^u) (Nat.add_le_add_right (Nat.mul_le_mul_left l hw) 2)
  omega

private theorem sign_bad {d u k a w l s m W M Q C : ℕ}
    (cnt : 0<count (profile k a) k m) (mc : m≤M) (obs : count (profile k a) k M=C)
    (qc : Q≤(binom (k*2^a) k+C-1)/C)
    (wc : W≤w) (big : 10000000<d*(2^u*(l*W+2)-1)+(3*(k*2^a)-1)+2*Q)
    (sg : signer d u k a w l s (work k a m)≤10000000) : False := by
  have A := work_min mc cnt obs qc
  have t := tree_min (d:=d) (u:=u) (l:=l) (s:=s) wc
  unfold signer at sg
  omega

private theorem final_radix {w s m : ℕ} (cap : 2^128≤w^28)
    (word : 0<Fintype.card (layer w 28 s)) (hm : 92<m)
    (sg : signer 2 12 8 16 w 28 s (work 8 16 m)≤10000000)
    (ve : verifier 2 12 8 m w 28 s≤450) : False := by
  have wlow : 24≤w := radix_min cap (by decide)
  let v := (w-1)*28-s
  have hv : v≤160 := by change 1+8+m+2*(v+2)+2*12≤450 at ve; omega
  have f := layer_bound w 28 s (by decide)
  change Fintype.card (layer w 28 s) ≤ (28+v-1).choose 27 at f
  have upper := f.trans (Nat.choose_le_choose 27 (by omega : 28+v-1 ≤ 187))
  let g := attempts w 28 s
  have hga : g≤1452865 := by
    have tt := Nat.mul_le_mul_left 28 wlow
    change 2*(4096*(28*w+2)-1+g)+1572863+2*work 8 16 m≤10000000 at sg
    omega
  change attempts w 28 s ≤1452865 at hga
  rw [attempts,← Nat.ceilDiv_eq_add_pred_div] at hga
  have n := (ceilDiv_le_iff_le_mul word).mp hga
  have vv := (Nat.pow_le_pow_left wlow 28).trans n
  have ub := Nat.mul_le_mul_right 1452865 upper
  have bad : (187:ℕ).choose 27 * 1452865 < 24^28 := by rw [Nat.choose_eq_descFactorial_div_factorial];decide +kernel
  omega



abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ

def viable (B : ℕ) (x : Row) : Prop :=
  let (h,d,k,a,l) := x
  ∃ u w s m, d*u=h ∧ 2^128≤w^l ∧ 0<Fintype.card (layer w l s) ∧
    chosen d u k a w l s m ∧ signer d u k a w l s (work k a m)≤10000000 ∧
    verifier d u k m w l s≤450 ∧ bytes d u k m l<B

private theorem ceiling {B d u k m l M : ℕ} (sz : bytes d u k m l<B)
    (limit : B≤bytes d u k (M+1) l) : m≤M := by
  unfold bytes at *
  omega

private theorem alive {d u k a w l s m : ℕ} (c : chosen d u k a w l s m) :
    0<count (profile k a) k m := lt_of_lt_of_le c.2.2.1 (counts_mono _ _ c.1)

private theorem failrow {B h d u k a l W M Q C : ℕ}
    (du : 0<d) (dh : d*u=h) (lim : B≤bytes d u k (M+1) l)
    (obs : count (profile k a) k M=C) (qc : Q≤(binom (k*2^a) k+C-1)/C)
    (root : (W-1)^l<2^128)
    (big : 10000000<d*(2^u*(l*W+2)-1)+(3*(k*2^a)-1)+2*Q) :
    ¬viable B (h,d,k,a,l) := by
  rintro ⟨u',w,s,m,hu,cap,_,ch,sg,_,sz⟩
  have eq : u'=u := Nat.eq_of_mul_eq_mul_left du (hu.trans dh.symm)
  subst u'
  exact sign_bad (alive ch) (ceiling sz lim) obs qc (radix_min cap root) big sg

def rows16 : List Row := [(24,2,7,17,28),(24,2,7,17,29),(24,2,7,17,30),(20,2,7,18,28),(20,2,7,18,29),(22,2,7,18,28),(24,2,8,15,28),(24,2,9,13,28)]

private theorem r16_0 : ¬viable 2792 (24,2,7,17,28) := by
  exact failrow (u:=12) (Q:=4163942) (W:=1) (by decide) rfl (by decide) c7_17_84 (by decide +kernel) (by decide) (by decide)

private theorem r16_1 : ¬viable 2792 (24,2,7,17,29) := by
  exact failrow (u:=12) (Q:=4163942) (W:=1) (by decide) rfl (by decide) c7_17_84 (by decide +kernel) (by decide) (by decide)

private theorem r16_2 : ¬viable 2792 (24,2,7,17,30) := by
  exact failrow (u:=12) (Q:=4163942) (W:=1) (by decide) rfl (by decide) c7_17_84 (by decide +kernel) (by decide) (by decide)

private theorem r16_3 : ¬viable 2792 (20,2,7,18,28) := by
  exact failrow (u:=10) (Q:=5000001) (W:=1) (by decide) rfl (by decide) c7_18_89 (by decide +kernel) (by decide) (by decide)

private theorem r16_4 : ¬viable 2792 (20,2,7,18,29) := by
  exact failrow (u:=10) (Q:=5000001) (W:=1) (by decide) rfl (by decide) c7_18_89 (by decide +kernel) (by decide) (by decide)

private theorem r16_5 : ¬viable 2792 (22,2,7,18,28) := by
  exact failrow (u:=11) (Q:=5000001) (W:=1) (by decide) rfl (by decide) c7_18_89 (by decide +kernel) (by decide) (by decide)

private theorem r16_6 : ¬viable 2792 (24,2,8,15,28) := by
  exact failrow (u:=12) (Q:=4707910) (W:=1) (by decide) rfl (by decide) c8_15_83 (by decide +kernel) (by decide) (by decide)

private theorem r16_7 : ¬viable 2792 (24,2,9,13,28) := by
  rintro ⟨u,w,s,m,hu,cap,word,ch,sg,ve,sz⟩
  have eu : u=12 := by change 2*u=24 at hu; omega
  subst u
  have hm : m≤82 := ceiling sz (by decide)
  have worklo : 584218≤work 9 13 m := work_min hm (alive ch) c9_13_82 (by decide +kernel)
  obtain ratio|force := ch.2.2.2.1
  · have gasok := ratio.2
    unfold gas at gasok
    norm_num [th] at gasok
    unfold signer at sg
    norm_num at sg
    omega
  · change m=(9-1)*13-22+19 at force
    omega

def rows20 : List Row := [(24,2,7,18,32),(24,2,7,18,33),(24,2,8,16,28),(24,2,8,16,29),(24,2,8,16,30),(24,2,8,16,31),(22,2,8,17,28)]

private theorem r20_0 : ¬viable 3000 (24,2,7,18,32) := by
  exact failrow (u:=12) (Q:=5000001) (W:=1) (by decide) rfl (by decide) c7_18_89 (by decide +kernel) (by decide) (by decide)

private theorem r20_1 : ¬viable 3000 (24,2,7,18,33) := by
  exact failrow (u:=12) (Q:=5000001) (W:=1) (by decide) rfl (by decide) c7_18_89 (by decide +kernel) (by decide) (by decide)

private theorem r20_2 : ¬viable 3000 (24,2,8,16,28) := by
  rintro ⟨u,w,s,m,hu,cap,word,ch,sg,ve,sz⟩
  have eu : u=12 := by change 2*u=24 at hu; omega
  subst u
  by_cases hm : m≤92
  · exact sign_bad (W:=24) (Q:=2248734) (alive ch) hm c8_16_92 (by decide +kernel)
      (radix_min cap (by decide)) (by decide) sg
  · exact final_radix cap word (by omega) sg ve

private theorem r20_3 : ¬viable 3000 (24,2,8,16,29) := by
  rintro ⟨u,w,s,m,hu,cap,word,ch,sg,ve,sz⟩
  have eu : u=12 := by change 2*u=24 at hu; omega
  subst u
  have hm : m≤94 := ceiling sz (by decide)
  have worklo : 687682≤work 8 16 m := work_min hm (alive ch) c8_16_94 (by decide +kernel)
  obtain ratio|force := ch.2.2.2.1
  · have gasok := ratio.2
    unfold gas at gasok
    norm_num [th] at gasok
    unfold signer at sg
    norm_num at sg
    omega
  · change m=(8-1)*16-22+19 at force
    omega

private theorem r20_4 : ¬viable 3000 (24,2,8,16,30) := by
  exact failrow (u:=12) (Q:=2248734) (W:=18) (by decide) rfl (by decide) c8_16_92 (by decide +kernel) (by decide) (by decide)

private theorem r20_5 : ¬viable 3000 (24,2,8,16,31) := by
  exact failrow (u:=12) (Q:=2248734) (W:=18) (by decide) rfl (by decide) c8_16_92 (by decide +kernel) (by decide) (by decide)

private theorem r20_6 : ¬viable 3000 (22,2,8,17,28) := by
  exact failrow (u:=11) (Q:=5000001) (W:=1) (by decide) rfl (by decide) c8_17_98 (by decide +kernel) (by decide) (by decide)

theorem terminal :
    (∀ t ∈ rows16, ¬viable 2792 t) ∧ (∀ t ∈ rows20, ¬viable 3000 t) := by
  constructor
  · intro x hx
    simp only [rows16,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact r16_0
    · exact r16_1
    · exact r16_2
    · exact r16_3
    · exact r16_4
    · exact r16_5
    · exact r16_6
    · exact r16_7
  · intro x hx
    simp only [rows20,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact r20_0
    · exact r20_1
    · exact r20_2
    · exact r20_3
    · exact r20_4
    · exact r20_5
    · exact r20_6

end TermPors

end B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd

namespace B_3be2981825033a588d747e679db63c4ae4414b02e739aac0b23e0aec806efe85
open _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsOctopus _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsCdf
open _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsRadix _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.TermPors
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

private theorem aligned {p u k a l : ℕ} (regime : p=16 ∨ p=20)
    (row : (2*u,2,k,a,l)∈(if p=16 then rows16 else rows20)) :
    tree k a = profile k a := by
  have es (h d K A L : ℕ) (eq : (2*u,2,k,a,l)=(h,d,K,A,L))
      (form : tree K A=profile K A) : tree k a=profile k a := by
    have eK := congrArg (fun x : Row ↦ x.2.2.1) eq
    have eA := congrArg (fun x : Row ↦ x.2.2.2.1) eq
    change k=K at eK
    change a=A at eA
    rw [eK,eA,form]
  rcases regime with rfl|rfl
  · change (2*u,2,k,a,l)∈rows16 at row
    simp only [rows16,List.mem_cons,List.not_mem_nil,or_false] at row
    rcases row with h|h|h|h|h|h|h|h <;> exact es _ _ _ _ _ h rfl
  · change (2*u,2,k,a,l)∈rows20 at row
    simp only [rows20,List.mem_cons,List.not_mem_nil,or_false] at row
    rcases row with h|h|h|h|h|h|h <;> exact es _ _ _ _ _ h rfl

theorem terminal (p u k a w l s m : ℕ) (regime : p=16 ∨ p=20)
    (row : (2*u,2,k,a,l)∈(if p=16 then rows16 else rows20))
    (cap : 2^128≤w^l) (live : 0<Fintype.card (layer w l s))
    (ch : choice (tree k a) 2 u k a w l s m)
    (sg : signer 2 u k a w l s (cost (tree k a) k a m)≤10000000)
    (ve : verifier 2 u k m w l s≤450) :
    (if p=16 then 2792 else 3000)≤bytes 2 u k m l := by
  have e := aligned regime row
  rw [e] at ch sg
  by_contra! small
  have ok : viable (if p=16 then 2792 else 3000) (2*u,2,k,a,l) :=
    ⟨u,w,s,m,rfl,cap,live,ch,sg,ve,small⟩
  rcases regime with rfl|rfl
  · exact _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.TermPors.terminal.1 _ row ok
  · exact _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.TermPors.terminal.2 _ row ok

end PorsModel

end B_3be2981825033a588d747e679db63c4ae4414b02e739aac0b23e0aec806efe85

namespace B_98566e66049ddeeb3621ba71025a13b9cf58094facdcd9678ea2bf5f5e4c41fa
open Finset _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsRadix _root_.B_3be2981825033a588d747e679db63c4ae4414b02e739aac0b23e0aec806efe85.PorsModel
namespace PorsFloor

theorem result (p d u k a w l s m : ℕ) (regime : p=16 ∨ p=20)
    (hd : 0<d) (hu : 0<u) (hk : 0<k) (ha : 0<a) (hw : 2≤w) (hl : 0<l)
    (capacity : 2^128≤w^l) (live : 0<Fintype.card (layer w l s))
    (ch : choice (tree k a) d u k a w l s m)
    (sg : signer d u k a w l s (cost (tree k a) k a m)≤10000000)
    (ve : verifier d u k m w l s≤450)
    (safe : _root_.B_00db9c0a8c30a3881a08a867fa6978973730dc80552d7783efcd4d1c97ce0dfa.PorsOrder.expectation p (d*u) k a ≤ 1/(2:ℚ)^128) :
    (if p=16 then 2792 else 3000)≤bytes d u k m l := by
  let q := 2^p
  have qr : q=65536 ∨ q=1048576 := by rcases regime with rfl|rfl <;> decide
  have safe' : (∑ r ∈ range (q+1), (q.choose r : ℚ) *
      (1/(2:ℚ)^(d*u))^r * (1-1/(2:ℚ)^(d*u))^(q-r) *
      ((min (r*k) (k*2^a)).choose k : ℚ) / (k*2^a).choose k) ≤ 1/2^128 := by
    simpa only [_root_.B_00db9c0a8c30a3881a08a867fa6978973730dc80552d7783efcd4d1c97ce0dfa.PorsOrder.expectation,
      _root_.B_00db9c0a8c30a3881a08a867fa6978973730dc80552d7783efcd4d1c97ce0dfa.PorsMonotone.average,_root_.B_00db9c0a8c30a3881a08a867fa6978973730dc80552d7783efcd4d1c97ce0dfa.PorsMonotone.mass,sum_div,q] using safe
  have workpos := pos ch
  have start := ch.1
  by_cases one : d=1
  · subst d
    simp only [one_mul] at safe'
    have coin : 0 < 2^u*(l*w+2) := by positivity
    have fixed : 2^u*(l*w+2)+3*(k*2^a) ≤ 10000000 := by
      unfold signer at sg
      simp only [one_mul] at sg
      omega
    have upper := _root_.B_2c5d50c24b430886258ee33886fa350eba01e777ac4edc4db249971192b5594e.SingleTree.result q u k a m l w qr hu hk ha hl capacity
      start fixed safe'
    rcases regime with rfl|rfl
    · change 2804≤_ at upper
      change 2792≤_
      unfold bytes
      omega
    · change 3012≤_ at upper
      change 3000≤_
      unfold bytes
      omega
  by_cases two : d=2
  · subst d
    by_contra! small
    have row := _root_.B_08d089c996da458f432c1a9b2028ae633c4ff4fd87ee922889a50c7a293b0d84.PorsTwo.secure p u k a w l s m _ regime hu hk ha hl hw
      capacity live start workpos sg ve safe small
    exact (not_lt_of_ge (_root_.B_3be2981825033a588d747e679db63c4ae4414b02e739aac0b23e0aec806efe85.PorsModel.terminal p u k a w l s m
      regime row capacity live ch sg ve)) small
  · have upper := _root_.B_802de09368b9fdcb21646c10bd23f89b4a8571e376fb9a9837542e12339027dd.PorsGeometry.many_layers q d u k a w l s m _ qr
      (by omega) hu hk ha hl hw live capacity start sg ve safe'
    rcases regime with rfl|rfl <;> exact upper

end PorsFloor

end B_98566e66049ddeeb3621ba71025a13b9cf58094facdcd9678ea2bf5f5e4c41fa

namespace B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e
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

def boxes16 : ℕ := 17605995668226143134090703786836358115370415461704954660271223191503427991570650078469560842334049454771969260292109358842800693423484357869835693253972244474045616192070540992244146196413995298964805564293996740687100055742994809162407

private theorem endpoints16 (i : ℕ) (hi : i < 28) :
    (2:ℚ)^(coord boxes16 i 3) < risk 65536 (coord boxes16 i 0) (coord boxes16 i 1) (coord boxes16 i 2)*2^128 := by
  interval_cases i
  · apply at_list 16 39 21 4 22 [1] <;> decide +kernel
  · apply at_list 16 39 14 6 22 [1] <;> decide +kernel
  · apply at_list 16 39 5 20 22 [1] <;> decide +kernel
  · apply at_list 16 34 9 11 22 [1,2] <;> decide +kernel
  · apply at_list 16 33 55 2 22 [2,3] <;> decide +kernel
  · apply at_list 16 32 11 9 22 [1,2] <;> decide +kernel
  · apply at_list 16 31 14 7 22 [1,2] <;> decide +kernel
  · apply at_list 16 31 8 13 22 [1,2] <;> decide +kernel
  · apply at_list 16 29 26 4 22 [2] <;> decide +kernel
  · apply at_list 16 28 17 6 22 [2] <;> decide +kernel
  · apply at_list 16 28 6 19 21 [1,2] <;> decide +kernel
  · apply at_list 16 26 7 16 22 [1,2] <;> decide +kernel
  · apply at_list 16 17 17 8 22 [6] <;> decide +kernel
  · apply at_list 16 16 14 10 22 [6,7,8] <;> decide +kernel
  · apply at_list 16 16 8 17 18 [4,5,6] <;> decide +kernel
  · apply at_list 16 15 75 4 22 [16] <;> decide +kernel
  · apply at_list 16 15 26 7 22 [10,11,12,13,14,15] <;> decide +kernel
  · apply at_list 16 15 12 12 20 [7,8,9] <;> decide +kernel
  · apply at_list 16 15 10 14 21 [5,6,7,8,9,10] <;> decide +kernel
  · apply at_list 16 15 9 15 19 [6] <;> decide +kernel
  · apply at_list 16 14 12 12 22 [11] <;> decide +kernel
  · apply at_list 16 14 9 16 21 [7,8,9,10,11] <;> decide +kernel
  · apply at_list 16 14 8 18 20 [7,8,9,10,11] <;> decide +kernel
  · apply at_list 16 13 8 18 22 [13] <;> decide +kernel
  · apply at_list 16 12 17 11 22 [25,26,27,28,29,30] <;> decide +kernel
  · apply at_list 16 12 10 16 22 [19,20,21,22,23,24,25,26,27] <;> decide +kernel
  · apply at_list 16 11 11 15 22 [40] <;> decide +kernel
  · apply at_list 16 10 9 19 22 [70,71,72,73] <;> decide +kernel
def boxes20 : ℕ := 3390791717823945669509980037058680410223813889495162424381650745774685184607344753542984618250621252758162454517498123763109441696530320293424559426378757646666288976584858534988832584737878307443363751

private theorem endpoints20 (i : ℕ) (hi : i < 24) :
    (2:ℚ)^(coord boxes20 i 3) < risk 1048576 (coord boxes20 i 0) (coord boxes20 i 1) (coord boxes20 i 2)*2^128 := by
  interval_cases i
  · apply at_list 20 39 31 3 22 [2] <;> decide +kernel
  · apply at_list 20 39 12 8 21 [1,2] <;> decide +kernel
  · apply at_list 20 39 5 20 22 [1] <;> decide +kernel
  · apply at_list 20 36 11 9 22 [1,2] <;> decide +kernel
  · apply at_list 20 31 6 19 22 [1,2] <;> decide +kernel
  · apply at_list 20 30 77 2 22 [4] <;> decide +kernel
  · apply at_list 20 30 15 7 22 [2] <;> decide +kernel
  · apply at_list 20 30 9 12 22 [1,2] <;> decide +kernel
  · apply at_list 20 30 7 16 22 [1,2] <;> decide +kernel
  · apply at_list 20 28 23 5 22 [3] <;> decide +kernel
  · apply at_list 20 28 10 11 22 [1,2,3] <;> decide +kernel
  · apply at_list 20 28 8 14 22 [1,2] <;> decide +kernel
  · apply at_list 20 25 21 6 22 [4] <;> decide +kernel
  · apply at_list 20 22 14 9 22 [4] <;> decide +kernel
  · apply at_list 20 21 21 7 22 [7] <;> decide +kernel
  · apply at_list 20 20 7 17 21 [4] <;> decide +kernel
  · apply at_list 20 18 12 12 22 [11] <;> decide +kernel
  · apply at_list 20 16 10 16 22 [19,20,21,22,23,24,25,26,27] <;> decide +kernel
  · apply at_list 20 15 82 6 22 [62] <;> decide +kernel
  · apply at_list 20 15 19 11 22 [45,46,47] <;> decide +kernel
  · apply at_list 20 15 13 14 22 [36,37,38,39,40,41,42,43,44,45,46,47,48] <;> decide +kernel
  · apply at_list 20 14 12 15 22 [74] <;> decide +kernel
  · apply at_list 20 14 10 17 22 [72] <;> decide +kernel
  · apply at_list 20 14 9 19 22 [70,71,72,73] <;> decide +kernel
theorem corners (h k a z : ℕ) :
    (covers boxes16 28 h k a z → (2:ℚ)^z < risk 65536 h k a * 2^128) ∧
    (covers boxes20 24 h k a z → (2:ℚ)^z < risk 1048576 h k a * 2^128) :=
  ⟨spread endpoints16,spread endpoints20⟩

end ForsRisk
namespace ForsRisk

structure Pt where
  h : ℕ
  k : ℕ
  a : ℕ
  z : ℕ

def dom (x y : Pt) := x.h ≤ y.h ∧ x.k ≤ y.k ∧ x.a ≤ y.a ∧ x.z ≤ y.z

instance (x y : Pt) : Decidable (dom x y) := by unfold dom; infer_instance

def corner (b i : ℕ) : Pt := ⟨coord b i 0,coord b i 1,coord b i 2,coord b i 3⟩

def gate (B D U H K A Z : ℕ) : Bool :=
  let F := (K-1)*(A+1)
  let L := (B-1-(32+16*(F+H)+4*D))/(16*D)
  let V := (450-(2+H+F+2*D))/D
  let G := (10000000-(D*(2^U*245-1)+(K-1)*(3*2^A-1)+1+2*2^Z))/D
  decide (0<L ∧ 2^128 ≤ G*((V+(L-1)).descFactorial (L-1)/(L-1).factorial))

def gateAt (B D : ℕ) (p : Pt) :=
  let U := if D<5 then (p.h+D-1)/D else 1
  gate B D U (max p.h (D*U)) p.k p.a (max p.z p.a)

def possible (B : ℕ) (p : Pt) := gateAt B 1 p || gateAt B 2 p || gateAt B 3 p ||
  gateAt B 4 p || gateAt B 5 p

def judge (B packed count : ℕ) : ℕ → Pt → Bool
  | 0, p => !(possible B p)
  | n+1, p =>
    let b := corner packed (count-(n+1))
    if dom p b then
      judge B packed count n {p with h := b.h+1} &&
      judge B packed count n {p with k := b.k+1} &&
      judge B packed count n {p with a := b.a+1} &&
      judge B packed count n {p with z := b.z+1}
    else judge B packed count n p

private theorem judge_sound {B packed count : ℕ} (x : Pt)
    (real : ∀ p, dom p x → possible B p = true) (n : ℕ) (hn : n ≤ count) (p : Pt)
    (base : dom p x) (yes : judge B packed count n p = true) :
    covers packed count x.h x.k x.a x.z := by
  induction n generalizing p with
  | zero =>
    simp [judge,real p base] at yes
  | succ n ih =>
    let b := corner packed (count-(n+1))
    have next := ih (by omega)
    change (if dom p b then _ else _) = true at yes
    split at yes
    · simp only [Bool.and_eq_true] at yes
      rcases yes with ⟨⟨⟨h,k⟩,a⟩,z⟩
      by_cases bh : x.h ≤ b.h
      · by_cases bk : x.k ≤ b.k
        · by_cases ba : x.a ≤ b.a
          · by_cases bz : x.z ≤ b.z
            · exact ⟨count-(n+1),by omega,bh,bk,ba,bz⟩
            · apply next _ _ z
              exact ⟨base.1,base.2.1,base.2.2.1,Nat.lt_of_not_ge bz⟩
          · apply next _ _ a
            exact ⟨base.1,base.2.1,Nat.lt_of_not_ge ba,base.2.2.2⟩
        · apply next _ _ k
          exact ⟨base.1,Nat.lt_of_not_ge bk,base.2.2.1,base.2.2.2⟩
      · apply next _ _ h
        exact ⟨Nat.lt_of_not_ge bh,base.2.1,base.2.2.1,base.2.2.2⟩
    · exact next p base yes

private theorem checked16 : judge 2796 boxes16 28 28 ⟨1,2,1,1⟩ = true := by decide +kernel
private theorem checked20 : judge 3016 boxes20 24 24 ⟨1,2,1,1⟩ = true := by decide +kernel

end ForsRisk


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
theorem capacity_chain {w l : ℕ} (hw : 2 ≤ w) (full : 2^128 ≤ w^l) : 243 ≤ l*w := by
  have cube3 (n : ℕ) : (n+3)^3 ≤ 3^(n+3) := by
    induction n with
    | zero => decide
    | succ n ih =>
      have step : (n+3+1)^3 ≤ 3*(n+3)^3 := by
        nlinarith [Nat.zero_le (n^2), Nat.zero_le (n^3)]
      calc
        _ ≤ 3*(n+3)^3 := step
        _ ≤ 3*3^(n+3) := Nat.mul_le_mul_left 3 ih
        _ = _ := by rw [Nat.mul_comm 3, ←pow_succ]
  have cube : w^3 ≤ 3^w := by
    rcases (show w=2 ∨ 3≤w by omega) with rfl | ht
    · decide
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ht
      simpa [Nat.add_comm 3 n] using cube3 n
  by_contra! small
  have contradiction : 2^384 ≤ 3^242 := calc
    _ = ((2:ℕ)^128)^3 := by rw [←pow_mul]
    _ ≤ (w^l)^3 := Nat.pow_le_pow_left full 3
    _ = (w^3)^l := by rw [←pow_mul, ←pow_mul, Nat.mul_comm l 3]
    _ ≤ (3^w)^l := Nat.pow_le_pow_left cube l
    _ = 3^(l*w) := by rw [←pow_mul,Nat.mul_comm w l]
    _ ≤ 3^242 := Nat.pow_le_pow_right (by decide) (by omega)
  exact (by decide : ¬(2^384 ≤ (3:ℕ)^242)) contradiction

namespace ForsRisk

open PorsRadix

def leafWords (k a : ℕ) := (k-1)*(a+1)
def forsSign (d u k a z w l s : ℕ) :=
  d*(2^u*(l*w+2)-1 + attempts w l s) + (k-1)*(3*2^a-1) + 1 + 2*2^z
def forsVerify (d u k a w l s : ℕ) :=
  2+d*u+leafWords k a+d*((w-1)*l-s+2)
def forsBytes (d u k a l : ℕ) :=
  32+16*(leafWords k a+d*u+d*l)+4*d

private theorem fits {B d u k a z w l s D U H K A Z : ℕ}
    (hd : 0<D) (lowD : D≤d) (lowU : U≤u) (lowH : H≤d*u) (lowK : K≤k)
    (lowA : A≤a) (lowZ : Z≤z) (hl : 0<l) (hw : 2≤w) (cap : 2^128≤w^l)
    (live : 0<Fintype.card (layer w l s)) (sig : forsSign d u k a z w l s ≤ 10000000)
    (ver : forsVerify d u k a w l s ≤ 450) (sz : forsBytes d u k a l < B) :
    gate B D U H K A Z = true := by
  let F := (K-1)*(A+1)
  let v := (w-1)*l-s
  let g := attempts w l s
  let L := (B-1-(32+16*(F+H)+4*D))/(16*D)
  let V := (450-(2+H+F+2*D))/D
  let G := (10000000-(D*(2^U*245-1)+(K-1)*(3*2^A-1)+1+2*2^Z))/D
  have f : F ≤ leafWords k a := Nat.mul_le_mul (by omega) (by omega)
  have bLen : l ≤ L := by
    apply (Nat.le_div_iff_mul_le (show 0<16*D by positivity)).2
    unfold forsBytes at sz
    have mul := Nat.mul_le_mul_right l lowD
    rw [show l*(16*D)=16*(D*l) by ring]
    omega
  have bVer : v ≤ V := by
    apply (Nat.le_div_iff_mul_le hd).2
    change 2+d*u+leafWords k a+d*(v+2) ≤ 450 at ver
    rw [Nat.mul_add] at ver
    have mul := Nat.mul_le_mul_right v lowD
    rw [Nat.mul_comm v D]
    omega
  have cw := capacity_chain hw cap
  have tree : D*(2^U*245-1) ≤ d*(2^u*(l*w+2)-1) := by
    apply Nat.mul_le_mul lowD
    have t := Nat.mul_le_mul (Nat.pow_le_pow_right (show 0<2 by decide) lowU)
      (show 245≤l*w+2 by omega)
    omega
  have fc : (K-1)*(3*2^A-1) ≤ (k-1)*(3*2^a-1) := by
    apply Nat.mul_le_mul (by omega)
    have t := Nat.pow_le_pow_right (show 0<2 by decide) lowA
    omega
  have zz := Nat.pow_le_pow_right (show 0<2 by decide) lowZ
  have bSig : g ≤ G := by
    apply (Nat.le_div_iff_mul_le hd).2
    change d*(2^u*(l*w+2)-1+g) + (k-1)*(3*2^a-1)+1+2*2^z ≤ 10000000 at sig
    rw [Nat.mul_add] at sig
    rw [Nat.mul_comm g D]
    have mul := Nat.mul_le_mul_right g lowD
    omega
  have mass : w^l ≤ g*Fintype.card (layer w l s) := by
    have h : attempts w l s ≤ g := le_rfl
    rw [attempts, ← Nat.ceilDiv_eq_add_pred_div] at h
    simpa [Nat.mul_comm] using (ceilDiv_le_iff_le_mul live).mp h
  have c := layer_bound w l s hl
  rw [show l+((w-1)*l-s)-1=v+(l-1) by dsimp [v]; omega] at c
  have mono : (v+(l-1)).choose (l-1) ≤ (V+(L-1)).choose (L-1) := by
    calc
      _ ≤ (V+(l-1)).choose (l-1) := Nat.choose_le_choose _ (by omega)
      _ = (V+(l-1)).choose V := Nat.choose_symm_add.symm
      _ ≤ (V+(L-1)).choose V := Nat.choose_le_choose _ (by omega)
      _ = _ := Nat.choose_symm_add
  have vol := cap.trans (mass.trans (Nat.mul_le_mul bSig (c.trans mono)))
  rw [Nat.choose_eq_descFactorial_div_factorial] at vol
  exact decide_eq_true ⟨hl.trans_le bLen,vol⟩

private theorem real {B d u k a z w l s : ℕ}
    (hd : 0<d) (hu : 0<u) (ha : a≤z) (hl : 0<l) (hw : 2≤w) (cap : 2^128≤w^l)
    (live : 0<Fintype.card (layer w l s)) (sig : forsSign d u k a z w l s ≤ 10000000)
    (ver : forsVerify d u k a w l s ≤ 450) (sz : forsBytes d u k a l < B)
    (p : Pt) (h : dom p ⟨d*u,k,a,z⟩) : possible B p = true := by
  obtain ⟨ph,pk,pa,pz⟩ := h
  change p.h ≤ d*u at ph
  change p.k ≤ k at pk
  change p.a ≤ a at pa
  change p.z ≤ z at pz
  have choose {D U : ℕ} (pos : 0<D) (lo : D≤d) (up : U≤u) :
      gate B D U (max p.h (D*U)) p.k p.a (max p.z p.a) = true :=
    fits pos lo up (max_le ph (Nat.mul_le_mul lo up)) pk pa (max_le pz (pa.trans ha))
      hl hw cap live sig ver sz
  unfold possible
  simp only [Bool.or_eq_true]
  by_cases d5 : 5 ≤ d
  · exact Or.inr (choose (D:=5) (U:=1) (by decide) d5 (by omega))
  obtain rfl|rfl|rfl|rfl := (show d=1 ∨ d=2 ∨ d=3 ∨ d=4 by omega)
  · refine Or.inl (Or.inl (Or.inl (Or.inl ?_)))
    exact choose (D:=1) (U:=(p.h+1-1)/1) (by decide) le_rfl (by omega)
  · refine Or.inl (Or.inl (Or.inl (Or.inr ?_)))
    exact choose (D:=2) (U:=(p.h+2-1)/2) (by decide) le_rfl (by omega)
  · refine Or.inl (Or.inl (Or.inr ?_))
    exact choose (D:=3) (U:=(p.h+3-1)/3) (by decide) le_rfl (by omega)
  · refine Or.inl (Or.inr ?_)
    exact choose (D:=4) (U:=(p.h+4-1)/4) (by decide) le_rfl (by omega)

theorem fors_floor (d u k a z w l s : ℕ)
    (hd : 0<d) (hu : 0<u) (hk : 2≤k) (ha : 0<a) (hz : a≤z)
    (hl : 0<l) (hw : 2≤w) (cap : 2^128≤w^l) (live : 0<Fintype.card (layer w l s))
    (sig : forsSign d u k a z w l s ≤ 10000000) (ver : forsVerify d u k a w l s ≤ 450) :
    (risk 65536 (d*u) k a*2^128 ≤ (2:ℚ)^z → 2796 ≤ forsBytes d u k a l) ∧
    (risk 1048576 (d*u) k a*2^128 ≤ (2:ℚ)^z → 3016 ≤ forsBytes d u k a l) := by
  let x : Pt := ⟨d*u,k,a,z⟩
  have base : dom ⟨1,2,1,1⟩ x := ⟨Nat.mul_pos hd hu,hk,ha,by dsimp [x]; omega⟩
  constructor <;> intro sec <;> by_contra! sz
  · have cov := judge_sound x (real hd hu hz hl hw cap live sig ver sz) 28 le_rfl _ base checked16
    exact (not_lt_of_ge sec) ((corners ..).1 cov)
  · have cov := judge_sound x (real hd hu hz hl hw cap live sig ver sz) 24 le_rfl _ base checked20
    exact (not_lt_of_ge sec) ((corners ..).2 cov)

end ForsRisk


end B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e

namespace B_c442b0087dece921ddc60b1c71135369fe26187f5745474c3fb4e2b2f1e8ebcb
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

open Finset

namespace RadixWitness

/-- The inclusion-exclusion count used by costs.sage, evaluated at the
complementary digit sum (the number of remaining hash-chain steps). -/
def binom (n k : ℕ) := n.descFactorial k / k.factorial

private theorem binom_eq (n k : ℕ) : binom n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial ..).symm

def term (w l e j : ℕ) : ℤ :=
  (-1 : ℤ)^j * binom l j * binom (e-j*w+l-1) (l-1)

def prefixSum (w l e : ℕ) : ℕ → ℤ
  | 0 => 0
  | j+1 => prefixSum w l e j + term w l e j

theorem partial_eq (w l e n : ℕ) :
    prefixSum w l e n = ∑ j ∈ range n,
      (-1 : ℤ)^j * (l.choose j : ℤ) *
      ((e-j*w+l-1).choose (l-1) : ℤ) := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih => simp only [prefixSum, sum_range_succ, ih, term, binom_eq]

def wordCount (w l e : ℕ) : ℕ := (prefixSum w l e (e/w+1)).toNat


end RadixWitness

open PorsDecode RadixWitness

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

private theorem coeff (B w l s : ℕ) (hs : w^l<B-1) (hb : 1<B) :
    target w l s = ((value B (List.range w))^l / B^s % B) % (B-1) := by
  have less (L U : ℕ) : (bucket L U (sums w l)).length ≤ w^l := by
    rw [← len]
    exact List.length_filter_le ..
  have eq := decode (B:=B) (L:=s) (U:=1) (cut:=0) hb (sums w l)
    (dvd_zero _) (by have := less 0 s;omega) ((less s 1).trans_lt hs)
  simpa [target,evaluated] using eq.symm

theorem q16 : target 24 28 480 = 267430424425333060053132225839458 ∧
    wordCount 24 28 480 = target 24 28 480 ∧
    wordCount 24 28 ((24-1)*28-480) = target 24 28 480 := by
  rw [coeff (2^140) 24 28 480 (by decide) (by decide)]
  decide +kernel

theorem q20 : target 22 29 450 = 734034997610577817650969011613712 ∧
    wordCount 22 29 450 = target 22 29 450 ∧
    wordCount 22 29 ((22-1)*29-450) = target 22 29 450 := by
  rw [coeff (2^140) 22 29 450 (by decide) (by decide)]
  decide +kernel

end PorsWords
namespace PorsWords
theorem both : (target 24 28 480 = 267430424425333060053132225839458 ∧
    wordCount 24 28 480 = target 24 28 480 ∧
    wordCount 24 28 ((24-1)*28-480) = target 24 28 480) ∧
    (target 22 29 450 = 734034997610577817650969011613712 ∧
    wordCount 22 29 450 = target 22 29 450 ∧
    wordCount 22 29 ((22-1)*29-450) = target 22 29 450) := ⟨q16,q20⟩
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

theorem actual_witness_counts :
    Fintype.card {x : Fin 28 → Fin 24 // ∑ i, (x i).val = 480} =
        267430424425333060053132225839458 ∧
    Fintype.card {x : Fin 29 → Fin 22 // ∑ i, (x i).val = 450} =
        734034997610577817650969011613712 := by
  exact ⟨(actual_card ..).trans q16.1, (actual_card ..).trans q20.1⟩
end PorsWords

end B_c442b0087dece921ddc60b1c71135369fe26187f5745474c3fb4e2b2f1e8ebcb

namespace B_dd5722d396c04bdce0f482559fa1f913f6fedd93002ec1c471fe5e00dc135536
/-
Hrishikesh Huilgolkar (@hrishikeshio).
Clipped PORS+FP occupancy risk under nconsigny/EVM-SPHINCs-Parameters
at 00d4244949b27dd5e419d988037f55918b8aa7a6. The two parameter sets
use the study's model. Word counts, Octopus subset counts and authentication
thresholds come from separate computations documented in the pull request.
-/
open Finset

namespace PorsCosts

/-- The tuples used here share h=24, d=2, w=16 and l=32.  The last two inputs
are the supplied numbers of accepted WOTS words and accepted Octopus subsets.
The output lists WOTS attempts per layer, Octopus attempts, signature bytes,
verification hashes and signing hashes, in that order. -/
def costs (k a s m words subsets : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let t := k * 2^a
  let wotsAttempts := (16^32 + words - 1) / words
  let octopusAttempts := (t.choose k + subsets - 1) / subsets
  let merklePerLayer := 2^12 * (32 * 16 + 2) - 1
  let sigBytes := 32 + 16 * (k + m) + 2 * (16 * (32 + 12) + 4)
  let verifyHashes := 1 + k + m + 2 * (15 * 32 - s + 2) + 24
  let signHashes := 2 * (merklePerLayer + wotsAttempts) + (3 * t - 1) + 2 * octopusAttempts
  (wotsAttempts, octopusAttempts, sigBytes, verifyHashes, signHashes)

theorem both :
    costs 9 13 356 83
        159251067449934267897542830740320
        548413957504506183422573325328384 =
        (2136767, 323303, 2920, 369, 9352009) ∧
    costs 8 16 354 95
        233146130913814356175651347243200
        368856360913341826384007936050397184 =
        (1459524, 383848, 3096, 384, 9470293) := by
  constructor <;> norm_num [costs, Nat.choose_eq_descFactorial_div_factorial,
    Nat.descFactorial, Nat.factorial]

end PorsCosts

namespace PorsProof

private theorem geometric_budget (x : ℚ) (hx : 0 ≤ x) (hhalf : x ≤ 1 / 2) (n : ℕ) :
    (∑ i ∈ range n, x ^ i) ≤ 2 := by
  have aux (s : ℕ) : (∑ i ∈ range s, x ^ i) + 2 * x ^ s ≤ 2 := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [sum_range_succ, pow_succ]
      nlinarith [mul_nonneg (pow_nonneg hx s) (show 0 ≤ 1 - 2*x by linarith)]
  linarith [aux n, pow_nonneg hx n]

private theorem binom_upper (q r : ℕ) (p : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (q.choose r : ℚ) * p ^ r * (1-p) ^ (q-r) ≤ ((q:ℚ)*p)^r / r.factorial := by
  have hpow : (1-p) ^ (q-r) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  calc
    _ ≤ (q.choose r : ℚ) * p ^ r * 1 :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ ((q:ℚ)^r / r.factorial) * p ^ r := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div r q) (pow_nonneg hp r)
    _ = _ := by rw [mul_pow]; ring

private theorem exact_clipped_upper (q k t m : ℕ) (p : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hh : (q:ℚ)*p ≤ 1/2) (ht : k ≤ t) (hm : m ≤ q+1) :
    (∑ r ∈ range (q+1), (q.choose r : ℚ) * p^r * (1-p)^(q-r) *
      ((min (r*k) t).choose k : ℚ) / t.choose k) ≤
    (∑ r ∈ range m, (((q:ℚ)*p)^r / r.factorial) * ((r*k).choose k : ℚ) / t.choose k) +
      2 * ((q:ℚ)*p)^m := by
  let x : ℚ := (q:ℚ)*p
  have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) hp
  have hd : 0 < (t.choose k : ℚ) := by exact_mod_cast Nat.choose_pos ht
  let f := fun r : ℕ ↦ (q.choose r : ℚ) * p^r * (1-p)^(q-r) *
      ((min (r*k) t).choose k : ℚ) / t.choose k
  have head (r : ℕ) : f r ≤ (x^r / r.factorial) * ((r*k).choose k : ℚ) / t.choose k := by
    apply div_le_div_of_nonneg_right _ hd.le
    apply mul_le_mul (binom_upper q r p hp hp1) _ (by positivity) (by positivity)
    exact_mod_cast Nat.choose_le_choose k (min_le_left (r*k) t)
  have tail (r : ℕ) : f r ≤ x ^ r := by
    have hfact : 1 ≤ (r.factorial : ℚ) := by
      exact_mod_cast (show 1 ≤ r.factorial from r.factorial_pos)
    have hm0 := binom_upper q r p hp hp1
    have hp0 : (q.choose r : ℚ) * p^r * (1-p)^(q-r) ≤ x^r :=
      hm0.trans (div_le_self (pow_nonneg hx r) hfact)
    apply (div_le_iff₀ hd).2
    apply mul_le_mul hp0 _ (by positivity) (pow_nonneg hx r)
    exact_mod_cast Nat.choose_le_choose k (min_le_right (r*k) t)
  change (∑ r ∈ range (q+1), f r) ≤ _
  calc
    _ = (∑ r ∈ range m, f r) + ∑ i ∈ range (q+1-m), f (m+i) := by
      have e : m + (q+1-m) = q+1 := by omega
      simpa only [e] using (sum_range_add f m (q+1-m))
    _ ≤ (∑ r ∈ range m, x^r / r.factorial * ((r*k).choose k : ℚ) / t.choose k) +
        ∑ i ∈ range (q+1-m), x^(m+i) :=
      add_le_add (sum_le_sum fun r _ ↦ head r) (sum_le_sum fun i _ ↦ tail (m+i))
    _ ≤ _ := by
      apply add_le_add le_rfl
      simp_rw [pow_add]
      rw [← mul_sum, mul_comm (2 : ℚ)]
      exact mul_le_mul_of_nonneg_left (geometric_budget x hx hh _) (pow_nonneg hx m)

theorem q16_pors_security :
    (∑ r ∈ range (65536+1), ((65536 : ℕ).choose r : ℚ) * (1/16777216 : ℚ)^r *
      (1-1/16777216 : ℚ)^(65536-r) * ((min (r*9) 73728).choose 9 : ℚ) /
      (73728 : ℕ).choose 9) ≤ (1/2 : ℚ)^128 := by
  apply le_trans (exact_clipped_upper 65536 9 73728 17 (1/16777216) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  norm_num [sum_range_succ, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]

theorem q20_pors_security :
    (∑ r ∈ range (1048576+1), ((1048576 : ℕ).choose r : ℚ) * (1/16777216 : ℚ)^r *
      (1-1/16777216 : ℚ)^(1048576-r) * ((min (r*8) 524288).choose 8 : ℚ) /
      (524288 : ℕ).choose 8) ≤ (1/2 : ℚ)^128 := by
  apply le_trans (exact_clipped_upper 1048576 8 524288 33 (1/16777216) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  norm_num [sum_range_succ, Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]

theorem result :
    let p : ℚ := 1 / 16777216
    let secure := fun q k t : ℕ ↦
      (∑ r ∈ range (q+1), (q.choose r : ℚ) * p^r * (1-p)^(q-r) *
        ((min (r*k) t).choose k : ℚ) / t.choose k) ≤ (1/2 : ℚ)^128
    secure 65536 9 73728 ∧ secure 1048576 8 524288 ∧
    PorsCosts.costs 9 13 356 83
        159251067449934267897542830740320
        548413957504506183422573325328384 =
        (2136767, 323303, 2920, 369, 9352009) ∧
    PorsCosts.costs 8 16 354 95
        233146130913814356175651347243200
        368856360913341826384007936050397184 =
        (1459524, 383848, 3096, 384, 9470293) :=
  ⟨q16_pors_security, q20_pors_security, PorsCosts.both⟩

end PorsProof

end B_dd5722d396c04bdce0f482559fa1f913f6fedd93002ec1c471fe5e00dc135536

namespace B_ac6a8dcab55f1710cf023f44eb56ab9413a2df2e8297a16ee6a410d1b42f2182
open Finset _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsOctopus _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsCdf
open _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsCapacity _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsRadix _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.TermPors
open _root_.B_3be2981825033a588d747e679db63c4ae4414b02e739aac0b23e0aec806efe85.PorsModel _root_.B_00db9c0a8c30a3881a08a867fa6978973730dc80552d7783efcd4d1c97ce0dfa.PorsOrder
namespace PorsUpper

private theorem at16 : count (tree 9 13) 9 83=548413957504506183422573325328384 := by
  change count shape16 9 83=_
  have h := correct shape16 9 83 154 (2^156)
    (by simp [shape16,height,full_height]) (by decide) (by simp [shape16,leaves,full_leaves])
  rw [←h]
  simp only [shape16,pack,pack_full]
  decide +kernel

private theorem at20 : count (tree 8 16) 8 95=368856360913341826384007936050397184 := by
  change count (full 19) 8 95=_
  have h := correct (full 19) 8 95 153 (2^162)
    (by rw [full_height];decide) (by decide) (by rw [full_leaves];decide)
  rw [←h,pack_full];decide +kernel

private theorem at90 : 0<count (tree 8 16) 8 90 := by
  change 0<count (full 19) 8 90
  have h := correct (full 19) 8 90 153 (2^162)
    (by rw [full_height];decide) (by decide) (by rw [full_leaves];decide)
  rw [←h,pack_full];decide +kernel

private theorem monotone_accept (T : Shape) (d u k a w l s i j : ℕ) (hi : i≤j)
    (hit : accepts T d u k a w l s i) : accepts T d u k a w l s j := by
  obtain ⟨pos,old⟩ := hit
  have le := counts_mono T k hi
  have npos : 0<binom (k*2^a) k := by
    rw [show binom (k*2^a) k=(k*2^a).choose k by
      rw [Nat.choose_eq_descFactorial_div_factorial];rfl]
    exact Nat.choose_pos (Nat.le_mul_of_pos_right _ (by positivity))
  have form (N v : ℕ) (hn : 0<N) (hv : 0<v) : (N+v-1)/v=(N-1)/v+1 := by
    rw [show N+v-1=N-1+v by omega,Nat.add_div_right _ hv]
  have costLe : cost T k a j≤cost T k a i := by
    unfold cost
    rw [form _ _ npos (pos.trans_le le),form _ _ npos pos]
    exact Nat.add_le_add_right (Nat.div_le_div_left le pos) 1
  exact ⟨pos.trans_le le,by omega⟩

private def gasCount (w l c : ℕ) :=
  42*(2*(2^12*(l*w+2)-1 + (w^l+c-1)/c))+(th l-42)*(2*2^12)

private def ratio (k a w l c f : ℕ) := 0<f ∧
  100*(gasCount w l c+42*(3*(k*2^a)-1)+96*((binom (k*2^a) k+f-1)/f)) <
    111*(gasCount w l c+42*(k-1)*(3*2^a-1)+th (k-1)+96*2^a)

private theorem ratio_iff (T : Shape) (k a w l s j c f : ℕ)
    (wcount : Fintype.card (layer w l s)=c) (fcount : count T k j=f) :
    accepts T 2 12 k a w l s j ↔ ratio k a w l c f := by
  subst c; subst f; rfl

private theorem signer_eq (T : Shape) (k a w l s m c f : ℕ)
    (wcount : Fintype.card (layer w l s)=c) (fcount : count T k m=f) :
    signer 2 12 k a w l s (cost T k a m) =
      2*(2^12*(l*w+2)-1+(w^l+c-1)/c)+(3*(k*2^a)-1)+2*((binom (k*2^a) k+f-1)/f) := by
  subst c; subst f; rfl

private theorem pick16 (word : Fintype.card (layer 24 28 480)=267430424425333060053132225839458)
    (prev : count (tree 9 13) 9 82=303488524140323976175996603736064) :
    choice (tree 9 13) 2 12 9 13 24 28 480 83 := by
  refine ⟨by decide,by decide,?_,Or.inl ?_,?_⟩
  · exact lt_of_lt_of_eq (by decide) prev.symm
  · apply (ratio_iff _ _ _ _ _ _ _ _ _ word at16).mpr
    unfold ratio; decide +kernel
  · intro j start stop
    change 82≤j at start
    rw [show j=82 by omega]
    intro hit
    have no : ¬ratio 9 13 24 28 267430424425333060053132225839458 303488524140323976175996603736064 := by
      unfold ratio; decide +kernel
    exact no ((ratio_iff _ _ _ _ _ _ _ _ _ word prev).mp hit)

private theorem pick20 (word : Fintype.card (layer 22 29 450)=734034997610577817650969011613712)
    (prev : count (tree 8 16) 8 94=205886724379025568941566210703556608) :
    choice (tree 8 16) 2 12 8 16 22 29 450 95 := by
  refine ⟨by decide,by decide,at90,Or.inl ?_,?_⟩
  · apply (ratio_iff _ _ _ _ _ _ _ _ _ word at20).mpr
    unfold ratio; decide +kernel
  · intro j _ stop hit
    have no : ¬ratio 8 16 22 29 734034997610577817650969011613712 205886724379025568941566210703556608 := by
      unfold ratio; decide +kernel
    exact no ((ratio_iff _ _ _ _ _ _ _ _ _ word prev).mp
      (monotone_accept _ _ _ _ _ _ _ _ j 94 (by omega) hit))

private theorem risk16 : expectation 16 24 9 13 ≤ 1/(2:ℚ)^128 := by
  have hit := _root_.B_dd5722d396c04bdce0f482559fa1f913f6fedd93002ec1c471fe5e00dc135536.PorsProof.result.1
  unfold expectation _root_.B_00db9c0a8c30a3881a08a867fa6978973730dc80552d7783efcd4d1c97ce0dfa.PorsMonotone.average _root_.B_00db9c0a8c30a3881a08a867fa6978973730dc80552d7783efcd4d1c97ce0dfa.PorsMonotone.mass
  rw [sum_div]
  simpa only [one_div_pow,show (2:ℚ)^24=16777216 by norm_num,
    show (2:ℕ)^16=65536 by decide,show 9*2^13=73728 by decide] using hit

private theorem risk20 : expectation 20 24 8 16 ≤ 1/(2:ℚ)^128 := by
  have hit := _root_.B_dd5722d396c04bdce0f482559fa1f913f6fedd93002ec1c471fe5e00dc135536.PorsProof.result.2.1
  unfold expectation _root_.B_00db9c0a8c30a3881a08a867fa6978973730dc80552d7783efcd4d1c97ce0dfa.PorsMonotone.average _root_.B_00db9c0a8c30a3881a08a867fa6978973730dc80552d7783efcd4d1c97ce0dfa.PorsMonotone.mass
  rw [sum_div]
  simpa only [one_div_pow,show (2:ℚ)^24=16777216 by norm_num,
    show (2:ℕ)^20=1048576 by decide,show 8*2^16=524288 by decide] using hit

/-- Actual upper witnesses in the same risk, tree and fixed-point cost model
    as the all-layer lower bound. -/
theorem result (p : ℕ) (regime : p=16 ∨ p=20) :
    ∃ d u k a w l s m : ℕ, 0<d ∧ 0<u ∧ 0<k ∧ 0<a ∧ 2≤w ∧ 0<l ∧ 2^128≤w^l ∧
    0<Fintype.card (layer w l s) ∧ choice (tree k a) d u k a w l s m ∧
    signer d u k a w l s (cost (tree k a) k a m)≤10000000 ∧
    verifier d u k m w l s≤450 ∧ expectation p (d*u) k a ≤ 1/(2:ℚ)^128 ∧
    bytes d u k m l=(if p=16 then 2792 else 3000) := by
  rcases regime with rfl|rfl
  · have word : Fintype.card (layer 24 28 480)=267430424425333060053132225839458 :=
      _root_.B_c442b0087dece921ddc60b1c71135369fe26187f5745474c3fb4e2b2f1e8ebcb.PorsWords.actual_witness_counts.1
    have limit : count (tree 9 13) 9 82=303488524140323976175996603736064 := c9_13_82
    refine ⟨2,12,9,13,24,28,480,83,by decide,by decide,by decide,by decide,by decide,by decide,
      by decide,lt_of_lt_of_eq (by decide) word.symm,?_,?_,by decide,risk16,by decide⟩
    · exact pick16 word limit
    · exact (signer_eq _ _ _ _ _ _ _ _ _ word at16).le.trans (by decide +kernel)
  · have word : Fintype.card (layer 22 29 450)=734034997610577817650969011613712 :=
      _root_.B_c442b0087dece921ddc60b1c71135369fe26187f5745474c3fb4e2b2f1e8ebcb.PorsWords.actual_witness_counts.2
    have limit : count (tree 8 16) 8 94=205886724379025568941566210703556608 := c8_16_94
    refine ⟨2,12,8,16,22,29,450,95,by decide,by decide,by decide,by decide,by decide,by decide,
      by decide,lt_of_lt_of_eq (by decide) word.symm,?_,?_,by decide,risk20,by decide⟩
    · exact pick20 word limit
    · exact (signer_eq _ _ _ _ _ _ _ _ _ word at20).le.trans (by decide +kernel)

end PorsUpper

end B_ac6a8dcab55f1710cf023f44eb56ab9413a2df2e8297a16ee6a410d1b42f2182

namespace SignatureSize

/-- The PORS+FP signature sizes in bytes at the two hash caps. Here p is
    log₂(q), d is the number of layers and u is the positive layer height. -/
def pors (p b : ℕ) : Prop :=
  ∃ d u k a w l s m : ℕ,
    0<d ∧ 0<u ∧ 0<k ∧ 0<a ∧ 2≤w ∧ 0<l ∧ 2^128≤w^l ∧
    0<Fintype.card (_root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsRadix.layer w l s) ∧
    _root_.B_3be2981825033a588d747e679db63c4ae4414b02e739aac0b23e0aec806efe85.PorsModel.choice (_root_.B_3be2981825033a588d747e679db63c4ae4414b02e739aac0b23e0aec806efe85.PorsModel.tree k a) d u k a w l s m ∧
    _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsRadix.signer d u k a w l s
      (_root_.B_3be2981825033a588d747e679db63c4ae4414b02e739aac0b23e0aec806efe85.PorsModel.cost (_root_.B_3be2981825033a588d747e679db63c4ae4414b02e739aac0b23e0aec806efe85.PorsModel.tree k a) k a m)≤10000000 ∧
    _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsRadix.verifier d u k m w l s≤450 ∧
    _root_.B_00db9c0a8c30a3881a08a867fa6978973730dc80552d7783efcd4d1c97ce0dfa.PorsOrder.expectation p (d*u) k a ≤ 1/(2:ℚ)^128 ∧
    _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsRadix.bytes d u k m l=b

/-- FORS+C with at least a forced zero bits, including the omitted tree index.
    Set z=a to recover the study's fixed-grinding implementation. -/
def fors (p b : ℕ) : Prop :=
  ∃ d u k a z w l s : ℕ,
    0<d ∧ 0<u ∧ 0<k ∧ 0<a ∧ a≤z ∧ 2≤w ∧ 0<l ∧ 2^128≤w^l ∧
    0<Fintype.card (_root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e.PorsRadix.layer w l s) ∧
    _root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e.ForsRisk.forsSign d u k a z w l s≤10000000 ∧
    _root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e.ForsRisk.forsVerify d u k a w l s≤450 ∧
    _root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e.ForsRisk.risk (2^p) (d*u) k a*2^128≤(2:ℚ)^z ∧
    _root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e.ForsRisk.forsBytes d u k a l=b

private theorem total (q : ℕ) (prob : ℚ) :
    _root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e.PorsMonotone.average q prob (fun _ ↦ 1) = 1 := by
  induction q with
  | zero => simp [_root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e.PorsMonotone.average,_root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e.PorsMonotone.mass]
  | succ q ih => rw [_root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e.PorsMonotone.avg_step,ih]; ring

/-- No feasible full-word signature in either family is smaller. -/
theorem all_layers_lower_bound (p : ℕ) (regime : p=16 ∨ p=20) :
    ∀ b : ℕ, pors p b ∨ fors p b → (if p=16 then 2792 else 3000) ≤ b := by
    intro b feasible
    rcases feasible with good|good
    · obtain ⟨d,u,k,a,w,l,s,m,hd,hu,hk,ha,hw,hl,cap,live,ch,sg,ve,risk,rfl⟩ := good
      exact _root_.B_98566e66049ddeeb3621ba71025a13b9cf58094facdcd9678ea2bf5f5e4c41fa.PorsFloor.result p d u k a w l s m regime hd hu hk ha hw hl cap live ch sg ve risk
    · obtain ⟨d,u,k,a,z,w,l,s,hd,hu,hk,ha,hz,hw,hl,cap,live,sg,ve,risk,rfl⟩ := good
      by_cases two : 2≤k
      · have bound := _root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e.ForsRisk.fors_floor d u k a z w l s hd hu two ha hz hl hw cap live sg ve
        rcases regime with rfl|rfl
        · have h := bound.1 risk
          change 2792 ≤ _
          omega
        · have h := bound.2 risk
          change 3000 ≤ _
          omega
      · have eq : k=1 := by omega
        subst k
        have one : _root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e.ForsRisk.risk (2^p) (d*u) 1 a=1 := by
          unfold _root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e.ForsRisk.risk
          simp only [Nat.sub_self,pow_zero]
          exact total ..
        rw [one,one_mul] at risk
        have budget : 2^z ≤ 10000000 := by
          unfold _root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e.ForsRisk.forsSign at sg
          omega
        have tooSmall : (2:ℚ)^z ≤ 10000000 := by exact_mod_cast budget
        have impossible : ¬(2:ℚ)^128≤10000000 := by norm_num
        exact (impossible (risk.trans tooSmall)).elim

/-- The size is attained and every element of the very same set is at least
    this large. All positive layer counts and all full-word radices are covered. -/
theorem full_word_minima (p : ℕ) (regime : p=16 ∨ p=20) :
    IsLeast {b : ℕ | pors p b ∨ fors p b} (if p=16 then 2792 else 3000) := by
  exact ⟨Or.inl (_root_.B_ac6a8dcab55f1710cf023f44eb56ab9413a2df2e8297a16ee6a410d1b42f2182.PorsUpper.result p regime),
    fun b valid ↦ all_layers_lower_bound p regime b valid⟩

end SignatureSize
