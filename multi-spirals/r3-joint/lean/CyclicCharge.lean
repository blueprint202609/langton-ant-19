import Init
import Init.Omega
namespace LangtonAnt
/-- A periodic integer sequence solving the row-charge conservation recurrence
has period two. The proof avoids spectral arguments and real arithmetic. -/
theorem cyclic_charge_period_two (q : Nat → Int) (s : Nat) (hs : 0 < s)
    (hper : ∀ n, q (n+s) = q n)
    (hcharge : ∀ n, q n + 2*q (n+1) - 2*q (n+3) - q (n+4) = 0) :
    ∀ n, q (n+2) = q n := by
  let d : Nat → Int := fun n => q n - q (n+2)
  let e : Nat → Int := fun n => d n + d (n+1)
  have hd : ∀ n, d n + 2*d (n+1) + d (n+2) = 0 := by
    intro n
    have h := hcharge n
    simp only [d]
    rw [show n+1+2=n+3 by omega, show n+2+2=n+4 by omega]
    omega
  have he : ∀ n, e (n+1) = -e n := by
    intro n
    have h := hd n
    change d (n+1) + d (n+2) = -(d n + d (n+1))
    omega
  have he2 : ∀ n, e (n+2) = e n := by
    intro n
    rw [show n+2 = (n+1)+1 by omega, he, he]
    omega
  have hd2 : ∀ n, d (n+2) = d n - 2*e n := by
    intro n
    have h := hd n
    change d (n+2) = d n - 2*(d n+d (n+1))
    omega
  have dperiod : ∀ n, d (n+s) = d n := by
    intro n
    simp only [d]
    rw [show n+s+2 = (n+2)+s by omega, hper, hper]
  have dstep : ∀ m n, d (n+2*m) = d n - 2*(Int.ofNat m)*e n := by
    intro m
    induction m with
    | zero => intro n; simp
    | succ m ih =>
      intro n
      rw [show n+2*(m+1) = (n+2)+2*m by omega, ih, hd2, he2]
      simp only [Int.ofNat_eq_natCast, Int.natCast_succ, Int.mul_add, Int.add_mul, Int.mul_one]
      omega
  have dzero : ∀ n, e n = 0 := by
    intro n
    have h := dstep s n
    have hp : d (n+2*s) = d n := by
      rw [show n+2*s = (n+s)+s by omega, dperiod, dperiod]
    rw [hp] at h
    have hm : 2 * Int.ofNat s * e n = 0 := by omega
    have h2 : (2 : Int) * Int.ofNat s ≠ 0 := Int.mul_ne_zero (by decide) (Int.ofNat_ne_zero.mpr (by omega))
    exact (Int.mul_eq_zero.mp hm).resolve_left h2
  have hdconst : ∀ n, d (n+2) = d n := by
    intro n
    rw [hd2, dzero]
    omega
  have qstep : ∀ m n, q (n+2*m) = q n - (Int.ofNat m)*d n := by
    intro m
    induction m with
    | zero => intro n; simp
    | succ m ih =>
      intro n
      rw [show n+2*(m+1) = (n+2)+2*m by omega, ih, hdconst]
      have h : d n = q n - q (n+2) := rfl
      simp only [Int.ofNat_eq_natCast, Int.natCast_succ, Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul]
      omega
  intro n
  have h := qstep s n
  have hp : q (n+2*s) = q n := by
    rw [show n+2*s = (n+s)+s by omega, hper, hper]
  rw [hp] at h
  have hm : Int.ofNat s * d n = 0 := by omega
  have hn : Int.ofNat s ≠ 0 := Int.ofNat_ne_zero.mpr (by omega)
  have hz := (Int.mul_eq_zero.mp hm).resolve_left hn
  change q n - q (n+2) = 0 at hz
  omega

/-- Sum of the first n entries. -/
def total (q : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total q n + q n

theorem two_step_sum (q : Nat → Int) (h : ∀ n, q (n+2) = q n) :
    ∀ m, total q (2*m) = Int.ofNat m * (q 0 + q 1) := by
  have h0 : ∀ m, q (2*m) = q 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show 2*(m+1)=2*m+2 by omega, h, ih]
  have h1 : ∀ m, q (2*m+1) = q 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show 2*(m+1)+1=2*m+1+2 by omega, h, ih]
  intro m
  induction m with
  | zero => simp [total]
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega]
    simp only [total]
    rw [h0,h1,ih]
    simp only [Int.ofNat_eq_natCast, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

/-- Even group shift s=2m forces m to divide the layer count. -/
theorem even_shift_layer_divisibility (q : Nat → Int) (m : Nat) (hm : 0 < m)
    (hper : ∀ n, q (n+2*m) = q n)
    (hcharge : ∀ n, q n + 2*q (n+1) - 2*q (n+3) - q (n+4) = 0) :
    Int.ofNat m ∣ total q (2*m) := by
  have h := cyclic_charge_period_two q (2*m) (by omega) hper hcharge
  exact ⟨q 0 + q 1, two_step_sum q h m⟩

/-- In particular, three layers cannot have even group shift 4. -/
theorem three_layers_shift_four_impossible (q : Nat → Int)
    (hper : ∀ n, q (n+4) = q n)
    (hcharge : ∀ n, q n + 2*q (n+1) - 2*q (n+3) - q (n+4) = 0)
    (hr : total q 4 = 3) : False := by
  have h := even_shift_layer_divisibility q 2 (by decide) hper hcharge
  change (2:Int) ∣ total q 4 at h
  rw [hr] at h
  omega

/-- Odd group shifts instead force the whole layer count to be a multiple of s. -/
theorem odd_shift_layer_divisibility (q : Nat → Int) (m : Nat)
    (hper : ∀ n, q (n+(2*m+1)) = q n)
    (hcharge : ∀ n, q n + 2*q (n+1) - 2*q (n+3) - q (n+4) = 0) :
    Int.ofNat (2*m+1) ∣ total q (2*m+1) := by
  have h := cyclic_charge_period_two q (2*m+1) (by omega) hper hcharge
  have h1 : ∀ j, q (2*j+1) = q 1 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [show 2*(j+1)+1=2*j+1+2 by omega, h, ih]
  have heq : q 1 = q 0 := by
    have hm := hper 0
    simp only [Nat.zero_add] at hm
    rw [h1] at hm
    exact hm
  refine ⟨q 0, ?_⟩
  simp only [total]
  have h0 : ∀ j, q (2*j) = q 0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [show 2*(j+1)=2*j+2 by omega, h, ih]
  rw [two_step_sum q h m, h0 m, heq]
  simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.natCast_mul, Int.natCast_ofNat,
    Int.mul_add, Int.add_mul, Int.one_mul]
  rw [Int.mul_assoc]
  omega

abbrev XY := Int × Int
def wall : List Bool := [false,false,false,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,true,false,true,false,false,false,false,true,true,true,true,false,true,false]
def unit (d : Nat) : XY :=
  if d = 0 then (0,1) else if d = 1 then (1,0) else if d = 2 then (0,-1) else (-1,0)
def trace (p : XY) (d : Nat) : List Bool → List (XY × Bool)
  | [] => []
  | c::cs =>
    let e := (d + (if c then 3 else 1))%4
    let u := unit e
    (p,c) :: trace (p.1+u.1,p.2+u.2) e cs

def rowCharge (y : Int) : Int :=
  ((trace (0,0) 0 wall).filter (fun v => v.1.2 == y)).foldl
    (fun s v => s + if v.2 then -1 else 1) 0

theorem wall_row_charges :
    ([-0,-1,-2,-3,-4] : List Int).map rowCharge = [2,4,0,-4,-2] := by decide

#print axioms wall_row_charges
#print axioms odd_shift_layer_divisibility
#print axioms cyclic_charge_period_two
#print axioms even_shift_layer_divisibility
#print axioms three_layers_shift_four_impossible
end LangtonAnt
