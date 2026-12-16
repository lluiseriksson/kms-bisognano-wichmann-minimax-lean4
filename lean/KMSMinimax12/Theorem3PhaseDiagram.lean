/-
  KMSMinimax12.Theorem3PhaseDiagram
  Pure-Init formalization of Theorem 3 algebraic & combinatorial cores.
-/
import KMSMinimax12.Basic

namespace KMSMinimax12

/-- Exact binomial sum sum_{k=0}^n C(n, k) = 2^n. -/
theorem sum_choose_eq_pow_two (n : Nat) : sumNat n (fun k => choose n k) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hshift : ∀ r : Nat, r ≤ m →
        sumNat (r + 1) (fun k => choose (m + 1) k) =
        sumNat r (fun k => choose m k) + sumNat r (fun k => choose m (k + 1)) + 1 := by
      intro r
      induction r with
      | zero =>
        intro _
        simp [sumNat, choose]
        omega
      | succ r' ihr =>
        intro hr
        have hp := ihr (by omega)
        simp only [sumNat, choose] at hp ⊢
        omega
    have htele : ∀ r : Nat, sumNat r (fun k => choose m (k + 1)) + 1 =
        sumNat r (fun k => choose m k) + choose m (r + 1) := by
      intro r
      induction r with
      | zero => simp [sumNat, choose_zero_right]; omega
      | succ r' ihr =>
        simp only [sumNat] at ihr ⊢
        omega
    have htop := hshift m (Nat.le_refl m)
    have ht := htele m
    rw [choose_eq_zero_of_lt m (m + 1) (by omega)] at ht
    rw [htop, Nat.pow_succ, ← ih]
    omega

/-- Exact L1 weight of the order-2n binomial finite-difference witness is 4^n. -/
theorem binomial_witness_l1_norm (n : Nat) :
    sumNat (2 * n) (fun k => choose (2 * n) k) = 4 ^ n := by
  rw [sum_choose_eq_pow_two (2 * n)]
  induction n with
  | zero => rfl
  | succ m ih =>
    have h1 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h1, Nat.pow_succ, Nat.pow_succ, ih, Nat.pow_succ]
    omega

/-- Exact binomial expansion over Int for all m : Nat and x, y : Int. -/
theorem binomial_expansion_int (m : Nat) (x y : Int) :
    sumInt m (fun k => (choose m k : Int) * x ^ k * y ^ (m - k)) = (y + x) ^ m := by
  induction m with
  | zero => simp [sumInt, choose]
  | succ n ih =>
    have hpow : (y + x) ^ (n + 1) = y * (y + x) ^ n + x * (y + x) ^ n := by
      rw [Int.pow_succ, Int.mul_comm ((y + x) ^ n) (y + x), Int.add_mul]
    rw [hpow, ← ih, ← sumInt_mul_left, ← sumInt_mul_left]
    have hpart : ∀ r : Nat, r ≤ n →
        sumInt r (fun k => (choose (n + 1) k : Int) * x ^ k * y ^ (n + 1 - k)) =
        sumInt r (fun k => y * ((choose n k : Int) * x ^ k * y ^ (n - k))) +
        (if r = 0 then 0 else sumInt (r - 1) (fun k => x * ((choose n k : Int) * x ^ k * y ^ (n - k)))) := by
      intro r
      induction r with
      | zero =>
        intro _
        simp only [sumInt, choose_zero_right, Int.pow_zero, Nat.sub_zero, ↓reduceIte]
        have h1 : y ^ (n + 1) = y * y ^ n := by rw [Int.pow_succ, Int.mul_comm]
        simp only [Int.natCast_one, Int.one_mul, Int.mul_one, h1]
        omega
      | succ r' ihr =>
        intro hr
        have hp := ihr (by omega)
        simp only [sumInt]
        rw [hp]
        have hsub1 : n + 1 - (r' + 1) = n - r' := by omega
        have hsub2 : n - (r' + 1) + 1 = n - r' := by omega
        have hchoose : (choose (n + 1) (r' + 1) : Int) = (choose n r' : Int) + (choose n (r' + 1) : Int) := by
          simp only [choose, Int.natCast_add]
        have hterm :
            (choose (n + 1) (r' + 1) : Int) * x ^ (r' + 1) * y ^ (n + 1 - (r' + 1)) =
            y * ((choose n (r' + 1) : Int) * x ^ (r' + 1) * y ^ (n - (r' + 1))) +
            x * ((choose n r' : Int) * x ^ r' * y ^ (n - r')) := by
          rw [hchoose, hsub1, Int.add_mul, Int.add_mul]
          have ha : (choose n r' : Int) * x ^ (r' + 1) * y ^ (n - r') =
              x * ((choose n r' : Int) * x ^ r' * y ^ (n - r')) := by
            rw [Int.pow_succ]; ac_rfl
          have hb : (choose n (r' + 1) : Int) * x ^ (r' + 1) * y ^ (n - r') =
              y * ((choose n (r' + 1) : Int) * x ^ (r' + 1) * y ^ (n - (r' + 1))) := by
            have hy : y ^ (n - r') = y * y ^ (n - (r' + 1)) := by
              rw [← hsub2, Int.pow_succ, Int.mul_comm]
            rw [hy]; ac_rfl
          omega
        cases r' with
        | zero =>
          simp only [↓reduceIte, Nat.add_sub_cancel, sumInt] at hterm ⊢
          omega
        | succ r'' =>
          have hne1 : r'' + 1 ≠ 0 := by omega
          have hne2 : r'' + 1 + 1 ≠ 0 := by omega
          simp only [hne1, hne2, ↓reduceIte, Nat.add_sub_cancel, sumInt] at hterm ⊢
          omega
    have htop := hpart n (Nat.le_refl n)
    simp only [sumInt]
    rw [htop]
    have hlast : (choose (n + 1) (n + 1) : Int) * x ^ (n + 1) * y ^ (n + 1 - (n + 1)) =
        x * ((choose n n : Int) * x ^ n * y ^ (n - n)) := by
      simp only [choose_self, Nat.sub_self, Int.pow_zero, Int.natCast_one, Int.one_mul, Int.mul_one]
      rw [Int.pow_succ, Int.mul_comm]
    cases n with
    | zero =>
      simp only [↓reduceIte, sumInt] at hlast ⊢
      omega
    | succ n' =>
      have hne : n' + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte, Nat.add_sub_cancel, sumInt] at hlast ⊢
      omega

/-- Exact alternating binomial finite-difference identity for order 2n. -/
theorem alternating_binomial_witness_identity (n : Nat) (a b : Int) :
    sumInt (2 * n) (fun k => (choose (2 * n) k : Int) * (-a) ^ k * b ^ (2 * n - k)) = (b - a) ^ (2 * n) := by
  rw [binomial_expansion_int (2 * n) (-a) b]
  have hsub : b + (-a) = b - a := by omega
  rw [hsub]

/-- Exact Legendre-Young conjugate identity 1/p + 1/p* = 1 (cleared denominators). -/
theorem legendre_conjugate_sum_one (pn pd : Int) (_h : pd < pn) :
    pd + (pn - pd) = pn := by
  omega

/-- Exact (p, q) Phase IV supercritical equivalence: alpha(p,q) > 0 <=> 1/p + 1/q < 1. -/
theorem phase_iv_iff_inv_sum_lt_one (pn pd qn qd : Int) :
    0 < (pn - pd) * qn - pn * qd ↔ pd * qn + pn * qd < pn * qn := by
  rw [Int.sub_mul]
  constructor <;> intro h <;> omega

/-- Exact (p, q) Phase III critical hyperbola equivalence: alpha(p,q) = 0 <=> 1/p + 1/q = 1. -/
theorem phase_iii_critical_iff_inv_sum_eq_one (pn pd qn qd : Int) :
    (pn - pd) * qn - pn * qd = 0 ↔ pd * qn + pn * qd = pn * qn := by
  rw [Int.sub_mul]
  constructor <;> intro h <;> omega

/-- Exact (p, q) Phase II subcritical equivalence: alpha(p,q) < 0 <=> 1/p + 1/q > 1. -/
theorem phase_ii_subcritical_iff_inv_sum_gt_one (pn pd qn qd : Int) :
    (pn - pd) * qn - pn * qd < 0 ↔ pn * qn < pd * qn + pn * qd := by
  rw [Int.sub_mul]
  constructor <;> intro h <;> omega

/-- Exact critical Gaussian-on-Gaussian point (p = 2, q = 2) lies on Phase III. -/
theorem phase_iii_gaussian_critical_point :
    (2 - 1 : Int) * 2 - 2 * 1 = 0 := by
  omega

/-- Exact compact-spectrum Gaussian Holder exponent: p* = 1, q = 2 => 1 - p*/q = 1/2. -/
theorem phase_iv_compact_gaussian_half :
    2 * (2 - 1 : Int) = 2 := by
  omega

end KMSMinimax12
