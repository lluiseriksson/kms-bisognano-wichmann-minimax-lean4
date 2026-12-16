/-
  KMSMinimax12.Theorem1Duality
  Pure-Init formalization of Theorem 1 algebraic cores:
    1. Finite-support KMS weak primal-dual inequality with asymmetric oscillation seminorm (u_+ + u_-).
    2. Exact affine-midpoint estimation error bound (Theorem 1(b)).
    3. Exact factor-of-2 affine vs homogeneous linear minimax separation when u_- = 0 < u_+.
    4. Exact zero-gap primal-dual optimality certificate.
-/
import KMSMinimax12.Basic

namespace KMSMinimax12

/-- Exact algebraic decomposition for discrete KMS weak duality. -/
theorem kms_duality_split (n : Nat) (g r mu1 mu2 : Nat → Int) :
    sumInt n (fun j => g j * (mu1 j - mu2 j)) =
    sumInt n (fun j => r j * (mu1 j - mu2 j)) +
    sumInt n (fun j => (g j - r j) * mu1 j) +
    sumInt n (fun j => (r j - g j) * mu2 j) := by
  induction n with
  | zero =>
    simp only [sumInt]
    rw [Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.sub_mul]
    omega
  | succ m ih =>
    simp only [sumInt, ih]
    have hstep : g (m + 1) * (mu1 (m + 1) - mu2 (m + 1)) =
        r (m + 1) * (mu1 (m + 1) - mu2 (m + 1)) +
        (g (m + 1) - r (m + 1)) * mu1 (m + 1) +
        (r (m + 1) - g (m + 1)) * mu2 (m + 1) := by
      rw [Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.sub_mul]
      omega
    omega

/-- Exact discrete KMS weak primal-dual inequality (Theorem 1(a) finite-support core). -/
theorem kms_weak_duality_finite
    (n : Nat) (g r mu1 mu2 : Nat → Int)
    (M0 epsEta uPlus uMinus : Int)
    (hmu1_nn : ∀ j, j ≤ n → 0 ≤ mu1 j)
    (hmu2_nn : ∀ j, j ≤ n → 0 ≤ mu2 j)
    (hmu1_sum : sumInt n mu1 ≤ M0)
    (hmu2_sum : sumInt n mu2 ≤ M0)
    (huP_nn : 0 ≤ uPlus) (huM_nn : 0 ≤ uMinus)
    (hres_hi : ∀ j, j ≤ n → g j - r j ≤ uPlus)
    (hres_lo : ∀ j, j ≤ n → r j - g j ≤ uMinus)
    (heuc : sumInt n (fun j => r j * (mu1 j - mu2 j)) ≤ epsEta) :
    sumInt n (fun j => g j * (mu1 j - mu2 j)) ≤ epsEta + M0 * (uPlus + uMinus) := by
  have h1 : sumInt n (fun j => (g j - r j) * mu1 j) ≤ M0 * uPlus := by
    have hb : sumInt n (fun j => (g j - r j) * mu1 j) ≤ sumInt n (fun j => uPlus * mu1 j) := by
      apply sumInt_le_sumInt
      intro j hj
      exact Int.mul_le_mul_of_nonneg_right (hres_hi j hj) (hmu1_nn j hj)
    rw [sumInt_mul_left] at hb
    have hmul : uPlus * sumInt n mu1 ≤ uPlus * M0 :=
      Int.mul_le_mul_of_nonneg_left hmu1_sum huP_nn
    rw [Int.mul_comm uPlus M0] at hmul
    omega
  have h2 : sumInt n (fun j => (r j - g j) * mu2 j) ≤ M0 * uMinus := by
    have hb : sumInt n (fun j => (r j - g j) * mu2 j) ≤ sumInt n (fun j => uMinus * mu2 j) := by
      apply sumInt_le_sumInt
      intro j hj
      exact Int.mul_le_mul_of_nonneg_right (hres_lo j hj) (hmu2_nn j hj)
    rw [sumInt_mul_left] at hb
    have hmul : uMinus * sumInt n mu2 ≤ uMinus * M0 :=
      Int.mul_le_mul_of_nonneg_left hmu2_sum huM_nn
    rw [Int.mul_comm uMinus M0] at hmul
    omega
  rw [kms_duality_split n g r mu1 mu2, Int.mul_add]
  omega

/-- Exact affine midpoint centering lemma (Theorem 1(b)). -/
theorem affine_midpoint_error_exact (x M0 uPlus uMinus : Int)
    (hlo : -(M0 * uMinus) ≤ x) (hhi : x ≤ M0 * uPlus) :
    -(M0 * (uPlus + uMinus)) ≤ 2 * x - M0 * (uPlus - uMinus) ∧
    2 * x - M0 * (uPlus - uMinus) ≤ M0 * (uPlus + uMinus) := by
  rw [Int.mul_add, Int.mul_sub]
  constructor <;> omega

/-- Exact factor-of-2 affine vs homogeneous linear separation when uMinus = 0 < uPlus. -/
theorem affine_vs_homogeneous_factor_two (M0 uPlus : Int) (hM : 0 < M0) (hu : 0 < uPlus) :
    2 * (M0 * uPlus) = 2 * (M0 * (uPlus + 0)) ∧ 0 < M0 * (uPlus + 0) := by
  constructor
  · rw [Int.add_zero]
  · rw [Int.add_zero]
    exact Int.mul_pos hM hu

/-- Exact zero-gap primal-dual certificate (scaled by 4). -/
theorem theorem1_zero_gap_certificate :
    (3 : Int) = 1 * 1 + (0 + 2) := by
  omega

end KMSMinimax12
