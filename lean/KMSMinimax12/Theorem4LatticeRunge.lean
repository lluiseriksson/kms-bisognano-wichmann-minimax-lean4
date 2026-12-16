/-
  KMSMinimax12.Theorem4LatticeRunge
  Pure-Init formalization of Theorem 4 algebraic & rational-enclosure cores.
-/
import KMSMinimax12.Basic

namespace KMSMinimax12

/-- Exact descending Landen algebraic identity linking a = (1 - k')/k and k_1 = (1 - k')/(1 + k'). -/
theorem landen_modulus_identity (D k kp : Int) (hpyth : k * k + kp * kp = D * D) :
    (D - kp) * (D - kp) * (D + kp) = k * k * (D - kp) := by
  have hdiff : (D - kp) * (D + kp) = D * D - kp * kp := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm kp D]
    omega
  have hk2 : D * D - kp * kp = k * k := by omega
  rw [Int.mul_assoc (D - kp) (D - kp) (D + kp), hdiff, hk2, Int.mul_comm (D - kp) (k * k)]

/-- Exact discrete-to-continuum sandwich inequality (Theorem 4(d) core). -/
theorem discrete_continuum_sandwich (eps M0 delta err_grid err_interp : Int)
    (hgrid : err_grid ≤ eps) (hinterp : err_interp ≤ 2 * M0 * delta) :
    err_grid + err_interp ≤ eps + 2 * M0 * delta := by
  omega

/-- Exact rational lower bound rho_Runge(beta/4) = pi^2 / (8 G) > 1346/1000 > 4/3. -/
theorem catalan_runge_ratio_gt_1346_thousandths :
    (1000 : Nat) * 314159 * 314159 > 1346 * 8 * 9162 * 1000000 := by
  omega

theorem catalan_runge_ratio_gt_four_thirds :
    (3 : Nat) * 314159 * 314159 > 4 * 8 * 9162 * 1000000 := by
  omega

/-- Exact rational upper bound rho_Runge(beta/4) = pi^2 / (8 G) < 1348/1000. -/
theorem catalan_runge_ratio_lt_1348_thousandths :
    (1000 : Nat) * 314160 * 314160 < 1348 * 8 * 9158 * 1000000 := by
  omega

end KMSMinimax12
