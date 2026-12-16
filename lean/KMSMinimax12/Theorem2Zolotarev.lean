/-
  KMSMinimax12.Theorem2Zolotarev
  Pure-Init formalization of Theorem 2 algebraic cores.
-/
import KMSMinimax12.Basic

namespace KMSMinimax12

/-- Exact complement factorization for b_y(u) = (u^2 + y^2)/(1 + y^2 u^2) at scale D. -/
theorem blaschke_complement_identity (D u2 y2 : Int) :
    (D * D + y2 * u2) - D * (u2 + y2) = (D - u2) * (D - y2) := by
  have h1 : (D - u2) * (D - y2) = D * D - D * y2 - u2 * D + u2 * y2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  rw [h1, Int.mul_add, Int.mul_comm u2 D, Int.mul_comm u2 y2]
  omega

/-- Strict positivity of 1 - b_y(u) for u^2 < D and y^2 < D. -/
theorem blaschke_factor_strict_lt_one (D u2 y2 : Int)
    (hu : u2 < D) (hy : y2 < D) :
    D * (u2 + y2) < D * D + y2 * u2 := by
  have hpos : 0 < (D - u2) * (D - y2) := Int.mul_pos (by omega) (by omega)
  have hid := blaschke_complement_identity D u2 y2
  omega

/-- Strict monotonicity of b_y(u) in u^2 for 0 < y^2 < D and u1 < u2. -/
theorem blaschke_strict_monotone_in_u2 (D u1 u2 y2 : Int)
    (hD : 0 < D) (hy0 : 0 < y2) (hyD : y2 < D) (hu : u1 < u2) :
    (u1 + y2) * (D * D + y2 * u2) < (u2 + y2) * (D * D + y2 * u1) := by
  have hdiff :
      (u2 + y2) * (D * D + y2 * u1) - (u1 + y2) * (D * D + y2 * u2) =
      (u2 - u1) * (D * D - y2 * y2) := by
    have hL : (u2 + y2) * (D * D + y2 * u1) =
        u2 * (D * D) + u2 * (y2 * u1) + y2 * (D * D) + y2 * (y2 * u1) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have hR : (u1 + y2) * (D * D + y2 * u2) =
        u1 * (D * D) + u1 * (y2 * u2) + y2 * (D * D) + y2 * (y2 * u2) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have hF : (u2 - u1) * (D * D - y2 * y2) =
        u2 * (D * D) - u2 * (y2 * y2) - u1 * (D * D) + u1 * (y2 * y2) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have hc1 : u2 * (y2 * u1) = u1 * (y2 * u2) := by ac_rfl
    have hc2 : y2 * (y2 * u1) = u1 * (y2 * y2) := by ac_rfl
    have hc3 : y2 * (y2 * u2) = u2 * (y2 * y2) := by ac_rfl
    omega
  have hDD : y2 * y2 < D * D := by
    have h1 : y2 * y2 < y2 * D := Int.mul_lt_mul_of_pos_left hyD hy0
    have h2 : y2 * D < D * D := Int.mul_lt_mul_of_pos_right hyD hD
    omega
  have hpos : 0 < (u2 - u1) * (D * D - y2 * y2) := Int.mul_pos (by omega) (by omega)
  omega

/-- Exact unit-circle unimodularity of b_y(z) = (z^2 + y^2)/(1 + y^2 z^2). -/
theorem blaschke_unimodular_identity (a b R t : Int) (hcircle : a * a + b * b = R * R) :
    (a + t * R) * (a + t * R) + b * b = (R + t * a) * (R + t * a) + (t * b) * (t * b) := by
  have hL : (a + t * R) * (a + t * R) + b * b =
      (a * a + b * b) + 2 * (a * (t * R)) + (t * R) * (t * R) := by
    have h1 : (a + t * R) * (a + t * R) = a * a + a * (t * R) + (t * R) * a + (t * R) * (t * R) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have h2 : (t * R) * a = a * (t * R) := Int.mul_comm _ _
    omega
  have hR : (R + t * a) * (R + t * a) + (t * b) * (t * b) =
      R * R + 2 * (R * (t * a)) + t * t * (a * a + b * b) := by
    have h1 : (R + t * a) * (R + t * a) = R * R + R * (t * a) + (t * a) * R + (t * a) * (t * a) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have h2 : (t * a) * R = R * (t * a) := Int.mul_comm _ _
    have h3 : (t * a) * (t * a) = t * t * (a * a) := by ac_rfl
    have h4 : (t * b) * (t * b) = t * t * (b * b) := by ac_rfl
    have h5 : t * t * (a * a + b * b) = t * t * (a * a) + t * t * (b * b) := Int.mul_add _ _ _
    omega
  have hTR : (t * R) * (t * R) = t * t * (R * R) := by ac_rfl
  have hmid : a * (t * R) = R * (t * a) := by ac_rfl
  rw [hL, hR, hcircle, hTR, hmid]

/-- Exact annulus infinite-product positivity factor identity (Theorem 2(a)-(b) core). -/
theorem annulus_product_factor_identity (D x A B : Int) :
    (D * x + A * D) * (D * D + B * x) - (D * D + A * x) * (D * x + B * D) =
    D * (A - B) * (D * D - x * x) := by
  have h1 : (D * x + A * D) * (D * D + B * x) =
      (D * x) * (D * D) + (D * x) * (B * x) + (A * D) * (D * D) + (A * D) * (B * x) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have h2 : (D * D + A * x) * (D * x + B * D) =
      (D * D) * (D * x) + (D * D) * (B * D) + (A * x) * (D * x) + (A * x) * (B * D) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have h3 : D * (A - B) * (D * D - x * x) =
      D * A * (D * D) - D * B * (D * D) - D * A * (x * x) + D * B * (x * x) := by
    rw [Int.mul_sub (D * (A - B)), Int.mul_sub D A B, Int.sub_mul, Int.sub_mul]; omega
  have hc1 : (D * x) * (D * D) = (D * D) * (D * x) := by ac_rfl
  have hc2 : (A * D) * (B * x) = (A * x) * (B * D) := by ac_rfl
  have hc3 : (A * D) * (D * D) = D * A * (D * D) := by ac_rfl
  have hc4 : (D * D) * (B * D) = D * B * (D * D) := by ac_rfl
  have hc5 : (D * x) * (B * x) = D * B * (x * x) := by ac_rfl
  have hc6 : (A * x) * (D * x) = D * A * (x * x) := by ac_rfl
  omega

/-- Strict positivity of every factor of the exact annulus product on zeta in (R, 1). -/
theorem annulus_product_factor_gt_one (D x A B : Int)
    (hD : 0 < D) (hx0 : 0 < x) (hxD : x < D) (hBA : B < A) :
    (D * D + A * x) * (D * x + B * D) < (D * x + A * D) * (D * D + B * x) := by
  have hid := annulus_product_factor_identity D x A B
  have hxx : x * x < D * D := by
    have h1 : x * x < x * D := Int.mul_lt_mul_of_pos_left hxD hx0
    have h2 : x * D < D * D := Int.mul_lt_mul_of_pos_right hxD hD
    omega
  have hp1 : 0 < D * (A - B) := Int.mul_pos hD (by omega)
  have hp2 : 0 < D * (A - B) * (D * D - x * x) := Int.mul_pos hp1 (by omega)
  omega

/-- Product of a list of natural numbers. -/
def prodNat : List Nat → Nat
  | [] => 1
  | a :: l => a * prodNat l

/-- Sum of gaps (D - a_j) for a list of natural numbers <= D. -/
def sumGapNat (D : Nat) : List Nat → Nat
  | [] => 0
  | a :: l => (D - a) + sumGapNat D l

theorem prodNat_le_pow (D : Nat) (l : List Nat) (h : ∀ a ∈ l, a ≤ D) :
    prodNat l ≤ D ^ l.length := by
  induction l with
  | nil => simp [prodNat]
  | cons a tl ih =>
    simp only [prodNat, List.length_cons, Nat.pow_succ]
    have ha : a ≤ D := h a (by simp)
    have htl : prodNat tl ≤ D ^ tl.length := ih (fun x hx => h x (by simp [hx]))
    have hmul : a * prodNat tl ≤ D * D ^ tl.length := Nat.mul_le_mul ha htl
    rw [Nat.mul_comm D (D ^ tl.length)] at hmul
    exact hmul

/-- Exact telescoping product bound (Theorem 2(a) shifted-contour L1 core). -/
theorem telescoping_product_bound (D : Nat) (l : List Nat) (h : ∀ a ∈ l, a ≤ D) :
    D ^ l.length ≤ prodNat l + D ^ (l.length - 1) * sumGapNat D l := by
  induction l with
  | nil => simp [prodNat, sumGapNat]
  | cons a tl ih =>
    cases tl with
    | nil =>
      have ha : a ≤ D := h a (by simp)
      simp [prodNat, sumGapNat]
      omega
    | cons b tl' =>
      have ha : a ≤ D := h a (by simp)
      have htl_bound := ih (fun x hx => h x (by simp [hx]))
      let m := (b :: tl').length
      change D ^ (m + 1) ≤ a * prodNat (b :: tl') + D ^ m * ((D - a) + sumGapNat D (b :: tl'))
      have hDa : a + (D - a) = D := by omega
      have hsplit : D ^ (m + 1) = a * D ^ m + (D - a) * D ^ m := by
        calc D ^ (m + 1) = D * D ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
          _ = (a + (D - a)) * D ^ m := by rw [hDa]
          _ = a * D ^ m + (D - a) * D ^ m := Nat.add_mul _ _ _
      have hstep1 : a * D ^ m ≤ a * prodNat (b :: tl') + a * (D ^ (m - 1) * sumGapNat D (b :: tl')) := by
        have hmul := Nat.mul_le_mul_left a htl_bound
        rw [Nat.mul_add] at hmul
        exact hmul
      have hstep2 : a * D ^ (m - 1) ≤ D ^ m := by
        have hmul := Nat.mul_le_mul_right (D ^ (m - 1)) ha
        have hm1 : (m - 1) + 1 = m := by simp [m]
        have hpow : D * D ^ (m - 1) = D ^ m := by
          rw [Nat.mul_comm, ← Nat.pow_succ]; exact congrArg (D ^ ·) hm1
        omega
      have hstep3 : a * (D ^ (m - 1) * sumGapNat D (b :: tl')) ≤ D ^ m * sumGapNat D (b :: tl') := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right (sumGapNat D (b :: tl')) hstep2
      have hstep4 : (D - a) * D ^ m + D ^ m * sumGapNat D (b :: tl') =
          D ^ m * ((D - a) + sumGapNat D (b :: tl')) := by
        rw [Nat.mul_add, Nat.mul_comm (D - a) (D ^ m)]
      omega

end KMSMinimax12
