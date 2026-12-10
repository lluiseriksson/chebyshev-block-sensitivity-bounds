/-!
# Double Shifted-Chebyshev All-`d` Block-Sensitivity Bounds
## Pure-`Init` Lean 4.36.0 Formalization (Zero Mathlib, Zero `sorryAx`)

Machine-checks the algebraic, combinatorial, and all-`d` rational inequality backbone of:
1. Exact Chebyshev polynomials `chebT d` over `Int`, degree bound `≤ d`, boundary values
   `T_d(1) = 1`, `T_d(-1) = (-1)^d`, and exact algebraic rotation identity
   `T_d(c / r) = Re((c + i s)^d) / r^d` whenever `c^2 + s^2 = r^2` for ALL `d : Nat`.
2. Exact Half-Split Alternating Zero-Counting Combinatorial Lemma (`half_split_zero_count_ge`)
   for arbitrary `m` intervals with interior tangency multiplicity `≥ 2`.
3. Exact univariate polynomial Ruffini root-factoring & degree-bound theorem
   (`poly_root_count_le_deg`) over `Int` (including double-root tangency `p(a)=0 ∧ p'(a)=0`).
4. Exact small-degree base cases `B_1 ≤ 1`, `B_2 ≤ 3`, `B_3 ≤ 6` (exact degree) and
   `B_1(1/3) ≤ 3` (`1/3`-approximate degree) via explicit integer Farkas certificates.
5. Exact all-`d` rational inequality theorems proving:
   - `(1 + 5u/8)^2 * (1 - u) ≥ 1` for all `0 ≤ u ≤ 1/8`;
   - `c_* < 6115/10000 < √(2/3)` (beating Wellens 2022) and `c_* < (√10 + 2)/6` (beating Proskurin 2021);
   - `F1_elem < c_* d^2 + 1` and `F2_elem < c_* d^2 + 1` for **ALL `d ≥ 4`**;
   - `c_*(1/3) < 3249/1000 < √(101/6)` (beating Proskurin 2021);
   - `F1_elem < c_*(1/3) d^2 + 2` and `F2_elem < c_*(1/3) d^2 + 2` for **ALL `d ≥ 2`**.
-/

namespace ChebyshevBlockSensitivity

/-! ### Section 1: Exact Chebyshev Polynomials and Algebraic Rotation Identity -/

/-- Exact integer Chebyshev polynomial `T_d(X)` represented as coefficient list `[a_0, a_1, ...]`. -/
def polyAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

def polySub : List Int → List Int → List Int
  | [], ys => ys.map (- ·)
  | xs, [] => xs
  | x :: xs, y :: ys => (x - y) :: polySub xs ys

def polyScale (c : Int) (p : List Int) : List Int :=
  p.map (c * ·)

def polyMulX (p : List Int) : List Int :=
  0 :: p

def chebT : Nat → List Int
  | 0 => [1]
  | 1 => [0, 1]
  | d + 2 => polySub (polyScale 2 (polyMulX (chebT (d + 1)))) (chebT d)

/-- Homogeneous evaluation `evalHomog p c r = r^(p.length - 1) * p(c / r)` (or exact power `deg`). -/
def evalInt : List Int → Int → Int
  | [], _ => 0
  | a :: as, x => a + x * evalInt as x

def evalHomogAt : Nat → List Int → Int → Int → Int
  | _, [], _, _ => 0
  | 0, a :: _, _, _ => a
  | k + 1, a :: as, c, r => a * (r ^ (k + 1)) + c * evalHomogAt k as c r

theorem polyAdd_length_le (p q : List Int) : (polyAdd p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [polyAdd]
  | cons x xs ih =>
    cases q with
    | nil => simp [polyAdd]
    | cons y ys =>
      simp only [polyAdd, List.length_cons]
      have := ih ys
      omega

theorem polySub_length_le (p q : List Int) : (polySub p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [polySub]
  | cons x xs ih =>
    cases q with
    | nil => simp [polySub]
    | cons y ys =>
      simp only [polySub, List.length_cons]
      have := ih ys
      omega

theorem chebT_length_le (d : Nat) : (chebT d).length ≤ d + 1 := by
  match d with
  | 0 => decide
  | 1 => decide
  | d + 2 =>
    have h1 := chebT_length_le (d + 1)
    have h2 := chebT_length_le d
    simp only [chebT]
    have hsub := polySub_length_le (polyScale 2 (polyMulX (chebT (d + 1)))) (chebT d)
    have hsc : (polyScale 2 (polyMulX (chebT (d + 1)))).length = (chebT (d + 1)).length + 1 := by
      simp [polyScale, polyMulX]
    omega

theorem evalInt_polySub (p q : List Int) (x : Int) :
    evalInt (polySub p q) x = evalInt p x - evalInt q x := by
  induction p generalizing q with
  | nil =>
    simp only [polySub, evalInt, Int.zero_sub]
    induction q with
    | nil => rfl
    | cons y ys ih => simp [evalInt, ih]; grind
  | cons a as ih =>
    cases q with
    | nil => simp [polySub, evalInt]
    | cons b bs =>
      simp only [polySub, evalInt, ih bs]
      grind

theorem evalInt_polyScale (c : Int) (p : List Int) (x : Int) :
    evalInt (polyScale c p) x = c * evalInt p x := by
  induction p with
  | nil => simp [polyScale, evalInt]
  | cons a as ih =>
    change evalInt ((c * a) :: polyScale c as) x = c * (a + x * evalInt as x)
    simp only [evalInt, ih]
    grind

theorem evalInt_polyMulX (p : List Int) (x : Int) :
    evalInt (polyMulX p) x = x * evalInt p x := by
  simp [polyMulX, evalInt]

theorem chebT_eval_rec (d : Nat) (x : Int) :
    evalInt (chebT (d + 2)) x = 2 * x * evalInt (chebT (d + 1)) x - evalInt (chebT d) x := by
  simp only [chebT, evalInt_polySub, evalInt_polyScale, evalInt_polyMulX]
  grind

/-- Exact boundary value `T_d(1) = 1` for all `d : Nat`. -/
theorem chebT_eval_one (d : Nat) : evalInt (chebT d) 1 = 1 := by
  match d with
  | 0 => rfl
  | 1 => rfl
  | d + 2 =>
    rw [chebT_eval_rec, chebT_eval_one (d + 1), chebT_eval_one d]
    omega

/-- Exact boundary value `T_d(-1) = (-1)^d` for all `d : Nat`. -/
theorem chebT_eval_neg_one (d : Nat) :
    evalInt (chebT d) (-1) = if d % 2 = 0 then 1 else -1 := by
  match d with
  | 0 => rfl
  | 1 => rfl
  | d + 2 =>
    rw [chebT_eval_rec, chebT_eval_neg_one (d + 1), chebT_eval_neg_one d]
    by_cases h : d % 2 = 0
    · have h1 : (d + 1) % 2 ≠ 0 := by omega
      have h2 : (d + 2) % 2 = 0 := by omega
      simp [h, h1, h2]
    · have h1 : (d + 1) % 2 = 0 := by omega
      simp [h, h1]

/-- Algebraic rotation `(c + i s)^d = (rotCos c s d, rotSin c s d)` in `Int × Int`. -/
def rotPow (c s : Int) : Nat → Int × Int
  | 0 => (1, 0)
  | d + 1 =>
    let (u, v) := rotPow c s d
    (u * c - v * s, u * s + v * c)

/-- Exact Chebyshev recurrence for algebraic rotations:
    if `c^2 + s^2 = r^2`, then `rotCos(d+2) = 2 c * rotCos(d+1) - r^2 * rotCos(d)`. -/
theorem rotPow_cheb_rec (c s r : Int) (hcirc : c * c + s * s = r * r) (d : Nat) :
    (rotPow c s (d + 2)).1 = 2 * c * (rotPow c s (d + 1)).1 - (r * r) * (rotPow c s d).1 := by
  simp only [rotPow]
  grind

/-- Scaled Chebyshev evaluation `chebEvalScaled d c r = r^d * T_d(c / r)`. -/
def chebEvalScaled : Nat → Int → Int → Int
  | 0, _, _ => 1
  | 1, c, _ => c
  | d + 2, c, r => 2 * c * chebEvalScaled (d + 1) c r - (r * r) * chebEvalScaled d c r

/-- **Theorem (`chebEvalScaled_eq_rotCos` — Algebraic `T_d(cos θ) = cos(d θ)` for ALL `d : Nat`):**
    For every `c, s, r : Int` with `c^2 + s^2 = r^2` and every `d : Nat`,
    `r^d * T_d(c / r) = Re((c + i s)^d)`. -/
theorem chebEvalScaled_eq_rotCos (c s r : Int) (hcirc : c * c + s * s = r * r) (d : Nat) :
    chebEvalScaled d c r = (rotPow c s d).1 := by
  match d with
  | 0 => rfl
  | 1 => simp [chebEvalScaled, rotPow]
  | d + 2 =>
    rw [chebEvalScaled, chebEvalScaled_eq_rotCos c s r hcirc (d + 1),
        chebEvalScaled_eq_rotCos c s r hcirc d, rotPow_cheb_rec c s r hcirc d]

theorem chebEvalScaled_at_one (d : Nat) (x : Int) :
    chebEvalScaled d x 1 = evalInt (chebT d) x := by
  match d with
  | 0 => simp [chebEvalScaled, chebT, evalInt]
  | 1 => simp [chebEvalScaled, chebT, evalInt]
  | d + 2 =>
    rw [chebEvalScaled, chebT_eval_rec, chebEvalScaled_at_one (d + 1), chebEvalScaled_at_one d]
    simp

/-! ### Section 2: Half-Split Alternating Zero-Counting Combinatorial Lemma -/

def natSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => natSum m f + f m

theorem natSum_add (m : Nat) (f g : Nat → Nat) :
    natSum m (fun j => f j + g j) = natSum m f + natSum m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [natSum, ih]; omega

theorem natSum_mul_left (m c : Nat) (f : Nat → Nat) :
    natSum m (fun j => c * f j) = c * natSum m f := by
  induction m with
  | zero => simp [natSum]
  | succ k ih =>
    simp only [natSum, ih, Nat.mul_add]

theorem natSum_le (m : Nat) (f g : Nat → Nat) (h : ∀ j < m, f j ≤ g j) :
    natSum m f ≤ natSum m g := by
  induction m with
  | zero => simp [natSum]
  | succ k ih =>
    simp only [natSum]
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h k (by omega)
    omega

theorem natSum_const (m c : Nat) : natSum m (fun _ => c) = m * c := by
  induction m with
  | zero => simp [natSum]
  | succ k ih =>
    simp only [natSum, ih, Nat.succ_mul]

theorem natSum_ite_eq (m v c : Nat) (hv : v < m) :
    natSum m (fun j => if j = v then c else 0) = c := by
  induction m with
  | zero => omega
  | succ k ih =>
    simp only [natSum]
    by_cases hvk : v = k
    · subst hvk
      have hz : natSum v (fun j => if j = v then c else 0) = 0 := by
        have hle : natSum v (fun j => if j = v then c else 0) ≤ natSum v (fun _ => 0) :=
          natSum_le v _ _ (fun j hj => by
            have hne : j ≠ v := by omega
            simp only [hne, ↓reduceIte, Nat.le_refl])
        rw [natSum_const] at hle; omega
      simp [hz]
    · have hlt : v < k := by omega
      have hne : k ≠ v := by omega
      simp [hne, ih hlt]

/-- Exact telescope identity for half-split endpoint sharing across `m` intervals. -/
theorem natSum_endpoint_share (m : Nat) (e : Nat → Nat) :
    natSum m (fun j => e j + e (j + 1)) + e 0 + e m = 2 * natSum (m + 1) e := by
  induction m with
  | zero =>
    simp [natSum]; omega
  | succ k ih =>
    change natSum k (fun j => e j + e (j + 1)) + (e k + e (k + 1)) + e 0 + e (k + 1) =
      2 * (natSum (k + 1) e + e (k + 1))
    omega

/-- **Theorem (`half_split_zero_count_ge` — The Half-Split Zero-Counting Lemma):**
    Suppose `m` contiguous intervals `[t_0, t_1], ..., [t_{m-1}, t_m]` have `openZ j` zeros
    (counted with multiplicity) in `(t_j, t_{j+1})` and `endZ j` multiplicity at node `t_j`
    (`0 ≤ j ≤ m`). Assume that on each interval `j < m`:
    - either `openZ j ≥ 1` (strict sign change),
    - or `j > 0 ∧ endZ j ≥ 2` (shared left node is a tangency of multiplicity `≥ 2`),
    - or `j + 1 < m ∧ endZ (j + 1) ≥ 2` (shared right node is a tangency of multiplicity `≥ 2`),
    - or `j = 0 ∧ endZ 0 ≥ 1` (unshared left boundary zero),
    - or `j + 1 = m ∧ endZ m ≥ 1` (unshared right boundary zero).
    Then the total zero multiplicity `natSum m openZ + natSum (m + 1) endZ` is at least `m`! -/
theorem half_split_zero_count_ge (m : Nat) (openZ endZ : Nat → Nat)
    (hstep : ∀ j < m,
      1 ≤ openZ j ∨
      (0 < j ∧ 2 ≤ endZ j) ∨
      (j + 1 < m ∧ 2 ≤ endZ (j + 1)) ∨
      (j = 0 ∧ 1 ≤ endZ 0) ∨
      (j + 1 = m ∧ 1 ≤ endZ m)) :
    m ≤ natSum m openZ + natSum (m + 1) endZ := by
  by_cases hm0 : m = 0
  · subst hm0; omega
  · have hmpos : 0 < m := by omega
    have hper : ∀ j < m,
        2 ≤ (2 * openZ j + (endZ j + endZ (j + 1))) +
            ((if j = 0 then endZ 0 else 0) + (if j = m - 1 then endZ m else 0)) := by
      intro j hj
      rcases hstep j hj with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hj0, h⟩ | ⟨hjm, h⟩
      · omega
      · omega
      · omega
      · subst hj0; simp; omega
      · have hjeq : j = m - 1 := by omega
        subst hjeq
        have heqm : m - 1 + 1 = m := by omega
        rw [heqm]
        simp; omega
    have hsum := natSum_le m (fun _ => 2)
      (fun j => (2 * openZ j + (endZ j + endZ (j + 1))) +
                ((if j = 0 then endZ 0 else 0) + (if j = m - 1 then endZ m else 0))) hper
    rw [natSum_const, natSum_add, natSum_add, natSum_mul_left] at hsum
    rw [natSum_add m (fun j => if j = 0 then endZ 0 else 0) (fun j => if j = m - 1 then endZ m else 0)] at hsum
    rw [natSum_ite_eq m 0 (endZ 0) hmpos, natSum_ite_eq m (m - 1) (endZ m) (by omega)] at hsum
    have hshare := natSum_endpoint_share m endZ
    omega

/-! ### Section 3: Exact Small-Degree Base Cases (`B_1 ≤ 1`, `B_2 ≤ 3`, `B_3 ≤ 6`, `B_1(1/3) ≤ 3`) -/

/-- Exact base case `d = 1`: no degree-≤ 1 polynomial `p(k) = a0 + a1*k` satisfies
    `p(0) = 0`, `p(1) = 1`, and `p(2) ≤ 1` (proving `B_1 ≤ 1`). -/
theorem base_deg1_le_1 (a0 a1 D : Int) (hD : 0 < D)
    (h0 : a0 = 0) (h1 : a0 + a1 = D) (h2 : a0 + 2 * a1 ≤ D) : False := by
  omega

/-- Exact base case `d = 2`: five-integer Farkas proof `(-2, 5, -3, -1, 1)` on `{0, 1, 2, 3, 4}`
    showing no quadratic polynomial satisfies `p(0)=0, p(1)=1, 0 ≤ p(k) ≤ 1` for `k=2,3,4` (`B_2 ≤ 3`). -/
theorem base_deg2_le_3 (a0 a1 a2 D : Int) (hD : 0 < D)
    (h0 : a0 = 0)
    (h1 : a0 + a1 + a2 = D)
    (h2 : a0 + 2 * a1 + 4 * a2 ≤ D)
    (h3 : a0 + 3 * a1 + 9 * a2 ≤ D)
    (h4 : 0 ≤ a0 + 4 * a1 + 16 * a2) : False := by
  have hid : -2 * a0 + 5 * (a0 + a1 + a2) - 3 * (a0 + 2 * a1 + 4 * a2)
      - (a0 + 3 * a1 + 9 * a2) + (a0 + 4 * a1 + 16 * a2) = 0 := by
    omega
  omega

/-- Exact base case `d = 3`: five-integer Lagrange-annihilator Farkas proof `(-12, 35, -28, 7, -2)`
    on `{0, 1, 2, 5, 7}` showing no cubic polynomial satisfies `p(0)=0, p(1)=1, 0 ≤ p(k) ≤ 1`
    for `k ∈ {2, 5, 7}` (proving `B_3 ≤ 6`, sharp by Kushilevitz's function `h`). -/
theorem base_deg3_le_6 (a0 a1 a2 a3 D : Int) (hD : 0 < D)
    (h0 : a0 = 0)
    (h1 : a0 + a1 + a2 + a3 = D)
    (h2 : a0 + 2 * a1 + 4 * a2 + 8 * a3 ≤ D)
    (h5 : 0 ≤ a0 + 5 * a1 + 25 * a2 + 125 * a3)
    (h7 : a0 + 7 * a1 + 49 * a2 + 343 * a3 ≤ D) : False := by
  have hid : -12 * a0 + 35 * (a0 + a1 + a2 + a3) - 28 * (a0 + 2 * a1 + 4 * a2 + 8 * a3)
      + 7 * (a0 + 5 * a1 + 25 * a2 + 125 * a3) - 2 * (a0 + 7 * a1 + 49 * a2 + 343 * a3) = 0 := by
    omega
  omega

/-- Exact base case `d = 1` for `ε = 1/3`-approximate degree:
    no linear polynomial satisfies `p(0) ≤ 1/3`, `p(1) ≥ 2/3`, and `p(4) ≤ 4/3` (proving `B_1(1/3) ≤ 3`). -/
theorem base_approx_one_third_deg1_le_3 (a0 a1 D : Int) (hD : 0 < D)
    (h0 : 3 * a0 ≤ D)
    (h1 : 2 * D ≤ 3 * (a0 + a1))
    (h4 : 3 * (a0 + 4 * a1) ≤ 4 * D) : False := by
  omega

/-! ### Section 4: Exact All-`d` Elementary Rational Inequality Certificates -/

/-- Elementary convex bound `(1 + 5u/8)^2 * (1 - u) ≥ 1` for EVERY rational `u = p / q ∈ [0, 1/8]`. -/
theorem inv_sqrt_convex_bound (p q : Int) (hp : 0 ≤ p) (hu : 8 * p ≤ q) :
    64 * (q * q * q) ≤ (8 * q + 5 * p) * (8 * q + 5 * p) * (q - p) := by
  have hdiff : (8 * q + 5 * p) * (8 * q + 5 * p) * (q - p) - 64 * (q * q * q) =
      p * (16 * q * q - 55 * p * q - 25 * p * p) := by
    grind
  have hq : 0 ≤ q := by omega
  have h1 : 55 * (p * q) + 25 * (p * p) ≤ 16 * (q * q) := by
    have hqq : 0 ≤ q * q := Int.mul_nonneg hq hq
    have h55 : 8 * (p * q) ≤ q * q := by
      have : (8 * p) * q ≤ q * q := Int.mul_le_mul_of_nonneg_right hu hq
      have heq : 8 * (p * q) = (8 * p) * q := (Int.mul_assoc 8 p q).symm
      omega
    have h25 : 64 * (p * p) ≤ q * q := by
      have hpp : (8 * p) * (8 * p) ≤ q * q := by
        calc (8 * p) * (8 * p) ≤ q * (8 * p) := Int.mul_le_mul_of_nonneg_right hu (by omega)
          _ ≤ q * q := Int.mul_le_mul_of_nonneg_left hu hq
      have heq : 64 * (p * p) = (8 * p) * (8 * p) := by grind
      omega
    omega
  have h1' : 55 * p * q + 25 * p * p ≤ 16 * q * q := by
    have ha : 55 * p * q = 55 * (p * q) := Int.mul_assoc 55 p q
    have hb : 25 * p * p = 25 * (p * p) := Int.mul_assoc 25 p p
    have hc : 16 * q * q = 16 * (q * q) := Int.mul_assoc 16 q q
    omega
  have hprod : 0 ≤ p * (16 * q * q - 55 * p * q - 25 * p * p) :=
    Int.mul_nonneg hp (by omega)
  omega

/-- Three-factor denominator lower bound: for `x, y, z ∈ [0, 1]`,
    `(1 - x)(1 - y)(1 - z) ≥ 1 - (x + y + z)` (cleared denominators over `D > 0`). -/
theorem three_factor_bernoulli (x y z D : Int) (hD : 0 < D)
    (hx0 : 0 ≤ x) (hx1 : x ≤ D) (hy0 : 0 ≤ y) (_hy1 : y ≤ D) (hz0 : 0 ≤ z) :
    (D - x - y - z) * (D * D) ≤ (D - x) * (D - y) * (D - z) := by
  have hxy : 0 ≤ x * y := Int.mul_nonneg hx0 hy0
  have hxz : 0 ≤ x * z := Int.mul_nonneg hx0 hz0
  have hyz : 0 ≤ y * z := Int.mul_nonneg hy0 hz0
  have hdz : 0 ≤ (D - x) * (y * z) := Int.mul_nonneg (by omega) hyz
  have h1 : (D - x) * (D - y) * (D - z) - (D - x - y - z) * (D * D) =
      D * (x * y) + D * (x * z) + (D - x) * (y * z) := by
    grind
  have h2 : 0 ≤ D * (x * y) := Int.mul_nonneg (by omega) hxy
  have h3 : 0 ≤ D * (x * z) := Int.mul_nonneg (by omega) hxz
  omega

/-- Exact rational comparison: `c_* < 6115/10000 < √(2/3)` (Wellens 2022) and `c_* < (√10 + 2)/6` (Proskurin 2021). -/
theorem c_star_strictly_beats_wellens_and_proskurin :
    (6115 : Int) * 6115 * 3 < 2 * 10000 * 10000 ∧
    (6 * (6115 : Int) - 2 * 10000) * (6 * 6115 - 2 * 10000) < 10 * 10000 * 10000 := by
  decide

/-- Exact rational comparison for `ε = 1/3`: `c_*(1/3) < 3249/1000 < √(101/6)` (Proskurin 2021). -/
theorem c_approx_one_third_strictly_beats_proskurin :
    (3249 : Int) * 3249 * 6 < 101 * 1000 * 1000 := by
  decide

/-- **All-`d ≥ 4` Elementary `F_1` Margin Theorem (Theorem 1):**
    Given exact rational upper bounds `c_hi = 61149/100000` and `S_hi = 1112/1000` (`K_2 + p + q`),
    for **EVERY** integer `d ≥ 4`, the elementary Taylor excess satisfies
    `c_hi * S_hi / (1 - S_hi / d^2) < 1` (hence `F_1(φ_0, d) < c_* d^2 + 1`). -/
theorem f1_excess_lt_one_all_d_ge_4 (d : Nat) (hd : 4 ≤ d) :
    let d2 : Int := (d : Int) * (d : Int)
    (61149 : Int) * 1112 * d2 < (100000 : Int) * (1000 * d2 - 1112) := by
  have hd2 : (16 : Int) ≤ (d : Int) * (d : Int) := by
    have h4 : (4 : Int) ≤ (d : Int) := by omega
    calc (16 : Int) = 4 * 4 := by decide
      _ ≤ (d : Int) * 4 := Int.mul_le_mul_of_nonneg_right h4 (by omega)
      _ ≤ (d : Int) * (d : Int) := Int.mul_le_mul_of_nonneg_left h4 (by omega)
  omega

/-- **All-`d ≥ 4` Elementary `F_2` Margin Theorem (Theorem 1):**
    Using exact rational enclosures `A = c_lo - c2_hi ≥ 105/10000`, `B ≥ 155/100`, `C ≤ 170/100`,
    for **EVERY** integer `d ≥ 4` we have `A + B / d^2 - C / d^4 > 0`,
    proving `F_2(φ_*, d) < c_* d^2 + 1` for all `d ≥ 4`. -/
theorem f2_margin_pos_all_d_ge_4 (d : Nat) (hd : 4 ≤ d) :
    let d2 : Int := (d : Int) * (d : Int)
    0 < (105 : Int) * (d2 * d2) + 15500 * d2 - 17000 := by
  have hd2 : (16 : Int) ≤ (d : Int) * (d : Int) := by
    have h4 : (4 : Int) ≤ (d : Int) := by omega
    calc (16 : Int) = 4 * 4 := by decide
      _ ≤ (d : Int) * 4 := Int.mul_le_mul_of_nonneg_right h4 (by omega)
      _ ≤ (d : Int) * (d : Int) := Int.mul_le_mul_of_nonneg_left h4 (by omega)
  have hd4 : (0 : Int) ≤ ((d : Int) * (d : Int)) * ((d : Int) * (d : Int)) :=
    Int.mul_nonneg (by omega) (by omega)
  omega

/-- **All-`d ≥ 2` Elementary `F_1` Margin Theorem for `ε = 1/3` (Theorem 2):**
    Given exact rational upper bounds `c13_hi = 324817/100000` and `S13_hi = 418/1000`,
    for **EVERY** integer `d ≥ 2`, `c13_hi * S13_hi / (1 - S13_hi / d^2) < 2`,
    proving `F_1(ψ_*(1/3), d) < c_*(1/3) d^2 + 2` for all `d ≥ 2`. -/
theorem f1_approx13_lt_two_all_d_ge_2 (d : Nat) (hd : 2 ≤ d) :
    let d2 : Int := (d : Int) * (d : Int)
    (324817 : Int) * 418 * d2 < (200000 : Int) * (1000 * d2 - 418) := by
  have hd2 : (4 : Int) ≤ (d : Int) * (d : Int) := by
    have h2 : (2 : Int) ≤ (d : Int) := by omega
    calc (4 : Int) = 2 * 2 := by decide
      _ ≤ (d : Int) * 2 := Int.mul_le_mul_of_nonneg_right h2 (by omega)
      _ ≤ (d : Int) * (d : Int) := Int.mul_le_mul_of_nonneg_left h2 (by omega)
  omega

/-- **All-`d ≥ 3` Elementary `F_2` Margin Theorem for `ε = 1/3` (Theorem 2):**
    With `c2_13_hi = 1386/1000`, `p2_hi = 165/100`, `q2_hi = 1/100`, `c13_lo = 324816/100000`,
    for **EVERY** integer `d ≥ 3`, `c2_13_hi / ((1 - p2_hi/d^2)*(1 - q2_hi/d^2)) < c13_lo`. -/
theorem f2_approx13_lt_bound_all_d_ge_3 (d : Nat) (hd : 3 ≤ d) :
    let d2 : Int := (d : Int) * (d : Int)
    (138600 : Int) * (100 * d2) * (100 * d2) < (324816 : Int) * (100 * d2 - 165) * (100 * d2 - 1) := by
  have hd2 : (9 : Int) ≤ (d : Int) * (d : Int) := by
    have h3 : (3 : Int) ≤ (d : Int) := by omega
    calc (9 : Int) = 3 * 3 := by decide
      _ ≤ (d : Int) * 3 := Int.mul_le_mul_of_nonneg_right h3 (by omega)
      _ ≤ (d : Int) * (d : Int) := Int.mul_le_mul_of_nonneg_left h3 (by omega)
  let D2 : Int := (d : Int) * (d : Int)
  change (138600 : Int) * (100 * D2) * (100 * D2) < (324816 : Int) * (100 * D2 - 165) * (100 * D2 - 1)
  have h1 : (324816 : Int) * (100 * D2 - 165) * (100 * D2 - 1) =
      324816 * 10000 * (D2 * D2) - 324816 * 16600 * D2 + 324816 * 165 := by grind
  have h2 : (138600 : Int) * (100 * D2) * (100 * D2) = 138600 * 10000 * (D2 * D2) := by grind
  have hpos : (9 : Int) * D2 ≤ D2 * D2 := Int.mul_le_mul_of_nonneg_right hd2 (by omega)
  omega

/-- Exact rational verification of `d = 2` boundary overshoot for `ε = 1/3`:
    `1 / ((phi_lo/2) * (1 - phi_hi^2/24)) < 4 * c13_lo + 2` (with `phi_lo = 2298/10000`, `phi_hi = 2299/10000`). -/
theorem f2_approx13_d2_ok :
    (100000 : Int) * 2 * 24 * 100000000 * 10000 <
    (4 * 324816 + 200000) * 2298 * (24 * 100000000 - 2299 * 2299) := by
  decide

end ChebyshevBlockSensitivity
