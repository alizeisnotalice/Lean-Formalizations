module

public import Mathlib

@[expose] public section

/-!
# Sharp Exponential Concentration on the Boolean Cube

Peng, Tang and Zheng, Hexagon 2612.07288v2. This preprint has an unnumbered
main result. Its tags (PS) and (1)–(9) are retained in the declarations below.
All logarithms are natural. Cube polynomials may have complex coefficients.
-/

noncomputable section

open Filter
open scoped Topology

namespace PTZ.R274

/-- Vertices of the n-dimensional Boolean cube, with false encoding zero. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- The Walsh character indexed by S. -/
def walsh {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℂ :=
  ∏ i ∈ S, if x i = true then (-1 : ℂ) else 1

/-- Exact membership in the complex span of Walsh characters of cardinality at most d. -/
def DegreeLE {n : ℕ} (d : ℕ) (f : Cube n → ℂ) : Prop :=
  ∃ a : Finset (Fin n) → ℂ, ∀ x : Cube n,
    f x = ∑ S : Finset (Fin n), if S.card ≤ d then a S * walsh S x else 0

/-- Maximum modulus on the entire finite cube. -/
def peak {n : ℕ} (f : Cube n → ℂ) : ℝ := ⨆ x : Cube n, ‖f x‖

/-- Counting-measure L¹ norm, without normalization. -/
def mass {n : ℕ} (f : Cube n → ℂ) : ℝ := ∑ x : Cube n, ‖f x‖

/-- The set of attainable L∞ to probability-L¹ ratios for nonzero polynomials. -/
def ratios (n d : ℕ) : Set ℝ :=
  {z | ∃ f : Cube n → ℂ, f ≠ 0 ∧ DegreeLE d f ∧ z = peak f / (mass f / 2 ^ n)}

/-- The optimal normalized norm ratio N_{n,d}. -/
def optimum (n d : ℕ) : ℝ := sSup (ratios n d)

/-- The cumulative binomial coefficient D_{n,j} including both endpoints. -/
def D (n j : ℕ) : ℝ := ∑ i ∈ Finset.range (j + 1), (Nat.choose n i : ℝ)

/-- Binary entropy in natural units, with endpoint terms zero by the convention for log 0. -/
def entropy (t : ℝ) : ℝ := -t * Real.log t - (1 - t) * Real.log (1 - t)

/-- (PS), with a single error sequence o(n) for each fixed δ, uniform in the degree
and all complex inputs, and the unnormalized sum on the right. -/
theorem polyanskiy_samorodnitsky (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ error : ℕ → ℝ, Tendsto (fun n : ℕ => error n / (n : ℝ)) atTop (𝓝 0) ∧
      ∀ (n d : ℕ), (d : ℝ) ≤ δ * n → ∀ f : Cube n → ℂ, DegreeLE d f →
        peak f ≤ Real.exp (-(n : ℝ) * (Real.log 2 - entropy (δ / 2)) + error n) * mass f := by
  sorry

/-- (1), with floor and ceiling encoded by natural division for 0 ≤ d ≤ n. -/
theorem finite_estimate (n d : ℕ) (hd : d ≤ n) :
    D n (d / 2) ≤ optimum n d ∧
    optimum n d ≤ ((n : ℝ) + 2) ^ 17 * D n ((d + 1) / 2) := by
  sorry

/-- Uniform O(log(n+2)) error in the exponent, for positive n and all 0 ≤ d ≤ n. -/
theorem uniform_entropy :
    ∃ C : ℝ, 0 < C ∧ ∀ (n d : ℕ), 1 ≤ n → d ≤ n →
      |Real.log (optimum n d) - (n : ℝ) * entropy ((d : ℝ) / (2 * (n : ℝ)))| ≤
        C * Real.log ((n : ℝ) + 2) := by
  sorry

/-- The limit following (1) for every degree sequence whose relative degree tends to δ. -/
theorem entropy_limit (d : ℕ → ℕ) (hd : ∀ n, 1 ≤ n → d n ≤ n)
    (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (hlim : Tendsto (fun n : ℕ => (d n : ℝ) / (n : ℝ)) atTop (𝓝 δ)) :
    Tendsto (fun n : ℕ => Real.log (optimum n (d n)) / (n : ℝ)) atTop (𝓝 (entropy (δ / 2))) := by
  sorry

/-- The weight w_k on Hamming spheres. -/
def w (n k : ℕ) : ℝ := Nat.choose n k

/-- The additional-coordinate weight W_k used for transport. -/
def W (n k : ℕ) : ℝ := Nat.choose (n + 1) k

/-- The signed univariate L¹ objective with counting weights. -/
def cost (n : ℕ) (P : Polynomial ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), w n k * |P.eval (k : ℝ)|

/-- Root lists in increasing order, using indices 0 through d−1 for r₁ through r_d. -/
def GridRoots {d : ℕ} (n : ℕ) (r : Fin d → ℕ) : Prop :=
  StrictMono r ∧ ∀ i, 1 ≤ r i ∧ r i ≤ n

/-- Polynomial in (2), normalized at zero, including the empty product. -/
def rootPolynomial {d : ℕ} (r : Fin d → ℕ) : Polynomial ℝ :=
  ∏ i : Fin d, (1 - Polynomial.C ((r i : ℝ)⁻¹) * Polynomial.X)

/-- Value of the full product polynomial at an integer grid point. -/
def value {d : ℕ} (r : Fin d → ℕ) (k : ℕ) : ℝ :=
  (rootPolynomial r).eval (k : ℝ)

/-- Section 2 reduces the optimum to a normalized real minimizer.
Formula (2) expresses the chosen minimizer by its d distinct grid roots. -/
theorem grid_minimizer (n d : ℕ) (hd : d ≤ n) :
    ∃ r : Fin d → ℕ, GridRoots n r ∧
      (rootPolynomial r).natDegree = d ∧ value r 0 = 1 ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ n → (value r k = 0 ↔ ∃ i, r i = k)) ∧
      (∀ P : Polynomial ℝ, P.natDegree ≤ d → P.eval 0 = 1 →
        cost n (rootPolynomial r) ≤ cost n P) ∧
      optimum n d = 2 ^ n / cost n (rootPolynomial r) := by
  sorry

/-- First alternating subproduct P₁, using odd one-based root labels. -/
def oddProduct {d : ℕ} (r : Fin d → ℕ) (k : ℕ) : ℝ :=
  ∏ i : Fin d, if i.val % 2 = 0 then 1 - (k : ℝ) / r i else 1

/-- Second alternating subproduct P₂, using even one-based root labels. -/
def evenProduct {d : ℕ} (r : Fin d → ℕ) (k : ℕ) : ℝ :=
  ∏ i : Fin d, if i.val % 2 = 1 then 1 - (k : ℝ) / r i else 1

/-- The alternating factorization, including d = 0. -/
theorem split_product {n d : ℕ} (r : Fin d → ℕ) (hr : GridRoots n r) (k : ℕ) :
    value r k = oddProduct r k * evenProduct r k := by
  sorry

/-- (3), relative subproduct bound at every nonroot of the full polynomial. -/
theorem outside_ratio {n d : ℕ} (r : Fin d → ℕ) (hr : GridRoots n r) (hn : 1 ≤ n)
    (k : ℕ) (hk : k ≤ n) (hout : value r k ≠ 0) :
    |oddProduct r k / evenProduct r k| ≤ (n : ℝ) ^ 4 ∧
    oddProduct r k ^ 2 ≤ (n : ℝ) ^ 4 * |value r k| := by
  sorry

/-- (4), both weight comparisons and the exact extra-coordinate multiplier. -/
theorem weight_comparison (n k : ℕ) (hk : k ≤ n) :
    w n k ≤ W n k ∧
    W n k = ((n : ℝ) + 1) / ((n : ℝ) + 1 - k) * w n k ∧
    W n k ≤ ((n : ℝ) + 1) * w n k := by
  sorry

/-- An even-subproduct root interior to a step-two sequence in one consecutive block. -/
def Interior {d : ℕ} (n : ℕ) (r : Fin d → ℕ) (k : ℕ) : Prop :=
  3 ≤ k ∧ k + 2 ≤ n ∧
  (∀ j : ℕ, k - 2 ≤ j → j ≤ k + 2 → value r j = 0) ∧
  evenProduct r (k - 2) = 0 ∧ evenProduct r k = 0 ∧ evenProduct r (k + 2) = 0

/-- Largest odd integer at most a when a is positive, with zero at a = 0. -/
def lastOdd (a : ℕ) : ℕ := a - (a + 1) % 2

/-- (5), both lower bounds from the available odd distances to either side. -/
theorem distance_ratio {n d : ℕ} (r : Fin d → ℕ) (hr : GridRoots n r)
    (k : ℕ) (hk : Interior n r k) :
    let L : ℝ := lastOdd (k - 1)
    let R : ℝ := lastOdd (n - k)
    let h := (n : ℝ) + 1 - k
    let m := (L + 2) / L * ((R + 2) / R)
    m ≤ |oddProduct r (k - 2) * oddProduct r (k + 2)| / oddProduct r k ^ 2 ∧
    ((k : ℝ) + 1) / ((k : ℝ) - 1) * ((h + 1) / (h - 1)) ≤ m := by
  sorry

/-- The weighted alternating square W_k P₁(k)². -/
def weighted {d : ℕ} (n : ℕ) (r : Fin d → ℕ) (k : ℕ) : ℝ :=
  W n k * oddProduct r k ^ 2

/-- (6), strict step-two log convexity with the explicit lower factor. -/
theorem log_convexity {n d : ℕ} (r : Fin d → ℕ) (hr : GridRoots n r)
    (k : ℕ) (hk : Interior n r k) :
    let a := (k : ℝ)
    let h := (n : ℝ) + 1 - k
    let m := a * (a + 1) / ((a - 1) * (a + 2)) * (h * (h + 1) / ((h - 1) * (h + 2)))
    1 < m ∧ m ≤ weighted n r (k - 2) * weighted n r (k + 2) / weighted n r k ^ 2 := by
  sorry

/-- (7), the first P₂ root of a maximal run paired with a−1, or its last
P₂ root paired with b+1 when b<n. Alternation puts each such root within
one step of the corresponding end of the run. -/
theorem nearby_transfer {n d : ℕ} (r : Fin d → ℕ) (hr : GridRoots n r)
    (a b k q : ℕ) (ha : 1 ≤ a) (hb : b ≤ n) (hak : a ≤ k) (hkb : k ≤ b)
    (hrun : ∀ j : ℕ, a ≤ j → j ≤ b → value r j = 0)
    (hprev : value r (a - 1) ≠ 0) (hnext : b < n → value r (b + 1) ≠ 0)
    (hroot : evenProduct r k = 0)
    (hpair : (q = a - 1 ∧ (k = a ∨ k = a + 1)) ∨
      (b < n ∧ q = b + 1 ∧ (k = b ∨ k + 1 = b))) :
    weighted n r k ≤ ((n : ℝ) + 2) ^ 10 * weighted n r q := by
  sorry

/-- (8), comparison of the sparse odd-distance product with the full product,
including the empty-product case q = 0. -/
theorem distance_product (n q : ℕ) (hq : q < n) :
    let L := ((n - q : ℕ) : ℝ)
    let A := (Finset.range q).filter (fun j => j % 2 = 1)
    let B := Finset.Icc 1 q
    (∏ j ∈ A, (1 + L / (j : ℝ)) ^ 2) ≤
      ((q : ℝ) + 1) * (∏ j ∈ B, (1 + L / (j : ℝ))) ∧
    ((q : ℝ) + 1) * (∏ j ∈ B, (1 + L / (j : ℝ))) = ((q : ℝ) + 1) * w n q := by
  sorry

/-- Terminal-block estimate after (8) when there is no nonroot to the right.
Here q is the nonroot immediately before the final run. -/
theorem terminal_transfer {n d : ℕ} (r : Fin d → ℕ) (hr : GridRoots n r)
    (q k : ℕ) (hq : q < n) (hout : value r q ≠ 0)
    (hrun : ∀ j : ℕ, q < j → j ≤ n → value r j = 0)
    (hk : k = n ∨ k + 1 = n) (hroot : evenProduct r k = 0) :
    weighted n r k ≤ ((n : ℝ) + 2) ^ 3 * weighted n r q := by
  sorry

/-- The combined transport conclusion for every root of P₂, allowing reuse of q. -/
theorem block_transfer {n d : ℕ} (r : Fin d → ℕ) (hr : GridRoots n r)
    (k : ℕ) (hk : k ≤ n) (hroot : evenProduct r k = 0) :
    ∃ q : ℕ, q ≤ n ∧ value r q ≠ 0 ∧
      weighted n r k ≤ ((n : ℝ) + 2) ^ 10 * weighted n r q := by
  sorry

/-- (9), the entire chain of signed-to-square comparisons including the two
intermediate polynomial costs and the final exponent 17. -/
theorem signed_to_square {n d : ℕ} (r : Fin d → ℕ) (hr : GridRoots n r) :
    let I := Finset.range (n + 1)
    let J := I.filter (fun k => value r k ≠ 0)
    let a := (n : ℝ) + 2
    let b := (1 + (n : ℝ) * a ^ 10) * ∑ k ∈ J, weighted n r k
    let c := a ^ 12 * a ^ 5 * ∑ k ∈ J, w n k * |value r k|
    (∑ k ∈ I, w n k * oddProduct r k ^ 2) ≤ (∑ k ∈ I, weighted n r k) ∧
    (∑ k ∈ I, weighted n r k) ≤ b ∧ b ≤ c ∧ c = a ^ 17 * cost n (rootPolynomial r) := by
  sorry

/-- The truncated Walsh kernel of order m used to attain the lower estimate. -/
def truncated (n m : ℕ) (x : Cube n) : ℂ :=
  ∑ S : Finset (Fin n), if S.card ≤ m then walsh S x else 0

/-- Section 6. The squared Walsh kernel has degree at most 2m ≤ d.
The kernel attains its modulus bound at the all-zero vertex. -/
theorem kernel_square (n d : ℕ) (hd : d ≤ n) :
    let m := d / 2
    let f := fun x => truncated n m x ^ 2
    DegreeLE (2 * m) f ∧ 2 * m ≤ d ∧ mass f / 2 ^ n = D n m ∧
      (∀ x : Cube n, ‖truncated n m x‖ ≤ D n m) ∧
      ‖truncated n m (fun _ => false)‖ = D n m ∧
      peak f = D n m ^ 2 ∧ ‖f (fun _ => false)‖ = peak f := by
  sorry

end PTZ.R274

end
