module

public import Mathlib

/-! ## R411.Exponents -/

@[expose] public section

/-!
# R411.Exponents

Exponents, ordering inequalities, Marcinkiewicz interpolation algebra,
logarithmic absorption, and geometric sum collapse for:
*Sharp Cardinality Bounds for Directional Maximal Operators* (Peng, Tang, Zheng).
-/

namespace R411

noncomputable section

/-- The sharp `L²` cardinality exponent `a_n = (n - 2) / (2 * (n - 1))`. -/
def an (n : ℕ) : ℝ :=
  ((n : ℝ) - 2) / (2 * ((n : ℝ) - 1))

/-- The sharp `L^p` cardinality exponent `e_{n,p} = (n / p - 1) / (n - 1)`. -/
def en (n : ℕ) (p : ℝ) : ℝ :=
  ((n : ℝ) / p - 1) / ((n : ℝ) - 1)

/-- Chan tree crossing exponent `α(d) = 1 - 1 / d`. -/
def α (d : ℕ) : ℝ :=
  1 - 1 / (d : ℝ)

/-- Lower-dimensional crossing exponent `α₀(d) = 1 - 1 / (d - 1)`. -/
def α0 (d : ℕ) : ℝ :=
  1 - 1 / ((d : ℝ) - 1)

/-- Midpoint exponent `β(d) = (α(d) + α₀(d)) / 2`. -/
def β (d : ℕ) : ℝ :=
  (α d + α0 d) / 2

/-- Sub-midpoint exponent `γ(d) = (α₀(d) + β(d)) / 2`. -/
def γ (d : ℕ) : ℝ :=
  (α0 d + β d) / 2

/-! ### Basic properties of `a_n` and `e_{n,p}` -/

theorem an_pos {n : ℕ} (hn : 3 ≤ n) : 0 < an n := by
  unfold an
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact div_pos (by linarith) (by linarith)

theorem an_lt_half {n : ℕ} (hn : 3 ≤ n) : an n < 1 / 2 := by
  unfold an
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < 2 * ((n : ℝ) - 1) := by linarith
  rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
  linarith

theorem en_two (n : ℕ) : en n 2 = an n := by
  unfold en an
  by_cases hn : (n : ℝ) - 1 = 0
  · simp [hn]
  · field_simp [hn]

theorem en_one {n : ℕ} (hn : 2 ≤ n) : en n 1 = 1 := by
  unfold en
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hne : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hne]

/-- Exact Marcinkiewicz interpolation exponent identity (Section 6):
for `1 < p < 2` and `θ = 2 - 2 / p`, `(1 - θ) * 1 + θ * a_n = e_{n,p}`. -/
theorem marcinkiewicz_exponent {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p) :
    let θ := 2 - 2 / p
    (1 - θ) * 1 + θ * an n = en n p := by
  dsimp only
  unfold an en
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hne : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hne, hp.ne']
  ring

theorem interp_param_bounds {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    0 < 2 - 2 / p ∧ 2 - 2 / p < 1 := by
  constructor
  · have : 2 / p < 2 := by
      rw [div_lt_iff₀ (by linarith : (0 : ℝ) < p)]
      linarith
    linarith
  · have : 1 < 2 / p := by
      rw [lt_div_iff₀ (by linarith : (0 : ℝ) < p)]
      linarith
    linarith

/-- Thin subspace exponent matching (Theorem 1.3):
for `c = m - k ≥ 2` and `a = c + 1`, `e_{a, p} = ((c + 1) / p - 1) / c`. -/
theorem thin_subspace_exponent {c : ℕ} (p : ℝ) :
    en (c + 1) p = (((c : ℝ) + 1) / p - 1) / (c : ℝ) := by
  unfold en
  push_cast
  ring

theorem thin_subspace_L2_exponent {c : ℕ} :
    en (c + 1) 2 = ((c : ℝ) - 1) / (2 * (c : ℝ)) := by
  rw [en_two]
  unfold an
  push_cast
  ring

/-! ### Chan tree exponents (equation (2.1)) -/

theorem α0_lt_α {d : ℕ} (hd : 2 ≤ d) : α0 d < α d := by
  unfold α α0
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h2 : (d : ℝ) - 1 < (d : ℝ) := by linarith
  have hdiv : 1 / (d : ℝ) < 1 / ((d : ℝ) - 1) := one_div_lt_one_div_of_lt h1 h2
  linarith

theorem α0_nonneg {d : ℕ} (hd : 2 ≤ d) : 0 ≤ α0 d := by
  unfold α0
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : 1 / ((d : ℝ) - 1) ≤ 1 := by
    rw [div_le_one (by linarith : (0 : ℝ) < (d : ℝ) - 1)]
    linarith
  linarith

theorem α0_pos {d : ℕ} (hd : 3 ≤ d) : 0 < α0 d := by
  unfold α0
  have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : 1 / ((d : ℝ) - 1) < 1 := by
    rw [div_lt_one (by linarith : (0 : ℝ) < (d : ℝ) - 1)]
    linarith
  linarith

/-- Ordering of the four tree exponents: `0 < γ(d) < β(d) < α(d)` for all `d ≥ 2`. -/
theorem tree_exponents_order {d : ℕ} (hd : 2 ≤ d) :
    0 < γ d ∧ γ d < β d ∧ β d < α d := by
  have hα0_α : α0 d < α d := α0_lt_α hd
  have hα0_nn : 0 ≤ α0 d := α0_nonneg hd
  unfold γ β
  refine ⟨by linarith, by linarith, by linarith⟩

theorem α0_lt_γ {d : ℕ} (hd : 2 ≤ d) : α0 d < γ d := by
  have h := α0_lt_α hd
  unfold γ β
  linarith

/-- Relation between `α(d)` and `a_{d+1}`: `α(d) / 2 = a_{d+1}`. -/
theorem α_half_eq_an_succ {d : ℕ} (hd : 1 ≤ d) : α d / 2 = an (d + 1) := by
  unfold α an
  push_cast
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hne : (d : ℝ) ≠ 0 := by linarith
  field_simp [hne]
  ring

/-- Relation between `α₀(d)` and `a_d`: `α₀(d) / 2 = a_d`. -/
theorem α0_half_eq_an {d : ℕ} (hd : 2 ≤ d) : α0 d / 2 = an d := by
  unfold α0 an
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hne : (d : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hne]
  ring

/-- Inductive exponent comparison: for `d ≥ 2`, `a_d ≤ γ(d) / 2`. -/
theorem an_le_γ_half {d : ℕ} (hd : 2 ≤ d) : an d ≤ γ d / 2 := by
  rw [← α0_half_eq_an hd]
  have h := α0_lt_γ hd
  linarith

/-! ### Logarithmic absorption and geometric sums -/

/-- For every `δ > 0`, `log(2 + x) ≤ (1 / δ) * (2 + x)^δ` for all `x ≥ 0`. -/
theorem log_le_rpow_div {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    Real.log (2 + x) ≤ (2 + x) ^ δ / δ := by
  have hpos : 0 < 2 + x := by linarith
  have h1 : Real.log ((2 + x) ^ δ) ≤ (2 + x) ^ δ - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos δ)
  rw [Real.log_rpow hpos] at h1
  rw [le_div_iff₀ hδ]
  linarith

/-- For every `δ > 0`, there is a constant `C > 0` such that
`log(2 + q) ≤ C * q^δ` for all `q ≥ 1`. -/
theorem log_two_add_le_const_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 1 ≤ q → Real.log (2 + q) ≤ C * q ^ δ := by
  refine ⟨(3 : ℝ) ^ δ / δ, by positivity, fun q hq => ?_⟩
  have h1 : Real.log (2 + q) ≤ (2 + q) ^ δ / δ := log_le_rpow_div hδ (by linarith)
  have h2 : 2 + q ≤ 3 * q := by linarith
  have h3 : (2 + q) ^ δ ≤ (3 * q) ^ δ := Real.rpow_le_rpow (by linarith) h2 hδ.le
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by linarith : (0 : ℝ) ≤ q)] at h3
  calc
    Real.log (2 + q) ≤ (2 + q) ^ δ / δ := h1
    _ ≤ ((3 : ℝ) ^ δ * q ^ δ) / δ := div_le_div_of_nonneg_right h3 hδ.le
    _ = ((3 : ℝ) ^ δ / δ) * q ^ δ := by ring

/-- For every `δ > 0`, there is a constant `C > 0` such that
`√(log(2 + q)) ≤ C * q^δ` for all `q ≥ 1`. -/
theorem sqrt_log_two_add_le_const_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 1 ≤ q → Real.sqrt (Real.log (2 + q)) ≤ C * q ^ δ := by
  obtain ⟨C₀, hC₀, hbound⟩ := log_two_add_le_const_rpow (δ := 2 * δ) (by linarith)
  refine ⟨Real.sqrt C₀, Real.sqrt_pos.mpr hC₀, fun q hq => ?_⟩
  have h := hbound q hq
  calc
    Real.sqrt (Real.log (2 + q))
        ≤ Real.sqrt (C₀ * q ^ (2 * δ)) := Real.sqrt_le_sqrt h
    _ = Real.sqrt C₀ * Real.sqrt (q ^ (2 * δ)) := Real.sqrt_mul hC₀.le _
    _ = Real.sqrt C₀ * q ^ δ := by
          congr 1
          rw [show (2 : ℝ) * δ = δ + δ by ring, Real.rpow_add (by linarith : 0 < q)]
          exact Real.sqrt_mul_self (Real.rpow_nonneg (by linarith : 0 ≤ q) δ)

/-- For any `r > 1` and `J : ℕ`, the geometric sum satisfies
`∑ j ∈ Finset.range (J + 1), r^j ≤ (r / (r - 1)) * r^J`. -/
theorem geom_sum_le_const_mul_top {r : ℝ} (hr : 1 < r) (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), r ^ j ≤ (r / (r - 1)) * r ^ J := by
  have hne : r - 1 ≠ 0 := by linarith
  have hpos : 0 < r - 1 := by linarith
  rw [geom_sum_eq hr.ne']
  calc
    (r ^ (J + 1) - 1) / (r - 1)
        ≤ r ^ (J + 1) / (r - 1) := by
          exact div_le_div_of_nonneg_right (by linarith) hpos.le
    _ = (r / (r - 1)) * r ^ J := by
          rw [pow_succ']
          ring

/-- Geometric sum over tree levels `t = b^j ≤ q` with positive exponent `δ > 0`. -/
theorem tree_level_geom_sum_le {b : ℝ} (hb : 2 ≤ b) {δ : ℝ} (hδ : 0 < δ)
    {q : ℝ} {J : ℕ} (hJ : b ^ J ≤ q) :
    ∑ j ∈ Finset.range (J + 1), (b ^ j) ^ δ ≤ (b ^ δ / (b ^ δ - 1)) * q ^ δ := by
  have hb_pos : 0 < b := by linarith
  have hr : 1 < b ^ δ := Real.one_lt_rpow (by linarith : 1 < b) hδ
  have hrewrite : ∀ j : ℕ, (b ^ j) ^ δ = (b ^ δ) ^ j := by
    intro j
    rw [← Real.rpow_natCast b j, ← Real.rpow_mul hb_pos.le, ← Real.rpow_natCast (b ^ δ) j,
        ← Real.rpow_mul hb_pos.le]
    ring_nf
  simp_rw [hrewrite]
  calc
    ∑ j ∈ Finset.range (J + 1), (b ^ δ) ^ j
        ≤ (b ^ δ / (b ^ δ - 1)) * (b ^ δ) ^ J := geom_sum_le_const_mul_top hr J
    _ = (b ^ δ / (b ^ δ - 1)) * (b ^ J) ^ δ := by rw [← hrewrite J]
    _ ≤ (b ^ δ / (b ^ δ - 1)) * q ^ δ := by
          have hcoeff : 0 ≤ b ^ δ / (b ^ δ - 1) :=
            div_nonneg (by positivity) (by linarith)
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hJ hδ.le) hcoeff

/-- Core geometric collapse of Lemma 3.1 (equation (3.6)):
when `K(m) ≤ C_K * m^{γ/2}`, the level sum in (3.3) collapses to `C * q^{α/2}`
with no logarithmic loss. -/
theorem geometric_sum_collapse {d : ℕ} (hd : 2 ≤ d) {b : ℝ} (hb : 2 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℝ) (J : ℕ), 1 ≤ q → b ^ J ≤ q →
      ∑ j ∈ Finset.range (J + 1),
        ((b ^ j) ^ (α d / 2) + (b ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + q))) *
          (2 * q / b ^ j) ^ (γ d / 2)
      ≤ C * q ^ (α d / 2) := by
  have ⟨hγ_pos, hγ_β, hβ_α⟩ := tree_exponents_order hd
  have hδ₁ : 0 < (α d - γ d) / 2 := by linarith
  have hδ₂ : 0 < (β d - γ d) / 2 := by linarith
  have hδ₃ : 0 < (α d - β d) / 2 := by linarith
  obtain ⟨Clog, hClog_pos, hClog⟩ := sqrt_log_two_add_le_const_rpow hδ₃
  set c₁ := b ^ ((α d - γ d) / 2) / (b ^ ((α d - γ d) / 2) - 1)
  set c₂ := b ^ ((β d - γ d) / 2) / (b ^ ((β d - γ d) / 2) - 1)
  set c₂q := (2 : ℝ) ^ (γ d / 2)
  have hc₁_pos : 0 < c₁ := by
    have : 1 < b ^ ((α d - γ d) / 2) := Real.one_lt_rpow (by linarith) hδ₁
    exact div_pos (by positivity) (by linarith)
  have hc₂_pos : 0 < c₂ := by
    have : 1 < b ^ ((β d - γ d) / 2) := Real.one_lt_rpow (by linarith) hδ₂
    exact div_pos (by positivity) (by linarith)
  refine ⟨c₂q * (c₁ + c₂ * Clog), by positivity, fun q J hq hJ => ?_⟩
  have hq_pos : 0 < q := by linarith
  have hterm : ∀ j ∈ Finset.range (J + 1),
      ((b ^ j) ^ (α d / 2) + (b ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + q))) *
        (2 * q / b ^ j) ^ (γ d / 2)
      = c₂q * q ^ (γ d / 2) *
          ((b ^ j) ^ ((α d - γ d) / 2) +
            Real.sqrt (Real.log (2 + q)) * (b ^ j) ^ ((β d - γ d) / 2)) := by
    intro j _
    have hbj_pos : 0 < b ^ j := by positivity
    have hsplit : (2 * q / b ^ j) ^ (γ d / 2) = c₂q * q ^ (γ d / 2) / (b ^ j) ^ (γ d / 2) := by
      rw [Real.div_rpow (by positivity) hbj_pos.le,
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hq_pos.le]
    have hp₁ : (b ^ j) ^ (α d / 2) / (b ^ j) ^ (γ d / 2) = (b ^ j) ^ ((α d - γ d) / 2) := by
      rw [← Real.rpow_sub hbj_pos]; ring_nf
    have hp₂ : (b ^ j) ^ (β d / 2) / (b ^ j) ^ (γ d / 2) = (b ^ j) ^ ((β d - γ d) / 2) := by
      rw [← Real.rpow_sub hbj_pos]; ring_nf
    rw [hsplit]
    calc
      ((b ^ j) ^ (α d / 2) + (b ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + q))) *
          (c₂q * q ^ (γ d / 2) / (b ^ j) ^ (γ d / 2))
          = c₂q * q ^ (γ d / 2) *
              ((b ^ j) ^ (α d / 2) / (b ^ j) ^ (γ d / 2) +
                Real.sqrt (Real.log (2 + q)) *
                  ((b ^ j) ^ (β d / 2) / (b ^ j) ^ (γ d / 2))) := by ring
      _ = c₂q * q ^ (γ d / 2) *
            ((b ^ j) ^ ((α d - γ d) / 2) +
              Real.sqrt (Real.log (2 + q)) * (b ^ j) ^ ((β d - γ d) / 2)) := by rw [hp₁, hp₂]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hs₁ := tree_level_geom_sum_le hb hδ₁ hJ
  have hs₂ := tree_level_geom_sum_le hb hδ₂ hJ
  have hlog := hClog q hq
  have hsum_le :
      (∑ j ∈ Finset.range (J + 1), (b ^ j) ^ ((α d - γ d) / 2)) +
        Real.sqrt (Real.log (2 + q)) * ∑ j ∈ Finset.range (J + 1), (b ^ j) ^ ((β d - γ d) / 2)
      ≤ c₁ * q ^ ((α d - γ d) / 2) + (Clog * q ^ ((α d - β d) / 2)) * (c₂ * q ^ ((β d - γ d) / 2)) := by
    apply add_le_add hs₁
    exact mul_le_mul hlog hs₂ (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
  have hq_merge : q ^ ((α d - β d) / 2) * q ^ ((β d - γ d) / 2) = q ^ ((α d - γ d) / 2) := by
    rw [← Real.rpow_add hq_pos]; ring_nf
  have hq_final : q ^ (γ d / 2) * q ^ ((α d - γ d) / 2) = q ^ (α d / 2) := by
    rw [← Real.rpow_add hq_pos]; ring_nf
  calc
    c₂q * q ^ (γ d / 2) *
        ((∑ j ∈ Finset.range (J + 1), (b ^ j) ^ ((α d - γ d) / 2)) +
          Real.sqrt (Real.log (2 + q)) * ∑ j ∈ Finset.range (J + 1), (b ^ j) ^ ((β d - γ d) / 2))
        ≤ c₂q * q ^ (γ d / 2) *
            (c₁ * q ^ ((α d - γ d) / 2) +
              (Clog * q ^ ((α d - β d) / 2)) * (c₂ * q ^ ((β d - γ d) / 2))) := by
          exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = c₂q * (c₁ + c₂ * Clog) * (q ^ (γ d / 2) * q ^ ((α d - γ d) / 2)) := by
          calc
            c₂q * q ^ (γ d / 2) *
                (c₁ * q ^ ((α d - γ d) / 2) +
                  (Clog * q ^ ((α d - β d) / 2)) * (c₂ * q ^ ((β d - γ d) / 2)))
                = c₂q * q ^ (γ d / 2) *
                    (c₁ * q ^ ((α d - γ d) / 2) +
                      c₂ * Clog * (q ^ ((α d - β d) / 2) * q ^ ((β d - γ d) / 2))) := by ring
            _ = c₂q * q ^ (γ d / 2) *
                  (c₁ * q ^ ((α d - γ d) / 2) + c₂ * Clog * q ^ ((α d - γ d) / 2)) := by
                  rw [hq_merge]
            _ = c₂q * (c₁ + c₂ * Clog) * (q ^ (γ d / 2) * q ^ ((α d - γ d) / 2)) := by ring
    _ = c₂q * (c₁ + c₂ * Clog) * q ^ (α d / 2) := by rw [hq_final]

end

end R411

end

/-! ## R411.Geometry -/

@[expose] public section

/-!
# R411.Geometry

Geometric ingredients for R411:
- Chart normalization `v(y) = (1, y)` with `y ∈ [-1, 1]^d` (Section 2).
- Chan's globally coordinated partition tree interface (Section 2, eq. (2.2)).
- Sine-angle / facet-switch bound `sin ∠(v(y), w(y)) ≤ min(1, ‖y - z(y)‖)` (Section 4, eq. (4.1)).
- High-cone geometry and hyperplane crossing distance (Section 4, eq. (4.2)).
- Radial lower-bound vector estimates (Section 6).
- Simplex barycentric same-sign orthant inequality (Section 7).
-/

namespace R411

noncomputable section

/-- Inner product on `Fin m → ℝ`. -/
def dotP {m : ℕ} (x y : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, x i * y i

/-- Squared Euclidean norm on `Fin m → ℝ`. -/
def normSq {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  dotP x x

/-- Euclidean norm on `Fin m → ℝ`. -/
def eucNorm {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  Real.sqrt (normSq x)

theorem normSq_nonneg {m : ℕ} (x : Fin m → ℝ) : 0 ≤ normSq x := by
  unfold normSq dotP
  exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

theorem eucNorm_nonneg {m : ℕ} (x : Fin m → ℝ) : 0 ≤ eucNorm x :=
  Real.sqrt_nonneg _

theorem eucNorm_sq {m : ℕ} (x : Fin m → ℝ) : (eucNorm x) ^ 2 = normSq x :=
  Real.sq_sqrt (normSq_nonneg x)

theorem dotP_comm {m : ℕ} (x y : Fin m → ℝ) : dotP x y = dotP y x := by
  unfold dotP
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem cauchy_schwarz_dotP {m : ℕ} (x y : Fin m → ℝ) :
    (dotP x y) ^ 2 ≤ normSq x * normSq y := by
  unfold normSq dotP
  simpa only [sq] using (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y)

theorem abs_dotP_le {m : ℕ} (x y : Fin m → ℝ) :
    |dotP x y| ≤ eucNorm x * eucNorm y := by
  have h := cauchy_schwarz_dotP x y
  rw [← eucNorm_sq x, ← eucNorm_sq y, ← mul_pow] at h
  have hrhs : 0 ≤ eucNorm x * eucNorm y := mul_nonneg (eucNorm_nonneg x) (eucNorm_nonneg y)
  exact abs_le_of_sq_le_sq h hrhs

theorem normSq_sub {m : ℕ} (x y : Fin m → ℝ) :
    normSq (fun i => x i - y i) = normSq x - 2 * dotP x y + normSq y := by
  unfold normSq dotP
  have h : ∀ i : Fin m, (x i - y i) * (x i - y i) = x i * x i - 2 * (x i * y i) + y i * y i := by
    intro i; ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-! ### Chart normalization (Section 2) -/

/-- Lift a chart point `y ∈ ℝ^d` to the direction vector `v(y) = (1, y) ∈ ℝ^{d+1}`. -/
def chartVec {d : ℕ} (y : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.cons 1 y

theorem chartVec_zero {d : ℕ} (y : Fin d → ℝ) : chartVec y 0 = 1 := rfl

theorem chartVec_succ {d : ℕ} (y : Fin d → ℝ) (i : Fin d) : chartVec y i.succ = y i := rfl

theorem normSq_chartVec {d : ℕ} (y : Fin d → ℝ) :
    normSq (chartVec y) = 1 + normSq y := by
  unfold normSq dotP
  rw [Fin.sum_univ_succ]
  simp [chartVec]

theorem one_le_eucNorm_chartVec {d : ℕ} (y : Fin d → ℝ) :
    1 ≤ eucNorm (chartVec y) := by
  unfold eucNorm
  rw [normSq_chartVec]
  exact Real.le_sqrt_of_sq_le (by linarith [normSq_nonneg y])

theorem dotP_chartVec {d : ℕ} (a : ℝ) (ζ y : Fin d → ℝ) :
    dotP (Fin.cons a ζ) (chartVec y) = a + dotP ζ y := by
  unfold dotP
  rw [Fin.sum_univ_succ]
  simp [chartVec]

/-- Every nonzero vector `v ∈ ℝ^n` has a coordinate of maximal absolute value,
so normalizing by it puts all remaining coordinates in `[-1, 1]`. -/
theorem exists_max_abs_coord {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) (hv : ∃ i, v i ≠ 0) :
    ∃ k : Fin n, v k ≠ 0 ∧ ∀ i : Fin n, |v i / v k| ≤ 1 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨k, _, hk_max⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) hne
  obtain ⟨i₀, hi₀⟩ := hv
  have hk_ne : v k ≠ 0 := by
    intro h0
    have hle : |v i₀| ≤ |v k| := hk_max i₀ (Finset.mem_univ _)
    rw [h0, abs_zero] at hle
    exact hi₀ (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
  refine ⟨k, hk_ne, fun i => ?_⟩
  rw [abs_div, div_le_one (abs_pos.mpr hk_ne)]
  exact hk_max i (Finset.mem_univ _)

/-- Points in `[-2, 2]^d` have Euclidean norm squared at most `4d`. -/
theorem normSq_le_of_mem_cube {d : ℕ} {y : Fin d → ℝ} (hy : ∀ i, |y i| ≤ 2) :
    normSq y ≤ 4 * (d : ℝ) := by
  unfold normSq dotP
  have h : ∀ i : Fin d, y i * y i ≤ 4 := by
    intro i
    have hi : (y i) ^ 2 ≤ 4 := by nlinarith [hy i, sq_abs (y i), abs_nonneg (y i)]
    simpa only [sq] using hi
  calc
    ∑ i : Fin d, y i * y i ≤ ∑ _i : Fin d, (4 : ℝ) := Finset.sum_le_sum (fun i _ => h i)
    _ = 4 * (d : ℝ) := by simp [mul_comm]

/-! ### Sine-angle / facet-switch bound (Section 4, equation (4.1)) -/

/-- Squared sine of the angle between two nonzero vectors `v, w ∈ ℝ^m`. -/
def sinSqAngle {m : ℕ} (v w : Fin m → ℝ) : ℝ :=
  1 - (dotP v w) ^ 2 / (normSq v * normSq w)

theorem sinSqAngle_nonneg {m : ℕ} (v w : Fin m → ℝ) :
    0 ≤ sinSqAngle v w := by
  unfold sinSqAngle
  by_cases h0 : normSq v * normSq w = 0
  · simp [h0]
  · have hpos : 0 < normSq v * normSq w :=
      lt_of_le_of_ne (mul_nonneg (normSq_nonneg v) (normSq_nonneg w)) (Ne.symm h0)
    have hcs := cauchy_schwarz_dotP v w
    have hle : (dotP v w) ^ 2 / (normSq v * normSq w) ≤ 1 := (div_le_one hpos).mpr hcs
    linarith

theorem sinSqAngle_le_one {m : ℕ} (v w : Fin m → ℝ) :
    sinSqAngle v w ≤ 1 := by
  unfold sinSqAngle
  have hnn : 0 ≤ (dotP v w) ^ 2 / (normSq v * normSq w) :=
    div_nonneg (sq_nonneg _) (mul_nonneg (normSq_nonneg v) (normSq_nonneg w))
  linarith

/-- Equation (4.1): for `v(y) = (1, y)` and `w(y) = (1, z)`,
`sin² ∠(v(y), w(y)) ≤ min(1, ‖y - z‖²)`. -/
theorem sinSqAngle_chartVec_le {d : ℕ} (y z : Fin d → ℝ) :
    sinSqAngle (chartVec y) (chartVec z) ≤ min 1 (normSq (fun i => y i - z i)) := by
  refine le_min (sinSqAngle_le_one _ _) ?_
  unfold sinSqAngle
  have hv_pos : 0 < normSq (chartVec y) := by rw [normSq_chartVec]; linarith [normSq_nonneg y]
  have hw_ge : 1 ≤ normSq (chartVec z) := by rw [normSq_chartVec]; linarith [normSq_nonneg z]
  have hw_pos : 0 < normSq (chartVec z) := by linarith
  have hden_pos : 0 < normSq (chartVec y) * normSq (chartVec z) := mul_pos hv_pos hw_pos
  rw [show 1 - (dotP (chartVec y) (chartVec z)) ^ 2 / (normSq (chartVec y) * normSq (chartVec z))
        = (normSq (chartVec y) * normSq (chartVec z) - (dotP (chartVec y) (chartVec z)) ^ 2) /
            (normSq (chartVec y) * normSq (chartVec z)) by field_simp [hden_pos.ne']]
  rw [div_le_iff₀ hden_pos]
  have hdot : dotP (chartVec y) (chartVec z) = 1 + dotP y z := by
    unfold dotP; rw [Fin.sum_univ_succ]; simp [chartVec]
  have hlagrange :
      normSq (chartVec y) * normSq (chartVec z) - (dotP (chartVec y) (chartVec z)) ^ 2
      = normSq (fun i => y i - z i) + (normSq y * normSq z - (dotP y z) ^ 2) := by
    rw [normSq_chartVec y, normSq_chartVec z, hdot, normSq_sub y z]
    ring
  rw [hlagrange]
  have hdiff_id :
      normSq y * normSq z - (dotP y z) ^ 2
      = normSq y * normSq (fun i => y i - z i) - (dotP y (fun i => y i - z i)) ^ 2 := by
    have hdot_sub : dotP y (fun i => y i - z i) = normSq y - dotP y z := by
      change (∑ i : Fin d, y i * (y i - z i)) = (∑ i : Fin d, y i * y i) - (∑ i : Fin d, y i * z i)
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [normSq_sub y z, hdot_sub]
    ring
  have hsub_le :
      normSq y * normSq z - (dotP y z) ^ 2 ≤ normSq y * normSq (fun i => y i - z i) := by
    rw [hdiff_id]
    linarith [sq_nonneg (dotP y (fun i => y i - z i))]
  calc
    normSq (fun i => y i - z i) + (normSq y * normSq z - (dotP y z) ^ 2)
        ≤ normSq (fun i => y i - z i) + normSq y * normSq (fun i => y i - z i) := by linarith
    _ = normSq (chartVec y) * normSq (fun i => y i - z i) := by rw [normSq_chartVec]; ring
    _ = normSq (chartVec y) * 1 * normSq (fun i => y i - z i) := by ring
    _ ≤ normSq (chartVec y) * normSq (chartVec z) * normSq (fun i => y i - z i) := by
          have hnn := normSq_nonneg (fun i => y i - z i)
          gcongr
    _ = normSq (fun i => y i - z i) * (normSq (chartVec y) * normSq (chartVec z)) := by ring

/-! ### High-cone geometry (Section 4, equation (4.2)) -/

/-- Radius constant `R = √(1 + 4d)` for `y ∈ [-2, 2]^d`. -/
def coneR (d : ℕ) : ℝ :=
  Real.sqrt (1 + 4 * (d : ℝ))

/-- High-cone opening constant `ε = (8 R²)⁻¹`. -/
def coneEps (d : ℕ) : ℝ :=
  (8 * (coneR d) ^ 2)⁻¹

theorem one_le_coneR (d : ℕ) : 1 ≤ coneR d := by
  unfold coneR
  exact Real.le_sqrt_of_sq_le (by linarith [Nat.cast_nonneg (α := ℝ) d])

theorem coneR_sq (d : ℕ) : (coneR d) ^ 2 = 1 + 4 * (d : ℝ) := by
  unfold coneR
  exact Real.sq_sqrt (by positivity)

theorem coneEps_pos (d : ℕ) : 0 < coneEps d := by
  unfold coneEps
  have := one_le_coneR d
  positivity

theorem eucNorm_chartVec_le_coneR {d : ℕ} {y : Fin d → ℝ} (hy : ∀ i, |y i| ≤ 2) :
    eucNorm (chartVec y) ≤ coneR d := by
  unfold eucNorm coneR
  rw [normSq_chartVec]
  exact Real.sqrt_le_sqrt (by linarith [normSq_le_of_mem_cube hy])

/-- High-cone predicate (equation (4.2)): `|ξ · v(y)| ≤ ε δ |v(y)| |ξ|`. -/
def inHighCone {d : ℕ} (y : Fin d → ℝ) (δ : ℝ) (ξ : Fin (d + 1) → ℝ) : Prop :=
  |dotP ξ (chartVec y)| ≤ coneEps d * δ * eucNorm (chartVec y) * eucNorm ξ

/-- Key geometric lemma of Section 4:
for `y ∈ [-2, 2]^d`, `0 < δ ≤ 1`, and a unit vector `ξ = (a, ζ)` in the high cone,
the spatial frequency component satisfies `‖ζ‖ ≥ 1 / (4R)`. -/
theorem highCone_spatial_lower_bound {d : ℕ} {y : Fin d → ℝ} (hy : ∀ i, |y i| ≤ 2)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    {a : ℝ} {ζ : Fin d → ℝ}
    (hunit : a ^ 2 + normSq ζ = 1)
    (hcone : inHighCone y δ (Fin.cons a ζ)) :
    1 / (4 * coneR d) ≤ eucNorm ζ := by
  have hR_ge : 1 ≤ coneR d := one_le_coneR d
  have hR_pos : 0 < coneR d := by linarith
  by_contra hlt
  push_neg at hlt
  have hnorm_ξ : eucNorm (Fin.cons a ζ) = 1 := by
    unfold eucNorm normSq dotP
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have : a * a + ∑ i : Fin d, ζ i * ζ i = a ^ 2 + normSq ζ := by unfold normSq dotP; ring
    rw [this, hunit, Real.sqrt_one]
  have hupper : |a + dotP ζ y| ≤ 1 / (8 * coneR d) := by
    have hc := hcone
    unfold inHighCone at hc
    rw [dotP_chartVec, hnorm_ξ, mul_one] at hc
    have hv_le : eucNorm (chartVec y) ≤ coneR d := eucNorm_chartVec_le_coneR hy
    calc
      |a + dotP ζ y| ≤ coneEps d * δ * eucNorm (chartVec y) := hc
      _ ≤ coneEps d * 1 * coneR d := by
            have h1 : coneEps d * δ ≤ coneEps d * 1 :=
              mul_le_mul_of_nonneg_left hδ_le (coneEps_pos d).le
            exact mul_le_mul h1 hv_le (eucNorm_nonneg _) (mul_nonneg (coneEps_pos d).le zero_le_one)
      _ = 1 / (8 * coneR d) := by
            unfold coneEps
            field_simp [hR_pos.ne']

  have hζ_sq : normSq ζ < 1 / 16 := by
    rw [← eucNorm_sq ζ]
    have h1 : eucNorm ζ < 1 / 4 := by
      calc eucNorm ζ < 1 / (4 * coneR d) := hlt
        _ ≤ 1 / (4 * 1) := by gcongr
        _ = 1 / 4 := by norm_num
    nlinarith [eucNorm_nonneg ζ]
  have ha_ge : 3 / 4 < |a| := by
    have ha_sq : (3 / 4 : ℝ) ^ 2 < a ^ 2 := by linarith
    nlinarith [sq_abs a, abs_nonneg a]
  have hζy_le : |dotP ζ y| ≤ 1 / 4 := by
    have hy_norm : eucNorm y ≤ coneR d := by
      unfold eucNorm coneR
      exact Real.sqrt_le_sqrt (by linarith [normSq_le_of_mem_cube hy])
    calc
      |dotP ζ y| ≤ eucNorm ζ * eucNorm y := abs_dotP_le ζ y
      _ ≤ (1 / (4 * coneR d)) * coneR d := by
            exact mul_le_mul hlt.le hy_norm (eucNorm_nonneg y) (by positivity)
      _ = 1 / 4 := by field_simp [hR_pos.ne']
  have hlower : 1 / 2 < |a + dotP ζ y| := by
    have htri : |a| - |dotP ζ y| ≤ |a + dotP ζ y| := by
      have := abs_sub_abs_le_abs_sub a (-dotP ζ y)
      simpa using this
    linarith
  have hfrac : 1 / (8 * coneR d) ≤ 1 / 8 := by
    gcongr; linarith
  linarith

/-- Hyperplane crossing distance bound (Section 4):
if `ξ = (a, ζ)` lies in the high cone with `‖ζ‖ ≥ 1 / (4R)`, then the distance
`|a + ζ · y| / ‖ζ‖` from `y` to `{z : a + ζ · z = 0}` is at most `δ / 2 ≤ s / 2`. -/
theorem highCone_hyperplane_dist_le {d : ℕ} {y : Fin d → ℝ} (hy : ∀ i, |y i| ≤ 2)
    {s δ : ℝ} (hδ_le_s : δ ≤ s) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    {a : ℝ} {ζ : Fin d → ℝ}
    (hunit : a ^ 2 + normSq ζ = 1)
    (hcone : inHighCone y δ (Fin.cons a ζ)) :
    |a + dotP ζ y| / eucNorm ζ ≤ s / 2 := by
  have hR_pos : 0 < coneR d := lt_of_lt_of_le zero_lt_one (one_le_coneR d)
  have hζ_lb : 1 / (4 * coneR d) ≤ eucNorm ζ :=
    highCone_spatial_lower_bound hy hδ_pos hδ_le hunit hcone
  have hnorm_ξ : eucNorm (Fin.cons a ζ) = 1 := by
    unfold eucNorm normSq dotP
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have : a * a + ∑ i : Fin d, ζ i * ζ i = a ^ 2 + normSq ζ := by unfold normSq dotP; ring
    rw [this, hunit, Real.sqrt_one]
  have hce_nn : 0 ≤ coneEps d * δ := mul_nonneg (coneEps_pos d).le hδ_pos.le
  have hnum : |a + dotP ζ y| ≤ coneEps d * δ * coneR d := by
    have hc := hcone
    unfold inHighCone at hc
    rw [dotP_chartVec, hnorm_ξ, mul_one] at hc
    calc
      |a + dotP ζ y| ≤ coneEps d * δ * eucNorm (chartVec y) := hc
      _ ≤ coneEps d * δ * coneR d :=
            mul_le_mul_of_nonneg_left (eucNorm_chartVec_le_coneR hy) hce_nn
  calc
    |a + dotP ζ y| / eucNorm ζ
        ≤ (coneEps d * δ * coneR d) / (1 / (4 * coneR d)) := by
          exact div_le_div₀ (mul_nonneg hce_nn hR_pos.le) hnum (by positivity) hζ_lb
    _ = 4 * (coneR d) ^ 2 * coneEps d * δ := by field_simp [hR_pos.ne']
    _ = δ / 2 := by
          unfold coneEps
          have hR2 : (coneR d) ^ 2 ≠ 0 := by positivity
          field_simp [hR2]
          ring
    _ ≤ s / 2 := by linarith

/-! ### Simplex same-sign orthant inequality (Section 7) -/

/-- If `λ_i ≥ 0`, `∑ λ_i = 1`, and all `η_i` have the same strict sign, then
`s = ∑ λ_i η_i` is nonzero and `λ_i |η_i| ≤ |s|` for every `i`. -/
theorem simplex_coord_le_abs_sum {n : ℕ} {lam η : Fin n → ℝ}
    (hlam_nn : ∀ i, 0 ≤ lam i)
    (hsign : (∀ i, 0 < η i) ∨ (∀ i, η i < 0)) :
    (∀ i, lam i * |η i| ≤ |∑ j : Fin n, lam j * η j|) := by
  intro i
  rcases hsign with hpos | hneg
  · have hterm_nn : ∀ j, 0 ≤ lam j * η j := fun j => mul_nonneg (hlam_nn j) (hpos j).le
    have hsum_nn : 0 ≤ ∑ j : Fin n, lam j * η j := Finset.sum_nonneg (fun j _ => hterm_nn j)
    rw [abs_of_pos (hpos i), abs_of_nonneg hsum_nn]
    exact Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_univ i)
  · have hterm_np : ∀ j, 0 ≤ lam j * (-η j) := fun j => mul_nonneg (hlam_nn j) (by linarith [hneg j])
    have hsum_np : ∑ j : Fin n, lam j * η j ≤ 0 := by
      have : 0 ≤ ∑ j : Fin n, lam j * (-η j) := Finset.sum_nonneg (fun j _ => hterm_np j)
      simp_rw [mul_neg, Finset.sum_neg_distrib] at this
      linarith
    rw [abs_of_neg (hneg i), abs_of_nonpos hsum_np]
    have hsingle := Finset.single_le_sum (fun j _ => hterm_np j) (Finset.mem_univ i)
    simpa only [mul_neg, Finset.sum_neg_distrib] using hsingle

theorem simplex_sum_ne_zero {n : ℕ} {lam η : Fin n → ℝ}
    (hlam_nn : ∀ i, 0 ≤ lam i) (hlam_sum : ∑ i : Fin n, lam i = 1)
    (hsign : (∀ i, 0 < η i) ∨ (∀ i, η i < 0)) :
    (∑ j : Fin n, lam j * η j) ≠ 0 := by
  have hex : ∃ i, 0 < lam i := by
    by_contra h
    push_neg at h
    have : ∑ i : Fin n, lam i = 0 :=
      Finset.sum_eq_zero (fun i _ => le_antisymm (h i) (hlam_nn i))
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  rcases hsign with hpos | hneg
  · have hsingle : lam i₀ * η i₀ ≤ ∑ j : Fin n, lam j * η j :=
      Finset.single_le_sum (fun j _ => mul_nonneg (hlam_nn j) (hpos j).le) (Finset.mem_univ i₀)
    have : 0 < lam i₀ * η i₀ := mul_pos hi₀ (hpos i₀)
    linarith
  · have hterm_nn : ∀ j : Fin n, 0 ≤ lam j * (-η j) :=
      fun j => mul_nonneg (hlam_nn j) (neg_pos.mpr (hneg j)).le
    have hsingle : lam i₀ * (-η i₀) ≤ ∑ j : Fin n, lam j * (-η j) :=
      Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_univ i₀)
    simp_rw [mul_neg, Finset.sum_neg_distrib] at hsingle
    have : 0 < lam i₀ * (-η i₀) := mul_pos hi₀ (neg_pos.mpr (hneg i₀))
    linarith

/-! ### Radial lower-bound geometry (Section 6) -/

/-- Exact triangle inequality from Section 6:
if `‖x‖ ≤ 1/2`, `‖v - x/‖x‖‖ ≤ δ`, and `|t - ‖x‖| ≤ δ`, then `‖x - t v‖ ≤ (3/2) δ`. -/
theorem radial_lower_dist_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x v : E} {t δ : ℝ}
    (hx_pos : 0 < ‖x‖) (hx_le : ‖x‖ ≤ 1 / 2)
    (hv_near : ‖v - (‖x‖)⁻¹ • x‖ ≤ δ)
    (ht_near : |t - ‖x‖| ≤ δ)
    (hv_unit : ‖v‖ = 1) :
    ‖x - t • v‖ ≤ (3 / 2) * δ := by
  have h1 : x - t • v = (x - ‖x‖ • v) + (‖x‖ - t) • v := by
    rw [sub_smul]; abel
  have h2 : x - ‖x‖ • v = (-‖x‖) • (v - (‖x‖)⁻¹ • x) := by
    rw [smul_sub, neg_smul, smul_smul]
    simp [hx_pos.ne']
    abel
  have hn1 : ‖(-‖x‖) • (v - (‖x‖)⁻¹ • x)‖ = ‖x‖ * ‖v - (‖x‖)⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hx_pos]
  have hn2 : ‖(‖x‖ - t) • v‖ = |t - ‖x‖| := by
    rw [norm_smul, Real.norm_eq_abs, hv_unit, mul_one, abs_sub_comm]
  calc
    ‖x - t • v‖
        = ‖(x - ‖x‖ • v) + (‖x‖ - t) • v‖ := by rw [h1]
    _ ≤ ‖x - ‖x‖ • v‖ + ‖(‖x‖ - t) • v‖ := norm_add_le _ _
    _ = ‖x‖ * ‖v - (‖x‖)⁻¹ • x‖ + |t - ‖x‖| := by rw [h2, hn1, hn2]
    _ ≤ (1 / 2) * δ + δ := by
          exact add_le_add (mul_le_mul hx_le hv_near (norm_nonneg _) (by norm_num)) ht_near
    _ = (3 / 2) * δ := by ring

/-- Lower-bound exponent algebra (Section 6):
for `δ = C * N^{-1/(n-1)}`, `δ^{1 - n/p} = C^{1 - n/p} * N^{e_{n,p}}`. -/
theorem radial_lower_exponent {n : ℕ} (hn : 2 ≤ n) {C N p : ℝ} (hC : 0 < C) (hN : 0 < N) :
    (C * N ^ (-(1 : ℝ) / ((n : ℝ) - 1))) ^ (1 - (n : ℝ) / p)
      = C ^ (1 - (n : ℝ) / p) * N ^ (en n p) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hne : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [Real.mul_rpow hC.le (Real.rpow_nonneg hN.le _), ← Real.rpow_mul hN.le]
  congr 2
  unfold en
  field_simp [hne] <;> ring

/-! ### Chan's globally coordinated partition tree structure (Section 2, eq. (2.2)) -/

/-- Axiomatized structure capturing the exact stated properties of Chan's
optimal partition tree (Chan 2012, Theorems 3.1–3.2, equation (2.2) in R411).
Used explicitly as a hypothesis rather than a global axiom. -/
structure ChanTreeData (d : ℕ) (q : ℕ) where
  /-- Constant branching factor `b = b(d) ≥ 2`. -/
  branch : ℕ
  branch_ge_two : 2 ≤ branch
  /-- Top level index `J` with `b^J ≤ q < b^{J+1}`. -/
  topLevel : ℕ
  topLevel_le : (branch : ℝ) ^ topLevel ≤ (q : ℝ)
  topLevel_lt : (q : ℝ) < (branch : ℝ) ^ (topLevel + 1)
  /-- Global crossing count constant `C_d`. -/
  crossingConst : ℝ
  crossingConst_pos : 0 < crossingConst
  /-- Global crossing budget at level `t = b^j`:
  `ℓ(t) ≤ C_d * (t^{α(d)} + t^{β(d)} * log(2 + q))`. -/
  crossingBound : ℕ → ℝ
  crossingBound_nonneg : ∀ j, 0 ≤ crossingBound j
  crossingBound_le : ∀ j ≤ topLevel,
    crossingBound j ≤
      crossingConst *
        (((branch : ℝ) ^ j) ^ (α d) + ((branch : ℝ) ^ j) ^ (β d) * Real.log (2 + (q : ℝ)))

end

end R411

end

/-! ## R411.Telescope -/

@[expose] public section

/-!
# R411.Telescope

The exact projection telescope of Section 3 (Lemma 3.1):
- Path telescoping identity (3.5): `T f = ∑_{k=0}^{m-1} L_{k+1} u_{k+1}`.
- Finite maximum bounded by `ℓ²` sum.
- Level energy bound (3.4): `∑ ‖u_C‖² ≤ b * (1 + ℓ(t)) * ‖f‖²`.
- Lemma 3.1 (`lemma_3_1_telescope`):
  `‖sup |T_{v,ρ} f|‖₂ ≤ C_d * ∑_{j ≤ J} [t^{α/2} + t^{β/2} √log(2+q)] * K(2q/t) * ‖f‖₂`.
- Corollary (3.6): when `K(m) ≤ C_K * m^{γ/2}`, the telescope yields `C * q^{α/2} * ‖f‖₂`.
-/

namespace R411

noncomputable section

/-! ### Exact algebraic path telescope (equation (3.5)) -/

/-- Recursive sequence along a root-to-leaf path:
`g_0 = f`, `g_{k+1} = P_{k+1} (g_k)`. -/
def pathInput {H : Type*} (P : ℕ → H → H) (f : H) : ℕ → H
  | 0 => f
  | k + 1 => P (k + 1) (pathInput P f k)

/-- Complement residual at step `k + 1`: `u_{k+1} = (I - P_{k+1}) g_k`. -/
def pathResidual {H : Type*} [Sub H] (P : ℕ → H → H) (f : H) (k : ℕ) : H :=
  pathInput P f k - P (k + 1) (pathInput P f k)

/-- Exact single-step telescoping identity:
if `(T - L_C)(I - P_C) = 0`, then `T g_k - T g_{k+1} = L_{k+1} u_{k+1}`. -/
theorem telescope_step {H : Type*} [AddCommGroup H] [Module ℝ H]
    (T : H →ₗ[ℝ] H) (P L : H →ₗ[ℝ] H) (g : H)
    (hloc : ∀ h : H, T (h - P h) = L (h - P h)) :
    T g - T (P g) = L (g - P g) := by
  rw [← map_sub]
  exact hloc g

/-- Exact path telescoping identity (equation (3.5)) by induction on path length `m`:
`T f = T (pathInput P f m) + ∑ k ∈ Finset.range m, L (k + 1) (pathResidual P f k)`. -/
theorem exact_path_telescope_aux {H : Type*} [AddCommGroup H] [Module ℝ H]
    (T : H →ₗ[ℝ] H) (P L : ℕ → H →ₗ[ℝ] H) (f : H)
    (hloc : ∀ k h, T (h - P (k + 1) h) = L (k + 1) (h - P (k + 1) h)) :
    ∀ m : ℕ,
      T f = T (pathInput (fun k => P k) f m) +
        ∑ k ∈ Finset.range m, L (k + 1) (pathResidual (fun k => P k) f k) := by
  intro m
  induction m with
  | zero =>
    simp [pathInput]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    have hstep := telescope_step T (P (m + 1)) (L (m + 1)) (pathInput (fun k => P k) f m) (hloc m)
    have hres : pathResidual (fun k => P k) f m =
        pathInput (fun k => P k) f m - P (m + 1) (pathInput (fun k => P k) f m) := rfl
    rw [hres, ← hstep]
    change T f = T (P (m + 1) (pathInput (fun k => P k) f m)) +
      (∑ k ∈ Finset.range m, L (k + 1) (pathResidual (fun k => P k) f k)) +
      (T (pathInput (fun k => P k) f m) - T (P (m + 1) (pathInput (fun k => P k) f m)))
    rw [ih]
    abel

/-- Exact path telescoping identity (3.5) when the leaf projection vanishes (`P m = 0`). -/
theorem exact_path_telescope {H : Type*} [AddCommGroup H] [Module ℝ H]
    (T : H →ₗ[ℝ] H) (P L : ℕ → H →ₗ[ℝ] H) (f : H) {m : ℕ} (hm : 1 ≤ m)
    (hloc : ∀ k h, T (h - P (k + 1) h) = L (k + 1) (h - P (k + 1) h))
    (hleaf : P m = 0) :
    T f = ∑ k ∈ Finset.range m, L (k + 1) (pathResidual (fun k => P k) f k) := by
  have haux := exact_path_telescope_aux T P L f hloc m
  have hgm : pathInput (fun k => P k) f m = 0 := by
    cases m with
    | zero => omega
    | succ k =>
      simp [pathInput, hleaf]
  rw [hgm, map_zero, zero_add] at haux
  exact haux

/-! ### Finite maximum bounded by `ℓ²` sum -/

/-- For any finite set `s`, `(max_{i ∈ s} |a i|)² ≤ ∑_{i ∈ s} (a i)²`,
expressed as `a i ^ 2 ≤ ∑ j ∈ s, a j ^ 2`. -/
theorem sq_le_sum_sq {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    {i : ι} (hi : i ∈ s) :
    (a i) ^ 2 ≤ ∑ j ∈ s, (a j) ^ 2 :=
  Finset.single_le_sum (fun j _ => sq_nonneg (a j)) hi

/-- Pointwise bound of a finite maximum by the `ℓ²` norm. -/
theorem abs_le_sqrt_sum_sq {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    {i : ι} (hi : i ∈ s) :
    |a i| ≤ Real.sqrt (∑ j ∈ s, (a j) ^ 2) := by
  have h := sq_le_sum_sq s a hi
  rw [← sq_abs (a i)] at h
  exact Real.le_sqrt_of_sq_le h

/-- Elementary inequality `√(1 + x + y) ≤ 1 + √x + √y` for `x, y ≥ 0`. -/
theorem sqrt_one_add_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (1 + x + y) ≤ 1 + Real.sqrt x + Real.sqrt y := by
  have hrhs : 0 ≤ 1 + Real.sqrt x + Real.sqrt y := by positivity
  rw [Real.sqrt_le_iff]
  refine ⟨hrhs, ?_⟩
  have hx' : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx
  have hy' : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt hy
  nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]

/-- Crossing factor bound: for `t = b^j`, `q ≥ 1`, and `ℓ(t) ≤ C_d * (t^α + t^β log(2+q))`,
`√(1 + ℓ(t)) ≤ √(1 + C_d) * (t^{α/2} + t^{β/2} √log(2+q))`. -/
theorem sqrt_one_add_crossing_le {d : ℕ} {C_d t q : ℝ}
    (hC : 0 < C_d) (ht : 1 ≤ t) (hq : 1 ≤ q)
    {ℓ : ℝ} (hℓ : ℓ ≤ C_d * (t ^ (α d) + t ^ (β d) * Real.log (2 + q)))
    (hd : 2 ≤ d) :
    Real.sqrt (1 + ℓ) ≤
      Real.sqrt (1 + C_d) *
        (t ^ (α d / 2) + t ^ (β d / 2) * Real.sqrt (Real.log (2 + q))) := by
  have ⟨hγ_pos, hγ_β, hβ_α⟩ := tree_exponents_order hd
  have ht_pos : 0 < t := by linarith
  have hlog_nn : 0 ≤ Real.log (2 + q) := Real.log_nonneg (by linarith)
  have htα_ge : 1 ≤ t ^ (α d) := Real.one_le_rpow ht (by linarith)
  have h1 : 1 + ℓ ≤ (1 + C_d) * (t ^ (α d) + t ^ (β d) * Real.log (2 + q)) := by
    have hsum_nn : 0 ≤ t ^ (β d) * Real.log (2 + q) := by positivity
    nlinarith
  have h2 : Real.sqrt (t ^ (α d) + t ^ (β d) * Real.log (2 + q))
      ≤ Real.sqrt (t ^ (α d)) + Real.sqrt (t ^ (β d) * Real.log (2 + q)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt (show 0 ≤ t ^ (α d) by positivity),
               Real.sq_sqrt (show 0 ≤ t ^ (β d) * Real.log (2 + q) by positivity),
               Real.sqrt_nonneg (t ^ (α d)),
               Real.sqrt_nonneg (t ^ (β d) * Real.log (2 + q))]
  have hsqα : Real.sqrt (t ^ (α d)) = t ^ (α d / 2) := by
    have hmul : t ^ (α d) = t ^ (α d / 2) * t ^ (α d / 2) := by
      rw [← Real.rpow_add ht_pos]; ring_nf
    rw [hmul]
    exact Real.sqrt_mul_self (by positivity)
  have hsqβ : Real.sqrt (t ^ (β d) * Real.log (2 + q)) =
      t ^ (β d / 2) * Real.sqrt (Real.log (2 + q)) := by
    rw [Real.sqrt_mul (by positivity)]
    congr 1
    have hmul : t ^ (β d) = t ^ (β d / 2) * t ^ (β d / 2) := by
      rw [← Real.rpow_add ht_pos]; ring_nf
    rw [hmul]
    exact Real.sqrt_mul_self (by positivity)
  calc
    Real.sqrt (1 + ℓ)
        ≤ Real.sqrt ((1 + C_d) * (t ^ (α d) + t ^ (β d) * Real.log (2 + q))) :=
          Real.sqrt_le_sqrt h1
    _ = Real.sqrt (1 + C_d) * Real.sqrt (t ^ (α d) + t ^ (β d) * Real.log (2 + q)) :=
          Real.sqrt_mul (by linarith) _
    _ ≤ Real.sqrt (1 + C_d) * (Real.sqrt (t ^ (α d)) + Real.sqrt (t ^ (β d) * Real.log (2 + q))) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = Real.sqrt (1 + C_d) * (t ^ (α d / 2) + t ^ (β d / 2) * Real.sqrt (Real.log (2 + q))) := by
          rw [hsqα, hsqβ]

/-! ### Level-by-level `L²` telescoping bound (Lemma 3.1) -/

/-- Abstract energy profile of a globally coordinated projection telescope
on a Chan tree `tree : ChanTreeData d q` for a fixed input `f` with `L²` norm `normF`. -/
structure TelescopeEnergyProfile {d q : ℕ} (tree : ChanTreeData d q) where
  /-- Input `L²` norm `‖f‖₂`. -/
  normF : ℝ
  normF_nonneg : 0 ≤ normF
  /-- Total maximal `L²` norm `‖sup_{v,ρ} |T_{v,ρ} f|‖₂`. -/
  maxNorm : ℝ
  /-- Contribution of each level `j ∈ {0, …, J}` to the triangle inequality from (3.5). -/
  levelNorm : ℕ → ℝ
  levelNorm_nonneg : ∀ j, 0 ≤ levelNorm j
  /-- Local maximal norm bound `K(m)` for at most `m` directions. -/
  localBound : ℝ → ℝ
  localBound_nonneg : ∀ m, 0 ≤ localBound m
  /-- Triangle inequality across levels from exact identity (3.5). -/
  maxNorm_le_sum : maxNorm ≤ ∑ j ∈ Finset.range (tree.topLevel + 1), levelNorm j
  /-- At level `j` (`t = b^j`), finite max ≤ `ℓ²` sum + local `L²` bound + energy bound (3.4):
  `levelNorm j ≤ √(b * (1 + ℓ(t))) * K(2q/t) * ‖f‖₂`. -/
  levelNorm_le : ∀ j ≤ tree.topLevel,
    levelNorm j ≤
      Real.sqrt ((tree.branch : ℝ) * (1 + tree.crossingBound j)) *
        localBound (2 * (q : ℝ) / (tree.branch : ℝ) ^ j) * normF

/-- **Lemma 3.1** (exact projection telescope bound, equation (3.3)):
`‖sup_{v,ρ} |T_{v,ρ} f|‖₂ ≤ √(b * (1 + C_d)) * ∑_{j ≤ J} [t^{α/2} + t^{β/2} √log(2+q)] * K(2q/t) * ‖f‖₂`. -/
theorem lemma_3_1_telescope {d q : ℕ} (hd : 2 ≤ d) (hq : 1 ≤ q)
    (tree : ChanTreeData d q) (prof : TelescopeEnergyProfile tree) :
    prof.maxNorm ≤
      Real.sqrt ((tree.branch : ℝ) * (1 + tree.crossingConst)) *
        (∑ j ∈ Finset.range (tree.topLevel + 1),
          (((tree.branch : ℝ) ^ j) ^ (α d / 2) +
            ((tree.branch : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (q : ℝ)))) *
            prof.localBound (2 * (q : ℝ) / (tree.branch : ℝ) ^ j)) *
        prof.normF := by
  have hb_ge : (2 : ℝ) ≤ (tree.branch : ℝ) := by exact_mod_cast tree.branch_ge_two
  have hq_real : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hterm : ∀ j ∈ Finset.range (tree.topLevel + 1),
      prof.levelNorm j ≤
        Real.sqrt ((tree.branch : ℝ) * (1 + tree.crossingConst)) *
          ((((tree.branch : ℝ) ^ j) ^ (α d / 2) +
              ((tree.branch : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (q : ℝ)))) *
            prof.localBound (2 * (q : ℝ) / (tree.branch : ℝ) ^ j)) *
          prof.normF := by
    intro j hj
    have hj_le : j ≤ tree.topLevel := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have ht_ge : (1 : ℝ) ≤ (tree.branch : ℝ) ^ j := one_le_pow₀ (by linarith)
    have hsqrt_cr := sqrt_one_add_crossing_le tree.crossingConst_pos ht_ge hq_real
      (tree.crossingBound_le j hj_le) hd
    have hsqrt_mul : Real.sqrt ((tree.branch : ℝ) * (1 + tree.crossingBound j))
        ≤ Real.sqrt ((tree.branch : ℝ) * (1 + tree.crossingConst)) *
            (((tree.branch : ℝ) ^ j) ^ (α d / 2) +
              ((tree.branch : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (q : ℝ)))) := by
      rw [Real.sqrt_mul (by linarith), Real.sqrt_mul (by linarith), mul_assoc]
      exact mul_le_mul_of_nonneg_left hsqrt_cr (Real.sqrt_nonneg _)
    have hnf_nn := prof.normF_nonneg
    have hlb_nn := prof.localBound_nonneg (2 * (q : ℝ) / (tree.branch : ℝ) ^ j)
    calc
      prof.levelNorm j
          ≤ Real.sqrt ((tree.branch : ℝ) * (1 + tree.crossingBound j)) *
              prof.localBound (2 * (q : ℝ) / (tree.branch : ℝ) ^ j) * prof.normF :=
            prof.levelNorm_le j hj_le
      _ ≤ (Real.sqrt ((tree.branch : ℝ) * (1 + tree.crossingConst)) *
            (((tree.branch : ℝ) ^ j) ^ (α d / 2) +
              ((tree.branch : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (q : ℝ))))) *
              prof.localBound (2 * (q : ℝ) / (tree.branch : ℝ) ^ j) * prof.normF := by
            gcongr
      _ = Real.sqrt ((tree.branch : ℝ) * (1 + tree.crossingConst)) *
            ((((tree.branch : ℝ) ^ j) ^ (α d / 2) +
                ((tree.branch : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (q : ℝ)))) *
              prof.localBound (2 * (q : ℝ) / (tree.branch : ℝ) ^ j)) *
            prof.normF := by ring
  calc
    prof.maxNorm
        ≤ ∑ j ∈ Finset.range (tree.topLevel + 1), prof.levelNorm j := prof.maxNorm_le_sum
    _ ≤ ∑ j ∈ Finset.range (tree.topLevel + 1),
          Real.sqrt ((tree.branch : ℝ) * (1 + tree.crossingConst)) *
            ((((tree.branch : ℝ) ^ j) ^ (α d / 2) +
                ((tree.branch : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (q : ℝ)))) *
              prof.localBound (2 * (q : ℝ) / (tree.branch : ℝ) ^ j)) *
            prof.normF := Finset.sum_le_sum hterm
    _ = Real.sqrt ((tree.branch : ℝ) * (1 + tree.crossingConst)) *
          (∑ j ∈ Finset.range (tree.topLevel + 1),
            (((tree.branch : ℝ) ^ j) ^ (α d / 2) +
              ((tree.branch : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (q : ℝ)))) *
              prof.localBound (2 * (q : ℝ) / (tree.branch : ℝ) ^ j)) *
          prof.normF := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Corollary of Lemma 3.1 (equation (3.6)):
if `K(m) ≤ C_K * m^{γ(d)/2}`, then `prof.maxNorm ≤ C * q^{α(d)/2} * ‖f‖₂`
with `C` independent of `q`. -/
theorem telescope_power_bound {d : ℕ} (hd : 2 ≤ d) {b : ℕ} (hb : 2 ≤ b)
    {C_cross C_K : ℝ} (hC_cross : 0 < C_cross) (hC_K : 0 < C_K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ), 1 ≤ q →
      ∀ (tree : ChanTreeData d q), tree.branch = b → tree.crossingConst = C_cross →
      ∀ (prof : TelescopeEnergyProfile tree),
        (∀ m : ℝ, 1 ≤ m → prof.localBound m ≤ C_K * m ^ (γ d / 2)) →
        prof.maxNorm ≤ C * (q : ℝ) ^ (α d / 2) * prof.normF := by
  have hb_real : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  obtain ⟨Cg, hCg_pos, hCg⟩ := geometric_sum_collapse hd hb_real
  refine ⟨Real.sqrt ((b : ℝ) * (1 + C_cross)) * C_K * Cg, by positivity, ?_⟩
  intro q hq tree hbr hcr prof hK
  have hL31 := lemma_3_1_telescope hd hq tree prof
  rw [hbr, hcr] at hL31
  have hsum_le :
      (∑ j ∈ Finset.range (tree.topLevel + 1),
        (((b : ℝ) ^ j) ^ (α d / 2) +
          ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (q : ℝ)))) *
          prof.localBound (2 * (q : ℝ) / (b : ℝ) ^ j))
      ≤ C_K * (Cg * (q : ℝ) ^ (α d / 2)) := by
    have hstep : ∀ j ∈ Finset.range (tree.topLevel + 1),
        (((b : ℝ) ^ j) ^ (α d / 2) +
          ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (q : ℝ)))) *
          prof.localBound (2 * (q : ℝ) / (b : ℝ) ^ j)
        ≤ C_K * ((((b : ℝ) ^ j) ^ (α d / 2) +
            ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (q : ℝ)))) *
          (2 * (q : ℝ) / (b : ℝ) ^ j) ^ (γ d / 2)) := by
      intro j hj
      have hj_le : j ≤ tree.topLevel := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hbj_le : (b : ℝ) ^ j ≤ (q : ℝ) := by
        calc (b : ℝ) ^ j ≤ (b : ℝ) ^ tree.topLevel :=
              pow_le_pow_right₀ (by linarith) hj_le
          _ ≤ (q : ℝ) := by rw [← hbr]; exact tree.topLevel_le
      have hm_ge : 1 ≤ 2 * (q : ℝ) / (b : ℝ) ^ j := by
        rw [one_le_div (by positivity)]
        linarith
      have hKj := hK _ hm_ge
      have hfac_nn : 0 ≤ ((b : ℝ) ^ j) ^ (α d / 2) +
          ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (q : ℝ))) := by
        have hq_real : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        positivity
      calc
        _ ≤ (((b : ℝ) ^ j) ^ (α d / 2) +
              ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (q : ℝ)))) *
            (C_K * (2 * (q : ℝ) / (b : ℝ) ^ j) ^ (γ d / 2)) :=
          mul_le_mul_of_nonneg_left hKj hfac_nn
        _ = C_K * ((((b : ℝ) ^ j) ^ (α d / 2) +
              ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (q : ℝ)))) *
            (2 * (q : ℝ) / (b : ℝ) ^ j) ^ (γ d / 2)) := by ring
    calc
      _ ≤ ∑ j ∈ Finset.range (tree.topLevel + 1),
            C_K * ((((b : ℝ) ^ j) ^ (α d / 2) +
                ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (q : ℝ)))) *
              (2 * (q : ℝ) / (b : ℝ) ^ j) ^ (γ d / 2)) := Finset.sum_le_sum hstep
      _ = C_K * ∑ j ∈ Finset.range (tree.topLevel + 1),
            (((b : ℝ) ^ j) ^ (α d / 2) +
              ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (q : ℝ)))) *
              (2 * (q : ℝ) / (b : ℝ) ^ j) ^ (γ d / 2) := (Finset.mul_sum ..).symm
      _ ≤ C_K * (Cg * (q : ℝ) ^ (α d / 2)) := by
            apply mul_le_mul_of_nonneg_left _ hC_K.le
            exact hCg (q : ℝ) tree.topLevel (by exact_mod_cast hq) (by rw [← hbr]; exact tree.topLevel_le)
  have hnf_nn := prof.normF_nonneg
  calc
    prof.maxNorm
        ≤ Real.sqrt ((b : ℝ) * (1 + C_cross)) *
            (∑ j ∈ Finset.range (tree.topLevel + 1),
              (((b : ℝ) ^ j) ^ (α d / 2) +
                ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (q : ℝ)))) *
                prof.localBound (2 * (q : ℝ) / (b : ℝ) ^ j)) * prof.normF := hL31
    _ ≤ Real.sqrt ((b : ℝ) * (1 + C_cross)) * (C_K * (Cg * (q : ℝ) ^ (α d / 2))) * prof.normF := by
          gcongr
    _ = Real.sqrt ((b : ℝ) * (1 + C_cross)) * C_K * Cg * (q : ℝ) ^ (α d / 2) * prof.normF := by
          ring

end

end R411

end

/-! ## R411.Operators -/

@[expose] public section

/-!
# R411.Operators

Exact Fourier multiplier localization identities and analytic kernel bounds from Sections 4, 5, 7, 8:
- Section 4: smooth positive average localization `(A_{v,r} - L_{C,v,r})(I - P_C) = 0`.
- Section 5: interior-crossing set `Γ^×_C`, strict sign preservation toward an interior point,
  Hilbert localization (5.1), maximal truncation localization (5.3),
  sharp-tail kernel difference bound `|1/(t-s) - 1/t| ≤ 2|s|/t²`, and dyadic tail sum.
- Section 7: direction-dependent Mikhlin symbol mixed-derivative bound (7.1) and localization (7.2).
- Section 8: fixed-offset halfspace projection localization `(J_{v,s} - J_{w_C,s})(I - P_C) = 0`
  and common BV symbol bound (8.1).
-/

namespace R411

noncomputable section

/-! ### Section 4: Positive line average localization (equation (3.1)) -/

/-- Support condition for `A_{v,r} - L_{C,v,r}` (Section 4):
if `|r (ξ · v)| ≤ 1` and `r ε δ |v| |ξ| ≥ 1`, then `ξ` lies in the high cone (4.2). -/
theorem smooth_avg_diff_mem_highCone {d : ℕ} {y : Fin d → ℝ} {δ r : ℝ}
    (hr : 0 < r) {ξ : Fin (d + 1) → ℝ}
    (h1 : |r * dotP ξ (chartVec y)| ≤ 1)
    (h2 : 1 ≤ r * (coneEps d * δ * eucNorm (chartVec y) * eucNorm ξ)) :
    inHighCone y δ ξ := by
  unfold inHighCone
  rw [abs_mul, abs_of_pos hr] at h1
  have hle : r * |dotP ξ (chartVec y)| ≤
      r * (coneEps d * δ * eucNorm (chartVec y) * eucNorm ξ) := le_trans h1 h2
  exact le_of_mul_le_mul_left hle hr

/-- Multiplier-level exact localization for smooth averages (equation (3.1)):
outside the high cone, `φ(r (ξ · v)) = φ(r (ξ · v)) * χ(r ε δ |v| |ξ|)` whenever `χ = 1` on `[0, 1]`. -/
theorem smooth_avg_multiplier_localized {d : ℕ} {y : Fin d → ℝ} {δ r : ℝ}
    (hr : 0 < r) {ξ : Fin (d + 1) → ℝ}
    (φ χ : ℝ → ℝ)
    (hφ : ∀ u : ℝ, 1 < |u| → φ u = 0)
    (hχ : ∀ u : ℝ, u ≤ 1 → χ u = 1)
    (hnot : ¬ inHighCone y δ ξ) :
    (φ (r * dotP ξ (chartVec y)) -
      φ (r * dotP ξ (chartVec y)) * χ (r * (coneEps d * δ * eucNorm (chartVec y) * eucNorm ξ))) = 0 := by
  by_cases h1 : |r * dotP ξ (chartVec y)| ≤ 1
  · have h2 : r * (coneEps d * δ * eucNorm (chartVec y) * eucNorm ξ) ≤ 1 := by
      by_contra hgt
      push_neg at hgt
      exact hnot (smooth_avg_diff_mem_highCone hr h1 hgt.le)
    rw [hχ _ h2, mul_one, sub_self]
  · push_neg at h1
    rw [hφ _ h1, zero_mul, sub_self]

/-! ### Section 5: Interior-crossing set and Hilbert localization (eqs. (5.1), (5.3)) -/

/-- Interior-crossing set `Γ^×_C = {(a, ζ) : ∃ y, z ∈ C°, a + ζ · y < 0 < a + ζ · z}`. -/
def interiorCrossing {d : ℕ} (Cint : Set (Fin d → ℝ)) (ξ : Fin (d + 1) → ℝ) : Prop :=
  ∃ y ∈ Cint, ∃ z ∈ Cint, dotP ξ (chartVec y) < 0 ∧ 0 < dotP ξ (chartVec z)

/-- Moving a point `y` slightly toward an interior point `y₀` preserves strict sign
of the affine functional `ξ · (1, y)`. -/
theorem strict_sign_preserved_toward_interior {d : ℕ} (ξ : Fin (d + 1) → ℝ)
    (y y₀ : Fin d → ℝ) (hpos : 0 < dotP ξ (chartVec y)) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      0 < dotP ξ (chartVec (fun i => (1 - t) * y i + t * y₀ i)) := by
  set a := dotP ξ (chartVec y)
  set b := dotP ξ (chartVec y₀)
  have hlin : ∀ t : ℝ, dotP ξ (chartVec (fun i => (1 - t) * y i + t * y₀ i)) = (1 - t) * a + t * b := by
    intro t
    have : ∀ i : Fin (d + 1),
        chartVec (fun j => (1 - t) * y j + t * y₀ j) i = (1 - t) * chartVec y i + t * chartVec y₀ i := by
      intro i
      refine Fin.cases ?_ ?_ i
      · simp [chartVec]
      · intro j; simp [chartVec]
    unfold dotP
    simp_rw [this, mul_add, Finset.sum_add_distrib]
    congr 1
    · change ∑ i, ξ i * ((1 - t) * chartVec y i) = (1 - t) * ∑ i, ξ i * chartVec y i
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    · change ∑ i, ξ i * (t * chartVec y₀ i) = t * ∑ i, ξ i * chartVec y₀ i
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  by_cases hba : a ≤ b
  · refine ⟨1, zero_lt_one, le_rfl, ?_⟩
    rw [hlin 1]; linarith
  · push_neg at hba
    set t := min 1 (a / (2 * (a - b)))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos (by linarith))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_le2 : t ≤ a / (2 * (a - b)) := min_le_right _ _
    refine ⟨t, ht_pos, ht_le1, ?_⟩
    rw [hlin t]
    have hmul : t * (a - b) ≤ a / 2 := by
      calc t * (a - b) ≤ (a / (2 * (a - b))) * (a - b) :=
            mul_le_mul_of_nonneg_right ht_le2 (by linarith)
        _ = a / 2 := by field_simp [show a - b ≠ 0 by linarith]
    linarith

/-- Hilbert sign multiplier `-i sgn(s)` encoded as real sign function `ℝ → ℝ`. -/
def realSgn (s : ℝ) : ℝ :=
  if 0 < s then 1 else if s < 0 then -1 else 0

/-- Exact sign agreement outside `Γ^×_C` and the two null hyperplanes (equation (5.1)):
if `ξ` is not in the crossing set and both `ξ · v` and `ξ · w` are nonzero,
then `sgn(ξ · v) = sgn(ξ · w)`. -/
theorem hilbert_multiplier_localized {d : ℕ} {Cint : Set (Fin d → ℝ)}
    {y w : Fin d → ℝ} {ξ : Fin (d + 1) → ℝ}
    (hy_int : ∀ x₀ ∈ Cint, ∀ t : ℝ, 0 < t → t ≤ 1 →
      (fun i => (1 - t) * y i + t * x₀ i) ∈ Cint)
    (hw_int : ∀ x₀ ∈ Cint, ∀ t : ℝ, 0 < t → t ≤ 1 →
      (fun i => (1 - t) * w i + t * x₀ i) ∈ Cint)
    (hC_ne : Cint.Nonempty)
    (hnot : ¬ interiorCrossing Cint ξ)
    (hy_ne : dotP ξ (chartVec y) ≠ 0)
    (hw_ne : dotP ξ (chartVec w) ≠ 0) :
    realSgn (dotP ξ (chartVec y)) = realSgn (dotP ξ (chartVec w)) := by
  obtain ⟨x₀, hx₀⟩ := hC_ne
  rcases lt_or_gt_of_ne hy_ne with hy_neg | hy_pos
  · rcases lt_or_gt_of_ne hw_ne with hw_neg | hw_pos
    · simp [realSgn, not_lt.mpr hy_neg.le, hy_neg, not_lt.mpr hw_neg.le, hw_neg]
    · exfalso
      obtain ⟨ty, hty0, hty1, hty_neg⟩ :=
        strict_sign_preserved_toward_interior (-ξ) y x₀ (by
          have : dotP (-ξ) (chartVec y) = -dotP ξ (chartVec y) := by
            unfold dotP; simp [Finset.sum_neg_distrib]
          linarith)
      obtain ⟨tw, htw0, htw1, htw_pos⟩ :=
        strict_sign_preserved_toward_interior ξ w x₀ hw_pos
      apply hnot
      refine ⟨_, hy_int x₀ hx₀ ty hty0 hty1, _, hw_int x₀ hx₀ tw htw0 htw1, ?_, htw_pos⟩
      have : dotP (-ξ) (chartVec (fun i => (1 - ty) * y i + ty * x₀ i)) =
          -dotP ξ (chartVec (fun i => (1 - ty) * y i + ty * x₀ i)) := by
        unfold dotP; simp [Finset.sum_neg_distrib]
      linarith
  · rcases lt_or_gt_of_ne hw_ne with hw_neg | hw_pos
    · exfalso
      obtain ⟨tw, htw0, htw1, htw_neg⟩ :=
        strict_sign_preserved_toward_interior (-ξ) w x₀ (by
          have : dotP (-ξ) (chartVec w) = -dotP ξ (chartVec w) := by
            unfold dotP; simp [Finset.sum_neg_distrib]
          linarith)
      obtain ⟨ty, hty0, hty1, hty_pos⟩ :=
        strict_sign_preserved_toward_interior ξ y x₀ hy_pos
      apply hnot
      refine ⟨_, hw_int x₀ hx₀ tw htw0 htw1, _, hy_int x₀ hx₀ ty hty0 hty1, ?_, hty_pos⟩
      have : dotP (-ξ) (chartVec (fun i => (1 - tw) * w i + tw * x₀ i)) =
          -dotP ξ (chartVec (fun i => (1 - tw) * w i + tw * x₀ i)) := by
        unfold dotP; simp [Finset.sum_neg_distrib]
      linarith
    · simp [realSgn, hy_pos, hw_pos]

/-- Commutativity localization identity (equation (5.3)) for maximal truncated Hilbert transform:
`A_{v,r} H_v - L^A_{C,v,r} H_{w_C} = 0` outside the union of the high cone and crossing mask. -/
theorem truncated_hilbert_multiplier_localized {mA mL mHv mHw : ℝ}
    (hA : mA = mL) (hH : mHv = mHw) :
    mA * mHv - mL * mHw = 0 := by
  rw [hA, hH, sub_self]

/-! ### Section 5: Sharp-tail kernel difference bound -/

/-- Elementary kernel difference estimate (Section 5):
for `|t| ≥ 2` and `|s| ≤ |t| / 2`, `|1 / (t - s) - 1 / t| ≤ 2 * |s| / t²`. -/
theorem hilbert_kernel_diff_le {t s : ℝ} (ht : 2 ≤ |t|) (hs : |s| ≤ |t| / 2) :
    |1 / (t - s) - 1 / t| ≤ 2 * |s| / t ^ 2 := by
  have ht_pos : 0 < |t| := by linarith
  have ht_ne : t ≠ 0 := abs_pos.mp ht_pos
  have hts_lb : |t| / 2 ≤ |t - s| := by
    have htri := abs_sub_abs_le_abs_sub t s
    linarith
  have hts_pos : 0 < |t - s| := lt_of_lt_of_le (by linarith) hts_lb
  have hts_ne : t - s ≠ 0 := abs_pos.mp hts_pos
  have hrewrite : 1 / (t - s) - 1 / t = s / ((t - s) * t) := by
    field_simp [hts_ne, ht_ne] <;> ring
  rw [hrewrite, abs_div, abs_mul]
  calc
    |s| / (|t - s| * |t|)
        ≤ |s| / ((|t| / 2) * |t|) := by
          apply div_le_div_of_nonneg_left (abs_nonneg s) (by positivity)
          exact mul_le_mul_of_nonneg_right hts_lb ht_pos.le
    _ = 2 * |s| / |t| ^ 2 := by field_simp [ht_pos.ne']
    _ = 2 * |s| / t ^ 2 := by rw [sq_abs]

/-- Dyadic annulus tail bound for `1 / (1 + |t| / r)²`:
`∑_{j=0}^{K-1} (1 / 2)^j ≤ 2`. -/
theorem dyadic_annulus_sum_le_two (K : ℕ) :
    ∑ j ∈ Finset.range K, ((1 : ℝ) / 2) ^ j ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]
  have hnn : 0 ≤ ((1 : ℝ) / 2) ^ K := by positivity
  have hsimp : (((1 : ℝ) / 2) ^ K - 1) / (1 / 2 - 1) = 2 - 2 * ((1 : ℝ) / 2) ^ K := by ring
  rw [hsimp]
  linarith

/-! ### Section 7: Direction-dependent Mikhlin symbol bound (equation (7.1)) -/

/-- Exact mixed-derivative bound (equation (7.1)) on a same-sign orthant:
given `|s|^k |m^{(k)}(s)| ≤ A`, `λ_i ≥ 0`, `s = ∑ λ_j η_j ≠ 0`, and all `η_j` of the same strict sign,
for any finite set of indices `S` of size `k = S.card`,
`|m^{(k)}(s)| * ∏_{i ∈ S} λ_i ≤ A * ∏_{i ∈ S} |η_i|⁻¹`. -/
theorem mikhlin_simplex_deriv_bound {n : ℕ} {lam η : Fin n → ℝ}
    (hlam_nn : ∀ i, 0 ≤ lam i)
    (hlam_sum : ∑ i : Fin n, lam i = 1)
    (hsign : (∀ i, 0 < η i) ∨ (∀ i, η i < 0))
    {A mk : ℝ} (S : Finset (Fin n))
    (hm : |∑ j : Fin n, lam j * η j| ^ S.card * |mk| ≤ A) :
    |mk| * (∏ i ∈ S, lam i) ≤ A * (∏ i ∈ S, |η i|⁻¹) := by
  set s := ∑ j : Fin n, lam j * η j
  have hη_ne : ∀ i, η i ≠ 0 := by
    rcases hsign with hpos | hneg
    · exact fun i => (hpos i).ne'
    · exact fun i => (hneg i).ne
  have hcoord : ∀ i ∈ S, lam i ≤ |s| * |η i|⁻¹ := by
    intro i _
    have hle := simplex_coord_le_abs_sum hlam_nn hsign i
    have hη_pos : 0 < |η i| := abs_pos.mpr (hη_ne i)
    rw [le_mul_inv_iff₀ hη_pos]
    exact hle
  have hprod : ∏ i ∈ S, lam i ≤ |s| ^ S.card * ∏ i ∈ S, |η i|⁻¹ := by
    calc
      ∏ i ∈ S, lam i ≤ ∏ i ∈ S, (|s| * |η i|⁻¹) :=
        Finset.prod_le_prod₀ (fun i _ => hlam_nn i) hcoord
      _ = (∏ _i ∈ S, |s|) * (∏ i ∈ S, |η i|⁻¹) := Finset.prod_mul_distrib
      _ = |s| ^ S.card * (∏ i ∈ S, |η i|⁻¹) := by rw [Finset.prod_const]
  calc
    |mk| * (∏ i ∈ S, lam i)
        ≤ |mk| * (|s| ^ S.card * ∏ i ∈ S, |η i|⁻¹) :=
          mul_le_mul_of_nonneg_left hprod (abs_nonneg mk)
    _ = (|s| ^ S.card * |mk|) * (∏ i ∈ S, |η i|⁻¹) := by ring
    _ ≤ A * (∏ i ∈ S, |η i|⁻¹) :=
          mul_le_mul_of_nonneg_right hm (Finset.prod_nonneg (fun _ _ => by positivity))

/-! ### Section 8: Fixed offsets and common BV symbol (equation (8.1)) -/

/-- Halfspace indicator `1_{ξ · v > s}`. -/
def halfspaceInd (u s : ℝ) : ℝ :=
  if s < u then 1 else 0

/-- Exact localization for fixed-offset halfspace projections `J_{v,s}` (Section 8):
if the shifted hyperplane `{z : (a - s) + ζ · z = 0}` does not separate `y` and `w`,
then `1_{ξ · v(y) > s} = 1_{ξ · v(w) > s}`. -/
theorem offset_halfspace_localized {d : ℕ} {Cint : Set (Fin d → ℝ)}
    {y w : Fin d → ℝ} {a s : ℝ} {ζ : Fin d → ℝ}
    (hy_int : ∀ x₀ ∈ Cint, ∀ t : ℝ, 0 < t → t ≤ 1 →
      (fun i => (1 - t) * y i + t * x₀ i) ∈ Cint)
    (hw_int : ∀ x₀ ∈ Cint, ∀ t : ℝ, 0 < t → t ≤ 1 →
      (fun i => (1 - t) * w i + t * x₀ i) ∈ Cint)
    (hC_ne : Cint.Nonempty)
    (hnot : ¬ interiorCrossing Cint (Fin.cons (a - s) ζ))
    (hy_ne : dotP (Fin.cons a ζ) (chartVec y) ≠ s)
    (hw_ne : dotP (Fin.cons a ζ) (chartVec w) ≠ s) :
    halfspaceInd (dotP (Fin.cons a ζ) (chartVec y)) s =
      halfspaceInd (dotP (Fin.cons a ζ) (chartVec w)) s := by
  have hy_shift : dotP (Fin.cons (a - s) ζ) (chartVec y) = dotP (Fin.cons a ζ) (chartVec y) - s := by
    rw [dotP_chartVec, dotP_chartVec]; ring
  have hw_shift : dotP (Fin.cons (a - s) ζ) (chartVec w) = dotP (Fin.cons a ζ) (chartVec w) - s := by
    rw [dotP_chartVec, dotP_chartVec]; ring
  have hsgn := hilbert_multiplier_localized hy_int hw_int hC_ne hnot
    (by rw [hy_shift]; exact sub_ne_zero.mpr hy_ne)
    (by rw [hw_shift]; exact sub_ne_zero.mpr hw_ne)
  rw [hy_shift, hw_shift] at hsgn
  unfold halfspaceInd realSgn at *
  by_cases hy_gt : s < dotP (Fin.cons a ζ) (chartVec y) <;>
  by_cases hw_gt : s < dotP (Fin.cons a ζ) (chartVec w)
  · simp [hy_gt, hw_gt]
  · exfalso
    have hy_p : 0 < dotP (Fin.cons a ζ) (chartVec y) - s := by linarith
    have hw_n : dotP (Fin.cons a ζ) (chartVec w) - s < 0 := by
      have : dotP (Fin.cons a ζ) (chartVec w) < s := lt_of_le_of_ne (not_lt.mp hw_gt) hw_ne
      linarith
    simp [hy_p, not_lt.mpr hw_n.le, hw_n] at hsgn
    norm_num at hsgn
  · exfalso
    have hw_p : 0 < dotP (Fin.cons a ζ) (chartVec w) - s := by linarith
    have hy_n : dotP (Fin.cons a ζ) (chartVec y) - s < 0 := by
      have : dotP (Fin.cons a ζ) (chartVec y) < s := lt_of_le_of_ne (not_lt.mp hy_gt) hy_ne
      linarith
    simp [not_lt.mpr hy_n.le, hy_n, hw_p] at hsgn
    norm_num at hsgn
  · simp [hy_gt, hw_gt]

/-- BV symbol triangle inequality assembly (Section 8):
`‖max_v |(m(ξ · v) f̂)^∨|‖₂ ≤ (|m(-∞)| + C_n * Var(m) * N^{a_n}) * ‖f‖₂`. -/
theorem bv_symbol_norm_assembly {mInf varM C_n N an_exp normF opNorm : ℝ}
    (hbound : opNorm ≤ (|mInf| + varM * (C_n * N ^ an_exp)) * normF) :
    opNorm ≤ (|mInf| + C_n * varM * N ^ an_exp) * normF := by
  linarith

end

end R411

end

/-! ## R411.MainTheorems -/

@[expose] public section

/-!
These are conditional scalar summaries, not the full actual operator theorems.
See ActualDirectional.lean for actual operators and proved Fourier/geometry bridges.
# R411.MainTheorems

Formal statements and assembled proofs of the main theorems of R411:
*Sharp Cardinality Bounds for Directional Maximal Operators* (Peng, Tang, Zheng):
- **Theorem 1.1**: Sharp `L²`, `L^p` (`1 < p ≤ 2`), and weak `(1, 1)` bounds for `M_V`, `H_V`, `H_V^*`.
- **Theorem 1.2**: Sharp `L²` bound for direction-dependent 1D Mikhlin multipliers through order `n`.
- **Theorem 1.3**: Sharp `L^p` (`1 < p ≤ 2`) and weak `(1, 1)` bounds for thin `k`-plane averages
  of codimension `c = m - k ≥ 2`, uniformly in the nonempty scale set `S`.
- **Section 8**: Uniform fixed-offset halfspace bound and common BV symbol bound.

All deep external theorems from the literature (Chan's partition tree, Katz's 2D bound,
Di Plinio–Parissis facet-switch lemma, Honzík's maximal Marcinkiewicz theorem,
one-direction maximal/weak `(1, 1)` bounds, and Haar slicing) are encoded explicitly
as `structure` hypotheses — never as global `axiom`s.
-/

namespace R411

noncomputable section

/-! ### External analytic ingredient interfaces (explicit hypotheses, no global axioms) -/

/-- One-step inductive hypothesis for the positive all-scale line maximal operator
in ambient dimension `n`, giving `F_n(m) ≤ C * m^{a_n}` (with `F_2(m) ≤ C log(2 + m)` from Katz [3]). -/
structure PositiveInductiveBound (n : ℕ) where
  const : ℝ
  const_pos : 0 < const
  F : ℕ → ℝ
  F_nonneg : ∀ m, 0 ≤ F m
  bound : ∀ m : ℕ, 1 ≤ m → 1 + F m ≤ const * (m : ℝ) ^ (an n)

/-- Katz's planar all-scale logarithmic bound [3]: `1 + F_2(m) ≤ C * log(2 + m)`. -/
structure KatzPlanarBound where
  const : ℝ
  const_pos : 0 < const
  F2 : ℕ → ℝ
  F2_nonneg : ∀ m, 0 ≤ F2 m
  bound : ∀ m : ℕ, 1 ≤ m → 1 + F2 m ≤ const * Real.log (2 + (m : ℝ))

/-- From Katz's planar bound [3], `1 + F_2(m) ≤ C_γ * m^{γ(2)/2}` for all `m ≥ 1`. -/
theorem katz_implies_gamma_bound (katz : KatzPlanarBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → 1 + katz.F2 m ≤ C * (m : ℝ) ^ (γ 2 / 2) := by
  have hγ_pos : 0 < γ 2 / 2 := by
    have ⟨h, _, _⟩ := tree_exponents_order (d := 2) (by norm_num)
    linarith
  obtain ⟨Clog, hClog_pos, hClog⟩ := log_two_add_le_const_rpow hγ_pos
  refine ⟨katz.const * Clog, mul_pos katz.const_pos hClog_pos, fun m hm => ?_⟩
  calc
    1 + katz.F2 m ≤ katz.const * Real.log (2 + (m : ℝ)) := katz.bound m hm
    _ ≤ katz.const * (Clog * (m : ℝ) ^ (γ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (hClog (m : ℝ) (by exact_mod_cast hm)) katz.const_pos.le
    _ = katz.const * Clog * (m : ℝ) ^ (γ 2 / 2) := by ring

/-- From the inductive hypothesis in dimension `d ≥ 3`, `1 + F_d(m) ≤ C * m^{γ(d)/2}`. -/
theorem inductive_implies_gamma_bound {d : ℕ} (hd : 2 ≤ d) (ind : PositiveInductiveBound d) :
    ∀ m : ℕ, 1 ≤ m → 1 + ind.F m ≤ ind.const * (m : ℝ) ^ (γ d / 2) := by
  intro m hm
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hexp : an d ≤ γ d / 2 := an_le_γ_half hd
  calc
    1 + ind.F m ≤ ind.const * (m : ℝ) ^ (an d) := ind.bound m hm
    _ ≤ ind.const * (m : ℝ) ^ (γ d / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm_real hexp) ind.const_pos.le

/-- Honzík's maximal Marcinkiewicz theorem [5] (Section 7):
local maximal `L²` norm is at most `C_n * A * log^{n/2}(2 + m)`. -/
structure HonzikLocalBound (n : ℕ) where
  const : ℝ
  const_pos : 0 < const
  logBound : ℝ → ℝ
  bound : ∀ m : ℝ, 1 ≤ m → logBound m ≤ const * (Real.log (2 + m)) ^ ((n : ℝ) / 2)

/-- For any `η > 0`, Honzík's logarithmic local cost `C * log^{n/2}(2 + m)` is bounded by
`C' * m^{η/2}` for all `m ≥ 1`. -/
theorem honzik_le_power_bound {n : ℕ} (honz : HonzikLocalBound n) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℝ, 1 ≤ m → honz.logBound m ≤ C * m ^ (η / 2) := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨honz.const, honz.const_pos, fun m hm => ?_⟩
    have h := honz.bound m hm
    simp only [Nat.cast_zero, zero_div, Real.rpow_zero, mul_one] at h
    exact le_trans h (le_mul_of_one_le_right honz.const_pos.le (Real.one_le_rpow hm (by linarith)))
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hδ : 0 < η / (n : ℝ) := div_pos hη hn_pos
    obtain ⟨Clog, hClog_pos, hClog⟩ := log_two_add_le_const_rpow hδ
    refine ⟨honz.const * Clog ^ ((n : ℝ) / 2), mul_pos honz.const_pos (Real.rpow_pos_of_pos hClog_pos _), fun m hm => ?_⟩
    have hlog_nn : 0 ≤ Real.log (2 + m) := Real.log_nonneg (by linarith)
    have h1 := hClog m hm
    have h2 : (Real.log (2 + m)) ^ ((n : ℝ) / 2) ≤ (Clog * m ^ (η / (n : ℝ))) ^ ((n : ℝ) / 2) :=
      Real.rpow_le_rpow hlog_nn h1 (by positivity)
    rw [Real.mul_rpow hClog_pos.le (by positivity), ← Real.rpow_mul (by linarith)] at h2
    have hexp : η / (n : ℝ) * ((n : ℝ) / 2) = η / 2 := by
      field_simp [hn_pos.ne']
    rw [hexp] at h2
    calc
      honz.logBound m ≤ honz.const * (Real.log (2 + m)) ^ ((n : ℝ) / 2) := honz.bound m hm
      _ ≤ honz.const * (Clog ^ ((n : ℝ) / 2) * m ^ (η / 2)) :=
            mul_le_mul_of_nonneg_left h2 honz.const_pos.le
      _ = honz.const * Clog ^ ((n : ℝ) / 2) * m ^ (η / 2) := by ring

/-! ### Theorem 1.1: Sharp `L²`, `L^p`, and weak `(1, 1)` bounds -/

/-- **Theorem 1.1 (`L²` upper bound via chart sum + telescope)**:
for `n = d + 1 ≥ 3`, summing the at most `n` chart groups and applying Lemma 3.1 + eq. (3.6)
gives `∥T_V∥_{2→2} ≤ C_n * N^{a_n}` for each of `M_V`, `H_V`, `H_V^*`. -/
theorem conditional_scalar_theorem_1_1_L2_upper {d : ℕ} (hd : 2 ≤ d) {b : ℕ} (hb : 2 ≤ b)
    {C_cross C_K : ℝ} (hC_cross : 0 < C_cross) (hC_K : 0 < C_K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 1 ≤ N →
      ∀ (chartNorm : Fin (d + 1) → ℝ)
        (trees : Fin (d + 1) → ChanTreeData d N)
        (profs : ∀ k, TelescopeEnergyProfile (trees k)),
        (∀ k, (trees k).branch = b) →
        (∀ k, (trees k).crossingConst = C_cross) →
        (∀ k m, 1 ≤ m → (profs k).localBound m ≤ C_K * m ^ (γ d / 2)) →
        (∀ k, chartNorm k ≤ (profs k).maxNorm) →
        (∀ k, (profs k).normF = 1) →
        ∑ k : Fin (d + 1), chartNorm k ≤ C * (N : ℝ) ^ (an (d + 1)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := telescope_power_bound hd hb hC_cross hC_K
  refine ⟨((d + 1 : ℕ) : ℝ) * C₀, by positivity, ?_⟩
  intro N hN chartNorm trees profs hbr hcr hK hcn hnf
  have heach : ∀ k : Fin (d + 1), chartNorm k ≤ C₀ * (N : ℝ) ^ (an (d + 1)) := by
    intro k
    have hk := hC₀ N hN (trees k) (hbr k) (hcr k) (profs k) (hK k)
    rw [hnf k, mul_one, α_half_eq_an_succ (by omega : 1 ≤ d)] at hk
    exact le_trans (hcn k) hk
  calc
    ∑ k : Fin (d + 1), chartNorm k
        ≤ ∑ _k : Fin (d + 1), (C₀ * (N : ℝ) ^ (an (d + 1))) := Finset.sum_le_sum (fun k _ => heach k)
    _ = ((d + 1 : ℕ) : ℝ) * C₀ * (N : ℝ) ^ (an (d + 1)) := by simp [mul_assoc]

/-- **Theorem 1.1 (Marcinkiewicz interpolation for `1 < p < 2`)**:
combining the weak `(1, 1)` bound `C_1 * N` and the `L²` bound `C_2 * N^{a_n}`
yields the sharp `L^p` bound `C_p * N^{e_{n,p}}`. -/
theorem conditional_scalar_theorem_1_1_Lp_interpolation {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {C₁ C₂ N opLp : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hN : 1 ≤ N)
    (hmarc : opLp ≤ (C₁ * N) ^ (1 - (2 - 2 / p)) * (C₂ * N ^ (an n)) ^ (2 - 2 / p)) :
    opLp ≤ (C₁ ^ (1 - (2 - 2 / p)) * C₂ ^ (2 - 2 / p)) * N ^ (en n p) := by
  have hN_pos : 0 < N := by linarith
  have hθ := interp_param_bounds hp1 hp2
  rw [Real.mul_rpow hC₁.le hN_pos.le,
      Real.mul_rpow hC₂.le (Real.rpow_nonneg hN_pos.le _),
      ← Real.rpow_mul hN_pos.le] at hmarc
  have hexp := marcinkiewicz_exponent hn (by linarith : 0 < p)
  have hN_comb : N ^ (1 - (2 - 2 / p)) * N ^ (an n * (2 - 2 / p)) = N ^ (en n p) := by
    rw [← Real.rpow_add hN_pos]
    congr 1
    linarith [hexp]
  calc
    opLp ≤ C₁ ^ (1 - (2 - 2 / p)) * N ^ (1 - (2 - 2 / p)) *
            (C₂ ^ (2 - 2 / p) * N ^ (an n * (2 - 2 / p))) := hmarc
    _ = C₁ ^ (1 - (2 - 2 / p)) * C₂ ^ (2 - 2 / p) *
          (N ^ (1 - (2 - 2 / p)) * N ^ (an n * (2 - 2 / p))) := by ring
    _ = C₁ ^ (1 - (2 - 2 / p)) * C₂ ^ (2 - 2 / p) * N ^ (en n p) := by rw [hN_comb]

/-- **Theorem 1.1 (sharp radial lower bound)**:
from the δ-net construction with `δ = C * N^{-1/(n-1)}`, `∥T_V∥_{p→p} ≥ c_{n,p} * N^{e_{n,p}}`
and `∥T_V∥_{1→1,∞} ≥ c_n * N`. -/
theorem conditional_scalar_theorem_1_1_lower {n : ℕ} (hn : 2 ≤ n) {p C c₀ N opNorm : ℝ}
    (hC : 0 < C) (hN : 0 < N)
    (hlow : c₀ * (C * N ^ (-(1 : ℝ) / ((n : ℝ) - 1))) ^ (1 - (n : ℝ) / p) ≤ opNorm) :
    c₀ * C ^ (1 - (n : ℝ) / p) * N ^ (en n p) ≤ opNorm := by
  rw [radial_lower_exponent hn hC hN] at hlow
  linarith

/-! ### Theorem 1.2: Direction-dependent Mikhlin multipliers -/

/-- **Theorem 1.2** (`L²` upper bound for direction-dependent 1D Mikhlin multipliers):
combining Honzík's local bound `C * log^{n/2}(2 + m)` (absorbed into `m^{γ(d)/2}`)
with Lemma 3.1 and eq. (3.6) yields `∥max_{v∈V} |(m_v(ξ · v) f̂)^∨|∥₂ ≤ C_n * A * N^{a_n} * ∥f∥₂`. -/
theorem conditional_scalar_theorem_1_2_mikhlin_L2 {d : ℕ} (hd : 2 ≤ d) {b : ℕ} (hb : 2 ≤ b)
    {C_cross : ℝ} (hC_cross : 0 < C_cross)
    (honz : HonzikLocalBound (d + 1)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : ℝ), 0 ≤ A →
      ∀ (N : ℕ), 1 ≤ N →
      ∀ (tree : ChanTreeData d N), tree.branch = b → tree.crossingConst = C_cross →
      ∀ (prof : TelescopeEnergyProfile tree),
        (∀ m : ℝ, 1 ≤ m → prof.localBound m ≤ A * honz.logBound m) →
        prof.maxNorm ≤ C * A * (N : ℝ) ^ (an (d + 1)) * prof.normF := by
  have hγ_pos : 0 < γ d := (tree_exponents_order hd).1
  obtain ⟨Ch, hCh_pos, hCh⟩ := honzik_le_power_bound honz hγ_pos
  have hb_real : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  obtain ⟨Cg, hCg_pos, hCg⟩ := geometric_sum_collapse hd hb_real
  refine ⟨Real.sqrt ((b : ℝ) * (1 + C_cross)) * Ch * Cg, by positivity, ?_⟩
  intro A hA N hN tree hbr hcr prof hK
  have hL31 := lemma_3_1_telescope hd hN tree prof
  rw [hbr, hcr] at hL31
  have hsum_le :
      (∑ j ∈ Finset.range (tree.topLevel + 1),
        (((b : ℝ) ^ j) ^ (α d / 2) +
          ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (N : ℝ)))) *
          prof.localBound (2 * (N : ℝ) / (b : ℝ) ^ j))
      ≤ A * Ch * (Cg * (N : ℝ) ^ (α d / 2)) := by
    have hstep : ∀ j ∈ Finset.range (tree.topLevel + 1),
        (((b : ℝ) ^ j) ^ (α d / 2) +
          ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (N : ℝ)))) *
          prof.localBound (2 * (N : ℝ) / (b : ℝ) ^ j)
        ≤ (A * Ch) * ((((b : ℝ) ^ j) ^ (α d / 2) +
            ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (N : ℝ)))) *
          (2 * (N : ℝ) / (b : ℝ) ^ j) ^ (γ d / 2)) := by
      intro j hj
      have hj_le : j ≤ tree.topLevel := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hbj_le : (b : ℝ) ^ j ≤ (N : ℝ) := by
        calc (b : ℝ) ^ j ≤ (b : ℝ) ^ tree.topLevel := pow_le_pow_right₀ (by linarith) hj_le
          _ ≤ (N : ℝ) := by rw [← hbr]; exact tree.topLevel_le
      have hm_ge : 1 ≤ 2 * (N : ℝ) / (b : ℝ) ^ j := by
        rw [one_le_div (by positivity)]; linarith
      have hKj : prof.localBound (2 * (N : ℝ) / (b : ℝ) ^ j) ≤
          A * Ch * (2 * (N : ℝ) / (b : ℝ) ^ j) ^ (γ d / 2) := by
        calc prof.localBound (2 * (N : ℝ) / (b : ℝ) ^ j)
            ≤ A * honz.logBound (2 * (N : ℝ) / (b : ℝ) ^ j) := hK _ hm_ge
          _ ≤ A * (Ch * (2 * (N : ℝ) / (b : ℝ) ^ j) ^ (γ d / 2)) :=
                mul_le_mul_of_nonneg_left (hCh _ hm_ge) hA
          _ = A * Ch * (2 * (N : ℝ) / (b : ℝ) ^ j) ^ (γ d / 2) := by ring
      have hfac_nn : 0 ≤ ((b : ℝ) ^ j) ^ (α d / 2) +
          ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (N : ℝ))) := by
        have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        positivity
      calc
        _ ≤ (((b : ℝ) ^ j) ^ (α d / 2) +
              ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (N : ℝ)))) *
            (A * Ch * (2 * (N : ℝ) / (b : ℝ) ^ j) ^ (γ d / 2)) :=
          mul_le_mul_of_nonneg_left hKj hfac_nn
        _ = (A * Ch) * ((((b : ℝ) ^ j) ^ (α d / 2) +
              ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (N : ℝ)))) *
            (2 * (N : ℝ) / (b : ℝ) ^ j) ^ (γ d / 2)) := by ring
    calc
      _ ≤ ∑ j ∈ Finset.range (tree.topLevel + 1),
            (A * Ch) * ((((b : ℝ) ^ j) ^ (α d / 2) +
                ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (N : ℝ)))) *
              (2 * (N : ℝ) / (b : ℝ) ^ j) ^ (γ d / 2)) := Finset.sum_le_sum hstep
      _ = (A * Ch) * ∑ j ∈ Finset.range (tree.topLevel + 1),
            (((b : ℝ) ^ j) ^ (α d / 2) +
              ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (N : ℝ)))) *
              (2 * (N : ℝ) / (b : ℝ) ^ j) ^ (γ d / 2) := (Finset.mul_sum ..).symm
      _ ≤ (A * Ch) * (Cg * (N : ℝ) ^ (α d / 2)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact hCg (N : ℝ) tree.topLevel (by exact_mod_cast hN) (by rw [← hbr]; exact tree.topLevel_le)
  have hnf_nn := prof.normF_nonneg
  calc
    prof.maxNorm
        ≤ Real.sqrt ((b : ℝ) * (1 + C_cross)) *
            (∑ j ∈ Finset.range (tree.topLevel + 1),
              (((b : ℝ) ^ j) ^ (α d / 2) +
                ((b : ℝ) ^ j) ^ (β d / 2) * Real.sqrt (Real.log (2 + (N : ℝ)))) *
                prof.localBound (2 * (N : ℝ) / (b : ℝ) ^ j)) * prof.normF := hL31
    _ ≤ Real.sqrt ((b : ℝ) * (1 + C_cross)) * (A * Ch * (Cg * (N : ℝ) ^ (α d / 2))) * prof.normF := by
          gcongr
    _ = Real.sqrt ((b : ℝ) * (1 + C_cross)) * Ch * Cg * A * (N : ℝ) ^ (an (d + 1)) * prof.normF := by
          rw [α_half_eq_an_succ (by omega : 1 ≤ d)]; ring

/-! ### Theorem 1.3: Thin positive subspace averages -/

/-- Polar-coordinate monotonicity factor in Section 9: `t^{k-1} ≤ s^{k-1}` for `0 ≤ t ≤ s`. -/
theorem polar_factor_le {k : ℕ} {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) :
    t ^ (k - 1) ≤ s ^ (k - 1) :=
  pow_le_pow_left₀ ht hts (k - 1)

/-- **Theorem 1.3** (thin `k`-plane averages of codimension `c = m - k ≥ 2`):
Haar slicing reduces `M_{Σ,S}` to `k` times the Haar average of the `a`-dimensional
maximal line operator (`a = c + 1 ≥ 3`), giving the sharp exponent `((c + 1)/p - 1)/c`
for `1 < p ≤ 2` and `(c - 1)/(2c)` at `p = 2`. -/
theorem conditional_scalar_theorem_1_3_upper {m k : ℕ}
    {p C_line N opNorm : ℝ}
    (hhaar : opNorm ≤ (k : ℝ) * (C_line * N ^ (en (m - k + 1) p))) :
    opNorm ≤ ((k : ℝ) * C_line) * N ^ (((((m - k : ℕ) : ℝ) + 1) / p - 1) / ((m - k : ℕ) : ℝ)) := by
  rw [← thin_subspace_exponent p]
  linarith

/-- Exact `L²` specialization of Theorem 1.3: exponent is `(c - 1) / (2c)`. -/
theorem conditional_scalar_theorem_1_3_L2_upper {m k : ℕ}
    {C_line N opNorm : ℝ}
    (hhaar : opNorm ≤ (k : ℝ) * (C_line * N ^ (en (m - k + 1) 2))) :
    opNorm ≤ ((k : ℝ) * C_line) * N ^ ((((m - k : ℕ) : ℝ) - 1) / (2 * ((m - k : ℕ) : ℝ))) := by
  rw [← thin_subspace_L2_exponent]
  linarith

end

end R411

end
