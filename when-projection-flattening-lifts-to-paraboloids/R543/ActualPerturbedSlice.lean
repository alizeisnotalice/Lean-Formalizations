module

public import R543.ActualUniformPerfect

@[expose] public section

namespace R543.Actual
open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace BigOperators Classical Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

def perturbationSize (d:ℕ):ℝ := 1/(2*Real.sqrt (d:ℝ))

theorem perturbationSize_nonneg (d:ℕ):0 ≤ perturbationSize d := by unfold perturbationSize;positivity

theorem perturbationSize_le_half {d:ℕ}(hd:0 < d):perturbationSize d ≤ 1/2 := by
  have hD:1 ≤ (d:ℝ):=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd.ne'
  have hs := Real.sqrt_le_sqrt hD
  rw [Real.sqrt_one] at hs
  have ht:0 < 2*Real.sqrt (d:ℝ):=by positivity
  unfold perturbationSize
  apply (div_le_iff₀ ht).mpr
  linarith

def perturbedRow {d:ℕ}(E:Fin d → ℝ → EVec d)(i:Fin d)(x:ℝ):EVec d :=
  EuclideanSpace.single i x+E i x

theorem perturbedRow_sub {d:ℕ}(E:Fin d → ℝ → EVec d)(i:Fin d)(x y:ℝ):
    perturbedRow E i x-perturbedRow E i y=EuclideanSpace.single i (x-y)+(E i x-E i y) := by
  unfold perturbedRow
  have h : EuclideanSpace.single i (x-y) = EuclideanSpace.single i x - EuclideanSpace.single i y := PiLp.single_sub 2 i
  rw [h]
  abel

theorem perturbedRow_upper {d:ℕ}(hd:0 < d)(E:Fin d → ℝ → EVec d)
    (hE:∀i x y,‖E i x-E i y‖ ≤ perturbationSize d*|x-y|)(i:Fin d)(x y:ℝ) :
    ‖perturbedRow E i x-perturbedRow E i y‖ ≤ 2*|x-y| := by
  rw [perturbedRow_sub]
  refine (norm_add_le _ _).trans ?_
  rw [PiLp.norm_single,Real.norm_eq_abs]
  have h := hE i x y
  nlinarith only [h,mul_le_mul_of_nonneg_right (perturbationSize_le_half hd) (abs_nonneg (x-y)),abs_nonneg (x-y)]

theorem perturbedRow_lower {d:ℕ}(hd:0 < d)(E:Fin d → ℝ → EVec d)
    (hE:∀i x y,‖E i x-E i y‖ ≤ perturbationSize d*|x-y|)(i:Fin d)(x y:ℝ):
    (1/2)*|x-y| ≤ ‖perturbedRow E i x-perturbedRow E i y‖ := by
  rw [perturbedRow_sub]
  have hh:=norm_add_le (EuclideanSpace.single i (x-y)+(E i x-E i y)) (-(E i x-E i y))
  rw [add_neg_cancel_right,norm_neg,PiLp.norm_single,Real.norm_eq_abs] at hh
  have h := hE i x y
  nlinarith only [hh,h,mul_le_mul_of_nonneg_right (perturbationSize_le_half hd) (abs_nonneg (x-y))]

theorem perturbedRow_continuous {d:ℕ}(hd:0 < d)(E:Fin d → ℝ → EVec d)
    (hE:∀i x y,‖E i x-E i y‖ ≤ perturbationSize d*|x-y|)(i:Fin d) :
    Continuous (perturbedRow E i) := by
  have h : LipschitzWith 2 (perturbedRow E i) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,Real.dist_eq]
    exact perturbedRow_upper hd E hE i x y
  exact h.continuous

theorem unit_euclidean_large_coord {n:ℕ}(v:EVec (n+1))(hv:‖v‖=1):
    ∃i:Fin (n+1),1/Real.sqrt ((n+1:ℕ):ℝ) ≤ |v i| := by
  by_contra! h
  let d:=n+1
  have hD:0 < (d:ℝ):=by unfold d;positivity
  have hSpos:=Real.sqrt_pos.mpr hD
  have hs : ∀i:Fin d,(v i)^2<(1/Real.sqrt (d:ℝ))^2 := by
    intro i
    have hi := pow_lt_pow_left₀ (h i) (abs_nonneg (v i)) (by norm_num : 2≠0)
    rw [←sq_abs (v i)]
    exact hi
  have hh := Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) (by simp)
    (fun i _=>hs i)
  rw [←EuclideanSpace.real_norm_sq_eq,hv,one_pow,Finset.sum_const] at hh
  simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have he : (d:ℝ)*(1/Real.sqrt (d:ℝ))^2=1 := by
    rw [div_pow,one_pow,Real.sq_sqrt hD.le]
    field_simp [hD.ne']
  change 1 < (d:ℝ)*(1/Real.sqrt (d:ℝ))^2 at hh
  linarith [he]

theorem perturbedRow_normal_lower {d:ℕ}(hd:0 < d)(E:Fin d → ℝ → EVec d)
    (hE:∀i x y,‖E i x-E i y‖ ≤ perturbationSize d*|x-y|)
    (v:EVec d)(hv:‖v‖=1)(i:Fin d)(hi:1/Real.sqrt (d:ℝ) ≤ |v i|)(x y:ℝ):
    perturbationSize d*|x-y| ≤ |⟪v,perturbedRow E i x-perturbedRow E i y⟫| := by
  rw [perturbedRow_sub,inner_add_right,EuclideanSpace.inner_single_right]
  have hE' : |⟪v,E i x-E i y⟫| ≤ perturbationSize d*|x-y| := by
    have hh:=abs_real_inner_le_norm v (E i x-E i y)
    rw [hv,one_mul] at hh
    exact hh.trans (hE i x y)
  have hLin : 2*perturbationSize d*|x-y| ≤ |(x-y)*v i| := by
    have he:2*perturbationSize d=1/Real.sqrt (d:ℝ) := by
      unfold perturbationSize
      field_simp [Real.sqrt_ne_zero'.mpr (by positivity:(0:ℝ)<d)]
    rw [he,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)
  have hTri := abs_add_le ((x-y)*v i+⟪v,E i x-E i y⟫) (-⟪v,E i x-E i y⟫)
  rw [add_neg_cancel_right,abs_neg] at hTri
  change perturbationSize d*|x-y|≤|(x-y)*v i+⟪v,E i x-E i y⟫|
  nlinarith

/-- Scalar slice of the genuinely perturbed product, enlarged comparison
interval fed through the full slice map. -/
theorem line_perturbation_slice {d:ℕ}(hd:0 < d)(ν:Measure ℝ)
    (r₀ C α:ℝ)(hC:0 ≤ C)(hα:0 < α)(hν:lineWideDecay ν 25 r₀ C α)
    (g:ℝ → EVec d)(hg:Continuous g)
    (hU:∀x y,‖g x-g y‖ ≤ 2*|x-y|)
    (hL:∀x y,(1/2)*|x-y| ≤ ‖g x-g y‖)
    (v:EVec d)(hN:∀x y,perturbationSize d*|x-y| ≤ |⟪v,g x-g y⟫|)
    (b:EVec d)(a r t:ℝ)(hr:0 < r)(hr₀:r ≤ r₀)(ht:0 < t)(ht1:t < 1) :
    ν (g⁻¹' (ball b r∩euclideanSlab v a (t*r))) ≤ 
      ENNReal.ofReal (max C 1*(5*Real.sqrt (d:ℝ)*t)^α)*
        ν (g⁻¹' (ball b (51*r))) := by
  let S:=g⁻¹' (ball b r∩euclideanSlab v a (t*r))
  let T:=g⁻¹' (ball b (51*r))
  by_cases hs:S.Nonempty
  · obtain ⟨x,hx⟩:=hs
    have hBx:dist (g x) b < r:=hx.1
    have hNx:|⟪v,g x⟫ -a| < t*r:=hx.2
    have hT:ball x (25*r) ⊆ T := by
      intro y hy
      have hh:dist y x < 25*r:=hy
      have hu:=hU y x
      rw [Real.dist_eq] at hh
      change dist (g y) b < _
      refine (dist_triangle (g y) (g x) b).trans_lt ?_
      rw [dist_eq_norm]
      linarith
    have hSmall : S ⊆ ball x ((5*Real.sqrt (d:ℝ)*t)*r) := by
      intro y hy
      have hNy:|⟪v,g y⟫ -a| < t*r:=hy.2
      have hD:=hN y x
      rw [inner_sub_right] at hD
      have habs : |⟪v,g y⟫-⟪v,g x⟫|≤|⟪v,g y⟫-a|+|⟪v,g x⟫-a| := by
        have hh := abs_add_le (⟪v,g y⟫-a) (-(⟪v,g x⟫-a))
        rw [abs_neg] at hh
        convert hh using 1 <;> ring
      have hlt:perturbationSize d*|y-x| < 2*t*r:=by linarith
      have hD0:0 < Real.sqrt (d:ℝ):=by exact Real.sqrt_pos.mpr (by exact_mod_cast hd)
      unfold perturbationSize at hlt
      rw [one_div,mul_comm,←div_eq_mul_inv] at hlt
      have hh := (div_lt_iff₀ (show 0 < 2*Real.sqrt (d:ℝ) by positivity)).mp hlt
      change dist y x < _
      rw [Real.dist_eq]
      nlinarith only [hh,mul_pos (mul_pos hD0 ht) hr]
    let ζ:=5*Real.sqrt (d:ℝ)*t
    have hζ:0 < ζ:=by unfold ζ;positivity
    by_cases hζ1:ζ < 1
    · have hh := hν x r hr hr₀ ζ hζ hζ1
      refine (measure_mono hSmall).trans (hh.trans ?_)
      have hC':C*ζ^α ≤ max C 1*ζ^α := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hζ.le _)
      exact mul_le_mul_of_nonneg (ENNReal.ofReal_le_ofReal hC') (measure_mono hT) (by positivity) (by positivity)
    · have hSub : S ⊆ ball x (25*r) := by
        intro y hy
        have hBy:dist (g y) b < r:=hy.1
        have hl:=hL y x
        have htr:=dist_triangle (g y) b (g x)
        rw [dist_comm b (g x),dist_eq_norm (g y) (g x)] at htr
        change dist y x < _
        rw [Real.dist_eq]
        linarith
      refine (measure_mono (hSub.trans hT)).trans ?_
      have hfac:1 ≤ max C 1*ζ^α := by
        have hζα:=Real.one_le_rpow (le_of_not_gt hζ1) hα.le
        nlinarith [mul_le_mul_of_nonneg_left hζα (show 0 ≤ max C 1 by positivity),le_max_right C 1]
      have hfac' : (1:ℝ≥0∞)≤ENNReal.ofReal (max C 1*ζ^α) := by
        rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal hfac
      simpa only [one_mul] using mul_le_mul_left hfac' (ν T)
  · have he:S=∅:=Set.not_nonempty_iff_eq_empty.mp hs
    change ν S ≤ _
    rw [he,measure_empty]
    exact bot_le

end
end R543.Actual
