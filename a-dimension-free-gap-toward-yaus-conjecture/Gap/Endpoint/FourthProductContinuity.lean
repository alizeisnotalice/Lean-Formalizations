module

public import Gap.Endpoint.BoundedFourthGradientGraph

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection
open scoped ContDiff ENNReal NNReal Topology

variable {Ω E F G : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] {μ : Measure Ω}

instance holderFourFourTwo : ENNReal.HolderTriple (4:ℝ≥0∞) 4 2 := ⟨by
  have h : ((4:ℝ≥0)⁻¹)+((4:ℝ≥0)⁻¹) = ((2:ℝ≥0)⁻¹) := by
    apply NNReal.eq
    norm_num
  have hh := congrArg (fun x : ℝ≥0 => (x:ℝ≥0∞)) h
  simpa only [ENNReal.coe_add,ENNReal.coe_inv (by norm_num : (4:ℝ≥0) ≠ 0),
    ENNReal.coe_inv_two,ENNReal.coe_ofNat] using hh⟩
instance fourthLpNormedFact : Fact ((1:ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

theorem tendsto_toLp_of_norm_fourth_difference {f : ℕ → Ω → E} {g : Ω → E}
    (hf : ∀ j,MemLp (f j) 4 μ) (hg : MemLp g 4 μ)
    (h : Tendsto (fun j => ∫ x,‖f j x-g x‖^4 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => (hf j).toLp _) atTop (𝓝 (hg.toLp _)) := by
  have hEq (j : ℕ) : ‖(hf j).toLp (f j) - hg.toLp g‖^4 =
      ∫ x,‖f j x-g x‖^4 ∂μ := by
    apply lp_norm_fourth_eq_of_ae
    filter_upwards [(hf j).coeFn_toLp,hg.coeFn_toLp,Lp.coeFn_sub ((hf j).toLp _) (hg.toLp _)] with x hx hy hz
    rw [hz,Pi.sub_apply,hx,hy]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hh := (Real.continuous_rpow_const (q := (4:ℝ)⁻¹) (by norm_num)).tendsto 0 |>.comp h
  have hRoot (j : ℕ) :
      (∫ x,‖f j x-g x‖^4 ∂μ)^((4:ℝ)⁻¹) = ‖(hf j).toLp (f j)-hg.toLp g‖ := by
    rw [← hEq,← Real.rpow_natCast,← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [Real.zero_rpow (by norm_num : (4:ℝ)⁻¹ ≠ 0)] at hh
  exact hh.congr hRoot

def fourthProduct (B : E → F → G) (C : ℝ≥0) (hB : Continuous B.uncurry)
    (hnorm : ∀ e f, ‖B e f‖ ≤ C*‖e‖*‖f‖) (u : Lp E 4 μ) (v : Lp F 4 μ) : Lp G 2 μ :=
  (MemLp.of_bilin B C (Lp.memLp u) (Lp.memLp v) hB
    (Eventually.of_forall fun x => by exact_mod_cast hnorm (u x) (v x))).toLp _

theorem fourthProduct_ae (B : E → F → G) (C : ℝ≥0) (hB : Continuous B.uncurry)
    (hnorm : ∀ e f, ‖B e f‖ ≤ C*‖e‖*‖f‖) (u : Lp E 4 μ) (v : Lp F 4 μ) :
    fourthProduct B C hB hnorm u v =ᵐ[μ] fun x => B (u x) (v x) := MemLp.coeFn_toLp _

theorem fourthProduct_norm (B : E → F → G) (C : ℝ≥0) (hB : Continuous B.uncurry)
    (hnorm : ∀ e f, ‖B e f‖ ≤ C*‖e‖*‖f‖) (u : Lp E 4 μ) (v : Lp F 4 μ) :
    ‖fourthProduct B C hB hnorm u v‖ ≤ C*‖u‖*‖v‖ := by
  simp only [Lp.norm_def]
  rw [eLpNorm_congr_ae (fourthProduct_ae B C hB hnorm u v)]
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 4) (q := 4) (r := 2) B C hB
    (Lp.aestronglyMeasurable u) (Lp.aestronglyMeasurable v)
    (Eventually.of_forall fun x => hnorm (u x) (v x))
  have htop : (C:ℝ≥0∞)*eLpNorm u 4 μ*eLpNorm v 4 μ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.memLp u).eLpNorm_ne_top)
      (Lp.memLp v).eLpNorm_ne_top
  exact (ENNReal.toReal_mono htop h).trans_eq (by simp only [ENNReal.toReal_mul, ENNReal.coe_toReal])

theorem fourthProduct_tendsto (B : E → F → G) (C : ℝ≥0) (hB : Continuous B.uncurry)
    (hnorm : ∀ e f, ‖B e f‖ ≤ C*‖e‖*‖f‖)
    (hsub₁ : ∀ x y z, B (x-y) z=B x z-B y z)
    (hsub₂ : ∀ x y z, B x (y-z)=B x y-B x z)
    {u : ℕ → Lp E 4 μ} {v : ℕ → Lp F 4 μ} {a : Lp E 4 μ} {b : Lp F 4 μ}
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun j => fourthProduct B C hB hnorm (u j) (v j)) atTop
      (𝓝 (fourthProduct B C hB hnorm a b)) := by
  let P := fourthProduct (μ := μ) B C hB hnorm
  have hsplit (j : ℕ) : P (u j) (v j)-P a b = P (u j-a) (v j)+P a (v j-b) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (P (u j) (v j)) (P a b),
      Lp.coeFn_add (P (u j-a) (v j)) (P a (v j-b)),
      fourthProduct_ae B C hB hnorm (u j) (v j),fourthProduct_ae B C hB hnorm a b,
      fourthProduct_ae B C hB hnorm (u j-a) (v j),fourthProduct_ae B C hB hnorm a (v j-b),
      Lp.coeFn_sub (u j) a,Lp.coeFn_sub (v j) b] with x h1 h2 h3 h4 h5 h6 h7 h8
    change (P (u j) (v j)-P a b) x = (P (u j-a) (v j)+P a (v j-b)) x
    rw [h1,h2,Pi.sub_apply,Pi.add_apply,h3,h4,h5,h6,h7,h8,Pi.sub_apply,Pi.sub_apply,hsub₁,hsub₂]
    abel
  have hTop : Tendsto (fun j => ((C:ℝ)*‖u j-a‖*‖v j‖)+((C:ℝ)*‖a‖*‖v j-b‖)) atTop (𝓝 0) := by
    have hU := tendsto_iff_norm_sub_tendsto_zero.mp hu
    have hV := tendsto_iff_norm_sub_tendsto_zero.mp hv
    simpa only [mul_zero,zero_mul,zero_add] using
      (((hU.const_mul (C:ℝ)).mul hv.norm).add (hV.const_mul ((C:ℝ)*‖a‖)))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hTop
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add
    (fourthProduct_norm B C hB hnorm (u j-a) (v j))
    (fourthProduct_norm B C hB hnorm a (v j-b)))

end YauGap.Endpoint
