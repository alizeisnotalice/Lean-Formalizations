module
public import R532.ActualWWSparseShadingArea

@[expose] public section
namespace R532
open Set Finset Filter MeasureTheory Metric
open scoped Classical Topology BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 5000000

/-- Actual row shade given by its occupied grid labels, retaining an
actual physical center for every disk. No uniform row size assumption. -/
def wwGridRowShade (δ:ℝ)(L:Finset (ℤ×ℤ))(w:(ℤ×ℤ) → ℂ):Set ℂ:=
  ⋃a∈L,ball (w a) δ

theorem wwGridRowShade_ne_top (δ:ℝ)(L:Finset (ℤ×ℤ))(w:(ℤ×ℤ) → ℂ):
    (volume:Measure ℂ) (wwGridRowShade δ L w)≠⊤:=by
  unfold wwGridRowShade
  apply measure_biUnion_ne_top L.finite_toSet
  intro a ha
  rw [Complex.volume_ball]
  finiteness

theorem wwGridRowShade_area_upper {δ:ℝ}(hδ:0 < δ)(L:Finset (ℤ×ℤ))(w:(ℤ×ℤ) → ℂ):
    (volume:Measure ℂ).real (wwGridRowShade δ L w) ≤ Real.pi*δ^2*(L.card:ℝ):=by
  unfold wwGridRowShade
  calc
    _ ≤ ∑a∈L,(volume:Measure ℂ).real (ball (w a) δ):=measureReal_biUnion_finset_le L _
    _=_:=by simp_rw [Measure.real,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hδ.le];simp [mul_comm]

/-- True coarse physical shading concentration implies at least half
the occupied-cell pairs are separated in the horizontal coordinate.
Using 9 physical cell colors avoids assuming disk disjointness in the
row. This is the actual small-row WW two-ends substitute. -/
theorem ww_actual_grid_pairs_from_coarse_area {δ κ β C:ℝ}
    (hδ:0 < δ)(hδ1:δ ≤ 1)(hκ:0 < κ)(hκ1:κ ≤ 1)(hC:0 ≤ C)(hβ:0 ≤ β)
    {z:ℝ×ℝ}(hz:0 ≤ z.2∧z.2 ≤ 1)
    (L:Finset (ℤ×ℤ))(w:(ℤ×ℤ) → ℂ)
    (hCell:∀a∈L,wwPlaneCell δ a (w a))
    (hLine:∀a∈L,(w a).im=z.1-z.2*(w a).re)
    (hCoarse:∀a∈L,(volume:Measure ℂ).real
      (wwGridRowShade δ L w∩ball (w a) (4*δ^κ)) ≤ 
      C*(4*δ^κ)^β*(volume:Measure ℂ).real (wwGridRowShade δ L w))
    (hSmall:9*C*(4*δ^κ)^β ≤ 1/2):
    ∀a∈L,((L.filter (fun b=> |δ*a.1-δ*b.1| ≤ δ^κ/2)).card:ℝ) ≤ (L.card:ℝ)/2:=by
  intro a ha
  let R:=δ^κ
  have hR:0 < R:=by dsimp[R];positivity
  have hδR:δ ≤ R:=by
    have H:=Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hκ1
    simpa only [Real.rpow_one,R] using H
  let Q:=L.filter (fun b=> |δ*a.1-δ*b.1| ≤ R/2)
  let Y:=wwGridRowShade δ L w
  let E:=Y∩ball (w a) (4*R)
  have hES:(volume:Measure ℂ) E≠⊤:=
    ne_top_of_le_ne_top (wwGridRowShade_ne_top δ L w) (measure_mono inter_subset_left)
  have hDisk:∀b∈Q,ball (w b) δ⊆E:=by
    intro b hb u hu
    obtain ⟨hbL,hbA⟩:=Finset.mem_filter.mp hb
    have hCa:=hCell a ha
    have hCb:=hCell b hbL
    have hX:|(w b).re-(w a).re| ≤ R/2+δ:=by
      obtain ⟨h1,h2⟩:=abs_le.mp hbA
      exact abs_le.mpr ⟨by linarith [hCa.2.1,hCb.1],by linarith [hCb.2.1,hCa.1]⟩
    have hY:|(w b).im-(w a).im| ≤ R/2+δ:=by
      rw [hLine b hbL,hLine a ha,show z.1-z.2*(w b).re-(z.1-z.2*(w a).re)=
        -z.2*((w b).re-(w a).re) by ring,abs_mul,abs_neg,abs_of_nonneg hz.1]
      exact (mul_le_mul hz.2 hX (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hD:dist (w b) (w a) ≤ R+2*δ:=by
      rw [dist_eq_norm]
      have H:=Complex.norm_le_abs_re_add_abs_im (w b-w a)
      rw [Complex.sub_re,Complex.sub_im] at H
      exact H.trans (by linarith)
    refine ⟨Set.mem_iUnion₂.mpr ⟨b,hbL,hu⟩,?_⟩
    apply mem_ball.mpr
    linarith [dist_triangle u (w b) (w a),mem_ball.mp hu]
  have hArea:=ww_actual_grid_area_lower hδ Q w (fun b hb=> hCell b (Finset.mem_filter.mp hb).1) E hES hDisk
  have H:=hArea.trans (hCoarse a ha)
  have hY:=wwGridRowShade_area_upper hδ L w
  have H':Real.pi*δ^2*(Q.card:ℝ)/9 ≤ C*(4*R)^β*(Real.pi*δ^2*(L.card:ℝ)):=
    H.trans (mul_le_mul_of_nonneg_left hY (by positivity))
  have hLo:Real.pi*δ^2*((Q.card:ℝ)/9) ≤ Real.pi*δ^2*(C*(4*R)^β*(L.card:ℝ)):=by
    nlinarith only [H']
  have hCanc:=le_of_mul_le_mul_left hLo (by positivity : 0 < Real.pi*δ^2)
  have hSM:=mul_le_mul_of_nonneg_right hSmall (Nat.cast_nonneg (α:=ℝ) L.card)
  change (Q.card:ℝ) ≤ _
  nlinarith only [hCanc,hSM]

/-- Explicit numerical cutoff for the true coarse-spacing condition
C <=delta^(-2 kappa²), beta > 2 kappa. The 9 grid colors and actual
physical radius expansion are harmless uniformly at small delta. -/
theorem ww_actual_coarse_pair_cutoff {κ β:ℝ}(hκ:0 < κ)(hβ:2*κ < β):
    ∃δ₀:ℝ,0 < δ₀∧∀δ C:ℝ,0 < δ → δ ≤ δ₀ → C ≤ δ^(-2*κ^2) → 9*C*(4*δ^κ)^β ≤ 1/2:=by
  have hβp:0 < β:=by linarith
  let τ:=κ*β-2*κ^2
  have hτ:0 < τ:=by dsimp[τ];nlinarith [mul_pos hκ (sub_pos.mpr hβ)]
  let D:=1/(18*(4:ℝ)^β)
  have hD:0 < D:=by dsimp[D];positivity
  let δ₀:=D^(1/τ)
  have hδ₀:0 < δ₀:=by dsimp[δ₀];positivity
  refine ⟨δ₀,hδ₀,?_⟩
  intro δ C hδ hδD hC
  have H:δ^τ ≤ D:=by
    calc
      _ ≤ δ₀^τ:=Real.rpow_le_rpow hδ.le hδD hτ.le
      _=_:=by dsimp[δ₀];rw [←Real.rpow_mul hD.le,div_mul_cancel₀ _ hτ.ne',Real.rpow_one]
  calc
    _ ≤ 9*δ^(-2*κ^2)*(4*δ^κ)^β:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by norm_num)) (Real.rpow_nonneg (by positivity) _)
    _=9*(4:ℝ)^β*δ^τ:=by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (Real.rpow_nonneg hδ.le _),←Real.rpow_mul hδ.le]
      rw [show 9*δ^(-2*κ^2)*(4^β*δ^(κ*β))=9*4^β*(δ^(-2*κ^2)*δ^(κ*β)) by ring,←Real.rpow_add hδ]
      congr 2;dsimp[τ];ring
    _ ≤ 9*(4:ℝ)^β*D:=mul_le_mul_of_nonneg_left H (by positivity)
    _=_:=by dsimp[D];field_simp [(Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 4) β).ne'];ring

end
end R532
