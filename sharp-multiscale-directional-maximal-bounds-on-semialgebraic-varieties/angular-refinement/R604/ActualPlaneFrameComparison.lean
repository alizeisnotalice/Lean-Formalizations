module
public import R604.ActualPlaneArbitraryFrame
public import R604.ActualPlaneFiniteBounds
public import R604.ActualGroupTheorem21

@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter
open scoped ENNReal Classical InnerProductSpace
noncomputable section

theorem planeBall_subset_radiusBox {d:ℕ}{R:ℝ}:
    ball (0:Ambient d) R⊆groupRadiusBox (fun _:Fin d=>R):=by
  intro t ht i
  have hN:‖t‖<R:=by simpa [Metric.mem_ball,dist_zero_right] using ht
  exact abs_le.mp ((PiLp.norm_apply_le t i).trans (le_of_lt hN))

theorem groupRadiusVolume_const {d:ℕ}(R:ℝ)(hR:0<R):
    groupRadiusVolume (fun _:Fin d=>R)=(2:ℝ≥0∞)^d*(ENNReal.ofReal R)^d:=by
  simp [groupRadiusVolume,ENNReal.ofReal_mul (by positivity:0≤(2:ℝ)),mul_pow]

/-- Actual normalized Hausdorff ball integral is dominated by the
genuine product cube average along the same frame. All integrability
requirements concern the actual L² input on its almost-everywhere
good slices, not an artificial bounded/smooth input. -/
theorem actual_plane_frame_average_le {n d:ℕ}(P:PlaneMatrix n)(hP:IsPlaneProjection d P)
    (v:Fin d→Ambient n)(hv:Orthonormal ℝ v)(hV:∀i,v i∈planeRange P)
    {R:ℝ}(hR:0<R)(f:Ambient n→ℂ)(hf:Measurable f)(x:Ambient n)
    (hI:IntegrableOn (groupShiftNorm v f x) (groupRadiusBox (fun _:Fin d=>R))):
    ENNReal.ofReal (planeAverage d P R f x)≤
      (2:ℝ≥0∞)^d*ENNReal.ofReal (groupAverage v (fun _=>R) f x):=by
  rw [actualPlaneAverage_arbitrary_frame P hP v hv hV,groupAverage_eq_radiusAvg v _ (fun _=>hR) f hf x hI]
  change ENNReal.ofReal ((R^d)⁻¹*∫t in ball (0:Ambient d) R,groupShiftNorm v f x t)≤_
  have hIb:=hI.mono_set planeBall_subset_radiusBox
  rw [ENNReal.ofReal_mul (by positivity),ofReal_integral_eq_lintegral_ofReal hIb (Filter.Eventually.of_forall fun _=>norm_nonneg _)]
  have hSub:(∫⁻t in ball (0:Ambient d) R,ENNReal.ofReal (groupShiftNorm v f x t))≤
      ∫⁻t in groupRadiusBox (fun _:Fin d=>R),ENNReal.ofReal (groupShiftNorm v f x t):=
    lintegral_mono_set planeBall_subset_radiusBox
  apply (mul_le_mul' le_rfl hSub).trans
  unfold groupRadiusAvg
  rw [groupRadiusVolume_const R hR,ENNReal.ofReal_inv_of_pos (pow_pos hR _),ENNReal.ofReal_pow hR.le,
    div_eq_mul_inv,ENNReal.mul_inv (Or.inl (by positivity:(2:ℝ≥0∞)^d≠0)) (Or.inl (ENNReal.pow_ne_top (by norm_num)))]
  let H:ℝ≥0∞:=∫⁻t in groupRadiusBox (fun _:Fin d=>R),ENNReal.ofReal (groupShiftNorm v f x t)
  change ((ENNReal.ofReal R)^d)⁻¹*H≤(2:ℝ≥0∞)^d*(H*(((2:ℝ≥0∞)^d)⁻¹*((ENNReal.ofReal R)^d)⁻¹))
  rw [show (2:ℝ≥0∞)^d*(H*(((2:ℝ≥0∞)^d)⁻¹*((ENNReal.ofReal R)^d)⁻¹))=
    ((2:ℝ≥0∞)^d*((2:ℝ≥0∞)^d)⁻¹)*(((ENNReal.ofReal R)^d)⁻¹*H) by ac_rfl,
    ENNReal.mul_inv_cancel (by positivity:(2:ℝ≥0∞)^d≠0) (ENNReal.pow_ne_top (by norm_num)),one_mul]

theorem actual_plane_finite_frame_majorant {n d:ℕ}(E:Finset (PlaneMatrix n))
    (hE:∀P∈E,IsPlaneProjection d P)(f:Ambient n→ℂ)(hf:Measurable f)
    (hFin:(∫⁻x,ENNReal.ofReal (‖f x‖^2)∂volume)≠⊤):
    ∀ᵐx:Ambient n∂volume,planeMaximal d E f x≤
      (2:ℝ≥0∞)^d*groupMaximal (E.image flattenPlane) (actualPlaneGroupVectors n d) f x:=by
  have hAll:∀ᵐx:Ambient n∂volume,∀P∈E,∀r:Fin d→ℝ,(∀i,0<r i)→
      IntegrableOn (groupShiftNorm (actualPlaneGroupVectors n d (flattenPlane P)) f x) (groupRadiusBox r):=
    (ae_ball_iff E.finite_toSet.countable).mpr (fun P _=>groupLocal_integrable _ f hf hFin)
  filter_upwards [hAll] with x hX
  unfold planeMaximal
  refine iSup₂_le fun P hP=>iSup₂_le fun R hR=>?_
  obtain ⟨hv,hV⟩:=actualPlaneGroupVectors_spec P (hE P hP)
  refine (actual_plane_frame_average_le P (hE P hP) _ hv hV hR f hf x (hX P hP _ (fun _=>hR))).trans ?_
  apply mul_le_mul' le_rfl
  unfold groupMaximal
  exact le_iSup_of_le (flattenPlane P) (le_iSup_of_le (Finset.mem_image.mpr ⟨P,hP,rfl⟩)
    (le_iSup_of_le (fun _:Fin d=>R) (le_iSup_of_le (fun _=>hR) le_rfl)))

end
end R604
