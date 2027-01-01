module
public import R604.ActualCurveDyadicPointwise
public import Mathlib.Data.Nat.Log

@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section

/-- Actual full binary-tree estimate on a prepared fiber: all
directions jointly, all countable positive radii, and the literal
orthogonal frequency projections with true multiplicity. -/
theorem actual_prepared_curve_smooth_tree (n s m:ℕ):
    ∃C:ℝ≥0∞,C≠⊤∧∀{a c:ℝ}(D:Fin s→FiberChainData (n+1) a c) (hac:a<c)
      (hm:∀i,(D i).b<m) {N:ℕ} (t:Fin N→ℝ) (ht:StrictMono t) (hT:∀i,t i∈Ioo a c)
      (h:ℕ) (hN:N≤2^h) (f:AmbientL2 (n+1)),
      (∫⁻x,(smoothGroupMaxRat (Finset.univ.image t) (curveDirections D) f x)^2∂volume)≤
        C*((h+1:ℕ):ℝ≥0∞)^2*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨C,hC,H⟩:=actual_curve_local_comparison n s m
  let B:ℝ:=1+2*(s:ℝ)*m^2
  let A:ℝ≥0∞:=C*ENNReal.ofReal B
  refine ⟨A,by dsimp [A];finiteness,fun D hac hm N t ht hT h hN f=>?_⟩
  have hLevel:∀k≤h,(∫⁻x,curveLevelSq D hac t h k f x∂volume)≤A*ENNReal.ofReal ‖f‖^2:=by
    intro k hk
    unfold curveLevelSq
    rw [lintegral_finsetSum _ (fun q _=>(smoothGroupMaxRat_measurable _ _ _).pow_const 2)]
    have hLocal:=fun q hq=>H D hac hm (curveNodeLower_le_upper ht hq)
      (curveNodeLabels t k q) (fun z hz=>curveNodeLabels_interval ht hz)
      (curveNodeInput D hac t h k q f) (curveNodeInput_projection_zero D hac ht h k q hq f)
    apply (Finset.sum_le_sum hLocal).trans
    rw [←Finset.mul_sum]
    have hE:=curveNodeInput_level_energy D hac hm ht hT h k hN hk f
    have H':(∑q∈curveLevelNodes N k,ENNReal.ofReal ‖curveNodeInput D hac t h k q f‖^2)≤
      ENNReal.ofReal B*ENNReal.ofReal ‖f‖^2:=by
      have h':=ENNReal.ofReal_le_ofReal hE
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _),ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (norm_nonneg _)] at h'
      simp only [ENNReal.ofReal_pow (norm_nonneg _)] at h'
      exact h'
    exact (mul_le_mul' le_rfl H').trans_eq (by simp [A,mul_assoc])
  apply (lintegral_mono_ae (curveDyadic_pointwise D hac t h f)).trans
  rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun k _=>curveLevelSq_measurable D hac t h k f)),
    lintegral_finsetSum _ (fun k _=>curveLevelSq_measurable D hac t h k f)]
  calc
    _≤((h+1:ℕ):ℝ≥0∞)*∑k∈Finset.range (h+1),A*ENNReal.ofReal ‖f‖^2:=
      mul_le_mul' le_rfl (Finset.sum_le_sum (fun k hk=>hLevel k (by have h:=Finset.mem_range.mp hk;omega)))
    _=_:=by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,pow_two]
      simp only [pow_two];ac_rfl

theorem actual_prepared_curve_hard_tree (n s m:ℕ):
    ∃C:ℝ≥0∞,C≠⊤∧∀{a c:ℝ}(D:Fin s→FiberChainData (n+1) a c) (hac:a<c)
      (hm:∀i,(D i).b<m) {N:ℕ} (t:Fin N→ℝ) (ht:StrictMono t) (hT:∀i,t i∈Ioo a c)
      (h:ℕ) (hN:N≤2^h) (f:AmbientL2 (n+1)),
      (∫⁻x,(groupMaximal (Finset.univ.image t) (curveDirections D) f x)^2∂volume)≤
        C*((h+1:ℕ):ℝ≥0∞)^2*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨C,hC,H⟩:=actual_prepared_curve_smooth_tree n s m
  obtain ⟨b,B,hb,hB,HB⟩:=actual_smooth_reduction n s
  let c:=ENNReal.ofReal b
  have hc:c≠0:=(ENNReal.ofReal_pos.mpr hb).ne'
  have hc':c≠⊤:=ENNReal.ofReal_ne_top
  refine ⟨c⁻¹^2*C,by have :=ENNReal.inv_ne_top.mpr hc;finiteness,fun D hac hm N t ht hT h hN f=>?_⟩
  have hAE:∀ᵐx:Ambient (n+1)∂volume,
      groupMaximal (Finset.univ.image t) (curveDirections D) f x≤
        c⁻¹*smoothGroupMaxRat (Finset.univ.image t) (curveDirections D) (ambientAbsLp f) x:=by
    filter_upwards [HB (Finset.univ.image t) (curveDirections D) f] with x hx
    have he:=mul_le_mul' (a:=c⁻¹) le_rfl hx.1
    rw [←mul_assoc,ENNReal.inv_mul_cancel hc hc',one_mul] at he
    exact he
  apply (lintegral_mono_ae (hAE.mono (fun _ h=>pow_le_pow_left' h 2))).trans
  simp only [mul_pow]
  rw [lintegral_const_mul _ ((smoothGroupMaxRat_measurable _ _ _).pow_const 2)]
  apply (mul_le_mul' le_rfl (H D hac hm t ht hT h hN (ambientAbsLp f))).trans_eq
  rw [ambientAbsLp_norm]
  simp only [pow_two];ac_rfl

end
end R604
