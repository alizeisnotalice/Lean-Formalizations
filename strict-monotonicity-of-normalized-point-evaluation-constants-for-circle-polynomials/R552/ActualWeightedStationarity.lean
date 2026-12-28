module
public import R552.ActualDiskAnalyticPower
public import R552.ActualPowerVariationCore
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate RealInnerProductSpace

theorem actual_norm_power_line_nonzero {p : ℝ} (x v : ℂ) {t : ℝ} (ht : x+(t:ℂ)*v≠0) :
    HasDerivAt (fun s : ℝ => ‖x+(s:ℂ)*v‖^p) (powerVariation p (x+(t:ℂ)*v) v) t := by
  have hl : HasDerivAt (fun s : ℝ => x+(s:ℂ)*v) v t := by
    have H := (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const v)
    convert H using 1 <;> first | rfl | simp [Complex.real_smul,zero_add,one_smul]
  let z := x+(t:ℂ)*v
  have hF : HasFDerivAt (fun y:ℂ=>‖y‖^p) ((p*‖z‖^(p-2)) • innerSL ℝ z) z := by
    apply HasStrictFDerivAt.hasFDerivAt
    convert (hasStrictFDerivAt_norm_sq z).rpow_const (p:=p/2) (by simp [z,ht]) using 0
    simp_rw [← Real.rpow_natCast_mul (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    ring_nf
  exact hF.comp_hasDerivAt t hl

/-- A compact-root-free normalized polynomial allows all positive exponents;
    local division is uniform on the actual unit circle. -/
theorem actual_weighted_stationarity_real {n : ℕ} {p r : ℝ} (hp : 0<p)
    (hr0 : 0<r) (hr1 : r<1) (A B : Polynomial ℂ) (hAd : A.natDegree≤n) (hA0 : A.eval 0=1)
    (hBd : B.natDegree≤n) (hB0 : B.eval 0=0)
    (hmin : ∀ D : Polynomial ℂ,D.natDegree≤n→D.eval 0=1→
      diskWeightedObjective n p r A≤diskWeightedObjective n p r D)
    (hfree : ∀ z : ℂ,‖z‖≤1→A.eval z≠0) :
    (∫ x : CirclePoint,powerVariation p (A.eval (AddCircle.toCircle x:ℂ))
      (B.eval (AddCircle.toCircle x:ℂ))/‖1-(r:ℂ)*(AddCircle.toCircle x:ℂ)‖^((n:ℝ)*p+2)
      ∂circleProbability)=0 := by
  let z (x : CirclePoint) : ℂ := AddCircle.toCircle x
  let a (x : CirclePoint) := A.eval (z x)
  let b (x : CirclePoint) := B.eval (z x)
  let d (x : CirclePoint) := ‖1-(r:ℂ)*z x‖^((n:ℝ)*p+2)
  have hz : Continuous z := continuous_induced_dom.comp AddCircle.continuous_toCircle
  have ha : Continuous a := A.continuous.comp hz
  have hb : Continuous b := B.continuous.comp hz
  have hd0 (x : CirclePoint) : 0<d x := Real.rpow_pos_of_pos
    (norm_pos_iff.mpr (diskMobius_den_ne hr0 hr1 (Circle.norm_coe _).le)) _
  have hd : Continuous d := ((continuous_const.sub (continuous_const.mul hz)).norm.rpow_const
    (fun _ => Or.inr (by positivity)))
  obtain ⟨x₀,_,hlo⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty : (Set.univ : Set CirclePoint).Nonempty)
    ha.norm.continuousOn
  have hAlo : 0<‖a x₀‖ := norm_pos_iff.mpr (hfree (z x₀) (Circle.norm_coe _).le)
  obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image hb.norm.continuousOn
  let ε := ‖a x₀‖/(2*(|C|+1))
  have hε : 0<ε := by positivity
  let J : Set ℝ := Icc (-ε) ε
  have hJ : J∈𝓝 (0:ℝ) := Icc_mem_nhds (neg_lt_zero.mpr hε) hε
  have hnon (t : ℝ) (ht : t∈J) (x : CirclePoint) : a x+(t:ℂ)*b x≠0 := by
    have h1 : ‖a x₀‖≤‖a x‖ := hlo (Set.mem_univ x)
    have h2 : ‖b x‖≤|C|+1 := by
      have := hC ⟨x,mem_univ _,rfl⟩
      exact (this.trans (le_abs_self C)).trans (by linarith)
    have h3 : |t|≤ε := abs_le.mpr ht
    have h4 : ‖(t:ℂ)*b x‖≤‖a x₀‖/2 := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      calc _≤ε*(|C|+1) := mul_le_mul h3 h2 (norm_nonneg _) (by positivity)
        _=_ := by dsimp [ε]; field_simp
    intro h
    have h5 : a x= -(t:ℂ)*b x := by linear_combination h
    rw [h5,norm_mul,norm_neg] at h1
    rw [norm_mul] at h4
    linarith
  let f (t : ℝ) (x : CirclePoint) := ‖a x+(t:ℂ)*b x‖^p/d x
  let g (t : ℝ) (x : CirclePoint) := powerVariation p (a x+(t:ℂ)*b x) (b x)/d x
  have hlin : Continuous (fun q : ℝ × CirclePoint => a q.2+(q.1:ℂ)*b q.2) :=
    (ha.comp continuous_snd).add ((Complex.continuous_ofReal.comp continuous_fst).mul (hb.comp continuous_snd))
  have hf : Continuous (Function.uncurry f) :=
    (hlin.norm.rpow_const (fun _ => Or.inr hp.le)).div (hd.comp continuous_snd) (fun q => (hd0 q.2).ne')
  have hg : ContinuousOn (Function.uncurry g) (J ×ˢ (univ:Set CirclePoint)) := by
    unfold g powerVariation Function.uncurry
    apply ContinuousOn.div _ (hd.comp continuous_snd).continuousOn (fun q _ => (hd0 q.2).ne')
    apply ContinuousOn.mul
    · apply ContinuousOn.const_mul
      exact hlin.norm.continuousOn.rpow_const (fun q hq => Or.inl (norm_ne_zero_iff.mpr (hnon q.1 hq.1 q.2)))
    · exact (hlin.inner (hb.comp continuous_snd)).continuousOn
  have hcomp : IsCompact (J ×ˢ (univ:Set CirclePoint)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨K,hK⟩ := hcomp.bddAbove_image hg.norm
  have hgc : Continuous (g 0) := by
    apply continuousOn_univ.mp
    apply hg.comp (continuous_const.prodMk continuous_id).continuousOn
    intro x _
    exact ⟨⟨(neg_nonpos.mpr hε.le),hε.le⟩,mem_univ _⟩
  have hD (t : ℝ) (ht : t∈J) (x : CirclePoint) : HasDerivAt (fun s => f s x) (g t x) t :=
    (actual_norm_power_line_nonzero (p:=p) (a x) (b x) (hnon t ht x)).div_const _
  have hfc (t : ℝ) : Continuous (f t) := hf.comp (continuous_const.prodMk continuous_id)
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=circleProbability)
    (F:=f) (F':=g) (bound:=fun _ => K) hJ (Eventually.of_forall fun t => (hfc t).aestronglyMeasurable)
    ((hfc 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hgc.aestronglyMeasurable (ae_of_all _ fun x t ht => hK ⟨(t,x),⟨ht,mem_univ _⟩,rfl⟩)
    (integrable_const _) (ae_of_all _ fun x t ht => hD t ht x)).2
  have he (t : ℝ) : (∫ x,f t x ∂circleProbability)=diskWeightedObjective n p r (A+Polynomial.C (t:ℂ)*B) := by
    unfold f diskWeightedObjective
    simp [a,b,z,d,eval_add,eval_mul,eval_C]
  have hlocal : IsLocalMin (fun t : ℝ => ∫ x,f t x ∂circleProbability) 0 := by
    apply Eventually.of_forall
    intro t
    change (∫ x, f 0 x ∂circleProbability)≤∫ x,f t x ∂circleProbability
    rw [he,he]
    simp only [Complex.ofReal_zero,C_0,zero_mul,add_zero]
    have hdeg : (Polynomial.C (t:ℂ)*B).natDegree≤n := (natDegree_mul_le).trans (by simpa only [natDegree_C,zero_add] using hBd)
    exact hmin _ (by simpa using natDegree_add_le_of_le hAd hdeg) (by simp [hA0,hB0])
  simpa [g,a,b,z,d] using hlocal.hasDerivAt_eq_zero H

end R552
