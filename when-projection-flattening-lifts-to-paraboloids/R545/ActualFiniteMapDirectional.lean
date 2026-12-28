module
public import R545.ActualFiniteJetSpan

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 7000000

def mapSmallExponent (ρ:ℝ) (k:ℕ):ℝ:=finiteOrderExponent ρ (k-2)

theorem mapSmallExponent_pos {ρ:ℝ}(hρ:0 < ρ) (k:ℕ):0 < mapSmallExponent ρ k:=
  finiteOrderExponent_pos hρ _

theorem mapSmallExponent_le {ρ:ℝ}(hρ:0 < ρ){k j:ℕ}(hj:j < k):
    mapSmallExponent ρ k ≤ finiteOrderExponent ρ (j-1):=by
  unfold mapSmallExponent finiteOrderExponent
  apply mul_le_mul_of_nonneg_left _ hρ.le
  rw[←Real.rpow_natCast,←Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
    (by exact_mod_cast (show j-1 ≤ k-2 by omega))

def firstCoordinateJet {d n:ℕ}(F:EVec d → EVec n) (i:Fin d) (x:EVec d):EVec n:=
  fderiv ℝ F x (EuclideanSpace.basisFun (Fin d) ℝ i)

theorem coordJet_first {d n k:ℕ}(F:EVec d → EVec n) (hd:0 < d) (w:CoordWord d k)
    (hw:w.1.val=0) (x:EVec d):
    coordJet F hd w x=firstCoordinateJet F (w.2 ⟨0,by omega⟩) x:=by
  have hl:w.1.val+1=1:=by omega
  conv_lhs => rw[coordJet,hl]
  simp[vectorJet,wordDirections,firstCoordinateJet]

/-- The actual probability of a simultaneous small derivative in any
unit normal is power-small; the printed exponent is uniform in all
geometry of the compact support. -/
theorem actual_finite_map_directional {d n k:ℕ}(hd:0 < d) (hk:2 ≤ k)
    (μ:Measure (EVec d))[IsProbabilityMeasure μ]
    {ell:NNReal}{ρ C r₀:ℝ}(hell:0 < ell) (hρ:0 < ρ) (hC:1 ≤ C) (hr₀:0 < r₀)
    (hpert:∀(e:EVec d),‖e‖=1 → ∀(b:ℝ) (E:EVec d → ℝ),LipschitzWith ell E → 
      ∀(z:EVec d) (r t:ℝ),0 < r → r ≤ r₀ → 0 < t → t < 1 → 
      μ (perturbTube (affinePerturbed e b E) z r (t*r)) ≤ ENNReal.ofReal (C*t^ρ)*μ (ball z (2*r)))
    (F:EVec d → EVec n) (K U:Set (EVec d)) (hK:IsCompact K) (hU:IsOpen U) (hKU:K⊆U)
    (hFull:μ Kᶜ=0) (hF:ContDiffOn ℝ k F U){m:ℝ}(hm:0 < m)
    (hJet:∀x∈K,∀θ:EVec n,‖θ‖=1 → ∃w:CoordWord d k,m ≤ |⟪θ,coordJet F hd w x⟫|):
    ∃Q>0,∀(θ:EVec n),‖θ‖=1 → ∀v:ℝ,0 < v → v < 1 → 
      μ {x|∀i:Fin d,|⟪θ,firstCoordinateJet F i x⟫| < v} ≤ 
        ENNReal.ofReal (Q*v^(mapSmallExponent ρ k)):=by
  let A (θ:EVec n) (v:ℝ):Set (EVec d):={x|∀i:Fin d,|⟪θ,firstCoordinateJet F i x⟫| < v}
  let S (w:CoordWord d k) (θ:EVec n):Set (EVec d):=
    K∩{x|m ≤ |⟪θ,coordJet F hd w x⟫|}
  have hExp:0 < mapSmallExponent ρ k:=mapSmallExponent_pos hρ _
  have hW (w:CoordWord d k):∃D>0,∀θ:EVec n,‖θ‖=1 → ∀v:ℝ,0 < v → v < 1 → 
      μ (A θ v∩S w θ) ≤ ENNReal.ofReal (D*v^(mapSmallExponent ρ k)):=by
    by_cases hZero:w.1.val=0
    · let D:=1/(m^(mapSmallExponent ρ k))
      refine ⟨D,by dsimp[D];positivity,fun θ hθ v hv hv1=>?_⟩
      by_cases hv':v ≤ m
      · have hE:A θ v∩S w θ=∅:=by
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          have hh:=hx.1 (w.2 ⟨0,by omega⟩)
          have hJ:=hx.2.2
          change m≤|⟪θ,coordJet F hd w x⟫| at hJ
          rw[coordJet_first F hd w hZero x] at hJ
          exact not_lt_of_ge (hJ.trans' hv') hh
        rw[hE,measure_empty];exact bot_le
      · have hpow: m^(mapSmallExponent ρ k) ≤ v^(mapSmallExponent ρ k):=
          Real.rpow_le_rpow hm.le (le_of_not_ge hv') hExp.le
        have hC:1 ≤ D*v^(mapSmallExponent ρ k):=by
          dsimp[D];rw[one_div,←div_eq_inv_mul]
          exact (le_div_iff₀ (Real.rpow_pos_of_pos hm _)).mpr (by simpa using hpow)
        calc
          _  ≤  μ univ:=measure_mono (subset_univ _)
          _ = 1:=measure_univ
          _  ≤  _:=by simpa using ENNReal.ofReal_le_ofReal hC
    · let j:=w.1.val-1
      let e:=wordDirections hd w
      let f:=vectorJet F e 1
      let vdir:=fun i:ℕ=>e (i+1)
      have hFf:ContDiffOn ℝ (j+1:ℕ) f U:=
        vectorJet_contDiffOn F e hU hF 1 (j+1) (by omega)
      obtain ⟨D,hD,hTube⟩:=actual_vector_jet_uniform_tube μ hell hρ hC hr₀ hpert f vdir
        (fun i=>wordDirections_unit hd w _) K U hK hU hKU j hFf hm
      refine ⟨D,hD,fun θ hθ v hv hv1=>?_⟩
      have hS:S w θ⊆K:=inter_subset_left
      have hJ:∀x∈S w θ,m ≤ |⟪θ,vectorJet f vdir (j+1) x⟫|:=by
        intro x hx
        have hh:=hx.2
        change m ≤ |⟪θ,coordJet F hd w x⟫| at hh
        rw[show vectorJet f vdir (j+1)=vectorJet F e (w.1.val+1) from by
          dsimp[f,vdir,j];rw[vectorJet_tail];congr 1;omega]
        exact hh
      have hSub:A θ v∩S w θ⊆S w θ∩{x| |⟪θ,f x⟫-0| ≤ v}:=by
        intro x hx
        refine ⟨hx.2,?_⟩
        have hh:=hx.1 (w.2 ⟨0,by omega⟩)
        have hf:f x=firstCoordinateJet F (w.2 ⟨0,by omega⟩) x:=by
          dsimp[f,e,firstCoordinateJet,wordDirections,vectorJet]
        change |⟪θ,f x⟫-0| ≤ v
        rw[hf,sub_zero]
        exact hh.le
      refine (measure_mono hSub).trans ((hTube θ hθ (S w θ) hS hJ 0 v hv hv1).trans ?_)
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hv hv1.le
        (mapSmallExponent_le hρ w.1.isLt)) hD.le
  choose D hDp hD using hW
  let Q:ℝ:=1+∑w,D w
  have hQ:0 < Q:=by dsimp[Q];have h:0≤∑w,D w:=Finset.sum_nonneg (fun w _=>(hDp w).le);linarith
  refine ⟨Q,hQ,fun θ hθ v hv hv1=>?_⟩
  have hAK:μ (A θ v)=μ (A θ v∩K):=by
    apply measure_congr
    filter_upwards[(show ∀ᵐx∂μ,x∈K from ae_iff.mpr hFull)] with x hx
    simp[hx]
  have hSub:A θ v∩K⊆⋃w:CoordWord d k,A θ v∩S w θ:=by
    intro x hx
    obtain ⟨w,hw⟩:=hJet x hx.2 θ hθ
    exact mem_iUnion.mpr ⟨w,⟨hx.1,hx.2,hw⟩⟩
  change μ (A θ v) ≤ _
  rw[hAK]
  refine (measure_mono hSub).trans ((measure_iUnion_le _).trans ?_)
  rw[tsum_fintype]
  refine (Finset.sum_le_sum fun w _=>hD w θ hθ v hv hv1).trans ?_
  rw[←ENNReal.ofReal_sum_of_nonneg (fun w _=>mul_nonneg (hDp w).le (Real.rpow_nonneg hv.le _)),←Finset.sum_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by dsimp[Q];linarith) (by positivity))

end
end R545.Actual
