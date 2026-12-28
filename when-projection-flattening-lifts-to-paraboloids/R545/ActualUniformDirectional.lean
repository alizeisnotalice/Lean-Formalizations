module
public import R545.ActualJetIteratedCrosswalk

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 7000000

theorem actual_finite_map_directional_uniform {d n k:ℕ}(hd:0 < d) (hk:2 ≤ k)
    {ell:NNReal}{ρ C r₀:ℝ}(hell:0 < ell) (hρ:0 < ρ) (hC:1 ≤ C) (hr₀:0 < r₀)
    {B m R:ℝ}(hB:0≤ B)(hm:0< m)(hR:0< R):
    ∃Q>0,∀(μ:Measure (EVec d))[IsProbabilityMeasure μ],
      (∀(e:EVec d),‖e‖=1 → ∀(b:ℝ) (E:EVec d → ℝ),LipschitzWith ell E →
        ∀(z:EVec d) (r t:ℝ),0 < r → r ≤ r₀ → 0 < t → t < 1 →
      μ (perturbTube (affinePerturbed e b E) z r (t*r)) ≤ ENNReal.ofReal (C*t^ρ)*μ (ball z (2*r))) →
      ∀(F:EVec d → EVec n)(K:Set (EVec d)), IsCompact K → μ Kᶜ=0 → ContDiff ℝ k F →
      (∀j:ℕ,0< j → j< k → ∀x∈K,∀y∈ball x 1,‖iteratedFDeriv ℝ j F y-iteratedFDeriv ℝ j F x‖≤ B*dist y x) →
      (∀ε>0,∃r>0,∀j:ℕ,0< j → j≤ k → ∀x∈K,∀y∈ball x r,‖iteratedFDeriv ℝ j F y-iteratedFDeriv ℝ j F x‖≤ε) →
      (∀j:ℕ,0< j → j≤ k → ∀x∈K,∀y∈ball x R,‖iteratedFDeriv ℝ j F y-iteratedFDeriv ℝ j F x‖≤(ell:ℝ)*m) →
      (∀x∈K,∀θ:EVec n,‖θ‖=1 → ∃w:CoordWord d k,m ≤ |⟪θ,coordJet F hd w x⟫|) →
      ∀(θ:EVec n),‖θ‖=1 → ∀v:ℝ,0< v→v<1→
      μ {x|∀i:Fin d,|⟪θ,firstCoordinateJet F i x⟫|< v}≤ ENNReal.ofReal (Q*v^(mapSmallExponent ρ k)):=by
  let Dw (w:CoordWord d k):ℝ:= if w.1.val=0 then 1/(m^(mapSmallExponent ρ k))
    else finiteOrderCoeff d (ell:ℝ) ρ C r₀ 1 m R B (w.1.val-1)
  have hDp (w:CoordWord d k):0< Dw w:=by
    have hellR:0<(ell:ℝ):=by exact_mod_cast hell
    unfold Dw
    split
    · positivity
    · unfold finiteOrderCoeff
      positivity
  let Q:ℝ:=1+∑w,Dw w
  have hQ:0< Q:=by dsimp[Q];have h:0≤∑w,Dw w:=Finset.sum_nonneg (fun w _=>(hDp w).le);linarith
  refine ⟨Q,hQ,?_⟩
  intro μ _ hpert F K hK hFull hF hLow hUni hTop hJet
  let U:Set (EVec d):=univ
  have hU:IsOpen U:=isOpen_univ
  have hKU:K⊆U:=subset_univ _
  let A (θ:EVec n) (v:ℝ):Set (EVec d):={x|∀i:Fin d,|⟪θ,firstCoordinateJet F i x⟫| < v}
  let S (w:CoordWord d k) (θ:EVec n):Set (EVec d):=
    K∩{x|m ≤ |⟪θ,coordJet F hd w x⟫|}
  have hExp:0 < mapSmallExponent ρ k:=mapSmallExponent_pos hρ _
  have hW (w:CoordWord d k):∀θ:EVec n,‖θ‖=1 → ∀v:ℝ,0 < v → v < 1 → 
      μ (A θ v∩S w θ) ≤ ENNReal.ofReal (Dw w*v^(mapSmallExponent ρ k)):=by
    by_cases hZero:w.1.val=0
    · let D:=1/(m^(mapSmallExponent ρ k))
      rw[show Dw w=D from if_pos hZero]
      intro θ hθ v hv hv1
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
      let vdir:=fun i:ℕ=> e (i+1)
      have hFf:ContDiffOn ℝ (j+1:ℕ) f U:=
        vectorJet_contDiffOn F e hU hF.contDiffOn 1 (j+1) (by omega)
      let D:=finiteOrderCoeff d (ell:ℝ) ρ C r₀ 1 m R B j
      rw[show Dw w=D from if_neg hZero]
      have hD:0< D:=by
        have hellR:0<(ell:ℝ):=by exact_mod_cast hell
        dsimp[D,finiteOrderCoeff];positivity
      have hShift (l:ℕ) (x:EVec d): vectorJetDerivative f vdir l x=vectorJetDerivative F e (l+1) x:=by
        unfold vectorJetDerivative
        rw[show vectorJet f vdir l=vectorJet F e (l+1) from vectorJet_tail F e l]
      have hDiff (l:ℕ) (hl:l< j+1) (x:EVec d) (_:x∈U):
          HasFDerivAt (vectorJet f vdir l) (vectorJetDerivative f vdir l x) x:=by
        exact (((vectorJet_contDiffOn f vdir hU hFf l 1 (by omega)).differentiableOn (by norm_num) x (mem_univ _)).differentiableAt
          (isOpen_univ.mem_nhds (mem_univ x))).hasFDerivAt
      have hVar (l:ℕ) (hl:l+1< k) (x y:EVec d):
          ‖vectorJetDerivative f vdir l y-vectorJetDerivative f vdir l x‖≤
          ‖iteratedFDeriv ℝ (l+2) F y-iteratedFDeriv ℝ (l+2) F x‖:=by
        rw[hShift,hShift]
        exact vectorJetDerivative_difference_norm F hF e (fun _=> wordDirections_unit hd w _) (l+1) hl x y
      have hTube:=actual_vector_jet_explicit_tube μ hell hρ hC hr₀ hpert f vdir
        (fun _=> wordDirections_unit hd w _) K U hK hU hKU j hFf hm
        (a:=1) (B:=B) (r:=R) zero_lt_one hB hR
        (fun _ _=> subset_univ _) hDiff
        (fun ε hε=> by
          obtain ⟨r',hr',H⟩:=hUni ε hε
          exact ⟨r',hr',fun x hx y hy=>(hVar j (by omega) x y).trans (H (j+2) (by omega) (by omega) x hx y hy)⟩)
        (fun x hx y hy=>(hVar j (by omega) x y).trans (hTop (j+2) (by omega) (by omega) x hx y hy))
        (fun l hl x hx y hy=>(hVar l (by omega) x y).trans (hLow (l+2) (by omega) (by omega) x hx y hy))
      intro θ hθ v hv hv1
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
  intro θ hθ v hv hv1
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
  refine (Finset.sum_le_sum fun w _=> hW w θ hθ v hv hv1).trans ?_
  rw[←ENNReal.ofReal_sum_of_nonneg (fun w _=> mul_nonneg (hDp w).le (Real.rpow_nonneg hv.le _)),←Finset.sum_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by dsimp[Q];linarith) (by positivity))

end
end R545.Actual
