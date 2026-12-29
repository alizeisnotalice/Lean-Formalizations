module
public import R532.ActualMovingRestricted
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem actualMovingMax_decompose {α s:ℝ}(hα:0<α)(hs:0<s)(g:SchwartzMap ℝ ℂ)(x:ℝ):
    actualEndpointMaximal α s 0 0 0 g x≤
    actualRationalMax (fun t x=>actualCrossingLowMultiplier α s t x g) x+
      ∑'j:ℕ,actualMovingDyadicMax α s j g x:=by
  unfold actualEndpointMaximal
  apply iSup_le
  intro t
  let τ:=actualEndpointTime (t:ℝ)
  let B:=actualRationalMax (fun t x=>actualCrossingLowMultiplier α s t x g) x
  let A:=∑'j:ℕ,actualMovingDyadicMax α s j g x
  have hLow:ENNReal.ofReal ‖actualCrossingLowMultiplier α s τ x g‖≤B:=
    le_iSup (fun r:ℚ=>ENNReal.ofReal ‖actualCrossingLowMultiplier α s (actualEndpointTime (r:ℝ)) x g‖) t
  have hHigh:ENNReal.ofReal ‖actualCrossingHighMultiplier α s τ x g‖≤A:=by
    have hL:Tendsto (fun n=>ENNReal.ofReal ‖actualCrossingHighPartial α s n τ x g‖) atTop
      (𝓝 (ENNReal.ofReal ‖actualCrossingHighMultiplier α s τ x g‖)):=
      (ENNReal.continuous_ofReal.comp continuous_norm).continuousAt.tendsto.comp (actualCrossingHighPartial_tendsto hα hs τ x g)
    apply le_of_tendsto hL
    exact Eventually.of_forall fun n=>by
      rw [actualMoving_partial_eq hα hs]
      refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
      exact (Finset.sum_le_sum fun j _=>le_iSup
        (fun r:ℚ=>ENNReal.ofReal ‖actualCrossingCutoffMultiplier α s (fun ξ=>actualCrossingDyadicCutoff (ξ/(2:ℝ)^j)) (actualEndpointTime (r:ℝ)) x g‖) t).trans (ENNReal.sum_le_tsum _)
  change ENNReal.ofReal ‖actualEndpointMultiplier α s 0 0 0 τ x g‖≤B+A
  rw [actualCrossingHighLow_eq hα hs]
  exact (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans (by rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)];exact (add_le_add hHigh hLow).trans_eq (add_comm _ _))

theorem actualMoving_mass_scale {s S v V c m:ℝ}(hm:0 < m)(hc:0 < c)(he:v-V=c*(S-s))(j:ℕ):
    (((2:ℝ)^j)^(S-s))*m^(1-V)=
      (2:ℝ)^((S-s)*((j:ℝ)-(-c*Real.log m/Real.log 2)))*m^(1-v):=by
  let z:= -c*Real.log m/Real.log 2
  have hlog:Real.log (2:ℝ)≠0:=(Real.log_pos (by norm_num)).ne'
  have hmE:m^(1-V)=m^(v-V)*m^(1-v):=by rw [←Real.rpow_add hm,show v-V+(1-v)=1-V by ring]
  rw [hmE,←mul_assoc,←Real.rpow_natCast_mul (by norm_num:0≤(2:ℝ))]
  congr 1
  have hBase: m^(v-V)=(2:ℝ)^((S-s)*(-z)):=by
    rw [Real.rpow_def_of_pos hm,Real.rpow_def_of_pos (by norm_num:0<(2:ℝ)),he]
    congr 1
    unfold z
    field_simp [hlog] <;> ring
  rw [hBase,←Real.rpow_add (by norm_num:0<(2:ℝ))]
  congr 1 <;> ring

theorem actualMoving_mass_geometric {s s₀ s₁ q q₀ q₁ c:ℝ}(h₀:s₀<s)(h₁:s<s₁)(hc:0 < c)
    (he₀:1/q-1/q₀=c*(s₀-s))(he₁:1/q-1/q₁=c*(s₁-s)):
    ∃K:ℝ≥0∞,K≠⊤∧∀m>0,∀I:Finset ℕ,
      (∑j∈I,min (ENNReal.ofReal (((2:ℝ)^j)^(s₀-s))*(ENNReal.ofReal m)^(1-1/q₀))
        (ENNReal.ofReal (((2:ℝ)^j)^(s₁-s))*(ENNReal.ofReal m)^(1-1/q₁)))≤
        K*(ENNReal.ofReal m)^(1-1/q):=by
  -- Width and signs of the geometric terms are determined by the affine line.
  obtain ⟨K,hK,H⟩:=actualMoving_geometric_sum (a:=s₁-s) (b:=s-s₀) (sub_pos.mpr h₁) (sub_pos.mpr h₀)
  refine ⟨K,hK,?_⟩
  intro m hm I
  let z:ℝ:= -c*Real.log m/Real.log 2
  have hPow (j:ℕ)(S V:ℝ)(he:1/q-1/V=c*(S-s)):
      ENNReal.ofReal (((2:ℝ)^j)^(S-s))*(ENNReal.ofReal m)^(1-1/V)=
        ENNReal.ofReal ((2:ℝ)^((S-s)*((j:ℝ)-z)))*(ENNReal.ofReal m)^(1-1/q):=by
    have hN:0<((2:ℝ)^j)^(S-s):=by positivity
    -- This identity is valid for arbitrary real output exponents since m>0.
    rw [ENNReal.ofReal_rpow_of_pos hm,←ENNReal.ofReal_mul hN.le,actualMoving_mass_scale hm hc he j,
      ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_rpow_of_pos hm]
  simp_rw [hPow _ s₀ q₀ he₀,hPow _ s₁ q₁ he₁]
  have hEq(j:ℕ): min (ENNReal.ofReal (2 ^ ((s₀-s)*((j:ℝ)-z)))*(ENNReal.ofReal m)^(1-1/q))
      (ENNReal.ofReal (2 ^ ((s₁-s)*((j:ℝ)-z)))*(ENNReal.ofReal m)^(1-1/q))=
      ENNReal.ofReal (min ((2:ℝ)^((s₁-s)*((j:ℝ)-z))) ((2:ℝ)^(-(s-s₀)*((j:ℝ)-z))))*(ENNReal.ofReal m)^(1-1/q):=by
    rw [←min_mul,←ENNReal.ofReal_min,min_comm,show -(s-s₀)=s₀-s by ring]
  simp_rw [hEq]
  rw [←Finset.sum_mul]
  exact mul_le_mul_left (H z I) _

/-- Moving-region weak bound from the two actual endpoint estimates. It
uses the same physical weighted operator and the exact common dyadic
partition, with no imaginary powers or hypothetical interpolation. -/
theorem actualMoving_restricted_of_endpoints {α s s₀ s₁ p q q₀ q₁ c:ℝ}
    (hα:0<α)(hS₀:0<s₀)(h₀:s₀<s)(h₁:s<s₁)(hp:1<p)
    (hq:1<q)(hq₀:1<q₀)(hq₁:1<q₁)(hc:0 < c)
    (he₀:1/q-1/q₀=c*(s₀-s))(he₁:1/q-1/q₁=c*(s₁-s))
    (H₀:ActualMovingStrong α s₀ p q₀)(H₁:ActualMovingStrong α s₁ p q₁):
    ActualMovingRestrictedMass α s p q:=by
  have hs:0<s:=hS₀.trans h₀
  have hS₁:0<s₁:=hs.trans h₁
  obtain ⟨C₀,hC₀,hD₀⟩:=actualMovingDyadicMass (s:=s) hα hS₀ hp hq₀ H₀
  obtain ⟨C₁,hC₁,hD₁⟩:=actualMovingDyadicMass (s:=s) hα hS₁ hp hq₁ H₁
  obtain ⟨L₀,hL₀,hM₀⟩:=actualMovingLowMass (s:=s) hα hS₀ hp hq₀ H₀
  obtain ⟨L₁,hL₁,hM₁⟩:=actualMovingLowMass (s:=s) hα hS₁ hp hq₁ H₁
  obtain ⟨K,hK,HK⟩:=actualMoving_mass_geometric h₀ h₁ hc he₀ he₁
  let C:=C₀+C₁+L₀+L₁
  have hC:C≠⊤:=ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hC₀,hC₁⟩,hL₀⟩,hL₁⟩
  refine ⟨2*C*K,ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hC) hK,?_⟩
  intro g E hE hEV
  by_cases hE0:volume E=0
  · rw [Measure.restrict_eq_zero.mpr hE0,lintegral_zero_measure]
    exact bot_le
  let m:ℝ:=volume.real E
  have hm:0 < m :=ENNReal.toReal_pos hE0 hEV
  have hV:ENNReal.ofReal m=volume E:=ENNReal.ofReal_toReal hEV
  let B:=eLpNorm g (ENNReal.ofReal p) volume
  let F:=fun j=>actualMovingDyadicMax α s j g
  let G:=actualRationalMax (fun t x=>actualCrossingLowMultiplier α s t x g)
  let w:=fun j:ℕ=>min (ENNReal.ofReal (((2:ℝ)^j)^(s₀-s))*(volume E)^(1-1/q₀))
    (ENNReal.ofReal (((2:ℝ)^j)^(s₁-s))*(volume E)^(1-1/q₁))
  have hW (I:Finset ℕ):∑j∈I,w j≤K*(volume E)^(1-1/q):=by
    simpa [w,hV] using HK m hm I
  have hWsum:(∑'j:ℕ,w j)≤K*(volume E)^(1-1/q):=by
    rw [ENNReal.tsum_eq_iSup_sum];exact iSup_le hW
  have hD (j:ℕ):(∫⁻x in E,F j x)≤C*(w j)*B:=by
    have H₀:=hD₀ g j E hE hEV
    have H₁:=hD₁ g j E hE hEV
    have hC₀':C₀≤C:=by unfold C;exact le_self_add.trans (le_self_add.trans le_self_add)
    have hC₁':C₁≤C:=by unfold C;exact le_add_self.trans (le_self_add.trans le_self_add)
    have H₀':(∫⁻x in E,F j x)≤C*(ENNReal.ofReal (((2:ℝ)^j)^(s₀-s))*(volume E)^(1-1/q₀))*B:=
      H₀.trans ((mul_le_mul_left (mul_le_mul_left (mul_le_mul_left hC₀' _) _) _).trans_eq (by dsimp [B];ac_rfl))
    have H₁':(∫⁻x in E,F j x)≤C*(ENNReal.ofReal (((2:ℝ)^j)^(s₁-s))*(volume E)^(1-1/q₁))*B:=
      H₁.trans ((mul_le_mul_left (mul_le_mul_left (mul_le_mul_left hC₁' _) _) _).trans_eq (by dsimp [B];ac_rfl))
    have Hm:=le_min H₀' H₁'
    rw [←min_mul,←mul_min] at Hm
    exact Hm
  have hL:(∫⁻x in E,G x)≤C*(w 0)*B:=by
    have H₀:=hM₀ g E hE hEV
    have H₁:=hM₁ g E hE hEV
    have hL₀':L₀≤C:=by unfold C;exact le_add_self.trans le_self_add
    have hL₁':L₁≤C:=by unfold C;exact le_add_self
    have Hm:=le_min (H₀.trans (mul_le_mul_left (mul_le_mul_left hL₀' _) _))
      (H₁.trans (mul_le_mul_left (mul_le_mul_left hL₁' _) _))
    rw [←min_mul,←mul_min] at Hm
    simpa [w,Real.one_rpow] using Hm
  have hG:Measurable G:=by
    unfold G
    simp_rw [actualCrossingLowMultiplier_crosswalk α s s₀]
    exact actualEndpointMaximal_measurable hα hS₀ 0 0 0 _
  have hF(j:ℕ):Measurable (F j):=actualMovingDyadicMax_measurable hα hs j g
  have hFmass:(∫⁻x in E,∑'j:ℕ,F j x)≤C*(K*(volume E)^(1-1/q))*B:=by
    rw [lintegral_tsum (fun j=>(hF j).aemeasurable)]
    refine (ENNReal.tsum_le_tsum hD).trans ?_
    simp_rw [mul_assoc]
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]
    simpa only [mul_assoc] using (mul_le_mul_right (mul_le_mul_left hWsum B) C)
  have hGmass:(∫⁻x in E,G x)≤C*(K*(volume E)^(1-1/q))*B:=
    hL.trans (mul_le_mul_left (mul_le_mul_right ((le_tsum w 0).trans hWsum) _) _)
  calc
    _≤∫⁻x in E,G x+∑'j:ℕ,F j x:=lintegral_mono fun x=>actualMovingMax_decompose hα hs g x
    _=(∫⁻x in E,G x)+(∫⁻x in E,∑'j:ℕ,F j x):=lintegral_add_left hG _
    _≤_:= (add_le_add hGmass hFmass).trans_eq (by rw [←two_mul];dsimp [B];ac_rfl)

end
end R532
