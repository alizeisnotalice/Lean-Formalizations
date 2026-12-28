module
public import R552.ActualDiskMinimumDN
public import R552.ActualDiskComparisonFinish
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology Polynomial

theorem actual_disk_contact_derivative {n:ℕ}{p r I δ:ℝ}(hr:0<r)(hI:0<I)
    {F:ℝ→ℝ}(hF:F r=I)(hD:HasDerivAt F ((((n:ℝ)*p+2)/r)*I*δ) r):
    HasDerivAt (fun s:ℝ=>(1-(F s)⁻¹)*s^(-(n:ℝ)*p-2))
      ((((n:ℝ)*p+2)*r^(-(n:ℝ)*p-3)/I)*(δ-(I-1))) r:=by
  let e:ℝ:=(n:ℝ)*p+2
  have hR:HasDerivAt (fun s:ℝ=>s^(-e)) ((-e)*r^(-e-1)) r:=Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have H:=((hasDerivAt_const r (1:ℝ)).sub (hD.inv (by rw[hF];exact hI.ne'))).mul hR
  have hpow:r^(-e)=r^(-e-1)*r:=by
    calc
      _=r^(-e-1+1):=by congr 1;ring
      _=_:=by rw[Real.rpow_add hr,Real.rpow_one]
  have he:-(n:ℝ)*p-2= -e:=by dsimp[e];ring
  rw[he,show -(n:ℝ)*p-3= -e-1 by dsimp[e];ring]
  convert H using 1
  change (e*r^(-e-1)/I)*(δ-(I-1))=(0- -(e/r*I*δ)/(F r)^2)*r^(-e)+(1-(F r)⁻¹)*((-e)*r^(-e-1))
  rw[hF,hpow]
  field_simp[hr.ne',hI.ne']
  ring

theorem actual_disk_contact {n:ℕ}(hn:0<n){p r:ℝ}(hp:0<p)(hr0:0<r)(hr1:r<1):
    ∃G:ℝ→ℝ,∃D:ℝ,HasDerivAt G D r ∧ (2<p→D<0) ∧ (p<2→0<D) ∧
      radialComparisonFunction n p r=G r ∧ ∀s∈Ioo (0:ℝ) 1,radialComparisonFunction n p s≤G s:=by
  obtain ⟨A,hAd,hA0,hA,hmin⟩:=diskWeightedMinimum_actual_attained (n:=n) hp hr0 hr1
  obtain ⟨δ,hD,hUpper,hLower⟩:=actual_disk_minimum_DN hn hp hr0 hr1 A hAd hA0 hA hmin
  let I:=diskWeightedMinimum n p r
  let e:ℝ:=(n:ℝ)*p+2
  let G(s:ℝ):ℝ:=(1-(diskWeightedObjective n p s A)⁻¹)*s^(-(n:ℝ)*p-2)
  let D:ℝ:=(e*r^(-(n:ℝ)*p-3)/I)*(δ-(I-1))
  have hI:0<I:=inv_pos.mpr (mul_pos (by nlinarith) (pointEvaluation_pos hp _))
  have hD':HasDerivAt G D r:=actual_disk_contact_derivative hr0 hI hA hD
  have hPos:0<e*r^(-(n:ℝ)*p-3)/I:=div_pos (mul_pos (by dsimp[e];positivity) (Real.rpow_pos_of_pos hr0 _)) hI
  refine ⟨G,D,hD',fun h=>mul_neg_of_pos_of_neg hPos (by have H:=hUpper h;change 1+δ<I at H;linarith),
    fun h=>mul_pos hPos (by have H:=hLower h;change I<1+δ at H;linarith),?_,?_⟩
  · unfold radialComparisonFunction G
    rw[hA,diskWeightedMinimum,inv_inv]
  · intro s hs
    obtain ⟨B,hBd,hB0,hB,hminB⟩:=diskWeightedMinimum_actual_attained (n:=n) hp hs.1 hs.2
    have hL:=hminB A hAd hA0
    rw[hB] at hL
    have hIs:0<diskWeightedMinimum n p s:=inv_pos.mpr (mul_pos (by nlinarith[hs.1,hs.2]) (pointEvaluation_pos hp _))
    have hInv:=inv_anti₀ hIs hL
    unfold radialComparisonFunction G
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hs.1.le _)
    rw[diskWeightedMinimum,inv_inv] at hInv
    linarith

theorem actual_radialComparison_strict_upper {n:ℕ}(hn:0<n){p:ℝ}(hp:2<p):
    StrictAntiOn (radialComparisonFunction n p) (Ioo 0 1):=by
  have hp0:0<p:=by linarith
  apply strictAntiOn_of_right_contact ((radialComparisonFunction_continuousOn n hp0).mono (fun r hr=>hr.1))
  intro r hr
  obtain ⟨G,D,hD,hUpper,_,he,hle⟩:=actual_disk_contact hn hp0 hr.1 hr.2
  exact ⟨G,D,hUpper hp,hD,he,hle⟩

theorem actual_radialComparison_strict_lower {n:ℕ}(hn:0<n){p:ℝ}(hp0:0<p)(hp: p<2):
    StrictMonoOn (radialComparisonFunction n p) (Ioo 0 1):=by
  apply strictMonoOn_of_left_contact ((radialComparisonFunction_continuousOn n hp0).mono (fun r hr=>hr.1))
  intro r hr
  obtain ⟨G,D,hD,_,hLower,he,hle⟩:=actual_disk_contact hn hp0 hr.1 hr.2
  exact ⟨G,D,hLower hp,hD,he,hle⟩

/-- The original unconditional Theorem 2, including all positive exponents,
every positive degree and every interior radius. -/
theorem literal_disk_comparison {n:ℕ}(hn:0<n){r:ℝ}(hr0:0<r)(hr1:r<1):
    (∀p:ℝ,2<p→(1-r^2)*pointEvaluation n p (r:ℂ)<1-r^((n:ℝ)*p+2)) ∧
    ((1-r^2)*pointEvaluation n 2 (r:ℂ)=1-r^((n:ℝ)*2+2)) ∧
    (∀p:ℝ,0<p→p<2→1-r^((n:ℝ)*p+2)<(1-r^2)*pointEvaluation n p (r:ℂ)):=by
  exact ⟨fun p hp=>radialComparisonFunction_strict_upper_receiver (by linarith:0<p)
      (actual_radialComparison_strict_upper hn hp) hr0 hr1,
    literal_disk_pTwo n hr0 hr1,
    fun p hp0 hp=>radialComparisonFunction_strict_lower_receiver hp0 (actual_radialComparison_strict_lower hn hp0 hp) hr0 hr1⟩
end R552
