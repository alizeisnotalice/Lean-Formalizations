module
public import R532.Gliding.PhysicalAngular
public import R532.Gliding.StationaryGeometry
public import R532.Gliding.NormalizedLimit

@[expose] public section
namespace R532
open MeasureTheory Set Filter Asymptotics
open scoped Classical ENNReal Topology Interval ContDiff
noncomputable section

def glideVariationConstant (s γ κ:ℝ):ℝ:=|s|+|γ|+|κ|+2*glideCutoffConstant

theorem glideVariationConstant_nonneg (s γ κ:ℝ):0≤glideVariationConstant s γ κ:=by
  unfold glideVariationConstant;linarith [abs_nonneg s,abs_nonneg γ,abs_nonneg κ,glideCutoffConstant_nonneg]

theorem glideAngularVariation_nonneg {C D s a b:ℝ}(hC:0≤C)(hD:0<D)(ha:0<a)(hab:a≤b):
    0≤glideAngularVariation C D s a b:=by
  unfold glideAngularVariation
  exact mul_nonneg (by positivity) (by linarith [mul_nonneg hC (Real.log_nonneg ((one_le_div ha).mpr hab))])

theorem glideAngularVariation_outer {C D E s a b:ℝ}(hC:0≤C)(hD:0<D)(ha:D≤a)(hab:a≤b)(hb:b≤E):
    glideAngularVariation C D s a b≤glideAngularVariation C D s D E:=by
  have ha₀:0<a:=hD.trans_le ha
  have hR:b/a≤E/D:=div_le_div₀ (hD.le.trans (ha.trans (hab.trans hb))) hb hD ha
  have hLog:=Real.log_le_log (div_pos (ha₀.trans_le hab) ha₀) hR
  unfold glideAngularVariation
  gcongr

def glideOuterVariation (s γ κ N:ℝ):ℝ:=
  glideAngularVariation (glideVariationConstant s γ κ) (N^(1/2:ℝ)) s (N^(1/2:ℝ)) (N^2)

theorem glideOuterVariation_tends {s γ κ:ℝ}(hs:0<s):
    Tendsto (fun N:ℝ=>glideOuterVariation s γ κ N*Real.log N) atTop (𝓝 0):=by
  let C:=glideVariationConstant s γ κ
  have h₁:Tendsto (fun N:ℝ=>Real.log N/N^(s/2)) atTop (𝓝 0):=by
    have H:=(isLittleO_log_rpow_rpow_atTop 1 (s:=s/2) (by positivity)).tendsto_div_nhds_zero
    simpa only [Real.rpow_one] using H
  have h₂:Tendsto (fun N:ℝ=>Real.log N^2/N^(s/2)) atTop (𝓝 0):=by
    have H:=(isLittleO_log_rpow_rpow_atTop 2 (s:=s/2) (by positivity)).tendsto_div_nhds_zero
    simpa only [← Real.rpow_natCast (Real.log _),Nat.cast_ofNat] using H
  have H: Tendsto (fun N:ℝ=>2*(Real.log N/N^(s/2))+ (3*C)*(Real.log N^2/N^(s/2))) atTop (𝓝 0):=by
    simpa only [mul_zero,add_zero] using (h₁.const_mul 2).add (h₂.const_mul (3*C))
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN
  have hp:0<N^(s/2):=Real.rpow_pos_of_pos hN _
  unfold glideOuterVariation glideAngularVariation
  rw [← Real.rpow_mul hN.le,show (1/2:ℝ)*(-s)=-(s/2) by ring,Real.rpow_neg hN.le,
    Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_rpow hN]
  change _=2*(N^(s/2))⁻¹*(1+C*(2*Real.log N-(1/2)*Real.log N))*Real.log N
  ring

theorem glideOuterBranch_bound {α t s γ κ U V N D E lam X a b:ℝ}
    (hα:0<α)(hα₁:α<1)(ht:0<t)(hs:0≤s)(hD:0<D)(ha:D≤a)(hab:a≤b)(hb:b≤E)(hlam:0<lam)
    (hW:∀x∈Icc D E,actualLogWeight 0 γ κ N/actualLogWeight 0 γ κ x≤2)
    (hSlope:∀x∈Icc a b,lam≤|glideAngularSlope α t X x|):
    ‖glideAngularIntegral α t X s γ κ U V N a b‖≤
      (4/lam)*glideAngularVariation (glideVariationConstant s γ κ) D s D E:=by
  have H:=glideAngularIntegral_first (U:=U) (V:=V) hα hα₁ ht hs hD ha hab hlam
    (fun x hx=>hW x ⟨ha.trans hx.1,hx.2.trans hb⟩) hSlope
  exact H.trans (mul_le_mul_of_nonneg_left (glideAngularVariation_outer (glideVariationConstant_nonneg _ _ _) hD ha hab hb) (by positivity))

theorem glideOuterStationary_bound {α t s γ κ U V N M D E:ℝ}
    (hα:0<α)(hα₁:α<1)(ht:0<t)(hM:0<M)(hs:0≤s)(hD:0<D)
    (hL:D≤(3/4)*M)(hR:(5/4)*M≤E)
    (hW:∀x∈Icc D E,actualLogWeight 0 γ κ N/actualLogWeight 0 γ κ x≤2):
    let lam:=t*α*M^(α-1)
    ‖(glideAngularIntegral α t lam s γ κ U V N D E+
      glideAngularIntegral α t (-lam) s γ κ U V N D E)-
      glideAngularIntegral α t (-lam) s γ κ U V N ((3/4)*M) ((5/4)*M)‖≤
      (12/(glideStationaryGap α*lam))*glideAngularVariation (glideVariationConstant s γ κ) D s D E:=by
  let lam:=t*α*M^(α-1)
  let gap:=glideStationaryGap α
  let V₀:=glideAngularVariation (glideVariationConstant s γ κ) D s D E
  have hlam:0<lam:=by unfold lam;positivity
  have hgap:0<gap:=glideStationaryGap_pos hα₁
  have hgap₁:gap≤1:=min_le_left _ _
  have hDE:D≤E:=by linarith
  have hL':(3/4)*M≤(5/4)*M:=by linarith
  have hPos:=glideOuterBranch_bound (U:=U) (V:=V) hα hα₁ ht hs hD le_rfl hDE le_rfl (show 0<gap*lam by positivity) hW
    (X:=lam) (fun x hx=>(mul_le_of_le_one_left hlam.le hgap₁).trans (glideAngularSlope_plus_lower hα ht hM (hD.trans_le hx.1)))
  have hLeft:=glideOuterBranch_bound (U:=U) (V:=V) hα hα₁ ht hs hD le_rfl hL (show (3/4)*M≤E by linarith) (show 0<gap*lam by positivity) hW
    (X:=-lam) (fun x hx=>glideAngularSlope_minus_left hα hα₁ ht hM (hD.trans_le hx.1) hx.2)
  have hRight:=glideOuterBranch_bound (U:=U) (V:=V) hα hα₁ ht hs hD (by linarith : D≤(5/4)*M) hR le_rfl (show 0<gap*lam by positivity) hW
    (X:=-lam) (fun x hx=>glideAngularSlope_minus_right hα hα₁ ht hM hx.1)
  have hAdd₁:=glideAngularIntegral_add_all hα t (-lam) s γ κ U V N D ((3/4)*M) ((5/4)*M)
  have hAdd₂:=glideAngularIntegral_add_all hα t (-lam) s γ κ U V N D ((5/4)*M) E
  change ‖(glideAngularIntegral α t lam s γ κ U V N D E+glideAngularIntegral α t (-lam) s γ κ U V N D E)-
      glideAngularIntegral α t (-lam) s γ κ U V N ((3/4)*M) ((5/4)*M)‖≤_
  rw [← hAdd₂,← hAdd₁]
  let P:=glideAngularIntegral α t lam s γ κ U V N D E
  let A:=glideAngularIntegral α t (-lam) s γ κ U V N D ((3/4)*M)
  let B:=glideAngularIntegral α t (-lam) s γ κ U V N ((3/4)*M) ((5/4)*M)
  let C:=glideAngularIntegral α t (-lam) s γ κ U V N ((5/4)*M) E
  change ‖P+(A+B+C)-B‖≤_
  rw [show P+(A+B+C)-B=P+A+C by ring]
  calc
    _≤‖P+A‖+‖C‖:=norm_add_le _ _
    _≤‖P‖+‖A‖+‖C‖:=add_le_add (norm_add_le _ _) le_rfl
    _≤(4/(gap*lam))*V₀+(4/(gap*lam))*V₀+(4/(gap*lam))*V₀:=add_le_add (add_le_add hPos hLeft) hRight
    _=_:=by unfold V₀ gap;ring

end
end R532
