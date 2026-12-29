module
public import R532.Gliding.PhysicalAngular
public import R532.Gliding.NormalizedLimit

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval ContDiff
noncomputable section

def glideNormalizedIntegral (α γ κ N M L:ℝ):ℂ :=
  (L:ℂ)*(∫x in -1/4..1/4,glideNormalizedAmplitude (α/2) γ κ N M x*
    actualPhaseExp (fun y=>L^2*(actualFractionalStationaryRaw α y-(1-α))) x)

theorem glideLocal_phase {α t M x:ℝ}(hM:0<M)(hx:0<1+x):
    glideAngularPhase α t (-(t*α*M^(α-1))) (M*(1+x)) =
      t*M^α*actualFractionalStationaryRaw α x:=by
  unfold glideAngularPhase actualFractionalStationaryRaw
  rw [Real.mul_rpow hM.le hx.le]
  have hPow:M^(α-1)*M=M^α:=by
    conv_lhs => rhs;rw [← Real.rpow_one M]
    rw [← Real.rpow_add hM];congr 1;ring
  calc
    _=t*(M^α*(1+x)^α)-t*α*(M^(α-1)*M)*(1+x):=by ring
    _=_:=by rw [hPow];ring

theorem glideAngularCutoff_one {U V x:ℝ}(hU:0<U)(hV:0<V)(hx:2*U≤x)(hx':x≤V):
    glideAngularCutoff U V x=1:=by
  have hx₀:0<x:= (show 0<2*U by positivity).trans_le hx
  unfold glideAngularCutoff
  rw [glideCutoff_one (show |x/V|≤1 by rw [abs_of_pos (div_pos hx₀ hV)];exact (div_le_iff₀ hV).mpr (by simpa)),
      glideCutoff_zero (show 2≤|x/U| by rw [abs_of_pos (div_pos hx₀ hU)];exact (le_div_iff₀ hU).mpr hx)]
  norm_num

theorem glideLocal_integral_eq {α t γ κ U V N M:ℝ}(hα:0<α)(ht:0<t)(hM:0<M)(hU:0<U)(hV:0<V)
    (hL:4*U≤M)(hR:M≤V/2):
    let L:=Real.sqrt (t*M^α)
    glideAngularIntegral α t (-(t*α*M^(α-1))) (α/2) γ κ U V N ((3/4)*M) ((5/4)*M)=
      ((M^(1-α/2)/L:ℝ):ℂ)*Complex.exp ((t*M^α*(1-α):ℝ)*Complex.I)*
        glideNormalizedIntegral α γ κ N M L:=by
  let L:=Real.sqrt (t*M^α)
  have hPos:0<L:=Real.sqrt_pos.mpr (by positivity)
  let f:=fun x=>glideAngularWeighted (α/2) γ κ U V N x*
    actualPhaseExp (glideAngularPhase α t (-(t*α*M^(α-1)))) x
  have hF:(∫x in (3/4)*M..(5/4)*M, f x)=M • ∫x in -1/4..1/4, f (M*x+M):=by
    rw [intervalIntegral.smul_integral_comp_mul_add]
    congr 1 <;> ring
  have hEq:∀x∈Set.uIcc (-1/4:ℝ) (1/4),
    f (M*x+M)=((M^(-(α/2)):ℝ):ℂ)*Complex.exp ((t*M^α*(1-α):ℝ)*Complex.I)*
      (glideNormalizedAmplitude (α/2) γ κ N M x*
        actualPhaseExp (fun y=>L^2*(actualFractionalStationaryRaw α y-(1-α))) x):=by
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    have hx₀:0<1+x:=by linarith [hx.1]
    rw [show M*x+M=M*(1+x) by ring]
    unfold f glideAngularWeighted glideAngularAmplitude glideNormalizedAmplitude actualPhaseExp
    rw [glideAngularCutoff_one hU hV (by nlinarith [mul_nonneg hM.le (show 0≤x+1/4 by linarith [hx.1])]) (by nlinarith [mul_nonneg hM.le (show 0≤1/4-x by linarith [hx.2])]),
      mul_one,glideLocal_phase hM hx₀]
    have hPow:M^(-(α/2))*M^(α/2)=1:=by rw [← Real.rpow_add hM];simp
    have hLsq:L^2=t*M^α:=Real.sq_sqrt (by positivity)
    rw [hLsq]
    dsimp only
    have he:Complex.exp ((↑(t*M^α*(1-α)):ℂ)*Complex.I)*
      Complex.exp ((↑(t*M^α*(actualFractionalStationaryRaw α x-(1-α))):ℂ)*Complex.I)=
        Complex.exp ((↑(t*M^α*actualFractionalStationaryRaw α x):ℂ)*Complex.I):=by
      rw [← Complex.exp_add];congr 1;push_cast;ring
    have hPc:((M^(-(α/2)):ℝ):ℂ)*((M^(α/2):ℝ):ℂ)=1:=by exact_mod_cast hPow
    push_cast
    rw [show ((M^(-(α/2)):ℝ):ℂ)*Complex.exp ((↑t*↑(M^α)*(1-↑α))*Complex.I)*
      (↑(M^(α/2))*↑(actualLogWeight 0 γ κ N)*↑(glidePowerAmplitude (α/2) γ κ (M*(1+x)))*
        Complex.exp ((↑t*↑(M^α)*(↑(actualFractionalStationaryRaw α x)-(1-↑α)))*Complex.I))=
      (((M^(-(α/2)):ℝ):ℂ)*((M^(α/2):ℝ):ℂ))*
        (↑(actualLogWeight 0 γ κ N)*↑(glidePowerAmplitude (α/2) γ κ (M*(1+x))))*
        (Complex.exp ((↑t*↑(M^α)*(1-↑α))*Complex.I)*
        Complex.exp ((↑t*↑(M^α)*(↑(actualFractionalStationaryRaw α x)-(1-↑α)))*Complex.I)) by ring,hPc,one_mul]
    push_cast at he
    rw [he]
  let G:ℂ:=∫x in -1/4..1/4,glideNormalizedAmplitude (α/2) γ κ N M x*
    actualPhaseExp (fun y=>L^2*(actualFractionalStationaryRaw α y-(1-α))) x
  let E:ℂ:=Complex.exp ((t*M^α*(1-α):ℝ)*Complex.I)
  change (∫x in (3/4)*M..(5/4)*M,f x)=((M^(1-α/2)/L:ℝ):ℂ)*E*((L:ℂ)*G)
  rw [hF,intervalIntegral.integral_congr hEq,intervalIntegral.integral_const_mul,Complex.real_smul]
  change (M:ℂ)*(((M^(-(α/2)):ℝ):ℂ)*E*G)=((M^(1-α/2)/L:ℝ):ℂ)*E*((L:ℂ)*G)
  have hPow:M*M^(-(α/2))=M^(1-α/2):=by
    conv_lhs => lhs;rw [← Real.rpow_one M]
    rw [← Real.rpow_add hM,show 1+ -(α/2)=1-α/2 by ring]
  have hc:((M:ℂ)*((M^(-(α/2)):ℝ):ℂ))=((M^(1-α/2):ℝ):ℂ):=by exact_mod_cast hPow
  have hLc:(L:ℂ)≠0:=by exact_mod_cast hPos.ne'
  rw [show (M:ℂ)*(((M^(-(α/2)):ℝ):ℂ)*E*G)=((M:ℂ)*((M^(-(α/2)):ℝ):ℂ))*E*G by ring,hc,Complex.ofReal_div]
  field_simp
  <;> ring

end
end R532
