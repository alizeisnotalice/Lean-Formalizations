module
public import R532.ShortInteriorMultiplierScale

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

theorem shortInteriorJapanese_power {u:ℝ}(hu:0<u)(s:ℝ):
    actualJapanese u^s=u^s*(1+(u⁻¹)^2)^(s/2):=by
  unfold actualJapanese
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul (by positivity:0≤1+u^2)]
  have hE:1+u^2=u^2*(1+(u⁻¹)^2):=by field_simp;ring
  rw [hE,Real.mul_rpow (by positivity) (by positivity),←Real.rpow_natCast_mul hu.le]
  congr 1 <;> ring_nf

theorem shortInteriorHighSymbol_eq {A u:ℝ}(hA:0<A)(s s₀ γ:ℝ):
    A^(-s)*shortInteriorLog A^(-γ)*shortInteriorHighSymbol s s₀ γ A |u|=
    (1-glideCutoff u)*actualJapanese u^s₀*actualJapanese (A*u)^(-s)*shortInteriorLog (A*u)^(-γ):=by
  have hJ:∀x:ℝ,actualJapanese |x|=actualJapanese x:=by intro x;unfold actualJapanese;rw [sq_abs]
  have hL:∀x:ℝ,shortInteriorLog |x|=shortInteriorLog x:=by intro x;change Real.log (Real.exp 1+actualJapanese |x|)=_;rw [hJ];rfl
  have hC:glideCutoff |u|=glideCutoff u:=by rcases le_total 0 u with h|h;rw [abs_of_nonneg h];rw [abs_of_nonpos h,glideCutoff_even]
  by_cases hu:u=0
  · subst u;rw [abs_zero,shortInteriorHighSymbol_zero s s₀ γ A le_rfl (by norm_num),glideCutoff_one (by norm_num),sub_self];ring
  have hv:0 < |u|:=abs_pos.mpr hu
  have hav:0<A*|u|:=mul_pos hA hv
  rw [←hC,←hJ u,←hJ (A*u),←hL (A*u),abs_mul,abs_of_pos hA]
  rw [shortInteriorJapanese_power hv,shortInteriorJapanese_power hav,Real.mul_rpow hA.le hv.le,mul_inv]
  unfold shortInteriorHighSymbol shortInteriorHighCorrection shortInteriorBesselCorrection shortInteriorHighCut shortInteriorHighFactor
  rw [Real.div_rpow (shortInteriorLog_pos _).le (shortInteriorLog_pos _).le]
  have hE:|u|^s₀*|u|^(-s)=|u|^(-(s-s₀)):=by rw [←Real.rpow_add hv];congr 1;ring
  have hE':shortInteriorLog A^(-γ)≠0:=(Real.rpow_pos_of_pos (shortInteriorLog_pos _) _).ne'
  rw [div_eq_mul_inv]
  -- rearrange the exact powers without inequalities
  calc
    _=(1-glideCutoff |u|)*(1+|u|⁻¹^2)^(s₀/2)*(1+(A⁻¹*|u|⁻¹)^2)^(-s/2)*
        (A^(-s)*|u|^(-(s-s₀)))*shortInteriorLog (A*|u|)^(-γ):=by field_simp
    _=_:=by rw [←hE];ring

theorem shortInteriorMultiplier_measurable {m:ℝ→ℝ}(hm:Measurable m)(g:GlideSchwartz):
    Measurable (shortInteriorMultiplier m g):=by
  unfold shortInteriorMultiplier
  have hP:Measurable (fun z:ℝ×ℝ=>Complex.exp ((2*Real.pi*z.2*z.1:ℝ)*Complex.I)):=by fun_prop
  have hQ:Measurable (fun z:ℝ×ℝ=>(m |z.2|:ℂ)):=Complex.continuous_ofReal.measurable.comp (hm.comp (continuous_abs.measurable.comp measurable_snd))
  exact ((hP.mul (hQ.mul ((𝓕 g).continuous.measurable.comp measurable_snd))).stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

theorem shortInteriorHighSymbol_measurable (s s₀ γ A:ℝ):Measurable (shortInteriorHighSymbol s s₀ γ A):=by
  unfold shortInteriorHighSymbol shortInteriorHighCorrection shortInteriorHighCut shortInteriorBesselCorrection shortInteriorHighFactor
  have hC:=glideCutoff_smooth.continuous.measurable
  have hL:=shortInteriorLog_smooth.continuous.measurable
  fun_prop

end
end R532
