module
public import R532.Gliding.ShortTimeNearFinite
public import R532.ActualKernelAmplitudeSecond
public import R532.ActualKernelTruncatedHigh

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff
noncomputable section

theorem shortPhysicalSecond_global (s γ:ℝ):
    ∃C>0,∀x>0,
      |deriv (deriv (actualPhysicalAmplitude s γ 0 0)) x| ≤
        C*actualPhysicalAmplitude s γ 0 0 x/x^2:=by
  let G:=actualPhysicalAmplitude s γ 0 0
  have hG:ContDiff ℝ ∞ G:=actualBesselWeight_smooth s γ 0 0 1
  have hG₀:∀x,0<G x:=fun x=>actualBesselWeight_pos s γ 0 0 1 x
  have hG₂:Continuous (deriv (deriv G)):=(contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hG).2).2.continuous
  have hRatio:Continuous (fun x=> |deriv (deriv G) x|/G x):=hG₂.abs.div hG.continuous (fun x=>(hG₀ x).ne')
  obtain ⟨M,hM⟩:=isCompact_Icc.exists_bound_of_continuousOn hRatio.continuousOn (s:=Icc (0:ℝ) 1)
  let C:=max (max 1 M) ((|s|+|γ|)^2+2*|s|+4*|γ|)
  have hC:0<C:=zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨C,hC,?_⟩
  intro x hx
  by_cases hx₁:1≤x
  · have H:=actualPhysicalAmplitude_second_bound s γ 0 0 hx₁
    simp only [abs_zero,add_zero,mul_zero] at H
    refine H.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    have HH:(|s|+|γ|)^2+2*|s|+4*|γ|≤C:=le_max_right _ _
    exact (mul_le_mul_of_nonneg_left HH (hG₀ x).le).trans_eq (mul_comm _ _)
  · have H:=hM x ⟨hx.le,(lt_of_not_ge hx₁).le⟩
    have hPos:0≤|deriv (deriv G) x|/G x:=div_nonneg (abs_nonneg _) (hG₀ x).le
    rw [Real.norm_of_nonneg hPos] at H
    have HH:|deriv (deriv G) x| ≤C*G x:=(div_le_iff₀ (hG₀ x)).mp (H.trans ((le_max_right _ _).trans (le_max_left _ _)))
    exact HH.trans (le_div_self (by positivity [hG₀ x]) (by positivity) (by nlinarith only [(lt_of_not_ge hx₁).le,hx,sq_nonneg (x-1)]))

theorem shortScaledAmplitude_exact {N:ℝ}(hN:1≤N)(s γ:ℝ):
    actualBesselWeight s γ 0 0 N=fun y=> (N^s*actualLogWeight γ 0 0 N/actualLogWeight γ 0 0 1)*actualPhysicalAmplitude s γ 0 0 (N*y):=by
  funext y
  have hN₀:0<N:=zero_lt_one.trans_le hN
  have hJ:0<actualJapanese (N*y):=zero_lt_one.trans_le (actualJapanese_ge_one _)
  unfold actualPhysicalAmplitude
  rw [actualBesselWeight_exact s γ 0 0 hN,actualBesselWeight_exact s γ 0 0 le_rfl,one_mul,div_one,
    Real.div_rpow hJ.le hN₀.le,Real.rpow_neg hN₀.le,div_inv_eq_mul]
  field_simp [(actualLogWeight_pos γ 0 0 1).ne',(actualLogWeight_pos γ 0 0 (N*y)).ne'] <;> ring

theorem shortScaledAmplitude_second (s γ:ℝ):
    ∃C>0,∀N≥1,∀y>0,
      |deriv (deriv (actualBesselWeight s γ 0 0 N)) y| ≤
        C*actualBesselWeight s γ 0 0 N y/y^2:=by
  obtain ⟨C,hC,hB⟩:=shortPhysicalSecond_global s γ
  refine ⟨C,hC,?_⟩
  intro N hN y hy
  let c:=N^s*actualLogWeight γ 0 0 N/actualLogWeight γ 0 0 1
  let G:=actualPhysicalAmplitude s γ 0 0
  let F:=actualBesselWeight s γ 0 0 N
  have hN₀:0<N:=zero_lt_one.trans_le hN
  have hc:0<c:=by unfold c;positivity [actualLogWeight_pos γ 0 0 N,actualLogWeight_pos γ 0 0 1]
  have HE:F=fun y=>c*G (N*y):=shortScaledAmplitude_exact hN s γ
  have hG:ContDiff ℝ ∞ G:=actualBesselWeight_smooth s γ 0 0 1
  have hD:deriv F=fun y=>c*N*deriv G (N*y):=by
    funext z
    rw [HE]
    have H:=(((hG.differentiable (by norm_num) (N*z)).hasDerivAt).comp z ((hasDerivAt_id z).const_mul N)).const_mul c
    convert H.deriv using 1 <;> simp only [id_eq,mul_one,Function.comp_apply] <;> ring
  have hDD:deriv (deriv F) y=c*N^2*deriv (deriv G) (N*y):=by
    rw [hD]
    have H:=((((contDiff_infty_iff_deriv.mp hG).2.differentiable (by norm_num) (N*y)).hasDerivAt).comp y ((hasDerivAt_id y).const_mul N)).const_mul (c*N)
    convert H.deriv using 1 <;> simp only [id_eq,mul_one,Function.comp_apply] <;> ring
  change |deriv (deriv F) y| ≤C*F y/y^2
  rw [hDD,abs_mul,abs_of_nonneg (by positivity : 0≤c*N^2),HE]
  calc
    _≤c*N^2*(C*G (N*y)/(N*y)^2):=mul_le_mul_of_nonneg_left (hB (N*y) (by positivity)) (by positivity)
    _=_:=by field_simp [hN₀.ne',hy.ne'] <;> ring

end
end R532
