module
public import R532.Gliding.ShortTimeNearRay
public import R532.ActualKernelNearEnvelope

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval ContDiff
noncomputable section

theorem shortKernel_near_nonneg_time {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)(γ κ τ:ℝ):
    ∃C:ℝ,0<C∧∀t∈Icc (0:ℝ) 1,∀ r : ℝ, 0 < r → r ≤ 1 →
      ‖actualFractionalKernel α s γ κ τ t r‖≤C*r^(s-1)/actualLogWeight γ κ τ (1/r)*max 1 ((t*(1/r)^α)^(max (1/2-s) 0/(1-α))):=by
  obtain ⟨A,hA,hRay⟩:=shortEnvelopeRay_partial_time hα hα1 hs hs1 γ κ τ
  obtain ⟨P,hP,hEnv⟩:=actualBesselWeight_envelope hs (show 0<s/2 by positivity) γ κ τ
  refine ⟨A/Real.pi,div_pos hA Real.pi_pos,fun t ht r hr hr1=>?_⟩
  let N:=1/r
  let T:=t*N^α
  have hN:1≤N:=(le_div_iff₀ hr).2 (by simpa using hr1)
  have hN0:0<N:=zero_lt_one.trans_le hN
  have hT:0≤T:=mul_nonneg ht.1 (Real.rpow_nonneg hN0.le _)
  have hTN:T≤N^α:=by dsimp[T];simpa using mul_le_mul_of_nonneg_right ht.2 (Real.rpow_nonneg hN0.le α)
  have hX:r*N=1:=by dsimp[N];field_simp
  let D:=actualLogWeight γ κ τ N
  have hD:0<D:=actualLogWeight_pos γ κ τ N
  have hScale:0<N^(s-1)*D:=mul_pos (Real.rpow_pos_of_pos hN0 _) hD
  have H:=actualEnvelopePhysicalKernel_exact hα hα1 hs (show 0<s/2 by positivity)
    (show s/2<s by linarith) hP hN hT γ κ τ t r rfl hX
    (fun y hy=>(hEnv N hN y (zero_lt_one.trans_le hy)).2 hy)
  let Btime:=max 1 (T^(max (1/2-s) 0/(1-α)))
  have hBound(d:ℝ)(hd:d=1∨d= -1):‖actualEnvelopeRay α d s γ κ τ N T‖≤A*Btime:=by
    have hLim:=actualEnvelopeRay_exists hα hα1 hT hd hs (show 0<s/2 by positivity) (show s/2<s by linarith) hP hN γ κ τ
      (fun y hy=>(hEnv N hN y (zero_lt_one.trans_le hy)).2 hy)
    exact le_of_tendsto hLim.norm (by filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR;exact hRay N hN T hT hTN d hd R hR)
  have hBound1:=hBound 1 (Or.inl rfl)
  have hBound2:=hBound (-1) (Or.inr rfl)
  have hNorm: (N^(s-1)*D)*(2*Real.pi)*‖actualFractionalKernel α s γ κ τ t r‖≤2*A*Btime:=by
    have hH:=congrArg norm H
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat,abs_of_pos Real.pi_pos] at hH
    change |N^(s-1)| *|D| *(2*Real.pi)*‖actualFractionalKernel α s γ κ τ t r‖=
      ‖actualEnvelopeRay α 1 s γ κ τ N T+actualEnvelopeRay α (-1) s γ κ τ N T‖ at hH
    rw [abs_of_pos (Real.rpow_pos_of_pos hN0 _),abs_of_pos hD] at hH
    rw [hH]
    exact (norm_add_le _ _).trans ((add_le_add hBound1 hBound2).trans_eq (by change A*Btime+A*Btime=2*A*Btime;ring))
  have hPos:0<N^(s-1)*D*(2*Real.pi):=mul_pos hScale (by positivity)
  have hI:‖actualFractionalKernel α s γ κ τ t r‖≤(2*A*Btime)/(N^(s-1)*D*(2*Real.pi)):=
    (le_div_iff₀ hPos).2 (by rw [mul_comm];exact hNorm)
  calc
    _ ≤ (2*A*Btime)/(N^(s-1)*D*(2*Real.pi)):=hI
    _ = (A/Real.pi)*(N^(s-1))⁻¹/D*Btime:=by ring
    _ = (A/Real.pi)*r^(s-1)/D*Btime:=by unfold N;rw [one_div,Real.inv_rpow hr.le,inv_inv]
    _ = _:=rfl

theorem shortKernel_near_time {α s:ℝ}(hα:0<α)(hα₁:α<1)(hs:0<s)(hs₁:s<1)(γ:ℝ):
    ∃C>0,∀t:ℝ, |t|≤1→∀x:ℝ,0< |x|→ |x|≤1→
      ‖actualFractionalKernel α s γ 0 0 t x‖≤
      C*|x| ^(s-1)/actualLogWeight γ 0 0 (1/ |x|)*max 1 ((|t| *(1/ |x|)^α)^(max (1/2-s) 0/(1-α))):=by
  obtain ⟨C,hC,hB⟩:=shortKernel_near_nonneg_time hα hα₁ hs hs₁ γ 0 0
  refine ⟨C,hC,fun t ht x hx hx1=>?_⟩
  have hX:actualFractionalKernel α s γ 0 0 t x=actualFractionalKernel α s γ 0 0 t |x|:=by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h,actualFractionalKernel_even]
  rw [hX]
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
    exact hB t ⟨h,by simpa [abs_of_nonneg h] using ht⟩ |x| hx hx1
  · have H:=actualKernel_time_conj hα hα₁ hs (neg_nonneg.mpr h) hx hx1 γ 0 0
    rw [neg_neg] at H
    rw [H,Complex.norm_conj,abs_of_nonpos h]
    exact hB (-t) ⟨neg_nonneg.mpr h,by simpa [abs_of_nonpos h] using ht⟩ |x| hx hx1

end
end R532
