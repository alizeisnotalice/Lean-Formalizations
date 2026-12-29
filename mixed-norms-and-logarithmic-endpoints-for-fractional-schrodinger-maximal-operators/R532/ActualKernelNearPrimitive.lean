module
public import R532.ActualKernelEnvelopeRayPartial
public import R532.ActualKernelNearEnvelope

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

/-- Uniform bound for every finite sharp partial physical ray; this is
stronger than the corresponding limit bound and allows an actual smooth
cutoff without a separate annular summation. -/
theorem actualKernel_near_primitive {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)(γ κ τ:ℝ):
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ δ : ℝ, δ = 1 ∨ δ = -1 → ∀ R ≥ 0,

      ‖∫ξ in 0..R,actualFractionalPhysicalRayIntegrand α δ s γ κ τ t r ξ‖≤
        C*r^(-actualKernelKappa α s)/actualLogWeight γ κ τ (1/r):=by
  obtain ⟨C,hC,hB⟩:=actualEnvelopeRay_partial_uniform hα hα1 hs hs1 γ κ τ
  refine ⟨C,hC,fun t ht r hr hr1 δ hδ R hR=>?_⟩
  let N:=1/r
  let q:=(α/(1-α))*max (1/2-s) 0
  have hN:1≤N:=(le_div_iff₀ hr).2 (by simpa using hr1)
  have hN0:0<N:=zero_lt_one.trans_le hN
  have hNr:r*N=1:=by dsimp[N];field_simp
  let W:=actualLogWeight γ κ τ N
  have hW:0<W:=actualLogWeight_pos γ κ τ N
  have hPos:0<N^(s-1)*W:=mul_pos (Real.rpow_pos_of_pos hN0 _) hW
  have H(t δ:ℝ)(ht:0≤t∧t≤1)(hδ:δ=1∨δ= -1):
      ‖∫ξ in 0..R,actualFractionalPhysicalRayIntegrand α δ s γ κ τ t r ξ‖≤
        C*r^(-actualKernelKappa α s)/actualLogWeight γ κ τ (1/r):=by
    let T:=t*N^α
    have hT:0≤T:=mul_nonneg ht.1 (Real.rpow_nonneg hN0.le _)
    have hTN:T≤N^α:=by simpa [T] using mul_le_mul_of_nonneg_right ht.2 (Real.rpow_nonneg hN0.le α)
    have h:=hB N hN T hT hTN δ hδ (R/N) (div_nonneg hR hN0.le)
    have hEq:=actualEnvelopeOscillation_physical_rescale α δ s γ κ τ t r (N:=N) (T:=T) (R:=R/N)
      hN (div_nonneg hR hN0.le) rfl hNr
    rw [show N*(R/N)=R by field_simp] at hEq
    rw [hEq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hPos] at h
    have h':‖∫ξ in 0..R,actualFractionalPhysicalRayIntegrand α δ s γ κ τ t r ξ‖≤
      C*N^q/(N^(s-1)*W):=(le_div_iff₀ hPos).2 (by rw [mul_comm];exact h)
    refine h'.trans_eq ?_
    rw [actualKernelKappa_eq hα hα1]
    change _=C*r^(-(1-s+q))/W
    have hrp:r^(-(1-s+q))=N^(1-s+q):=by dsimp[N];rw [one_div,Real.inv_rpow hr.le,Real.rpow_neg hr.le]
    rw [hrp]
    have he:N^(1-s+q)*N^(s-1)=N^q:=by
      rw [←Real.rpow_add hN0,show 1-s+q+(s-1)=q by ring]
    field_simp [hW.ne',(Real.rpow_pos_of_pos hN0 (s-1)).ne']
    rw [←he]
    ring
  rcases le_total 0 t with h|h
  · exact H t δ ⟨h,by simpa [abs_of_nonneg h] using ht⟩ hδ
  · have hδ':(-δ)=1∨(-δ)= -1:=by rcases hδ with rfl|rfl <;> norm_num
    have he:(∫ξ in 0..R,actualFractionalPhysicalRayIntegrand α δ s γ κ τ t r ξ)=
        (starRingEnd ℂ) (∫ξ in 0..R,actualFractionalPhysicalRayIntegrand α (-δ) s γ κ τ (-t) r ξ):=by
      simp_rw [intervalIntegral.integral_of_le hR]
      rw [←integral_conj]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro ξ hξ
      have HH:=actualFractionalPhysicalRay_time_conj α s γ κ τ (-t) r δ ξ
      rwa [neg_neg] at HH
    rw [he,Complex.norm_conj]
    exact H (-t) (-δ) ⟨neg_nonneg.mpr h,by simpa [abs_of_nonpos h] using ht⟩ hδ'

end
end R532
