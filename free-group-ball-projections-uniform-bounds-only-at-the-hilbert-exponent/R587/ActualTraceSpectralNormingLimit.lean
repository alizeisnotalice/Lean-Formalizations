module
public import R587.ActualTraceHolder
@[expose] public section
noncomputable section
namespace R587
open Set Filter MeasureTheory
open scoped CStarAlgebra ComplexOrder Topology

variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

/-- Genuine spectral dominated convergence including an atom at zero.
The positive factor t^d makes every zero spectral value harmless,
even for negative exponent of the shifted factor. -/
theorem spectral_shift_product_limit (τ:RealTracialState A){D:A}(hD:0≤D){d b:ℝ}
    (hd:0<d)(hdb:0<d+b):
    Tendsto (fun ε:ℝ=>∫x:spectrum ℝ D,(x:ℝ)^d*((x:ℝ)+ε)^b ∂tracialSpectralMeasure τ D hD.isSelfAdjoint)
      (𝓝[Ioi (0:ℝ)] 0) (𝓝 (freeMoment τ D (d+b))) :=by
  let μ:=tracialSpectralMeasure τ D hD.isSelfAdjoint
  let B:ℝ:=‖D‖+1
  have hB:0<B:=by unfold B; positivity
  have hX:∀x:spectrum ℝ D,0≤(x:ℝ):=fun x=>spectrum_nonneg_of_nonneg hD x.property
  have hXB:∀x:spectrum ℝ D,(x:ℝ)≤‖D‖:=fun x=>(le_abs_self _).trans (by
    simpa [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem x.property)
  have hC:∀ε:ℝ,0<ε → Continuous (fun x:spectrum ℝ D=>(x:ℝ)^d*((x:ℝ)+ε)^b):=by
    intro ε hε
    apply ((Real.continuous_rpow_const hd.le).comp continuous_subtypeVal).mul
    apply continuous_iff_continuousAt.mpr
    intro x
    have H : ContinuousAt (fun y:spectrum ℝ D => (y:ℝ)+ε) x :=
      (continuous_subtypeVal.continuousAt.add continuousAt_const)
    exact (Real.continuousAt_rpow_const (x.val+ε) b (Or.inl (add_pos_of_nonneg_of_pos (hX x) hε).ne')).comp_of_eq H rfl
  let K:ℝ:=B^(d+b)+B^d*B^b
  have hK:0≤K:=by unfold K;positivity
  have hBound:∀ε:ℝ,0<ε → ε≤1 → ∀x:spectrum ℝ D,‖(x:ℝ)^d*((x:ℝ)+ε)^b‖≤K:=by
    intro ε hε hε1 x
    have hx:=hX x
    rcases eq_or_lt_of_le hx with hz|hx₀
    · rw [←hz,Real.zero_rpow hd.ne',zero_mul,norm_zero]
      exact hK
    · rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg (by positivity) _))]
      by_cases hb:0≤b
      · have h₁:(x:ℝ)^d≤B^d:=Real.rpow_le_rpow hx (by dsimp [B];linarith [hXB x]) hd.le
        have h₂:((x:ℝ)+ε)^b≤B^b:=Real.rpow_le_rpow (by positivity) (by dsimp [B];linarith [hXB x]) hb
        exact (mul_le_mul h₁ h₂ (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hB.le _)).trans
          (le_add_of_nonneg_left (Real.rpow_nonneg hB.le _))
      · have h₂:((x:ℝ)+ε)^b≤(x:ℝ)^b:=Real.rpow_le_rpow_of_nonpos hx₀ (by linarith) (le_of_not_ge hb)
        calc
          _≤(x:ℝ)^d*(x:ℝ)^b:=mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg hx _)
          _=(x:ℝ)^(d+b):=(Real.rpow_add hx₀ d b).symm
          _≤B^(d+b):=Real.rpow_le_rpow hx (by dsimp [B];linarith [hXB x]) hdb.le
          _≤K:=le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg hB.le _))
  have hε:∀ᶠ ε:ℝ in 𝓝[Ioi (0:ℝ)] 0,0<ε:=self_mem_nhdsWithin
  have hε1:∀ᶠ ε:ℝ in 𝓝[Ioi (0:ℝ)] 0,ε≤1:=
    (eventually_le_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have hLim:∀x:spectrum ℝ D,Tendsto (fun ε:ℝ=>(x:ℝ)^d*((x:ℝ)+ε)^b)
      (𝓝[Ioi (0:ℝ)] 0) (𝓝 ((x:ℝ)^(d+b))):=by
    intro x
    rcases eq_or_lt_of_le (hX x) with hz|hx
    · simp only [←hz,Real.zero_rpow hd.ne',Real.zero_rpow hdb.ne',zero_mul]
      exact tendsto_const_nhds
    · have H:ContinuousAt (fun ε:ℝ=>(x:ℝ)^d*((x:ℝ)+ε)^b) 0:=by
        apply continuousAt_const.mul
        exact (Real.continuousAt_rpow_const ((x:ℝ)+0) b (Or.inl (by simpa using hx.ne'))).comp
          (continuousAt_const.add continuousAt_id)
      have H':Tendsto (fun ε:ℝ=>(x:ℝ)^d*((x:ℝ)+ε)^b) (𝓝[Ioi (0:ℝ)] 0)
          (𝓝 ((x:ℝ)^d*((x:ℝ)+0)^b)):=H.tendsto.mono_left nhdsWithin_le_nhds
      simpa [add_zero,←Real.rpow_add hx] using H'
  rw [freeMoment_spectral τ hD hdb.le]
  exact tendsto_integral_filter_of_dominated_convergence (fun _=>K)
    (hε.mono fun ε hε=>(hC ε hε).aestronglyMeasurable)
    ((hε.and hε1).mono fun ε h=>ae_of_all _ (hBound ε h.1 h.2))
    (integrable_const _)
    (ae_of_all _ hLim)

end R587
