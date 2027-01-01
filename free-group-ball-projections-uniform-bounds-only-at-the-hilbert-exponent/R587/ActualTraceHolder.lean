module
public import R587.ActualTraceRegularizedPower
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
@[expose] public section
noncomputable section
namespace R587
open Set Filter
open scoped CStarAlgebra ComplexOrder Topology ContinuousFunctionalCalculus

variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

theorem freeMoment_nonneg (τ:RealTracialState A){D:A}(hD:0≤D){a:ℝ}(ha:0≤a):0 ≤ freeMoment τ D a:=by
  unfold freeMoment
  apply τ.nonneg
  exact (cfc_nonneg_iff _ _ (Real.continuous_rpow_const ha).continuousOn hD.isSelfAdjoint).mpr
    (fun x hx=>Real.rpow_nonneg (spectrum_nonneg_of_nonneg hD hx) _)

theorem cfc_shift_tendsto (D:A)(hD:0≤D){a:ℝ}(ha:0≤a):
    Tendsto (fun ε:ℝ=>cfc (fun x:ℝ=>x^a) (D+ε•1)) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (cfc (fun x:ℝ=>x^a) D)):=by
  have hε:Tendsto (fun ε:ℝ=>D+ε•(1:A)) (𝓝[Ioi (0:ℝ)] 0) (𝓝 D):=by
    have H:Continuous (fun ε:ℝ=>D+ε•(1:A)):=by fun_prop
    have H' :Tendsto (fun ε:ℝ=>D+ε•(1:A)) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (D+(0:ℝ)•1)):=H.continuousAt (x:=0) |>.tendsto.mono_left nhdsWithin_le_nhds
    simpa using H'
  have hPos:∀ᶠ ε:ℝ in 𝓝[Ioi (0:ℝ)] 0,0<ε:=self_mem_nhdsWithin
  have hUpper:∀ᶠ ε:ℝ in 𝓝[Ioi (0:ℝ)] 0,ε≤1:=
    (eventually_le_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds
  have hN:‖(1:A)‖≤1:=CStarRing.norm_coe_unitary_le_one (1:unitary A)
  have hMem:∀ᶠ ε:ℝ in 𝓝[Ioi (0:ℝ)] 0,spectrum ℝ (D+ε•(1:A))⊆Icc 0 (‖D‖+1):=by
    filter_upwards [hPos,hUpper] with ε hε₀ hε₁
    have hDε:0≤D+ε•(1:A):=add_nonneg hD (smul_nonneg hε₀.le zero_le_one)
    intro x hx
    refine ⟨spectrum_nonneg_of_nonneg hDε hx,?_⟩
    have hxN:=spectrum.norm_le_norm_of_mem hx
    have H:‖D+ε•(1:A)‖≤‖D‖+1:=(norm_add_le _ _).trans (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hε₀]
      have :=mul_le_mul hε₁ hN (norm_nonneg _) (by norm_num)
      linarith)
    have hxAbs:|x|≤‖D+ε•(1:A)‖:=by simpa [Real.norm_eq_abs] using hxN
    exact (le_abs_self _).trans (hxAbs.trans H)
  have hDspec:spectrum ℝ D⊆Icc 0 (‖D‖+1):=by
    intro x hx
    have hxAbs:|x|≤‖D‖:=by simpa [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem hx
    exact ⟨spectrum_nonneg_of_nonneg hD hx,(le_abs_self _).trans (hxAbs.trans (by linarith))⟩
  have hSelf:∀ᶠ ε:ℝ in 𝓝[Ioi (0:ℝ)] 0,IsSelfAdjoint (D+ε•(1:A)):=hPos.mono
    (fun ε hε=>(add_nonneg hD (smul_nonneg hε.le zero_le_one)).isSelfAdjoint)
  exact hε.cfc isCompact_Icc _ hMem hSelf hDspec hD.isSelfAdjoint (Real.continuous_rpow_const ha).continuousOn

theorem freeMoment_shift_tendsto (τ:ComplexTracialState A)(D:A)(hD:0≤D){a:ℝ}(ha:0≤a):
    Tendsto (fun ε:ℝ=>freeMoment τ.realTrace (D+ε•1) a) (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 (freeMoment τ.realTrace D a)):=by
  have H:=cfc_shift_tendsto D hD ha
  have HH:=Complex.continuous_re.tendsto _ |>.comp (τ.complexTrace.continuous.tendsto _ |>.comp H)
  simpa only [τ.re_eq,freeMoment,Function.comp_def] using HH

/-- Actual noncommutative Hölder pairing for arbitrary bounded elements
of a tracial C*-algebra. The zero-spectrum case is obtained by genuine
positive regularization and spectral continuity. -/
theorem actual_tracial_Holder (τ:ComplexTracialState A)(X Y:A){p q:ℝ}
    (hp:1<p)(hq:1<q)(hPQ:1/p+1/q=1):
    ‖τ.complexTrace (star X*Y)‖≤freeTracialNorm τ.realTrace X p*freeTracialNorm τ.realTrace Y q:=by
  have hp₀:0<p:=by linarith
  have hq₀:0<q:=by linarith
  have hL:=freeMoment_shift_tendsto τ (star X*X) (star_mul_self_nonneg _) (a:=p/2) (by positivity)
  have hR:=freeMoment_shift_tendsto τ (star Y*Y) (star_mul_self_nonneg _) (a:=q/2) (by positivity)
  have hL':Tendsto (fun ε:ℝ=>(freeMoment τ.realTrace (regularizedSquare X ε) (p/2))^(1/p)) (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 (freeTracialNorm τ.realTrace X p)):=
    (Real.continuous_rpow_const (by positivity:0≤1/p)).tendsto _ |>.comp hL
  have hR':Tendsto (fun ε:ℝ=>(freeMoment τ.realTrace (regularizedSquare Y ε) (q/2))^(1/q)) (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 (freeTracialNorm τ.realTrace Y q)):=
    (Real.continuous_rpow_const (by positivity:0≤1/q)).tendsto _ |>.comp hR
  apply ge_of_tendsto (hL'.mul hR')
  exact (show ∀ᶠ ε:ℝ in 𝓝[Ioi (0:ℝ)] 0,0<ε from self_mem_nhdsWithin).mono
    (fun ε hε=>regularized_trace_strip τ X Y hε hp hq hPQ)

end R587
