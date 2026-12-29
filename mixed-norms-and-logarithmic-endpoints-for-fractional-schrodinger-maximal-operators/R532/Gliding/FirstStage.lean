module
public import R532.Gliding.FirstAmplitude
public import R532.Gliding.FirstCandidateNorm

@[expose] public section
namespace R532
open MeasureTheory Set Filter Asymptotics FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap NNReal
noncomputable section

def glideFirstInputs (α γ κ:ℝ):GlideInputs:=
  glidePaperInputs (fun _=>1) (fun _=>le_rfl) (α/2) 0 γ κ

theorem glideFirstWeighted_eq (α γ κ:ℝ)(f:GlideSchwartz)(j:ℕ):
    ‖glideWeighted (glideFirstInputs α γ κ) j f‖=
      ‖(SchwartzMap.fourierMultiplierCLM ℂ (glidePaperSymbol (α/2) 0 γ κ) f).toLp 1‖:=rfl

theorem glideReal_smul_real {f:GlideSchwartz}(hf:glideReal f)(r:ℝ):glideReal ((r:ℂ)•f):=by
  intro x
  rw [SchwartzMap.smul_apply,smul_eq_mul,Complex.mul_im,hf x,Complex.ofReal_im]
  ring

theorem glideFirst_good_observe {α a A c γ κ B N L:ℝ}(hα:0<α)(hB:1≤B)(hN:0<N)
    (hR:0<glideBandHighScale A N)(hS:0<glideBandLowScale α a c N)
    (hUV:glideLowBand α a c N*N≤A*N)
    (Z:ℤ→ℝ)(hZ:∀i,Z i∈glideJitterInterval)(T:Finset ℚ)(E:ℤ→Set ℝ)
    (hTimes:∀t∈T,(t:ℝ)∈Set.Ioo a (2*a))
    (hPhases:∀n∈glideRealCenters B (glidePhysicalStep α N),∀y∈Set.Icc (1/4:ℝ) (3/4),y∉E n→∃t∈T,
      ∀i∈glideJitterOffsets (glideRecurrenceM c N) n,3/4<Real.cos
        (glideRecurrenceU α N t*|y-((i-n:ℤ):ℝ)-Z i| ^(-α/(1-α))))
    (hSum:∀n:ℤ,|glidePhysicalStep α N*(n:ℝ)|≤B→∀y∈Set.Icc (1/4:ℝ) (3/4),∀Z:ℤ→ℝ,
      (∀i,Z i∈glideJitterInterval)→∀t:ℝ,a≤t→t≤2*a→
      (∀i∈glideJitterOffsets (glideRecurrenceM c N) n,
        3/4<Real.cos (glideRecurrenceU α N t*(glideJitterDistance n i y Z)^(-α/(1-α))))→
      L*Real.log (Real.log N)≤
        (glideQuarterRotation*(∑i∈glideCenters B (glidePhysicalStep α N),
          glideScaledAngular α t γ κ (glideLowBand α a c N*N) (A*N) N (y-((i-n:ℤ):ℝ)-Z i))).re):
    ∀x∈glideGoodHalfCells B (glidePhysicalStep α N) E,∃t∈T,
      glideFirstAmplitude L γ κ N≤
        ‖glideObserve α (t:ℝ) (glideFirstCandidate α a A c γ κ B N Z hR hS) x‖:=by
  let h:=glidePhysicalStep α N
  have hh:0<h:=Real.rpow_pos_of_pos hN _
  intro x hx
  obtain ⟨n,hn,hy⟩:=Set.mem_iUnion₂.mp hx
  let y:=x/h-(n:ℝ)
  change y∈Set.Icc (1/4:ℝ) (3/4)\E n at hy
  obtain ⟨t,ht,hP⟩:=hPhases n hn y hy.1 hy.2
  have hn':|h*(n:ℝ)|≤B:=(glideRealCenters_mem hB hh).mp hn
  have ht':a≤(t:ℝ) ∧ (t:ℝ)≤2*a:=⟨(hTimes t ht).1.le,(hTimes t ht).2.le⟩
  have H:=hSum n hn' y hy.1 Z hZ t ht'.1 ht'.2 hP
  have H':=glideFirstCandidate_point_lower hα hR hS hUV Z n y (t:ℝ) H
  have hxEq:h*((n:ℝ)+y)=x:=by unfold y;field_simp;ring
  rw [hxEq] at H'
  exact ⟨t,ht,H'⟩

theorem glideFirst_scale_stage {α γ κ:ℝ}{f:GlideSchwartz}{A C eps:ℝ}{T:Finset ℚ}{E:Set ℝ}
    (hA:0<A)(hC:0<C)(heps:0<eps)(hBig:C/eps≤A)
    (hReal:glideReal f)(hE:MeasurableSet E)
    (h2:‖f.toLp 2‖≤C)
    (h1:‖(SchwartzMap.fourierMultiplierCLM ℂ (glidePaperSymbol (α/2) 0 γ κ) f).toLp 1‖≤C)
    (hObs:∀x∈E,∃t∈T,A≤‖glideObserve α (t:ℝ) f x‖):
    ∃g:GlideSchwartz,glideReal g ∧ ‖g.toLp 2‖≤eps ∧
      (∀j:ℕ,‖glideWeighted (glideFirstInputs α γ κ) j g‖≤eps)∧
      ∀x∈E,∃t∈T,1≤‖glideObserve α (t:ℝ) g x‖:=by
  let r:=A⁻¹
  have hr:0<r:=inv_pos.mpr hA
  have hC':r*C≤eps:=by
    have H: C≤eps*A:=by linarith [(div_le_iff₀ heps).mp hBig]
    change A⁻¹*C≤eps
    calc
      _≤A⁻¹*(eps*A):=mul_le_mul_of_nonneg_left H hr.le
      _=eps:=by field_simp
  let g:GlideSchwartz:=(r:ℂ)•f
  refine ⟨g,glideReal_smul_real hReal r,?_,?_,?_⟩
  · have H:(g.toLp 2)= (r:ℂ)•(f.toLp 2):=by
      change (SchwartzMap.toLpCLM ℂ ℂ 2 volume) ((r:ℂ)•f)=_
      rw [map_smul];rfl
    rw [H,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left h2 hr.le).trans hC'
  · intro j
    unfold g
    rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,glideFirstWeighted_eq]
    exact (mul_le_mul_of_nonneg_left h1 hr.le).trans hC'
  · intro x hx
    obtain ⟨t,ht,H⟩:=hObs x hx
    refine ⟨t,ht,?_⟩
    unfold g
    rw [glideObserve_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact (show 1=r*A by unfold r;rw [inv_mul_cancel₀ hA.ne']).le.trans (mul_le_mul_of_nonneg_left H hr.le)

end
end R532
