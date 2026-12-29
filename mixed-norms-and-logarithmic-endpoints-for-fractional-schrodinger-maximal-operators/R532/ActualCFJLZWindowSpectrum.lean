module
public import R532.ActualCFJLZWindowedWavePacket

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 2500000

def cyclePhase (φ:ℝ→ℝ)(u:ℝ):ℝ:=phaseExtension φ (twoPi*u)/twoPi

theorem cyclePhase_smooth {φ:ℝ→ℝ}(hf:ContDiffOn ℝ ∞ φ phaseDomain):ContDiff ℝ ∞ (cyclePhase φ):=
  ((phaseExtension_smooth hf).comp (contDiff_const.mul contDiff_id)).div_const _

theorem cyclePhase_deriv (φ:ℝ→ℝ)(hf:ContDiffOn ℝ ∞ φ phaseDomain)(u:ℝ):
    deriv (cyclePhase φ) u=deriv (phaseExtension φ) (twoPi*u):=by
  unfold cyclePhase
  rw [deriv_div_const]
  have h:=((phaseExtension_smooth hf).differentiable (by simp)).differentiableAt (x:=twoPi*u) |>.hasDerivAt
  have h':HasDerivAt (fun v:ℝ=>phaseExtension φ (twoPi*v)) (deriv (phaseExtension φ) (twoPi*u)*twoPi) u:=by
    convert h.comp u ((hasDerivAt_id u).const_mul twoPi) using 1 <;> try rfl
    simp
  rw [h'.deriv]
  field_simp [twoPi_pos.ne']

theorem cyclePhase_iterated (φ:ℝ→ℝ)(hf:ContDiffOn ℝ ∞ φ phaseDomain)(u:ℝ)(n:ℕ):
    iteratedDeriv n (cyclePhase φ) u=twoPi^n*iteratedDeriv n (phaseExtension φ) (twoPi*u)/twoPi:=by
  unfold cyclePhase
  rw [iteratedDeriv_div_const,iteratedDeriv_comp_const_mul ((phaseExtension_smooth hf).of_le (by simp))]

def originalSingleSpectralRaw (q Ω:LinePacket)(φ:ℝ→ℝ)(ν H K y:ℝ)(ξ:Plane):ℂ:=
  (↑(K^2):ℂ)*q (H*(twoPi*ξ 0-ν))*
    Complex.exp ((↑(-y*twoPi*ξ 0):ℂ)*Complex.I)*
    𝓕 Ω (K^2*(ξ 1-cyclePhase φ (ξ 0)))

theorem originalSingleSpectral_smooth (q Ω:LinePacket)(φ:ℝ→ℝ)(hf:ContDiffOn ℝ ∞ φ phaseDomain)
    (ν H K y:ℝ):ContDiff ℝ ∞ (originalSingleSpectralRaw q Ω φ ν H K y):=by
  have hφ:=cyclePhase_smooth hf
  have hΩ:ContDiff ℝ ∞ (⇑(𝓕 Ω:LinePacket)) :=(𝓕 Ω:LinePacket).smooth'
  have hq:ContDiff ℝ ∞ (q:ℝ→ℂ):=q.smooth'
  have h₀:ContDiff ℝ ∞ (fun x:Plane=>x 0):=(PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 2=>ℝ) 0).contDiff
  have h₁:ContDiff ℝ ∞ (fun x:Plane=>x 1):=(PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 2=>ℝ) 1).contDiff
  have hReal:ContDiff ℝ ∞ (fun x:ℝ=>(x:ℂ)):=Complex.ofRealCLM.contDiff
  unfold originalSingleSpectralRaw
  fun_prop

theorem originalSingleSpectral_support (q Ω:LinePacket)(φ:ℝ→ℝ)(ν H K y R:ℝ)
    (hS:Function.support (q:ℝ→ℂ)⊆Icc (-2) 2)
    (hΩ:Function.support ((𝓕 Ω:LinePacket):ℝ→ℂ)⊆Icc (-R) R)
    (ξ:Plane)(hn:originalSingleSpectralRaw q Ω φ ν H K y ξ ≠ 0):
    |H*(twoPi*ξ 0-ν)| ≤ 2 ∧ |K^2*(ξ 1-cyclePhase φ (ξ 0))| ≤ R:=by
  have hq':q (H*(twoPi*ξ 0-ν))≠0:=by intro hz; apply hn; simp [originalSingleSpectralRaw,hz]
  have hΩ':𝓕 Ω (K^2*(ξ 1-cyclePhase φ (ξ 0)))≠0:=by intro hz; apply hn; simp [originalSingleSpectralRaw,hz]
  exact ⟨abs_le.mpr (hS hq'),abs_le.mpr (hΩ hΩ')⟩

theorem continuous_planePair : Continuous (fun x:ℝ×ℝ=>planePair x.1 x.2):=by
  unfold planePair
  have h:Continuous (fun x:ℝ×ℝ=> (![x.1,x.2]:Fin 2→ℝ)):=by
    apply continuous_pi
    intro i; fin_cases i <;> simp <;> fun_prop
  convert (PiLp.continuous_toLp 2 (β:=fun _ : Fin 2=>ℝ)).comp h using 1
  funext x; rfl

theorem originalSingleSpectral_compact (q Ω:LinePacket)(φ:ℝ→ℝ)(hf:ContDiffOn ℝ ∞ φ phaseDomain)
    (ν H K y R:ℝ)(hH:0 < H)(hK:0 < K)
    (hS:Function.support (q:ℝ→ℂ)⊆Icc (-2) 2)
    (hΩ:Function.support ((𝓕 Ω:LinePacket):ℝ→ℂ)⊆Icc (-R) R):
    HasCompactSupport (originalSingleSpectralRaw q Ω φ ν H K y):=by
  let G:=fun p:ℝ×ℝ=>planePair ((ν+p.1/H)/twoPi) (cyclePhase φ ((ν+p.1/H)/twoPi)+p.2/K^2)
  have hc:Continuous G:=by
    have hφ:Continuous (cyclePhase φ):=(cyclePhase_smooth hf).continuous
    have h:Continuous (fun p:ℝ×ℝ=>((ν+p.1/H)/twoPi,cyclePhase φ ((ν+p.1/H)/twoPi)+p.2/K^2)):=by fun_prop
    exact continuous_planePair.comp h
  have hKc:IsCompact (G '' ((Icc (-2:ℝ) 2)×ˢ(Icc (-R) R))):=(isCompact_Icc.prod isCompact_Icc).image hc
  apply hKc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hKc.isClosed
  intro ξ hξ
  have hh:=originalSingleSpectral_support q Ω φ ν H K y R hS hΩ ξ hξ
  refine ⟨(H*(twoPi*ξ 0-ν),K^2*(ξ 1-cyclePhase φ (ξ 0))),⟨abs_le.mp hh.1,abs_le.mp hh.2⟩,?_⟩
  have he:(ν+H*(twoPi*ξ 0-ν)/H)/twoPi=ξ 0:=by field_simp [hH.ne',twoPi_pos.ne']; ring
  ext i
  fin_cases i <;> simp [G,he] <;> field_simp [hH.ne',hK.ne'] <;> ring

def originalSingleSpectral (q Ω:LinePacket)(φ:ℝ→ℝ)(hf:ContDiffOn ℝ ∞ φ phaseDomain)
    (ν H K y R:ℝ)(hH:0 < H)(hK:0 < K)
    (hS:Function.support (q:ℝ→ℂ)⊆Icc (-2) 2)
    (hΩ:Function.support ((𝓕 Ω:LinePacket):ℝ→ℂ)⊆Icc (-R) R):Packet:=
  (originalSingleSpectral_compact q Ω φ hf ν H K y R hH hK hS hΩ).toSchwartzMap
    (originalSingleSpectral_smooth q Ω φ hf ν H K y)

def originalSinglePhysical (q Ω:LinePacket)(φ:ℝ→ℝ)(hf:ContDiffOn ℝ ∞ φ phaseDomain)
    (ν H K y R:ℝ)(hH:0 < H)(hK:0 < K)
    (hS:Function.support (q:ℝ→ℂ)⊆Icc (-2) 2)
    (hΩ:Function.support ((𝓕 Ω:LinePacket):ℝ→ℂ)⊆Icc (-R) R):Packet:=
  𝓕⁻ (originalSingleSpectral q Ω φ hf ν H K y R hH hK hS hΩ)

theorem originalSinglePhysical_forwardSupport (q Ω:LinePacket)(φ:ℝ→ℝ)(hf:ContDiffOn ℝ ∞ φ phaseDomain)
    (ν H K y R:ℝ)(hH:0 < H)(hK:0 < K)
    (hS:Function.support (q:ℝ→ℂ)⊆Icc (-2) 2)
    (hΩ:Function.support ((𝓕 Ω:LinePacket):ℝ→ℂ)⊆Icc (-R) R):
    ForwardSupport (originalSinglePhysical q Ω φ hf ν H K y R hH hK hS hΩ)
      {ξ| |twoPi*ξ 0-ν| ≤ 2/H ∧ |ξ 1-cyclePhase φ (ξ 0)| ≤ R/K^2}:=by
  intro ξ hξ
  have hh:originalSingleSpectralRaw q Ω φ ν H K y ξ ≠ 0:=by
    simpa [originalSinglePhysical,originalSingleSpectral] using hξ
  have he:=originalSingleSpectral_support q Ω φ ν H K y R hS hΩ ξ hh
  rw [abs_mul,abs_of_pos hH,abs_mul,abs_of_pos (sq_pos_of_pos hK)] at he
  exact ⟨(le_div_iff₀ hH).2 (by linarith [he.1]),(le_div_iff₀ (sq_pos_of_pos hK)).2 (by linarith [he.2])⟩

end
end R532.Decoupling
