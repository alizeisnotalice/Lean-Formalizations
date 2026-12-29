module
public import R532.ActualCFJLZParsevalPhysical

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform Filter
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff Topology
noncomputable section
set_option maxHeartbeats 1800000

def originalQbump:ContDiffBump (0:ℝ):=⟨1,3/2,by norm_num,by norm_num⟩
def originalQ:LinePacket:=
    (originalQbump.hasCompactSupport.toSchwartzMap (originalQbump.contDiff (n:=⊤))).postcompCLM Complex.ofRealCLM

@[simp] theorem originalQ_apply (s:ℝ):originalQ s=(originalQbump s:ℂ):=rfl

theorem originalQ_compact:HasCompactSupport (originalQ:ℝ→ℂ):=by
  have he:(originalQ:ℝ→ℂ)=fun s=>((originalQbump s:ℝ):ℂ):=by funext s; rfl
  rw [he]
  exact originalQbump.hasCompactSupport.comp_left (g:=Complex.ofReal) Complex.ofReal_zero

theorem originalQ_support:Function.support (originalQ:ℝ→ℂ)⊆Ioo (-2) 2:=by
  intro s hs
  have hh:s∈Function.support (originalQbump:ℝ→ℝ):=by
    intro h; exact hs (by simp [h])
  rw [originalQbump.support_eq,Metric.mem_ball,Real.dist_eq,sub_zero] at hh
  exact abs_lt.mp (hh.trans (by norm_num [originalQbump]))

theorem originalQ_one {s:ℝ}(hs:|s|≤1):originalQ s=1:=by
  rw [originalQ_apply,originalQbump.one_of_mem_closedBall]
  · norm_num
  · simpa [Metric.mem_closedBall,Real.dist_eq,originalQbump] using hs

def Ωbase:LinePacket:=𝓕⁻ originalQ

theorem Ωbase_zero_ne:Ωbase 0≠0:=by
  unfold Ωbase
  rw [lineFourierInv_integral]
  simp only [linePhase,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,originalQ_apply]
  have h:0<∫s,originalQbump s:=integral_pos_of_integrable_nonneg_ne_zero originalQbump.continuous
    (originalQbump.continuous.integrable_of_hasCompactSupport originalQbump.hasCompactSupport)
    (fun s=>originalQbump.nonneg) (x:=0) (by rw [originalQbump.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [originalQbump]))]; norm_num)
  have he:(∫s:ℝ,((originalQbump s:ℝ):ℂ))=(↑(∫s:ℝ,(originalQbump s:ℝ)):ℂ):=integral_ofReal (𝕜:=ℂ)
  rw [he]
  exact_mod_cast h.ne'

def lineScale (a:ℝ)(ha:a≠0):ℝ≃L[ℝ]ℝ:=(LinearEquiv.smulOfNeZero ℝ ℝ a ha : ℝ≃ₗ[ℝ]ℝ).toContinuousLinearEquiv
@[simp] theorem lineScale_apply (a:ℝ)(ha:a≠0)(x:ℝ):lineScale a ha x=a*x:=rfl

def narrowFrequency (a:ℝ)(ha:0<a):LinePacket:=
    (↑a⁻¹:ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (lineScale a⁻¹ (inv_ne_zero ha.ne')) originalQ

theorem narrowFrequency_apply (a:ℝ)(ha:0<a)(x:ℝ):
    narrowFrequency a ha x=(↑a⁻¹:ℂ)*originalQ (a⁻¹*x):=by simp [narrowFrequency]

theorem narrowFrequency_inverse (a:ℝ)(ha:0<a)(x:ℝ):
    𝓕⁻ (narrowFrequency a ha) x=Ωbase (a*x):=by
  rw [lineFourierInv_integral,Ωbase,lineFourierInv_integral]
  have he:(fun s=>linePhase s x*narrowFrequency a ha s)=fun s=>(↑a⁻¹:ℂ)*(linePhase (a⁻¹*s) (a*x)*originalQ (a⁻¹*s)):=by
    funext s
    rw [narrowFrequency_apply]
    have hh:linePhase s x=linePhase (a⁻¹*s) (a*x):=by
      unfold linePhase
      congr 2
      field_simp [ha.ne']
    rw [hh]; ring
  rw [he,integral_const_mul]
  have hhscale:=Measure.integral_comp_mul_left (fun s=>linePhase s (a*x)*originalQ s) (a⁻¹)
  rw [hhscale]
  simp only [abs_inv,inv_inv,abs_of_pos ha,Complex.real_smul]
  have hh:(a:ℂ)≠0:=by exact_mod_cast ha.ne'
  push_cast
  field_simp [hh]

/-- A genuine compact-frequency Schwartz time window ≥1 in modulus on
[-1,1], as required before original Lemma 2.7. -/
theorem exists_original_timeWindow:
    ∃Ω:LinePacket,∃R:ℝ,0<R ∧ Function.support ((𝓕 Ω:LinePacket):ℝ→ℂ)⊆Icc (-R) R ∧
      ∀t:ℝ,|t|≤1→1≤‖Ω t‖:=by
  let u:=‖Ωbase 0‖
  have hu:0<u:=norm_pos_iff.mpr Ωbase_zero_ne
  have hcont:Continuous (fun t:ℝ=>‖Ωbase t‖):=Ωbase.continuous.norm
  obtain ⟨a,ha,hclose⟩:=Metric.continuousAt_iff.mp (hcont.continuousAt (x:=0)) (u/2) (by positivity)
  let b:=a/2
  have hb:0<b:=by dsimp [b]; positivity
  let Ω:LinePacket:=(↑(2/u):ℂ) • 𝓕⁻ (narrowFrequency b hb)
  refine ⟨Ω,2*b,by positivity,?_,?_⟩
  · intro ξ hξ
    have hq:originalQ (b⁻¹*ξ)≠0:=by
      intro hh
      apply hξ
      change 𝓕 Ω ξ=0
      rw [show Ω=(↑(2/u):ℂ) • 𝓕⁻ (narrowFrequency b hb) by rfl,FourierTransform.fourier_smul,
        FourierTransform.fourier_fourierInv_eq,SchwartzMap.smul_apply,narrowFrequency_apply,hh,mul_zero,smul_zero]
    have hh:=abs_lt.mpr (originalQ_support hq)
    rw [abs_mul,abs_of_pos (inv_pos.mpr hb)] at hh
    have hx:|ξ|≤2*b:=by
      have hh':|ξ|/b<2:=by simpa [div_eq_mul_inv,mul_comm] using hh
      exact ((div_lt_iff₀ hb).mp hh').le
    exact abs_le.mp hx
  · intro t ht
    have hd:dist (b*t) 0<a:=by
      rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos hb]
      have hh:=mul_le_mul_of_nonneg_left ht hb.le
      dsimp [b] at hh ⊢
      nlinarith
    have hh:=hclose hd
    rw [Real.dist_eq] at hh
    have hh':u/2<‖Ωbase (b*t)‖:=by
      have h₁:-(u/2)<‖Ωbase (b*t)‖-u:=(abs_lt.mp hh).1
      linarith
    rw [show Ω=(↑(2/u):ℂ) • 𝓕⁻ (narrowFrequency b hb) by rfl,SchwartzMap.smul_apply,narrowFrequency_inverse,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hu).2 (by linarith)

end
end R532.Decoupling
