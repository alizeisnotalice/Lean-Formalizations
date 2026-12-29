module
public import R532.Gliding.Evolution
public import R532.DivergeCore

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform Finset
open scoped Classical Topology ENNReal NNReal FourierTransform SchwartzMap BigOperators ContDiff
noncomputable section
set_option maxHeartbeats 3000000

/-- Countably prescribed actual Fourier multiplier spaces. -/
structure GlideInputs where
  p : ℕ → ℝ≥0∞
  p_ge : ∀j,1 ≤ p j
  symbol : ℕ → ℝ → ℂ
  smooth : ∀j,(symbol j).HasTemperateGrowth

instance glide_fact (P:GlideInputs)(j:ℕ):Fact (1 ≤ P.p j):=⟨P.p_ge j⟩

abbrev GlideWeightedSpace (P:GlideInputs)(j:ℕ):=Lp ℂ (P.p j) (volume:Measure ℝ)

def glideWeighted (P:GlideInputs)(j:ℕ):GlideSchwartz →L[ℂ] GlideWeightedSpace P j:=
  SchwartzMap.toLpCLM ℂ ℂ (P.p j) volume ∘L
    SchwartzMap.fourierMultiplierCLM ℂ (P.symbol j)

def glideReal (f:GlideSchwartz):Prop:=∀x,(f x).im=0

def glideStep (n:ℕ):ℝ:=(1/2)^n

theorem glideStep_pos (n:ℕ):0<glideStep n:=by unfold glideStep;positivity

theorem glideStep_le_one (n:ℕ):glideStep n ≤ 1:=pow_le_one₀ (by norm_num) (by norm_num)

theorem glideStep_tendsto:Tendsto glideStep atTop (𝓝 0):=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

def glideBand (n:ℕ):ℝ:=glideStep n/8

structure GlideStage where
  f : GlideSchwartz
  times : Finset ℚ
  E : Set ℝ

def glideInputHypothesis (P:GlideInputs)(α:ℝ)(c:ℝ≥0∞):Prop:=
  ∀(a B η eps:ℝ),0<a → a<1/4 → 1 ≤ B → 0<η → 0<eps → ∀k:ℕ,
    ∃s:GlideStage,glideReal s.f ∧ MeasurableSet s.E ∧ 
      ‖s.f.toLp 2‖ ≤ eps ∧ (∀j ≤ k,‖glideWeighted P j s.f‖ ≤ eps) ∧ 
      (∀t ∈ s.times,a<(t:ℝ) ∧ (t:ℝ)<2*a) ∧ 
      (∀x ∈ s.E,∃t ∈ s.times,1 ≤ ‖glideObserve α (t:ℝ) s.f x‖) ∧ 
      (∀l r:ℝ,-B ≤ l → r ≤ B → c*volume (Icc l r) ≤ volume (s.E∩Icc l r)+ENNReal.ofReal η)

def glideFourierBound (s:GlideStage):ℝ:=∫x,‖(𝓕 s.f) x‖

theorem glideFourierBound_nonneg (s:GlideStage):0 ≤ glideFourierBound s:=integral_nonneg (fun _=>norm_nonneg _)

def glidePastBound (xs:List GlideStage):ℝ:=(xs.map glideFourierBound).sum

theorem glidePastBound_nonneg (xs:List GlideStage):0 ≤ glidePastBound xs:=by
  induction xs with
  | nil=>simp [glidePastBound]
  | cons x xs ih=>exact add_nonneg (glideFourierBound_nonneg x) ih

def glidePastCount (xs:List GlideStage):ℕ:=(xs.map (fun s=>s.times.card)).sum

theorem glidePastCount_le (xs:List GlideStage)(s:GlideStage)(hs:s ∈ xs):
    s.times.card ≤ glidePastCount xs:=by
  induction xs with
  | nil=>simp at hs
  | cons x xs ih=>
    rcases List.mem_cons.mp hs with rfl|hs
    · change _ ≤ s.times.card+glidePastCount xs
      omega
    · change _ ≤ x.times.card+glidePastCount xs
      exact (ih hs).trans (Nat.le_add_left _ _)

def glideAmplitude (xs:List GlideStage):ℝ:=glidePastBound xs+(xs.length:ℝ)+2

theorem glideAmplitude_pos (xs:List GlideStage):0<glideAmplitude xs:=by
  unfold glideAmplitude
  linarith [glidePastBound_nonneg xs,Nat.cast_nonneg (α:=ℝ) xs.length]

theorem glideObserve_smul (α t:ℝ)(f:GlideSchwartz)(d:ℂ)(x:ℝ):
    glideObserve α t (d•f) x=d*glideObserve α t f x:=by
  unfold glideObserve
  rw [Real.fourierInv_eq',Real.fourierInv_eq']
  simp only [glideWaveFourier,fourier_smul,SchwartzMap.smul_apply,smul_eq_mul]
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun y=>by ring)

def GlideNextSpec (P:GlideInputs)(α:ℝ)(c:ℝ≥0∞)(xs:List GlideStage)(s:GlideStage):Prop:=
  glideReal s.f ∧ MeasurableSet s.E ∧ ‖s.f.toLp 2‖ ≤ glideStep xs.length ∧ 
    (∀j ≤ xs.length,‖glideWeighted P j s.f‖ ≤ glideStep xs.length) ∧ 
    (∀v ∈ xs,((v.times.card:ℝ)+1)*‖s.f.toLp 2‖ ≤ glideStep xs.length) ∧ 
    (∀t ∈ s.times,glideBand xs.length<(t:ℝ) ∧ (t:ℝ)<2*glideBand xs.length) ∧ 
    (∀x ∈ s.E,∃t ∈ s.times,glideAmplitude xs ≤ ‖glideObserve α (t:ℝ) s.f x‖) ∧ 
    (∀l r:ℝ,-((xs.length:ℝ)+1) ≤ l → r ≤ (xs.length:ℝ)+1 →
      c*volume (Icc l r) ≤ volume (s.E∩Icc l r)+ENNReal.ofReal (glideStep xs.length))

theorem glideNext_exists (P:GlideInputs)(α:ℝ)(c:ℝ≥0∞)
    (h:glideInputHypothesis P α c)(xs:List GlideStage):
    ∃s,GlideNextSpec P α c xs s:=by
  let n:=xs.length
  let b:=glideAmplitude xs
  let D:ℝ:=(glidePastCount xs:ℝ)+1
  let eps:=glideStep n/(b*D)
  have hb:0<b:=glideAmplitude_pos xs
  have hD:1 ≤ D:=by unfold D;linarith [Nat.cast_nonneg (α:=ℝ) (glidePastCount xs)]
  have hD0:0<D:=by linarith
  have ha:0<glideBand n:=div_pos (glideStep_pos n) (by norm_num)
  have ha':glideBand n<1/4:=by unfold glideBand;linarith [glideStep_le_one n]
  have heps:0<eps:=div_pos (glideStep_pos n) (mul_pos hb hD0)
  obtain ⟨s,hReal,hMeas,h2,hW,hTime,hLarge,hProp⟩:=h (glideBand n) (n+1) (glideStep n) eps
    ha ha' (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (glideStep_pos n) heps n
  let S:GlideStage:={s with f:=(b:ℂ)•s.f}
  have hL2:‖S.f.toLp 2‖=b*‖s.f.toLp 2‖:=by
    change ‖SchwartzMap.toLpCLM ℂ ℂ 2 volume ((b:ℂ)•s.f)‖=_
    rw [map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hb.le]
    rfl
  have hBound:b*eps=glideStep n/D:=by unfold eps;field_simp [hb.ne',hD0.ne']
  have hU:glideStep n/D ≤ glideStep n:=div_le_self (glideStep_pos n).le hD
  have hNorm:‖S.f.toLp 2‖ ≤ glideStep n/D:=by rw [hL2,←hBound];exact mul_le_mul_of_nonneg_left h2 hb.le
  refine ⟨S,?_,hMeas,hNorm.trans hU,?_,?_,hTime,?_,hProp⟩
  · intro x
    change (((b:ℂ)•s.f) x).im=0
    simp [SchwartzMap.smul_apply,Complex.mul_im,hReal x]
  · intro j hj
    change ‖glideWeighted P j ((b:ℂ)•s.f)‖ ≤ glideStep n
    rw [map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hb.le]
    exact ((mul_le_mul_of_nonneg_left (hW j hj) hb.le).trans_eq hBound).trans hU
  · intro v hv
    have hc:((v.times.card:ℝ)+1) ≤ D:=by
      unfold D
      have hh:(v.times.card:ℝ)≤(glidePastCount xs:ℝ):=by exact_mod_cast glidePastCount_le xs v hv
      exact add_le_add_left hh _
    calc
      _ ≤ D*(glideStep n/D):=mul_le_mul hc hNorm (norm_nonneg _) hD0.le
      _=_:=by field_simp [hD0.ne'];rfl
  · intro x hx
    obtain ⟨t,ht,hL⟩:=hLarge x hx
    refine ⟨t,ht,?_⟩
    change b ≤ ‖glideObserve α (t:ℝ) ((b:ℂ)•s.f) x‖
    rw [glideObserve_smul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hb.le]
    exact le_mul_of_one_le_right hb.le hL

def glideNext (P:GlideInputs)(α:ℝ)(c:ℝ≥0∞)
    (h:glideInputHypothesis P α c)(xs:List GlideStage):GlideStage:=
  Classical.choose (glideNext_exists P α c h xs)

theorem glideNext_spec (P:GlideInputs)(α:ℝ)(c:ℝ≥0∞)
    (h:glideInputHypothesis P α c)(xs:List GlideStage):
    GlideNextSpec P α c xs (glideNext P α c h xs):=
  Classical.choose_spec (glideNext_exists P α c h xs)

def glidePrefix (P:GlideInputs)(α:ℝ)(c:ℝ≥0∞)(h:glideInputHypothesis P α c):ℕ → List GlideStage
  | 0=>[]
  | n+1=>let xs:=glidePrefix P α c h n;xs++[glideNext P α c h xs]

def glideSequence (P:GlideInputs)(α:ℝ)(c:ℝ≥0∞)(h:glideInputHypothesis P α c)(n:ℕ):GlideStage:=
  glideNext P α c h (glidePrefix P α c h n)

theorem glidePrefix_len (P:GlideInputs)(α:ℝ)(c:ℝ≥0∞)(h:glideInputHypothesis P α c):
    ∀n,(glidePrefix P α c h n).length=n:=by
  intro n;induction n with
  | zero=>rfl
  | succ n ih=>simp [glidePrefix,ih]

theorem glidePrefix_eq (P:GlideInputs)(α:ℝ)(c:ℝ≥0∞)(h:glideInputHypothesis P α c):
    ∀n,glidePrefix P α c h n=(List.range n).map (glideSequence P α c h):=by
  intro n;induction n with
  | zero=>rfl
  | succ n ih=>
    rw [List.range_succ,List.map_append]
    change glidePrefix P α c h n++[glideSequence P α c h n]=_
    rw [ih]
    rfl

theorem glideSequence_in_prefix (P:GlideInputs)(α:ℝ)(c:ℝ≥0∞)(h:glideInputHypothesis P α c)
    {i j:ℕ}(hij:i<j):glideSequence P α c h i ∈ glidePrefix P α c h j:=by
  rw [glidePrefix_eq]
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr hij,rfl⟩

theorem glideSequence_spec (P:GlideInputs)(α:ℝ)(c:ℝ≥0∞)(h:glideInputHypothesis P α c)(n:ℕ):
    GlideNextSpec P α c (glidePrefix P α c h n) (glideSequence P α c h n):=
  glideNext_spec P α c h _

end
end R532
