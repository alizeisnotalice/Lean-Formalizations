module
public import R604.ActualFrequencyProjection

@[expose] public section
namespace R604
open MeasureTheory Set Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section

structure BoundedFrequencySymbol (n:ℕ) where
  value : Ambient n→ℂ
  measurable : Measurable value
  bound : ℝ
  bounded : ∀ξ,‖value ξ‖≤bound

def BoundedFrequencySymbol.mul {n:ℕ} (m k:BoundedFrequencySymbol n):BoundedFrequencySymbol n where
  value ξ:=m.value ξ*k.value ξ
  measurable:=m.measurable.mul k.measurable
  bound:=max m.bound 0*max k.bound 0
  bounded ξ:=by
    rw [norm_mul]
    exact mul_le_mul (m.bounded ξ |>.trans (le_max_left _ _)) (k.bounded ξ |>.trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)

def BoundedFrequencySymbol.sub {n:ℕ} (m k:BoundedFrequencySymbol n):BoundedFrequencySymbol n where
  value ξ:=m.value ξ-k.value ξ
  measurable:=m.measurable.sub k.measurable
  bound:=m.bound+k.bound
  bounded ξ:=(norm_sub_le _ _).trans (add_le_add (m.bounded ξ) (k.bounded ξ))

def BoundedFrequencySymbol.one (n:ℕ):BoundedFrequencySymbol n where
  value _:=1
  measurable:=measurable_const
  bound:=1
  bounded _:=by simp

theorem BoundedFrequencySymbol.memLp_mul {n:ℕ} (m:BoundedFrequencySymbol n) (f:AmbientL2 n):
    MemLp (fun ξ=>m.value ξ*f ξ) 2 volume:=by
  exact (Lp.memLp f).of_le_mul (m.measurable.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun ξ=>by rw [norm_mul];exact mul_le_mul_of_nonneg_right (m.bounded ξ) (norm_nonneg _)))

def boundedFrequencyMul {n:ℕ} (m:BoundedFrequencySymbol n) (f:AmbientL2 n):AmbientL2 n:=
  (m.memLp_mul f).toLp (fun ξ=>m.value ξ*f ξ)

theorem boundedFrequencyMul_ae {n:ℕ} (m:BoundedFrequencySymbol n) (f:AmbientL2 n):
    (boundedFrequencyMul m f:Ambient n→ℂ)=ᵐ[volume] (fun ξ=>m.value ξ*f ξ):=
  MemLp.coeFn_toLp _

/-- Literal Fourier conjugation of multiplication by an honest
measurable bounded symbol, not an abstract comparison operator. -/
def actualBoundedMultiplier {n:ℕ} (m:BoundedFrequencySymbol n) :
    AmbientL2 n→ₗ[ℂ] AmbientL2 n where
  toFun f:=(Lp.fourierTransformₗᵢ (Ambient n) ℂ).symm
    (boundedFrequencyMul m ((Lp.fourierTransformₗᵢ (Ambient n) ℂ) f))
  map_add' f g:=by
    let F:=Lp.fourierTransformₗᵢ (Ambient n) ℂ
    apply F.injective
    change F (F.symm (boundedFrequencyMul m (F (f+g))))=
      F (F.symm (boundedFrequencyMul m (F f))+F.symm (boundedFrequencyMul m (F g)))
    simp only [map_add,LinearIsometryEquiv.apply_symm_apply]
    apply Lp.ext
    filter_upwards [boundedFrequencyMul_ae m ((F f)+(F g)),boundedFrequencyMul_ae m (F f),
      boundedFrequencyMul_ae m (F g),Lp.coeFn_add (F f) (F g),
      Lp.coeFn_add (boundedFrequencyMul m (F f)) (boundedFrequencyMul m (F g))] with ξ h hF hG hA hB
    rw [h,hA,hB,Pi.add_apply,Pi.add_apply,hF,hG,mul_add]
  map_smul' c f:=by
    let F:=Lp.fourierTransformₗᵢ (Ambient n) ℂ
    apply F.injective
    change F (F.symm (boundedFrequencyMul m (F (c • f))))=
      F (c • F.symm (boundedFrequencyMul m (F f)))
    simp only [map_smul,LinearIsometryEquiv.apply_symm_apply]
    apply Lp.ext
    filter_upwards [boundedFrequencyMul_ae m (c • F f),boundedFrequencyMul_ae m (F f),
      Lp.coeFn_smul c (F f),Lp.coeFn_smul c (boundedFrequencyMul m (F f))] with ξ h hF hA hB
    simp only [h,hA,hB,Pi.smul_apply,hF,smul_eq_mul]
    ring

theorem actualBoundedMultiplier_fourier {n:ℕ} (m:BoundedFrequencySymbol n) (f:AmbientL2 n):
    (𝓕 (actualBoundedMultiplier m f):AmbientL2 n)=boundedFrequencyMul m (𝓕 f):=by
  change (Lp.fourierTransformₗᵢ (Ambient n) ℂ) ((Lp.fourierTransformₗᵢ (Ambient n) ℂ).symm _) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem actualBoundedMultiplier_fourier_ae {n:ℕ} (m:BoundedFrequencySymbol n) (f:AmbientL2 n):
    ((𝓕 (actualBoundedMultiplier m f):AmbientL2 n):Ambient n→ℂ)=ᵐ[volume]
      fun ξ=>m.value ξ*(𝓕 f:AmbientL2 n) ξ:=by
  rw [actualBoundedMultiplier_fourier]
  exact boundedFrequencyMul_ae _ _

/-- The exact multiplier identity on the complement of any measurable
bad set passes through the actual Fourier projector, simultaneously
for arbitrary genuine L² inputs. -/
theorem actual_multiplier_good_identity {n:ℕ} (m l:BoundedFrequencySymbol n)
    (S:Set (Ambient n)) (hS:MeasurableSet S)
    (hGood:∀ᵐξ:Ambient n ∂volume,ξ∉S→m.value ξ=l.value ξ) (f:AmbientL2 n):
    actualBoundedMultiplier m f=
      actualBoundedMultiplier l f+actualBoundedMultiplier m (actualFrequencyProjection n S hS f)-
      actualBoundedMultiplier l (actualFrequencyProjection n S hS f):=by
  let F:=Lp.fourierTransformₗᵢ (Ambient n) ℂ
  apply F.injective
  rw [map_sub,map_add]
  apply Lp.ext
  change ((𝓕 (actualBoundedMultiplier m f):AmbientL2 n):Ambient n→ℂ)=ᵐ[volume] ((F (actualBoundedMultiplier l f)+F (actualBoundedMultiplier m (actualFrequencyProjection n S hS f))-F (actualBoundedMultiplier l (actualFrequencyProjection n S hS f)):AmbientL2 n):Ambient n→ℂ)
  filter_upwards [actualBoundedMultiplier_fourier_ae m f,actualBoundedMultiplier_fourier_ae l f,
    actualBoundedMultiplier_fourier_ae m (actualFrequencyProjection n S hS f),
    actualBoundedMultiplier_fourier_ae l (actualFrequencyProjection n S hS f),
    frequencyRestriction_ae n S hS (𝓕 f),hGood,
    Lp.coeFn_add (F (actualBoundedMultiplier l f)) (F (actualBoundedMultiplier m (actualFrequencyProjection n S hS f))),
    Lp.coeFn_sub (F (actualBoundedMultiplier l f)+F (actualBoundedMultiplier m (actualFrequencyProjection n S hS f)))
      (F (actualBoundedMultiplier l (actualFrequencyProjection n S hS f)))] with ξ hm hl hmp hlp hP hG hAdd hSub
  rw [actualFrequencyProjection_fourier] at hmp hlp
  change (F (actualBoundedMultiplier l f):AmbientL2 n) ξ=_ at hl
  change (F (actualBoundedMultiplier m (actualFrequencyProjection n S hS f)):AmbientL2 n) ξ=_ at hmp
  change (F (actualBoundedMultiplier l (actualFrequencyProjection n S hS f)):AmbientL2 n) ξ=_ at hlp
  rw [hm,hSub,Pi.sub_apply,hAdd,Pi.add_apply,hl,hmp,hlp,hP]
  by_cases h:ξ∈S
  · rw [indicator_of_mem h]
    ring
  · rw [indicator_of_notMem h,hG h]
    ring

end
end R604
