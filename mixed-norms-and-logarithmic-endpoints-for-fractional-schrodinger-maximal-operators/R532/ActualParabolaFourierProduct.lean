module
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set FourierTransform Finset
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap Convolution
noncomputable section
set_option maxHeartbeats 1000000

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Packet := SchwartzMap Plane ℂ

/-- Genuine pointwise complex multiplication on the Schwartz space. -/
def packetMul (f g : Packet) : Packet :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g

@[simp] theorem packetMul_apply (f g : Packet) (x : Plane) :
    packetMul f g x = f x * g x := by
  simp [packetMul, SchwartzMap.pairing_apply_apply]

/-- The negative-frequency convention is immaterial to decoupling.
Here it is useful because Mathlib's convolution is defined through Fourier inversion. -/
def packetFreq (f : Packet) : Packet := 𝓕⁻ f

theorem packetFreq_mul (f g : Packet) :
    packetFreq (packetMul f g) =
      SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (packetFreq f) (packetFreq g) := by
  symm
  rw [← FourierTransform.fourierInv_fourier_eq (F:=Packet)
    (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (packetFreq f) (packetFreq g))]
  simp [packetFreq, packetMul, SchwartzMap.fourier_convolution]

theorem packetFreq_mul_apply (f g : Packet) (x : Plane) :
    packetFreq (packetMul f g) x =
      ∫ t, packetFreq f t * packetFreq g (x-t) := by
  rw [packetFreq_mul, SchwartzMap.convolution_apply, MeasureTheory.convolution_def]
  rfl

/-- Actual Fourier support; no formal algebraic or frequency-surrogate model. -/
def HasFreq (f : Packet) (S : Set Plane) : Prop :=
  Function.support (packetFreq f) ⊆ S

theorem hasFreq_mono {f : Packet} {S T : Set Plane} (h : HasFreq f S) (hst : S ⊆ T) :
    HasFreq f T := h.trans hst

theorem hasFreq_zero (S : Set Plane) : HasFreq (0 : Packet) S := by
  intro x hx
  exfalso
  simpa [packetFreq] using hx

theorem hasFreq_sum {ι : Type*} (s : Finset ι) (f : ι → Packet) (S : Set Plane)
    (h : ∀ i ∈ s, HasFreq (f i) S) : HasFreq (∑ i ∈ s, f i) S := by
  classical
  intro x hx
  by_contra hn
  have hz : ∀ i ∈ s, packetFreq (f i) x = 0 := by
    intro i hi
    by_contra hne
    exact hn (h i hi hne)
  have hf : packetFreq (∑ i ∈ s, f i) x = 0 := by
    simp only [packetFreq, FourierTransform.fourierInv_sum, SchwartzMap.sum_apply]
    exact Finset.sum_eq_zero hz
  exact hx hf

/-- The inverse-transform support of the actual product is contained in the Minkowski sum. -/
theorem hasFreq_mul {f g : Packet} {S T : Set Plane} (hf : HasFreq f S) (hg : HasFreq g T) :
    HasFreq (packetMul f g) {x | ∃ s ∈ S, ∃ t ∈ T, s+t=x} := by
  intro x hx
  by_contra h
  apply hx
  rw [packetFreq_mul_apply]
  have hz(t : Plane) : packetFreq f t * packetFreq g (x-t)=0 := by
    by_cases hft : packetFreq f t=0
    · simp [hft]
    · by_cases hgt : packetFreq g (x-t)=0
      · simp [hgt]
      · exfalso
        exact h ⟨t,hf hft,x-t,hg hgt,by abel⟩
  simp [hz]

/-- A true finite product with one separated factor and two copies of another. -/
def packetTriple (f g : Packet) := packetMul f (packetMul g g)

@[simp] theorem packetTriple_apply (f g : Packet) (x : Plane) :
    packetTriple f g x = f x * (g x)^2 := by
  simp [packetTriple,pow_two]

theorem hasFreq_triple {f g : Packet} {S T : Set Plane} (hf : HasFreq f S) (hg : HasFreq g T) :
    HasFreq (packetTriple f g) {x | ∃ s ∈ S, ∃ t₁ ∈ T, ∃ t₂ ∈ T, s+t₁+t₂=x} := by
  apply hasFreq_mono (hasFreq_mul hf (hasFreq_mul hg hg))
  rintro x ⟨s,hs,t,⟨t₁,h₁,t₂,h₂,rfl⟩,rfl⟩
  exact ⟨s,hs,t₁,h₁,t₂,h₂,by abel⟩

def packetSquareEnergy (f : Packet) : ℝ := ∫ x, ‖f x‖^2

theorem packet_pow_integrable (f : Packet) {p : ℕ} (hp : p ≠ 0) :
    Integrable (fun x => ‖f x‖^p) volume := by
  exact (f.memLp (p:ℝ≥0∞) (by exact_mod_cast hp)).integrable_norm_pow hp

theorem packetSquareEnergy_nonneg (f : Packet) : 0 ≤ packetSquareEnergy f :=
  integral_nonneg fun _ => sq_nonneg _

/-- Literal Plancherel, on the plane with Lebesgue measure. -/
theorem packetSquareEnergy_freq (f : Packet) :
    packetSquareEnergy (packetFreq f) = packetSquareEnergy f :=
  SchwartzMap.integral_norm_sq_fourierInv f

/-- Mixed L6 moment is the actual L2 square energy of a triple product. -/
theorem packetTriple_energy (f g : Packet) :
    packetSquareEnergy (packetTriple f g) = ∫ x, ‖f x‖^2*‖g x‖^4 := by
  unfold packetSquareEnergy
  apply integral_congr_ae
  filter_upwards with x
  simp [norm_mul,norm_pow]
  ring

theorem packetTriple_integrable (f g : Packet) :
    Integrable (fun x => ‖f x‖^2*‖g x‖^4) volume := by
  have h:=packet_pow_integrable (packetTriple f g) (p:=2) (by norm_num)
  convert h using 1
  ext x
  simp [norm_mul,norm_pow]
  ring

end
end R532.Decoupling
