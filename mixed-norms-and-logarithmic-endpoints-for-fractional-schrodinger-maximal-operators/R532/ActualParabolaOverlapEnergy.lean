module
public import R532.ActualParabolaFourierProduct
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set FourierTransform Finset
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1000000

@[simp] theorem packetFreq_sum {ι : Type*} (s : Finset ι) (f : ι → Packet) :
    packetFreq (∑ i∈s,f i)=∑ i∈s,packetFreq (f i) := by
  simp [packetFreq]

/-- At each frequency at most B actual summands are nonzero. -/
def freqMultiplicity {ι : Type*} (s:Finset ι) (f:ι→Packet) (B:ℕ) : Prop :=
  ∀ x:Plane, (s.filter fun i=>packetFreq (f i) x ≠ 0).card ≤ B

theorem packet_pointwise_overlap {ι : Type*} (s:Finset ι) (f:ι→Packet) {B:ℕ}
    (h:freqMultiplicity s f B) (x:Plane) :
    ‖packetFreq (∑i∈s,f i) x‖^2 ≤ (B:ℝ)*∑i∈s,‖packetFreq (f i) x‖^2 := by
  classical
  let t:=s.filter fun i=>packetFreq (f i) x ≠ 0
  have ht:t⊆s:=Finset.filter_subset _ _
  have hc:(t.card:ℝ)≤(B:ℝ):=by exact_mod_cast h x
  have eqs:(∑i∈s,packetFreq (f i) x)=∑i∈t,packetFreq (f i) x:=by
    symm
    apply Finset.sum_subset ht
    intro i hi hn
    by_contra hne
    exact hn (Finset.mem_filter.mpr ⟨hi,hne⟩)
  simp only [packetFreq_sum,SchwartzMap.sum_apply,eqs]
  calc
    ‖∑i∈t,packetFreq (f i) x‖^2 ≤ (∑i∈t,‖packetFreq (f i) x‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ (t.card:ℝ)*∑i∈t,‖packetFreq (f i) x‖^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (B:ℝ)*∑i∈s,‖packetFreq (f i) x‖^2 := by
      apply mul_le_mul hc _ (Finset.sum_nonneg fun i hi=>sq_nonneg _) (Nat.cast_nonneg _)
      exact Finset.sum_le_sum_of_subset_of_nonneg ht (fun i hi hn=>sq_nonneg _)

/-- Plancherel converts literal frequency multiplicity into the physical L2 bound. -/
theorem packet_overlap_energy {ι : Type*} (s:Finset ι) (f:ι→Packet) {B:ℕ}
    (h:freqMultiplicity s f B) :
    packetSquareEnergy (∑i∈s,f i) ≤ (B:ℝ)*∑i∈s,packetSquareEnergy (f i) := by
  classical
  rw [← packetSquareEnergy_freq (∑i∈s,f i)]
  have hh: ∀i∈s,Integrable (fun x=>‖packetFreq (f i) x‖^2) volume :=
    fun i _ => packet_pow_integrable _ (by norm_num)
  have hi:Integrable (fun x=>(B:ℝ)*∑i∈s,‖packetFreq (f i) x‖^2) volume :=
    (integrable_finsetSum _ hh).const_mul _
  calc
    packetSquareEnergy (packetFreq (∑i∈s,f i)) ≤
        ∫x,(B:ℝ)*∑i∈s,‖packetFreq (f i) x‖^2 :=
      integral_mono (packet_pow_integrable _ (by norm_num)) hi (packet_pointwise_overlap s f h)
    _ = (B:ℝ)*∑i∈s,packetSquareEnergy (f i) := by
      rw [integral_const_mul, integral_finsetSum _ hh]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      exact packetSquareEnergy_freq (f i)

@[simp] theorem packetTriple_sum {ι : Type*} (s:Finset ι) (f:ι→Packet) (g:Packet):
    packetTriple (∑i∈s,f i) g = ∑i∈s,packetTriple (f i) g := by
  ext x
  simp [Finset.sum_mul]

/-- Exact mixed (2,4) moment almost-orthogonality, with no assumed decoupling. -/
theorem packet_mixed_overlap {ι:Type*} (s:Finset ι) (f:ι→Packet)(g:Packet){B:ℕ}
    (h:freqMultiplicity s (fun i=>packetTriple (f i) g) B) :
    (∫x,‖(∑i∈s,f i) x‖^2*‖g x‖^4) ≤
      (B:ℝ)*∑i∈s,(∫x,‖f i x‖^2*‖g x‖^4) := by
  rw [← packetTriple_energy, packetTriple_sum]
  simpa only [packetTriple_energy] using packet_overlap_energy s (fun i=>packetTriple (f i) g) h

end
end R532.Decoupling
