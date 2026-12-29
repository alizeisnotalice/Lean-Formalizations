module
public import R532.ActualParabolaCaps
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set FourierTransform Finset
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1000000

/-- A finite subset of natural indices of diameter at most B has at most B+1 elements. -/
theorem nat_card_of_diameter_le (t:Finset ℕ) (B:ℕ)
    (h:∀i ∈ t,∀j ∈ t,j ≤ i+B):t.card ≤ B+1:=by
  classical
  by_cases he:t.Nonempty
  · let lo:=t.min' he
    have hm:lo ∈ t:=Finset.min'_mem _ _
    have sub:t ⊆ Finset.Icc lo (lo+B):=by
      intro j hj
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hj,h lo hm j hj⟩
    calc
      _  ≤  (Finset.Icc lo (lo+B)).card:=Finset.card_le_card sub
      _ = B+1:=by rw [Nat.card_Icc]; omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

theorem affine_center_spacing {r τ C:ℝ}(hr:0<r)(hτ:0<τ)
    {B:ℕ}(hB:10*C ≤ 2*τ*(B:ℝ))(a:ℝ)(i j:ℕ)
    (h:2*τ*|(a+r*(i:ℝ))-(a+r*(j:ℝ))| ≤ 10*C*r):j ≤ i+B:=by
  have hi:|(a+r*(i:ℝ))-(a+r*(j:ℝ))|=r*|(i:ℝ)-(j:ℝ)|:=by
    rw [show (a+r*(i:ℝ))-(a+r*(j:ℝ))=r*((i:ℝ)-(j:ℝ)) by ring,abs_mul,abs_of_pos hr]
  rw [hi] at h
  have hp:0<2*τ*r:=by positivity
  have hh:2*τ*r*|(i:ℝ)-(j:ℝ)| ≤ 2*τ*r*(B:ℝ):=by
    have h₂:=mul_le_mul_of_nonneg_right hB hr.le
    nlinarith [h,h₂]
  have hab:|(i:ℝ)-(j:ℝ)| ≤ B:=(le_of_mul_le_mul_left hh hp)
  have hsub:=neg_abs_le ((i:ℝ)-(j:ℝ))
  have hreal:(j:ℝ) ≤ (i:ℝ)+(B:ℝ):=by linarith
  exact_mod_cast hreal

/-- Literal separated fine centers on a width-r grid. The product frequency
multiplicity is bounded independently of the coarse and fine scales. -/
theorem triple_grid_multiplicity
    (S:Finset ℕ)(f:ℕ→Packet)(g:Packet){C a d r s τ:ℝ}
    (hC:0 ≤ C)(hs:0<s)(hs1:s ≤ 1)(hr:r=s^2)(hτ:0<τ)
    {B:ℕ}(hB:10*C ≤ 2*τ*(B:ℝ))
    (hf:∀i ∈ S,HasFreq (f i) (tangentCap C (a+r*(i:ℝ)) r))
    (hg:HasFreq g (tangentCap C d s))
    (hd:∀i ∈ S,|a+r*(i:ℝ)-d| ≤ 1)
    (hside:(∀i ∈ S,d+τ ≤ a+r*(i:ℝ)) ∨ (∀i ∈ S,a+r*(i:ℝ) ≤ d-τ)):
    freqMultiplicity S (fun i=>packetTriple (f i) g) (B+1):=by
  classical
  intro x
  let T:=S.filter fun i=>packetFreq (packetTriple (f i) g) x  ≠  0
  apply nat_card_of_diameter_le T
  intro i hi j hj
  rcases Finset.mem_filter.mp hi with ⟨hiS,hix⟩
  rcases Finset.mem_filter.mp hj with ⟨hjS,hjx⟩
  have hside':(d+τ ≤ a+r*(i:ℝ) ∧ d+τ ≤ a+r*(j:ℝ)) ∨ 
      (a+r*(i:ℝ) ≤ d-τ ∧ a+r*(j:ℝ) ≤ d-τ):=by
    rcases hside with h|h
    · exact Or.inl ⟨h i hiS,h j hjS⟩
    · exact Or.inr ⟨h i hiS,h j hjS⟩
  have hclose:=triple_freq_center_close hC hs.le hs1 hr (hd i hiS) (hd j hjS)
    hτ.le hside' (hf i hiS) (hf j hjS) hg hix hjx
  apply affine_center_spacing (show 0<r by rw [hr]; positivity) hτ hB a i j hclose

/-- The genuine k=2 lower-degree bilinear refinement estimate. No decoupling
constant, local smoothing assumption, or external Fourier theorem is assumed. -/
theorem parabola_bilinear_refinement
    (S:Finset ℕ)(f:ℕ→Packet)(g:Packet){C a d r s τ:ℝ}
    (hC:0 ≤ C)(hs:0<s)(hs1:s ≤ 1)(hr:r=s^2)(hτ:0<τ)
    {B:ℕ}(hB:10*C ≤ 2*τ*(B:ℝ))
    (hf:∀i ∈ S,HasFreq (f i) (tangentCap C (a+r*(i:ℝ)) r))
    (hg:HasFreq g (tangentCap C d s))
    (hd:∀i ∈ S,|a+r*(i:ℝ)-d| ≤ 1)
    (hside:(∀i ∈ S,d+τ ≤ a+r*(i:ℝ)) ∨ (∀i ∈ S,a+r*(i:ℝ) ≤ d-τ)):
    (∫x,‖(∑i ∈ S,f i) x‖^2*‖g x‖^4) ≤ 
      ((B+1:ℕ):ℝ)*∑i ∈ S,(∫x,‖f i x‖^2*‖g x‖^4):=by
  exact packet_mixed_overlap S f g
    (triple_grid_multiplicity S f g hC hs hs1 hr hτ hB hf hg hd hside)

end
end R532.Decoupling
