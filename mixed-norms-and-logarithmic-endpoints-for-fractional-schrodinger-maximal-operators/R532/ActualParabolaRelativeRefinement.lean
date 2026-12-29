module
public import R532.ActualParabolaBilinearRefinement

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set FourierTransform Finset
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1000000

/-- The physical relative-scale version: the parent parameter interval
has length H, the smaller coarse interval length s, and the refinement
length r=s²/H. Thus no affine transformation of any analytic test is needed. -/
theorem relative_triple_freq_normal {C c d H r s:ℝ}(hC:0 ≤ C)
    (hH:0 < H)(hs:0 < s)(hsH:s ≤ H)(hr:0 < r)(hrel:r*H=s^2)
    (hcd:|c-d| ≤ H)
    {f g:Packet}(hf:HasFreq f (tangentCap C c r))(hg:HasFreq g (tangentCap C d s)):
    HasFreq (packetTriple f g)
      {x | |normalCoord d x-(c^2-2*d*c-2*d^2)| ≤ 5*C*H*r}:=by
  apply hasFreq_mono (hasFreq_triple hf hg)
  rintro x ⟨a,ha,b,hb,c',hc',rfl⟩
  have h₁:=tangentCap_normal C c r d ha
  have h₂:=tangentCap_normal C d s d hb
  have h₃:=tangentCap_normal C d s d hc'
  simp only [sub_self,abs_zero,mul_zero,zero_mul,add_zero] at h₂ h₃
  change |normalCoord d (a+b+c')-(c^2-2*d*c-2*d^2)| ≤ _
  have hrH:r ≤ H:=by
    by_contra! hn
    have hm:=mul_lt_mul_of_pos_right hn hH
    have hss:=pow_le_pow_left₀ hs.le hsH 2
    nlinarith
  have hrr:r^2 ≤ H*r:=by nlinarith [mul_le_mul_of_nonneg_right hrH hr.le]
  have hxlim:C*r^2+2*|c-d| * (C*r) ≤ 3*C*H*r:=by
    have hh₁:=mul_le_mul_of_nonneg_left hrr hC
    have hh₂:=mul_le_mul_of_nonneg_right hcd (show 0 ≤ 2*C*r by positivity)
    nlinarith
  have e₂:|normalCoord d b+d^2| ≤ C*H*r:=by
    have h:|normalCoord d b+d^2| ≤ C*s^2:=by
      convert h₂ using 2 <;> ring
    rwa [mul_assoc, mul_comm H r,hrel]
  have e₃:|normalCoord d c'+d^2| ≤ C*H*r:=by
    have h:|normalCoord d c'+d^2| ≤ C*s^2:=by
      convert h₃ using 2 <;> ring
    rwa [mul_assoc,mul_comm H r,hrel]
  have eid:normalCoord d (a+b+c')-(c^2-2*d*c-2*d^2)=
      (normalCoord d a-(c^2-2*d*c))+(normalCoord d b+d^2)+(normalCoord d c'+d^2):=by
    simp only [normalCoord_add]; ring
  rw [eid]
  calc
    _ ≤ |normalCoord d a-(c^2-2*d*c)|+|normalCoord d b+d^2|+|normalCoord d c'+d^2|:=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 3*C*H*r+C*H*r+C*H*r:=add_le_add (add_le_add (h₁.trans hxlim) e₂) e₃
    _ = _:=by ring

/-- Actual mixed-energy refinement on every physical parent interval.
The only loss depends on aperture C and relative separation τ, not H or scale. -/
theorem parabola_relative_refinement
    (S:Finset ℕ)(f:ℕ→Packet)(g:Packet){C a d H r s τ:ℝ}
    (hC:0 ≤ C)(hH:0 < H)(hs:0 < s)(hsH:s ≤ H)(hr:0 < r)
    (hrel:r*H=s^2)(hτ:0 < τ)
    {B:ℕ}(hB:10*C ≤ 2*τ*(B:ℝ))
    (hf:∀i ∈ S,HasFreq (f i) (tangentCap C (a+r*(i:ℝ)) r))
    (hg:HasFreq g (tangentCap C d s))
    (hd:∀i ∈ S,|a+r*(i:ℝ)-d| ≤ H)
    (hside:(∀i ∈ S,d+τ*H ≤ a+r*(i:ℝ))∨
      (∀i ∈ S,a+r*(i:ℝ) ≤ d-τ*H)):
    (∫x,‖(∑i ∈ S,f i) x‖^2*‖g x‖^4) ≤
      ((B+1:ℕ):ℝ)*∑i ∈ S,(∫x,‖f i x‖^2*‖g x‖^4):=by
  apply packet_mixed_overlap
  classical
  intro x
  let T:=S.filter fun i=>packetFreq (packetTriple (f i) g) x ≠ 0
  apply nat_card_of_diameter_le T
  intro i hi j hj
  rcases Finset.mem_filter.mp hi with ⟨hiS,hix⟩
  rcases Finset.mem_filter.mp hj with ⟨hjS,hjx⟩
  let c:=a+r*(i:ℝ)
  let c':=a+r*(j:ℝ)
  have hside':(d+τ*H ≤ c ∧ d+τ*H ≤ c')∨
      (c ≤ d-τ*H ∧ c' ≤ d-τ*H):=by
    rcases hside with h|h
    · exact Or.inl ⟨h i hiS,h j hjS⟩
    · exact Or.inr ⟨h i hiS,h j hjS⟩
  have h₁:=relative_triple_freq_normal hC hH hs hsH hr hrel (hd i hiS) (hf i hiS) hg hix
  have h₂:=relative_triple_freq_normal hC hH hs hsH hr hrel (hd j hjS) (hf j hjS) hg hjx
  change |normalCoord d x-(c^2-2*d*c-2*d^2)| ≤ 5*C*H*r at h₁
  change |normalCoord d x-(c'^2-2*d*c'-2*d^2)| ≤ 5*C*H*r at h₂
  have hclose:2*(τ*H)*|c-c'| ≤ 10*C*H*r:=by
    apply (parabola_normal_separation (by positivity:0 ≤ τ*H) hside').trans
    have e:(c^2-2*d*c-2*d^2)-(c'^2-2*d*c'-2*d^2)=
        -(normalCoord d x-(c^2-2*d*c-2*d^2))+(normalCoord d x-(c'^2-2*d*c'-2*d^2)):=by ring
    rw [e]
    calc
      _ ≤ |-(normalCoord d x-(c^2-2*d*c-2*d^2))|+|normalCoord d x-(c'^2-2*d*c'-2*d^2)|:=abs_add_le _ _
      _ ≤ 5*C*H*r+5*C*H*r:=by rw [abs_neg]; exact add_le_add h₁ h₂
      _ = _:=by ring
  have hc:2*τ*|c-c'| ≤ 10*C*r:=by
    apply le_of_mul_le_mul_right _ hH
    convert hclose using 1 <;> ring
  exact affine_center_spacing hr hτ hB a i j hc

end
end R532.Decoupling
