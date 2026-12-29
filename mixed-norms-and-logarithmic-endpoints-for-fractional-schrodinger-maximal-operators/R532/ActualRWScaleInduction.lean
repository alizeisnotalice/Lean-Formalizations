module
public import R532.ActualRWCoarseLift

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def rwScale (S n:ℕ):ℝ:=((S:ℝ)^n)⁻¹

theorem rwScale_pos {S:ℕ}(hS:0<S)(n:ℕ):0<rwScale S n:=by
  unfold rwScale
  positivity

theorem rwScale_le_one {S:ℕ}(hS:1≤S)(n:ℕ):rwScale S n≤1:=by
  unfold rwScale
  apply inv_le_one_of_one_le₀
  exact one_le_pow₀ (by exact_mod_cast hS)

theorem rwScale_zero (S:ℕ):rwScale S 0=1:=by simp [rwScale]

theorem rwScale_succ {S:ℕ}(hS:0<S)(n:ℕ):(S:ℝ)*rwScale S (n+1)=rwScale S n:=by
  unfold rwScale
  rw [pow_succ]
  field_simp [show (S:ℝ)≠0 by positivity]

theorem rwScale_width {S:ℕ}(hS:0<S)(n:ℕ):(S:ℝ)*rwScale S (n+1)*(S^n:ℕ)=1:=by
  rw [rwScale_succ hS]
  unfold rwScale
  push_cast
  exact inv_mul_cancel₀ (by positivity)

theorem rwScale_parent_succ (S k:ℕ):S*S^k=S^(k+1):=by rw [pow_succ,mul_comm]

theorem rwNice_inverse_mass {δ s t C:ℝ}(D:RWNiceData δ s t C)
    (hδ:0<δ)(hδ1:δ≤1)(hC:0≤C)(hst:2 ≤ s+t):
    1/(δ*D.M)≤C^2*δ*D.P.card:=by
  obtain ⟨hP,hM⟩:=rwNice_mass_lower D hδ hδ1
  have hδpow:δ^(s+t)≤δ^(2:ℝ):=Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hst
  rw [Real.rpow_two] at hδpow
  have H:=mul_le_mul hP hM zero_le_one (show 0≤C*δ^t*D.P.card by positivity)
  have H':(1:ℝ)≤C^2*δ^(s+t)*D.P.card*D.M:=by
    rw [Real.rpow_add hδ]
    convert H using 1 <;> ring
  have H₂:1≤C^2*δ^2*D.P.card*D.M:=H'.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδpow (sq_nonneg C)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  apply (div_le_iff₀ (mul_pos hδ (by exact_mod_cast D.M_pos))).2
  convert H₂ using 1 <;> ring

/-- Explicit output of the multiscale refinement, using the actual
physical point set and restricted incidence relation. At each scale
S^kδ its actual dyadic parent family has the stated unrestricted
closed-six-width count, for every surviving original tube. -/
structure RWMultiscaleResult {δ s t C:ℝ}(D:RWNiceData δ s t C)(S n L:ℕ)(F:ℝ) where
  P:Finset (ℤ×ℤ)
  R:Finset ((ℤ×ℤ)×(ℤ×ℤ))
  P_sub:P⊆D.P
  R_sub:R⊆D.R
  R_nonempty:R.Nonempty
  point:∀x∈R,x.1∈P
  loss:D.R.card≤L^(2*n)*R.card
  richness:∀k≤n,∀t∈R.image Prod.snd,
    (rwTubePointCount (P.image (rwParent (S^k))) ((S^k:ℕ)*δ) (rwParent (S^k) t):ℝ)≤
      F*((S^k:ℕ)*δ)*(P.image (rwParent (S^k))).card

theorem rwResult_point_nonempty {δ s t C:ℝ}{D:RWNiceData δ s t C}{S n L:ℕ}{F:ℝ}
    (E:RWMultiscaleResult D S n L F):E.P.Nonempty:=by
  obtain ⟨x,hx⟩:=E.R_nonempty
  exact ⟨x.1,E.point x hx⟩

theorem rwPoint_subset_lower {δ s t C:ℝ}(D:RWNiceData δ s t C)
    (P:Finset (ℤ×ℤ))(R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(K:ℕ)
    (hP:P⊆D.P)(hR:R⊆D.R)(hPoint:∀x∈R,x.1∈P)
    (hLoss:D.R.card≤K*R.card):
    D.P.card≤K*P.card:=by
  have hMap:(↑R:Set ((ℤ×ℤ)×(ℤ×ℤ))).MapsTo Prod.fst P:=hPoint
  have hBound:R.card≤P.card*D.M:=by
    rw [Finset.card_eq_sum_card_fiberwise hMap]
    calc
      _≤∑p∈P,D.M:=Finset.sum_le_sum (fun p hp=>by
        rw [←D.degree p (hP hp)]
        exact Finset.card_le_card (Finset.filter_subset_filter _ hR))
      _=_:=by simp
  have h:=hLoss.trans (Nat.mul_le_mul_left K hBound)
  rw [rwNice_R_card D] at h
  exact Nat.le_of_mul_le_mul_right (by simpa only [Nat.mul_assoc] using h) D.M_pos

end
end R532
