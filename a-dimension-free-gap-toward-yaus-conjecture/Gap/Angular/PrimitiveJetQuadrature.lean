module

public import Gap.Moving.CompactTimeQuadrature
public import Gap.Moving.SmoothTimeAverageApprox

open MeasureTheory Filter Set Metric InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Limit

variable {n : ℕ}

def firstSmoothJet (x : Amb n) : SmoothSphereTests n →ₗ[ℝ] ℝ × Amb n where
  toFun f := (f.val x,gradS f.val x)
  map_add' f g := by
    change ((f.val+g.val) x,gradS (f.val+g.val) x) =
      (f.val x,gradS f.val x)+(g.val x,gradS g.val x)
    simp only [gradS_add (SmoothSphereTests.smooth f) (SmoothSphereTests.smooth g),Pi.add_apply,Prod.mk_add_mk]
  map_smul' r f := by
    change ((r • f.val) x,gradS (r • f.val) x) = r • (f.val x,gradS f.val x)
    simp only [gradS_smul _ (SmoothSphereTests.smooth f),Pi.smul_apply,smul_eq_mul,Prod.smul_mk]

/-- A finite time integral of first jets which are uniformly smooth
approximable on the sphere has the same uniform approximation. -/
theorem smooth_primitive_jet_quadrature {a t : ℝ} (hat : a ≤ t)
    (J : ℝ → Amb n → ℝ × Amb n)
    (hJ : ContinuousOn (Function.uncurry J) (Icc a t ×ˢ Metric.sphere (0:Amb n) (Real.sqrt n)))
    (hApprox : ∀ l ∈ Icc a t, ∀ δ > 0, ∃ f : SmoothSphereTests n,
      ∀ x, ‖x‖ = Real.sqrt n → ‖J l x-firstSmoothJet x f‖ ≤ δ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : SmoothSphereTests n, ∀ x, ‖x‖ = Real.sqrt n →
      ‖(∫ l in a..t, J l x)-firstSmoothJet x f‖ ≤ δ := by
  let S := Metric.sphere (0:Amb n) (Real.sqrt n)
  obtain ⟨N,r,w,hw,hr,hQ⟩ := compact_time_quadrature (isCompact_sphere (0:Amb n) _) hat hJ
    (show 0 < δ/2 by positivity)
  let e := (δ/2)/(1+↑N*w)
  have he : 0 < e := by unfold e; positivity
  have hh (i : Fin N) := hApprox (r i) (hr i i.isLt) e he
  choose φ hφ using hh
  let f := ∑ i : Fin N, w • φ i
  refine ⟨f,?_⟩
  intro x hx
  have hxS : x ∈ S := by simpa only [S,Metric.mem_sphere,dist_zero_right] using hx
  let T := ∑ i : Fin N, w • J (r i) x
  have h₁ : ‖(∫ l in a..t, J l x)-T‖ ≤ δ/2 := by
    rw [show T = ∑ k ∈ Finset.range N, w • J (r k) x from Fin.sum_univ_eq_sum_range (fun k ↦ w • J (r k) x) N]
    exact hQ x hxS
  have h₂ : ‖T-firstSmoothJet x f‖ ≤ δ/2 := by
    change ‖(∑ i : Fin N,w • J (r i) x) - (firstSmoothJet x) (∑ i : Fin N,w • φ i)‖ ≤ _
    rw [map_sum]
    simp_rw [map_smul,← Finset.sum_sub_distrib,← smul_sub]
    refine (norm_sum_le _ _).trans ?_
    have hBd (i : Fin N) : ‖w • (J (r i) x-firstSmoothJet x (φ i))‖ ≤ w*e := by
      rw [norm_smul,Real.norm_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (hφ i x hx) hw
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) (fun i _ ↦ hBd i)
    refine hh.trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold e
    rw [← mul_assoc,← mul_div_assoc,div_le_iff₀ (show 0 < 1+↑N*w by positivity)]
    nlinarith only [hδ]
  exact (norm_sub_le_norm_sub_add_norm_sub _ T _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end YauGap.Geometry
