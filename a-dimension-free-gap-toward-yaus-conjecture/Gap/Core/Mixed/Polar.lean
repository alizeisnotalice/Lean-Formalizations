module
public import Gap.Core.Mixed.Defect

/-! # Positivity on the charge graph controls both mixed defects -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Mixed
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint
variable {n : ℕ} {A : Amb n → End n} {ρ a b f g u w z : Amb n → ℝ}
  {α η : Amb n → Amb n} {s : ℝ}

theorem Charge.combine (ha : ContDiff ℝ ∞ a) (hw : ContDiff ℝ ∞ w)
    (hab : Charge ρ s a b) (hwz : Charge ρ s w z) (r : ℝ) :
    Charge ρ s (r • a + w) (r • b + z) := by
  intro x hx
  have he : lapS (r • a + w) x = r * lapS a x + lapS w x := by
    change LinearMap.trace ℝ (Amb n) (hessS (r • a + w) x).toLinearMap = _
    rw [Moving.hessS_add (f := r • a) (ha.const_smul r) hw,Moving.hessS_smul r ha,
      Pi.add_apply,Pi.smul_apply,ContinuousLinearMap.toLinearMap_add,map_add,
      ContinuousLinearMap.toLinearMap_smul,map_smul,smul_eq_mul]
    rfl
  rw [he,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,mul_left_comm (ρ x) r,
    hab x hx,hwz x hx]
  ring

theorem Charge.nonneg (hn : 0 < n) (h : SmoothPair ρ A) (hs : 0 < s)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hfg : Charge ρ s f g) :
    0 ≤ B ρ A f g :=
  corrected_defect_cross_nonneg hn h hs hf hg hfg

theorem Charge.discrim (hn : 0 < n) (h : SmoothPair ρ A) (hs : 0 < s)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hw : ContDiff ℝ ∞ w) (hz : ContDiff ℝ ∞ z)
    (hab : Charge ρ s a b) (hwz : Charge ρ s w z) :
    (B ρ A w b + B ρ A a z)^2 ≤ 4 * B ρ A a b * B ρ A w z := by
  have hp (r : ℝ) : 0 ≤ B ρ A a b * (r*r) + (B ρ A w b+B ρ A a z)*r + B ρ A w z := by
    have e : 0 ≤ B ρ A (r • a + w) (r • b + z) := (hab.combine ha hw hwz r).nonneg hn h hs ((ha.const_smul r).add hw)
      ((hb.const_smul r).add hz)
    rw [B_linear hn h (f := r • a + w) ((ha.const_smul r).add hw) hb hz,
      B_comm h _ b, B_comm h _ z, B_linear hn h hb ha hw, B_linear hn h hz ha hw,
      B_comm h b a, B_comm h b w, B_comm h z a,B_comm h z w] at e
    linarith only [e]
  exact sub_nonpos.mp (discrim_le_zero hp)

theorem B_add (hn : 0 < n) (h : SmoothPair ρ A) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hu : ContDiff ℝ ∞ u) :
    B ρ A f (g+u) = B ρ A f g + B ρ A f u := by
  simpa only [one_smul,one_mul] using B_linear hn h hf hg hu 1

theorem D_le (ρ : Amb n → ℝ) (A : Amb n → End n) (f : Amb n → ℝ) :
    D ρ A f ≤ energy (weighted ρ) A f :=
  sub_le_self _ (mul_nonneg (by norm_num) (variance_nonneg _ f))

theorem err_bounds (hn : 2 ≤ n) (h : SmoothPair ρ A) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) :
    D ρ A a ≤ err ρ A a b ∧ D ρ A b ≤ err ρ A a b ∧
    energy (weighted ρ) A (a-b) ≤ err ρ A a b ∧ B ρ A a b ≤ err ρ A a b := by
  have hp := D_nonneg hn h ha
  have hq := D_nonneg hn h hb
  have hr := h.2.2.1.energy_nonneg (a-b)
  have hd : (B ρ A a b)^2 ≤ D ρ A a * D ρ A b :=
    smooth_half_defect_sq_le (by omega) h ha hb
  have he : B ρ A a b ≤ D ρ A a + D ρ A b := by
    apply le_of_sq_le_sq _ (add_nonneg hp hq)
    nlinarith only [hd,sq_nonneg (D ρ A a),sq_nonneg (D ρ A b),mul_nonneg hp hq]
  unfold err
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end YauGap.Mixed
