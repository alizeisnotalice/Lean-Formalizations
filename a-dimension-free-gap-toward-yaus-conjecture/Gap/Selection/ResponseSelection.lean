module

public import Gap.Selection.ResponseDefect
public import Gap.Selection.ScaleChoice
public import Gap.Selection.ShiftedSpectralMass
public import Gap.Selection.SlowExponent

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace YauGap.Selection

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem liftedResponse_eq (T : Compact.PositiveCompact H) (e : G →ₗ[ℝ] H)
    (P R : G →L[ℝ] G) (r : ℝ)
    (hP : ∀ x, e (P x) = T.P r (e x))
    (hR : ∀ x, e (R x) = T.R r (e x)) (p : ℕ) (k : ℤ) (u : G) :
    e (liftedResponse P R p k u) = normalChainResolventFilter T r p k (e u) := by
  have hIter (A : G → G) (C : H → H) (h : ∀ x, e (A x) = C (e x)) (n : ℕ) (x : G) :
      e (A^[n] x) = C^[n] (e x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', h, ih, Function.iterate_succ_apply']
  simp only [liftedResponse, normalChainResolventFilter, normalChainBalanced, map_smul]
  change (4 : ℝ)^p • e ((P : G → G)^[((p : ℤ)-k).toNat]
    ((R : G → G)^[((p : ℤ)+k).toNat] u)) = _
  rw [hIter P (T.P r) hP, hIter R (T.R r) hR]
  rfl

/-- The centered Beta mismatch ratio goes to zero with the filter power. -/
theorem response_beta_mismatch_tendsto :
    Tendsto normalChainBetaMismatch atTop (𝓝 0) := by
  have hUpper : Tendsto (fun p : ℕ => (5 : ℝ) / (p : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hLow : ∀ᶠ p : ℕ in atTop, 0 ≤ normalChainBetaMismatch p :=
    (eventually_ge_atTop 2).mono fun p hp => normal_chain_beta_mismatch_nonneg p hp
  apply squeeze_zero' hLow _ hUpper
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with p hp
  have hp' : 2 ≤ (p : ℝ) := by exact_mod_cast hp
  have hp₀ : 0 < (p : ℝ) := by linarith
  have hMul : (p : ℝ)*(p : ℝ) ≤ (2*(p : ℝ)-1)*(2*(p : ℝ)-2) :=
    mul_le_mul (by linarith) (by linarith) hp₀.le (by linarith)
  unfold normalChainBetaMismatch
  apply (div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) hp₀).mpr
  exact (mul_le_mul_of_nonneg_right (show 4*(p : ℝ)+2 ≤ 5*(p : ℝ) by linarith) hp₀.le).trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hMul (by norm_num : (0 : ℝ) ≤ 5))

private theorem sum_four_le {a b c d K : ℝ} (ha : a ≤ K) (hb : b ≤ K)
    (hc : c ≤ K) (hd : d ≤ K) : a + b + c + d ≤ 4*K := by linarith

/-- The common-scale part of Lemma 4.1 at one input and one filter power.
The form domain keeps the four responses in the domain of the literal
scaled generator `X`; the compact inverse controls their mass. -/
theorem select_four_responses_mem
    (T : Compact.PositiveCompact H) (e : G →ₗ[ℝ] H)
    (X : ℝ → G →ₗ[ℝ] H) (P R : ℝ → G →L[ℝ] G)
    (hPC : Continuous P) (hRC : Continuous R)
    (hP : ∀ t x, e (P t x) = T.P (Real.exp t)⁻¹ (e x))
    (hR : ∀ t x, e (R t x) = T.R (Real.exp t)⁻¹ (e x))
    (hSplit : ∀ t x, P t x + R t x = x)
    (hXP : ∀ t x, X t (P t x) = e (R t x))
    (B : G →L[ℝ] G →L[ℝ] ℝ) (hSym : ∀ x y, B x y = B y x)
    (hPos : ∀ x, 0 ≤ B x x) (hCross : ∀ t x, 0 ≤ B (P t x) (R t x))
    (u : G) (hu : ‖e u‖ = 1)
    (hPath : ∀ t, HasDerivAt (fun s => P s u) (R t (P t u)) t)
    (M : Submodule ℝ G) (hPM : ∀ t x, x ∈ M → P t x ∈ M)
    (hRM : ∀ t x, x ∈ M → R t x ∈ M) (hMem : u ∈ M)
    (p : ℕ) (hp : 4 ≤ p) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (t : ℝ) (y a b c₂ : G),
      X t y = e a ∧ X t a = e b ∧ X t b = e c₂ ∧ ‖e a‖ = 1 ∧
      ‖e y‖^2 + ‖e a‖^2 + ‖e b‖^2 + ‖e c₂‖^2 ≤ 648 ∧
      B y y + B a a + B b b + B c₂ c₂ + ‖e a - e b‖^2 ≤
        4 * (2 * (16 : ℝ)^p / normalChainBetaMass p * B u u + normalChainBetaMismatch p + δ) ∧
      y ∈ M ∧ a ∈ M ∧ b ∈ M ∧ c₂ ∈ M := by
  let v (k : ℤ) (t : ℝ) := liftedResponse (P t) (R t) p k u
  let m (k : ℤ) (t : ℝ) := ‖e (v k t)‖^2
  let d (k : ℤ) (t : ℝ) := B (v k t) (v k t)
  let mismatch (t : ℝ) := ‖e (v 1 t) - e (v 0 t)‖^2
  let responses (t : ℝ) := m (-1) t + m 0 t + m 1 t + m 2 t
  let discrepancy (t : ℝ) := d (-1) t + d 0 t + d 1 t + d 2 t + mismatch t
  let μ := normalChainBetaMass p
  let β := normalChainBetaMismatch p
  let cost := 2 * (16 : ℝ)^p / μ * B u u + β
  have hμ : 0 < μ := scalarFilter_mass_pos p (by omega)
  have hβ : 0 ≤ β := normal_chain_beta_mismatch_nonneg p (by omega)
  have hcost : 0 ≤ cost := add_nonneg
    (mul_nonneg (div_nonneg (by positivity) hμ.le) (hPos u)) hβ
  have hv (k : ℤ) (t : ℝ) :
      e (v k t) = normalChainResolventFilter T (Real.exp t)⁻¹ p k (e u) :=
    liftedResponse_eq T e (P t) (R t) _ (hP t) (hR t) p k u
  have hcentral : Integrable (m 0) ∧ (∫ t, m 0 t) = μ := by
    simpa only [m, hv, hu, one_pow, mul_one, μ] using normal_chain_filter_log_mass T (e u) p (by omega)
  have hM (k : ℤ) (h₁ : -2 ≤ k) (h₂ : k ≤ 2) :
      Integrable (m k) ∧ (∫ t, m k t) ≤ 81 * μ := by
    simpa only [m, hv, hu, one_pow, mul_one, μ] using
      shifted_response_log_mass_le T (e u) p k hp h₁ h₂
  have hE : Integrable mismatch ∧ (∫ t, mismatch t) = β * μ := by
    simpa only [mismatch, hv, hu, one_pow, mul_one, β, μ] using
      normal_chain_filter_log_mismatch T (e u) p (by omega)
  have hD (k : ℤ) (h₁ : -1 ≤ k) (h₂ : k ≤ 2) :
      Integrable (d k) ∧ (∫ t, d k t) ≤ (16 : ℝ)^p * (B u u / 2) :=
    liftedResponse_log_defect B hSym hPos P R hPC hRC hSplit hCross u hPath p k (by omega) (by omega)
  have hmNeg := hM (-1) (by omega) (by omega)
  have hm₀ := hM 0 (by omega) (by omega)
  have hm₁ := hM 1 (by omega) (by omega)
  have hm₂ := hM 2 (by omega) (by omega)
  have hdNeg := hD (-1) (by omega) (by omega)
  have hd₀ := hD 0 (by omega) (by omega)
  have hd₁ := hD 1 (by omega) (by omega)
  have hd₂ := hD 2 (by omega) (by omega)
  have hresponses : Integrable responses := ((hmNeg.1.add hm₀.1).add hm₁.1).add hm₂.1
  have hMassBudget : (∫ t, responses t) ≤ 324 * μ := by
    dsimp only [responses]
    have h₁ := integral_add ((hmNeg.1.add hm₀.1).add hm₁.1) hm₂.1
    have h₂ := integral_add (hmNeg.1.add hm₀.1) hm₁.1
    simp only [Pi.add_apply] at h₁ h₂
    rw [h₁, h₂, integral_add hmNeg.1 hm₀.1]
    linarith [sum_four_le hmNeg.2 hm₀.2 hm₁.2 hm₂.2]
  have hdisc : Integrable discrepancy := (((hdNeg.1.add hd₀.1).add hd₁.1).add hd₂.1).add hE.1
  have hDiscBudget : (∫ t, discrepancy t) ≤ cost * μ := by
    dsimp only [discrepancy]
    have h₁ := integral_add (((hdNeg.1.add hd₀.1).add hd₁.1).add hd₂.1) hE.1
    have h₂ := integral_add ((hdNeg.1.add hd₀.1).add hd₁.1) hd₂.1
    have h₃ := integral_add (hdNeg.1.add hd₀.1) hd₁.1
    simp only [Pi.add_apply] at h₁ h₂ h₃
    rw [h₁, h₂, h₃, integral_add hdNeg.1 hd₀.1, hE.2]
    calc
      _ ≤ 4 * ((16 : ℝ)^p * (B u u / 2)) + β*μ :=
        add_le_add (sum_four_le hdNeg.2 hd₀.2 hd₁.2 hd₂.2) le_rfl
      _ = _ := by dsimp only [cost]; field_simp [hμ.ne']; ring
  have hε : 0 < 4*(cost+δ) := mul_pos (by norm_num) (add_pos_of_nonneg_of_pos hcost hδ)
  have hbudget : (∫ t, responses t) / 648 + (∫ t, discrepancy t) / (4*(cost+δ)) <
      ∫ t, m 0 t := by
    rw [hcentral.2]
    have h₁ : (∫ t, responses t) / 648 ≤ μ / 2 := by
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 648)).2
      linarith only [hMassBudget]
    have h₂ : (∫ t, discrepancy t) / (4*(cost+δ)) ≤ μ / 4 := by
      apply (div_le_iff₀ hε).2
      calc
        _ ≤ cost * μ := hDiscBudget
        _ ≤ (cost + δ) * μ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hδ.le) hμ.le
        _ = _ := by ring
    linarith
  obtain ⟨t, ht, hr, hdisc⟩ := exists_scale_with_mass_and_error hcentral.1 hresponses hdisc
    (fun t => by unfold responses m; positivity)
    (fun t => by
      unfold discrepancy
      exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (hPos _) (hPos _)) (hPos _)) (hPos _))
        (sq_nonneg _))
    (by norm_num) hε hbudget
  let r := ‖e (v 0 t)‖
  have htr : m 0 t = r^2 := rfl
  have hr₀ : 0 < r := lt_of_le_of_ne (norm_nonneg _) (by
    intro h
    rw [htr, ← h, zero_pow (by decide)] at ht
    exact (lt_irrefl _ ht))
  let w (k : ℤ) := r⁻¹ • v k t
  have hNorm (k : ℤ) : ‖e (w k)‖ = r⁻¹ * ‖e (v k t)‖ := by
    rw [show e (w k) = r⁻¹ • e (v k t) from map_smul e _ _, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le)]
  have hMass (k : ℤ) : ‖e (w k)‖^2 = m k t / m 0 t := by
    rw [hNorm, mul_pow, htr, div_eq_mul_inv, inv_pow]
    change _ * m k t = _
    ring
  have hDef (k : ℤ) : B (w k) (w k) = d k t / m 0 t := by
    rw [show B (w k) (w k) = r⁻¹ * (r⁻¹ * d k t) by simp [w, d]]
    rw [htr, div_eq_mul_inv, ← inv_pow]
    ring
  have hErr : ‖e (w 0) - e (w 1)‖^2 = mismatch t / m 0 t := by
    rw [show e (w 0) - e (w 1) = r⁻¹ • (e (v 0 t) - e (v 1 t)) by simp only [w, map_smul, smul_sub],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le), norm_sub_rev, mul_pow, htr,
      div_eq_mul_inv, ← inv_pow]
    change (r⁻¹)^2 * mismatch t = _
    ring
  have hStep (k : ℤ) (hk₁ : -(p : ℤ) ≤ k) (hk₂ : k < p) : X t (w k) = e (w (k+1)) := by
    rw [show X t (w k) = r⁻¹ • X t (v k t) from map_smul (X t) _ _]
    unfold v w
    rw [liftedResponse_step (X t) e (P t) (R t) (hSplit t) (hXP t) p k hk₁ hk₂ u, map_smul]
  refine ⟨t, w (-1), w 0, w 1, w 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [neg_add_cancel] using hStep (-1) (by omega) (by omega)
  · simpa only [zero_add] using hStep 0 (by omega) (by omega)
  · exact hStep 1 (by omega) (by omega)
  · rw [hNorm]
    exact inv_mul_cancel₀ hr₀.ne'
  · simp_rw [hMass, ← add_div]
    exact hr.le
  · simp_rw [hDef, hErr, ← add_div]
    exact hdisc.le

  · have hIter (V : G → G) (hV : ∀ x, x ∈ M → V x ∈ M)
        (m : ℕ) (x : G) (hx : x ∈ M) : V^[m] x ∈ M := by
      induction m with
      | zero => exact hx
      | succ m ih => rw [Function.iterate_succ_apply']; exact hV _ ih
    have hW (k : ℤ) : w k ∈ M := by
      unfold w v liftedResponse
      exact M.smul_mem _ (M.smul_mem _ (hIter (P t) (hPM t) _ _
        (hIter (R t) (hRM t) _ _ hMem)))
    exact ⟨hW (-1),hW 0,hW 1,hW 2⟩

theorem select_four_responses
    (T : Compact.PositiveCompact H) (e : G →ₗ[ℝ] H)
    (X : ℝ → G →ₗ[ℝ] H) (P R : ℝ → G →L[ℝ] G)
    (hPC : Continuous P) (hRC : Continuous R)
    (hP : ∀ t x, e (P t x) = T.P (Real.exp t)⁻¹ (e x))
    (hR : ∀ t x, e (R t x) = T.R (Real.exp t)⁻¹ (e x))
    (hSplit : ∀ t x, P t x + R t x = x)
    (hXP : ∀ t x, X t (P t x) = e (R t x))
    (B : G →L[ℝ] G →L[ℝ] ℝ) (hSym : ∀ x y, B x y = B y x)
    (hPos : ∀ x, 0 ≤ B x x) (hCross : ∀ t x, 0 ≤ B (P t x) (R t x))
    (u : G) (hu : ‖e u‖ = 1)
    (hPath : ∀ t, HasDerivAt (fun s => P s u) (R t (P t u)) t)
    (p : ℕ) (hp : 4 ≤ p) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (t : ℝ) (y a b c₂ : G),
      X t y = e a ∧ X t a = e b ∧ X t b = e c₂ ∧ ‖e a‖ = 1 ∧
      ‖e y‖^2 + ‖e a‖^2 + ‖e b‖^2 + ‖e c₂‖^2 ≤ 648 ∧
      B y y + B a a + B b b + B c₂ c₂ + ‖e a - e b‖^2 ≤
        4 * (2 * (16 : ℝ)^p / normalChainBetaMass p * B u u + normalChainBetaMismatch p + δ) := by
  obtain ⟨t,y,a,b,c₂,hy,ha,hb,hNorm,hMass,hSmall,_⟩ :=
    select_four_responses_mem T e X P R hPC hRC hP hR hSplit hXP B hSym hPos hCross u hu hPath
      ⊤ (fun _ _ _ => Submodule.mem_top) (fun _ _ _ => Submodule.mem_top) Submodule.mem_top p hp δ hδ
  exact ⟨t,y,a,b,c₂,hy,ha,hb,hNorm,hMass,hSmall⟩

end YauGap.Selection
