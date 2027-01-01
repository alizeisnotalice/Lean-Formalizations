module

public import Gap.Moving.ReverseMovingAngleRow

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace YauGap.Comparison

open YauGap.Transfer YauGap.Heat YauGap.Geometry YauGap.Selection YauGap.Moving

variable {n : ℕ} {A : Amb n → End n} {ρ f F w : Amb n → ℝ} {s M K : ℝ}
variable {X : Type*} [MeasurableSpace X]
  {t : X → ℝ} {x : X → Amb n} {q : X → Amb n → ℝ}

def reverseError (hn : 0 < n) (η l : ℝ) (A : Amb n → End n) (w : Amb n → ℝ) (x : Amb n) :=
  ENNReal.ofReal (row hn l w (tangentLoss A) x - (1+η)*row hn l w (exteriorLoss A) x)
theorem reverseError_measurable (hn : 0 < n) (h : SmoothPair ρ A) (η : ℝ) (ht : Measurable t)
    (hx : Measurable x) (hq : Measurable (Function.uncurry q)) :
    Measurable (fun r => reverseError hn η (t r) A (q r) (x r)) :=
  ((row_measurable hn (tangent_obs hn h) ht hx hq).sub (measurable_const.mul
    (row_measurable hn (exterior_obs hn h) ht hx hq))).ennreal_ofReal

theorem pair_replace_reverse (hn : 0 < n) (h : SmoothPair ρ A) (hη : 0 < η) (l : ℝ)
    (hf : Charge f) (hw : Charge w) :
    pair hn l f w (tangentLoss A) ≤
      ENNReal.ofReal (1+η) * pair hn l f w (exteriorLoss A) +
        ∫⁻ x, ENNReal.ofReal (w x)*reverseError hn η l A f x ∂round n := by
  rw [pair_comm hn l hf hw (tangent_obs hn h),pair_comm hn l hf hw (exterior_obs hn h)]
  have hq : Measurable (Function.uncurry (fun _ : Amb n => f)) := hf.meas.comp measurable_snd
  have he : Measurable (fun x => ENNReal.ofReal (w x)*reverseError hn η l A f x) :=
    hw.meas.ennreal_ofReal.mul (reverseError_measurable hn h η measurable_const measurable_id hq)
  rw [pair,pair,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_right _ he]
  apply lintegral_mono
  intro x
  dsimp only [reverseError]
  rw [mul_left_comm (ENNReal.ofReal (1+η)),← mul_add,← ENNReal.ofReal_mul (by positivity : 0 ≤ 1+η)]
  apply mul_le_mul_right
  apply le_trans _ ENNReal.ofReal_add_le
  exact ENNReal.ofReal_le_ofReal (by linarith)

variable {hn : 0 < n} {h : SmoothPair ρ A} {ε b c C T : ℝ}
  (B : Band hn h s ε b M c C T)

variable {t₁ z D η : ℝ} {F₁ : ℝ → Amb n → ℝ}

theorem Band.reverseError_bound (hη : 0 < η) (ht : t₁ ∈ Ioc 0 T) (hz : 1 ≤ z) (hw : Charge w)
    (he : raw w = B.law) (m : MaskAt (B.central t₁) D F) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    reverseError hn η (z*t₁) A (w*F) x ≤
      ENNReal.ofReal ((errorCoeff η D C*s*z)*envelope (ε^2/32) (B.distance t₁ z x) (z*t₁)) := by
  have htp := ht.1
  have hzt := le_mul_of_one_le_left htp.le hz
  have hp := htp.trans_le hzt
  have hf := hw.mul m.charge
  obtain ⟨L,hL⟩ := hf.bdd
  have h1 := fun y hy => (B.mask_budget ht hz hw he m (div_le_div_of_nonneg_right hzt (by norm_num : (0:ℝ) ≤ 2))
    (half_le_self hp.le) (x := y) hy).1
  have h2 := (B.mask_budget ht hz hw he m ((half_le_self htp.le).trans hzt) le_rfl hx).2
  have hQ := mul_nonneg (by norm_num : (0:ℝ) ≤ 6) (B.coeff_nonneg htp m.hd)
  have he' := row_replace_reverse hn h hη hp hf.meas hL hf.pos hQ (profile_estimates _ _ _).1 h1 hx h2
  apply ENNReal.ofReal_le_ofReal
  exact (sub_le_iff_le_add'.mpr he').trans_eq (by unfold errorCoeff; field_simp; ring)

def movingReverseError (hn : 0 < n) (η : ℝ) (A : Amb n → End n) (w : Amb n → ℝ)
    (F : ℝ → Amb n → ℝ) (p : ℝ × ℝ) :=
  reverseError hn η (p.2*Real.exp p.1) A (w*F (Real.exp p.1))

theorem movingReverseError_measurable (hn : 0 < n) (h : SmoothPair ρ A) (η : ℝ)
    (hw : Charge w) (hm : Measurable (Function.uncurry F₁)) :
    Measurable (Function.uncurry (movingReverseError hn η A w F₁)) := by
  let X := (ℝ × ℝ) × Amb n
  let t (z : X) := Real.exp z.1.1
  have ht : Measurable t := Real.continuous_exp.measurable.comp (measurable_fst.comp measurable_fst)
  have hl : Measurable (fun z : X => z.1.2*t z) := (measurable_snd.comp measurable_fst).mul ht
  have hwf : Measurable (Function.uncurry (fun z : X => w*F₁ (t z))) :=
    (hw.meas.comp measurable_snd).mul (hm.comp ((ht.comp measurable_fst).prodMk measurable_snd))
  exact reverseError_measurable hn h η hl measurable_snd hwf
theorem Band.total_reverseError (hη : 0 < η) (hw : Charge w) (he : raw w = B.law)
    (m : MovingMask B D F₁) :
    average T (fun p => ∫⁻ x, movingReverseError hn η A w F₁ p x ∂B.law) ≤
      ENNReal.ofReal ((96/94 : ℝ)*(budget η D c C*s))*B.law univ := by
  let : IsFiniteMeasure B.law := B.finite
  have hD := (m.bd T ⟨B.hT,le_rfl⟩).hd
  have hb := budget_nonneg hη hD B.hc B.hcc
  apply average_cost (movingReverseError_measurable hn h η hw m.hm) (mul_nonneg hb B.hs.le)
  filter_upwards [obstacleMeasure_support B.p h B.u b] with x hx
  intro z hz
  have hK : 0 ≤ errorCoeff η D C*s := by
    have := B.hs
    have := B.Cpos
    unfold errorCoeff bandHeatConstant
    positivity
  have hs := B.envelope_budget hz.le hK hx
  rw [show budget η D c C*s = errorCoeff η D C*s*(145*residence c C+1) by unfold budget; ring]
  refine le_trans ?_ hs
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Iic] with a ha
  have ht : Real.exp a ∈ Ioc 0 T := ⟨Real.exp_pos _, (Real.le_log_iff_exp_le B.hT).mp ha⟩
  exact B.reverseError_bound hη ht hz.le hw he (m.bd _ ht) hx

theorem pair_replace_raw_reverse (hn : 0 < n) (h : SmoothPair ρ A) (hη : 0 < η) (l : ℝ)
    (hf : Charge f) (hw : Charge w) {σ : Measure (Amb n)} (he : raw w = σ) :
    pair hn l f w (tangentLoss A) ≤
      ENNReal.ofReal (1+η) * pair hn l f w (exteriorLoss A) +
        ∫⁻ x, reverseError hn η l A f x ∂σ := by
  have hq : Measurable (Function.uncurry (fun _ : Amb n => f)) := hf.meas.comp measurable_snd
  have hh : Measurable (reverseError hn η l A f) :=
    reverseError_measurable hn h η measurable_const measurable_id hq
  rw [← he,raw,lintegral_withDensity_eq_lintegral_mul _ hw.meas.ennreal_ofReal hh]
  exact pair_replace_reverse hn h hη l hf hw

theorem Band.replace_reverse (hη : 0 < η) (hw : Charge w) (he : raw w = B.law)
    (m : MovingMask B D F₁) :
    movingPair hn T w F₁ (tangentLoss A) ≤
      ENNReal.ofReal (1+η) * movingPair hn T w F₁ (exteriorLoss A) +
        ENNReal.ofReal ((96/94 : ℝ)*(budget η D c C*s))*B.law univ := by
  let : IsFiniteMeasure B.law := B.finite
  have hJ := movingReverseError_measurable hn h η hw m.hm
  have hm : Measurable (fun p => ∫⁻ x, movingReverseError hn η A w F₁ p x ∂B.law) :=
    hJ.lintegral_prod_right'
  unfold movingPair
  refine le_trans ?_ (add_le_add le_rfl (B.total_reverseError hη hw he m))
  apply average_add ENNReal.ofReal_ne_top hm
  intro a ha z _
  have ht : Real.exp a ∈ Ioc 0 T := ⟨Real.exp_pos _, (Real.le_log_iff_exp_le B.hT).mp ha⟩
  exact pair_replace_raw_reverse hn h hη (z*Real.exp a) (hw.mul (m.bd _ ht).charge) hw he
theorem Band.replace_mass_reverse (hη : 0 < η) (hw : Charge w) (he : raw w = B.law)
    (m : MovingMask B D F₁) (hq : ‖weightedH2Value B.p B.q‖^2 ≤ K) :
    movingPair hn T w F₁ (tangentLoss A) ≤
      ENNReal.ofReal (1+η) * movingPair hn T w F₁ (exteriorLoss A) +
        ENNReal.ofReal (constant η D c C M*s*K) := by
  have hb := budget_nonneg hη (m.bd T ⟨B.hT,le_rfl⟩).hd B.hc B.hcc
  have hs := B.hs
  refine (B.replace_reverse hη hw he m).trans (add_le_add le_rfl ?_)
  apply (mul_le_mul_right (B.mass hq) _).trans_eq
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold constant
  ring

/-- Reverse angle replacement with the same true moving heat error.
It bounds the rotational angle by the coercive bivector energy. -/
theorem Band.W11_reverse (hq : ‖weightedH2Value B.p B.q‖^2 ≤ K) :
    ∃ W : Amb n → ℝ, Charge W ∧
      (∀ᵐ x ∂weighted ρ, W x = obstacleWeight b (weightedH2Value B.p B.u) x) ∧
      ∀ (D : ℝ) (F : ℝ → Amb n → ℝ), MovingMask B D F → ∀ η : ℝ, 0 < η →
        average T (fun p => ENNReal.ofReal (RoundNormal.angularI n hn ρ A (p.2*Real.exp p.1)
          ((W*F (Real.exp p.1)) ∘ radial n) (W ∘ radial n))) ≤
          ENNReal.ofReal (1+η)*average T (fun p =>
            ENNReal.ofReal (RoundNormal.angularIHat n hn ρ A (p.2*Real.exp p.1)
              ((W*F (Real.exp p.1)) ∘ radial n) (W ∘ radial n))) +
          ENNReal.ofReal (constant η D c C M*s*K) := by
  obtain ⟨W,hW,hW',hσ⟩ := B.exists_density
  refine ⟨W,hW,hW',?_⟩
  intro D F m η hη
  have hh := B.replace_mass_reverse hη ((rho_charge B.p h).mul hW) hσ m hq
  unfold movingPair at hh
  refine le_trans (le_of_eq (average_eq B.hT ?_)) (hh.trans ?_)
  · intro a ha z
    dsimp only
    rw [mul_assoc]
    exact (actual_pair hn B.p h _ (hW.mul (m.bd _ ha).charge) hW).1.symm
  · apply add_le_add _ le_rfl
    apply mul_le_mul_right
    apply le_of_eq (average_eq B.hT ?_)
    intro a ha z
    dsimp only
    rw [mul_assoc]
    exact (actual_pair hn B.p h _ (hW.mul (m.bd _ ha).charge) hW).2

end YauGap.Comparison
