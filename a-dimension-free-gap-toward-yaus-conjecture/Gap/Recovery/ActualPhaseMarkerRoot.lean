module
public import Gap.Recovery.ActualRecoveryIntrinsicWindowAssembly
public import Gap.Endpoint.ActivationEnlargement

@[expose] public noncomputable section
namespace YauGap.Recovery
open Geometry Moving Endpoint Selection MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal NNReal InnerProductSpace

/-- The literal first enlargement in Section 10 is distinct from the
detector's later three nested recovery cutoffs. -/
def phasePsiWindow (K : ℝ) : RecoveryWindow :=
  ⟨1/2,3/4,9/4,3,3/8,7/16,2*K,3*K,3/8,1/2,4,6⟩
theorem phasePsiWindow_valid {K : ℝ} (hK : 0<K) : (phasePsiWindow K).Valid := by
  unfold RecoveryWindow.Valid phasePsiWindow
  norm_num
  linarith
theorem phasePsiWindow_eq (K : ℝ) (z : Fin 5→ℝ) :
    (phasePsiWindow K).value z=activationEnlargement K z := rfl

/-- Literal scalar root of a square plateau, not a nonsmooth square root. -/
def phasePlateauRoot (a b c d x : ℝ) : ℝ :=
  risingCutoff a b x*(1-risingCutoff c d x)

theorem phasePlateauRoot_smooth (a b c d : ℝ) : ContDiff ℝ ∞ (phasePlateauRoot a b c d) :=
  (risingCutoff_smooth _ _).mul (contDiff_const.sub (risingCutoff_smooth _ _))

theorem phasePlateauRoot_between (a b c d x : ℝ) : phasePlateauRoot a b c d x∈Icc (0:ℝ) 1 := by
  unfold phasePlateauRoot
  exact ⟨mul_nonneg (risingCutoff_nonneg _ _ _) (sub_nonneg.mpr (risingCutoff_le_one _ _ _)),
    (mul_le_of_le_one_right (risingCutoff_nonneg _ _ _) (sub_le_self _ (risingCutoff_nonneg _ _ _))).trans
      (risingCutoff_le_one _ _ _)⟩

theorem phasePlateauRoot_compact {a b c d : ℝ} (hab : a<b) (hcd : c<d) :
    HasCompactSupport (phasePlateauRoot a b c d) := by
  refine HasCompactSupport.intro (isCompact_Icc (a:=a) (b:=d)) ?_
  intro x hx
  rw [mem_Icc,not_and_or,not_le,not_le] at hx
  rcases hx with hx|hx
  · simp [phasePlateauRoot,risingCutoff_zero hab hx.le]
  · simp [phasePlateauRoot,risingCutoff_one hcd hx.le]

theorem phasePlateauRoot_deriv_bound {a b c d : ℝ} (hab : a<b) (hcd : c<d) :
    ∃ D≥0,∀ x,|deriv (phasePlateauRoot a b c d) x|≤D := by
  have hf := ((show ContDiff ℝ ((∞:ℕ∞ω)+1) (phasePlateauRoot a b c d) by
    simpa using phasePlateauRoot_smooth a b c d).deriv').continuous
  exact exists_abs_bound_of_compact_support hf (phasePlateauRoot_compact hab hcd).deriv

def RecoveryWindow.rootValue (w : RecoveryWindow) (z : Fin 5→ℝ) : ℝ :=
  phasePlateauRoot w.a₀ w.a₁ w.a₂ w.a₃ (z 0)*
    risingCutoff w.b₀ w.b₁ (z 1)*risingCutoff w.b₀ w.b₁ (z 2)*
    (1-risingCutoff w.m₀ w.m₁ (z 3))*phasePlateauRoot w.t₀ w.t₁ w.t₂ w.t₃ (z 4)

theorem RecoveryWindow.rootValue_sq (w : RecoveryWindow) (z : Fin 5→ℝ) :
    (w.rootValue z)^2=w.value z := by
  unfold RecoveryWindow.rootValue RecoveryWindow.value phasePlateauRoot activationPlateau
  ring

theorem RecoveryWindow.rootValue_nonneg (w : RecoveryWindow) (z : Fin 5→ℝ) : 0≤w.rootValue z := by
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (phasePlateauRoot_between ..).1
    (risingCutoff_nonneg _ _ _)) (risingCutoff_nonneg _ _ _))
    (sub_nonneg.mpr (risingCutoff_le_one _ _ _))) (phasePlateauRoot_between ..).1

theorem RecoveryWindow.rootValue_smooth (w : RecoveryWindow) : ContDiff ℝ ∞ w.rootValue := by
  have hEval (i : Fin 5) : ContDiff ℝ ∞ (fun x : Fin 5→ℝ=>x i) :=
    contDiff_apply ℝ (fun _ : Fin 5=>ℝ) i
  have hRamp (a b : ℝ) (i : Fin 5) : ContDiff ℝ ∞ (fun x : Fin 5→ℝ=>risingCutoff a b (x i)) :=
    (risingCutoff_smooth a b).comp (hEval i)
  have hRoot (a b c d : ℝ) (i : Fin 5) : ContDiff ℝ ∞ (fun x : Fin 5→ℝ=>phasePlateauRoot a b c d (x i)) :=
    (phasePlateauRoot_smooth a b c d).comp (hEval i)
  unfold RecoveryWindow.rootValue
  fun_prop (disch := first | exact hRamp _ _ _ | exact hRoot _ _ _ _ _)

variable {n : ℕ}

def RecoveryFactorJet.rootPlateau {v : Amb n→ℝ} {dv : Amb n→Amb n}
    (hv : VolumeHOne v dv) {a b c d : ℝ} (hab : a<b) (hcd : c<d) : RecoveryFactorJet n where
  value x := phasePlateauRoot a b c d (v x)
  gradient x := deriv (phasePlateauRoot a b c d) (v x) • dv x
  isJet := volumeHOne_comp_smooth_compact hv (phasePlateauRoot_smooth ..) (phasePlateauRoot_compact hab hcd)
  bounds x := phasePlateauRoot_between ..

def RecoveryWindow.rootJet (w : RecoveryWindow) (hw : w.Valid)
    (c : Amb n→Fin 5→ℝ) (dc : Amb n→Fin 5→Amb n)
    (hC : ∀ i,VolumeHOne (fun x=>c x i) (fun x=>dc x i)) : RecoveryFactorJet n :=
  let u := RecoveryFactorJet.rootPlateau (hC 0) hw.1 hw.2.1
  let v := RecoveryFactorJet.rising (hC 1) hw.2.2.1
  let z := RecoveryFactorJet.rising (hC 2) hw.2.2.1
  let m := RecoveryFactorJet.descending (hC 3) hw.2.2.2.1
  let t := RecoveryFactorJet.rootPlateau (hC 4) hw.2.2.2.2.1 hw.2.2.2.2.2
  ((((u.mul v).mul z).mul m).mul t)

theorem RecoveryWindow.rootJet_value (w : RecoveryWindow) (hw : w.Valid)
    (c : Amb n→Fin 5→ℝ) (dc : Amb n→Fin 5→Amb n)
    (hC : ∀ i,VolumeHOne (fun x=>c x i) (fun x=>dc x i)) (x : Amb n) :
    (w.rootJet hw c dc hC).value x=w.rootValue (c x) := by rfl

theorem RecoveryWindow.rootJet_gradient_measurable (w : RecoveryWindow) (hw : w.Valid)
    (c : ℝ→Amb n→Fin 5→ℝ) (dc : ℝ→Amb n→Fin 5→Amb n)
    (hC : ∀ t i,VolumeHOne (fun x=>c t x i) (fun x=>dc t x i))
    (hc : ∀ i,Measurable (fun z : ℝ×Amb n=>c z.1 z.2 i))
    (hd : ∀ i,Measurable (fun z : ℝ×Amb n=>dc z.1 z.2 i)) :
    Measurable (fun z : ℝ×Amb n=>(w.rootJet hw (c z.1) (dc z.1) (hC z.1)).gradient z.2) := by
  have hp (a b d e : ℝ) : Measurable (deriv (phasePlateauRoot a b d e)) :=
    ((show ContDiff ℝ ((∞ : ℕ∞ω)+1) (phasePlateauRoot a b d e) by
      simpa using phasePlateauRoot_smooth a b d e).deriv').continuous.measurable
  have hr (a b : ℝ) : Measurable (deriv (risingCutoff a b)) :=
    ((show ContDiff ℝ ((∞ : ℕ∞ω)+1) (risingCutoff a b) by
      simpa using risingCutoff_smooth a b).deriv').continuous.measurable
  have hrd (a b : ℝ) : Measurable (deriv (fun y => 1-risingCutoff a b y)) := by
    have h : ContDiff ℝ ∞ (fun y => 1-risingCutoff a b y) := contDiff_const.sub (risingCutoff_smooth a b)
    exact ((show ContDiff ℝ ((∞ : ℕ∞ω)+1) (fun y => 1-risingCutoff a b y) by simpa using h).deriv').continuous.measurable
  let A₀ := fun z : ℝ × Amb n => phasePlateauRoot w.a₀ w.a₁ w.a₂ w.a₃ (c z.1 z.2 0)
  let A₁ := fun z : ℝ × Amb n => risingCutoff w.b₀ w.b₁ (c z.1 z.2 1)
  let A₂ := fun z : ℝ × Amb n => risingCutoff w.b₀ w.b₁ (c z.1 z.2 2)
  let A₃ := fun z : ℝ × Amb n => 1-risingCutoff w.m₀ w.m₁ (c z.1 z.2 3)
  let A₄ := fun z : ℝ × Amb n => phasePlateauRoot w.t₀ w.t₁ w.t₂ w.t₃ (c z.1 z.2 4)
  let D₀ := fun z : ℝ × Amb n => deriv (phasePlateauRoot w.a₀ w.a₁ w.a₂ w.a₃) (c z.1 z.2 0) • dc z.1 z.2 0
  let D₁ := fun z : ℝ × Amb n => deriv (risingCutoff w.b₀ w.b₁) (c z.1 z.2 1) • dc z.1 z.2 1
  let D₂ := fun z : ℝ × Amb n => deriv (risingCutoff w.b₀ w.b₁) (c z.1 z.2 2) • dc z.1 z.2 2
  let D₃ := fun z : ℝ × Amb n => deriv (fun y => 1-risingCutoff w.m₀ w.m₁ y) (c z.1 z.2 3) • dc z.1 z.2 3
  let D₄ := fun z : ℝ × Amb n => deriv (phasePlateauRoot w.t₀ w.t₁ w.t₂ w.t₃) (c z.1 z.2 4) • dc z.1 z.2 4
  have hA₀ : Measurable A₀ := (phasePlateauRoot_smooth ..).continuous.measurable.comp (hc 0)
  have hA₁ : Measurable A₁ := (risingCutoff_smooth ..).continuous.measurable.comp (hc 1)
  have hA₂ : Measurable A₂ := (risingCutoff_smooth ..).continuous.measurable.comp (hc 2)
  have hA₃ : Measurable A₃ := measurable_const.sub ((risingCutoff_smooth ..).continuous.measurable.comp (hc 3))
  have hA₄ : Measurable A₄ := (phasePlateauRoot_smooth ..).continuous.measurable.comp (hc 4)
  have hD₀ : Measurable D₀ := ((hp ..).comp (hc 0)).smul (hd 0)
  have hD₁ : Measurable D₁ := ((hr ..).comp (hc 1)).smul (hd 1)
  have hD₂ : Measurable D₂ := ((hr ..).comp (hc 2)).smul (hd 2)
  have hD₃ : Measurable D₃ := ((hrd ..).comp (hc 3)).smul (hd 3)
  have hD₄ : Measurable D₄ := ((hp ..).comp (hc 4)).smul (hd 4)
  let X₁ := fun z=>A₁ z • D₀ z+A₀ z • D₁ z
  let X₂ := fun z=>A₂ z • X₁ z+(A₀ z*A₁ z) • D₂ z
  let X₃ := fun z=>A₃ z • X₂ z+(A₀ z*A₁ z*A₂ z) • D₃ z
  have hX₁ : Measurable X₁ := (hA₁.smul hD₀).add (hA₀.smul hD₁)
  have hX₂ : Measurable X₂ := (hA₂.smul hX₁).add ((hA₀.mul hA₁).smul hD₂)
  have hX₃ : Measurable X₃ := (hA₃.smul hX₂).add (((hA₀.mul hA₁).mul hA₂).smul hD₃)
  exact (hA₄.smul hX₃).add ((((hA₀.mul hA₁).mul hA₂).mul hA₃).smul hD₄)

theorem RecoveryWindow.rootJet_seminorm_gradient_budget (w : RecoveryWindow) (hw : w.Valid) :
    ∃ C > 0, ∀ {n : ℕ} (N : Seminorm ℝ (Amb n)) (c : Amb n → Fin 5 → ℝ) (dc : Amb n → Fin 5 → Amb n)
      (hC : ∀ i,VolumeHOne (fun x => c x i) (fun x => dc x i)) (x : Amb n),
      (N ((w.rootJet hw c dc hC).gradient x))^2 ≤
        C*((N (dc x 0))^2+(N (dc x 1))^2+(N (dc x 2))^2+(N (dc x 3))^2+(N (dc x 4))^2) := by
  obtain ⟨D₀,hD₀,hA⟩ := phasePlateauRoot_deriv_bound hw.1 hw.2.1
  obtain ⟨D₁,hD₁,hB⟩ := risingCutoff_deriv_bound hw.2.2.1
  obtain ⟨D₂,hD₂,hM⟩ := risingCutoff_deriv_bound hw.2.2.2.1
  obtain ⟨D₃,hD₃,hT⟩ := phasePlateauRoot_deriv_bound hw.2.2.2.2.1 hw.2.2.2.2.2
  let D := 1+D₀^2+D₁^2+D₂^2+D₃^2
  refine ⟨64*D,by unfold D; positivity,?_⟩
  intro n N c dc hC x
  let u := RecoveryFactorJet.rootPlateau (hC 0) hw.1 hw.2.1
  let v := RecoveryFactorJet.rising (hC 1) hw.2.2.1
  let z := RecoveryFactorJet.rising (hC 2) hw.2.2.1
  let m := RecoveryFactorJet.descending (hC 3) hw.2.2.2.1
  let t := RecoveryFactorJet.rootPlateau (hC 4) hw.2.2.2.2.1 hw.2.2.2.2.2
  have hu : (N (u.gradient x))^2 ≤ D₀^2*(N (dc x 0))^2 :=
    recovery_seminorm_smul_gradient_bound N _ _ (hA _)
  have hv : (N (v.gradient x))^2 ≤ D₁^2*(N (dc x 1))^2 :=
    recovery_seminorm_smul_gradient_bound N _ _ (hB _)
  have hz : (N (z.gradient x))^2 ≤ D₁^2*(N (dc x 2))^2 :=
    recovery_seminorm_smul_gradient_bound N _ _ (hB _)
  have hm : (N (m.gradient x))^2 ≤ D₂^2*(N (dc x 3))^2 := by
    apply recovery_seminorm_smul_gradient_bound N
    rw [(((risingCutoff_smooth w.m₀ w.m₁).differentiable (by simp) (c x 3)).hasDerivAt.const_sub (1:ℝ)).deriv,abs_neg]
    exact hM _
  have ht : (N (t.gradient x))^2 ≤ D₃^2*(N (dc x 4))^2 :=
    recovery_seminorm_smul_gradient_bound N _ _ (hT _)
  let W := u.mul v
  let Y := W.mul z
  let Q := Y.mul m
  have hW := u.mul_seminorm_gradient_bound v N x
  have hY := W.mul_seminorm_gradient_bound z N x
  have hQ := Y.mul_seminorm_gradient_bound m N x
  have hFinal := Q.mul_seminorm_gradient_bound t N x
  change (N ((Q.mul t).gradient x))^2 ≤ _
  have hD : 0 ≤ D := by unfold D; positivity
  have hd₀ : D₀^2 ≤ D := by unfold D; nlinarith only [sq_nonneg D₁,sq_nonneg D₂,sq_nonneg D₃]
  have hd₁ : D₁^2 ≤ D := by unfold D; nlinarith only [sq_nonneg D₀,sq_nonneg D₂,sq_nonneg D₃]
  have hd₂ : D₂^2 ≤ D := by unfold D; nlinarith only [sq_nonneg D₀,sq_nonneg D₁,sq_nonneg D₃]
  have hd₃ : D₃^2 ≤ D := by unfold D; nlinarith only [sq_nonneg D₀,sq_nonneg D₁,sq_nonneg D₂]
  nlinarith only [hW,hY,hQ,hFinal,hu,hv,hz,hm,ht,
    mul_le_mul_of_nonneg_right hd₀ (sq_nonneg (N (dc x 0))),
    mul_le_mul_of_nonneg_right hd₁ (sq_nonneg (N (dc x 1))),
    mul_le_mul_of_nonneg_right hd₁ (sq_nonneg (N (dc x 2))),
    mul_le_mul_of_nonneg_right hd₂ (sq_nonneg (N (dc x 3))),
    mul_le_mul_of_nonneg_right hd₃ (sq_nonneg (N (dc x 4))),
    mul_nonneg hD (sq_nonneg (N (dc x 0))),mul_nonneg hD (sq_nonneg (N (dc x 1))),
    mul_nonneg hD (sq_nonneg (N (dc x 2))),mul_nonneg hD (sq_nonneg (N (dc x 3))),mul_nonneg hD (sq_nonneg (N (dc x 4)))]

theorem RecoveryWindow.rootJet_stress_gradient_budget (w : RecoveryWindow) (hw : w.Valid) :
    ∃ C>0,∀ {n : ℕ} (c : Amb n→Fin 5→ℝ) (dc : Amb n→Fin 5→Amb n)
      (hC : ∀ i,VolumeHOne (fun x=>c x i) (fun x=>dc x i))
      (x : Amb n) (A : End n) (hA : Admissible x A),
      ⟪A ((w.rootJet hw c dc hC).gradient x),(w.rootJet hw c dc hC).gradient x⟫_ℝ≤
      C*(⟪A (dc x 0),dc x 0⟫_ℝ+⟪A (dc x 1),dc x 1⟫_ℝ+
        ⟪A (dc x 2),dc x 2⟫_ℝ+⟪A (dc x 3),dc x 3⟫_ℝ+⟪A (dc x 4),dc x 4⟫_ℝ) := by
  obtain ⟨C,hC,h⟩ := w.rootJet_seminorm_gradient_budget hw
  refine ⟨C,hC,?_⟩
  intro n c dc hC x A hA
  let B : Amb n→ₗ[ℝ] Amb n→ₗ[ℝ] ℝ :=
    (ContinuousLinearMap.coeLM ℝ).comp (pullInner A (ContinuousLinearMap.id ℝ (Amb n))).toLinearMap
  have hB (u v : Amb n) : B u v=⟪A u,v⟫_ℝ := rfl
  let N := quadraticSeminorm B (fun u v => by rw [hB,hB,hA.2.1 u v,real_inner_comm]) hA.2.2.1
  have hN (u : Amb n) : N u^2=⟪A u,u⟫_ℝ := by
    change Real.sqrt (B u u)^2=_
    rw [hB,Real.sq_sqrt (hA.2.2.1 u)]
  simpa only [hN] using h N c dc hC x

end YauGap.Recovery
