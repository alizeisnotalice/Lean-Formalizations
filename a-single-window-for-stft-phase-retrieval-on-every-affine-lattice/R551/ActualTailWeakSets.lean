module
public import R551.ActualAffineCompact
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
@[expose] public section
noncomputable section
namespace R551
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

def tailRestriction {d : ℕ} (R : ℕ) :
    ComplexL2 d→L[ℂ]SupportHilbert (outside (d:=d) R) :=
  LpToLpRestrictCLM (Space d) ℂ ℂ volume 2 (outside R)

theorem tailRestriction_norm {d : ℕ} (R : ℕ) (f : ComplexL2 d) :
    ‖tailRestriction R f‖=(eL2 (f:Space d→ℂ) (volume.restrict (outside R))).toReal := by
  rw [Lp.norm_def,eL2]
  congr 1
  exact eLpNorm_congr_ae (LpToLpRestrictCLM_coeFn ℂ (outside R) f)

def levelRadius (l : ℕ) : ℝ≥0 := l+1
def levelTailBound (ε : ℕ→ℝ) (l R : ℕ) : ℝ :=
  (l+1:ℝ)*(min 1 (ε R))^(1/(l+1:ℝ))

def weakTailSet {d : ℕ} (ε : ℕ→ℝ) (l : ℕ) : Set (WeakBound (ComplexL2 d) (levelRadius l)) :=
  ⋂ R : ℕ, weakOperatorConstraint (tailRestriction R) (levelTailBound ε l R)

theorem weakTailSet_closed {d : ℕ} (ε : ℕ→ℝ) (l : ℕ) :
    IsClosed (weakTailSet (d:=d) ε l) :=
  isClosed_iInter (fun R=>weakOperatorConstraint_closed _ _)

theorem weakTailSet_point {d : ℕ} {ε : ℕ→ℝ} (hp : ∀ R : ℕ,0<ε R)
    (l : ℕ) (f : ComplexL2 d) (hf : ‖f‖≤(levelRadius l:ℝ)) :
    weakBoundPoint f hf∈weakTailSet ε l ↔
      ∀ R : ℕ, (eL2 (f:Space d→ℂ) (volume.restrict (outside R))).toReal≤levelTailBound ε l R := by
  unfold weakTailSet
  rw [mem_iInter]
  apply forall_congr'
  intro R
  have hn : 0≤levelTailBound ε l R := by
    unfold levelTailBound
    positivity [show 0≤min 1 (ε R) from le_min (by norm_num) (hp R).le]
  rw [weakOperatorConstraint_point _ _ hn,tailRestriction_norm]

theorem levelTailSet_stable {d : ℕ} {ε : ℕ→ℝ} (hp : ∀ R : ℕ,0<ε R) {f : ComplexL2 d}
    {l : ℕ} (h : ∀ R : ℕ,(eL2 (f:Space d→ℂ) (volume.restrict (outside R))).toReal≤levelTailBound ε l R) :
    timeTailClass ε (f:Space d→ℂ) := by
  refine ⟨Lp.memLp f,l+1,1/(l+1:ℝ),by positivity,by positivity,?_⟩
  intro R
  exact (h R).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (le_min (by norm_num) (hp R).le) (min_le_right _ _) (by positivity)) (by positivity))

theorem tail_class_level {d : ℕ} {ε : ℕ→ℝ} (hp : ∀ R : ℕ,0<ε R) (f : ComplexL2 d)
    (hf : timeTailClass ε (f:Space d→ℂ)) (l₀ : ℕ) :
    ∃ l≥l₀, ‖f‖≤(levelRadius l:ℝ) ∧
      ∀ R : ℕ,(eL2 (f:Space d→ℂ) (volume.restrict (outside R))).toReal≤levelTailBound ε l R := by
  obtain ⟨_,C,s,hC,hs,h⟩ := hf
  obtain ⟨J,hJ⟩ : ∃ J : ℕ, C+‖f‖+1/s+(l₀:ℝ)<J := exists_nat_gt _
  refine ⟨J,by exact_mod_cast (show (l₀:ℝ)≤J by linarith [norm_nonneg f,one_div_pos.mpr hs]),?_ ,?_⟩
  · simp [levelRadius]
    linarith [one_div_pos.mpr hs]
  intro R
  have hCJ : C≤(J+1:ℝ) := by linarith [norm_nonneg f,one_div_pos.mpr hs,Nat.cast_nonneg (α:=ℝ) l₀]
  have hSJ : 1/(J+1:ℝ)≤s := by
    rw [div_le_iff₀ (by positivity),mul_comm s,←div_le_iff₀ hs]
    linarith [norm_nonneg f,Nat.cast_nonneg (α:=ℝ) l₀]
  unfold levelTailBound
  by_cases hε : ε R≤1
  · rw [min_eq_right hε]
    exact (h R).trans (mul_le_mul hCJ (Real.rpow_le_rpow_of_exponent_ge (hp R) hε hSJ)
      (Real.rpow_nonneg (hp R).le _) (by positivity))
  · rw [min_eq_left (le_of_not_ge hε),Real.one_rpow,mul_one]
    calc
      _ ≤ (eL2 (f:Space d→ℂ) volume).toReal := eL2_toReal_mono_measure (Lp.memLp f) Measure.restrict_le_self
      _ = ‖f‖ := by rfl
      _ ≤ _ := by linarith [one_div_pos.mpr hs]

theorem levelTail_monotone {d : ℕ} {ε : ℕ→ℝ} (hp : ∀ R : ℕ,0<ε R) {f : ComplexL2 d}
    {l m : ℕ} (hlm : l≤m)
    (h : ∀ R : ℕ,(eL2 (f:Space d→ℂ) (volume.restrict (outside R))).toReal≤levelTailBound ε l R) :
    ∀ R : ℕ,(eL2 (f:Space d→ℂ) (volume.restrict (outside R))).toReal≤levelTailBound ε m R := by
  intro R
  apply (h R).trans
  unfold levelTailBound
  have hmin : 0<min 1 (ε R) := lt_min (by norm_num) (hp R)
  apply mul_le_mul
  · exact_mod_cast Nat.succ_le_succ hlm
  · apply Real.rpow_le_rpow_of_exponent_ge hmin (min_le_left _ _)
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.succ_le_succ hlm
  · positivity
  · positivity

theorem rankInner_phase {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y : E} (h : ∀ u v : E, ⟪u,x⟫_ℂ*conj ⟪v,x⟫_ℂ=⟪u,y⟫_ℂ*conj ⟪v,y⟫_ℂ) :
    ∃ c : ℂ, ‖c‖=1 ∧ x=c • y := by
  by_cases hy : y=0
  · refine ⟨1,norm_one,?_⟩
    rw [hy,smul_zero]
    have hx := h x x
    simp [hy,Complex.mul_conj] at hx
    simpa using hx
  · let a := ⟪y,x⟫_ℂ
    let b := ⟪y,y⟫_ℂ
    have hb : b≠0 := inner_self_ne_zero.mpr hy
    have hyy := h y y
    change a*conj a=b*conj b at hyy
    have ha : a≠0 := by
      intro ha
      rw [ha,zero_mul] at hyy
      exact mul_ne_zero hb (by simpa using hb) hyy.symm
    let c := conj b / conj a
    have hc : ‖c‖=1 := by
      have hn := congrArg norm hyy
      simp only [norm_mul,Complex.norm_conj] at hn
      have hab : ‖a‖=‖b‖ := by nlinarith [norm_nonneg a,norm_nonneg b]
      dsimp only [c]
      rw [norm_div,Complex.norm_conj,Complex.norm_conj,hab,div_self (norm_ne_zero_iff.mpr hb)]
    have hEq (u : E) : ⟪u,x-c • y⟫_ℂ=0 := by
      rw [inner_sub_right,inner_smul_right,sub_eq_zero]
      have hh := h u y
      change ⟪u,x⟫_ℂ*conj a=⟪u,y⟫_ℂ*conj b at hh
      dsimp only [c]
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff (by simpa using ha)).mpr
      simpa [mul_comm] using hh
    exact ⟨c,hc,sub_eq_zero.mp (inner_self_eq_zero.mp (hEq (x-c • y)))⟩

theorem rankInner_dense_phase {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y : E} (e : ℕ→E) (he : DenseRange e)
    (h : ∀ i j, ⟪e i,x⟫_ℂ*conj ⟪e j,x⟫_ℂ=⟪e i,y⟫_ℂ*conj ⟪e j,y⟫_ℂ) :
    ∃ c : ℂ, ‖c‖=1 ∧ x=c • y := by
  apply rankInner_phase
  intro u v
  have h' (i : ℕ) : ∀ v, ⟪e i,x⟫_ℂ*conj ⟪v,x⟫_ℂ=⟪e i,y⟫_ℂ*conj ⟪v,y⟫_ℂ := by
    intro v
    have hc : IsClosed {v : E | ⟪e i,x⟫_ℂ*conj ⟪v,x⟫_ℂ=⟪e i,y⟫_ℂ*conj ⟪v,y⟫_ℂ} :=
      isClosed_eq (continuous_const.mul (Complex.continuous_conj.comp
      (continuous_inner.comp (continuous_id.prodMk continuous_const))))
      (continuous_const.mul (Complex.continuous_conj.comp
      (continuous_inner.comp (continuous_id.prodMk continuous_const))))
    exact hc.closure_subset_iff.mpr (show range e⊆_ from by rintro _ ⟨j,rfl⟩; exact h i j) (he v)
  have hc : IsClosed {u : E | ⟪u,x⟫_ℂ*conj ⟪v,x⟫_ℂ=⟪u,y⟫_ℂ*conj ⟪v,y⟫_ℂ} :=
    isClosed_eq ((continuous_inner.comp (continuous_id.prodMk continuous_const)).mul continuous_const)
    ((continuous_inner.comp (continuous_id.prodMk continuous_const)).mul continuous_const)
  exact hc.closure_subset_iff.mpr (show range e⊆_ from by rintro _ ⟨i,rfl⟩; exact h' i v) (he u)

end R551
