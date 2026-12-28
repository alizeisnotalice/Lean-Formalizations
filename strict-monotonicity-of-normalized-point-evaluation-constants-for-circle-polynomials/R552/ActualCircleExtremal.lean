module
public import R552.ActualCirclePolynomial
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators
abbrev UnitCoefficients (n : ℕ) := {a : CircleCoeff n // ‖a‖=1}
abbrev PositiveExponent := {p : ℝ // 0<p}

def coeffRatio {n : ℕ} (p : ℝ) (z : ℂ) (a : CircleCoeff n) : ℝ :=
  ‖coeffEval a z‖^p/coeffMoment p a

theorem unitCoefficients_eq_sphere (n : ℕ) :
    {a : CircleCoeff n | ‖a‖=1}=Metric.sphere 0 1 := by ext a; simp [Metric.mem_sphere,dist_zero_right]

instance unitCoefficients_compactSpace (n : ℕ) : CompactSpace (UnitCoefficients n) :=
  isCompact_iff_compactSpace.mp (unitCoefficients_eq_sphere n ▸ isCompact_sphere (0:CircleCoeff n) 1)

def oneCoeff (n : ℕ) : CircleCoeff n := Pi.single 0 1

theorem oneCoeff_norm (n : ℕ) : ‖oneCoeff n‖=1 := by
  simp [oneCoeff,Pi.norm_single]

theorem oneCoeff_eval (n : ℕ) (z : ℂ) : coeffEval (oneCoeff n) z=1 := by
  unfold coeffEval oneCoeff
  rw [Finset.sum_eq_single (0:Fin (n+1))]
  · simp
  · intro b hb hne; simp [Pi.single_eq_of_ne hne]
  · simp

instance unitCoefficients_nonempty (n : ℕ) : Nonempty (UnitCoefficients n) :=
  ⟨⟨oneCoeff n,oneCoeff_norm n⟩⟩

theorem oneCoeff_moment (n : ℕ) (p : ℝ) : coeffMoment p (oneCoeff n)=1 := by
  simp [coeffMoment,coeffBoundary,oneCoeff_eval]

def normalizeCoeff {n : ℕ} (a : CircleCoeff n) (ha : a≠0) : UnitCoefficients n :=
  ⟨((‖a‖⁻¹:ℝ):ℂ) • a,by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]⟩

theorem normalizeCoeff_ratio {n : ℕ} (p : ℝ) (z : ℂ) (a : CircleCoeff n) (ha : a≠0) :
    coeffRatio p z (normalizeCoeff a ha).1=coeffRatio p z a := by
  unfold normalizeCoeff coeffRatio
  rw [coeffEval_smul,coeffMoment_smul,norm_mul,Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  have h : ‖((‖a‖⁻¹:ℝ):ℂ)‖^p≠0 := (Real.rpow_pos_of_pos (norm_pos_iff.mpr
    (Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr ha)))) _).ne'
  rw [mul_div_mul_left _ _ h]

theorem unitCoeff_ne_zero {n : ℕ} (a : UnitCoefficients n) : (a.1:CircleCoeff n)≠0 := by
  intro h
  simpa [h] using a.2

theorem coeffRatio_joint_continuous {n : ℕ} :
    Continuous (fun q : (PositiveExponent × ℂ) × UnitCoefficients n => coeffRatio q.1.1 q.1.2 q.2.1) := by
  unfold coeffRatio
  have hEval : Continuous (fun q : (PositiveExponent × ℂ) × UnitCoefficients n => coeffEval q.2.1 q.1.2) :=
    (coeffEval_continuous n).comp ((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_snd.comp continuous_fst))
  have hPower : Continuous (fun q : (PositiveExponent × ℂ) × UnitCoefficients n => ‖coeffEval q.2.1 q.1.2‖^(q.1.1:ℝ)) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    exact (Real.continuousAt_rpow_of_pos _ q.1.1.property).comp
      ((hEval.norm.prodMk (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).continuousAt)
  have hMoment : Continuous (fun q : (PositiveExponent × ℂ) × UnitCoefficients n => coeffMoment q.1.1 q.2.1) :=
    coeffMoment_joint_continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  exact hPower.div hMoment (fun q => (coeffMoment_pos q.1.1.property (unitCoeff_ne_zero q.2)).ne')

theorem pointEvaluation_eq_range {n : ℕ} {p : ℝ} (hp : 0<p) (z : ℂ) :
    pointEvaluation n p z=sSup (range (fun a : UnitCoefficients n => coeffRatio p z a.1)) := by
  unfold pointEvaluation
  have he : {v : ℝ | ∃ P : Polynomial ℂ,P≠0 ∧ P.natDegree≤n ∧ v=‖P.eval z‖^p/boundaryMoment p P} =
    range (fun a : UnitCoefficients n => coeffRatio p z a.1) := by
    ext v
    constructor
    · rintro ⟨P,hP,hdeg,rfl⟩
      let a : CircleCoeff n := fun i => P.coeff i
      have he : coeffPolynomial a=P := coeffPolynomial_recover P hdeg
      have ha : a≠0 := fun h => hP (by rw [←he,h]; simp [coeffPolynomial])
      refine ⟨normalizeCoeff a ha,?_⟩
      change coeffRatio p z (normalizeCoeff a ha).1=‖P.eval z‖^p/boundaryMoment p P
      rw [normalizeCoeff_ratio]
      simp [coeffRatio,coeffMoment_eq_boundaryMoment,←coeffPolynomial_eval,he]
    · rintro ⟨a,rfl⟩
      refine ⟨coeffPolynomial a.1,(coeffPolynomial_eq_zero a.1).not.mpr (unitCoeff_ne_zero a),
        coeffPolynomial_degree a.1,?_⟩
      simp [coeffRatio,coeffMoment_eq_boundaryMoment,←coeffPolynomial_eval]
  rw [he]

theorem pointEvaluation_continuous (n : ℕ) :
    Continuous (fun q : PositiveExponent × ℂ => pointEvaluation n q.1 q.2) := by
  have he : (fun q : PositiveExponent × ℂ => pointEvaluation n q.1 q.2)=
      fun q => sSup ((fun a : UnitCoefficients n => coeffRatio q.1 q.2 a.1) '' (univ:Set (UnitCoefficients n))) := by
    funext q
    rw [image_univ,pointEvaluation_eq_range q.1.property]
  rw [he]
  exact (isCompact_univ (X:=UnitCoefficients n)).continuous_sSup coeffRatio_joint_continuous

theorem pointEvaluation_attained {n : ℕ} {p : ℝ} (hp : 0<p) (z : ℂ) :
    ∃ a : UnitCoefficients n, pointEvaluation n p z=coeffRatio p z a.1 ∧
      ∀ b : CircleCoeff n, b≠0→coeffRatio p z b≤coeffRatio p z a.1 := by
  let f (a : UnitCoefficients n) := coeffRatio p z a.1
  let g : UnitCoefficients n → (PositiveExponent × ℂ) × UnitCoefficients n := fun a => ((⟨p,hp⟩,z),a)
  have hg : Continuous g := continuous_const.prodMk continuous_id
  have hf : Continuous f := coeffRatio_joint_continuous.comp hg
  obtain ⟨a,ha,he,hmax⟩ := (isCompact_univ (X:=UnitCoefficients n)).exists_sSup_image_eq_and_ge
    univ_nonempty hf.continuousOn
  refine ⟨a,by rw [pointEvaluation_eq_range hp,←image_univ]; exact he,fun b hb => ?_⟩
  exact (normalizeCoeff_ratio p z b hb).symm.trans_le (hmax _ (mem_univ _))

theorem pointEvaluation_ge_one {n : ℕ} {p : ℝ} (hp : 0<p) (z : ℂ) : 1≤pointEvaluation n p z := by
  obtain ⟨a,ha,hmax⟩ := pointEvaluation_attained (n:=n) hp z
  have h1 := hmax (oneCoeff n) (fun h => by simpa [h] using oneCoeff_norm n)
  rwa [←ha,coeffRatio,oneCoeff_eval,norm_one,Real.one_rpow,oneCoeff_moment,div_one] at h1

theorem pointEvaluation_pos {n : ℕ} {p : ℝ} (hp : 0<p) (z : ℂ) : 0<pointEvaluation n p z :=
  zero_lt_one.trans_le (pointEvaluation_ge_one hp z)

def pointMinimum (n : ℕ) (p : ℝ) (z : ℂ) : ℝ := (pointEvaluation n p z)⁻¹

theorem pointMinimum_attained {n : ℕ} {p : ℝ} (hp : 0<p) (z : ℂ) :
    ∃ a : CircleCoeff n, coeffEval a z=1 ∧ coeffMoment p a=pointMinimum n p z ∧
      ∀ b : CircleCoeff n,coeffEval b z=1→coeffMoment p a≤coeffMoment p b := by
  obtain ⟨a,ha,hmax⟩ := pointEvaluation_attained (n:=n) hp z
  have hmpos := coeffMoment_pos hp (unitCoeff_ne_zero a)
  have hz : coeffEval a.1 z≠0 := by
    intro h
    rw [coeffRatio,h,norm_zero,Real.zero_rpow hp.ne',zero_div] at ha
    exact (pointEvaluation_pos hp z).ne' ha
  let b : CircleCoeff n := (coeffEval a.1 z)⁻¹ • a.1
  have hb : coeffEval b z=1 := by rw [coeffEval_smul,inv_mul_cancel₀ hz]
  have hm : coeffMoment p b=pointMinimum n p z := by
    rw [coeffMoment_smul,norm_inv,Real.inv_rpow (norm_nonneg _),pointMinimum,ha,coeffRatio,inv_div,mul_comm]
    exact (div_eq_mul_inv _ _).symm
  refine ⟨b,hb,hm,fun c hc => ?_⟩
  have hcn : c≠0 := by intro h; simp [h,coeffEval] at hc
  have hcmp := hmax c hcn
  rw [coeffRatio,hc,norm_one,Real.one_rpow,one_div,←ha] at hcmp
  rw [hm,pointMinimum,←inv_inv (coeffMoment p c)]
  exact inv_anti₀ (inv_pos.mpr (coeffMoment_pos hp hcn)) hcmp

end R552
