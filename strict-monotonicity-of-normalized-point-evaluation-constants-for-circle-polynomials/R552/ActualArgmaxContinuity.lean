module
public import R552.ActualExponentDerivative
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory

abbrev StrictExponent := {p : ℝ // 1<p}
def strictToPositive (p : StrictExponent) : PositiveExponent := ⟨p.1,zero_lt_one.trans p.2⟩
theorem strictToPositive_continuous : Continuous strictToPositive :=
  continuous_subtype_val.subtype_mk _

def normalizedExtremizer (n : ℕ) (p : StrictExponent) : CircleCoeff n :=
  Classical.choose (pointMinimum_attained (n:=n) (zero_lt_one.trans p.2) (1:ℂ))

theorem normalizedExtremizer_spec (n : ℕ) (p : StrictExponent) :
    coeffEval (normalizedExtremizer n p) 1=1 ∧
    coeffMoment p (normalizedExtremizer n p)=pointMinimum n p 1 ∧
    ∀ a : CircleCoeff n,coeffEval a 1=1→coeffMoment p (normalizedExtremizer n p)≤coeffMoment p a :=
  Classical.choose_spec (pointMinimum_attained (n:=n) (zero_lt_one.trans p.2) (1:ℂ))

def argmaxGraph (n : ℕ) : Set (StrictExponent × UnitCoefficients n) :=
  {q | coeffRatio (q.1:ℝ) 1 q.2.1=pointEvaluation n q.1 1}

def normalizeOnValue {n : ℕ} (a : CircleCoeff n) : CircleCoeff n :=
  (coeffEval a 1)⁻¹ • a

theorem argmaxGraph_closed (n : ℕ) : IsClosed (argmaxGraph n) := by
  have hE : Continuous (fun p : StrictExponent => pointEvaluation n p 1) :=
    (pointEvaluation_continuous n).comp (strictToPositive_continuous.prodMk continuous_const)
  have hR : Continuous (fun q : StrictExponent × UnitCoefficients n => coeffRatio (q.1:ℝ) 1 q.2.1) :=
    coeffRatio_joint_continuous.comp
      (((strictToPositive_continuous.comp continuous_fst).prodMk continuous_const).prodMk continuous_snd)
  exact isClosed_eq hR (hE.comp continuous_fst)

theorem argmax_eval_nonzero {n : ℕ} {q : StrictExponent × UnitCoefficients n}
    (hq : q∈argmaxGraph n) : coeffEval q.2.1 1≠0 := by
  intro h
  change coeffRatio q.1 1 q.2.1=pointEvaluation n q.1 1 at hq
  simp [coeffRatio,h,Real.zero_rpow (zero_lt_one.trans q.1.2).ne'] at hq
  exact (pointEvaluation_pos (zero_lt_one.trans q.1.2) 1).ne' hq.symm

theorem argmax_normalize_eq {n : ℕ} {q : StrictExponent × UnitCoefficients n}
    (hq : q∈argmaxGraph n) : normalizeOnValue q.2.1=normalizedExtremizer n q.1 := by
  have hne := argmax_eval_nonzero hq
  have hnorm : coeffEval (normalizeOnValue q.2.1) 1=1 := by
    rw [normalizeOnValue,coeffEval_smul,inv_mul_cancel₀ hne]
  have hmoment : coeffMoment q.1 (normalizeOnValue q.2.1)=pointMinimum n q.1 1 := by
    change coeffRatio q.1 1 q.2.1=pointEvaluation n q.1 1 at hq
    rw [normalizeOnValue,coeffMoment_smul,norm_inv,Real.inv_rpow (norm_nonneg _),
      pointMinimum,←hq,coeffRatio,inv_div,mul_comm]
    exact (div_eq_mul_inv _ _).symm
  exact normalized_point_minimizer_unique q.1.2 hnorm (normalizedExtremizer_spec n q.1).1 hmoment
    (normalizedExtremizer_spec n q.1).2.1

theorem normalizedExtremizer_continuous (n : ℕ) : Continuous (normalizedExtremizer n) := by
  apply continuous_iff_isClosed.mpr
  intro S hS
  let f (q : StrictExponent × UnitCoefficients n) := normalizeOnValue q.2.1
  have hF : ContinuousOn f (argmaxGraph n) := by
    have he : Continuous (fun q : StrictExponent × UnitCoefficients n => coeffEval q.2.1 1) :=
      (coeffEval_continuous n).comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_const)
    exact (he.continuousOn.inv₀ (fun q hq => argmax_eval_nonzero hq)).smul
      (continuous_subtype_val.comp continuous_snd).continuousOn
  have hclosed := hF.preimage_isClosed_of_isClosed (argmaxGraph_closed n) hS
  have he : normalizedExtremizer n ⁻¹' S=Prod.fst '' (argmaxGraph n∩f ⁻¹' S) := by
    ext p
    constructor
    · intro hp
      obtain ⟨a,ha,_⟩ := pointEvaluation_attained (n:=n) (zero_lt_one.trans p.2) (1:ℂ)
      have hG : (p,a)∈argmaxGraph n := ha.symm
      exact ⟨(p,a),⟨hG,by change normalizeOnValue a.1∈S; rw [argmax_normalize_eq hG]; exact hp⟩,rfl⟩
    · rintro ⟨⟨p',a⟩,⟨hG,hA⟩,rfl⟩
      change normalizeOnValue a.1∈S at hA
      rwa [argmax_normalize_eq hG] at hA
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hclosed

/-- The actual norm-minimizing coefficient vector at one, with no assumed choice regularity. -/
theorem circle_minimizer_continuous_unique (n : ℕ) :
    ∃ A : StrictExponent→CircleCoeff n, Continuous A ∧
      ∀ p, coeffEval (A p) 1=1 ∧ coeffMoment p (A p)=circleMinimum n p ∧
      ∀ b : CircleCoeff n,coeffEval b 1=1→coeffMoment p (A p)≤coeffMoment p b := by
  refine ⟨normalizedExtremizer n,normalizedExtremizer_continuous n,fun p => ?_⟩
  have h := normalizedExtremizer_spec n p
  unfold pointMinimum at h
  rwa [←circleEvaluation_eq_pointOne (zero_lt_one.trans p.2)] at h

end R552
