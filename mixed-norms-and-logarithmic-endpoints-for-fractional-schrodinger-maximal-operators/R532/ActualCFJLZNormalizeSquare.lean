module
public import R532.ActualCFJLZSlopeWindows
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal

theorem phaseSlope_bilipschitz_lower (g:ℝ→ℝ)(c:ℝ)(hc:0<c)
    (hg:ContinuousOn g (Icc (-2:ℝ) 2))(hd:DifferentiableOn ℝ g (Ioo (-2:ℝ) 2))
    (hcurv:∀x∈Ioo (-2:ℝ) 2,c≤|deriv g x|){x y:ℝ}
    (hx:x∈Icc (-2:ℝ) 2)(hy:y∈Icc (-2:ℝ) 2):
    c*|x-y|≤|g x-g y| :=by
  have H (a b:ℝ)(ha:a∈Icc (-2:ℝ) 2)(hb:b∈Icc (-2:ℝ) 2)(hab:a<b):
      c*(b-a)≤|g b-g a|:=by
    have hsub:Icc a b⊆Icc (-2:ℝ) 2:=Icc_subset_Icc ha.1 hb.2
    have hsub':Ioo a b⊆Ioo (-2:ℝ) 2:=Ioo_subset_Ioo ha.1 hb.2
    obtain ⟨u,hu,he⟩:=exists_deriv_eq_slope g hab (hg.mono hsub) (hd.mono hsub')
    have h:=hcurv u (hsub' hu)
    rw [he,abs_div,abs_of_pos (sub_pos.mpr hab)] at h
    exact (le_div_iff₀ (sub_pos.mpr hab)).mp h
  rcases lt_trichotomy x y with h|h|h
  · rw [abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr h.le),abs_sub_comm (g x) (g y)]
    exact H x y hx hy h
  · rw [h,sub_self,abs_zero,mul_zero,sub_self,abs_zero]
  · rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
    exact H y x hy hx h

def normalizeSquare (o:Plane)(s:ℝ)(z:Plane):Plane:=((z.1-o.1)/s,(z.2-o.2)/s)
def denormalizeSquare (o:Plane)(s:ℝ)(z:Plane):Plane:=(o.1+s*z.1,o.2+s*z.2)

theorem normalizeSquare_measurable (o:Plane)(s:ℝ):Measurable (normalizeSquare o s):=
  ((measurable_fst.sub measurable_const).div_const _).prodMk
    ((measurable_snd.sub measurable_const).div_const _)

theorem denormalizeSquare_measurable (o:Plane)(s:ℝ):Measurable (denormalizeSquare o s):=
  (measurable_const.add (measurable_const.mul measurable_fst)).prodMk
    (measurable_const.add (measurable_const.mul measurable_snd))

theorem normalizeSquare_inverse (o:Plane){s:ℝ}(hs:0<s)(z:Plane):
    normalizeSquare o s (denormalizeSquare o s z)=z ∧ denormalizeSquare o s (normalizeSquare o s z)=z:=by
  constructor <;> ext <;> simp [normalizeSquare,denormalizeSquare,hs.ne'] <;> field_simp [hs.ne'] <;> ring

def normalizedSquareSet (o:Plane)(s:ℝ)(B:Set Plane):Set Plane:=
  denormalizeSquare o s ⁻¹' B

def normalizedSquareMeasure (μ:Measure Plane)(o:Plane)(s:ℝ)(B:Set Plane):Measure Plane:=
  Measure.map (normalizeSquare o s) (μ.restrict B)

theorem normalizedSquareSet_measurable (o:Plane)(s:ℝ){B:Set Plane}(hB:MeasurableSet B):
    MeasurableSet (normalizedSquareSet o s B):=
  (denormalizeSquare_measurable o s) hB

theorem normalizedSquareSet_sub (o:Plane){s:ℝ}(hs:0<s){B:Set Plane}
    (hB:B⊆halfOpenSquare o s):normalizedSquareSet o s B⊆Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 :=by
  intro z hz
  have hh:=hB hz
  change (o.1+s*z.1∈Ico o.1 (o.1+s)) ∧ (o.2+s*z.2∈Ico o.2 (o.2+s)) at hh
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact nonneg_of_mul_nonneg_right (by linarith [hh.1.1]) hs
  · nlinarith only [hh.1.2,mul_pos hs (show 0<1 by norm_num)]
  · exact nonneg_of_mul_nonneg_right (by linarith [hh.2.1]) hs
  · nlinarith only [hh.2.2,mul_pos hs (show 0<1 by norm_num)]

theorem normalizedSquareMeasure_total (μ:Measure Plane)(o:Plane){s:ℝ}(hs:0<s)
    {B:Set Plane}(hB:MeasurableSet B):
    normalizedSquareMeasure μ o s B (normalizedSquareSet o s B)=μ B :=by
  unfold normalizedSquareMeasure
  rw [Measure.map_apply (normalizeSquare_measurable o s) (normalizedSquareSet_measurable o s hB)]
  have hEq:normalizeSquare o s ⁻¹' normalizedSquareSet o s B=B:=by
    ext z
    simp only [normalizedSquareSet,Set.mem_preimage,(normalizeSquare_inverse o hs z).2]
  rw [hEq,Measure.restrict_apply hB,inter_self]

/-- The exact same Euclidean ball predicate as the actual Lemma2.3
dual configuration in the other branch. -/
def physicalEuclideanBall (z:Plane)(r:ℝ):Set Plane:=
  {w|(w.1-z.1)^2+(w.2-z.2)^2<r^2}

theorem physicalEuclideanBall_measurable (z:Plane)(r:ℝ):
    MeasurableSet (physicalEuclideanBall z r):=
  measurableSet_lt (((measurable_fst.sub measurable_const).pow_const 2).add ((measurable_snd.sub measurable_const).pow_const 2)) measurable_const

theorem normalizedSquareBall_subset (o:Plane){s r l:ℝ}(hs:0<s)(hr:0<r)
    (hl:2*r*s≤l)(y:Plane):
    normalizeSquare o s ⁻¹' physicalEuclideanBall y r ⊆
      closedSquare (o.1+s*(y.1-r),o.2+s*(y.2-r)) l :=by
  intro z hz
  change (((z.1-o.1)/s-y.1)^2+((z.2-o.2)/s-y.2)^2<r^2) at hz
  have h1:|((z.1-o.1)/s-y.1)|≤r:=by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg ((z.2-o.2)/s-y.2)]
  have h2:|((z.2-o.2)/s-y.2)|≤r:=by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg ((z.1-o.1)/s-y.1)]
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  have h1l:y.1-r≤(z.1-o.1)/s:=by linarith [h1'.1]
  have h1h:(z.1-o.1)/s≤y.1+r:=by linarith [h1'.2]
  have h2l:y.2-r≤(z.2-o.2)/s:=by linarith [h2'.1]
  have h2h:(z.2-o.2)/s≤y.2+r:=by linarith [h2'.2]
  rw [le_div_iff₀ hs] at h1l h2l
  rw [div_le_iff₀ hs] at h1h h2h
  change (o.1+s*(y.1-r)≤z.1 ∧ z.1≤o.1+s*(y.1-r)+l) ∧
    (o.2+s*(y.2-r)≤z.2 ∧ z.2≤o.2+s*(y.2-r)+l)
  exact ⟨⟨by linarith only [h1l,mul_comm s (y.1-r)],by nlinarith only [h1h,hl]⟩,
    ⟨by linarith only [h2l,mul_comm s (y.2-r)],by nlinarith only [h2h,hl]⟩⟩

end R532.CFJLZSelection
