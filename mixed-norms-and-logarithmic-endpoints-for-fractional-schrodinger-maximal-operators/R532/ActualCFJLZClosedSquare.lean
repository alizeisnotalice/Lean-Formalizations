module
public import R532.ActualCFJLZSeparated

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def cfjlzShrink (z:ℝ×ℝ):ℝ×ℝ:=(z.1/2,z.2/2)
def cfjlzExpand (z:ℝ×ℝ):ℝ×ℝ:=(2*z.1,2*z.2)

theorem cfjlzShrink_continuous:Continuous cfjlzShrink:=
  (continuous_fst.div_const _).prodMk (continuous_snd.div_const _)
theorem cfjlzExpand_continuous:Continuous cfjlzExpand:=
  (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
theorem cfjlzExpand_shrink (z:ℝ×ℝ):cfjlzExpand (cfjlzShrink z)=z:=by
  ext <;> simp [cfjlzExpand,cfjlzShrink] <;> ring
theorem cfjlzShrink_expand (z:ℝ×ℝ):cfjlzShrink (cfjlzExpand z)=z:=by
  ext <;> simp [cfjlzExpand,cfjlzShrink] <;> ring
theorem cfjlzExpand_injective:Function.Injective cfjlzExpand:=fun z w h=>by
  have H:=congrArg cfjlzShrink h;simpa only [cfjlzShrink_expand] using H

theorem cfjlzShrink_preimage_ball (q:ℝ×ℝ)(r:ℝ):
    cfjlzShrink ⁻¹' cfjlzEuclideanBall q r=cfjlzEuclideanBall (cfjlzExpand q) (2*r):=by
  ext z
  change (z.1/2-q.1)^2+(z.2/2-q.2)^2<r^2 ↔
    (z.1-2*q.1)^2+(z.2-2*q.2)^2<(2*r)^2
  constructor <;> intro h <;> nlinarith only [h]

theorem cfjlzClosedSquare_ball:
    Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ⊆ cfjlzEuclideanBall (1/2,1/2) 1:=by
  rintro z ⟨h₁,h₂⟩
  have a:|z.1-1/2|≤1/2:=abs_le.mpr ⟨by linarith [h₁.1],by linarith [h₁.2]⟩
  have b:|z.2-1/2|≤1/2:=abs_le.mpr ⟨by linarith [h₂.1],by linarith [h₂.2]⟩
  have A:=mul_le_mul a a (abs_nonneg _) (by norm_num : (0:ℝ)≤1/2)
  have B:=mul_le_mul b b (abs_nonneg _) (by norm_num : (0:ℝ)≤1/2)
  rw [←sq,←sq,sq_abs] at A B
  change (z.1-1/2)^2+(z.2-1/2)^2<(1:ℝ)^2
  nlinarith only [A,B]

/-- Exact closed unit-square version. The actual finite measure is
obtained by restriction and a physical affine coordinate change; no
mass on the boundary is discarded, even for atomic measures. -/
theorem cfjlzMeasure_closed_separated_points {μ:Measure (ℝ×ℝ)}
    {P:Set (ℝ×ℝ)}(hP:MeasurableSet P)(hPsub:P⊆Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
    {δ C d:ℝ}(hδ:0<δ)(hδ1:δ≤1)(hC:0<C)(hd:0<d)(hd2:d<2)
    (hFrost:∀z:ℝ×ℝ,∀r:ℝ,δ ≤ r → r ≤ 1 → μ (cfjlzEuclideanBall z r)≤ENNReal.ofReal (C*r^d)):
    ∃T:Finset (ℝ×ℝ),(↑T:Set (ℝ×ℝ))⊆P∧
      μ.real P/(90*C*δ^d)≤(T.card:ℝ)∧
      (∀z∈T,∀w∈T,z≠w→δ^2≤(z.1-w.1)^2+(z.2-w.2)^2)∧
      ∀q:ℝ×ℝ,∀r:ℝ,δ ≤ r → r ≤ 1 →
        ((T.filter (fun z=>z∈cfjlzEuclideanBall q r)).card:ℝ)≤35*(r/δ)^d:=by
  have hPb:μ P≤ENNReal.ofReal C:=
    (measure_mono (hPsub.trans cfjlzClosedSquare_ball)).trans (by simpa only [Real.one_rpow,mul_one] using hFrost (1/2,1/2) 1 hδ1 le_rfl)
  have hPf:μ P<⊤:=hPb.trans_lt ENNReal.ofReal_lt_top
  let ν:=Measure.map cfjlzShrink (μ.restrict P)
  let P':=cfjlzExpand ⁻¹' P
  have hP':MeasurableSet P':=cfjlzExpand_continuous.measurable hP
  have hPsub':P'⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1:=by
    intro z hz
    have H:=hPsub hz
    change (2*z.1∈Icc (0:ℝ) 1) ∧ (2*z.2∈Icc (0:ℝ) 1) at H
    exact ⟨⟨by linarith [H.1.1],by linarith [H.1.2]⟩,⟨by linarith [H.2.1],by linarith [H.2.2]⟩⟩
  letI : IsFiniteMeasure (μ.restrict P):=⟨by rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter];exact hPf⟩
  letI : IsFiniteMeasure ν:=Measure.isFiniteMeasure_map _ _
  have hMapP:ν P'=μ P:=by
    unfold ν
    rw [Measure.map_apply cfjlzShrink_continuous.measurable hP']
    have he:cfjlzShrink ⁻¹' P'=P:=by ext z;change cfjlzExpand (cfjlzShrink z)∈P↔z∈P;rw [cfjlzExpand_shrink]
    rw [he,Measure.restrict_apply hP,inter_self]
  have hRealP:ν.real P'=μ.real P:=congrArg ENNReal.toReal hMapP
  let δ':=δ/2
  let C':=C*2^d
  have hδ':0<δ':=by unfold δ';positivity
  have hδ1':δ'≤1:=by unfold δ';linarith
  have hC':0<C':=by unfold C';positivity
  have hFrost':∀q:ℝ×ℝ,∀r:ℝ,δ' ≤ r → r ≤ 1 → ν.real (cfjlzEuclideanBall q r)≤C'*r^d:=by
    intro q r hr hr1
    have hr0:0<r:=hδ'.trans_le hr
    have H:ν (cfjlzEuclideanBall q r)=(μ.restrict P) (cfjlzEuclideanBall (cfjlzExpand q) (2*r)):=by
      unfold ν
      rw [Measure.map_apply cfjlzShrink_continuous.measurable (cfjlzEuclideanBall_measurable _ _),cfjlzShrink_preimage_ball]
    rw [Measure.real,H]
    by_cases hh:2*r≤1
    · have hδr:δ≤2*r:=by dsimp [δ'] at hr;linarith
      have H':(μ.restrict P) (cfjlzEuclideanBall (cfjlzExpand q) (2*r))≤ENNReal.ofReal (C*(2*r)^d):=
        (Measure.restrict_le_self _).trans (hFrost _ _ hδr hh)
      have H'':=ENNReal.toReal_mono ENNReal.ofReal_ne_top H'
      rw [ENNReal.toReal_ofReal (by positivity),Real.mul_rpow (by norm_num) hr0.le] at H''
      unfold C'
      exact H''.trans_eq (by ring)
    · have H':(μ.restrict P) (cfjlzEuclideanBall (cfjlzExpand q) (2*r))≤ENNReal.ofReal C:=
        (measure_mono (Set.subset_univ _)).trans (by rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter];exact hPb)
      have H'':=ENNReal.toReal_mono ENNReal.ofReal_ne_top H'
      rw [ENNReal.toReal_ofReal hC.le] at H''
      apply H''.trans
      have hPow:1≤(2*r)^d:=Real.one_le_rpow (le_of_not_ge hh) hd.le
      rw [Real.mul_rpow (by norm_num) hr0.le] at hPow
      unfold C'
      nlinarith only [mul_le_mul_of_nonneg_left hPow hC.le]
  obtain ⟨U,hU,hMass,hSep,hBall⟩:=cfjlzMeasure_separated_points hP' hPsub' hδ' hδ1' hC' hd hd2 hFrost'
  let T:=U.image cfjlzExpand
  have hCard:T.card=U.card:=Finset.card_image_of_injective _ cfjlzExpand_injective
  refine ⟨T,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hz
    exact hU hw
  · rw [hCard,←hRealP]
    have he:90*C'*δ'^d=90*C*δ^d:=by
      unfold C' δ'
      rw [Real.div_rpow hδ.le (by norm_num)]
      have H:0<(2:ℝ)^d:=by positivity
      field_simp [H.ne'] <;> ring
    rwa [he] at hMass
  · intro z hz w hw hne
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hw
    have H:=hSep i hi j hj (fun hij=>hne (congrArg cfjlzExpand hij))
    dsimp [δ'] at H
    change δ^2≤(2*i.1-2*j.1)^2+(2*i.2-2*j.2)^2
    nlinarith only [H]
  · intro q r hr hr1
    have H:=hBall (cfjlzShrink q) (r/2) (by dsimp[δ'];linarith) (by linarith)
    have Hsub:T.filter (fun z=>z∈cfjlzEuclideanBall q r)⊆
        (U.filter (fun z=>z∈cfjlzEuclideanBall (cfjlzShrink q) (r/2))).image cfjlzExpand:=by
      intro z hz
      obtain ⟨w,hw,he⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hz).1
      have hb:=he.symm ▸ (Finset.mem_filter.mp hz).2
      have H':w∈cfjlzEuclideanBall (cfjlzShrink q) (r/2):=by
        change (2*w.1-q.1)^2+(2*w.2-q.2)^2<r^2 at hb
        change (w.1-q.1/2)^2+(w.2-q.2/2)^2<(r/2)^2
        nlinarith only [hb]
      exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨hw,H'⟩,he⟩
    have hCard':((T.filter (fun z=>z∈cfjlzEuclideanBall q r)).card:ℝ)≤
        (U.filter (fun z=>z∈cfjlzEuclideanBall (cfjlzShrink q) (r/2))).card:=by
      exact_mod_cast (Finset.card_le_card Hsub).trans Finset.card_image_le
    have hEq:(r/2)/δ'=r/δ:=by unfold δ';ring
    rw [hEq] at H
    exact hCard'.trans H

end
end R532
