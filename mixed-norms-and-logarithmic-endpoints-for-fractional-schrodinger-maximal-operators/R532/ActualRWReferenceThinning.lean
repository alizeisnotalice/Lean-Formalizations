module
public import R532.ActualRWMultiProductEntropy
public import R532.ActualCFJLZClosedSquare
public import Mathlib.MeasureTheory.Measure.Count

@[expose] public section
namespace R532.OS29
open Set Finset Filter MeasureTheory Metric
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option maxHeartbeats 5000000

def rwRefRealPoint (d:ℝ) (p:GridPoint):ℝ × ℝ:=(gridX d p,gridY d p)

theorem rwRefRealPoint_injective {d:ℝ} (hd:0 < d):Function.Injective (rwRefRealPoint d):=by
  intro p q h
  have h1:=congrArg Prod.fst h
  have h2:=congrArg Prod.snd h
  change d*(p.1:ℝ)=d*(q.1:ℝ) at h1
  change d*(p.2:ℝ)=d*(q.2:ℝ) at h2
  exact Prod.ext (by exact_mod_cast (mul_left_cancel₀ hd.ne' h1)) (by exact_mod_cast (mul_left_cancel₀ hd.ne' h2))

theorem rwRefRealPoint_box {n:ℕ}{p:GridPoint} (hp:inBox n p):
    rwRefRealPoint (delta n) p∈Set.Icc (0:ℝ) 1 ×ˢ Set.Icc 0 1:=by
  have h:=box_coordinates hp
  exact ⟨⟨h.1,h.2.1.le⟩,⟨h.2.2.1,h.2.2.2.le⟩⟩

def rwRefRealFloor (d:ℝ) (z:ℝ × ℝ):GridPoint:=(⌊z.1/d⌋,⌊z.2/d⌋)

theorem rwRefRealFloor_diff {d:ℝ} (hd:0 < d) (z:ℝ × ℝ):
    0 ≤ z.1-gridX d (rwRefRealFloor d z) ∧ z.1-gridX d (rwRefRealFloor d z)<d ∧ 
    0 ≤ z.2-gridY d (rwRefRealFloor d z) ∧ z.2-gridY d (rwRefRealFloor d z)<d:=by
  have H (x:ℝ):0 ≤ x-d*((⌊x/d⌋:ℤ):ℝ) ∧ x-d*((⌊x/d⌋:ℤ):ℝ)<d:=by
    have H1:= (le_div_iff₀ hd).1 (Int.floor_le (x/d))
    have H2:= (div_lt_iff₀ hd).1 (Int.lt_floor_add_one (x/d))
    exact ⟨by nlinarith,by nlinarith⟩
  exact ⟨(H z.1).1,(H z.1).2,(H z.2).1,(H z.2).2⟩

theorem rwRefRealBall_gridDist {d r:ℝ} (hd:0 < d) (hr:d ≤ r){z:ℝ × ℝ}{p:GridPoint}
    (h:rwRefRealPoint d p∈R532.cfjlzEuclideanBall z r):
    gridDist d (rwRefRealFloor d z) p ≤ 2*r:=by
  have hrp:0 < r:=hd.trans_le hr
  have hDiff:=rwRefRealFloor_diff hd z
  change (gridX d p-z.1)^2+(gridY d p-z.2)^2 < r^2 at h
  have hX:|gridX d p-z.1|<r:=by
    rw [abs_lt]
    exact ⟨by nlinarith [sq_nonneg (gridY d p-z.2)],by nlinarith [sq_nonneg (gridY d p-z.2)]⟩
  have hY:|gridY d p-z.2|<r:=by
    rw [abs_lt]
    exact ⟨by nlinarith [sq_nonneg (gridX d p-z.1)],by nlinarith [sq_nonneg (gridX d p-z.1)]⟩
  unfold gridDist
  apply max_le
  · have H:=abs_sub_le (gridX d (rwRefRealFloor d z)) z.1 (gridX d p)
    rw [abs_sub_comm (gridX d (rwRefRealFloor d z)) z.1,abs_of_nonneg hDiff.1,abs_sub_comm z.1] at H
    exact H.trans (by linarith [hDiff.2.1])
  · have H:=abs_sub_le (gridY d (rwRefRealFloor d z)) z.2 (gridY d p)
    rw [abs_sub_comm (gridY d (rwRefRealFloor d z)) z.2,abs_of_nonneg hDiff.2.2.1,abs_sub_comm z.2] at H
    exact H.trans (by linarith [hDiff.2.2.2])

/-- Actual finite reference selection at the point dimension, using
the previously verified physical measure rounding theorem on the
uniform counting measure restricted to the original grid points.
No assumed Frostman refinement. -/
theorem rw_actual_reference_thinning {n:ℕ}{t A:ℝ}
    (ht:0 < t) (ht2:t < 2) (hA:1 ≤ A) (P:Finset GridPoint) (hP:P.Nonempty)
    (hBox:∀p∈P,inBox n p) (hNC:pointNC (delta n) t A P):
    ∃Q⊆P,Q.Nonempty ∧ 
      (delta n)^(-t)/(360*A) ≤ (Q.card:ℝ) ∧ (Q.card:ℝ) ≤ 35*(delta n)^(-t) ∧ 
      pointNC (delta n) t (113400*A) Q:=by
  let d:=delta n
  have hd:=delta_pos n
  have hd1:=delta_le_one n
  let f:=rwRefRealPoint d
  let S:=P.image f
  have hf:=rwRefRealPoint_injective hd
  have hS:S.card=P.card:=Finset.card_image_of_injective _ hf
  have hBoxS:(↑S:Set (ℝ × ℝ))⊆Set.Icc (0:ℝ) 1 ×ˢ Set.Icc 0 1:=by
    intro z hz
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
    exact rwRefRealPoint_box (hBox p hp)
  let μ:Measure (ℝ × ℝ):=Measure.count.restrict (S:Set (ℝ × ℝ))
  have hμ:μ.real (S:Set (ℝ × ℝ))=P.card:=by
    unfold μ Measure.real
    rw [Measure.restrict_apply S.measurableSet,Set.inter_self,Measure.count_apply_finset,hS,ENNReal.toReal_natCast]
  have hPp:0<(P.card:ℝ):=by exact_mod_cast hP.card_pos
  have hFrost:∀z:ℝ × ℝ,∀r:ℝ,d ≤ r → r ≤ 1 → μ (R532.cfjlzEuclideanBall z r) ≤ ENNReal.ofReal ((4*A*P.card)*r^t):=by
    intro z r hr hr1
    let V:=S.filter (fun w=>w∈R532.cfjlzEuclideanBall z r)
    have hVeq:(V:Set (ℝ × ℝ))=R532.cfjlzEuclideanBall z r∩(S:Set (ℝ × ℝ)):=by
      ext w;simp [V,and_comm]
    have hVsub:V⊆(P.filter (fun p=>gridDist d (rwRefRealFloor d z) p ≤ 2*r)).image f:=by
      intro w hw
      obtain ⟨hwS,hwB⟩:=Finset.mem_filter.mp hw
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hwS
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,rwRefRealBall_gridDist hd hr hwB⟩,rfl⟩
    have hC:(V.card:ℝ) ≤ (P.filter (fun p=>gridDist d (rwRefRealFloor d z) p ≤ 2*r)).card:=by
      exact_mod_cast (Finset.card_le_card hVsub).trans Finset.card_image_le
    have h:=hNC (rwRefRealFloor d z) (2*r) (by linarith)
    have h2:(2:ℝ)^t ≤ 4:=(Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ht2.le).trans_eq (by norm_num [Real.rpow_two])
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ((hd.trans_le hr).le)] at h
    have hr0:0 ≤ r^t:=Real.rpow_nonneg (hd.trans_le hr).le _
    have hV:(V.card:ℝ) ≤ (4*A*P.card)*r^t:=by
      exact hC.trans (h.trans ((by gcongr : A*(2^t*r^t)*P.card ≤ A*(4*r^t)*P.card).trans_eq (by ring)))
    unfold μ
    rw [Measure.restrict_apply (R532.cfjlzEuclideanBall_measurable _ _),←hVeq,Measure.count_apply_finset,←ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hV
  obtain ⟨W,hW,hWmass,hSep,hWG⟩:=R532.cfjlzMeasure_closed_separated_points S.measurableSet hBoxS hd hd1
    (show 0 < 4*A*(P.card:ℝ) by positivity) ht ht2 hFrost
  let Q:=P.filter (fun p=>f p∈W)
  have hQsub:Q⊆P:=Finset.filter_subset _ _
  have hQImg:Q.image f=W:=by
    ext z
    constructor
    · rintro hz;obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz;exact (Finset.mem_filter.mp hp).2
    · intro hz;obtain ⟨p,hp,he⟩:=Finset.mem_image.mp (hW hz)
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,he.symm ▸ hz⟩,he⟩
  have hQCard:Q.card=W.card:=by rw [←hQImg,Finset.card_image_of_injective _ hf]
  have hQmass:d^(-t)/(360*A) ≤ (Q.card:ℝ):=by
    rw [hμ,←hQCard] at hWmass
    have he:(P.card:ℝ)/(90*(4*A*P.card)*d^t)=d^(-t)/(360*A):=by
      dsimp only [d]
      rw [Real.rpow_neg hd.le]
      field_simp [hPp.ne',(Real.rpow_pos_of_pos hd t).ne',show A≠0 by linarith] <;> ring
    rwa [he] at hWmass
  have hQp:Q.Nonempty:=Finset.card_pos.mp (by
    have h:0<(Q.card:ℝ):=(by positivity : 0 < d^(-t)/(360*A)).trans_le hQmass
    exact_mod_cast h)
  have hWcard:(W.card:ℝ) ≤ 35*d^(-t):=by
    have hAll:W.filter (fun w=>w∈R532.cfjlzEuclideanBall (1/2,1/2) 1)=W:=by
      apply Finset.filter_true_of_mem
      intro w hw
      exact R532.cfjlzClosedSquare_ball (hBoxS (hW hw))
    have H:=hWG (1/2,1/2) 1 hd1 le_rfl
    rw [hAll,Real.div_rpow zero_le_one hd.le,Real.one_rpow,one_div,←Real.rpow_neg hd.le] at H
    exact H
  refine ⟨Q,hQsub,hQp,hQmass,by rw [hQCard];exact hWcard,?_⟩
  intro q r hr
  let V:=Q.filter (fun p=>gridDist d q p ≤ r)
  have hrp:0 < r:=hd.trans_le hr
  have h3:(3:ℝ)^t ≤ 9:=(Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) ht2.le).trans_eq (by norm_num [Real.rpow_two])
  have hCount:(V.card:ℝ) ≤ 315*(r/d)^t:=by
    by_cases hSmall:3*r ≤ 1
    · have hSub:V.image f⊆W.filter (fun w=>w∈R532.cfjlzEuclideanBall (f q) (3*r)):=by
        intro w hw
        obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hw
        obtain ⟨hpQ,hpd⟩:=Finset.mem_filter.mp hp
        have hx:|gridX d q-gridX d p| ≤ r:=(le_max_left _ _).trans hpd
        have hy:|gridY d q-gridY d p| ≤ r:=(le_max_right _ _).trans hpd
        have hx2:(gridX d p-gridX d q)^2 ≤ r^2:=by rw [←sq_abs,abs_sub_comm];exact pow_le_pow_left₀ (abs_nonneg _) hx 2
        have hy2:(gridY d p-gridY d q)^2 ≤ r^2:=by rw [←sq_abs,abs_sub_comm];exact pow_le_pow_left₀ (abs_nonneg _) hy 2
        refine Finset.mem_filter.mpr ⟨by rw [←hQImg];exact Finset.mem_image_of_mem _ hpQ,?_⟩
        change (gridX d p-gridX d q)^2+(gridY d p-gridY d q)^2<(3*r)^2
        nlinarith
      have hC:(V.card:ℝ) ≤ (W.filter (fun w=>w∈R532.cfjlzEuclideanBall (f q) (3*r))).card:=by
        exact_mod_cast (Finset.card_image_of_injective V hf).symm.le.trans (Finset.card_le_card hSub)
      have H:=hWG (f q) (3*r) (by linarith) hSmall
      rw [show 3*r/d=3*(r/d) by ring,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (div_nonneg hrp.le hd.le)] at H
      exact hC.trans (H.trans ((by gcongr : 35*(3^t*(r/d)^t) ≤ 35*(9*(r/d)^t)).trans_eq (by ring)))
    · have hR:1 ≤ 3*r:=le_of_not_ge hSmall
      have hP: d^(-t) ≤ (3*r/d)^t:=by
        rw [show d^(-t)=(1/d)^t by rw [Real.div_rpow zero_le_one hd.le,Real.one_rpow,one_div,Real.rpow_neg hd.le]]
        exact Real.rpow_le_rpow (by positivity) (by gcongr) ht.le
      rw [show 3*r/d=3*(r/d) by ring,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (div_nonneg hrp.le hd.le)] at hP
      exact (by exact_mod_cast Finset.card_filter_le Q _ : (V.card:ℝ) ≤ Q.card).trans
        (by rw [hQCard];exact hWcard.trans ((mul_le_mul_of_nonneg_left hP (by norm_num)).trans ((by gcongr : 35*(3^t*(r/d)^t) ≤ 35*(9*(r/d)^t)).trans_eq (by ring))))
  have hLow:d^(-t) ≤ 360*A*Q.card:=by
    have H: d^(-t) ≤ (Q.card:ℝ)*(360*A):=(div_le_iff₀ (by positivity : 0 < 360*A)).1 hQmass
    rwa [mul_comm] at H
  rw [Real.div_rpow hrp.le hd.le,div_eq_mul_inv,←Real.rpow_neg hd.le] at hCount
  change (V.card:ℝ) ≤ 113400*A*r^t*Q.card
  calc
    _ ≤ 315*r^t*d^(-t):=by convert hCount using 1 <;> dsimp[d] <;> ring
    _ ≤ (315*r^t)*(360*A*Q.card):=mul_le_mul_of_nonneg_left hLow (by positivity)
    _ = _:=by ring

end
end R532.OS29
