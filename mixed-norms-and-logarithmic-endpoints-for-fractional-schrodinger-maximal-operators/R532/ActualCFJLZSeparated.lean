module
public import R532.ActualCFJLZBallCount

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem cfjlzGridSide_strictAnti:StrictAnti cfjlzGridSide:=by
  apply strictAnti_nat_of_succ_lt
  intro k
  rw [cfjlzGridSide_succ]
  linarith [cfjlzGridSide_pos k]

theorem cfjlzGridSide_capped_exists {δ r:ℝ}(hδ:0<δ)(hδr:δ≤r)(hr1:r≤1)
    {K:ℕ}(hK:cfjlzGridSide K<2*δ):
    ∃ k l:ℕ,k+l=K∧r≤cfjlzGridSide k∧cfjlzGridSide k<2*r:=by
  by_cases h:r≤cfjlzGridSide K
  · exact ⟨K,0,by simp,h,hK.trans_le (by linarith)⟩
  · obtain ⟨k,hk,hk'⟩:=cfjlzGridSide_exists (hδ.trans_le hδr) hr1
    have hkK:k≤K:=by
      by_contra! hgt
      exact h (hk.trans (cfjlzGridSide_strictAnti hgt).le)
    exact ⟨k,K-k,Nat.add_sub_of_le hkK,hk,hk'⟩

/-- Genuine arbitrary Euclidean ball count, not just dyadic ancestor
counts. The 25 possible ancestor squares and all fiber cards are actual. -/
theorem cfjlzGrid_ball_mass_count {K k l:ℕ}(hkl:k+l=K)
    {S:Finset ℕ}{z:ℕ→ℝ×ℝ}(hz:∀i∈S,i<4^K∧z i∈cfjlzGridCell K i)
    {q:ℝ×ℝ}{r:ℝ}(hr:0<r)(hR:r≤cfjlzGridSide k)
    {B:ℝ}(hB:0≤B)(hAnc:∀p<4^k,((S.filter (fun i=>i/4^l=p)).card:ℝ)≤B):
    ((S.filter (fun i=>z i∈cfjlzEuclideanBall q r)).card:ℝ)≤25*B:=by
  let T:=S.filter (fun i=>z i∈cfjlzEuclideanBall q r)
  let U:=T.image (fun i=>i/4^l)
  have hU:U.card≤25:=cfjlzGrid_ball_ancestor_count hkl hz hr hR
  have hSum:T.card=∑ p∈U,(T.filter (fun i=>i/4^l=p)).card:=
    Finset.card_eq_sum_card_fiberwise (fun i hi=>Finset.mem_image_of_mem _ hi)
  have hFib(p:ℕ)(hp:p∈U):((T.filter (fun i=>i/4^l=p)).card:ℝ)≤B:=by
    obtain ⟨i,hi,he⟩:=Finset.mem_image.mp hp
    have hiK: i<4^K:=(hz i (Finset.mem_filter.mp hi).1).1
    have hpK:p<4^k:=by
      rw [←he]
      apply (Nat.div_lt_iff_lt_mul (by positivity)).2
      rwa [←pow_add,hkl]
    have hSub:T.filter (fun i=>i/4^l=p)⊆S.filter (fun i=>i/4^l=p):=by
      intro i hi
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1,(Finset.mem_filter.mp hi).2⟩
    exact (by exact_mod_cast Finset.card_le_card hSub : ((T.filter (fun i=>i/4^l=p)).card:ℝ)≤
      (S.filter (fun i=>i/4^l=p)).card).trans (hAnc p hpK)
  change (T.card:ℝ)≤25*B
  rw [hSum,Nat.cast_sum]
  calc
    _≤∑ p∈U,B:=Finset.sum_le_sum hFib
    _=(U.card:ℝ)*B:=by simp
    _≤25*B:=mul_le_mul_of_nonneg_right (by exact_mod_cast hU) hB

/-- Full discrete Katz–Tao point-set precursor of the CFJLZ two-ends lemma.
Every chosen point is in the original measured set; distances and balls
use the actual ordinary Euclidean formula on the plane. -/
theorem cfjlzMeasure_separated_points {μ:Measure (ℝ×ℝ)}[IsFiniteMeasure μ]
    {P:Set (ℝ×ℝ)}(hP:MeasurableSet P)(hPsub:P⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    {δ C d:ℝ}(hδ:0<δ)(hδ1:δ≤1)(hC:0<C)(hd:0<d)(hd2:d<2)
    (hFrost:∀z:ℝ×ℝ,∀r:ℝ,δ ≤ r → r ≤ 1 → μ.real (cfjlzEuclideanBall z r)≤C*r^d):
    ∃T:Finset (ℝ×ℝ),(↑T:Set (ℝ×ℝ))⊆P∧
      μ.real P/(90*C*δ^d)≤(T.card:ℝ)∧
      (∀z∈T,∀w∈T,z≠w→δ^2≤(z.1-w.1)^2+(z.2-w.2)^2)∧
      ∀q:ℝ×ℝ,∀r:ℝ,δ ≤ r → r ≤ 1 →
        ((T.filter (fun z=>z∈cfjlzEuclideanBall q r)).card:ℝ)≤35*(r/δ)^d:=by
  obtain ⟨K,hK,hK',S,z,hz,hMass,hSep,hAnc⟩:=cfjlzMeasureGrid_frostman hP hPsub hδ hδ1 hC hd hd2 hFrost
  let T:=S.image z
  have hInj:InjOn z S:=by
    intro i hi j hj he
    by_contra! hn
    have H:=hSep i hi j hj hn
    rw [he,sub_self,sub_self] at H
    nlinarith only [H,sq_pos_of_pos hδ]
  have hCard:T.card=S.card:=Finset.card_image_of_injOn hInj
  refine ⟨T,?_,?_,?_,?_⟩
  · intro w hw
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hw
    exact (hz i hi).2.1
  · rw [hCard]
    have hD:0<10*C*δ^d:=by positivity
    have hD':0<90*C*δ^d:=by positivity
    apply (div_le_iff₀ hD').2
    have H:μ.real P≤(9*(S.card:ℝ))*(10*C*δ^d):=(div_le_iff₀ hD).mp hMass
    convert H using 1 <;> ring
  · intro w hw v hv hne
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hw
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hv
    exact hSep i hi j hj (fun hij=>hne (congrArg z hij))
  · intro q r hrδ hr1
    obtain ⟨k,l,hkl,hR,hR'⟩:=cfjlzGridSide_capped_exists hδ hrδ hr1 hK'
    let V:ℝ:=(cfjlzGridSide k/δ)^d
    have hV:0≤V:=Real.rpow_nonneg (div_nonneg (cfjlzGridSide_pos k).le hδ.le) d
    have hBound:=cfjlzGrid_ball_mass_count hkl (q:=q)
      (fun i hi=>⟨(hz i hi).1,(hz i hi).2.2⟩) (hδ.trans_le hrδ) hR
      (show 0≤1+V/10 by positivity) (fun p hp=>(hAnc k l p hkl hp (hrδ.trans hR)).le)
    have hSub:T.filter (fun w=>w∈cfjlzEuclideanBall q r)⊆
        (S.filter (fun i=>z i∈cfjlzEuclideanBall q r)).image z:=by
      intro w hw
      obtain ⟨i,hi,he⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hw).1
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,he ▸ (Finset.mem_filter.mp hw).2⟩,he⟩
    have hCount:((T.filter (fun w=>w∈cfjlzEuclideanBall q r)).card:ℝ)≤
        (S.filter (fun i=>z i∈cfjlzEuclideanBall q r)).card:=by
      exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_image_le
    have hPow:V≤4*(r/δ)^d:=by
      unfold V
      have hD:0≤r/δ:=div_nonneg (hδ.trans_le hrδ).le hδ.le
      have hE:(2:ℝ)^d≤4:=by calc
        _≤(2:ℝ)^(2:ℝ):=Real.rpow_le_rpow_of_exponent_le (by norm_num) hd2.le
        _=4:=by norm_num
      calc
        _≤((2*r)/δ)^d:=Real.rpow_le_rpow (div_nonneg (cfjlzGridSide_pos k).le hδ.le) (div_le_div_of_nonneg_right hR'.le hδ.le) hd.le
        _=(2:ℝ)^d*(r/δ)^d:=by rw [show 2*r/δ=2*(r/δ) by ring,Real.mul_rpow (by norm_num) hD]
        _≤_:=mul_le_mul_of_nonneg_right hE (Real.rpow_nonneg hD _)
    have hPone:1≤(r/δ)^d:=Real.one_le_rpow ((le_div_iff₀ hδ).2 (by simpa using hrδ)) hd.le
    exact hCount.trans (hBound.trans (by linarith only [hPow,hPone]))

end
end R532
