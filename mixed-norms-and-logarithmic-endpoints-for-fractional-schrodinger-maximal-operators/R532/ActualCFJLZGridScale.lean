module
public import R532.ActualCFJLZMeasureGrid

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def cfjlzGridSide (k:ℕ):ℝ:=1/2^k

theorem cfjlzGridSide_pos (k:ℕ):0<cfjlzGridSide k:=by unfold cfjlzGridSide;positivity
theorem cfjlzGridSide_succ (k:ℕ):cfjlzGridSide (k+1)=cfjlzGridSide k/2:=by
  unfold cfjlzGridSide;rw [pow_succ];ring
theorem cfjlzGridSide_zero:cfjlzGridSide 0=1:=by norm_num [cfjlzGridSide]
theorem cfjlzGridSide_le_one (k:ℕ):cfjlzGridSide k≤1:=by
  induction k with
  | zero=>rw [cfjlzGridSide_zero]
  | succ k ih=>rw [cfjlzGridSide_succ];linarith
theorem cfjlzGridSide_tendsto:Tendsto cfjlzGridSide atTop (𝓝 0):=by
  have h:Tendsto (fun k:ℕ=>(1/2:ℝ)^k) atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  apply h.congr
  exact fun k=>by simp [cfjlzGridSide,div_pow]
  
theorem cfjlzGridSide_exists {δ:ℝ}(hδ:0<δ)(hδ1:δ≤1):
    ∃K:ℕ,δ≤cfjlzGridSide K∧cfjlzGridSide K<2*δ:=by
  have H:∃K:ℕ,cfjlzGridSide K<2*δ:=
    (cfjlzGridSide_tendsto.eventually (gt_mem_nhds (by positivity : (0:ℝ)<2*δ))).exists
  refine ⟨Nat.find H,?_,Nat.find_spec H⟩
  cases hK:Nat.find H with
  | zero=>rw [cfjlzGridSide_zero];exact hδ1
  | succ k=>
    have hn:¬cfjlzGridSide k<2*δ:=Nat.find_min H (by rw [hK];omega)
    rw [cfjlzGridSide_succ]
    linarith

/-- The actual ordinary Euclidean ball in the plane, written in product
coordinates (the topology/Borel structure is the same as that of ℝ×ℝ).
The default product metric is max, and is not substituted for physical
Euclidean growth. -/
def cfjlzEuclideanBall (z:ℝ×ℝ)(r:ℝ):Set (ℝ×ℝ):=
  {w| (w.1-z.1)^2+(w.2-z.2)^2 < r^2}

def cfjlzGridCenter (k i:ℕ):ℝ×ℝ:=
  (((cfjlzGridX k i:ℝ)+1/2)/2^k,((cfjlzGridY k i:ℝ)+1/2)/2^k)

theorem cfjlzEuclideanBall_measurable (z:ℝ×ℝ)(r:ℝ):
    MeasurableSet (cfjlzEuclideanBall z r):=by
  apply measurableSet_lt _ measurable_const
  fun_prop

theorem cfjlzGridCell_euclideanBall (k i:ℕ):
    cfjlzGridCell k i⊆cfjlzEuclideanBall (cfjlzGridCenter k i) (cfjlzGridSide k):=by
  intro z hz
  obtain ⟨hX,hY⟩:=hz
  have hD:0<(2:ℝ)^k:=by positivity
  let r:=cfjlzGridSide k
  have hr:0<r:=cfjlzGridSide_pos k
  have H {u:ℕ}{x:ℝ}(hx:x∈Ico ((u:ℝ)/2^k) ((u+1:ℝ)/2^k)):
      |x-((u:ℝ)+1/2)/2^k|≤r/2:=by
    apply abs_le.mpr
    have ha:=hx.1
    have hb:=hx.2
    have hEq:((u:ℝ)+1/2)/2^k=(u:ℝ)/2^k+r/2:=by unfold r cfjlzGridSide;ring
    have hEq':((u+1:ℝ))/2^k=(u:ℝ)/2^k+r:=by unfold r cfjlzGridSide;ring
    rw [hEq'] at hb
    rw [hEq]
    exact ⟨by linarith,by linarith⟩
  have hx:=H hX;have hy:=H hY
  change (z.1-(cfjlzGridCenter k i).1)^2+(z.2-(cfjlzGridCenter k i).2)^2<r^2
  change |z.1-(cfjlzGridCenter k i).1|≤r/2 at hx
  change |z.2-(cfjlzGridCenter k i).2|≤r/2 at hy
  have Hx:=mul_le_mul hx hx (abs_nonneg _) (by positivity : 0≤r/2)
  have Hy:=mul_le_mul hy hy (abs_nonneg _) (by positivity : 0≤r/2)
  rw [←sq, sq_abs,←sq] at Hx Hy
  nlinarith only [Hx,Hy,sq_pos_of_pos hr]

theorem cfjlzGridCell_measure_growth {μ:Measure (ℝ×ℝ)}[IsFiniteMeasure μ]
    {C d δ:ℝ}(hC:0<C)(hd:0<d)
    (hFrost:∀z:ℝ×ℝ,∀r:ℝ,δ ≤ r → r ≤ 1→μ.real (cfjlzEuclideanBall z r)≤C*r^d)
    {k:ℕ}(hk:δ≤cfjlzGridSide k)(i:ℕ):
    μ.real (cfjlzGridCell k i)≤C*(cfjlzGridSide k)^d:=by
  exact (measureReal_mono (cfjlzGridCell_euclideanBall k i) (measure_ne_top _ _)).trans
    (hFrost _ _ hk (cfjlzGridSide_le_one k))

theorem cfjlzGrid_max_to_euclidean {z w:ℝ×ℝ}{δ:ℝ}(hδ:0≤δ)(h:δ≤dist z w):
    δ^2≤(z.1-w.1)^2+(z.2-w.2)^2:=by
  rw [Prod.dist_eq,le_max_iff,Real.dist_eq,Real.dist_eq] at h
  rcases h with h|h
  · have H:=mul_le_mul h h hδ (abs_nonneg _)
    rw [←sq,←sq,sq_abs] at H
    exact H.trans (le_add_of_nonneg_right (sq_nonneg _))
  · have H:=mul_le_mul h h hδ (abs_nonneg _)
    rw [←sq,←sq,sq_abs] at H
    exact H.trans (le_add_of_nonneg_left (sq_nonneg _))

theorem cfjlzMeasureGrid_frostman {μ:Measure (ℝ×ℝ)}[IsFiniteMeasure μ]
    {P:Set (ℝ×ℝ)}(hP:MeasurableSet P)(hPsub:P⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    {δ C d:ℝ}(hδ:0<δ)(hδ1:δ≤1)(hC:0<C)(hd:0<d)(hd2:d<2)
    (hFrost:∀z:ℝ×ℝ,∀r:ℝ,δ ≤ r → r ≤ 1→μ.real (cfjlzEuclideanBall z r)≤C*r^d):
    ∃K:ℕ,δ≤cfjlzGridSide K∧cfjlzGridSide K<2*δ∧
      ∃S:Finset ℕ,∃z:ℕ→ℝ×ℝ,
      (∀i∈S,i<4^K∧z i∈P∩cfjlzGridCell K i)∧
      μ.real P/(10*C*δ^d)≤9*(S.card:ℝ)∧
      (∀i∈S,∀j∈S,i≠j→δ^2≤((z i).1-(z j).1)^2+((z i).2-(z j).2)^2)∧
      ∀k l p:ℕ,k+l=K→p<4^k→δ≤cfjlzGridSide k→
        ((S.filter (fun i=>i/4^l=p)).card:ℝ)<1+(cfjlzGridSide k/δ)^d/10:=by
  obtain ⟨K,hK,hK'⟩:=cfjlzGridSide_exists hδ hδ1
  let A:=10*C*δ^d
  have hA:0<A:=by unfold A;positivity
  have hMass:∀i<4^K,μ.real (P∩cfjlzGridCell K i)<A:=by
    intro i hi
    have hM:μ.real (P∩cfjlzGridCell K i)≤C*(cfjlzGridSide K)^d:=
      (measureReal_mono Set.inter_subset_right (measure_ne_top _ _)).trans
        (cfjlzGridCell_measure_growth hC hd hFrost hK i)
    have hPow:(cfjlzGridSide K)^d≤(2*δ)^d:=
      Real.rpow_le_rpow (cfjlzGridSide_pos K).le hK'.le hd.le
    have hTwo:(2:ℝ)^d≤4:=by
      calc
        _≤(2:ℝ)^(2:ℝ):=Real.rpow_le_rpow_of_exponent_le (by norm_num) hd2.le
        _=4:=by norm_num
    rw [Real.mul_rpow (by norm_num) hδ.le] at hPow
    have H:=mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg hδ.le d)
    unfold A
    nlinarith only [hM,mul_le_mul_of_nonneg_left (hPow.trans H) hC.le,
      mul_pos hC (Real.rpow_pos_of_pos hδ d)]
  obtain ⟨S,z,hz,hCard,hSep,hAnc⟩:=cfjlzMeasureGrid_actual hP hPsub hA hMass
  refine ⟨K,hK,hK',S,z,hz,hCard,?_,?_⟩
  · intro i hi j hj hij
    apply cfjlzGrid_max_to_euclidean hδ.le
    exact hK.trans ((show cfjlzGridSide K≤2/(2:ℝ)^K by unfold cfjlzGridSide;apply div_le_div_of_nonneg_right <;> norm_num).trans (hSep i hi j hj hij))
  · intro k l p hkl hp hk
    apply (hAnc k l p hkl hp).trans_le
    have hM:μ.real (P∩cfjlzGridCell k p)≤C*(cfjlzGridSide k)^d:=
      (measureReal_mono Set.inter_subset_right (measure_ne_top _ _)).trans
        (cfjlzGridCell_measure_growth hC hd hFrost hk p)
    apply add_le_add le_rfl
    have hEq:(C*(cfjlzGridSide k)^d)/A=(cfjlzGridSide k/δ)^d/10:=by
      unfold A
      rw [Real.div_rpow (cfjlzGridSide_pos k).le hδ.le]
      field_simp [hC.ne',(Real.rpow_pos_of_pos hδ d).ne'] <;> ring
    exact (div_le_div_of_nonneg_right hM hA.le).trans_eq hEq

end
end R532
