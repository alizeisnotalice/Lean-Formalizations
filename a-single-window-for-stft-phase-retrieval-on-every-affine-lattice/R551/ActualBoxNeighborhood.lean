module
public import R551.ActualRationalBox
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Data.Nat.Pairing
@[expose] public section
noncomputable section
namespace R551
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

theorem box_in_small_neighborhood {d : ℕ} (A : BoxOp d) (U : Set (BoxOp d))
    (hU : IsOpen U) (hA : A∈U) {ε : ℝ} (hε : 0<ε) :
    ∃ J : RationalBox d, A∈interior J.carrier ∧ J.carrier⊆U ∧ J.delta<ε := by
  classical
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU A hA
  let C : ℝ := 2*‖(boxCoord d).symm.toContinuousLinearMap‖*(Fintype.card (BoxIndex d):ℝ)
  have hC : 0≤C := by dsimp [C]; positivity
  let a : ℝ := min r ε/(4*(C+1))
  have ha : 0<a := by dsimp [a]; positivity
  have hCa : C*a<min r ε/2 := by
    dsimp [a]
    apply (lt_div_iff₀ (by norm_num : (0:ℝ)<2)).2
    have hd : 0<4*(C+1) := by positivity
    field_simp
    have hmin : 0<min r ε := lt_min hr hε
    nlinarith
  obtain ⟨h,hh1,hh2⟩ := exists_rat_btwn (show a/2<a by linarith)
  have hhp : 0<h := by exact_mod_cast (show 0<(h:ℝ) by linarith)
  have hq (i : BoxIndex d) : ∃ q : ℚ, |boxCoord d A i-(q:ℝ)|<a/2 := by
    obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn (show boxCoord d A i-a/2<boxCoord d A i+a/2 by linarith)
    exact ⟨q,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  choose q hq using hq
  let J : RationalBox d := ⟨q,fun _=>h,fun _=>hhp⟩
  have hJ : A∈interior J.carrier := J.mem_interior fun i=>(hq i).trans hh1
  have hd : J.delta≤C*a := by
    unfold RationalBox.delta
    change 2*‖(boxCoord d).symm.toContinuousLinearMap‖*(∑ _ : BoxIndex d,(h:ℝ))≤_
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have h := mul_le_mul_of_nonneg_left hh2.le (show 0≤(Fintype.card (BoxIndex d):ℝ) by positivity)
    dsimp [C]
    nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num : (0:ℝ)≤2)
      (ContinuousLinearMap.opNorm_nonneg (boxCoord d).symm.toContinuousLinearMap))]
  have hsmall : J.delta<min r ε/2 := hd.trans_lt hCa
  refine ⟨J,hJ,?_,by linarith [min_le_right r ε]⟩
  intro B hB
  apply hball
  rw [Metric.mem_ball]
  have hdAB := J.dist_le hB (interior_subset hJ)
  linarith [min_le_left r ε]

local instance : Fact ((2:ℝ≥0∞)≠⊤) := ⟨by norm_num⟩

theorem box_schwartz_dense_sequence (d : ℕ) :
    ∃ u : ℕ→SchwartzMap (Space d) ℂ, DenseRange (fun j=> (u j).toLp 2 volume) := by
  have h : DenseRange (SchwartzMap.toLpCLM ℝ ℂ (2:ℝ≥0∞) (volume : Measure (Space d))) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  obtain ⟨s,hs⟩ := TopologicalSpace.exists_dense_seq (ComplexL2 d)
  have hnear (i n : ℕ) : ∃ u : SchwartzMap (Space d) ℂ,
      dist (s i) (u.toLp 2 volume)<1/((n:ℝ)+1) :=
    Metric.denseRange_iff.mp h (s i) _ (by positivity)
  choose u hu using hnear
  refine ⟨fun j=>u (Nat.unpair j).1 (Nat.unpair j).2,Metric.denseRange_iff.mpr ?_⟩
  intro f ε hε
  obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp hs f (ε/2) (by positivity)
  obtain ⟨n,hn⟩ := exists_nat_gt (2/ε)
  refine ⟨Nat.pair i n,?_⟩
  simp only [Nat.unpair_pair,Prod.fst,Prod.snd]
  have ht := dist_triangle f (s i) ((u i n).toLp 2 volume)
  have hh := hu i n
  have hsmall : 1/((n:ℝ)+1)<ε/2 := by
    apply (div_lt_iff₀ (by positivity : 0<(n:ℝ)+1)).2
    have hh' := (div_lt_iff₀ hε).1 hn
    nlinarith
  linarith

end R551
