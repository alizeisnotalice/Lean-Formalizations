module
public import R564R566.ConvergenceCondition
public import R564R566.ConvergenceEnumerate
public import R564R566.RectangularCesaro
@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators ENNReal Topology Classical
namespace PTZ.R564R566

universe convU
variable {F:ℕ → ℕ} (G:ConvergenceGeometry.{convU} F)

theorem geomEntry_image (i t:ℕ) (ht:t < (geomPlan G).m i) :
    ((range ((geomPlan G).b i)).image (geomEntry G i t))=geomGroup G i t := by
  ext n
  constructor
  · intro hn
    obtain ⟨s,hs,rfl⟩:=mem_image.mp hn
    exact geomEntry_mem G i t s ht (mem_range.mp hs)
  · intro hn
    let E:Fin ((geomPlan G).b i) ≃o (geomGroup G i t) := (geomGroup G i t).orderIsoOfFin (geomGroup_card G i t ht)
    let s := E.symm ⟨n,hn⟩
    refine mem_image.mpr ⟨s.val,mem_range.mpr s.isLt,?_⟩
    unfold geomEntry
    rw [dif_pos ht,dif_pos s.isLt]
    change (E s).val=n
    simp [s]

theorem geomGroup_sum {E:Type*} [AddCommMonoid E] (i t:ℕ) (ht:t < (geomPlan G).m i) (H:ℤ → E) :
    ∑s∈range ((geomPlan G).b i),H (geomEntry G i t s:ℤ)=
      ∑v∈(geomSample G i).B,H (sampledTime (geomPositions G) i (t+1:ℕ) v) := by
  have hI : Set.InjOn (geomEntry G i t) (↑(range ((geomPlan G).b i)):Set ℕ) := by
    intro s hs s' hs' he
    rcases lt_trichotomy s s' with h|h|h
    · exact False.elim ((geomEntry_strict G i t s s' ht h (mem_range.mp hs')).ne he)
    · exact h
    · exact False.elim ((geomEntry_strict G i t s' s ht h (mem_range.mp hs)).ne he.symm)
  have hI' : Set.InjOn (fun a=>(sampledTime (geomPositions G) i (t+1:ℕ) a).toNat)
      (↑(geomSample G i).B:Set (stageSample.{convU} i)) := by
    apply card_image_iff.mp
    exact geomGroup_card G i t ht
  calc
    _=∑n∈geomGroup G i t,H (n:ℤ) := by
      rw [←geomEntry_image G i t ht,sum_image hI]
    _=∑v∈(geomSample G i).B,H ((sampledTime (geomPositions G) i (t+1:ℕ) v).toNat:ℤ) := by
      unfold geomGroup
      rw [sum_image hI']
    _=_ := by
      apply sum_congr rfl
      intro v hv
      rw [Int.toNat_of_nonneg]
      exact (geom_sample_positive G i (t+1) 0 (by omega) ht v hv (by omega)).le

theorem uniformSetWeight_smul {I E:Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (B:Finset I) (F:I → E) :
    ∑x,uniformSetWeight B x • F x=(B.card:ℝ)⁻¹ • ∑x∈B,F x := by
  unfold uniformSetWeight
  simp_rw [one_div,ite_smul,zero_smul]
  rw [←sum_filter,smul_sum]
  have he : (univ.filter fun x:I=>x∈B)=B := by ext x;simp
  rw [he]

theorem geomRemainder_tendsto :
    Tendsto (fun N:ℕ=>((geomPlan G).b ((geomPlan G).stage N):ℝ)/(N:ℝ)) atTop (𝓝 0) := by
  let R:=geomPlan G
  have ht : Tendsto (fun N:ℕ=> (1/2:ℝ)^(R.stage N+1)) atTop (𝓝 0) := by
    have h₁ := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)
    have h₂ : Tendsto (fun N:ℕ=>R.stage N+1) atTop atTop :=
      tendsto_atTop.2 (fun b=>by filter_upwards [R.stage_eventually b] with N h;omega)
    exact h₁.comp h₂
  apply squeeze_zero' _ _ ht
  · exact Eventually.of_forall (fun N=>by positivity)
  · filter_upwards [R.stage_eventually 1] with N hN
    have hM : convergenceM.{convU} (R.stage N) ≤ N := by
      have hR:=R.stage_le N
      have hlen : R.len (R.stage N-1) ≤ R.start (R.stage N) := by
        have hh : R.stage N-1+1=R.stage N := by omega
        calc
          R.len (R.stage N-1) ≤ R.start (R.stage N-1+1) := by rw [R.start_succ];omega
          _ = R.start (R.stage N) := congrArg R.start hh
      have hm : convergenceM.{convU} (R.stage N) ≤ R.len (R.stage N-1) := by
        change convergenceM.{convU} (R.stage N) ≤ convergenceM.{convU} (R.stage N-1+1)*(geomSample G (R.stage N-1)).B.card
        rw [show R.stage N-1+1=R.stage N by omega]
        exact Nat.le_mul_of_pos_right _ (geomSample G (R.stage N-1)).nonempty.card_pos
      exact hm.trans (hlen.trans hR)
    have hp : 0 < (convergenceM.{convU} (R.stage N):ℝ) := by exact_mod_cast convergenceM_pos.{convU} (R.stage N)
    exact (div_le_div_of_nonneg_left (by positivity) hp (by exact_mod_cast hM)).trans (geomSample G (R.stage N)).ratio

variable {Ω:Type convU} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
variable (V:ProbabilityAction ℤ Ω μ) {k:ℕ} (f:Fin k → Ω → ComplexDisk) (hf:∀j,Measurable (f j))
variable (a:Fin k → ℤ)

theorem geomGroup_mean (i t:ℕ) (ht:t < (geomPlan G).m i) :
    (geomPlan G).groupMean (fun j q s=>boundedPowerVector μ V f hf a (geomEntry G j q s)) i t=
      selectedAverageLp μ V f hf a (geomPositions G) i (t+1:ℕ) := by
  unfold RectPlan.groupMean selectedAverageLp weightedPowerVector
  rw [uniformSetWeight_smul]
  congr 1
  exact geomGroup_sum G i t ht (boundedPowerVector μ V f hf a)

theorem exists_span_eventually :
    ∃ d:ℤ,∃ K:ℕ,∀ i≥K,∀j:Option (Fin k),d ≤ withZeroPosition a j ∧ withZeroPosition a j ≤ d+(i+3:ℕ) := by
  let B:=∑j:Fin k,(a j).natAbs
  refine ⟨-(B:ℤ),2*B,?_⟩
  intro i hi j
  cases j with
  | none=>simp [withZeroPosition];omega
  | some j=>
    have h : (a j).natAbs ≤ B := single_le_sum (f:=fun j:Fin k=>(a j).natAbs) (fun _ _=>Nat.zero_le _) (mem_univ j)
    have H : -(B:ℤ) ≤ a j ∧ a j ≤ (B:ℤ) := by omega
    change _ ≤ a j ∧ a j ≤ _
    omega

theorem geomGroup_limit :
    ∃ L:ParameterL2 μ,∀ ε>0,∃ K:ℕ,∀ i≥K,∀ t < (geomPlan G).m i,
      ‖(geomPlan G).groupMean (fun j q s=>boundedPowerVector μ V f hf a (geomEntry G j q s)) i t-L‖ ≤ ε := by
  obtain ⟨L,hL⟩:=uniformTailCauchy_limit (fun N=>Icc (1:ℤ) (convergenceM.{convU} (N+1):ℤ))
    (fun N=>⟨1,mem_Icc.mpr ⟨le_rfl,by exact_mod_cast convergenceM_pos.{convU} (N+1)⟩⟩) _
    (unconditioned_stage_uniform μ V f hf a (geomPositions G))
  obtain ⟨d,K₀,hK₀⟩:=exists_span_eventually a
  have hSmall : Tendsto (fun i:ℕ=>(1/2:ℝ)^(i+1)+(1/2:ℝ)^(i+3)) atTop (𝓝 0) := by
    have h:=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
    have ht (c:ℕ) : Tendsto (fun i:ℕ=>i+c) atTop atTop :=
      tendsto_atTop.2 (fun b=>by filter_upwards [eventually_ge_atTop b] with i hi;omega)
    have h1 := h.comp (ht 1)
    have h2 := h.comp (ht 3)
    simpa using h1.add h2
  refine ⟨L,?_⟩
  intro ε hε
  obtain ⟨K,hK⟩:=hL (ε/2) (by positivity)
  obtain ⟨K₁,hK₁⟩:=eventually_atTop.mp (hSmall.eventually (gt_mem_nhds (show (0:ℝ)<ε/2 by positivity)))
  refine ⟨max K₀ (max K K₁),?_⟩
  intro i hi t ht
  rw [geomGroup_mean G μ V f hf a i t ht]
  have h1:=selectedAverage_error μ V f hf a (geomPositions G) i (t+1:ℕ) d (hK₀ i (by omega))
  have htM : ((t+1:ℕ):ℤ)∈Icc (1:ℤ) (convergenceM.{convU} (i+1):ℤ) := by
    exact mem_Icc.mpr ⟨by omega,by exact_mod_cast ht⟩
  have h2:=hK i (by omega) _ htM
  exact (norm_sub_le_norm_sub_add_norm_sub _ (stageAverage μ V f hf a (geomPositions G) i (t+1:ℕ) false) _).trans (by linarith [hK₁ i (by omega)])

theorem geomCesaroLp_converges :
    ∃ L:ParameterL2 μ,
      Tendsto (fun N:ℕ=>(N:ℝ)⁻¹ • ∑n∈range N,boundedPowerVector μ V f hf a (geomSequence G n:ℤ)) atTop (𝓝 L) := by
  obtain ⟨L,hL⟩:=geomGroup_limit G μ V f hf a
  refine ⟨L,?_⟩
  exact (geomPlan G).cesaro_converges (fun j q s=>boundedPowerVector μ V f hf a (geomEntry G j q s)) L 1
    zero_le_one (fun j q s _ _=>boundedPowerVector_norm μ V f hf a _) hL (geomRemainder_tendsto G)

end PTZ.R564R566
