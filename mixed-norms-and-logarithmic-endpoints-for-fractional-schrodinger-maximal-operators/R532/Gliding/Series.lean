module
public import R532.Gliding.Stage
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform Finset
open scoped Classical Topology ENNReal NNReal FourierTransform SchwartzMap BigOperators ContDiff
noncomputable section
set_option maxHeartbeats 3000000

variable (P:GlideInputs)(α:ℝ)(c:ℝ≥0∞)(h:glideInputHypothesis P α c)

def glideL2Term (n:ℕ):GlideL2:=(glideSequence P α c h n).f.toLp 2

theorem glideL2Term_norm (n:ℕ):‖glideL2Term P α c h n‖ ≤ glideStep n:=by
  have H:=(glideSequence_spec P α c h n).2.2.1
  rw [glidePrefix_len] at H
  exact H

theorem glideWeightedTerm_norm {j n:ℕ}(hjn:j ≤ n):
    ‖glideWeighted P j (glideSequence P α c h n).f‖ ≤ glideStep n:=by
  have H:=(glideSequence_spec P α c h n).2.2.2.1
  rw [glidePrefix_len] at H
  exact H j hjn

theorem glideL2Term_past_norm {i j:ℕ}(hij:i<j):
    (((glideSequence P α c h i).times.card:ℝ)+1)*‖glideL2Term P α c h j‖ ≤ glideStep j:=by
  have H:=(glideSequence_spec P α c h j).2.2.2.2.1
  rw [glidePrefix_len] at H
  exact H _ (glideSequence_in_prefix P α c h hij)

theorem glideStep_summable:Summable glideStep:=summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem glideL2Term_norm_summable:Summable (fun n=>‖glideL2Term P α c h n‖):=
  Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (glideL2Term_norm P α c h) glideStep_summable

theorem glideL2Term_summable:Summable (glideL2Term P α c h):=
  (glideL2Term_norm_summable P α c h).of_norm

theorem glideWeighted_norm_summable (j:ℕ):
    Summable (fun n=>‖glideWeighted P j (glideSequence P α c h n).f‖):=by
  apply (summable_nat_add_iff j).mp
  exact Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
    (fun n=>glideWeightedTerm_norm P α c h (by omega :j ≤ n+j))
    ((summable_nat_add_iff j).mpr glideStep_summable)

theorem glideWeighted_summable (j:ℕ):
    Summable (fun n=>glideWeighted P j (glideSequence P α c h n).f):=
  (glideWeighted_norm_summable P α c h j).of_norm

def glideTotal:GlideL2:=∑'n,glideL2Term P α c h n

def glideWeightedTotal (j:ℕ):GlideWeightedSpace P j:=∑'n,glideWeighted P j (glideSequence P α c h n).f

theorem glideWeighted_graph (P:GlideInputs)(j:ℕ)(f:GlideSchwartz):
    TemperedDistribution.fourierMultiplierCLM ℂ (P.symbol j) (f.toLp 2:TemperedDistribution ℝ ℂ)=
      (glideWeighted P j f:TemperedDistribution ℝ ℂ):=by
  rw [glideWeighted,ContinuousLinearMap.comp_apply,SchwartzMap.toLpCLM_apply,
    Lp.toTemperedDistribution_toLp_eq,Lp.toTemperedDistribution_toLp_eq]
  exact TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq (P.smooth j) f

/-- Actual distributional graph relation in every prescribed Lp
space, not merely a sequence of independent scalar norms. -/
theorem glideWeightedTotal_graph (j:ℕ):
    TemperedDistribution.fourierMultiplierCLM ℂ (P.symbol j)
        ((glideTotal P α c h:GlideL2):TemperedDistribution ℝ ℂ)=
      ((glideWeightedTotal P α c h j:GlideWeightedSpace P j):TemperedDistribution ℝ ℂ):=by
  let G:=TemperedDistribution.fourierMultiplierCLM ℂ (P.symbol j) ∘L
    Lp.toTemperedDistributionCLM ℂ volume 2
  let A:=Lp.toTemperedDistributionCLM ℂ (volume:Measure ℝ) (P.p j)
  change G (∑'n,glideL2Term P α c h n)=A (∑'n,glideWeighted P j (glideSequence P α c h n).f)
  rw [G.map_tsum (glideL2Term_summable P α c h),A.map_tsum (glideWeighted_summable P α c h j)]
  apply tsum_congr
  intro n
  simp only [G,A,ContinuousLinearMap.comp_apply,Lp.toTemperedDistributionCLM_apply,glideL2Term]
  exact glideWeighted_graph P j _

theorem glideTotal_real:∀ᵐ x∂volume,(glideTotal P α c h x).im=0:=by
  let I:GlideL2  →L[ℝ] Lp ℝ 2 (volume:Measure ℝ):=Complex.imCLM.compLpL 2 volume
  have hZero:∀n,I (glideL2Term P α c h n)=0:=by
    intro n
    apply Lp.ext
    filter_upwards [Complex.imCLM.coeFn_compLp (glideL2Term P α c h n),
      (glideSequence P α c h n).f.coeFn_toLp (p:=2) (by norm_num) volume,
      Lp.coeFn_zero ℝ 2 (volume:Measure ℝ)] with x h1 h2 h3
    change Complex.imCLM.compLp (glideL2Term P α c h n) x=_
    rw [h1,h3]
    change (glideL2Term P α c h n x).im=0
    change ((glideSequence P α c h n).f.toLp 2 volume x).im=0
    rw [h2]
    exact (glideSequence_spec P α c h n).1 x
  have H:I (glideTotal P α c h)=0:=by
    unfold glideTotal
    rw [I.map_tsum (glideL2Term_summable P α c h)]
    simp [hZero]
  filter_upwards [Complex.imCLM.coeFn_compLp (glideTotal P α c h),Lp.coeFn_zero ℝ 2 (volume:Measure ℝ)] with x h1 h2
  have h3:=congrArg (fun f:Lp ℝ 2 (volume:Measure ℝ)=>f x) H
  change Complex.imCLM.compLp (glideTotal P α c h) x=_ at h3
  rw [h1,h2] at h3
  exact h3

def glideTail (n:ℕ):GlideL2:=∑'j:ℕ,glideL2Term P α c h (j+n+1)
def glideOld (n:ℕ):GlideL2:=∑j ∈ Finset.range n,glideL2Term P α c h j

theorem glideTotal_split (n:ℕ):
    glideTotal P α c h=glideOld P α c h n+glideL2Term P α c h n+glideTail P α c h n:=by
  have H:=(glideL2Term_summable P α c h).sum_add_tsum_nat_add (n+1)
  rw [Finset.sum_range_succ] at H
  simp only [glideTotal,glideOld,glideTail,Nat.add_assoc]
  exact H.symm

theorem glideTail_norm (n:ℕ):
    (((glideSequence P α c h n).times.card:ℝ)+1)*‖glideTail P α c h n‖ ≤ glideStep n:=by
  let D:=((glideSequence P α c h n).times.card:ℝ)+1
  have hD:0<D:=by unfold D;positivity
  have hS:Summable (fun j:ℕ=>‖glideL2Term P α c h (j+n+1)‖):=by
    simpa only [Nat.add_assoc] using (summable_nat_add_iff (n+1)).mpr (glideL2Term_norm_summable P α c h)
  have hBounds:∀j:ℕ,‖glideL2Term P α c h (j+n+1)‖ ≤ glideStep (j+n+1)/D:=by
    intro j
    exact (le_div_iff₀ hD).mpr (by
      simpa only [D,mul_comm] using glideL2Term_past_norm P α c h (by omega :n<j+n+1))
  have hSum:∑'j:ℕ,glideStep (j+n+1)/D=glideStep n/D:=by
    have hEq:∀j,glideStep (j+n+1)/D=(1/2)^j*((1/2)*glideStep n/D):=by
      intro j
      unfold glideStep
      rw [pow_add,pow_succ]
      ring
    simp_rw [hEq,tsum_mul_right,tsum_geometric_of_lt_one (by norm_num :0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)]
    ring
  have hMa:Summable (fun j:ℕ=>glideStep (j+n+1)/D):=by
    apply Summable.div_const
    simpa only [Nat.add_assoc] using (summable_nat_add_iff (n+1)).mpr glideStep_summable
  have hNorm:‖glideTail P α c h n‖ ≤ glideStep n/D:=
    (norm_tsum_le_tsum_norm hS).trans (by rw [←hSum];exact hS.tsum_le_tsum hBounds hMa)
  exact (mul_le_mul_of_nonneg_left hNorm hD.le).trans_eq (by field_simp [hD.ne'])

end
end R532
