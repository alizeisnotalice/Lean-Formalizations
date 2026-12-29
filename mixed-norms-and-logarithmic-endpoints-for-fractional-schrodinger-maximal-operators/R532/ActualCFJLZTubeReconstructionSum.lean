module
public import R532.ActualCFJLZTubeReconstruction

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem cfjlzTube_grouped_evolution (T:BetaFrequencyTree)(h:ℝ→ℂ)(W:ℝ)(i:ℕ)(l:ℤ)
    (φ:ℝ→ℝ)(hφ:Measurable φ)(m:ℝ→ℂ)(hm:Continuous m)(z:Plane):
    actualPhaseEvolution φ (cfjlzTubeFrequency T h W i l) m z=
      ∑j∈cfjlzTubeGroup T.H W l,cfjlzTubeCoeff T h i j*
        actualPhaseEvolution φ (cfjlzSingleModeFrequency T.H (T.freq i) j) m z:=by
  let J:=cfjlzTubeGroup T.H W l
  let c:=cfjlzTubeCoeff T h i
  let f:=fun j ξ=>m ξ*physicalPhaseDensity φ (cfjlzSingleModeFrequency T.H (T.freq i) j) z ξ
  have H:∀j,Integrable (fun ξ=>c j*f j ξ):=by
    intro j
    have hm' : Continuous (fun ξ=>m ξ*cfjlzSingleModeFrequency T.H (T.freq i) j ξ):=by
      apply hm.mul
      unfold cfjlzSingleModeFrequency cfjlzFourierMode
      have hS:Continuous (fun ξ:ℝ=>T.H*(ξ-T.freq i)):=by fun_prop
      have hC:Continuous (fun ξ:ℝ=>Real.pi*(j:ℝ)*(T.H*(ξ-T.freq i))/2):=by fun_prop
      exact (cfjlzTubeCutoff_smooth.continuous.comp hS).mul (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp hC)).neg))
    have hS:HasCompactSupport (fun ξ=>m ξ*cfjlzSingleModeFrequency T.H (T.freq i) j ξ):=by
      apply HasCompactSupport.of_support_subset_isCompact (K:=Icc (T.freq i-2/T.H) (T.freq i+2/T.H)) isCompact_Icc
      intro ξ hx
      have hq:cfjlzTubeCutoff (T.H*(ξ-T.freq i))≠0:=fun H=>hx (by simp [cfjlzSingleModeFrequency,H])
      have hh:=cfjlzTubeCutoff_support hq
      have hlo:(-2:ℝ)/T.H≤ξ-T.freq i:=(div_le_iff₀ T.H_pos).mpr (by linarith only [hh.1])
      have hhi:ξ-T.freq i≤2/T.H:=(le_div_iff₀ T.H_pos).mpr (by linarith only [hh.2])
      exact ⟨by linarith only [hlo,show -(2:ℝ)/T.H=-(2/T.H) by ring],by linarith⟩
    have hi:Integrable (fun ξ=>m ξ*cfjlzSingleModeFrequency T.H (T.freq i) j ξ):=hm'.integrable_of_hasCompactSupport hS
    have hMeas:Measurable (fun ξ:ℝ=>Complex.exp (Complex.I*((z.1*ξ+z.2*φ ξ:ℝ):ℂ))):=by fun_prop
    have hI:Integrable (fun ξ=>Complex.exp (Complex.I*((z.1*ξ+z.2*φ ξ:ℝ):ℂ))*
        (m ξ*cfjlzSingleModeFrequency T.H (T.freq i) j ξ)):=
      Integrable.bdd_mul hi hMeas.aestronglyMeasurable (c:=1) (ae_of_all _ (fun ξ=>by rw [Complex.norm_exp];simp [Complex.mul_re]))
    have he: (fun ξ=>c j*f j ξ)=fun ξ=>c j*(Complex.exp (Complex.I*((z.1*ξ+z.2*φ ξ:ℝ):ℂ))*
        (m ξ*cfjlzSingleModeFrequency T.H (T.freq i) j ξ))/(2*(Real.pi:ℂ)):=by
      funext ξ
      unfold f physicalPhaseDensity
      ring
    rw [he]
    exact (hI.const_mul _).div_const _
  have he:∀ξ,m ξ*physicalPhaseDensity φ (cfjlzTubeFrequency T h W i l) z ξ=∑j∈J,c j*f j ξ:=by
    intro ξ
    unfold cfjlzTubeFrequency physicalPhaseDensity f cfjlzSingleModeFrequency
    dsimp only [physicalPhaseDensity]
    rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    unfold c
    ring
  unfold actualPhaseEvolution
  simp_rw [he,integral_finsetSum _ (fun j _=>H j),integral_const_mul]
  rfl

/-- The actual grouped wave packets reconstruct the physical oscillatory
integral for every smooth test multiplier, not just in a formal series. -/
theorem cfjlzTube_reconstruction (T:BetaFrequencyTree)(h:ℝ→ℂ)(hh:Measurable h)
    (hLp:MemLp h 2 volume)(W:ℝ)(hW:0<W)(i:ℕ)(φ:ℝ→ℝ)(hφ:Measurable φ)
    (m:ℝ→ℂ)(hm:Continuous m)(z:Plane):
    HasSum (fun l:ℤ=>actualPhaseEvolution φ (cfjlzTubeFrequency T h W i l) m z)
      (actualPhaseEvolution φ (fun ξ=>(cfjlzPartition (T.H*(ξ-T.freq i)):ℂ)*h ξ) m z):=by
  have H:=cfjlzFourierSeries_pairing (cfjlzTubeProfile T h i) (cfjlzTubePairTest φ m T.H (T.freq i) z)
    ((cfjlzTubeProfile_memLp T h hh hLp i).mono_measure Measure.restrict_le_self)
    (cfjlzTubePairTest_memLp φ hφ m hm T.H_pos (T.freq i) z)
  have HH:HasSum (fun j:ℤ=>cfjlzTubeCoeff T h i j*actualPhaseEvolution φ (cfjlzSingleModeFrequency T.H (T.freq i) j) m z)
    (actualPhaseEvolution φ (fun ξ=>(cfjlzPartition (T.H*(ξ-T.freq i)):ℂ)*h ξ) m z):=by
    simp_rw [cfjlzTubeCoeff,cfjlzSingleMode_evolution φ m T.H_pos,←cfjlzTubePair_target T h φ m i z]
    exact H
  have HG:=cfjlzTubeGroup_hasSum T.H_pos hW _ _ HH
  simp_rw [cfjlzTube_grouped_evolution T h W i _ φ hφ m hm z]
  exact HG

end R532.CFJLZSelection
