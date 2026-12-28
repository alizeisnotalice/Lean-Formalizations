module
public import R564R566.ParameterWeakCompare
public import R564R566.BoxCorollary
@[expose] public section
noncomputable section
open scoped ENNReal BigOperators InnerProductSpace
open Set Filter Topology TopologicalSpace Function MeasureTheory Finset
namespace PTZ.R564R566

structure IntegerParameterLaw where
  rho : ℝ  →  ℕ  →  IntWeights
  gamma : ℝ  →  ℕ  →  IntWeights
  terminals : ℕ  →  Finset ℤ
  rho_prob : ∀ u i, IsFiniteProb (rho u i)
  gamma_prob : ∀ u i, IsFiniteProb (gamma u i)
  nonempty_terminal : ∀ i, (terminals i).Nonempty
  absorption : Absorbs rho gamma terminals

def IntegerParameterLaw.sigma (P:IntegerParameterLaw) (u:ℝ) (r N:ℕ) (t:ℤ) : IntWeights :=
  finiteSigma (P.rho u) (P.gamma u) r N t

theorem IntegerParameterLaw.sigma_prob (P:IntegerParameterLaw) (u:ℝ) (r N:ℕ) (t:ℤ) :
    IsFiniteProb (P.sigma u r N t) := by
  unfold IntegerParameterLaw.sigma finiteSigma
  exact lawProb_mul (lawProb_mul (lawProb_prod _ _ (fun i _=>P.rho_prob u i)) (P.gamma_prob u N))
    (lawProb_dirac t)

def IntegerParameterLaw.prefix (P:IntegerParameterLaw) (u:ℝ) (r m:ℕ) : IntWeights :=
  ∏ i∈Ico r m,P.rho u i

theorem IntegerParameterLaw.prefix_prob (P:IntegerParameterLaw) (u:ℝ) (r m:ℕ) :
    IsFiniteProb (P.prefix u r m) := lawProb_prod _ _ (fun i _=>P.rho_prob u i)

theorem IntegerParameterLaw.sigma_split (P:IntegerParameterLaw) (u:ℝ) {r m N:ℕ}
    (hr:r ≤ m) (hm:m ≤ N) (t:ℤ) :
    P.sigma u r N t=P.prefix u r m*P.sigma u m N t := by
  unfold IntegerParameterLaw.sigma IntegerParameterLaw.prefix finiteSigma
  rw [←Finset.prod_Ico_consecutive _ hr hm]
  ring

def parameterMeasure : Measure ℝ := volume.restrict (Set.Ioo 0 1)

variable {G I:Type*} [AddCommGroup G] [Countable G] [Fintype I]

def CylinderCauchy (P:IntegerParameterLaw) (ν:ProbabilityMeasure (OrbitConfig G (Bool×I)))
    (a:I → G) (last:G) (u:ℝ) : Prop :=
  ∀ (d:ℤ) (m:ℕ) (ε:ℝ),0<ε → ∃ K:ℕ,∀ (N N' : ℕ), K  ≤  N → K  ≤  N' →
    ∀ t∈P.terminals N,∀ t'∈P.terminals N',
      (∫ y,‖orderCylinderAverage a last d (P.sigma u m N t) y-
          orderCylinderAverage a last d (P.sigma u m N' t') y‖^2 ∂(ν:Measure _)) < ε^2

variable {Ω:Type*} [MeasurableSpace Ω]
variable (μ:Measure Ω) [IsProbabilityMeasure μ]
variable (T : G  →  Ω  →  Ω) (f : I  →  Ω  →  ComplexDisk)
variable (hT:∀ g,MeasurePreserving (T g) μ μ) (hf:∀ i,Measurable (f i))
include hT hf

/-- The fixed upper-dual input is Cauchy for a.e. lower parameter, provided the
lower-order theorem is available on the genuine fixed invariant orbit limit. -/
theorem lowerParameter_dual (P:IntegerParameterLaw)
    (hadd:∀ h k x,T (h+k) x=T h (T k x))
    (a:I → G) (last:G) (r:ℕ)
    (hOrder:∀ ν:ProbabilityMeasure (OrbitConfig G (Bool×I)),
      (∀ g:G,MeasurePreserving (orbitShift (I:=Bool×I) g) (ν:Measure _) (ν:Measure _))  → 
      ∀ᵐ u ∂parameterMeasure,CylinderCauchy P ν a last u)
    (v:ℝ) (hv:v∈Set.Ioo (0:ℝ) 1) (R:ParameterL2 μ)
    (hR:R∈parameterDualClusters μ T f hT hf a last P.terminals
      (P.sigma v r) (P.sigma_prob v r)) :
    ∀ᵐ u ∂parameterMeasure,u<v → UniformTailCauchy P.terminals
      (fun N t=>lastAverageOp μ T f hT hf a last (P.sigma u r N t) R) := by
  obtain ⟨M,z,φ,hφ,hM,hz,hWeak⟩ := hR
  let W := fun n=>P.sigma v r (M n) (z n)
  have hW : ∀ n,IsFiniteProb (W n) := fun n=>P.sigma_prob v r _ _
  obtain ⟨ν,ψ,hψ,hν,hTests⟩ := actual_sampledOrbit_fixed_limit μ T f hT hf hadd a last W hW
  have hWeak' : WeakVectorTendsto (fun n=>lastDualLp μ T f hT hf a last
    (W (ψ n)) (hW (ψ n)) (φ (ψ n)) (hφ (ψ n))) R :=
      fun g=>(hWeak g).comp hψ.tendsto_atTop
  have huInt : ∀ᵐ u ∂parameterMeasure,u∈Set.Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  filter_upwards [hOrder ν hν,huInt] with u hu hu0 huv
  intro ε hε
  let η := ε/8
  have hη:0<η := by dsimp [η]; positivity
  obtain ⟨Kabs,hKabs⟩ := P.absorption u v hu0.1 huv hv.2 η hη
  let m := max r Kabs
  let α := P.prefix u r m
  have hα : IsFiniteProb α := P.prefix_prob u r m
  have hD : ∀ d:ℤ,∃ K:ℕ,∀ (N N' : ℕ), K  ≤  N → K  ≤  N' →∀ t∈P.terminals N,∀ t'∈P.terminals N',
      (∫ y,‖orderCylinderAverage a last d (P.sigma u m N t) y-
          orderCylinderAverage a last d (P.sigma u m N' t') y‖^2 ∂(ν:Measure _)) < η^2 :=
    fun d=>hu d m η hη
  choose K hK using hD
  let L := max m (α.coeff.support.sup K)
  refine ⟨L,?_⟩
  intro N N' hN hN' t ht t' ht'
  have hmN:m ≤ N := (le_max_left _ _).trans hN
  have hmN':m ≤ N' := (le_max_left _ _).trans hN'
  let β := P.sigma u m N t
  let β' := P.sigma u m N' t'
  have hβ := P.sigma_prob u m N t
  have hβ' := P.sigma_prob u m N' t'
  let e := fun d=>∫ y,‖orderCylinderAverage a last d β y-
       orderCylinderAverage a last d β' y‖^2 ∂(ν:Measure _)
  have hUpper : ∀ d∈α.coeff.support,e d ≤ η^2 := by
    intro d hd
    have hdK := Finset.le_sup (f:=K) hd
    exact (hK d N N' (hdK.trans ((le_max_right _ _).trans hN))
      (hdK.trans ((le_max_right _ _).trans hN')) t ht t' ht').le
  have hsum : intAverage α e  ≤  η^2 := by
    rw [←intAverage_fun_const α hα (η^2)]
    exact intAverage_fun_mono α hα e _ hUpper
  have hLimit : Tendsto (fun n=>intAverage α (fun d=>intAverage (W (ψ n)) (fun s=>
       ∫ x,pairedSquare T f a last d β β' s x ∂μ))) atTop (𝓝 (intAverage α e)) :=
    intAverage_tendsto α (fun d hd=>hTests d β β')
  have hErr : ∀ᶠ n in atTop,intAverage α (fun d=>intAverage (W (ψ n)) (fun s=>
      ∫ x,pairedSquare T f a last d β β' s x ∂μ))  ≤  (2*η)^2 := by
    have hlt : intAverage α e < (2*η)^2 := by nlinarith
    exact (hLimit.eventually (gt_mem_nhds hlt)).mono (fun _ hn=>hn.le)
  have hMn : ∀ᶠ n in atTop,max N N' < M (ψ n) :=
    (hM.comp hψ.tendsto_atTop).eventually (eventually_gt_atTop _)
  have hAbs : ∀ᶠ n in atTop,∀ h∈β.coeff.support,lawL1 (lawTranslate h (W (ψ n))-W (ψ n)) ≤ η := by
    filter_upwards [hMn] with n hn h hh
    exact (hKabs r m N (M (ψ n)) (le_max_right _ _) (le_max_left _ _) hmN
      ((le_max_left _ _).trans_lt hn) t ht (z (ψ n)) (hz _) h (Finsupp.mem_support_iff.mp hh)).le
  have hAbs' : ∀ᶠ n in atTop,∀ h∈β'.coeff.support,lawL1 (lawTranslate h (W (ψ n))-W (ψ n)) ≤ η := by
    filter_upwards [hMn] with n hn h hh
    exact (hKabs r m N' (M (ψ n)) (le_max_right _ _) (le_max_left _ _) hmN'
      ((le_max_right _ _).trans_lt hn) t' ht' (z (ψ n)) (hz _) h (Finsupp.mem_support_iff.mp hh)).le
  have H := weakDual_compare_limit μ T f hT hf hadd a last α β β' hα hβ hβ'
    (W∘ψ) (fun n=>hW (ψ n)) (φ∘ψ) (fun n=>hφ (ψ n)) R hWeak' η (2*η)
      hη.le (by positivity) hAbs hAbs' hErr
  rw [←P.sigma_split u (le_max_left r Kabs) hmN t,←P.sigma_split u (le_max_left r Kabs) hmN' t'] at H
  exact H.trans_lt (by dsimp [η]; linarith)

end PTZ.R564R566
