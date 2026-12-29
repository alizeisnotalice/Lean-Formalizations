module
public import R532.ActualCFJLZMultiplierBounds
public import R532.ActualCFJLZSupDyadicBridge
public import Mathlib.Analysis.Complex.Norm

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology Interval

def actualPhaseEvolution (φ:ℝ → ℝ)(h:ℝ → ℂ)(m:ℝ → ℂ)(z:Plane):ℂ:=
  ∫ξ,m ξ*physicalPhaseDensity φ h z ξ

/-- Exact physical tests of (2.4), not abstract energy surrogates. -/
structure ActualBroadTest (K b:ℝ)(C:ℕ → ℝ)(m:ℝ → ℂ)(r:ℝ):Prop where
  smooth:ContDiff ℝ (↑(⊤:ℕ∞)) m
  support:∃a:ℝ,Function.support m⊆Icc a (a+r)
  scaleLower:K⁻¹ ≤ r
  scaleUpper:r ≤ K^(-b)
  derivativeSup:∀j x,‖iteratedDeriv j m x‖ ≤ C j*K^j
  derivativeL1:∀j,Integrable (iteratedDeriv (j+1) m)∧
    (∫x,‖iteratedDeriv (j+1) m x‖) ≤ C j*K^j

def actualBroadSet (φ:ℝ → ℝ)(h:ℝ → ℂ)(Q:Set Plane)(K b γ:ℝ)(C:ℕ → ℝ):Set Plane:=
  {z ∈ Q|∀m r,ActualBroadTest K b C m r → 
    ‖actualPhaseEvolution φ h m z‖ ≤ r^γ*‖actualPhaseEvolution φ h (fun _=>1) z‖}

theorem treePartitionMultiplier_support_six (T:BetaFrequencyTree)(I:FrequencyNode)(hI:T.validNode I):
    Function.support (treePartitionMultiplier T I)⊆
      Icc (T.center I.1 I.2-3/T.scale I.1) (T.center I.1 I.2+3/T.scale I.1):=by
  intro x hx
  have hH:=T.H_pos
  have hS:=T.scale_pos I.1
  have hInv:1/T.H ≤ 1/T.scale I.1:=one_div_le_one_div_of_le hS (T.scale_le_H _)
  constructor
  · by_contra! hh
    apply hx
    apply treePartitionMultiplier_zero T I hI
    left
    unfold BetaFrequencyTree.center BetaFrequencyTree.left at *
    linarith only [hh,hInv,show (4*(I.2:ℝ)+2)/T.scale I.1=4*(I.2:ℝ)/T.scale I.1+2/T.scale I.1 by ring,
      show (3:ℝ)/T.scale I.1=2/T.scale I.1+1/T.scale I.1 by ring]
  · by_contra! hh
    apply hx
    apply treePartitionMultiplier_zero T I hI
    right
    unfold BetaFrequencyTree.center BetaFrequencyTree.right at *
    linarith only [hh,show (4*(I.2:ℝ)+2)/T.scale I.1+3/T.scale I.1=4*((I.2:ℝ)+1)/T.scale I.1+1/T.scale I.1 by ring,
      show 0 ≤ 1/T.scale I.1 by positivity]

theorem complex_cast_iterated_deriv (f:ℝ → ℝ)(hf:ContDiff ℝ (↑(⊤:ℕ∞)) f)(j:ℕ):
    iteratedDeriv j (fun x=>(f x:ℂ))=fun x=>Complex.ofReal (iteratedDeriv j f x):=by
  induction j with
  | zero=>rfl
  | succ j ih=>
    rw [iteratedDeriv_succ,iteratedDeriv_succ,ih]
    funext x
    have hd:DifferentiableAt ℝ (iteratedDeriv j f) x:=(hf.differentiable_iteratedDeriv j (by simp)) x
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).deriv

/-- Every actual recorded tree interval is a physical parent test with
uniform derivative constants, provided its explicit length lies in range. -/
theorem exists_treePartition_parent_tests:
    ∃C:ℕ → ℝ,(∀j,0<C j)∧
      ∀(T:BetaFrequencyTree)(I:FrequencyNode)(hI:T.validNode I)(K b:ℝ)
        (hK:0<K)(hHK:T.H ≤ K)(hlo:K⁻¹ ≤ 6/T.scale I.1)(hhi:6/T.scale I.1 ≤ K^(-b)),
      ActualBroadTest K b C (fun x=>(treePartitionMultiplier T I x:ℂ)) (6/T.scale I.1):=by
  choose C hC hDer using treePartitionMultiplier_uniform_derivatives
  refine ⟨C,hC,?_⟩
  intro T I hI K b hK hHK hlo hhi
  have hSmooth:=treePartitionMultiplier_smooth T I hI
  have hm:ContDiff ℝ (↑(⊤:ℕ∞)) (fun x=>(treePartitionMultiplier T I x:ℂ)):=
    Complex.ofRealCLM.contDiff.comp hSmooth
  refine ⟨hm,?_,hlo,hhi,?_,?_⟩
  · refine ⟨T.center I.1 I.2-3/T.scale I.1,?_⟩
    intro x hx
    have H:x ∈ Function.support (treePartitionMultiplier T I):=by
      intro he
      apply hx
      simp [he]
    have H':=treePartitionMultiplier_support_six T I hI H
    convert H' using 1 <;> ring
  · intro j x
    rw [complex_cast_iterated_deriv _ hSmooth,Complex.norm_real]
    exact ((hDer j T I hI).1 x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ T.H_pos.le hHK _) (hC j).le)
  · intro j
    rw [complex_cast_iterated_deriv _ hSmooth]
    refine ⟨Complex.ofRealCLM.integrable_comp (hDer j T I hI).2.1,?_⟩
    simp_rw [Complex.norm_real]
    exact (hDer j T I hI).2.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ T.H_pos.le hHK _) (hC j).le)

end R532.CFJLZSelection
