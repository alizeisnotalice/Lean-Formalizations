module

public import Mathlib
public import R450

/-! # Real phase-map constants and countable atomic matrix balancing

Independent comparison statements for Hexagon 2612.08445v1. The scalar
field has the actual real/complex Hilbert norm; matrix norm is the
induced Euclidean operator norm. All countable sums use genuine Hilbert
strong convergence. The Gaussian is a literal independent product
with unit scalar second moment. -/

@[expose] public section
namespace PalomarR450
open Matrix Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace Finset
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology Kronecker NNReal ENNReal InnerProductSpace Cardinal
noncomputable section
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false

variable {𝕜 : Type*} [RCLike 𝕜]
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {k : ι → ℕ}
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
variable {ks : ℕ → ℕ} {l : ℕ}

abbrev matCLM (A : Matrix m n 𝕜) :
    EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 m :=
  (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A

def rtrace (A : Matrix n n 𝕜) : ℝ := RCLike.re A.trace

def msqrt (A : Matrix n n 𝕜) : Matrix n n 𝕜 := CFC.sqrt A

def traceNorm (B : Matrix m n 𝕜) : ℝ := rtrace (msqrt (Bᴴ * B))

def Density (D : Matrix n n 𝕜) : Prop := D.PosSemidef ∧ D.trace = 1

def phaseNorm (T:ι→Matrix m n 𝕜):ℝ≥0∞ :=
  ⨆ z:{z:ι→𝕜//∀i,‖z i‖=1}, ENNReal.ofReal ‖∑ i,z.1 i • T i‖

def cbNorm (T:ι→Matrix m n 𝕜):ℝ≥0∞ :=
  ⨆ l:{l:ℕ//0<l}, ⨆ W:{W:ι→Matrix (Fin l.1) (Fin l.1) 𝕜//∀i,‖W i‖≤1},
    ENNReal.ofReal ‖∑i,W.1 i ⊗ₖ T i‖

abbrev Internal (𝕜:Type*) {ι:Type*} (k:ι→ℕ) :=
  ∀ i,Matrix (Fin (k i)) (Fin (k i)) 𝕜

def leftSum (U:∀i,Matrix n (Fin (k i)) 𝕜) (A:Internal 𝕜 k):Matrix n n 𝕜 :=
  ∑ i,U i*A i*(U i)ᴴ

def costA (U:∀i,Matrix n (Fin (k i)) 𝕜) (A:Internal 𝕜 k):ℝ := ‖leftSum U A‖

def densityMass (T:ι→Matrix m n 𝕜) (ρ:Matrix n n 𝕜) (σ:Matrix m m 𝕜):ℝ :=
  ∑ i,traceNorm (msqrt σ*T i*msqrt ρ)

def literalBalance (U:∀i,Matrix n (Fin (k i)) 𝕜)(V:∀i,Matrix m (Fin (k i)) 𝕜):ℝ:=
  sInf {c|∃A:Internal 𝕜 k,(∀i,(A i).PosDef) ∧ c=√(costA U A*costA V (fun i=>(A i)⁻¹))}

def gaussianScale (𝕜:Type*)[RCLike 𝕜]:ℝ:=(Real.sqrt (Module.finrank ℝ 𝕜:ℝ))⁻¹

def scalarGaussian (𝕜:Type*)[RCLike 𝕜]:Measure 𝕜:=
  (stdGaussian 𝕜).map (fun x=>gaussianScale 𝕜•x)

def gaussian (𝕜 : Type*) [RCLike 𝕜] (n : Type*) [Fintype n] : Measure (EuclideanSpace 𝕜 n) :=
  (Measure.pi (fun _ : n => scalarGaussian 𝕜)).map (WithLp.toLp 2)

def gammaMean (𝕜:Type*)[RCLike 𝕜](d:ℕ):ℝ:=
  ∫ x:EuclideanSpace 𝕜 (Fin d),‖x‖ ∂gaussian 𝕜 (Fin d)

def radialRatio (𝕜:Type*)[RCLike 𝕜](d:ℕ):ℝ:=gammaMean 𝕜 d/√(d:ℝ)

def sharpConst (𝕜:Type*)[RCLike 𝕜](d e r:ℕ):ℝ:=
  r*radialRatio 𝕜 d*radialRatio 𝕜 e/(gammaMean 𝕜 1*gammaMean 𝕜 r)

def uniformConst (𝕜:Type*)[RCLike 𝕜](r:ℕ):ℝ:=
  r/(gammaMean 𝕜 1*gammaMean 𝕜 r)

def finiteRatios (𝕜:Type*)[RCLike 𝕜](d e r:ℕ):Set ℝ:=
  {a | ∃N:ℕ,∃T:Fin N→Matrix (Fin e) (Fin d) 𝕜,
    (∀i,(T i).rank≤r) ∧ 0<(phaseNorm T).toReal ∧ a=(cbNorm T).toReal/(phaseNorm T).toReal}

def uniformRatios (𝕜:Type*)[RCLike 𝕜](r:ℕ):Set ℝ:=
  {a | ∃d e:ℕ,0<d ∧ 0<e ∧ a∈finiteRatios 𝕜 d e r}

abbrev HTuple (l:ℕ)(E:Type*)[NormedAddCommGroup E]:=PiLp 2 (fun _:Fin l=>E)

def ampVector (T:H→L[𝕜]K)(W:Matrix (Fin l) (Fin l) 𝕜)(X:HTuple l H):HTuple l K:=
  WithLp.toLp 2 (fun a=>∑b,W a b•T (X b))

abbrev AmpContractions (𝕜:Type*)[RCLike 𝕜](l:ℕ):=
  {W:ℕ→Matrix (Fin l) (Fin l) 𝕜//∀i,‖W i‖≤1}

def atomOperator {k:ℕ→ℕ} (U:∀i,EuclideanSpace 𝕜 (Fin (k i))→L[𝕜]H)
    (V:∀i,EuclideanSpace 𝕜 (Fin (k i))→L[𝕜]K) (i:ℕ):H→L[𝕜]K:=
  V i ∘L (U i).adjoint

def countablePhaseNorm (T:ℕ→H→L[𝕜]K):ℝ≥0∞:=
  ⨆F:Finset ℕ,⨆z:{z:↥F→𝕜//∀i,‖z i‖=1},ENNReal.ofReal ‖∑i,z.1 i•T i.1‖

def finiteAtomicCB (T:ℕ→H→L[𝕜]K)(F:Finset ℕ):ℝ≥0∞:=
  ⨆l:{l:ℕ//0<l},⨆W:AmpContractions 𝕜 l.1,⨆X:{X:HTuple l.1 H//‖X‖≤1},
    ENNReal.ofReal ‖∑i∈F,ampVector (T i) (W.1 i) X.1‖

def infiniteAtomicCB (T:ℕ→H→L[𝕜]K):ℝ≥0∞:=
  ⨆l:{l:ℕ//0<l},⨆W:AmpContractions 𝕜 l.1,⨆X:{X:HTuple l.1 H//‖X‖≤1},
    ENNReal.ofReal ‖∑'i,ampVector (T i) (W.1 i) X.1‖

def BoundedPhase (z : ℕ → 𝕜) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ‖z i‖ ≤ B

private lemma gaussian_eq (𝕜 : Type*) [RCLike 𝕜] (n : Type*) [Fintype n] [DecidableEq n] :
    gaussian 𝕜 n = _root_.R450.gaussian 𝕜 n := by
  rw [_root_.R450.gaussian_product_law]
  rfl

private lemma gammaMean_eq (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    gammaMean 𝕜 d = _root_.R450.gammaMean 𝕜 d := by
  unfold gammaMean _root_.R450.gammaMean
  rw [gaussian_eq]

private lemma sharpConst_eq (𝕜 : Type*) [RCLike 𝕜] (d e r : ℕ) :
    sharpConst 𝕜 d e r = _root_.R450.sharpConst 𝕜 d e r := by
  simp only [sharpConst,radialRatio,_root_.R450.sharpConst,_root_.R450.radialRatio,gammaMean_eq]

private lemma uniformConst_eq (𝕜 : Type*) [RCLike 𝕜] (r : ℕ) :
    uniformConst 𝕜 r = _root_.R450.uniformConst 𝕜 r := by
  simp only [uniformConst,_root_.R450.uniformConst,gammaMean_eq]

theorem sharp_fixed {d e r : ℕ} [NeZero d] [NeZero e] [NeZero r]
    (hd : r ≤ d) (he : r ≤ e) :
    sSup (finiteRatios 𝕜 d e r) = sharpConst 𝕜 d e r := by
  rw [sharpConst_eq]
  exact _root_.R450.finite_sharp_supremum hd he

theorem sharp_uniform {r:ℕ}[NeZero r]:
    sSup (uniformRatios 𝕜 r)=uniformConst 𝕜 r := by
  rw [uniformConst_eq]
  exact _root_.R450.uniform_sharp_supremum

theorem sharp_formula_real {r:ℕ}(hr:0<r):
    uniformConst ℝ r=Real.sqrt Real.pi*r*Real.Gamma ((r:ℝ)/2)/(2*Real.Gamma (((r:ℝ)+1)/2)) := by
  rw [uniformConst_eq]
  exact _root_.R450.uniformConst_real hr

theorem sharp_formula_complex {r:ℕ}(hr:0<r):
    uniformConst ℂ r=2*r*Real.Gamma r/(Real.sqrt Real.pi*Real.Gamma ((r:ℝ)+1/2)) := by
  rw [uniformConst_eq]
  exact _root_.R450.uniformConst_complex hr

theorem sharp_rank_one_real:uniformConst ℝ 1=Real.pi/2 := by
  rw [uniformConst_eq]
  exact _root_.R450.uniformConst_rankOne_real

theorem sharp_rank_one_complex:uniformConst ℂ 1=4/Real.pi := by
  rw [uniformConst_eq]
  exact _root_.R450.uniformConst_rankOne_complex

theorem sharp_asymptotic_real:
    Tendsto (fun r:ℕ=>uniformConst ℝ r/√(r:ℝ)) atTop (𝓝 (√(Real.pi/2))) := by
  simp only [uniformConst_eq]
  exact _root_.R450.real_asymptotic_constant

theorem sharp_asymptotic_complex:
    Tendsto (fun r:ℕ=>uniformConst ℂ r/√(r:ℝ)) atTop (𝓝 (2/√Real.pi)) := by
  simp only [uniformConst_eq]
  exact _root_.R450.complex_asymptotic_constant

theorem finite_duality [Nonempty n][Nonempty m]
    (U:∀i,Matrix n (Fin (k i)) 𝕜)(V:∀i,Matrix m (Fin (k i)) 𝕜)
    (hU:∀i,Function.Injective (U i).mulVec)(hV:∀i,Function.Injective (V i).mulVec):
    let T:=fun i=>V i*(U i)ᴴ
    let D:=literalBalance U V
    cbNorm T=ENNReal.ofReal D ∧
    (∃A:Internal 𝕜 k,(∀i,(A i).PosDef) ∧ costA U A=D ∧ costA V (fun i=>(A i)⁻¹)=D) ∧
    ∃ρ σ,Density ρ∧Density σ∧densityMass T ρ σ=D ∧
      ∀ρ' σ',Density ρ'→Density σ'→densityMass T ρ' σ'≤D := by
  exact _root_.R450.actual_finite_balancing_literal U V hU hV

theorem finite_minimal (T:Matrix m n 𝕜):
    ∃U:Matrix n (Fin T.rank) 𝕜,∃V:Matrix m (Fin T.rank) 𝕜,
      Function.Injective U.mulVec ∧ Function.Injective V.mulVec ∧ T=V*Uᴴ := by
  exact _root_.R450.actual_matrix_minimal T

theorem finite_amplification_attains [Nonempty n][Nonempty m]
    (T:ι→Matrix m n 𝕜):
    ∃W:ι→Matrix (Fin (max (Fintype.card n) (Fintype.card m))) (Fin (max (Fintype.card n) (Fintype.card m))) 𝕜,
      (∀i,‖W i‖≤1) ∧ cbNorm T=ENNReal.ofReal ‖∑i,W i⊗ₖT i‖ := by
  exact _root_.R450.finite_cb_attained_level T

theorem gaussian_rank_lower {d r:ℕ}[NeZero r](B:Matrix m (Fin d) 𝕜)(hRank:B.rank≤r):
    gammaMean 𝕜 r/(r:ℝ)*traceNorm B≤∫x,‖matCLM B x‖ ∂gaussian 𝕜 (Fin d) := by
  rw [gammaMean_eq,gaussian_eq]
  exact _root_.R450.gaussian_rank_lower B hRank

theorem gaussian_density_upper {d:ℕ}[NeZero d](ρ:Matrix (Fin d) (Fin d) 𝕜)(hρ:Density ρ):
    (∫x,‖matCLM (msqrt ρ) x‖ ∂gaussian 𝕜 (Fin d))≤gammaMean 𝕜 d/√(d:ℝ) := by
  rw [gammaMean_eq,gaussian_eq]
  exact _root_.R450.gaussian_density_upper ρ hρ

theorem gaussian_scalar_moment {d:ℕ}(v:EuclideanSpace 𝕜 (Fin d)):
    (∫x,‖inner 𝕜 v x‖ ∂gaussian 𝕜 (Fin d))=gammaMean 𝕜 1*‖v‖ := by
  rw [gammaMean_eq,gaussian_eq]
  exact _root_.R450.gaussian_scalar_moment v

theorem gaussian_normalization (𝕜:Type*)[RCLike 𝕜]:
    (∫x:𝕜,‖x‖^2 ∂scalarGaussian 𝕜)=1 := by
  exact _root_.R450.scalarGaussian_second 𝕜

theorem countable_minimal {r:ℕ}(T:ℕ→H→L[𝕜]K)
    (hR:∀i,Module.rank 𝕜 (T i).toLinearMap.range≤(r:Cardinal)):
    ∃k:ℕ→ℕ,(∀i,k i≤r) ∧ ∃U:∀i,EuclideanSpace 𝕜 (Fin (k i))→L[𝕜]H,
      ∃V:∀i,EuclideanSpace 𝕜 (Fin (k i))→L[𝕜]K,
        (∀i,Function.Injective (U i)) ∧ (∀i,Function.Injective (V i)) ∧ T=atomOperator U V := by
  exact _root_.R450.actual_countable_minimal_existence T hR

theorem countable_balancing {r:ℕ}[NeZero r]
    (T:ℕ→H→L[𝕜]K)
    (hR:∀ i, Module.rank 𝕜 (T i).toLinearMap.range ≤ (r:Cardinal))
    (U:∀i,EuclideanSpace 𝕜 (Fin (ks i))→L[𝕜]H)
    (V:∀i,EuclideanSpace 𝕜 (Fin (ks i))→L[𝕜]K)
    (hU:∀i,Function.Injective (U i))(hV:∀i,Function.Injective (V i))
    (hT:T=atomOperator U V)(hC:countablePhaseNorm T<⊤):
    let M:=uniformConst 𝕜 r*(countablePhaseNorm T).toReal
    (∃ A:Internal 𝕜 ks,(∀i,(A i).PosDef) ∧
      (∀x:H,Summable (fun i=>‖matCLM (msqrt (A i)) ((U i).adjoint x)‖^2) ∧
        (∑'i,‖matCLM (msqrt (A i)) ((U i).adjoint x)‖^2)≤M*‖x‖^2) ∧
      (∀y:K,Summable (fun i=>‖matCLM (msqrt ((A i)⁻¹)) ((V i).adjoint y)‖^2) ∧
        (∑'i,‖matCLM (msqrt ((A i)⁻¹)) ((V i).adjoint y)‖^2)≤M*‖y‖^2)) ∧
    (∀z:ℕ→𝕜,BoundedPhase z→∃Φ:H→L[𝕜]K,∀x:H,Summable (fun i=>z i•T i x) ∧
      Tendsto (fun F:Finset ℕ=>∑i∈F,z i•T i x) atTop (𝓝 (Φ x)) ∧ Φ x=∑'i,z i•T i x) ∧
    (∀l:ℕ,∀W:AmpContractions 𝕜 l,∀X:HTuple l H,Summable (fun i=>ampVector (T i) (W.1 i) X)) ∧
    infiniteAtomicCB T≤ENNReal.ofReal M ∧ infiniteAtomicCB T=⨆F:Finset ℕ,finiteAtomicCB T F := by
  subst T
  have hr : ∀ i, ks i ≤ r := fun i =>
    _root_.R450.minimal_factor_rank_bound (U i) (V i) (hU i) (hV i) (hR i)
  simp only [uniformConst_eq]
  exact _root_.R450.actual_countable_balancing U V hU hV hr hC

end
end PalomarR450
