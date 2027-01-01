module
public import R587.ActualMainCompleted
public import R587.ActualCornerOrdinaryScale
public import R587.ActualOrthogonalToeplitzPair
public import R587.ActualOrthogonalToeplitzIntegral
public import R587.ActualToeplitzMeasurableInfinity
public import R587.ActualFreeVarianceUniform
public import R587.PaperLabelBridge
@[expose] public section
namespace R587
open scoped BigOperators ENNReal InnerProductSpace ComplexOrder Pointwise
noncomputable section
theorem paperTheorem1_1 (p:ℝ)(hp:1<p):
    ∃ c C:ℝ,0<c∧0<C∧∀r≥2,∀N:ℕ,C≤N→
      c*(N:ℝ)^(|1/p-1/2|/8)≤ballOrdinaryNorm r N p ∧
      c*(N:ℝ)^(|1/p-1/2|/3)≤ballAmplifiedNorm r N p:=by
  letI : Fact (1<p):=⟨hp⟩
  simpa only [ordinaryLpProjection_norm,completedAmplifiedNorm_eq] using actual_main_completed_ball_lower p hp

theorem paperProposition6_1 {p:ℝ}(hp:2<p)(hp4:p≤4):
    ∃c:ℝ,0<c∧∃N₀:ℕ,∀N≥N₀,c*(N:ℝ)^((1/2-1/p)/3)≤ballAmplifiedNorm 2 N p:=by
  obtain ⟨c,hc,H⟩:=actual_circle_CB_proposition6_1 hp hp4
  exact ⟨c,hc,1600000,H⟩

theorem paperProposition9_1 {p:ℝ}(hp:2<p)(hp4:p≤4):
    ∃c:ℝ,0<c∧∃N₀:ℕ,∀N≥N₀,c*(N:ℝ)^((1/2-1/p)/8)≤ballOrdinaryNorm 2 N p:=PaperGenerator.actual_corner_ordinary_proposition9_1 hp hp4

theorem paperLemma2_1 {q K:ℝ}(hq:0<q)(hq4:q≤4)(hK:1≤K):
    ∃l u:ℝ,0<l∧0<u∧∀ (A:Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)(V:ℕ→A)(n:ℕ),
      FreeFamilyPrefix τ F n→(∀i<n,V i∈F i)→(∀i<n,τ.realTrace (V i*star (V i))=1)→
      (∀i<n,V i*star (V i)≤K•1)→
      let X:=freePrefixProduct V n
      let R:ℝ:=1+∑i∈Finset.range n,freeVariance τ.realTrace V i
      freeTracialNorm τ.realTrace X 2=1 ∧ freeTracialNorm τ.realTrace X 4^(4:ℕ)=R ∧
      l*R^(1/2-1/q)≤freeTracialNorm τ.realTrace X q ∧ freeTracialNorm τ.realTrace X q≤u*R^(1/2-1/q):=actual_free_variance_law_uniform hq hq4 hK

theorem paperTheorem1_1_uniform (r:ℕ)(hr:2≤r)(p:ℝ)(hp:1<p):
    ((∃ C:ℝ,∀N:ℕ,ballOrdinaryNorm r N p≤C)↔p=2) ∧
    ((∃ C:ℝ,∀N:ℕ,ballAmplifiedNorm r N p≤C)↔p=2):=by
  letI : Fact (1<p):=⟨hp⟩
  exact ⟨by simpa only [ordinaryLpProjection_norm] using actual_completed_ball_uniform_iff r hr p hp,
    by simpa only [completedAmplifiedNorm_eq] using actual_completed_ball_cb_uniform_iff r hr p hp⟩

section
open MeasureTheory Set Filter CStarMatrix
open scoped CStarAlgebra
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}
theorem paperLemma5_1_Lp (τ:ComplexTracialState A)(hk:0<k)(f:Circle→A)
    (hf:Integrable f circleProbability){p:ℝ}(hp:1<p)
    (hP:MemLp (fun z=>freeTracialNorm τ.realTrace (f z) p) (ENNReal.ofReal p) circleProbability):
    paperMatrixNorm τ (measurableToeplitz (k:=k) f) p≤
      (∫z,(freeTracialNorm τ.realTrace (f z) p)^p ∂circleProbability)^(1/p):=by
  rw [paperMatrixNorm_eq _ hk]
  exact measurableToeplitz_Lp_contraction τ hk f hf hp hP

theorem paperLemma5_1_L1 (τ:ComplexTracialState A)(hk:0<k)(f:Circle→A)
    (hf:Integrable f circleProbability)
    (hP:Integrable (fun z=>freeTracialNorm τ.realTrace (f z) 1) circleProbability):
    paperMatrixNorm τ (measurableToeplitz (k:=k) f) 1≤
      ∫z,freeTracialNorm τ.realTrace (f z) 1 ∂circleProbability:=by
  rw [paperMatrixNorm_eq _ hk]
  exact measurableToeplitz_L1_contraction τ hk f hf hP

theorem paperLemma5_1_infinity (hk:0<k)(f:Circle→A){C:ℝ}(hC:0≤C)
    (hf:AEStronglyMeasurable f circleProbability)(hB:∀ᵐz∂circleProbability,‖f z‖≤C):
    ‖measurableToeplitz (k:=k) f‖≤C:=measurableToeplitz_infinity_contraction hk f hC hf hB

end
section
open MeasureTheory Set
open scoped ComplexInnerProductSpace
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
variable {ι:Type*}[Countable ι]
theorem paperLemma5_2_pair (X:ι→H)(hOrth:Pairwise fun i j=>⟪X i,X j⟫=0)
    (hX:HasSum (fun g=>‖X g‖^2) 1)(r a:ι→ℤ){k M:ℕ}(hk:0<k)(hM:0<M)
    {h η κ:ℝ}(hh:0<h)(hmax:h≤1/100)(hkh:1600≤(k:ℝ)*h)
    (hη:0≤η)(hη1:η≤1/1000)(hκ:0<κ)(hκ1:κ<1/2)
    (hBad:∑'g,(toeplitzBadSet k h η r a).indicator (fun g=>‖X g‖^2) g≤η):
    κ/(25*(2*Real.pi)^2)*h≤(orthogonalToeplitzPair X r a (paperTimeI h) (paperTimeJ M h κ) k).im:=actual_orthogonal_toeplitz_lemma5_1_pair X hOrth hX r a hk hM hh hmax hkh hη hη1 hκ hκ1 hBad

theorem paperLemma5_1_integral (X:ι→H)(hOrth:Pairwise fun i j=>⟪X i,X j⟫=0)
    (hX:HasSum (fun g=>‖X g‖^2) 1)(r:ι→ℤ)(Z:ℝ→H)
    (hZ:∀t:ℝ,HasSum (fun g=>toeplitzPhase ((r g:ℝ)*t)•X g) (Z t))
    (I:Set ℝ)(hI:volume I<⊤)(b:ℤ):
    HasSum (fun g=>toeplitzScalarCoeff I (b-r g)•X g)
      (∫ t in I,(toeplitzPhase (-(b:ℝ)*t)/(2*Real.pi:ℝ))•Z t):=orthogonalToeplitzEntry_integral X hOrth hX r Z hZ I hI b

end
end
end R587
