module
public import R587.ActualCornerWaveUniformBound
public import R587.ActualCircleProductNorms
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open Set Complex MeasureTheory
open scoped CStarAlgebra ComplexOrder ContinuousFunctionalCalculus

def cornerPaperH (M:ℕ):ℝ:=1/(M:ℝ)

def cornerPaperCenter (M:ℕ)(hM:0<M)(i:ℕ):ℝ:=paperTimeCenter M (cornerPaperH M) (circlePaperClass M hM i)

def cornerPaperRadial {k:ℕ}(n:ℕ)(D:SmallRadialProjection k)(i:ℕ):CornerType (paperProjection n D):=
  actualCornerRadial (paperProjection n D) (paperFiniteU n k) ((k:ℝ)⁻¹) i

def cornerPaperFactor {k:ℕ}(M:ℕ)(hM:0<M)(D:SmallRadialProjection k)(t:ℝ)(i:ℕ):CornerType (paperProjection (M^4) D):=
  cornerWaveOperator (cornerPaperRadial (M^4) D i) (cornerSigma ((k:ℝ)⁻¹)) ((cornerPaperH M)^2)
    (cornerPaperCenter M hM i+Real.pi/2) (cornerPaperCenter M hM i-Real.pi/2) t

theorem cornerPaperH_pos {M:ℕ}(hM:0<M):0<cornerPaperH M:=by unfold cornerPaperH;positivity

theorem cornerPaperH_small {M:ℕ}(hM:1000≤M):cornerPaperH M≤1/1000:=by
  unfold cornerPaperH
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hM)

theorem cornerPaperSigma_bound {k M:ℕ}(hM:0<M)(D:SmallRadialProjection k)(hk:M^2≤k):
    0≤cornerSigma ((k:ℝ)⁻¹)∧cornerSigma ((k:ℝ)⁻¹)≤((cornerPaperH M)^2):=by
  have ht:=inv_pos.mpr D.k_pos
  have ht1:=paperCorner_t_lt_one D
  have hσ:=cornerSigma_nonneg ht ht1
  refine ⟨hσ,?_⟩
  have hK:(M:ℝ)^2≤(k:ℝ):=by exact_mod_cast hk
  have hM':0<(M:ℝ):=by exact_mod_cast hM
  calc
    _≤(k:ℝ)⁻¹:=by
      unfold cornerSigma
      apply (div_le_iff₀ (by linarith:0<2-(k:ℝ)⁻¹)).mpr
      nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1.le)]
    _≤((M:ℝ)^2)⁻¹:=(inv_le_inv₀ D.k_pos (by positivity : 0<(M:ℝ)^2)).mpr hK
    _=((cornerPaperH M)^2):=by unfold cornerPaperH;rw [one_div,inv_pow]

theorem cornerPaperFactor_member {M k:ℕ}(hM:1000≤M)(D:SmallRadialProjection k)(hk:M^2≤k)
    (t:ℝ){i:ℕ}(hi:i<M^4):
    cornerPaperFactor M (by omega) D t i∈actualCornerRadialAlgebra (paperProjection (M^4) D) (paperFiniteU (M^4) k) ((k:ℝ)⁻¹) i:=by
  have hM₀:0<M:=by omega
  have H:=cornerPaperSigma_bound hM₀ D hk
  have hh:=cornerPaperH_pos hM₀
  have hh1:=cornerPaperH_small hM
  let a:=cornerPaperRadial (M^4) D i
  have ha:IsSelfAdjoint a:=actualCornerRadial_selfadjoint (paperProjection (M^4) D) (paperFiniteU (M^4) k) ((k:ℝ)⁻¹) i
  have hR:StarAlgebra.elemental ℂ a≤actualCornerRadialAlgebra (paperProjection (M^4) D) (paperFiniteU (M^4) k) ((k:ℝ)⁻¹) i:=by
    unfold StarAlgebra.elemental
    apply StarSubalgebra.topologicalClosure_minimal
    · exact StarAlgebra.adjoin_le (singleton_subset_iff.mpr (actualCornerRadialAlgebra_mem_self _ _ _ _))
    · exact isClosed_closure
  apply hR
  exact cornerWaveOperator_mem_elemental ha H.1 (by nlinarith [H.2]) (by positivity) (by nlinarith) _ _ _

theorem cornerPaperFactor_mean {M k:ℕ}(hM:1000≤M)(D:SmallRadialProjection k)(hk:M^2≤k)
    (t:ℝ){i:ℕ}(hi:i<M^4):
    (paperCornerTrace (M^4) D).realTrace (cornerPaperFactor M (by omega) D t i*star (cornerPaperFactor M (by omega) D t i))=1:=by
  have hM₀:0<M:=by omega
  have H:=cornerPaperSigma_bound hM₀ D hk
  have hh:=cornerPaperH_pos hM₀
  have hh1:=cornerPaperH_small hM
  exact cornerWaveOperator_mean _ (actualCornerRadial_selfadjoint _ _ _ _)
    (actual_paper_corner_spectrum D hi) H.1 (by nlinarith [H.2]) (by positivity) (by nlinarith)
    (actual_paper_corner_continuous_law D hi) _ _ _

theorem cornerPaperFactor_order {M k:ℕ}(hM:1000≤M)(D:SmallRadialProjection k)(hk:M^2≤k)
    {t:ℝ}(ht:t∈Icc 0 (5*cornerPaperH M)){i:ℕ}(hi:i<M^4):
    cornerPaperFactor M (by omega) D t i*star (cornerPaperFactor M (by omega) D t i)≤(36:ℝ)•1:=by
  have hM₀:0<M:=by omega
  have H:=cornerPaperSigma_bound hM₀ D hk
  have hh:=cornerPaperH_pos hM₀
  have hh1:=cornerPaperH_small hM
  have hT:=paperTimeCenter_bounds M hM₀ hh (circlePaperClass M hM₀ i)
  change _≤_
  apply cornerWaveOperator_order_bound (actualCornerRadial_selfadjoint _ _ _ _) (actual_paper_corner_spectrum D hi) H.1 H.2 hh hh1
  unfold cornerPaperCenter
  exact abs_le.mpr ⟨by linarith [ht.1,hT.2],by linarith [ht.2,hT.1]⟩

theorem cornerPaperFactor_variance {M k:ℕ}(hM:1000≤M)(D:SmallRadialProjection k)(hk:M^2≤k)
    (t:ℝ){i:ℕ}(hi:i<M^4):
    freeVariance (paperCornerTrace (M^4) D).realTrace (cornerPaperFactor M (by omega) D t) i=
      cornerWaveVariance (cornerSigma ((k:ℝ)⁻¹)) ((cornerPaperH M)^2)
        (cornerPaperCenter M (by omega) i+Real.pi/2) (cornerPaperCenter M (by omega) i-Real.pi/2) t:=by
  have hM₀:0<M:=by omega
  have H:=cornerPaperSigma_bound hM₀ D hk
  have hh:=cornerPaperH_pos hM₀
  have hh1:=cornerPaperH_small hM
  exact cornerWaveOperator_trace_variance _ (actualCornerRadial_selfadjoint _ _ _ _) H.1 (by nlinarith [H.2])
    (by positivity) (by nlinarith) (actual_paper_corner_continuous_law D hi) _ _ _

end PaperGenerator
end R587
