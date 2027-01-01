module
public import R587.ActualWeakVNIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
@[expose] public section
noncomputable section
namespace R587
open Set Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace ComplexInnerProductSpace ComplexOrder
universe u
variable {H:Type u}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
variable {k:ℕ}
abbrev BlockHilbert (H:Type u)[NormedAddCommGroup H](k:ℕ):=PiLp 2 (fun _:Fin k=>H)

def synthesis (x:BlockHilbert H k)(z:Circle):H:=
  ∑ j:Fin k,circleMode (j:ℤ) z•x j

theorem synthesis_continuous (x:BlockHilbert H k):Continuous (synthesis x):=by
  unfold synthesis
  fun_prop

theorem modePair (i j:Fin k)(z:Circle):
    star (circleMode (i:ℤ) z)*circleMode (j:ℤ) z =
      circleMode ((j:ℤ)-(i:ℤ)) z:=by
  rw [←show circleMode (-(i:ℤ)) z=star (circleMode (i:ℤ) z) from by rw [circleMode_neg];rfl,
    ←ContinuousMap.mul_apply,←circleMode_add]
  congr 2
  omega

theorem synthesis_pair (x y:BlockHilbert H k):
    ∫ z,⟪synthesis y z,synthesis x z⟫ ∂circleProbability=⟪y,x⟫:=by
  have he:∀z:Circle,⟪synthesis y z,synthesis x z⟫=
      ∑ i:Fin k,∑j:Fin k,circleMode ((j:ℤ)-(i:ℤ)) z*⟪y i,x j⟫:=by
    intro z
    rw [synthesis,synthesis,sum_inner]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [inner_smul_left,inner_smul_right]
    change star (circleMode (i:ℤ) z)*(circleMode (j:ℤ) z*⟪y i,x j⟫)=_
    rw [←mul_assoc,modePair]
  simp_rw [he]
  have hI (i j:Fin k):Integrable (fun z:Circle=>circleMode ((j:ℤ)-(i:ℤ)) z*⟪y i,x j⟫) circleProbability:=
    continuous_integrable circleProbability _ ((circleMode _).continuous.mul continuous_const)
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hI i j)),PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (fun j _=>hI i j)]
  simp_rw [integral_mul_const,circleMode_integral]
  have h (j:Fin k):((j:ℤ)-(i:ℤ)=0)↔j=i:=by
    constructor
    · intro h
      apply Fin.ext
      exact_mod_cast sub_eq_zero.mp h
    · intro h;subst j;simp
  simp [h]

theorem synthesis_energy (x:BlockHilbert H k):
    ∫z,‖synthesis x z‖^2 ∂circleProbability=‖x‖^2:=by
  have hI:Integrable (fun z:Circle=>⟪synthesis x z,synthesis x z⟫) circleProbability:=
    continuous_integrable circleProbability _ ((synthesis_continuous x).inner (synthesis_continuous x))
  have hPair:=congrArg Complex.reCLM (synthesis_pair x x)
  rw [←Complex.reCLM.integral_comp_comm hI] at hPair
  change (∫z,⟪synthesis x z,synthesis x z⟫.re ∂circleProbability)=⟪x,x⟫.re at hPair
  have he:∀z:Circle,⟪synthesis x z,synthesis x z⟫.re=‖synthesis x z‖^2:=fun z=>
    @inner_self_eq_norm_sq ℂ H _ _ _ (synthesis x z)
  simp_rw [he] at hPair
  exact hPair.trans (@inner_self_eq_norm_sq ℂ (BlockHilbert H k) _ _ _ x)

def modeField (F:Circle→VNOp H)(i j:Fin k)(z:Circle):VNOp H:=
  circleMode ((j:ℤ)-(i:ℤ)) z•F z

theorem modeField_meas (F:Circle→VNOp H)(hF:VectorMeasurable F circleProbability)(i j:Fin k):
    VectorMeasurable (modeField F i j) circleProbability:=by
  intro x
  change AEStronglyMeasurable (fun z=>circleMode ((j:ℤ)-(i:ℤ)) z•F z x) circleProbability
  exact (circleMode _).continuous.aestronglyMeasurable.smul (hF x)

theorem modeField_bound (F:Circle→VNOp H){C:ℝ}
    (hB:∀ᵐ z∂circleProbability,‖F z‖≤C)(i j:Fin k):
    ∀ᵐ z∂circleProbability,‖modeField F i j z‖≤C:=by
  filter_upwards [hB] with z hz
  simpa [modeField,norm_smul,circleMode_apply,norm_zpow,Circle.norm_coe] using hz

def weakToeplitzEntry (F:Circle→VNOp H)(hF:VectorMeasurable F circleProbability)
    {C:ℝ}(hB:∀ᵐ z∂circleProbability,‖F z‖≤C)(i j:Fin k):VNOp H:=
  vectorIntegral circleProbability (modeField F i j) (modeField_meas F hF i j) (modeField_bound F hB i j)

theorem weakToeplitzEntry_apply (F:Circle→VNOp H)(hF:VectorMeasurable F circleProbability)
    {C:ℝ}(hB:∀ᵐ z∂circleProbability,‖F z‖≤C)(i j:Fin k)(x:H):
    weakToeplitzEntry F hF hB i j x=∫ z,circleMode ((j:ℤ)-(i:ℤ)) z•F z x ∂circleProbability:=rfl

theorem weakToeplitzEntry_mem (M:VonNeumannAlgebra H)(F:Circle→VNOp H)
    (hF:VectorMeasurable F circleProbability){C:ℝ}(hB:∀ᵐ z∂circleProbability,‖F z‖≤C)
    (hM:∀ᵐ z∂circleProbability,F z∈M)(i j:Fin k):
    weakToeplitzEntry F hF hB i j∈M:=by
  apply vectorIntegral_mem M
  filter_upwards [hM] with z hz
  exact M.toStarSubalgebra.smul_mem hz _

def blockLM (T:Fin k→Fin k→VNOp H):BlockHilbert H k→ₗ[ℂ]BlockHilbert H k where
  toFun x:=WithLp.toLp 2 (fun i=>∑j:Fin k,T i j (x j))
  map_add' x y:=by
    ext i
    simp [map_add,Finset.sum_add_distrib]
  map_smul' c x:=by
    ext i
    simp [map_smul,Finset.smul_sum]

theorem blockLM_apply (T:Fin k→Fin k→VNOp H)(x:BlockHilbert H k)(i:Fin k):
    blockLM T x i=∑j:Fin k,T i j (x j):=rfl

theorem weakToeplitz_pair (F:Circle→VNOp H)(hF:VectorMeasurable F circleProbability)
    {C:ℝ}(hB:∀ᵐz∂circleProbability,‖F z‖≤C)(x y:BlockHilbert H k):
    ⟪y,blockLM (weakToeplitzEntry F hF hB) x⟫=
      ∫z,⟪synthesis y z,F z (synthesis x z)⟫ ∂circleProbability:=by
  rw [PiLp.inner_apply]
  simp only [blockLM_apply,inner_sum,weakToeplitzEntry_apply]
  have hInt (i j:Fin k):Integrable
      (fun z:Circle=>circleMode ((j:ℤ)-(i:ℤ)) z•F z (x j)) circleProbability:=
    vectorMeasurable_integrable circleProbability (modeField F i j) (modeField_meas F hF i j)
      (modeField_bound F hB i j) (x j)
  have hI (i j:Fin k):Integrable (fun z:Circle=>⟪y i,circleMode ((j:ℤ)-(i:ℤ)) z•F z (x j)⟫)
        circleProbability:=(hInt i j).const_inner (y i)
  simp_rw [←integral_inner (hInt _ _) _]
  have hi:∀i:Fin k,(∑ j:Fin k,∫z,⟪y i,circleMode ((j:ℤ)-(i:ℤ)) z•F z (x j)⟫ ∂circleProbability)=
        ∫z,∑j:Fin k,⟪y i,circleMode ((j:ℤ)-(i:ℤ)) z•F z (x j)⟫ ∂circleProbability:=fun i=>
    (integral_finsetSum _ (fun j _=>hI i j)).symm
  simp_rw [hi]
  rw [←integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hI i j))]
  apply integral_congr_ae
  filter_upwards with z
  rw [synthesis,synthesis,map_sum,sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_smul,inner_smul_left,inner_smul_right,inner_smul_right]
  change _=star (circleMode (i:ℤ) z)*(circleMode (j:ℤ) z*⟪y i,F z (x j)⟫)
  rw [←mul_assoc,modePair]

theorem weakSynthesis_meas (F:Circle→VNOp H)(hF:VectorMeasurable F circleProbability)
    (x:BlockHilbert H k):
    AEStronglyMeasurable (fun z=>F z (synthesis x z)) circleProbability:=by
  simp only [synthesis,map_sum,map_smul]
  have hs:=Finset.aestronglyMeasurable_sum (f:=fun j:Fin k=>fun z:Circle=>circleMode (j:ℤ) z•F z (x j)) Finset.univ (fun j _=> (circleMode _).continuous.aestronglyMeasurable.smul (hF (x j)))
  apply hs.congr
  exact Eventually.of_forall (fun z=>by rw [Finset.sum_apply])

theorem weakToeplitz_pair_bound (F:Circle→VNOp H)(hF:VectorMeasurable F circleProbability)
    {C:ℝ}(hC:0≤C)(hB:∀ᵐz∂circleProbability,‖F z‖≤C)(x y:BlockHilbert H k):
    ‖⟪y,blockLM (weakToeplitzEntry F hF hB) x⟫‖≤C/2*(‖x‖^2+‖y‖^2):=by
  rw [weakToeplitz_pair F hF hB]
  let G:=fun z:Circle=>⟪synthesis y z,F z (synthesis x z)⟫
  let D:=fun z:Circle=>C/2*(‖synthesis x z‖^2+‖synthesis y z‖^2)
  have hd : Continuous D := by
    change Continuous (fun z=>C/2*(‖synthesis x z‖^2+‖synthesis y z‖^2))
    exact continuous_const.mul (((synthesis_continuous x).norm.pow 2).add ((synthesis_continuous y).norm.pow 2))
  have hD:Integrable D circleProbability:=hd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hBound:∀ᵐ z ∂circleProbability,‖G z‖≤D z:=by
    filter_upwards [hB] with z hz
    have h1:=norm_inner_le_norm (𝕜:=ℂ) (synthesis y z) (F z (synthesis x z))
    have h2:=((F z).le_opNorm (synthesis x z)).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
    have h3:=mul_le_mul_of_nonneg_left h2 (norm_nonneg (synthesis y z))
    have h4:‖synthesis y z‖*‖synthesis x z‖≤(‖synthesis x z‖^2+‖synthesis y z‖^2)/2:=by
      nlinarith [sq_nonneg (‖synthesis x z‖-‖synthesis y z‖)]
    calc
      ‖G z‖≤‖synthesis y z‖*(C*‖synthesis x z‖):=h1.trans h3
      _=C*(‖synthesis y z‖*‖synthesis x z‖):=by ring
      _≤D z:=by unfold D; nlinarith [mul_le_mul_of_nonneg_left h4 hC]
  have hG:Integrable G circleProbability:=hD.mono'
    ((synthesis_continuous y).aestronglyMeasurable.inner (weakSynthesis_meas F hF x)) hBound
  calc
    ‖∫z,G z ∂circleProbability‖≤∫z,‖G z‖ ∂circleProbability:=norm_integral_le_integral_norm _
    _≤∫z,D z ∂circleProbability:=integral_mono_ae hG.norm hD hBound
    _=C/2*(‖x‖^2+‖y‖^2):=by
      unfold D
      have hxI:Integrable (fun z:Circle=>‖synthesis x z‖^2) circleProbability:=
        (((synthesis_continuous x).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      have hyI:Integrable (fun z:Circle=>‖synthesis y z‖^2) circleProbability:=
        (((synthesis_continuous y).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      rw [integral_const_mul,integral_add hxI hyI,synthesis_energy,synthesis_energy]

theorem weakToeplitz_block_bound (F:Circle→VNOp H)(hF:VectorMeasurable F circleProbability)
    {C:ℝ}(hC:0≤C)(hB:∀ᵐz∂circleProbability,‖F z‖≤C)(x:BlockHilbert H k):
    ‖blockLM (weakToeplitzEntry F hF hB) x‖≤ C*‖x‖:=by
  let L:=blockLM (weakToeplitzEntry F hF hB (k:=k))
  change ‖L x‖≤_
  by_cases hx:x=0
  · simp [hx]
  by_cases ht:L x=0
  · simp [ht,mul_nonneg hC (norm_nonneg x)]
  have hxpos:0<‖x‖:=norm_pos_iff.mpr hx
  have hLpos:0<‖L x‖:=norm_pos_iff.mpr ht
  let r:ℝ:=‖x‖/‖L x‖
  let y:=((r:ℂ)•L x)
  have hr:0≤r:=by unfold r;positivity
  have hy:‖y‖=‖x‖:=by
    unfold y
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
    exact div_mul_cancel₀ _ hLpos.ne'
  have he:‖⟪y,L x⟫‖=‖x‖*‖L x‖:=by
    unfold y
    rw [inner_smul_left,inner_self_eq_norm_sq_to_K,norm_mul,norm_pow]
    simp only [RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,abs_of_nonneg (norm_nonneg _)]
    unfold r
    field_simp [hLpos.ne']
    change ‖((‖L x‖:ℝ):ℂ)‖^2=‖L x‖^2
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have h:=weakToeplitz_pair_bound F hF hC hB x y
  change ‖⟪y,L x⟫‖≤C/2*(‖x‖^2+‖y‖^2) at h
  rw [he,hy] at h
  apply (mul_le_mul_iff_left₀ hxpos).mp
  nlinarith

/-- Physical multiplication compression on the finite Hilbert direct
sum. All block entries are genuine VN weak integrals. -/
def weakToeplitzOperator (F:Circle→VNOp H)(hF:VectorMeasurable F circleProbability)
    {C:ℝ}(hC:0≤C)(hB:∀ᵐz∂circleProbability,‖F z‖≤C):
    BlockHilbert H k→L[ℂ]BlockHilbert H k:=
  (blockLM (weakToeplitzEntry F hF hB)).mkContinuous C (weakToeplitz_block_bound F hF hC hB)

theorem weakToeplitzOperator_contract (F:Circle→VNOp H)(hF:VectorMeasurable F circleProbability)
    {C:ℝ}(hC:0≤C)(hB:∀ᵐz∂circleProbability,‖F z‖≤C):
    ‖weakToeplitzOperator (k:=k) F hF hC hB‖≤C:=
  LinearMap.mkContinuous_norm_le _ hC (weakToeplitz_block_bound F hF hC hB)

end R587
