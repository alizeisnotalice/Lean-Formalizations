module

public import R407.ActualRegular
public import R493.FourierCore
public import R407.ActualOverlapFinal

/-! ## R407.ActualFlat -/

@[expose] public section

namespace R407
open MeasureTheory Matrix Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

def flattenMat (d:ℕ) : RealMat d ≃ₗ[ℝ] (Fin (d*d) → ℝ) where
  toFun A k := A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun a i j := a (finProdFinEquiv (i,j))
  left_inv A := by funext i j; simp
  right_inv a := by
    funext k; change a (finProdFinEquiv (finProdFinEquiv.symm k))=a k
    rw [Equiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma flattenMat_volume (d:ℕ) :
    MeasurePreserving (flattenMat d) volume volume := by
  letI : (volume : Measure (RealMat d)).IsAddHaarMeasure := by
    change (volume : Measure (Fin d → Fin d → ℝ)).IsAddHaarMeasure
    rw [volume_pi]
    letI : (volume : Measure (Fin d → ℝ)).IsAddHaarMeasure := by rw [volume_pi]; infer_instance
    infer_instance
  letI : (volume : Measure (Fin (d*d) → ℝ)).IsAddHaarMeasure := by rw [volume_pi]; infer_instance
  let L := (flattenMat d).toContinuousLinearEquiv
  let ν : Measure (Fin (d*d) → ℝ) := Measure.map L (volume : Measure (RealMat d))
  haveI : ν.IsAddHaarMeasure := L.isAddHaarMeasure_map _
  have hν := Measure.isAddLeftInvariant_eq_smul ν volume
  let Q := Metric.closedBall (0:Fin (d*d) → ℝ) 1
  let P := Metric.closedBall (0:RealMat d) 1
  have hQ : L ⁻¹' Q=P := by
    ext A
    simp only [Q,P,mem_preimage,Metric.mem_closedBall,dist_pi_le_iff (by norm_num:(0:ℝ) ≤ 1)]
    change (∀ k:Fin (d*d),dist (A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) 0 ≤ 1) ↔ (∀i j,dist (A i j) 0 ≤ 1)
    exact ⟨fun h i j=>by simpa using h (finProdFinEquiv (i,j)),fun h k=>h _ _⟩
  have hPQ : (volume : Measure (RealMat d)) P = (volume : Measure (Fin (d*d) → ℝ)) Q := by
    dsimp [P,Q]
    rw [volume_pi_closedBall (0:RealMat d) (r:=1) (by norm_num)]
    simp only [Pi.zero_apply]
    simp_rw [volume_pi_closedBall (0:Fin d → ℝ) (r:=1) (by norm_num),Pi.zero_apply]
    rw [volume_pi_closedBall (0:Fin (d*d) → ℝ) (r:=1) (by norm_num)]
    simp [←pow_mul]
  have hνQ : ν Q=volume Q := by
    change Measure.map L volume Q=_
    rw [Measure.map_apply L.continuous.measurable Metric.isClosed_closedBall.measurableSet,hQ,hPQ]
  have hF := congrArg (fun μ:Measure (Fin (d*d) → ℝ)=>μ Q) hν
  change ν Q=((ν.addHaarScalarFactor volume:ℝ≥0):ℝ≥0∞)*volume Q at hF
  rw [hνQ] at hF
  have hp : 0<(volume : Measure (Fin (d*d) → ℝ)) Q := Metric.measure_closedBall_pos volume _ (by norm_num)
  have ht : (volume : Measure (Fin (d*d) → ℝ)) Q<∞ := measure_closedBall_lt_top
  have hc : ((ν.addHaarScalarFactor volume:ℝ≥0):ℝ≥0∞)=1 := by
    have h:=congrArg (fun x:ℝ≥0∞=>x*(volume Q)⁻¹) hF
    simpa [mul_assoc,hp.ne',ht.ne,ENNReal.mul_inv_cancel] using h.symm
  have hce : ν.addHaarScalarFactor volume=1 := by exact_mod_cast hc
  rw [hce,one_smul] at hν
  exact ⟨L.continuous.measurable,hν⟩

def matEuclidean (d:ℕ) : RealMat d ≃ₗ[ℝ] R493.DVec (d*d) :=
  (flattenMat d).trans (WithLp.linearEquiv 2 ℝ (Fin (d*d) → ℝ)).symm

lemma matEuclidean_measurePreserving (d:ℕ) :
    MeasurePreserving (matEuclidean d) volume volume :=
  (PiLp.volume_preserving_toLp (Fin (d*d))).comp (flattenMat_volume d)

lemma matEuclidean_inner {d:ℕ} (x y:RealMat d) :
    ⟪matEuclidean d x, matEuclidean d y⟫ = matPairing x y := by
  rw [PiLp.inner_apply]
  change (∑ k:Fin (d*d),inner ℝ (x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    (y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2))=_
  simp only [RCLike.inner_apply,star_trivial]
  rw [← finProdFinEquiv.sum_comp]
  unfold matPairing Matrix.trace
  rw [Fintype.sum_prod_type]
  simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Equiv.symm_apply_apply,starRingEnd_apply,star_trivial]
  change y j i * x j i = x j i * y j i
  ring

end
end R407

end

/-! ## R407.ActualFourierMat -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set
open scoped ENNReal FourierTransform RealInnerProductSpace SchwartzMap
noncomputable section

section Pullback
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ:Measure X} {ν:Measure Y}

def lpPullbackEquiv (e:X≃ᵐY) (h:MeasurePreserving e μ ν) :
    (Lp ℂ 2 ν) ≃ₗᵢ[ℂ] Lp ℂ 2 μ := by
  let T := Lp.compMeasurePreservingₗᵢ ℂ e h (p:=2) (E:=ℂ)
  let S := Lp.compMeasurePreservingₗᵢ ℂ e.symm (h.symm e) (p:=2) (E:=ℂ)
  have hsurj : Function.Surjective T := by
    intro x
    refine ⟨S x,?_⟩
    apply Lp.ext
    have hS := Lp.coeFn_compMeasurePreserving x (h.symm e)
    have hST := h.quasiMeasurePreserving.ae hS
    have hT := Lp.coeFn_compMeasurePreserving (S x) h
    filter_upwards [hST,hT] with t ht hs
    change T (S x) t = x t
    change S x (e t)=x (e.symm (e t)) at ht
    rw [show T (S x) t=S x (e t) from hs,ht]
    simp
  exact LinearIsometryEquiv.ofSurjective T hsurj

lemma lpPullbackEquiv_ae (e:X≃ᵐY) (h:MeasurePreserving e μ ν) (f:Lp ℂ 2 ν) :
    (lpPullbackEquiv e h f:X → ℂ)=ᵐ[μ] fun x=>f (e x) :=
  Lp.coeFn_compMeasurePreserving f h
end Pullback

def matEuclideanMeas (d:ℕ) : RealMat d ≃ᵐ R493.DVec (d*d) where
  toEquiv := (matEuclidean d).toEquiv
  measurable_toFun := (matEuclidean_measurePreserving d).measurable
  measurable_invFun := (matEuclidean d).symm.toContinuousLinearEquiv.continuous.measurable

abbrev MatL2 (d:ℕ) := Lp ℂ 2 (volume:Measure (RealMat d))

def matPullbackL2 (d:ℕ) : R493.ActualL2 (d*d) ≃ₗᵢ[ℂ] MatL2 d :=
  lpPullbackEquiv (matEuclideanMeas d) (matEuclidean_measurePreserving d)

/-- A genuine unitary Fourier transform on every full real matrix space,
transporting the independently proved actual Euclidean Schwartz completion. -/
def matFourierL2 (d:ℕ) : MatL2 d ≃ₗᵢ[ℂ] MatL2 d :=
  ((matPullbackL2 d).symm.trans (R493.actualFourierL2 (d*d))).trans (matPullbackL2 d)

def matFourierIntegral {d:ℕ} (f:RealMat d → ℂ) (ξ:RealMat d) : ℂ :=
  ∫ x : RealMat d,Complex.exp ((-2*Real.pi*matPairing x ξ:ℝ)*Complex.I)*f x

lemma matFourierIntegral_pullback {d:ℕ} (f:R493.DVec (d*d) → ℂ) (ξ:RealMat d) :
    matFourierIntegral (fun x=>f (matEuclidean d x)) ξ =
      𝓕 f (matEuclidean d ξ) := by
  rw [Real.fourier_eq']
  unfold matFourierIntegral
  have he (x:RealMat d) :
      Complex.exp ((-2*Real.pi*matPairing x ξ:ℝ)*Complex.I)*f (matEuclidean d x) =
      (fun a:R493.DVec (d*d)=>Complex.exp ((-2*Real.pi*⟪a,matEuclidean d ξ⟫:ℝ)*Complex.I)*f a) (matEuclidean d x) := by
    dsimp only
    rw [matEuclidean_inner]
  simp_rw [he]
  have hm : MeasurePreserving (matEuclideanMeas d) volume volume := matEuclidean_measurePreserving d
  have hh := hm.integral_comp'
    (fun a:R493.DVec (d*d)=>Complex.exp ((-2*Real.pi*⟪a,matEuclidean d ξ⟫:ℝ)*Complex.I)*f a)
  simpa [smul_eq_mul,matEuclideanMeas] using! hh

def matSchwartzEmbed {d:ℕ} (f:𝓢(R493.DVec (d*d),ℂ)) : MatL2 d :=
  matPullbackL2 d (R493.schwartzEmbed (d*d) f)

theorem matFourierL2_on_schwartz {d:ℕ} (f:𝓢(R493.DVec (d*d),ℂ)) :
    matFourierL2 d (matSchwartzEmbed f) =ᵐ[volume]
      matFourierIntegral (fun x=>f (matEuclidean d x)) := by
  have hE : matFourierL2 d (matSchwartzEmbed f) =
      matSchwartzEmbed (SchwartzMap.fourierTransformCLM ℂ f) := by
    unfold matFourierL2 matSchwartzEmbed
    simp only [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply,R493.actualFourierL2_on_schwartz]
  rw [hE]
  have h := lpPullbackEquiv_ae (matEuclideanMeas d) (matEuclidean_measurePreserving d)
    (R493.schwartzEmbed (d*d) (SchwartzMap.fourierTransformCLM ℂ f))
  have hcore := (SchwartzMap.coeFn_toLp (SchwartzMap.fourierTransformCLM ℂ f) (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume)
  have hc := (matEuclidean_measurePreserving d).quasiMeasurePreserving.ae hcore
  filter_upwards [h,hc] with ξ hξ hξ'
  change matSchwartzEmbed (SchwartzMap.fourierTransformCLM ℂ f) ξ = _
  rw [show matSchwartzEmbed (SchwartzMap.fourierTransformCLM ℂ f) ξ =
    R493.schwartzEmbed (d*d) (SchwartzMap.fourierTransformCLM ℂ f) (matEuclidean d ξ) from hξ]
  change ((SchwartzMap.fourierTransformCLM ℂ f).toLp 2 volume) (matEuclidean d ξ)=_
  rw [hξ',matFourierIntegral_pullback]
  rfl

end
end R407

end

/-! ## R407.ActualPartialFourier -/

@[expose] public section
namespace R407
open MeasureTheory Filter
open scoped ENNReal
noncomputable section

section CountedL2
variable {X I : Type*} [MeasurableSpace X] [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
variable (μ:Measure X) [SigmaFinite μ]

abbrev FiberFamily := lp (fun _ : I=>Lp ℂ 2 μ) 2
abbrev ProductL2 := Lp ℂ 2 (μ.prod (Measure.count:Measure I))

lemma actualLp2_energy {A : Type*} [MeasurableSpace A] {ν:Measure A} (f:Lp ℂ 2 ν) :
    ENNReal.ofReal (‖f‖^2)=∫⁻ x,‖f x‖ₑ^2 ∂ν := by
  rw [Lp.norm_def,←ENNReal.toReal_pow,ENNReal.ofReal_toReal (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top f))]
  rw [eLpNorm_eq_eLpNorm' (by norm_num:(2:ℝ≥0∞) ≠ 0) (by norm_num:(2:ℝ≥0∞) ≠ ⊤)
    (Lp.stronglyMeasurable f).aestronglyMeasurable]
  simp only [eLpNorm',ENNReal.toReal_ofNat]
  rw [←ENNReal.rpow_natCast _ 2,←ENNReal.rpow_mul]
  norm_num

lemma memLp2_of_energy {A : Type*} [MeasurableSpace A] {ν:Measure A} {f:A → ℂ}
    (hf:Measurable f) (he:∫⁻x,‖f x‖ₑ^2 ∂ν < ∞) : MemLp f 2 ν := by
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hf.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using he

lemma counted_ae_eq {f g:X×I → ℂ} (hf:Measurable f) (hg:Measurable g) :
    f=ᵐ[μ.prod (Measure.count:Measure I)] g ↔ ∀ i:I,(fun x=>f (x,i))=ᵐ[μ] fun x=>g (x,i) := by
  change (∀ᵐ p ∂μ.prod (Measure.count:Measure I),f p=g p) ↔ _
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hf hg),
    Measure.ae_ae_comm (p:=fun (x:X) (i:I)=>f (x,i)=g (x,i)) (measurableSet_eq_fun hf hg),Measure.ae_count_iff]
  rfl

def familyFun (f:FiberFamily (I:=I) μ) (p:X×I) : ℂ := f p.2 p.1
lemma familyFun_measurable (f:FiberFamily (I:=I) μ) : Measurable (familyFun μ f) :=
  measurable_from_prod_countable_left (fun i=>(Lp.stronglyMeasurable (f i)).measurable)

lemma familyFun_energy (f:FiberFamily (I:=I) μ) :
    ∫⁻ p,‖familyFun μ f p‖ₑ^2 ∂μ.prod Measure.count =
      ENNReal.ofReal (∑' i:I,‖f i‖^2) := by
  rw [lintegral_prod_symm _ ((familyFun_measurable μ f).enorm.pow_const 2).aemeasurable,lintegral_count]
  simp only [familyFun,←actualLp2_energy]
  rw [ENNReal.ofReal_tsum_of_nonneg]
  · intro i; positivity
  · simpa using (lp.memℓp f).summable (by norm_num : 0<(2:ℝ≥0∞).toReal)

lemma familyFun_memLp (f:FiberFamily (I:=I) μ) : MemLp (familyFun μ f) 2 (μ.prod Measure.count) :=
  memLp2_of_energy (familyFun_measurable μ f) (by rw [familyFun_energy];exact ENNReal.ofReal_lt_top)

def assembleCountL2 (f:FiberFamily (I:=I) μ) : ProductL2 (I:=I) μ :=
  (familyFun_memLp μ f).toLp (familyFun μ f)

lemma assembleCountL2_ae (f:FiberFamily (I:=I) μ) :
    (assembleCountL2 μ f : X×I → ℂ)=ᵐ[μ.prod Measure.count] familyFun μ f :=
  (familyFun_memLp μ f).coeFn_toLp

lemma assembleCountL2_norm (f:FiberFamily (I:=I) μ) :
    ‖assembleCountL2 μ f‖=‖f‖ := by
  have h : ENNReal.ofReal (‖assembleCountL2 μ f‖^2) =
      ENNReal.ofReal (∑' i:I,‖f i‖^2) := by
    rw [actualLp2_energy,←familyFun_energy μ f]
    exact lintegral_congr_ae ((assembleCountL2_ae μ f).mono (fun _ h=>by dsimp only at h ⊢; rw [h]))
  have hh := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal (tsum_nonneg (fun _=>sq_nonneg _))] at hh
  have hnorm : ‖f‖^2 = ∑' i:I,‖f i‖^2 := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0<(2:ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,←Real.sqrt_eq_rpow,Real.sq_sqrt (tsum_nonneg (fun _=>sq_nonneg _))]
  nlinarith [norm_nonneg (assembleCountL2 μ f),norm_nonneg f]

def assembleCountIso : FiberFamily (I:=I) μ →ₗᵢ[ℂ] ProductL2 (I:=I) μ where
  toFun := assembleCountL2 μ
  map_add' f g := by
    apply Lp.ext
    have h1 := assembleCountL2_ae μ (f+g)
    have h2 := assembleCountL2_ae μ f
    have h3 := assembleCountL2_ae μ g
    have h4 := Lp.coeFn_add (assembleCountL2 μ f) (assembleCountL2 μ g)
    have h5 : familyFun μ (f+g)=ᵐ[μ.prod Measure.count] fun p=>familyFun μ f p+familyFun μ g p := by
      apply (counted_ae_eq μ (familyFun_measurable μ (f+g)) ((familyFun_measurable μ f).add (familyFun_measurable μ g))).mpr
      intro i
      simp only [familyFun,lp.coeFn_add,Pi.add_apply]
      exact Lp.coeFn_add (f i) (g i)
    filter_upwards [h1,h2,h3,h4,h5] with p h1 h2 h3 h4 h5
    rw [h1,h5,h4]
    change familyFun μ f p+familyFun μ g p = assembleCountL2 μ f p+assembleCountL2 μ g p
    rw [h2,h3]
  map_smul' c f := by
    apply Lp.ext
    have h1 := assembleCountL2_ae μ (c•f)
    have h2 := assembleCountL2_ae μ f
    have h3 := Lp.coeFn_smul c (assembleCountL2 μ f)
    have h4 : familyFun μ (c•f)=ᵐ[μ.prod Measure.count] fun p=>c•familyFun μ f p := by
      apply (counted_ae_eq μ (familyFun_measurable μ (c•f)) ((familyFun_measurable μ f).const_smul c)).mpr
      intro i
      simp only [familyFun,lp.coeFn_smul,Pi.smul_apply]
      exact Lp.coeFn_smul c (f i)
    filter_upwards [h1,h2,h3,h4] with p h1 h2 h3 h4
    simp only [RingHom.id_apply]
    rw [h1,h4,h3]
    change c•familyFun μ f p = c•assembleCountL2 μ f p
    rw [h2]
  norm_map' := assembleCountL2_norm μ

lemma productEnergy_tsum (f:ProductL2 (I:=I) μ) :
    ∑' i:I,∫⁻ x,‖f (x,i)‖ₑ^2 ∂μ = ENNReal.ofReal (‖f‖^2) := by
  rw [actualLp2_energy,lintegral_prod_symm _ ((Lp.stronglyMeasurable f).measurable.enorm.pow_const 2).aemeasurable,lintegral_count]

lemma fiber_memLp (f:ProductL2 (I:=I) μ) (i:I) : MemLp (fun x=>f (x,i)) 2 μ := by
  apply memLp2_of_energy ((Lp.stronglyMeasurable f).measurable.comp measurable_prodMk_right)
  have h := ENNReal.le_tsum (f:=fun i:I=>∫⁻ x,‖f (x,i)‖ₑ^2 ∂μ) i
  rw [productEnergy_tsum μ f] at h
  exact h.trans_lt ENNReal.ofReal_lt_top

def fiberLp (f:ProductL2 (I:=I) μ) (i:I) : Lp ℂ 2 μ :=
  (fiber_memLp μ f i).toLp _

lemma fiberLp_ae (f:ProductL2 (I:=I) μ) (i:I) :
    (fiberLp μ f i:X → ℂ)=ᵐ[μ] fun x=>f (x,i) :=
  (fiber_memLp μ f i).coeFn_toLp

lemma fiberLp_energy (f:ProductL2 (I:=I) μ) :
    ∑' i:I,ENNReal.ofReal (‖fiberLp μ f i‖^2) = ENNReal.ofReal (‖f‖^2) := by
  rw [←productEnergy_tsum μ f]
  congr 1
  funext i
  rw [actualLp2_energy]
  exact lintegral_congr_ae ((fiberLp_ae μ f i).mono (fun _ h=>by dsimp only at h ⊢; rw [h]))

def fiberFamily (f:ProductL2 (I:=I) μ) : FiberFamily (I:=I) μ :=
  ⟨fiberLp μ f,memℓp_gen (by
    have h := ENNReal.summable_toReal (f:=fun i:I=>ENNReal.ofReal (‖fiberLp μ f i‖^2))
      (by rw [fiberLp_energy];exact ENNReal.ofReal_ne_top)
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofNat,Real.rpow_two] using h)⟩

lemma assembleCountIso_surjective : Function.Surjective (assembleCountIso (I:=I) μ) := by
  intro f
  refine ⟨fiberFamily μ f,?_⟩
  apply Lp.ext
  have h1 := assembleCountL2_ae μ (fiberFamily μ f)
  have h2 : familyFun μ (fiberFamily μ f)=ᵐ[μ.prod Measure.count] f := by
    apply (counted_ae_eq μ (familyFun_measurable μ _) (Lp.stronglyMeasurable f).measurable).mpr
    intro i
    exact fiberLp_ae μ f i
  exact h1.trans h2

def assembleCountEquiv : FiberFamily (I:=I) μ ≃ₗᵢ[ℂ] ProductL2 (I:=I) μ :=
  LinearIsometryEquiv.ofSurjective (assembleCountIso μ) (assembleCountIso_surjective μ)

end CountedL2

end
end R407

end

/-! ## R407.ActualFieldEnergy -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000

variable {Γ : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable (d:ℕ)

def fourierFiberIso : FiberFamily (I:=Γ) (volume:Measure (RealMat d)) →ₗᵢ[ℂ]
    FiberFamily (I:=Γ) (volume:Measure (RealMat d)) where
  toFun f := ⟨fun i=>matFourierL2 d (f i),memℓp_gen (by
    simp only [LinearIsometryEquiv.norm_map]
    exact (lp.memℓp f).summable (by norm_num : 0<(2:ℝ≥0∞).toReal))⟩
  map_add' f g := by
    apply lp.ext
    funext i
    change matFourierL2 d (f i+g i)=matFourierL2 d (f i)+matFourierL2 d (g i)
    exact (matFourierL2 d).map_add _ _
  map_smul' c f := by
    apply lp.ext
    funext i
    change matFourierL2 d (c•f i)=c•matFourierL2 d (f i)
    exact (matFourierL2 d).map_smul _ _
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow (by norm_num:0<(2:ℝ≥0∞).toReal),
      lp.norm_eq_tsum_rpow (by norm_num:0<(2:ℝ≥0∞).toReal)]
    have he : (∑' i:Γ, ‖matFourierL2 d (f i)‖^(2:ℝ≥0∞).toReal) =
        ∑' i:Γ, ‖f i‖^(2:ℝ≥0∞).toReal := by
      simp only [LinearIsometryEquiv.norm_map]
    change ((∑'i:Γ,‖matFourierL2 d (f i)‖^(2:ℝ≥0∞).toReal):ℝ)^(1/(2:ℝ≥0∞).toReal) =
      ((∑'i:Γ,‖f i‖^(2:ℝ≥0∞).toReal):ℝ)^(1/(2:ℝ≥0∞).toReal)
    rw [he]

lemma fourierFiberIso_surjective :
    Function.Surjective (fourierFiberIso (Γ:=Γ) d) := by
  intro f
  refine ⟨⟨fun i=>(matFourierL2 d).symm (f i),memℓp_gen (by
    simp only [LinearIsometryEquiv.norm_map]
    exact (lp.memℓp f).summable (by norm_num:0<(2:ℝ≥0∞).toReal))⟩,?_⟩
  apply lp.ext
  funext i
  change matFourierL2 d ((matFourierL2 d).symm (f i))=f i
  exact (matFourierL2 d).apply_symm_apply (f i)

def fourierFiberEquiv : FiberFamily (I:=Γ) (volume:Measure (RealMat d)) ≃ₗᵢ[ℂ]
    FiberFamily (I:=Γ) (volume:Measure (RealMat d)) :=
  LinearIsometryEquiv.ofSurjective (fourierFiberIso d) (fourierFiberIso_surjective d)

def partialFourierProduct :
    ProductL2 (I:=Γ) (volume:Measure (RealMat d)) ≃ₗᵢ[ℂ] ProductL2 (I:=Γ) (volume:Measure (RealMat d)) :=
  ((assembleCountEquiv (I:=Γ) (volume:Measure (RealMat d))).symm.trans (fourierFiberEquiv d)).trans
    (assembleCountEquiv (I:=Γ) volume)

lemma assemble_fiberFamily (f:ProductL2 (I:=Γ) (volume:Measure (RealMat d))) :
    assembleCountEquiv volume (fiberFamily volume f)=f := by
  apply Lp.ext
  have h1:=assembleCountL2_ae volume (fiberFamily volume f)
  have h2:familyFun volume (fiberFamily volume f)=ᵐ[(volume:Measure (RealMat d)).prod Measure.count] f := by
    apply (counted_ae_eq volume (familyFun_measurable volume _) (Lp.stronglyMeasurable f).measurable).mpr
    intro i
    exact fiberLp_ae volume f i
  exact h1.trans h2

def partialCoefficients (f:ProductL2 (I:=Γ) (volume:Measure (RealMat d))) (g:Γ) : MatL2 d :=
  matFourierL2 d (fiberLp volume f g)

theorem partialFourier_energy (f:ProductL2 (I:=Γ) (volume:Measure (RealMat d))) :
    ∑' g:Γ,∫⁻ ξ : RealMat d,‖partialCoefficients d f g ξ‖ₑ^2 ∂volume =
      ENNReal.ofReal (‖f‖^2) := by
  rw [←fiberLp_energy volume f]
  congr 1
  funext g
  rw [←actualLp2_energy,partialCoefficients,LinearIsometryEquiv.norm_map]

theorem partialFourierProduct_ae (f:ProductL2 (I:=Γ) (volume:Measure (RealMat d))) :
    (partialFourierProduct d f : (RealMat d×Γ) → ℂ)=ᵐ[(volume:Measure (RealMat d)).prod Measure.count]
      fun p=>partialCoefficients d f p.2 p.1 := by
  have he : (assembleCountEquiv (I:=Γ) (volume:Measure (RealMat d))).symm f=fiberFamily volume f := by
    apply (assembleCountEquiv _).injective
    rw [LinearIsometryEquiv.apply_symm_apply,assemble_fiberFamily]
  unfold partialFourierProduct
  simp only [LinearIsometryEquiv.trans_apply,he]
  have h := assembleCountL2_ae volume (fourierFiberEquiv d (fiberFamily volume f))
  change (assembleCountL2 volume (fourierFiberEquiv d (fiberFamily volume f)) :
    RealMat d×Γ → ℂ)=ᵐ[(volume:Measure (RealMat d)).prod Measure.count] _
  exact h

variable {d} (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ)
def realDualAct (g:Γ) (x:RealMat d) : RealMat d := fun i j=>betaAct (ρ g) x i j

lemma realDualAct_measurable (g:Γ) : Measurable (realDualAct ρ g) :=
  (betaAct_measurePreserving (ρ g)).measurable

def actualField (a:Γ → RealMat d → ℂ) (x:RealMat d) (t s:Γ) : ℂ :=
  a (t*s⁻¹) (realDualAct ρ t x)

/-- Actual full Lebesgue Plancherel identity for all measurable coefficient
families, with both countable matrix indices and no finite truncation. -/
theorem actual_field_energy (D:Set (RealMat d))
    (hdis:∀h:RealMat d → ℝ≥0∞,Measurable h → 
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
    (a:Γ → RealMat d → ℂ) (ha:∀g,Measurable (a g)) :
    ∫⁻ x in D,∑'t:Γ,∑'s:Γ,‖actualField ρ a x t s‖ₑ^2 ∂volume =
      ∑' g:Γ,∫⁻ξ,‖a g ξ‖ₑ^2 ∂volume := by
  have hr (x:RealMat d) (t:Γ) :
      (∑'s:Γ,‖actualField ρ a x t s‖ₑ^2) =
      ∑'g:Γ,‖a g (realDualAct ρ t x)‖ₑ^2 := by
    let e:Γ≃Γ:=⟨fun s=>t*s⁻¹,fun g=>g⁻¹*t,by intro s;group,by intro g;group⟩
    exact e.tsum_eq (fun g=>‖a g (realDualAct ρ t x)‖ₑ^2)
  have hcomm (x:RealMat d) : (∑'t:Γ,∑'g:Γ,‖a g (realDualAct ρ t x)‖ₑ^2) =
      ∑'g:Γ,∑'t:Γ,‖a g (realDualAct ρ t x)‖ₑ^2 := ENNReal.tsum_comm
  simp_rw [hr,hcomm]
  -- exchange t and g under the integral
  rw [lintegral_tsum]
  · congr 1
    funext g
    exact (hdis (fun ξ=>‖a g ξ‖ₑ^2) ((ha g).enorm.pow_const 2)).symm
  · intro g
    exact (Measurable.tsum (fun t=>((ha g).comp (realDualAct_measurable ρ t)).enorm.pow_const 2)).aemeasurable

theorem actual_Plancherel_field
    (D:Set (RealMat d)) (hdis:∀h:RealMat d → ℝ≥0∞,Measurable h → 
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
    (f:ProductL2 (I:=Γ) (volume:Measure (RealMat d))) :
    ∫⁻ x in D,∑'t:Γ,∑'s:Γ,‖actualField ρ (fun g=>partialCoefficients d f g) x t s‖ₑ^2 ∂volume =
      ENNReal.ofReal (‖f‖^2) := by
  rw [actual_field_energy ρ D hdis (fun g=>partialCoefficients d f g)
    (fun g=>(Lp.stronglyMeasurable (partialCoefficients d f g)).measurable)]
  exact partialFourier_energy d f

end
end R407

end

/-! ## R407.ActualMeasuredField -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section

variable {Γ : Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ →* Matrix.SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

def actualHaarToProduct : HaarHilbert (actualHaar ρ) ≃ₗᵢ[ℂ]
    ProductL2 (I:=Γ) (volume:Measure (RealMat d)) :=
  (lpPullbackEquiv (actualGMeasEquiv ρ) (actualHaar_coords ρ)).symm

def actualGroupPartialFourier : HaarHilbert (actualHaar ρ) ≃ₗᵢ[ℂ]
    ProductL2 (I:=Γ) (volume:Measure (RealMat d)) :=
  (actualHaarToProduct ρ).trans (partialFourierProduct d)

theorem actualGroupPartialFourier_ae (f:HaarHilbert (actualHaar ρ)) :
    (actualGroupPartialFourier ρ f : RealMat d×Γ → ℂ)=ᵐ[(volume:Measure (RealMat d)).prod Measure.count]
      fun p=>partialCoefficients d (actualHaarToProduct ρ f) p.2 p.1 :=
  partialFourierProduct_ae d (actualHaarToProduct ρ f)

/-- No conditional domain or energy hypothesis remains: the actual Haar
Hilbert norm is exactly the integrated square of the actual Fourier field
entries over a positive Borel fundamental domain. This is the group-level
version of Equation (3.4) of the paper, on all actual Haar L² vectors. -/
theorem actual_Haar_Plancherel_field (hρ:Function.Injective ρ)
    [DiscreteTopology (Set.range (matRep ρ))] :
    ∃D:Set (RealMat d),MeasurableSet D ∧ D ⊆ nonsingular d ∧
      0 < (volume:Measure (RealMat d)) D ∧
      (∀x ∈ nonsingular d,∃! p:D×Γ,realDualAct ρ p.2 p.1.val=x) ∧
      ∀f:HaarHilbert (actualHaar ρ),
        ∫⁻ x in D,∑'t:Γ,∑'s:Γ,‖actualField ρ
          (fun g=>partialCoefficients d (actualHaarToProduct ρ f) g) x t s‖ₑ^2 ∂volume =
        ENNReal.ofReal (‖f‖^2) := by
  obtain ⟨D,hD,hDX,hpos,hU,hdis⟩ := actual_dual_domain_exists ρ hρ
  refine ⟨D,hD,hDX,hpos,hU,?_⟩
  intro f
  rw [actual_Plancherel_field ρ D hdis (actualHaarToProduct ρ f),LinearIsometryEquiv.norm_map]

end
end R407

end

/-! ## R407.ActualFourierCovariance -/

@[expose] public section
namespace R407
open MeasureTheory Matrix
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {d:ℕ} {Γ:Type*} [Group Γ]
variable (ρ:Γ →* Matrix.SpecialLinearGroup (Fin d) ℝ)

lemma matPairing_add_left (v w ξ:RealMat d) :
    matPairing (v+w) ξ=matPairing v ξ+matPairing w ξ := by
  rw [← matEuclidean_inner,← matEuclidean_inner,← matEuclidean_inner,map_add,inner_add_left]

def affineMat (v:RealMat d) (g:Γ) : RealMat d ≃ᵐ RealMat d where
  toFun w := v+matrixAction ρ g w
  invFun w := matrixAction ρ g⁻¹ (w-v)
  left_inv w := by
    change matrixAction ρ g⁻¹ (v+matrixAction ρ g w-v)=w
    rw [add_sub_cancel_left,←matrixAction_mul,inv_mul_cancel,matrixAction_one]
  right_inv w := by
    change v+matrixAction ρ g (matrixAction ρ g⁻¹ (w-v))=w
    rw [←matrixAction_mul,mul_inv_cancel,matrixAction_one,add_sub_cancel]
  measurable_toFun := (continuous_const.add (matrixAction_cont ρ g)).measurable
  measurable_invFun := (matrixAction_cont ρ g⁻¹).measurable.comp (continuous_id.sub continuous_const).measurable

lemma affineMat_preserving (v:RealMat d) (g:Γ) :
    MeasurePreserving (affineMat ρ v g) volume volume := by
  haveI : (volume : Measure (RealMat d)).IsAddHaarMeasure := by
    change (volume : Measure (Fin d → Fin d → ℝ)).IsAddHaarMeasure
    rw [volume_pi]
    letI : (volume : Measure (Fin d → ℝ)).IsAddHaarMeasure := by rw [volume_pi]; infer_instance
    infer_instance
  exact (measurePreserving_add_left volume v).comp (matrixAction_measurePreserving ρ g)

def matChar (v ξ:RealMat d) : ℂ :=
  Complex.exp ((-2*Real.pi*matPairing v ξ:ℝ)*Complex.I)

lemma matChar_norm (v ξ:RealMat d) : ‖matChar v ξ‖=1 := by
  simp [matChar,Complex.norm_exp]

lemma matChar_affine (v w ξ:RealMat d) (g:Γ) :
    matChar (affineMat ρ v g w) ξ =
      matChar v ξ * matChar w (realDualAct ρ g⁻¹ ξ) := by
  change matChar (v+matrixAction ρ g w) ξ=_
  have h : matPairing (matrixAction ρ g w) ξ=matPairing w (realDualAct ρ g⁻¹ ξ) := by
    unfold matrixAction realDualAct
    rw [map_inv]
    exact matPairing_alphaAct_betaAct (ρ g) w ξ
  unfold matChar
  rw [matPairing_add_left,h,←Complex.exp_add]
  push_cast
  ring_nf

/-- Actual Fourier change of variables on every physical fiber, using the
genuine Lebesgue-preserving affine map. This proves the pointwise integral
covariance in §3 independently of an L² multiplier or norm assumption. -/
theorem actual_fourier_affine (f:RealMat d → ℂ) (v ξ:RealMat d) (g:Γ) :
    matFourierIntegral (f ∘ (affineMat ρ v g).symm) ξ =
      matChar v ξ * matFourierIntegral f (realDualAct ρ g⁻¹ ξ) := by
  unfold matFourierIntegral
  change ∫ x,matChar x ξ*f ((affineMat ρ v g).symm x) = _
  let F : RealMat d → ℂ := fun x=>matChar x ξ*f ((affineMat ρ v g).symm x)
  have hi := (affineMat_preserving ρ v g).integral_comp' F
  rw [←show ∫ x,F x = _ from rfl,←hi]
  change (∫ w,matChar (affineMat ρ v g w) ξ * f ((affineMat ρ v g).symm (affineMat ρ v g w))) = _
  simp_rw [MeasurableEquiv.symm_apply_apply,matChar_affine]
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  simp only [matChar,mul_assoc]

end
end R407

end

/-! ## R407.ActualCoefficientRecovery -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix Function
open scoped ENNReal
noncomputable section
open Classical
set_option maxHeartbeats 1000000

variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ)

def recoveredCoeff {D:Set (RealMat d)} (e:D×Γ ≃ᵐ nonsingular d)
    (Y:RealMat d → Γ → Γ → ℂ) (g:Γ) (ξ:RealMat d) : ℂ :=
  if h:ξ∈nonsingular d then
    let p:=e.symm ⟨ξ,h⟩
    Y p.1.val p.2 (g⁻¹*p.2)
  else 0

lemma recoveredCoeff_measurable {D:Set (RealMat d)} (e:D×Γ ≃ᵐ nonsingular d)
    (Y:RealMat d → Γ → Γ → ℂ) (hY:∀t s,Measurable (fun x=>Y x t s)) (g:Γ) :
    Measurable (recoveredCoeff e Y g) := by
  have h : Measurable (fun p:D×Γ=>Y p.1.val p.2 (g⁻¹*p.2)) := by
    apply measurable_from_prod_countable_left
    intro t
    exact (hY t (g⁻¹*t)).comp measurable_subtype_coe
  exact Measurable.dite (h.comp e.symm.measurable) measurable_const (measurableSet_det_ne d)

lemma recoveredCoeff_exact {D:Set (RealMat d)} (e:D×Γ ≃ᵐ nonsingular d)
    (he:∀p:D×Γ,(e p).val=realDualAct ρ p.2 p.1.val)
    (Y:RealMat d → Γ → Γ → ℂ) (x:D) (t s:Γ) :
    actualField ρ (recoveredCoeff e Y) x.val t s=Y x.val t s := by
  unfold actualField
  rw [←he (x,t)]
  unfold recoveredCoeff
  rw [dif_pos (e (x,t)).property]
  change Y (e.symm (e (x,t))).1.val (e.symm (e (x,t))).2
     ((t*s⁻¹)⁻¹*(e.symm (e (x,t))).2)=_
  rw [MeasurableEquiv.symm_apply_apply]
  have ht : (t*s⁻¹)⁻¹*t=s := by group
  simp only [ht]

variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

/-- Recovery for every measurable square-integrable countable matrix field.
No finite-dimensional surrogate, artificial Fourier norm, or coefficient
inversion postulate appears. Stronger than the finite matrix core in §3.1. -/
theorem actual_coefficient_recovery {D:Set (RealMat d)} (hD:MeasurableSet D)
    (e:D×Γ ≃ᵐ nonsingular d)
    (he:∀p:D×Γ,(e p).val=realDualAct ρ p.2 p.1.val)
    (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
    (Y:RealMat d→Γ→Γ→ℂ) (hY:∀t s,Measurable (fun x=>Y x t s))
    (hE:∫⁻x in D,∑'t:Γ,∑'s:Γ,‖Y x t s‖ₑ^2 ∂volume<∞) :
    ∃f:HaarHilbert (actualHaar ρ), ∀t s:Γ,
      (fun x=>actualField ρ (fun g=>partialCoefficients d (actualHaarToProduct ρ f) g) x t s)
        =ᵐ[volume.restrict D] (fun x=>Y x t s) := by
  let a:=recoveredCoeff e Y
  have ha:∀g,Measurable (a g):=recoveredCoeff_measurable e Y hY
  have hexact:∀x∈D,∀t s,actualField ρ a x t s=Y x t s :=
    fun x hx t s=>recoveredCoeff_exact ρ e he Y ⟨x,hx⟩ t s
  have hfin:∑'g:Γ,∫⁻ ξ,‖a g ξ‖ₑ^2 ∂volume<∞ := by
    rw [←actual_field_energy ρ D hdis a ha]
    have hEq:(∫⁻x in D,∑'t:Γ,∑'s:Γ,‖actualField ρ a x t s‖ₑ^2 ∂volume)=
         ∫⁻x in D,∑'t:Γ,∑'s:Γ,‖Y x t s‖ₑ^2 ∂volume := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hD] with x hx
      simp_rw [hexact x hx]
    rwa [hEq]
  let A:RealMat d×Γ → ℂ:=fun p=>a p.2 p.1
  have hA:Measurable A := measurable_from_prod_countable_left ha
  have hAenergy:∫⁻p,‖A p‖ₑ^2 ∂((volume:Measure (RealMat d)).prod Measure.count)<∞ := by
    rw [lintegral_prod_symm _ (hA.enorm.pow_const 2).aemeasurable,lintegral_count]
    exact hfin
  let hmem:=memLp2_of_energy hA hAenergy
  let U:=actualGroupPartialFourier ρ
  let f:=U.symm (hmem.toLp A)
  have heA:(U f:RealMat d×Γ → ℂ)=ᵐ[(volume:Measure (RealMat d)).prod Measure.count] A := by
    change (U (U.symm (hmem.toLp A)):RealMat d×Γ → ℂ)=ᵐ[_] A
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hmem.coeFn_toLp
  have hcoeff:∀g:Γ,(partialCoefficients d (actualHaarToProduct ρ f) g:RealMat d→ℂ)=ᵐ[volume] a g := by
    have h := (actualGroupPartialFourier_ae ρ f).symm.trans heA
    exact (counted_ae_eq volume
      (measurable_from_prod_countable_left (fun g=>(Lp.stronglyMeasurable (partialCoefficients d (actualHaarToProduct ρ f) g)).measurable))
      hA).mp h
  refine ⟨f,fun t s=>?_⟩
  have hp:MeasurePreserving (realDualAct ρ t) volume volume:=betaAct_measurePreserving (ρ t)
  have ht:=hp.quasiMeasurePreserving.ae (hcoeff (t*s⁻¹))
  have htr := ae_mono (Measure.restrict_le_self (μ:=(volume:Measure (RealMat d))) (s:=D)) ht
  filter_upwards [htr,ae_restrict_mem hD] with x hx hxD
  change partialCoefficients d (actualHaarToProduct ρ f) (t*s⁻¹) (realDualAct ρ t x) = Y x t s
  rw [show partialCoefficients d (actualHaarToProduct ρ f) (t*s⁻¹) (realDualAct ρ t x) =
      a (t*s⁻¹) (realDualAct ρ t x) from hx]
  exact hexact x hxD t s

/-- The full Borel inverse for actual Haar Plancherel fields. The domain
is selected by the genuine closed-discrete action rather than supplied
as an extra substantive assumption. -/
theorem actual_all_field_recovery (hρ:Function.Injective ρ)
    [DiscreteTopology (Set.range (matRep ρ))] :
    ∃D:Set (RealMat d), MeasurableSet D ∧ D ⊆ nonsingular d ∧
      0 < (volume:Measure (RealMat d)) D ∧
      (∀f:HaarHilbert (actualHaar ρ),
        ∫⁻x in D,∑'t:Γ,∑'s:Γ,‖actualField ρ
          (fun g=>partialCoefficients d (actualHaarToProduct ρ f) g) x t s‖ₑ^2 ∂volume =
        ENNReal.ofReal (‖f‖^2)) ∧
      (∀Y:RealMat d→Γ→Γ→ℂ, (∀t s,Measurable (fun x=>Y x t s)) →
        (∫⁻x in D,∑'t:Γ,∑'s:Γ,‖Y x t s‖ₑ^2 ∂volume<∞) →
        ∃f:HaarHilbert (actualHaar ρ),∀t s:Γ,
          (fun x=>actualField ρ (fun g=>partialCoefficients d (actualHaarToProduct ρ f) g) x t s)
            =ᵐ[volume.restrict D] (fun x=>Y x t s)) := by
  obtain ⟨D,hD,hDX,hpos,hU,hdis⟩:=actual_dual_domain_exists ρ hρ
  have hU' : ∀x∈nonsingular d,∃! p:D×Γ,orbitMap (dualRep ρ) D p=x := by
    simpa only [orbitMap,dualRep_act_eq] using! hU
  let v := Equiv.ofBijective _ (orbitMap_bijective (dualRep ρ) D hDX hU')
  have hv : ∀p:D×Γ,(v p : nonsingular d).val=realDualAct ρ p.2 p.1.val := by
    intro p
    exact dualRep_act_eq ρ p.2 p.1.val
  have hvm : Measurable v := by
    apply Measurable.subtype_mk
    apply measurable_from_prod_countable_left
    intro t
    simpa only [orbitMap,dualRep_act_eq,Function.comp_def,realDualAct] using! (realDualAct_measurable ρ t).comp measurable_subtype_coe
  letI : SecondCountableTopology Γ := DiscreteTopology.secondCountableTopology_of_countable
  letI : StandardBorelSpace D := hD.standardBorel
  letI : StandardBorelSpace (nonsingular d) := (measurableSet_det_ne d).standardBorel
  let e : D×Γ ≃ᵐ nonsingular d := ⟨v,hvm,by
    rw [← (hvm.measurableEmbedding v.injective).measurable_comp_iff]
    convert measurable_id
    funext x
    exact v.apply_symm_apply x⟩
  refine ⟨D,hD,hDX,hpos,fun f=>?_,fun Y hY hE=>actual_coefficient_recovery ρ hD e hv hdis Y hY hE⟩
  rw [actual_Plancherel_field ρ D hdis (actualHaarToProduct ρ f),LinearIsometryEquiv.norm_map]

end
end R407

end

/-! ## R407.ActualBoundedMul -/

@[expose] public section
namespace R407
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 800000

section Generic
variable {X:Type*} [MeasurableSpace X] {μ:Measure X}
variable (b:X→ℂ) (hb:Measurable b) {C:ℝ} (hC:∀x,‖b x‖≤C)

include hb hC in
lemma boundedMul_memLp (f:Lp ℂ 2 μ) : MemLp (fun x=>b x*f x) 2 μ := by
  apply (Lp.memLp f).of_le_mul (c:=C) ((hb.mul (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable)
  filter_upwards with x
  change ‖b x * f x‖ ≤ C * ‖f x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

def boundedMulL2 (f:Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (boundedMul_memLp b hb hC f).toLp _

lemma boundedMulL2_ae (f:Lp ℂ 2 μ) :
    (boundedMulL2 b hb hC f:X→ℂ)=ᵐ[μ] fun x=>b x*f x :=
  (boundedMul_memLp b hb hC f).coeFn_toLp

def boundedMulLin : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun:=boundedMulL2 b hb hC
  map_add' f g := by
    apply Lp.ext
    filter_upwards [boundedMulL2_ae b hb hC (f+g),boundedMulL2_ae b hb hC f,
      boundedMulL2_ae b hb hC g,Lp.coeFn_add f g,
      Lp.coeFn_add (boundedMulL2 b hb hC f) (boundedMulL2 b hb hC g)] with x h1 h2 h3 h4 h5
    change boundedMulL2 b hb hC (f+g) x=(boundedMulL2 b hb hC f+boundedMulL2 b hb hC g) x
    rw [h1,h4,h5]
    change b x*(f x+g x)=boundedMulL2 b hb hC f x+boundedMulL2 b hb hC g x
    rw [h2,h3,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [boundedMulL2_ae b hb hC (c•f),boundedMulL2_ae b hb hC f,
      Lp.coeFn_smul c f,Lp.coeFn_smul c (boundedMulL2 b hb hC f)] with x h1 h2 h3 h4
    change boundedMulL2 b hb hC (c•f) x=(c•boundedMulL2 b hb hC f) x
    rw [h1,h3,h4]
    change b x*(c*f x)=c*boundedMulL2 b hb hC f x
    rw [h2]
    ring

lemma boundedMul_norm (f:Lp ℂ 2 μ) :
    ‖boundedMulLin b hb hC f‖≤C*‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [boundedMulL2_ae b hb hC f] with x hx
  change ‖boundedMulL2 b hb hC f x‖≤C*‖f x‖
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

def boundedMulOp : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (boundedMulLin b hb hC).mkContinuous C (boundedMul_norm b hb hC)

lemma boundedMulOp_ae (f:Lp ℂ 2 μ) :
    (boundedMulOp b hb hC f:X→ℂ)=ᵐ[μ] fun x=>b x*f x :=
  boundedMulL2_ae b hb hC f

theorem boundedMulOp_norm (hunit:∀x,‖b x‖=1) (f:Lp ℂ 2 μ) :
    ‖boundedMulOp b hb hC f‖=‖f‖ := by
  have h : (∫⁻x,‖boundedMulOp b hb hC f x‖ₑ^2 ∂μ)=∫⁻x,‖f x‖ₑ^2 ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [boundedMulOp_ae b hb hC f] with x hx
    change ‖boundedMulOp b hb hC f x‖ₑ^2=_
    rw [hx,enorm_mul]
    have he : ‖b x‖ₑ=1 := by rw [←ofReal_norm,hunit]; simp
    rw [he,one_mul]
  rw [←actualLp2_energy,←actualLp2_energy] at h
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal (sq_nonneg _)] at h'
  nlinarith [norm_nonneg (boundedMulOp b hb hC f),norm_nonneg f]

end Generic
end
end R407

end

/-! ## R407.ActualAffineSchwartz -/

@[expose] public section
namespace R407
open MeasureTheory Filter Matrix
open scoped ENNReal NNReal SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

section Generic
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma affine_temperate (L:E ≃L[ℝ] E) (c:E) :
    (fun x=>L (x-c)).HasTemperateGrowth := by
  have hD (x:E) : HasFDerivAt (fun y=>L (y-c)) L.toContinuousLinearMap x := by
    change HasFDerivAt ((L:E→E) ∘ fun y=>y-c) L.toContinuousLinearMap x
    simpa only [ContinuousLinearMap.comp_id,Function.id_def] using! (L.toContinuousLinearMap.hasFDerivAt (x:=x-c)).comp x ((hasFDerivAt_id x).sub_const c)
  have he : fderiv ℝ (fun x=>L (x-c))=fun _=>L.toContinuousLinearMap := by
    funext x
    exact (hD x).fderiv
  apply Function.HasTemperateGrowth.of_fderiv (by rw [he];exact Function.HasTemperateGrowth.const _) (fun x=>(hD x).differentiableAt)
    (k:=1) (C:=‖L.toContinuousLinearMap‖*(1+‖c‖))
  intro x
  simp only [pow_one]
  refine (L.toContinuousLinearMap.le_opNorm (x-c)).trans ?_
  have hn:=norm_sub_le x c
  have h : ‖x-c‖≤(1+‖c‖)*(1+‖x‖) := by nlinarith [mul_nonneg (norm_nonneg c) (norm_nonneg x),norm_nonneg c,norm_nonneg x]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

lemma affine_antilip (L:E ≃L[ℝ] E) (c:E) :
    ∃K:ℝ≥0,AntilipschitzWith K (fun x=>L (x-c)) := by
  refine ⟨‖L.symm.toContinuousLinearMap‖₊,?_⟩
  intro x y
  simpa only [edist_dist,dist_sub_right] using L.antilipschitz (x-c) (y-c)

end Generic

variable {Γ:Type*} [Group Γ] {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)

def matLinearAction (g:Γ) : RealMat d ≃ₗ[ℝ] RealMat d where
  toFun:=matrixAction ρ g
  invFun:=matrixAction ρ g⁻¹
  left_inv x:=by rw [←matrixAction_mul,inv_mul_cancel,matrixAction_one]
  right_inv x:=by rw [←matrixAction_mul,mul_inv_cancel,matrixAction_one]
  map_add' x y:=by
    change alphaAct (ρ g) (x+y)=alphaAct (ρ g) x+alphaAct (ρ g) y
    exact Matrix.mul_add _ _ _
  map_smul' c x:=by
    change alphaAct (ρ g) (c•x)=c•alphaAct (ρ g) x
    unfold alphaAct
    exact Matrix.mul_smul _ _ _

def matEuclideanAction (g:Γ) : R493.DVec (d*d) ≃L[ℝ] R493.DVec (d*d) :=
  (((matEuclidean d).symm.trans (matLinearAction ρ g)).trans (matEuclidean d)).toContinuousLinearEquiv

lemma matEuclideanAction_apply (g:Γ) (x:RealMat d) :
    matEuclideanAction ρ g (matEuclidean d x)=matEuclidean d (matrixAction ρ g x) := by
  change matEuclidean d (matrixAction ρ g ((matEuclidean d).symm (matEuclidean d x)))=_
  rw [LinearEquiv.symm_apply_apply]

def affineSchwartz (g:Γ) (v:RealMat d) (f:𝓢(R493.DVec (d*d),ℂ)) :
    𝓢(R493.DVec (d*d),ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ
    (affine_temperate (matEuclideanAction ρ g⁻¹) (matEuclidean d v))
    (affine_antilip (matEuclideanAction ρ g⁻¹) (matEuclidean d v)).choose_spec f

lemma affineSchwartz_apply (g:Γ) (v x:RealMat d) (f:𝓢(R493.DVec (d*d),ℂ)) :
    affineSchwartz ρ g v f (matEuclidean d x)=f (matEuclidean d ((affineMat ρ v g).symm x)) := by
  change f (matEuclideanAction ρ g⁻¹ (matEuclidean d x-matEuclidean d v))=_
  rw [←map_sub,matEuclideanAction_apply]
  rfl

lemma matSchwartzEmbed_ae (f:𝓢(R493.DVec (d*d),ℂ)) :
    (matSchwartzEmbed f:RealMat d→ℂ)=ᵐ[volume] fun x=>f (matEuclidean d x) := by
  have h1:=lpPullbackEquiv_ae (matEuclideanMeas d) (matEuclidean_measurePreserving d) (R493.schwartzEmbed (d*d) f)
  have h2:=(matEuclidean_measurePreserving d).quasiMeasurePreserving.ae (SchwartzMap.coeFn_toLp f (by norm_num : (2 : ℝ≥0∞) ≠ 0) volume)
  exact h1.trans h2

lemma matSchwartzEmbed_dense : DenseRange (matSchwartzEmbed (d:=d)) := by
  have h1 : DenseRange (fun f:𝓢(R493.DVec (d*d),ℂ)=>R493.schwartzEmbed (d*d) f) :=
    R493.actualSchwartz_dense
  exact (matPullbackL2 d).surjective.denseRange.comp h1 (matPullbackL2 d).continuous

lemma physicalAffine_on_schwartz (g:Γ) (v:RealMat d) (f:𝓢(R493.DVec (d*d),ℂ)) :
    lpPullbackEquiv (affineMat ρ v g).symm ((affineMat_preserving ρ v g).symm (affineMat ρ v g)) (matSchwartzEmbed f) =
    matSchwartzEmbed (affineSchwartz ρ g v f) := by
  have h1:=lpPullbackEquiv_ae (affineMat ρ v g).symm ((affineMat_preserving ρ v g).symm (affineMat ρ v g)) (matSchwartzEmbed f)
  have h2:=((affineMat_preserving ρ v g).symm (affineMat ρ v g)).quasiMeasurePreserving.ae (matSchwartzEmbed_ae f)
  apply Lp.ext
  filter_upwards [h1,h2,matSchwartzEmbed_ae (affineSchwartz ρ g v f)] with x hx1 hx2 hx3
  rw [hx1,hx2,hx3,affineSchwartz_apply]

end
end R407

end

/-! ## R407.ActualScalarCovariance -/

@[expose] public section
namespace R407
open MeasureTheory Filter Matrix
open scoped ENNReal SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

variable {Γ:Type*} [Group Γ] {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)

lemma matChar_cont (v:RealMat d) : Continuous (matChar v) := by
  have hpair : Continuous (fun ξ:RealMat d=>matPairing v ξ) := by
    simp_rw [←matEuclidean_inner]
    exact continuous_const.inner (matEuclidean d).toContinuousLinearEquiv.continuous
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul hpair)).mul continuous_const)

def frequencyBeta (g:Γ) : RealMat d ≃ᵐ RealMat d :=
  affineMat (dualRep ρ) 0 g⁻¹

lemma frequencyBeta_apply (g:Γ) (ξ:RealMat d) :
    frequencyBeta ρ g ξ=realDualAct ρ g⁻¹ ξ := by
  change 0+matrixAction (dualRep ρ) g⁻¹ ξ=_
  rw [zero_add,dualRep_act_eq]
  rfl

lemma frequencyBeta_preserving (g:Γ) :
    MeasurePreserving (frequencyBeta ρ g) volume volume :=
  affineMat_preserving (dualRep ρ) 0 g⁻¹

def scalarPhysicalAffine (v:RealMat d) (g:Γ) : MatL2 d ≃ₗᵢ[ℂ] MatL2 d :=
  lpPullbackEquiv (affineMat ρ v g).symm ((affineMat_preserving ρ v g).symm (affineMat ρ v g))

def scalarFrequencyAffine (v:RealMat d) (g:Γ) : MatL2 d →L[ℂ] MatL2 d :=
  (boundedMulOp (matChar v) (matChar_cont v).measurable (fun ξ=>(matChar_norm v ξ).le)).comp
    (lpPullbackEquiv (frequencyBeta ρ g) (frequencyBeta_preserving ρ g)).toContinuousLinearEquiv.toContinuousLinearMap

lemma scalarFrequencyAffine_ae (v:RealMat d) (g:Γ) (f:MatL2 d) :
    (scalarFrequencyAffine ρ v g f:RealMat d→ℂ)=ᵐ[volume]
      fun ξ=>matChar v ξ*f (realDualAct ρ g⁻¹ ξ) := by
  let U:=lpPullbackEquiv (frequencyBeta ρ g) (frequencyBeta_preserving ρ g)
  have hu := lpPullbackEquiv_ae (frequencyBeta ρ g) (frequencyBeta_preserving ρ g) f
  have hb := boundedMulOp_ae (matChar v) (matChar_cont v).measurable (fun ξ=>(matChar_norm v ξ).le) (U f)
  filter_upwards [hu,hb] with ξ h1 h2
  change boundedMulOp (matChar v) (matChar_cont v).measurable (fun ξ=>(matChar_norm v ξ).le) (U f) ξ=_
  rw [h2,h1,frequencyBeta_apply]

lemma scalarCovariance_on_schwartz (v:RealMat d) (g:Γ) (f:𝓢(R493.DVec (d*d),ℂ)) :
    matFourierL2 d (scalarPhysicalAffine ρ v g (matSchwartzEmbed f)) =
      scalarFrequencyAffine ρ v g (matFourierL2 d (matSchwartzEmbed f)) := by
  rw [show scalarPhysicalAffine ρ v g (matSchwartzEmbed f)=matSchwartzEmbed (affineSchwartz ρ g v f)
    from physicalAffine_on_schwartz ρ g v f]
  apply Lp.ext
  have h1 := matFourierL2_on_schwartz (affineSchwartz ρ g v f)
  have h2 := scalarFrequencyAffine_ae ρ v g (matFourierL2 d (matSchwartzEmbed f))
  have h3 := (betaAct_measurePreserving (ρ g⁻¹)).quasiMeasurePreserving.ae (matFourierL2_on_schwartz f)
  filter_upwards [h1,h2,h3] with ξ hx1 hx2 hx3
  change matFourierL2 d (matSchwartzEmbed f) (realDualAct ρ g⁻¹ ξ)=matFourierIntegral (fun x=>f (matEuclidean d x)) (realDualAct ρ g⁻¹ ξ) at hx3
  rw [hx1,hx2,hx3]
  have he : (fun x=>affineSchwartz ρ g v f (matEuclidean d x)) =
    (fun x=>f (matEuclidean d x)) ∘ (affineMat ρ v g).symm := by
    funext x
    exact affineSchwartz_apply ρ g v x f
  rw [he]
  exact actual_fourier_affine ρ (fun x=>f (matEuclidean d x)) v ξ g

/-- Actual L² Fourier conjugation of every determinant-one affine change
of physical coordinates, extended from the proved Schwartz integral identity
by genuine dense range and continuity. -/
theorem scalarFourier_covariance (v:RealMat d) (g:Γ) (f:MatL2 d) :
    matFourierL2 d (scalarPhysicalAffine ρ v g f) =
      scalarFrequencyAffine ρ v g (matFourierL2 d f) := by
  have h := matSchwartzEmbed_dense (d:=d)
  exact congrFun (h.equalizer ((matFourierL2 d).continuous.comp (scalarPhysicalAffine ρ v g).continuous)
    ((scalarFrequencyAffine ρ v g).continuous.comp (matFourierL2 d).continuous)
    (funext (fun s=>scalarCovariance_on_schwartz ρ v g s))) f

end
end R407

end

/-! ## R407.ActualRegularFourier -/

@[expose] public section
namespace R407
open MeasureTheory Filter Matrix
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000

variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

local instance : (actualHaar ρ).IsMulLeftInvariant := (actualHaar_both_invariant ρ).1
local instance : MeasurableMul (ActualG ρ) := ⟨fun g=>(continuous_const.mul continuous_id).measurable,fun g=>(continuous_id.mul continuous_const).measurable⟩

lemma actualHaarToProduct_ae (f:HaarHilbert (actualHaar ρ)) :
    (actualHaarToProduct ρ f:RealMat d×Γ→ℂ)=ᵐ[volume.prod Measure.count] fun p=>f ((actualGMeasEquiv ρ).symm p) := by
  let e:=actualGMeasEquiv ρ
  have h := lpPullbackEquiv_ae e (actualHaar_coords ρ) (actualHaarToProduct ρ f)
  have hident:lpPullbackEquiv e (actualHaar_coords ρ) (actualHaarToProduct ρ f)=f :=
    LinearIsometryEquiv.apply_symm_apply _ _
  rw [hident] at h
  have he := (actualHaar_coords ρ).symm e
  filter_upwards [he.quasiMeasurePreserving.ae h] with p hp
  change f (e.symm p)=actualHaarToProduct ρ f (e (e.symm p)) at hp
  rw [MeasurableEquiv.apply_symm_apply] at hp
  exact hp.symm

lemma physRegCoords_measurePreserving (v:RealMat d) (g:Γ) :
    MeasurePreserving (fun p:RealMat d×Γ=>((affineMat ρ v g).symm p.1,g⁻¹*p.2))
      ((volume:Measure (RealMat d)).prod Measure.count) (volume.prod Measure.count) := by
  letI : MeasurableMul Γ := ⟨fun _=>measurable_of_countable _,fun _=>measurable_of_countable _⟩
  exact ((affineMat_preserving ρ v g).symm (affineMat ρ v g)).prod
    (measurePreserving_mul_left Measure.count g⁻¹)

lemma physicalRegular_product_ae (v:RealMat d) (g:Γ) (f:HaarHilbert (actualHaar ρ)) :
    (actualHaarToProduct ρ (regularOp (actualHaar ρ) (actualGPair ρ v g) f):RealMat d×Γ→ℂ)
    =ᵐ[volume.prod Measure.count] fun p=>actualHaarToProduct ρ f ((affineMat ρ v g).symm p.1,g⁻¹*p.2) := by
  let e:=actualGMeasEquiv ρ
  have h1 := actualHaarToProduct_ae ρ (regularOp (actualHaar ρ) (actualGPair ρ v g) f)
  have h2 := ((actualHaar_coords ρ).symm e).quasiMeasurePreserving.ae (actual_leftRegular_formula ρ v g f)
  have h3 := (physRegCoords_measurePreserving ρ v g).quasiMeasurePreserving.ae (actualHaarToProduct_ae ρ f)
  filter_upwards [h1,h2,h3] with p hp1 hp2 hp3
  rw [hp1,hp2,hp3]
  rfl

lemma regularFiber_eq (v:RealMat d) (g t:Γ) (f:HaarHilbert (actualHaar ρ)) :
    fiberLp volume (actualHaarToProduct ρ (regularOp (actualHaar ρ) (actualGPair ρ v g) f)) t =
      scalarPhysicalAffine ρ v g (fiberLp volume (actualHaarToProduct ρ f) (g⁻¹*t)) := by
  let h:=actualHaarToProduct ρ f
  let h':=actualHaarToProduct ρ (regularOp (actualHaar ρ) (actualGPair ρ v g) f)
  have H := (counted_ae_eq volume (Lp.stronglyMeasurable h').measurable
    ((Lp.stronglyMeasurable h).measurable.comp (physRegCoords_measurePreserving ρ v g).measurable)).mp
    (physicalRegular_product_ae ρ v g f) t
  have h1 := fiberLp_ae volume h' t
  have h2 := lpPullbackEquiv_ae (affineMat ρ v g).symm
    ((affineMat_preserving ρ v g).symm (affineMat ρ v g)) (fiberLp volume h (g⁻¹*t))
  have h3 := ((affineMat_preserving ρ v g).symm (affineMat ρ v g)).quasiMeasurePreserving.ae
    (fiberLp_ae volume h (g⁻¹*t))
  apply Lp.ext
  filter_upwards [H,h1,h2,h3] with x hx hx1 hx2 hx3
  change fiberLp volume h' t x=scalarPhysicalAffine ρ v g (fiberLp volume h (g⁻¹*t)) x
  rw [hx1,hx]
  change h ((affineMat ρ v g).symm x,g⁻¹*t) =
    lpPullbackEquiv (affineMat ρ v g).symm ((affineMat_preserving ρ v g).symm (affineMat ρ v g)) (fiberLp volume h (g⁻¹*t)) x
  rw [hx2,hx3]

lemma regularFourierFiber_eq (v:RealMat d) (g t:Γ) (f:HaarHilbert (actualHaar ρ)) :
    partialCoefficients d (actualHaarToProduct ρ (regularOp (actualHaar ρ) (actualGPair ρ v g) f)) t =
      scalarFrequencyAffine ρ v g (partialCoefficients d (actualHaarToProduct ρ f) (g⁻¹*t)) := by
  unfold partialCoefficients
  rw [regularFiber_eq,scalarFourier_covariance]

/-- Exact partial-Fourier conjugation of the genuine regular representation,
on every Haar L² vector and all countably many group labels. -/
theorem actual_regular_Fourier_covariance (v:RealMat d) (g:Γ) (f:HaarHilbert (actualHaar ρ)) :
    (actualGroupPartialFourier ρ (regularOp (actualHaar ρ) (actualGPair ρ v g) f):RealMat d×Γ→ℂ)
      =ᵐ[volume.prod Measure.count]
      fun p=>matChar v p.1*actualGroupPartialFourier ρ f (realDualAct ρ g⁻¹ p.1,g⁻¹*p.2) := by
  let u:=actualGroupPartialFourier ρ f
  let u':=actualGroupPartialFourier ρ (regularOp (actualHaar ρ) (actualGPair ρ v g) f)
  let F:RealMat d×Γ→ℂ:=fun p=>matChar v p.1*u (realDualAct ρ g⁻¹ p.1,g⁻¹*p.2)
  have hFm:Measurable F := by
    apply measurable_from_prod_countable_left
    intro i
    change Measurable (fun x:RealMat d=>matChar v x*u (realDualAct ρ g⁻¹ x,g⁻¹*i))
    exact (matChar_cont v).measurable.mul ((Lp.stronglyMeasurable u).measurable.comp
      ((realDualAct_measurable ρ g⁻¹).prodMk (show Measurable (fun _:RealMat d=>g⁻¹*i) from measurable_const)))
  apply (counted_ae_eq volume (Lp.stronglyMeasurable u').measurable hFm).mpr
  intro t
  have h1 := (counted_ae_eq volume (Lp.stronglyMeasurable u').measurable
    (measurable_from_prod_countable_left (fun j=>(Lp.stronglyMeasurable (partialCoefficients d
      (actualHaarToProduct ρ (regularOp (actualHaar ρ) (actualGPair ρ v g) f)) j)).measurable))).mp
    (actualGroupPartialFourier_ae ρ (regularOp (actualHaar ρ) (actualGPair ρ v g) f)) t
  have h2 := scalarFrequencyAffine_ae ρ v g (partialCoefficients d (actualHaarToProduct ρ f) (g⁻¹*t))
  rw [←regularFourierFiber_eq] at h2
  have h3 := (counted_ae_eq volume (Lp.stronglyMeasurable u).measurable
    (measurable_from_prod_countable_left (fun j=>(Lp.stronglyMeasurable (partialCoefficients d (actualHaarToProduct ρ f) j)).measurable))).mp
    (actualGroupPartialFourier_ae ρ f) (g⁻¹*t)
  have h4 := (betaAct_measurePreserving (ρ g⁻¹)).quasiMeasurePreserving.ae h3
  filter_upwards [h1,h2,h4] with ξ hξ1 hξ2 hξ4
  change u' (ξ,t) = matChar v ξ * u (realDualAct ρ g⁻¹ ξ,g⁻¹*t)
  change u (realDualAct ρ g⁻¹ ξ,g⁻¹*t)=partialCoefficients d (actualHaarToProduct ρ f) (g⁻¹*t) (realDualAct ρ g⁻¹ ξ) at hξ4
  rw [hξ1,hξ2,hξ4]

end
end R407

end

/-! ## R407.ActualOrbitHilbert -/

@[expose] public section
namespace R407
open MeasureTheory Filter Matrix Set Function
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000

section Generic
variable {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ:Measure X} {ν:Measure Y}
variable (e:X→Y) (he:MeasurableEmbedding e) (hp:MeasurePreserving e μ ν)

/-- Isometric and onto L² pullback across an actual measurable embedding
whose pushed measure is the entire target measure, allowing conull images. -/
def lpPullbackEmbedding : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 μ := by
  let T := Lp.compMeasurePreservingₗᵢ ℂ e hp (p:=2) (E:=ℂ)
  have hsurj:Function.Surjective T := by
    intro f
    let g:Y→ℂ:=Function.extend e (⇑f) (fun _=>0)
    have hg:Measurable g:=he.measurable_extend (Lp.stronglyMeasurable f).measurable measurable_const
    have hG:∀x,g (e x)=f x:=he.injective.extend_apply _ _
    have henergy:∫⁻y,‖g y‖ₑ^2 ∂ν<∞ := by
      rw [←hp.lintegral_comp_emb he]
      simp_rw [hG]
      rw [←actualLp2_energy f]
      exact ENNReal.ofReal_lt_top
    let hf:=memLp2_of_energy hg henergy
    refine ⟨hf.toLp g,?_⟩
    apply Lp.ext
    have h1:=Lp.coeFn_compMeasurePreserving (hf.toLp g) hp
    have h2:=hp.quasiMeasurePreserving.ae hf.coeFn_toLp
    filter_upwards [h1,h2] with x hx1 hx2
    change Lp.compMeasurePreserving e hp (hf.toLp g) x=f x
    rw [hx1]
    change hf.toLp g (e x)=f x
    rw [hx2,hG]
  exact LinearIsometryEquiv.ofSurjective T hsurj

lemma lpPullbackEmbedding_ae (q:Lp ℂ 2 ν) :
    (lpPullbackEmbedding e he hp q:X→ℂ)=ᵐ[μ] fun x=>q (e x) :=
  Lp.coeFn_compMeasurePreserving q hp
end Generic

variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

local instance : (actualHaar ρ).IsMulLeftInvariant := (actualHaar_both_invariant ρ).1
local instance : MeasurableMul (ActualG ρ) := ⟨fun g=>(continuous_const.mul continuous_id).measurable,fun g=>(continuous_id.mul continuous_const).measurable⟩
local instance : MeasurableMul Γ := ⟨fun _=>measurable_of_countable _,fun _=>measurable_of_countable _⟩

lemma realDualAct_mul (g h:Γ) (x:RealMat d) :
    realDualAct ρ (g*h) x=realDualAct ρ g (realDualAct ρ h x) := by
  unfold realDualAct
  rw [←dualRep_act_eq,←dualRep_act_eq,←dualRep_act_eq,matrixAction_mul]

def orbitDomainMeasure (D:Set (RealMat d)) : Measure D :=
  Measure.comap ((↑):D→RealMat d) volume

def orbitProductMeasure (D:Set (RealMat d)) : Measure ((D×Γ)×Γ) :=
  ((orbitDomainMeasure D).prod (Measure.count:Measure Γ)).prod Measure.count

def fullOrbitCoords (D:Set (RealMat d)) (p:(D×Γ)×Γ) : RealMat d×Γ :=
  (realDualAct ρ p.1.2 p.1.1.val,p.1.2*p.2)

theorem fullOrbitCoords_measurePreserving (D:Set (RealMat d)) (hD:MeasurableSet D)
    (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume) :
    MeasurePreserving (fullOrbitCoords ρ D) (orbitProductMeasure (Γ:=Γ) D)
      ((volume:Measure (RealMat d)).prod Measure.count) := by
  letI : SigmaFinite (orbitDomainMeasure D) := by
    unfold orbitDomainMeasure
    refine ⟨fun n=>((↑):D→RealMat d) ⁻¹' spanningSets volume n,by simp,fun n=>?_,?_⟩
    · rw [(MeasurableEmbedding.subtype_coe hD).comap_apply]
      exact (measure_mono (image_preimage_subset _ _)).trans_lt (measure_spanningSets_lt_top volume n)
    · rw [←preimage_iUnion,iUnion_spanningSets,preimage_univ]
  let O:D×Γ→RealMat d:=fun p=>realDualAct ρ p.2 p.1.val
  have hO:Measurable O:=measurable_from_prod_countable_left (fun g=>(realDualAct_measurable ρ g).comp measurable_subtype_coe)
  have hOp:MeasurePreserving O ((orbitDomainMeasure D).prod (Measure.count:Measure Γ)) volume := by
    refine ⟨hO,?_⟩
    apply Measure.ext
    intro S hS
    let h:RealMat d→ℝ≥0∞:=S.indicator (fun _=>1)
    have hh:Measurable h:=measurable_const.indicator hS
    have h1:=hdis h hh
    have hE:(∫⁻x,h x ∂volume)=(volume:Measure (RealMat d)) S := by simp [h,lintegral_indicator hS]
    have hp := lintegral_prod (μ:=orbitDomainMeasure D) (ν:=(Measure.count:Measure Γ)) (fun p:D×Γ=>h (O p)) (hh.comp hO).aemeasurable
    simp_rw [lintegral_count] at hp
    have hsub:=lintegral_subtype_comap (μ:=volume) hD (fun x=>∑'g:Γ,h (realDualAct ρ g x))
    have hR:(∫⁻p:D×Γ,h (O p) ∂(orbitDomainMeasure D).prod Measure.count)=
      ∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume := by rw [hp,←hsub]; rfl
    have hI:(fun p:D×Γ=>h (O p))=(O⁻¹' S).indicator (fun _=> (1:ℝ≥0∞)) := by
      funext p; by_cases hp:O p∈S <;> simp [h, hp]
    rw [hE,←hR,hI,lintegral_indicator (hO hS),lintegral_const,one_mul,Measure.restrict_apply_univ] at h1
    rw [Measure.map_apply hO hS]
    exact h1.symm
  have hgm:Measurable (fun p:(D×Γ)×Γ=>p.1.2*p.2) :=
    measurable_of_countable (fun uv:Γ×Γ=>uv.1*uv.2) |>.comp (measurable_fst.snd.prodMk measurable_snd)
  exact hOp.skew_product (g:=fun p r=>p.2*r) hgm
    (Eventually.of_forall (fun p=>(measurePreserving_mul_left Measure.count p.2).map_eq))

lemma fullOrbitCoords_embedding (D:Set (RealMat d)) (hD:MeasurableSet D) (hDX:D⊆nonsingular d)
    (hU:∀x∈nonsingular d,∃! p:D×Γ,realDualAct ρ p.2 p.1.val=x) :
    MeasurableEmbedding (fullOrbitCoords ρ D) := by
  have hU' : ∀x∈nonsingular d,∃! p:D×Γ,orbitMap (dualRep ρ) D p=x:=by simpa only [orbitMap,dualRep_act_eq] using! hU
  have hbij:=orbitMap_bijective (dualRep ρ) D hDX hU'
  have hO:Measurable (fun p:D×Γ=>realDualAct ρ p.2 p.1.val) :=
    measurable_from_prod_countable_left (fun g=>(realDualAct_measurable ρ g).comp measurable_subtype_coe)
  have hm:Measurable (fullOrbitCoords ρ D) := (hO.comp measurable_fst).prodMk
    ((measurable_of_countable (fun uv:Γ×Γ=>uv.1*uv.2)).comp (measurable_fst.snd.prodMk measurable_snd))
  letI : SecondCountableTopology Γ := DiscreteTopology.secondCountableTopology_of_countable
  letI : StandardBorelSpace D := hD.standardBorel
  apply hm.measurableEmbedding
  intro p q he
  have hP : p.1=q.1 := by
    apply hbij.1
    apply Subtype.ext
    simpa only [orbitMap,dualRep_act_eq] using! congrArg Prod.fst he
  have hQ: p.2=q.2 := by
    have h:=congrArg Prod.snd he
    change p.1.2*p.2=q.1.2*q.2 at h
    rw [hP] at h
    exact mul_left_cancel h
  exact Prod.ext hP hQ

abbrev orbitHilbert (D:Set (RealMat d)) := Lp ℂ 2 (orbitProductMeasure (Γ:=Γ) D)

def actualOrbitHilbertEquiv (D:Set (RealMat d)) (hD:MeasurableSet D) (hDX:D⊆nonsingular d)
    (hU:∀x∈nonsingular d,∃! p:D×Γ,realDualAct ρ p.2 p.1.val=x)
    (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume) :
    HaarHilbert (actualHaar ρ) ≃ₗᵢ[ℂ] orbitHilbert (Γ:=Γ) D :=
  (actualGroupPartialFourier ρ).trans
    (lpPullbackEmbedding (fullOrbitCoords ρ D) (fullOrbitCoords_embedding ρ D hD hDX hU)
      (fullOrbitCoords_measurePreserving ρ D hD hdis))

end
end R407

end

/-! ## R407.ActualOrbitRegular -/

@[expose] public section
namespace R407
open MeasureTheory Filter Matrix Set
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000

variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

local instance : (actualHaar ρ).IsMulLeftInvariant := (actualHaar_both_invariant ρ).1
local instance : MeasurableMul (ActualG ρ) := ⟨fun g=>(continuous_const.mul continuous_id).measurable,fun g=>(continuous_id.mul continuous_const).measurable⟩
local instance : MeasurableMul Γ := ⟨fun _=>measurable_of_countable _,fun _=>measurable_of_countable _⟩

variable (D:Set (RealMat d)) (hD:MeasurableSet D) (hDX:D⊆nonsingular d)
variable (hU:∀x∈nonsingular d,∃! p:D×Γ,realDualAct ρ p.2 p.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)

lemma actualOrbitHilbertEquiv_ae (f:HaarHilbert (actualHaar ρ)) :
    (actualOrbitHilbertEquiv ρ D hD hDX hU hdis f:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>actualGroupPartialFourier ρ f (fullOrbitCoords ρ D p) :=
  lpPullbackEmbedding_ae (fullOrbitCoords ρ D) (fullOrbitCoords_embedding ρ D hD hDX hU)
    (fullOrbitCoords_measurePreserving ρ D hD hdis) (actualGroupPartialFourier ρ f)

def orbitShiftMap (g:Γ) (p:(D×Γ)×Γ) : (D×Γ)×Γ :=
  ((p.1.1,g⁻¹*p.1.2),p.2)

include hD in
lemma orbitShiftMap_preserving (g:Γ) :
    MeasurePreserving (orbitShiftMap D g) (orbitProductMeasure (Γ:=Γ) D) (orbitProductMeasure (Γ:=Γ) D) := by
  letI : SigmaFinite (orbitDomainMeasure D) := by
    unfold orbitDomainMeasure
    refine ⟨fun n=>((↑):D→RealMat d) ⁻¹' spanningSets volume n,by simp,fun n=>?_,?_⟩
    · rw [(MeasurableEmbedding.subtype_coe hD).comap_apply]
      exact (measure_mono (image_preimage_subset _ _)).trans_lt (measure_spanningSets_lt_top volume n)
    · rw [←preimage_iUnion,iUnion_spanningSets,preimage_univ]
  exact ((MeasurePreserving.id (orbitDomainMeasure D)).prod
    (measurePreserving_mul_left Measure.count g⁻¹)).prod (MeasurePreserving.id Measure.count)

lemma actual_fullOrbitCovariance (v:RealMat d) (g:Γ) (f:HaarHilbert (actualHaar ρ)) :
    (actualOrbitHilbertEquiv ρ D hD hDX hU hdis
      (regularOp (actualHaar ρ) (actualGPair ρ v g) f):(D×Γ)×Γ→ℂ)
      =ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>matChar v (realDualAct ρ p.1.2 p.1.1.val)*
        actualOrbitHilbertEquiv ρ D hD hDX hU hdis f (orbitShiftMap D g p) := by
  let U:=actualOrbitHilbertEquiv ρ D hD hDX hU hdis
  have h1:=actualOrbitHilbertEquiv_ae ρ D hD hDX hU hdis (regularOp (actualHaar ρ) (actualGPair ρ v g) f)
  have h2:=(fullOrbitCoords_measurePreserving ρ D hD hdis).quasiMeasurePreserving.ae
    (actual_regular_Fourier_covariance ρ v g f)
  have h3:=(orbitShiftMap_preserving D hD g).quasiMeasurePreserving.ae
    (actualOrbitHilbertEquiv_ae ρ D hD hDX hU hdis f)
  filter_upwards [h1,h2,h3] with p hp1 hp2 hp3
  rw [hp1,hp2,hp3]
  unfold fullOrbitCoords orbitShiftMap
  simp only [←realDualAct_mul,mul_assoc]

def orbitShiftOp (g:Γ) : orbitHilbert (Γ:=Γ) D →L[ℂ] orbitHilbert (Γ:=Γ) D :=
  (Lp.compMeasurePreservingₗᵢ ℂ (orbitShiftMap D g) (orbitShiftMap_preserving D hD g) (p:=2) (E:=ℂ)).toContinuousLinearMap

lemma orbitDualCoord_measurable :
    Measurable (fun p:(D×Γ)×Γ=>realDualAct ρ p.1.2 p.1.1.val) := by
  have h : Measurable (fun p:D×Γ=>realDualAct ρ p.2 p.1.val) := by
    apply measurable_from_prod_countable_left
    intro g
    exact (realDualAct_measurable ρ g).comp measurable_subtype_coe
  exact h.comp measurable_fst

def orbitDiagonalCharacter (v:RealMat d) : orbitHilbert (Γ:=Γ) D →L[ℂ] orbitHilbert (Γ:=Γ) D :=
  boundedMulOp (fun p:(D×Γ)×Γ=>matChar v (realDualAct ρ p.1.2 p.1.1.val))
    ((matChar_cont v).measurable.comp (orbitDualCoord_measurable ρ D))
    (fun p=>(matChar_norm v _).le)

theorem orbitDiagonalCharacter_ae (v:RealMat d) (f:orbitHilbert (Γ:=Γ) D) :
    (orbitDiagonalCharacter ρ D v f:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>matChar v (realDualAct ρ p.1.2 p.1.1.val)*f p :=
  boundedMulOp_ae _ _ _ f

theorem orbitShiftOp_ae (g:Γ) (f:orbitHilbert (Γ:=Γ) D) :
    (orbitShiftOp D hD g f:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>f (orbitShiftMap D g p) :=
  Lp.coeFn_compMeasurePreserving _ (orbitShiftMap_preserving D hD g)

def conjugateOperator {H K:Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K] (U:H≃ₗᵢ[ℂ]K) (A:H→L[ℂ]H) : K→L[ℂ]K :=
  U.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem conjugateRegular_eq (v:RealMat d) (g:Γ) :
    conjugateOperator (actualOrbitHilbertEquiv ρ D hD hDX hU hdis)
      (regularOp (actualHaar ρ) (actualGPair ρ v g)) =
      (orbitDiagonalCharacter ρ D v).comp (orbitShiftOp D hD g) := by
  let U:=actualOrbitHilbertEquiv ρ D hD hDX hU hdis
  ext f
  have h:=actual_fullOrbitCovariance ρ D hD hDX hU hdis v g (U.symm f)
  change (U (regularOp (actualHaar ρ) (actualGPair ρ v g) (U.symm f)):(D×Γ)×Γ→ℂ)=ᵐ[_]
    (fun p=>matChar v (realDualAct ρ p.1.2 p.1.1.val)*U (U.symm f) (orbitShiftMap D g p)) at h
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  filter_upwards [h,orbitDiagonalCharacter_ae ρ D v (orbitShiftOp D hD g f),orbitShiftOp_ae D hD g f] with p hp h1 h2
  change U (regularOp (actualHaar ρ) (actualGPair ρ v g) (U.symm f)) p =
    orbitDiagonalCharacter ρ D v (orbitShiftOp D hD g f) p
  rw [hp,h1,h2]

end
end R407

end

/-! ## R407.ActualL1FourierUniqueness -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set
open scoped ENNReal FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 1000000

/-- Fourier uniqueness on actual Euclidean L¹, via bilinear Fourier duality,
Schwartz inversion, and distributional test-function separation. -/
theorem actual_euclidean_L1_fourier_zero {n:ℕ} {h:R493.DVec n→ℂ}
    (hh:Integrable h) (hz:∀ξ,𝓕 h ξ=0) : h=ᵐ[volume] 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hh.locallyIntegrable
  intro g hg hcs
  let k:R493.DVec n→ℂ:=fun x=>g x
  have hk:ContDiff ℝ (↑(⊤:ℕ∞)) k:=Complex.ofRealCLM.contDiff.comp hg
  have hsupport:HasCompactSupport k:=by
    apply hcs.mono
    intro x hx
    exact fun hzero=>hx (by simp [k,hzero])
  let φ := hsupport.toSchwartzMap hk
  let ψ : 𝓢(R493.DVec n,ℂ) := 𝓕⁻ φ
  have hψ : 𝓕 (⇑ψ) = k := by
    rw [SchwartzMap.fourier_coe]
    have he : (𝓕 ψ : 𝓢(R493.DVec n,ℂ)) = φ := FourierTransform.fourier_fourierInv_eq φ
    rw [he]
    rfl
  have he:=R493.actual_fourier_bilinear hh ψ.integrable
  simp_rw [hz,zero_mul,integral_zero,hψ] at he
  simpa [k,Complex.real_smul,mul_comm] using he.symm

theorem actual_matrix_L1_fourier_zero {d:ℕ} {h:RealMat d→ℂ}
    (hh:Integrable h) (hz:∀ξ,matFourierIntegral h ξ=0) :
    h=ᵐ[volume] 0 := by
  let e:=matEuclideanMeas d
  let f:R493.DVec (d*d)→ℂ:=h ∘ e.symm
  have he:=matEuclidean_measurePreserving d
  have hp:=he.symm e
  have hf:Integrable f:=(hp.integrable_comp_emb e.symm.measurableEmbedding).mpr hh
  have hF:∀ξ,𝓕 f ξ=0 := by
    intro ξ
    obtain ⟨x,rfl⟩:∃x,matEuclidean d x=ξ:=(matEuclidean d).surjective ξ
    rw [←matFourierIntegral_pullback]
    have hk:(fun x=>f (matEuclidean d x))=h:=by
      funext x
      change h (e.symm (e x))=h x
      rw [MeasurableEquiv.symm_apply_apply]
    rw [hk,hz]
  have hzero:=actual_euclidean_L1_fourier_zero hf hF
  have ht:=he.quasiMeasurePreserving.ae hzero
  filter_upwards [ht] with x hx
  change h (e.symm (e x))=0 at hx
  rw [MeasurableEquiv.symm_apply_apply] at hx
  exact hx

end
end R407

end

/-! ## R407.ActualDiagonalGeneration -/

@[expose] public section
namespace R407
open MeasureTheory Filter Matrix Set
open scoped ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

variable {Γ:Type*} [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ}

abbrev FreqH (d:ℕ) (Γ:Type*) [MeasurableSpace Γ] := ProductL2 (I:=Γ) (volume:Measure (RealMat d))

def freqDiagonal (b:RealMat d→ℂ) (hb:Measurable b) {C:ℝ} (hC:∀x,‖b x‖≤C) :
    FreqH d Γ→L[ℂ]FreqH d Γ :=
  boundedMulOp (b ∘ Prod.fst) (hb.comp measurable_fst) (fun p=>hC p.1)

lemma freqDiagonal_ae (b:RealMat d→ℂ) (hb:Measurable b) {C:ℝ} (hC:∀x,‖b x‖≤C)
    (f:FreqH d Γ) :
    (freqDiagonal b hb hC f:RealMat d×Γ→ℂ)=ᵐ[volume.prod Measure.count] fun p=>b p.1*f p :=
  boundedMulOp_ae _ _ _ f

def freqCharOp (v:RealMat d) : FreqH d Γ→L[ℂ]FreqH d Γ :=
  freqDiagonal (matChar v) (matChar_cont v).measurable (fun x=>(matChar_norm v x).le)

lemma freqPairing_integrable (f g:FreqH d Γ) :
    Integrable (fun p:RealMat d×Γ=>star (g p)*f p) (volume.prod Measure.count) := by
  simpa only [RCLike.inner_apply,starRingEnd_apply,mul_comm] using (L2.integrable_inner (𝕜:=ℂ) g f)

lemma freqDiagonal_inner (b:RealMat d→ℂ) (hb:Measurable b) {C:ℝ} (hC:∀x,‖b x‖≤C)
    (f g:FreqH d Γ) :
    ⟪g,freqDiagonal b hb hC f⟫_ℂ = ∫ p:RealMat d×Γ,b p.1*(star (g p)*f p) ∂volume.prod Measure.count := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [freqDiagonal_ae b hb hC f] with p hp
  rw [RCLike.inner_apply,hp,starRingEnd_apply]
  ring

lemma weightedPairing_integrable (b:RealMat d→ℂ) (hb:Measurable b) {C:ℝ} (hC:∀x,‖b x‖≤C)
    (f g:FreqH d Γ) :
    Integrable (fun p:RealMat d×Γ=>b p.1*(star (g p)*f p)) (volume.prod Measure.count) := by
  apply ((freqPairing_integrable f g).norm.const_mul C).mono'
    (((hb.comp measurable_fst).mul ((continuous_star.measurable.comp (Lp.stronglyMeasurable g).measurable).mul
       (Lp.stronglyMeasurable f).measurable)).aestronglyMeasurable)
  filter_upwards with x
  change ‖b x.1 * (star (g x) * f x)‖ ≤ C * ‖star (g x) * f x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x.1) (norm_nonneg (star (g x) * f x))

def commutationDensity (T:FreqH d Γ→L[ℂ]FreqH d Γ) (f g:FreqH d Γ) (p:RealMat d×Γ) : ℂ :=
  star (g p)*(T f p)-star ((ContinuousLinearMap.adjoint T g) p)*f p

def marginalDensity (T:FreqH d Γ→L[ℂ]FreqH d Γ) (f g:FreqH d Γ) (ξ:RealMat d) : ℂ :=
  ∫ η:Γ,commutationDensity T f g (ξ,η) ∂Measure.count

lemma marginalDensity_integrable (T:FreqH d Γ→L[ℂ]FreqH d Γ) (f g:FreqH d Γ) :
    Integrable (marginalDensity T f g) := by
  have h:Integrable (commutationDensity T f g) (volume.prod Measure.count) :=
    (freqPairing_integrable (T f) g).sub (freqPairing_integrable f (ContinuousLinearMap.adjoint T g))
  exact h.integral_prod_left

lemma actual_commutation_pairing (T:FreqH d Γ→L[ℂ]FreqH d Γ) (f g:FreqH d Γ)
    (b:RealMat d→ℂ) (hb:Measurable b) {C:ℝ} (hC:∀x,‖b x‖≤C) :
    ⟪g,freqDiagonal b hb hC (T f)⟫_ℂ-⟪g,T (freqDiagonal b hb hC f)⟫_ℂ=
    ∫ ξ,b ξ*marginalDensity T f g ξ := by
  rw [←ContinuousLinearMap.adjoint_inner_left T, freqDiagonal_inner,freqDiagonal_inner]
  rw [←integral_sub (weightedPairing_integrable b hb hC (T f) g)
    (weightedPairing_integrable b hb hC f (ContinuousLinearMap.adjoint T g))]
  have he : (fun x:RealMat d×Γ=>b x.1*(star (g x)*T f x)-b x.1*(star (ContinuousLinearMap.adjoint T g x)*f x)) =
      fun x=>b x.1*commutationDensity T f g x := by
    funext x; unfold commutationDensity; ring
  rw [he]
  have hI : Integrable (fun x:RealMat d×Γ=>b x.1*commutationDensity T f g x) (volume.prod Measure.count) := by
    rw [←he]
    exact (weightedPairing_integrable b hb hC (T f) g).sub
      (weightedPairing_integrable b hb hC f (ContinuousLinearMap.adjoint T g))
  rw [integral_prod _ hI]
  simp only [marginalDensity,integral_const_mul]

/-- All actual bounded measurable multiplication operators belong to the
double commutant of the true Euclidean characters, even with arbitrary
countably many Hilbert multiplicity labels. No generated-algebra density
or Stone-Weierstrass premise is left as a theorem-shaped assumption. -/
theorem characters_generate_diagonals
    (T:FreqH d Γ→L[ℂ]FreqH d Γ)
    (hT:∀v:RealMat d,T.comp (freqCharOp v)=(freqCharOp v).comp T)
    (b:RealMat d→ℂ) (hb:Measurable b) {C:ℝ} (hC:∀x,‖b x‖≤C) :
    T.comp (freqDiagonal b hb hC)=(freqDiagonal b hb hC).comp T := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_left ℂ
  intro g
  have hzero:∀v:RealMat d,matFourierIntegral (marginalDensity T f g) v=0 := by
    intro v
    have h := congrArg (fun A:FreqH d Γ→L[ℂ]FreqH d Γ=>A f) (hT v)
    change T (freqCharOp v f)=freqCharOp v (T f) at h
    have hI:=actual_commutation_pairing T f g (matChar v) (matChar_cont v).measurable (fun x=>(matChar_norm v x).le)
    change ⟪g,freqCharOp v (T f)⟫_ℂ-⟪g,T (freqCharOp v f)⟫_ℂ=
      ∫ ξ,matChar v ξ*marginalDensity T f g ξ at hI
    rw [h,sub_self] at hI
    unfold matFourierIntegral
    calc (∫ x : RealMat d, Complex.exp ((-2*Real.pi*matPairing x v:ℝ)*Complex.I)*marginalDensity T f g x)
        = ∫ x : RealMat d, matChar v x * marginalDensity T f g x := by
          apply integral_congr_ae
          filter_upwards with x
          have he : matPairing x v = matPairing v x := matPairing_comm x v
          unfold matChar
          rw [he]
      _ = 0 := hI.symm
  have hz:=actual_matrix_L1_fourier_zero (marginalDensity_integrable T f g) hzero
  have hI : ∫ ξ,b ξ*marginalDensity T f g ξ=0 := by
    calc _=(∫ξ,(0:ℂ)):=integral_congr_ae (hz.mono fun x hx=>by simpa [hx])
      _=0:=integral_zero _ _
  have h:=actual_commutation_pairing T f g b hb hC
  rw [hI] at h
  exact (sub_eq_zero.mp h).symm

end
end R407

end

/-! ## R407.ActualOrbitDiagonals -/

@[expose] public section
namespace R407
open MeasureTheory Filter Matrix Set Function
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000

section Conjugate
variable {H K:Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
variable (U:H≃ₗᵢ[ℂ]K)
lemma conjugate_comp (A B:H→L[ℂ]H) :
    conjugateOperator U (A.comp B)=(conjugateOperator U A).comp (conjugateOperator U B) := by
  apply ContinuousLinearMap.ext
  intro x
  change U (A (B (U.symm x))) = U (A (U.symm (U (B (U.symm x)))))
  rw [LinearIsometryEquiv.symm_apply_apply]
lemma conjugate_symm (A:K→L[ℂ]K) :
    conjugateOperator U (conjugateOperator U.symm A)=A := by
  apply ContinuousLinearMap.ext
  intro x
  change U (U.symm (A (U (U.symm x))))=A x
  rw [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]
lemma conjugate_injective : Injective (conjugateOperator U) := by
  intro A B h
  have h':=congrArg (conjugateOperator U.symm) h
  have hA : conjugateOperator U.symm (conjugateOperator U A)=A:=conjugate_symm U.symm A
  have hB : conjugateOperator U.symm (conjugateOperator U B)=B:=conjugate_symm U.symm B
  rwa [hA,hB] at h'
end Conjugate

variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (D:Set (RealMat d)) (hD:MeasurableSet D) (hDX:D⊆nonsingular d)
variable (hU:∀x∈nonsingular d,∃! p:D×Γ,realDualAct ρ p.2 p.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)

def orbitDiagonal (b:D×Γ→ℂ) (hb:Measurable b) {C:ℝ} (hC:∀p,‖b p‖≤C) :
    orbitHilbert (Γ:=Γ) D →L[ℂ] orbitHilbert (Γ:=Γ) D :=
  boundedMulOp (b ∘ Prod.fst) (hb.comp measurable_fst) (fun p=>hC p.1)
lemma orbitDiagonal_ae (b:D×Γ→ℂ) (hb:Measurable b) {C:ℝ} (hC:∀p,‖b p‖≤C)
    (f:orbitHilbert (Γ:=Γ) D) :
    (orbitDiagonal D b hb hC f:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D] fun p=>b p.1*f p :=
  boundedMulOp_ae _ _ _ f

def orbitBase (p:D×Γ) : RealMat d := realDualAct ρ p.2 p.1.val

lemma orbitBase_measurable : Measurable (orbitBase ρ D) :=
  measurable_from_prod_countable_left (fun g=>(realDualAct_measurable ρ g).comp measurable_subtype_coe)

include hD hDX hU in
lemma orbitBase_embedding : MeasurableEmbedding (orbitBase ρ D) := by
  letI : SecondCountableTopology Γ := DiscreteTopology.secondCountableTopology_of_countable
  letI : StandardBorelSpace D := hD.standardBorel
  apply (orbitBase_measurable ρ D).measurableEmbedding
  intro p q hpq
  have hU' : ∀x∈nonsingular d,∃! p:D×Γ,orbitMap (dualRep ρ) D p=x:=by simpa only [orbitMap,dualRep_act_eq] using! hU
  apply (orbitMap_bijective (dualRep ρ) D hDX hU').1
  apply Subtype.ext
  simpa only [orbitMap,dualRep_act_eq] using! hpq

def orbitFrequencyEquiv : FreqH d Γ ≃ₗᵢ[ℂ] orbitHilbert (Γ:=Γ) D :=
  lpPullbackEmbedding (fullOrbitCoords ρ D) (fullOrbitCoords_embedding ρ D hD hDX hU)
    (fullOrbitCoords_measurePreserving ρ D hD hdis)

lemma orbitFrequencyEquiv_ae (f:FreqH d Γ) :
    (orbitFrequencyEquiv ρ D hD hDX hU hdis f:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>f (fullOrbitCoords ρ D p) :=
  lpPullbackEmbedding_ae _ (fullOrbitCoords_embedding ρ D hD hDX hU) _ _

theorem conjugateFreqDiagonal (b:RealMat d→ℂ) (hb:Measurable b) {C:ℝ} (hC:∀x,‖b x‖≤C) :
    conjugateOperator (orbitFrequencyEquiv ρ D hD hDX hU hdis) (freqDiagonal b hb hC) =
    orbitDiagonal D (b ∘ orbitBase ρ D) (hb.comp (orbitBase_measurable ρ D)) (fun p=>hC _) := by
  let U:=orbitFrequencyEquiv ρ D hD hDX hU hdis
  ext f
  have h1:=orbitFrequencyEquiv_ae ρ D hD hDX hU hdis (freqDiagonal b hb hC (U.symm f))
  have h2:=(fullOrbitCoords_measurePreserving ρ D hD hdis).quasiMeasurePreserving.ae (freqDiagonal_ae b hb hC (U.symm f))
  have h3:=orbitFrequencyEquiv_ae ρ D hD hDX hU hdis (U.symm f)
  change (U (U.symm f):(D×Γ)×Γ→ℂ)=ᵐ[_] _ at h3
  rw [LinearIsometryEquiv.apply_symm_apply] at h3
  have h4:=orbitDiagonal_ae D (b ∘ orbitBase ρ D) (hb.comp (orbitBase_measurable ρ D)) (fun p=>hC _) f
  filter_upwards [h1,h2,h3,h4] with p hp1 hp2 hp3 hp4
  change U (freqDiagonal b hb hC (U.symm f)) p = _
  rw [hp1,hp2,hp4,←hp3]
  rfl

theorem conjugateFreqChar (v:RealMat d) :
    conjugateOperator (orbitFrequencyEquiv ρ D hD hDX hU hdis) (freqCharOp v) =
      orbitDiagonalCharacter ρ D v :=
  conjugateFreqDiagonal ρ D hD hDX hU hdis (matChar v) (matChar_cont v).measurable (fun ξ=>(matChar_norm v ξ).le)

include hD hDX hU hdis
/-- Exact all-diagonal generation in the actual orbit Hilbert coordinates. -/
theorem orbit_characters_generate_diagonals
    (T:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (hT:∀v:RealMat d,T.comp (orbitDiagonalCharacter ρ D v)=(orbitDiagonalCharacter ρ D v).comp T)
    (b:D×Γ→ℂ) (hb:Measurable b) {C:ℝ} (hC0:0≤C) (hC:∀p,‖b p‖≤C) :
    T.comp (orbitDiagonal D b hb hC)=(orbitDiagonal D b hb hC).comp T := by
  let U:=orbitFrequencyEquiv ρ D hD hDX hU hdis
  let S:=conjugateOperator U.symm T
  have hInv:conjugateOperator U S=T:=conjugate_symm U T
  have hS:∀v:RealMat d,S.comp (freqCharOp v)=(freqCharOp v).comp S := by
    intro v
    apply conjugate_injective U
    rw [conjugate_comp,conjugate_comp,hInv,conjugateFreqChar ρ D hD hDX hU hdis,hT]
  let O:=orbitBase ρ D
  have he:=orbitBase_embedding ρ D hD hDX hU
  let b':RealMat d→ℂ:=Function.extend O b (fun _=>0)
  have hb':Measurable b':=he.measurable_extend hb measurable_const
  have hC' : ∀x,‖b' x‖≤C := by
    intro x
    by_cases hx:x∈Set.range O
    · obtain ⟨p,rfl⟩:=hx
      change ‖Function.extend O b (fun _=>0) (O p)‖≤C
      rw [he.injective.extend_apply]
      exact hC p
    · change ‖Function.extend O b (fun _=>0) x‖≤C
      rw [Function.extend_apply' _ _ _ hx,norm_zero]
      exact hC0
  have hB : b' ∘ orbitBase ρ D=b:=Function.extend_comp he.injective _ _
  have hcomm := characters_generate_diagonals S hS b' hb' hC'
  have h:=congrArg (conjugateOperator U) hcomm
  rw [conjugate_comp,conjugate_comp,hInv,conjugateFreqDiagonal ρ D hD hDX hU hdis] at h
  have hdiag (B B':D×Γ→ℂ) (hBB:B=B') (h1:Measurable B) (h2:Measurable B')
      (h3:∀p,‖B p‖≤C) (h4:∀p,‖B' p‖≤C) :
      orbitDiagonal D B h1 h3=orbitDiagonal D B' h2 h4 := by subst B'; rfl
  rw [hdiag _ b hB _ hb _ hC] at h
  exact h

end
end R407

end

/-! ## R407.ActualMatrixUnits -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Function Matrix
open scoped ENNReal
noncomputable section
open Classical
set_option maxHeartbeats 1200000

variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (D:Set (RealMat d)) (hD:MeasurableSet D)

def weightedCorner (a:D→ℂ) (t:Γ) (p:D×Γ) : ℂ := if p.2=t then a p.1 else 0
lemma weightedCorner_measurable (a:D→ℂ) (ha:Measurable a) (t:Γ) : Measurable (weightedCorner D a t) := by
  apply measurable_from_prod_countable_left
  intro s
  change Measurable (fun x:D=>if s=t then a x else 0)
  by_cases hs:s=t
  · simpa [hs] using ha
  · simp [hs,measurable_const]
lemma weightedCorner_bound (a:D→ℂ) {C:ℝ} (hC0:0≤C) (hC:∀x,‖a x‖≤C) (t:Γ) :
    ∀p,‖weightedCorner D a t p‖≤C := by
  intro p
  by_cases hp:p.2=t <;> simp [weightedCorner,hp,hC,hC0]

/-- Genuine weighted matrix unit, acting only in the t,s coordinate and
leaving x and the independent representation multiplicity r invariant. -/
def orbitMatrixUnit (a:D→ℂ) (ha:Measurable a) {C:ℝ}
    (hC0:0≤C) (hC:∀x,‖a x‖≤C) (t s:Γ) :
    orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D :=
  (orbitDiagonal D (weightedCorner D a t) (weightedCorner_measurable D a ha t)
    (weightedCorner_bound D a hC0 hC t)).comp (orbitShiftOp D hD (t*s⁻¹))

lemma orbitMatrixUnit_ae (a:D→ℂ) (ha:Measurable a) {C:ℝ}
    (hC0:0≤C) (hC:∀x,‖a x‖≤C) (t s:Γ) (f:orbitHilbert (Γ:=Γ) D) :
    (orbitMatrixUnit D hD a ha hC0 hC t s f:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>if p.1.2=t then a p.1.1*f ((p.1.1,s),p.2) else 0 := by
  have h1:=orbitDiagonal_ae D (weightedCorner D a t) (weightedCorner_measurable D a ha t)
    (weightedCorner_bound D a hC0 hC t) (orbitShiftOp D hD (t*s⁻¹) f)
  have h2:=orbitShiftOp_ae D hD (t*s⁻¹) f
  filter_upwards [h1,h2] with p hp1 hp2
  change orbitDiagonal D (weightedCorner D a t) (weightedCorner_measurable D a ha t)
    (weightedCorner_bound D a hC0 hC t) (orbitShiftOp D hD (t*s⁻¹) f) p=_
  rw [hp1,hp2]
  by_cases hp:p.1.2=t
  · simp only [weightedCorner,hp,if_pos,orbitShiftMap]
    have he:(t*s⁻¹)⁻¹*t=s:=by group
    rw [he]
  · simp [weightedCorner,hp]

def orbitQ (t:Γ) : orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D :=
  orbitMatrixUnit D hD (fun _=>1) measurable_const (by norm_num:0≤(1:ℝ)) (fun _=>by simp) t t

lemma orbitQ_ae (t:Γ) (f:orbitHilbert (Γ:=Γ) D) :
    (orbitQ D hD t f:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>if p.1.2=t then f p else 0 := by
  have h:=orbitMatrixUnit_ae D hD (fun _=>1) measurable_const (by norm_num:0≤(1:ℝ)) (fun _=>by simp) t t f
  filter_upwards [h] with p hp
  change orbitMatrixUnit D hD _ _ _ _ t t f p=_
  rw [hp]
  by_cases ht:p.1.2=t
  · simp only [ht,if_pos,one_mul]
    congr 1
    exact Prod.ext (Prod.ext rfl ht.symm) rfl
  · simp [ht]

/-- The genuine countable coordinate projections jointly separate every
operator. This supplies the exact infinite-corner argument without assuming
a finite approximation or operator-algebra closure statement. -/
lemma orbitQ_jointly_separate (A B:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (h:∀t:Γ,(orbitQ D hD t).comp A=(orbitQ D hD t).comp B) : A=B := by
  ext f
  have he (t:Γ) : ∀ᵐ p ∂orbitProductMeasure (Γ:=Γ) D,
      (if p.1.2=t then A f p else 0)=(if p.1.2=t then B f p else 0) := by
    have h1:=orbitQ_ae D hD t (A f)
    have h2:=orbitQ_ae D hD t (B f)
    have h3:=congrArg (fun X:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D=>X f) (h t)
    change orbitQ D hD t (A f)=orbitQ D hD t (B f) at h3
    rw [h3] at h1
    exact h1.symm.trans h2
  filter_upwards [(ae_all_iff.mpr he)] with p hp
  exact by simpa only [if_pos rfl] using! hp p.1.2

lemma orbitQ_diagonal (b:D×Γ→ℂ) (hb:Measurable b) {C:ℝ} (hC0:0≤C)
    (hC:∀p,‖b p‖≤C) (t:Γ) :
    (orbitQ D hD t).comp (orbitDiagonal D b hb hC)=
      orbitMatrixUnit D hD (fun x=>b (x,t)) (hb.comp measurable_prodMk_right) hC0 (fun x=>hC (x,t)) t t := by
  ext f
  have h1:=orbitQ_ae D hD t (orbitDiagonal D b hb hC f)
  have h2:=orbitDiagonal_ae D b hb hC f
  have h3:=orbitMatrixUnit_ae D hD (fun x=>b (x,t)) (hb.comp measurable_prodMk_right) hC0 (fun x=>hC (x,t)) t t f
  filter_upwards [h1,h2,h3] with p hp1 hp2 hp3
  change orbitQ D hD t (orbitDiagonal D b hb hC f) p=_
  rw [hp1,hp2,hp3]
  by_cases ht:p.1.2=t
  · simp only [ht,if_pos]
    have he:((p.1.1,t),p.2)=p:=Prod.ext (Prod.ext rfl ht.symm) rfl
    rw [he]
    exact congrArg (fun q=>b q * f p) (Prod.ext rfl ht)
  · simp [ht]

lemma orbitQ_shift (t g:Γ) :
    (orbitQ D hD t).comp (orbitShiftOp D hD g)=
      orbitMatrixUnit D hD (fun _=>1) measurable_const (by norm_num:0≤(1:ℝ)) (fun _=>by simp) t (g⁻¹*t) := by
  ext f
  have h1:=orbitQ_ae D hD t (orbitShiftOp D hD g f)
  have h2:=orbitShiftOp_ae D hD g f
  have h3:=orbitMatrixUnit_ae D hD (fun _=>1) measurable_const (by norm_num:0≤(1:ℝ)) (fun _=>by simp) t (g⁻¹*t) f
  filter_upwards [h1,h2,h3] with p hp1 hp2 hp3
  change orbitQ D hD t (orbitShiftOp D hD g f) p=_
  rw [hp1,hp2,hp3]
  by_cases ht:p.1.2=t <;> simp [ht,orbitShiftMap]

def tensorUnitSet : Set (orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D) :=
  {A|∃(a:D→ℂ)(ha:Measurable a)(C:ℝ)(hC0:0≤C)(hC:∀x,‖a x‖≤C)(t s:Γ),
       A=orbitMatrixUnit D hD a ha hC0 hC t s}

/-- Any operator commuting with all genuine scalar matrix corners commutes
with all measurable bounded orbit diagonal fields and all countable shifts. -/
lemma tensor_commutes_diagonal (T:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (hT:T∈Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))
    (b:D×Γ→ℂ) (hb:Measurable b) {C:ℝ} (hC0:0≤C) (hC:∀p,‖b p‖≤C) :
    T.comp (orbitDiagonal D b hb hC)=(orbitDiagonal D b hb hC).comp T := by
  apply orbitQ_jointly_separate D hD
  intro t
  have ht : orbitQ D hD t∈tensorUnitSet (Γ:=Γ) D hD :=
    ⟨fun _=>1,measurable_const,1,by norm_num,fun _=>by simp,t,t,rfl⟩
  have hQ := (Set.mem_centralizer_iff.mp hT) _ ht
  have hcorner : orbitMatrixUnit D hD (fun x=>b (x,t)) (hb.comp measurable_prodMk_right) hC0 (fun x=>hC (x,t)) t t
      ∈tensorUnitSet (Γ:=Γ) D hD :=
    ⟨fun x=>b (x,t),hb.comp measurable_prodMk_right,C,hC0,fun x=>hC (x,t),t,t,rfl⟩
  have hB := (Set.mem_centralizer_iff.mp hT) _ hcorner
  change (orbitQ D hD t).comp T=T.comp (orbitQ D hD t) at hQ
  change (orbitMatrixUnit D hD _ _ _ _ t t).comp T=T.comp (orbitMatrixUnit D hD _ _ _ _ t t) at hB
  rw [←ContinuousLinearMap.comp_assoc,hQ,ContinuousLinearMap.comp_assoc,orbitQ_diagonal D hD b hb hC0 hC,
    ←hB,←orbitQ_diagonal D hD b hb hC0 hC,ContinuousLinearMap.comp_assoc]

lemma tensor_commutes_shift (T:orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D)
    (hT:T∈Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) (g:Γ) :
    T.comp (orbitShiftOp D hD g)=(orbitShiftOp D hD g).comp T := by
  apply orbitQ_jointly_separate D hD
  intro t
  have ht : orbitQ D hD t∈tensorUnitSet (Γ:=Γ) D hD :=
    ⟨fun _=>1,measurable_const,1,by norm_num,fun _=>by simp,t,t,rfl⟩
  have hQ := (Set.mem_centralizer_iff.mp hT) _ ht
  have hcorner : orbitMatrixUnit D hD (fun _=>1) measurable_const (by norm_num:0≤(1:ℝ)) (fun _=>by simp) t (g⁻¹*t)
      ∈tensorUnitSet (Γ:=Γ) D hD :=
    ⟨fun _=>1,measurable_const,1,by norm_num,fun _=>by simp,t,g⁻¹*t,rfl⟩
  have hB := (Set.mem_centralizer_iff.mp hT) _ hcorner
  change (orbitQ D hD t).comp T=T.comp (orbitQ D hD t) at hQ
  change (orbitMatrixUnit D hD _ _ _ _ t (g⁻¹*t)).comp T=T.comp (orbitMatrixUnit D hD _ _ _ _ t (g⁻¹*t)) at hB
  rw [←ContinuousLinearMap.comp_assoc,hQ,ContinuousLinearMap.comp_assoc,orbitQ_shift D hD t g,
    ←hB,←orbitQ_shift D hD t g,ContinuousLinearMap.comp_assoc]

end
end R407

end

/-! ## R407.ActualBicommutant -/

@[expose] public section
namespace R407
open MeasureTheory Filter Matrix Set Function
open scoped ENNReal
noncomputable section
open Classical
set_option maxHeartbeats 1000000

section Conjugation
variable {H K:Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
variable (U:H≃ₗᵢ[ℂ]K)

lemma conjugate_centralizer (S:Set (H→L[ℂ]H)) :
    conjugateOperator U '' Set.centralizer S =
      Set.centralizer (conjugateOperator U '' S) := by
  ext B
  constructor
  · rintro ⟨A,hA,rfl⟩
    apply Set.mem_centralizer_iff.mpr
    rintro _ ⟨X,hX,rfl⟩
    change (conjugateOperator U X).comp (conjugateOperator U A)=
      (conjugateOperator U A).comp (conjugateOperator U X)
    rw [←conjugate_comp,←conjugate_comp]
    exact congrArg (conjugateOperator U) ((Set.mem_centralizer_iff.mp hA) X hX)
  · intro hB
    refine ⟨conjugateOperator U.symm B,?_,conjugate_symm U B⟩
    apply Set.mem_centralizer_iff.mpr
    intro X hX
    apply conjugate_injective U
    change conjugateOperator U (X.comp (conjugateOperator U.symm B))=
      conjugateOperator U ((conjugateOperator U.symm B).comp X)
    rw [conjugate_comp,conjugate_comp,conjugate_symm]
    exact (Set.mem_centralizer_iff.mp hB) _ (mem_image_of_mem _ hX)

end Conjugation

variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

local instance : (actualHaar ρ).IsMulLeftInvariant := (actualHaar_both_invariant ρ).1
local instance : MeasurableMul (ActualG ρ) := ⟨fun g=>(continuous_const.mul continuous_id).measurable,fun g=>(continuous_id.mul continuous_const).measurable⟩

variable (D:Set (RealMat d)) (hD:MeasurableSet D) (hDX:D⊆nonsingular d)
variable (hU:∀x∈nonsingular d,∃! p:D×Γ,realDualAct ρ p.2 p.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)

lemma orbitShift_one : orbitShiftOp D hD (1:Γ)=1 := by
  ext f
  filter_upwards [orbitShiftOp_ae D hD (1:Γ) f] with p hp
  change orbitShiftOp D hD (1:Γ) f p=f p
  rw [hp]
  simp [orbitShiftMap]

lemma orbitChar_zero : orbitDiagonalCharacter ρ D 0=1 := by
  ext f
  filter_upwards [orbitDiagonalCharacter_ae ρ D 0 f] with p hp
  change orbitDiagonalCharacter ρ D 0 f p=f p
  rw [hp]
  have hP : matPairing (0 : Matrix (Fin d) (Fin d) ℝ) (realDualAct ρ p.1.2 p.1.1.val) = 0 := by
    let Y : Matrix (Fin d) (Fin d) ℝ := realDualAct ρ p.1.2 p.1.1.val
    change matPairing (0 : Matrix (Fin d) (Fin d) ℝ) Y = 0
    rw [matPairing,Matrix.transpose_zero,Matrix.zero_mul,Matrix.trace_zero]
  change matChar 0 (realDualAct ρ p.1.2 p.1.1.val) * f p = f p
  unfold matChar
  rw [show matPairing (0 : RealMat d) (realDualAct ρ p.1.2 p.1.1.val) = 0 from hP]
  simp

def orbitRegularSet : Set (orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D) :=
  Set.range (fun p:RealMat d×Γ=>(orbitDiagonalCharacter ρ D p.1).comp (orbitShiftOp D hD p.2))

include hDX hU hdis
/-- Commutant equality of the genuine transformed regular generators with
the scalar multiplication times finite matrix units generating the spatial
tensor-product von Neumann algebra. All multiplicities remain on r. -/
theorem actual_orbit_centralizer_eq :
    Set.centralizer (orbitRegularSet ρ D hD)=
      Set.centralizer (tensorUnitSet (Γ:=Γ) D hD) := by
  ext T
  constructor
  · intro hT
    have hchar (v:RealMat d) : T.comp (orbitDiagonalCharacter ρ D v)=(orbitDiagonalCharacter ρ D v).comp T := by
      have h := (Set.mem_centralizer_iff.mp hT) _ ⟨(v,1),rfl⟩
      change ((orbitDiagonalCharacter ρ D v).comp (orbitShiftOp D hD 1)).comp T =
        T.comp ((orbitDiagonalCharacter ρ D v).comp (orbitShiftOp D hD 1)) at h
      rw [orbitShift_one D hD] at h
      change (orbitDiagonalCharacter ρ D v * 1) * T=T*(orbitDiagonalCharacter ρ D v * 1) at h
      simpa only [mul_one] using! h.symm
    have hshift (g:Γ) : T.comp (orbitShiftOp D hD g)=(orbitShiftOp D hD g).comp T := by
      have h := (Set.mem_centralizer_iff.mp hT) _ ⟨(0,g),rfl⟩
      change ((orbitDiagonalCharacter ρ D 0).comp (orbitShiftOp D hD g)).comp T =
        T.comp ((orbitDiagonalCharacter ρ D 0).comp (orbitShiftOp D hD g)) at h
      rw [orbitChar_zero ρ D] at h
      change (1 * orbitShiftOp D hD g) * T=T*(1 * orbitShiftOp D hD g) at h
      simpa only [one_mul] using! h.symm
    apply Set.mem_centralizer_iff.mpr
    rintro _ ⟨a,ha,C,hC0,hC,t,s,rfl⟩
    have hDg:=orbit_characters_generate_diagonals ρ D hD hDX hU hdis T hchar
      (weightedCorner D a t) (weightedCorner_measurable D a ha t) hC0 (weightedCorner_bound D a hC0 hC t)
    change (orbitMatrixUnit D hD a ha hC0 hC t s).comp T=T.comp (orbitMatrixUnit D hD a ha hC0 hC t s)
    unfold orbitMatrixUnit
    rw [ContinuousLinearMap.comp_assoc,←hshift,←ContinuousLinearMap.comp_assoc,←hDg,
      ContinuousLinearMap.comp_assoc]
  · intro hT
    apply Set.mem_centralizer_iff.mpr
    rintro _ ⟨⟨v,g⟩,rfl⟩
    have hDg:=tensor_commutes_diagonal D hD T hT (matChar v ∘ orbitBase ρ D)
      ((matChar_cont v).measurable.comp (orbitBase_measurable ρ D)) (by norm_num:0≤(1:ℝ)) (fun p=>(matChar_norm v _).le)
    have hS:=tensor_commutes_shift D hD T hT g
    change T.comp (orbitDiagonalCharacter ρ D v)=(orbitDiagonalCharacter ρ D v).comp T at hDg
    change ((orbitDiagonalCharacter ρ D v).comp (orbitShiftOp D hD g)).comp T=
      T.comp ((orbitDiagonalCharacter ρ D v).comp (orbitShiftOp D hD g))
    rw [ContinuousLinearMap.comp_assoc,←hS,←ContinuousLinearMap.comp_assoc,←hDg,
      ContinuousLinearMap.comp_assoc]

lemma actual_conjugateRegular_range :
    conjugateOperator (actualOrbitHilbertEquiv ρ D hD hDX hU hdis) ''
       Set.range (regularOp (actualHaar ρ))=orbitRegularSet ρ D hD := by
  ext A
  constructor
  · rintro ⟨_,⟨g,rfl⟩,rfl⟩
    have h:actualGPair ρ (actualGCoords ρ g).1 (actualGCoords ρ g).2=g :=
      (actualGCoords ρ).symm_apply_apply g
    refine ⟨actualGCoords ρ g,?_⟩
    change (orbitDiagonalCharacter ρ D (actualGCoords ρ g).1).comp (orbitShiftOp D hD (actualGCoords ρ g).2)=_
    rw [←conjugateRegular_eq ρ D hD hDX hU hdis,h]
  · rintro ⟨⟨v,g⟩,rfl⟩
    exact ⟨_,⟨actualGPair ρ v g,rfl⟩,conjugateRegular_eq ρ D hD hDX hU hdis v g⟩

/-- Genuine spatial algebra realization as a double commutant of all
multiplication operators on D tensor the true countable matrix units,
acting trivially on the extra representation multiplicity. -/
theorem actual_VN_tensor_bicommutant :
    conjugateOperator (actualOrbitHilbertEquiv ρ D hD hDX hU hdis) ''
      (actualAmbientVN ρ:Set (HaarHilbert (actualHaar ρ)→L[ℂ]HaarHilbert (actualHaar ρ))) =
      Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
  change conjugateOperator (actualOrbitHilbertEquiv ρ D hD hDX hU hdis) ''
    (haarVNStarAlg (actualHaar ρ):Set (HaarHilbert (actualHaar ρ)→L[ℂ]HaarHilbert (actualHaar ρ))) = _
  rw [haarVNStarAlg_carrier,conjugate_centralizer,conjugate_centralizer,
    actual_conjugateRegular_range ρ D hD hDX hU hdis,actual_orbit_centralizer_eq ρ D hD hDX hU hdis]

omit hDX hU hdis in
theorem actual_VN_tensor_realization (hρ:Injective ρ)
    [DiscreteTopology (Set.range (matRep ρ))] :
    ∃(D:Set (RealMat d))(hD:MeasurableSet D),
      D⊆nonsingular d ∧ 0<(volume:Measure (RealMat d)) D ∧
      ∃U:HaarHilbert (actualHaar ρ)≃ₗᵢ[ℂ]orbitHilbert (Γ:=Γ) D,
        conjugateOperator U ''
          (actualAmbientVN ρ:Set (HaarHilbert (actualHaar ρ)→L[ℂ]HaarHilbert (actualHaar ρ))) =
          Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
  obtain ⟨D,hD,hDX,hpos,hU,hdis⟩:=actual_dual_domain_exists ρ hρ
  exact ⟨D,hD,hDX,hpos,actualOrbitHilbertEquiv ρ D hD hDX hU hdis,
    actual_VN_tensor_bicommutant ρ D hD hDX hU hdis⟩

end
end R407

end

/-! ## R407.ActualCornerWitness -/

@[expose] public section
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace
noncomputable section
open Classical
set_option maxHeartbeats 1000000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

def cornerField (E:Set (RealMat d)) (t₀:Γ) (x:RealMat d) (t s:Γ) : ℂ :=
  if t=t₀ ∧ s=t₀ then E.indicator (fun _=>1) x else 0

lemma cornerField_measurable (E:Set (RealMat d)) (hE:MeasurableSet E) (t₀ t s:Γ) :
    Measurable (fun x=>cornerField E t₀ x t s) := by
  by_cases h:t=t₀∧s=t₀
  · simpa [cornerField,h] using (measurable_const.indicator hE : Measurable (E.indicator (fun _=>(1:ℂ))))
  · simp [cornerField,h,measurable_const]

lemma cornerField_countable_energy (E:Set (RealMat d)) (t₀:Γ) (x:RealMat d) :
    ∑'t:Γ,∑'s:Γ,‖cornerField E t₀ x t s‖ₑ^2 =
      E.indicator (fun _=>(1:ℝ≥0∞)) x := by
  have hrow (t:Γ) (ht:t≠t₀) : (∑'s:Γ,‖cornerField E t₀ x t s‖ₑ^2)=0 := by
    simp [cornerField,ht]
  rw [tsum_eq_single t₀ hrow]
  rw [tsum_eq_single t₀]
  · by_cases hx:x∈E <;> simp [cornerField,hx]
  · intro s hs
    simp [cornerField,hs]

lemma cornerField_integrated_energy (D E:Set (RealMat d)) (hE:MeasurableSet E) (hED:E⊆D) (t₀:Γ) :
    ∫⁻x in D,∑'t:Γ,∑'s:Γ,‖cornerField E t₀ x t s‖ₑ^2 ∂volume=volume E := by
  simp_rw [cornerField_countable_energy]
  rw [lintegral_indicator hE,lintegral_const,one_mul,Measure.restrict_apply_univ]
  rw [Measure.restrict_apply hE,inter_eq_left.mpr hED]

/-- Exact Haar L² witness for every diagonal corner in the genuine Borel
transversal. This proves the square-energy computation underlying the
paper's trace argument, independently of an assumed Plancherel trace. -/
theorem actual_corner_L2_witnesses (hρ:Function.Injective ρ)
    [DiscreteTopology (Set.range (matRep ρ))] :
    ∃D:Set (RealMat d),MeasurableSet D ∧ D⊆nonsingular d ∧
      0<(volume:Measure (RealMat d)) D ∧
      ∀E:Set (RealMat d),MeasurableSet E→E⊆D→volume E<∞→∀t₀:Γ,
      ∃f:HaarHilbert (actualHaar ρ),ENNReal.ofReal (‖f‖^2)=volume E ∧
        ∀t s:Γ,(fun x=>actualField ρ (fun g=>partialCoefficients d (actualHaarToProduct ρ f) g) x t s)
          =ᵐ[volume.restrict D] (fun x=>cornerField E t₀ x t s) := by
  obtain ⟨D,hD,hDX,hpos,henergy,hrec⟩:=actual_all_field_recovery ρ hρ
  refine ⟨D,hD,hDX,hpos,fun E hE hED hEfin t₀=>?_⟩
  have hE' := cornerField_integrated_energy D E hE hED t₀
  obtain ⟨f,hfield⟩:=hrec (cornerField E t₀) (cornerField_measurable E hE t₀) (by rwa [hE'])
  have hb : ∫⁻x in D,∑'t:Γ,∑'s:Γ,‖actualField ρ
      (fun g=>partialCoefficients d (actualHaarToProduct ρ f) g) x t s‖ₑ^2 ∂volume =
      ∫⁻x in D,∑'t:Γ,∑'s:Γ,‖cornerField E t₀ x t s‖ₑ^2 ∂volume := by
    apply lintegral_congr_ae
    have h : ∀ᵐ x ∂(volume:Measure (RealMat d)).restrict D,∀t s:Γ,
      actualField ρ (fun g=>partialCoefficients d (actualHaarToProduct ρ f) g) x t s=cornerField E t₀ x t s :=
        ae_all_iff.mpr (fun t=>ae_all_iff.mpr (hfield t))
    filter_upwards [h] with x hx
    simp_rw [hx]
  exact ⟨f,(henergy f).symm.trans (hb.trans hE'),hfield⟩

def orbitCornerProj (D:Set (RealMat d)) (hD:MeasurableSet D) (E:Set (RealMat d))
    (hE:MeasurableSet E) (t:Γ) : orbitHilbert (Γ:=Γ) D→L[ℂ]orbitHilbert (Γ:=Γ) D :=
  orbitMatrixUnit D hD (fun x:D=>E.indicator (fun _=>(1:ℂ)) x.val)
    ((measurable_const.indicator hE).comp measurable_subtype_coe) (by norm_num:0≤(1:ℝ))
    (fun x=>by by_cases hx:x.val∈E <;> simp [hx]) t t

lemma orbitCornerProj_ae (D:Set (RealMat d)) (hD:MeasurableSet D) (E:Set (RealMat d))
    (hE:MeasurableSet E) (t:Γ) (f:orbitHilbert (Γ:=Γ) D) :
    (orbitCornerProj D hD E hE t f:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>if p.1.2=t ∧ p.1.1.val∈E then f p else 0 := by
  have h:=orbitMatrixUnit_ae D hD (fun x:D=>E.indicator (fun _=>(1:ℂ)) x.val)
    ((measurable_const.indicator hE).comp measurable_subtype_coe) (by norm_num:0≤(1:ℝ))
    (fun x=>by by_cases hx:x.val∈E <;> simp [hx]) t t f
  filter_upwards [h] with p hp
  change orbitMatrixUnit D hD _ _ _ _ t t f p=_
  rw [hp]
  by_cases hp1:p.1.2=t <;> by_cases hp2:p.1.1.val∈E <;> simp [hp1,hp2]
  exact congrArg (fun q=>f q) (Prod.ext (Prod.ext rfl hp1.symm) rfl)

theorem orbitCornerProj_projection (D:Set (RealMat d)) (hD:MeasurableSet D) (E:Set (RealMat d))
    (hE:MeasurableSet E) (t:Γ) :
    (orbitCornerProj D hD E hE t).comp (orbitCornerProj D hD E hE t)=orbitCornerProj D hD E hE t ∧
    IsSelfAdjoint (orbitCornerProj D hD E hE t) := by
  let Q:=orbitCornerProj D hD E hE t
  constructor
  · ext f
    have h1:=orbitCornerProj_ae D hD E hE t (Q f)
    have h2:=orbitCornerProj_ae D hD E hE t f
    filter_upwards [h1,h2] with p hp1 hp2
    change Q (Q f) p=Q f p
    rw [hp1,hp2]
    by_cases h:p.1.2=t∧p.1.1.val∈E <;> simp [h]
  · change ContinuousLinearMap.adjoint Q=Q
    apply ContinuousLinearMap.ext
    intro f
    apply ext_inner_left ℂ
    intro g
    rw [ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [orbitCornerProj_ae D hD E hE t g,orbitCornerProj_ae D hD E hE t f] with p hg hf
    change ⟪Q g p,f p⟫_ℂ=⟪g p,Q f p⟫_ℂ
    rw [show Q g p=if p.1.2=t∧p.1.1.val∈E then g p else 0 from hg,
      show Q f p=if p.1.2=t∧p.1.1.val∈E then f p else 0 from hf]
    by_cases h:p.1.2=t∧p.1.1.val∈E <;> simp [h]

end
end R407

end
