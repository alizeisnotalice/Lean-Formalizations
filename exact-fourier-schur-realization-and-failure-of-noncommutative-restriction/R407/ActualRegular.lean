module

public import R407.ActualOverlapFinal

/-! ## R407.ActualGroup -/

@[expose] public section
namespace R407
open MeasureTheory Matrix Set Function
noncomputable section

variable {d : ℕ} {Γ : Type*} [Group Γ]

def matrixAut (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) (g:Γ) : MulAut (Multiplicative (RealMat d)) where
  toFun x := Multiplicative.ofAdd (matrixAction ρ g (Multiplicative.toAdd x))
  invFun x := Multiplicative.ofAdd (matrixAction ρ g⁻¹ (Multiplicative.toAdd x))
  left_inv x := by
    change matrixAction ρ g⁻¹ (matrixAction ρ g x.toAdd)=x.toAdd
    rw [← matrixAction_mul,inv_mul_cancel,matrixAction_one]
  right_inv x := by
    change matrixAction ρ g (matrixAction ρ g⁻¹ x.toAdd)=x.toAdd
    rw [← matrixAction_mul,mul_inv_cancel,matrixAction_one]
  map_mul' x y := by
    change matrixAction ρ g (x.toAdd+y.toAdd)=matrixAction ρ g x.toAdd+matrixAction ρ g y.toAdd
    change alphaAct (ρ g) (x.toAdd+y.toAdd)=alphaAct (ρ g) x.toAdd+alphaAct (ρ g) y.toAdd
    exact Matrix.mul_add _ _ _

def matrixAutHom (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) :
    Γ →* MulAut (Multiplicative (RealMat d)) where
  toFun := matrixAut ρ
  map_one' := by
    apply MulEquiv.ext; intro x; exact matrixAction_one ρ x.toAdd
  map_mul' g h := by
    apply MulEquiv.ext; intro x; exact matrixAction_mul ρ g h x.toAdd

abbrev ActualG (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) :=
  SemidirectProduct (Multiplicative (RealMat d)) Γ (matrixAutHom ρ)

def actualGCoords (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) : ActualG ρ ≃ (RealMat d × Γ) where
  toFun g := (g.left.toAdd,g.right)
  invFun p := ⟨Multiplicative.ofAdd p.1,p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def actualGPair (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) (v:RealMat d) (g:Γ) : ActualG ρ :=
  (actualGCoords ρ).symm (v,g)

@[simp] lemma actualG_coords_pair (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) (v:RealMat d) (g:Γ) :
    actualGCoords ρ (actualGPair ρ v g)=(v,g) := rfl

theorem actualG_mul (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) (v w:RealMat d) (g h:Γ) :
    actualGPair ρ v g * actualGPair ρ w h = actualGPair ρ (v+matrixAction ρ g w) (g*h) := rfl

theorem actualG_inv (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) (v:RealMat d) (g:Γ) :
    (actualGPair ρ v g)⁻¹ = actualGPair ρ (-matrixAction ρ g⁻¹ v) g⁻¹ := by
  apply (actualGCoords ρ).injective
  change (matrixAction ρ g⁻¹ (-v),g⁻¹)=(-matrixAction ρ g⁻¹ v,g⁻¹)
  congr 1
  change alphaAct (ρ g⁻¹) (-v) = -(alphaAct (ρ g⁻¹) v)
  let A : Matrix (Fin d) (Fin d) ℝ := (ρ g⁻¹).val
  let X : Matrix (Fin d) (Fin d) ℝ := v
  change A * (-X) = -(A * X)
  exact Matrix.mul_neg A X

theorem actualG_conj (ρ:Γ →* SpecialLinearGroup (Fin d) ℝ) (v:RealMat d) (g:Γ) :
    actualGPair ρ 0 g * actualGPair ρ v 1 * (actualGPair ρ 0 g)⁻¹ =
      actualGPair ρ (matrixAction ρ g v) 1 := by
  rw [actualG_mul,actualG_inv,actualG_mul]
  have hz (h:Γ) : matrixAction ρ h (0:RealMat d)=0 := by
    change alphaAct (ρ h) 0=0; simp [alphaAct]
  simp [hz]

section Coordinates
variable (ρ : Γ →* SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
instance actualGTopology : TopologicalSpace (ActualG ρ) := TopologicalSpace.induced (actualGCoords ρ) inferInstance
instance actualGMeasurable : MeasurableSpace (ActualG ρ) := MeasurableSpace.comap (actualGCoords ρ) inferInstance

def actualGHomeo : ActualG ρ ≃ₜ (RealMat d × Γ) where
  toEquiv := actualGCoords ρ
  continuous_toFun := continuous_induced_dom
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    have he : ((actualGCoords ρ) : ActualG ρ → RealMat d × Γ) ∘
        (actualGCoords ρ).symm = id := funext (actualGCoords ρ).apply_symm_apply
    change Continuous ((actualGCoords ρ) ∘ (actualGCoords ρ).symm)
    rw [he]
    exact continuous_id

def actualGMeasEquiv : ActualG ρ ≃ᵐ (RealMat d × Γ) where
  toEquiv := actualGCoords ρ
  measurable_toFun := by intro S hS; exact ⟨S,hS,rfl⟩
  measurable_invFun := by
    intro S hS
    obtain ⟨T,hT,rfl⟩ := hS
    simpa only [← preimage_comp,Equiv.self_comp_symm,preimage_id] using hT

instance : T2Space (ActualG ρ) := (actualGHomeo ρ).symm.t2Space
instance : LocallyCompactSpace (ActualG ρ) :=
  (actualGHomeo ρ).isEmbedding.isInducing.locallyCompactSpace (by rw [(actualGHomeo ρ).surjective.range_eq]; exact isClosed_univ.isLocallyClosed)
instance [Countable Γ] : SecondCountableTopology (ActualG ρ) := by
  letI : SecondCountableTopology Γ := DiscreteTopology.secondCountableTopology_of_countable
  exact (actualGHomeo ρ).secondCountableTopology

lemma action_continuous_joint : Continuous (fun p:RealMat d × Γ=>matrixAction ρ p.2 p.1) :=
  continuous_prod_of_discrete_right.mpr (matrixAction_cont ρ)

instance : ContinuousMul (ActualG ρ) := by
  constructor
  apply continuous_induced_rng.mpr
  change Continuous (fun p:ActualG ρ × ActualG ρ=> actualGCoords ρ (p.1*p.2))
  have hc := (actualGHomeo ρ).continuous
  have h1 : Continuous (fun p:ActualG ρ × ActualG ρ=>(actualGCoords ρ p.1).1+
      matrixAction ρ (actualGCoords ρ p.1).2 (actualGCoords ρ p.2).1) :=
    (hc.comp continuous_fst).fst.add ((action_continuous_joint ρ).comp
      ((hc.comp continuous_snd).fst.prodMk (hc.comp continuous_fst).snd))
  have h2 : Continuous (fun p:ActualG ρ × ActualG ρ=>(actualGCoords ρ p.1).2*(actualGCoords ρ p.2).2) :=
    (continuous_of_discreteTopology : Continuous (fun q:Γ×Γ=>q.1*q.2)).comp ((hc.comp continuous_fst).snd.prodMk (hc.comp continuous_snd).snd)
  exact h1.prodMk h2

instance : ContinuousInv (ActualG ρ) := by
  constructor
  apply continuous_induced_rng.mpr
  change Continuous (fun p:ActualG ρ=> actualGCoords ρ p⁻¹)
  have hc := (actualGHomeo ρ).continuous
  have h1 : Continuous (fun p:ActualG ρ=>matrixAction ρ ((actualGCoords ρ p).2)⁻¹ (-(actualGCoords ρ p).1)) :=
    (action_continuous_joint ρ).comp (hc.fst.neg.prodMk ((continuous_of_discreteTopology : Continuous (fun q:Γ=>q⁻¹)).comp hc.snd))
  have h2 : Continuous (fun p:ActualG ρ=>((actualGCoords ρ p).2)⁻¹) :=
    (continuous_of_discreteTopology : Continuous (fun q:Γ=>q⁻¹)).comp hc.snd
  exact h1.prodMk h2

instance : IsTopologicalGroup (ActualG ρ) := ⟨⟩

def actualHaar : Measure (ActualG ρ) :=
  Measure.map (actualGMeasEquiv ρ).symm ((volume:Measure (RealMat d)).prod Measure.count)

lemma actualHaar_coords :
    MeasurePreserving (actualGMeasEquiv ρ) (actualHaar ρ)
      ((volume:Measure (RealMat d)).prod Measure.count) :=
  MeasurePreserving.symm (actualGMeasEquiv ρ).symm ⟨(actualGMeasEquiv ρ).symm.measurable,rfl⟩

lemma leftCoords_preserving (v:RealMat d) (g:Γ) [Countable Γ] :
    MeasurePreserving (fun p:RealMat d×Γ=>(v+matrixAction ρ g p.1,g*p.2))
      ((volume:Measure (RealMat d)).prod Measure.count) (volume.prod Measure.count) := by
  haveI : (volume : Measure (RealMat d)).IsAddHaarMeasure := by
    change (volume : Measure (Fin d → Fin d → ℝ)).IsAddHaarMeasure
    rw [volume_pi]
    letI : (volume : Measure (Fin d → ℝ)).IsAddHaarMeasure := by rw [volume_pi]; infer_instance
    infer_instance
  letI : MeasurableMul Γ := ⟨fun _=>measurable_of_countable _,fun _=>measurable_of_countable _⟩
  exact ((measurePreserving_add_left volume v).comp (matrixAction_measurePreserving ρ g)).prod
    (measurePreserving_mul_left Measure.count g)

lemma rightCoords_preserving (v:RealMat d) (g:Γ) [Countable Γ] :
    MeasurePreserving (fun p:RealMat d×Γ=>(p.1+matrixAction ρ p.2 v,p.2*g))
      ((volume:Measure (RealMat d)).prod Measure.count) (volume.prod Measure.count) := by
  haveI : (volume : Measure (RealMat d)).IsAddHaarMeasure := by
    change (volume : Measure (Fin d → Fin d → ℝ)).IsAddHaarMeasure
    rw [volume_pi]
    letI : (volume : Measure (Fin d → ℝ)).IsAddHaarMeasure := by rw [volume_pi]; infer_instance
    infer_instance
  letI : MeasurableMul Γ := ⟨fun _=>measurable_of_countable _,fun _=>measurable_of_countable _⟩
  have hf := measurePreserving_mul_right (Measure.count:Measure Γ) g
  have hsk : MeasurePreserving (fun p:Γ×RealMat d=>(p.1*g,p.2+matrixAction ρ p.1 v))
      (Measure.count.prod (volume:Measure (RealMat d))) (Measure.count.prod volume) := by
    apply hf.skew_product (g:=fun t w=>w+matrixAction ρ t v)
    · exact measurable_snd.add ((measurable_of_countable (fun t:Γ=>matrixAction ρ t v)).comp measurable_fst)
    · exact Filter.Eventually.of_forall (fun t=>(measurePreserving_add_right volume (matrixAction ρ t v)).map_eq)
  exact (Measure.measurePreserving_swap (μ:=Measure.count) (ν:=volume)).comp
    (hsk.comp (Measure.measurePreserving_swap (μ:=volume) (ν:=Measure.count)))

/-- Actual product Haar measure is invariant under both translations, with
the exact determinant-one semidirect product group law. -/
theorem actualHaar_both_invariant [Countable Γ] :
    (actualHaar ρ).IsMulLeftInvariant ∧ (actualHaar ρ).IsMulRightInvariant := by
  constructor <;> constructor <;> intro g
  · have h := ((actualHaar_coords ρ).symm (actualGMeasEquiv ρ)).comp
      ((leftCoords_preserving ρ (actualGCoords ρ g).1 (actualGCoords ρ g).2).comp (actualHaar_coords ρ))
    exact h.map_eq
  · have h := ((actualHaar_coords ρ).symm (actualGMeasEquiv ρ)).comp
      ((rightCoords_preserving ρ (actualGCoords ρ g).1 (actualGCoords ρ g).2).comp (actualHaar_coords ρ))
    exact h.map_eq

instance actualG_BorelSpace [Countable Γ] [BorelSpace Γ] : BorelSpace (ActualG ρ) := by
  constructor
  change MeasurableSpace.comap (actualGCoords ρ) inferInstance = borel (ActualG ρ)
  rw [borel_comap,← BorelSpace.measurable_eq (X:=RealMat d×Γ)]

theorem actualHaar_isHaar [Countable Γ] [BorelSpace Γ] :
    (actualHaar ρ).IsHaarMeasure := by
  letI : (Measure.count : Measure Γ).IsOpenPosMeasure :=
    ⟨fun U _ hU=>Measure.count_ne_zero hU⟩
  letI : IsFiniteMeasureOnCompacts (Measure.count : Measure Γ) := by
    constructor
    intro K hK
    rw [Measure.count_apply_finite K (hK.finite_of_discrete)]
    exact ENNReal.natCast_lt_top _
  letI : IsFiniteMeasureOnCompacts (actualHaar ρ) :=
    Measure.IsFiniteMeasureOnCompacts.map _ (actualGHomeo ρ).symm
  letI : (actualHaar ρ).IsOpenPosMeasure :=
    (actualGHomeo ρ).symm.continuous.isOpenPosMeasure_map (actualGHomeo ρ).symm.surjective
  letI := (actualHaar_both_invariant ρ).1
  exact ⟨⟩

end Coordinates
end
end R407

end

/-! ## R407.ActualRegular -/

@[expose] public section
namespace R407
open MeasureTheory
open scoped ENNReal Pointwise
noncomputable section

section Generic
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
variable (μ:Measure G) [μ.IsMulLeftInvariant]

abbrev HaarHilbert := Lp ℂ 2 μ

def regularIso (g:G) : HaarHilbert μ →ₗᵢ[ℂ] HaarHilbert μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x=>g⁻¹*x) (measurePreserving_mul_left μ g⁻¹)

def regularOp (g:G) : HaarHilbert μ →L[ℂ] HaarHilbert μ := (regularIso μ g).toContinuousLinearMap

lemma regularOp_ae (g:G) (x:HaarHilbert μ) :
    (regularOp μ g x : G → ℂ)=ᵐ[μ] fun t=>x (g⁻¹*t) :=
  Lp.coeFn_compMeasurePreserving x (measurePreserving_mul_left μ g⁻¹)

lemma regularOp_mul (g h:G) : regularOp μ (g*h)=regularOp μ g*regularOp μ h := by
  ext x
  have he := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (regularOp_ae μ h x)
  filter_upwards [regularOp_ae μ (g*h) x,regularOp_ae μ g (regularOp μ h x),he] with t h1 h2 h3
  change regularOp μ (g*h) x t=regularOp μ g (regularOp μ h x) t
  rw [h1,h2,h3]
  simp [mul_assoc]

lemma regularOp_one : regularOp μ (1:G)=1 := by
  ext x
  filter_upwards [regularOp_ae μ (1:G) x] with t ht
  change regularOp μ 1 x t=x t
  simpa using ht

lemma regularOp_star (g:G) : star (regularOp μ g)=regularOp μ g⁻¹ := by
  have hnorm : ∀ x:HaarHilbert μ,‖regularOp μ g x‖=‖x‖ :=
    fun x=>(regularIso μ g).norm_map x
  have hA := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (regularOp μ g)).mp hnorm
  have hB : star (regularOp μ g)*regularOp μ g=1 := hA
  have hC : regularOp μ g*regularOp μ g⁻¹=1 := by rw [←regularOp_mul,mul_inv_cancel,regularOp_one]
  calc star (regularOp μ g)=star (regularOp μ g)*1 := by simp
    _=star (regularOp μ g)*(regularOp μ g*regularOp μ g⁻¹) := by rw [hC]
    _=(star (regularOp μ g)*regularOp μ g)*regularOp μ g⁻¹ := by rw [mul_assoc]
    _=regularOp μ g⁻¹ := by rw [hB,one_mul]

lemma regularOp_range_star :
    star (Set.range (regularOp μ))=Set.range (regularOp μ) := by
  ext x
  change star x ∈ Set.range (regularOp μ) ↔ x ∈ Set.range (regularOp μ)
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨g⁻¹,?_⟩
    rw [←regularOp_star,hg,star_star]
  · rintro ⟨g,rfl⟩
    exact ⟨g⁻¹,(regularOp_star μ g).symm⟩

def haarVNStarAlg : StarSubalgebra ℂ (HaarHilbert μ →L[ℂ] HaarHilbert μ) :=
  StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ (Set.range (regularOp μ)) :
      Set (HaarHilbert μ →L[ℂ] HaarHilbert μ))

lemma haarVNStarAlg_carrier :
    (haarVNStarAlg μ : Set (HaarHilbert μ →L[ℂ] HaarHilbert μ)) =
      Set.centralizer (Set.centralizer (Set.range (regularOp μ))) := by
  unfold haarVNStarAlg
  rw [StarSubalgebra.coe_centralizer_centralizer,regularOp_range_star,Set.union_self]

/-- Genuine group von Neumann algebra on the actual Haar Hilbert space. -/
def haarVN : VonNeumannAlgebra (HaarHilbert μ) where
  toStarSubalgebra := haarVNStarAlg μ
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer (haarVNStarAlg μ : Set (HaarHilbert μ →L[ℂ] HaarHilbert μ))) = (haarVNStarAlg μ : Set (HaarHilbert μ →L[ℂ] HaarHilbert μ))
    rw [haarVNStarAlg_carrier]
    simp

lemma regularOp_mem_haarVN (g:G) : regularOp μ g ∈ haarVN μ := by
  change regularOp μ g ∈ (haarVNStarAlg μ:Set (HaarHilbert μ →L[ℂ] HaarHilbert μ))
  rw [haarVNStarAlg_carrier]
  exact Set.subset_centralizer_centralizer ⟨g,rfl⟩

end Generic

section Realization
variable {d : ℕ} {Γ : Type*} [Group Γ] [Countable Γ]
variable (ρ:Γ →* Matrix.SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [BorelSpace Γ]

local instance : (actualHaar ρ).IsMulLeftInvariant := (actualHaar_both_invariant ρ).1
local instance : MeasurableMul (ActualG ρ) := ⟨fun g => (continuous_const.mul continuous_id).measurable,fun g=>(continuous_id.mul continuous_const).measurable⟩

def actualAmbientVN : VonNeumannAlgebra (HaarHilbert (actualHaar ρ)) := haarVN (actualHaar ρ)

lemma actual_leftRegular_formula (v:RealMat d) (g:Γ) (f:HaarHilbert (actualHaar ρ)) :
    (regularOp (actualHaar ρ) (actualGPair ρ v g) f : ActualG ρ → ℂ) =ᵐ[actualHaar ρ]
    fun x=>f (actualGPair ρ (matrixAction ρ g⁻¹ ((actualGCoords ρ x).1-v)) (g⁻¹*(actualGCoords ρ x).2)) := by
  filter_upwards [regularOp_ae (actualHaar ρ) (actualGPair ρ v g) f] with x hx
  rw [hx]
  have he : actualGPair ρ (actualGCoords ρ x).1 (actualGCoords ρ x).2=x :=
    (actualGCoords ρ).symm_apply_apply x
  conv_lhs => rw [←he,actualG_inv,actualG_mul]
  congr 1
  congr 1
  change -(alphaAct (ρ g⁻¹) v)+alphaAct (ρ g⁻¹) (actualGCoords ρ x).1 =
    alphaAct (ρ g⁻¹) ((actualGCoords ρ x).1-v)
  unfold alphaAct
  change -rmatMul (ρ g⁻¹).val v + rmatMul (ρ g⁻¹).val (actualGCoords ρ x).1 = rmatMul (ρ g⁻¹).val ((actualGCoords ρ x).1-v)
  let A : Matrix (Fin d) (Fin d) ℝ := (ρ g⁻¹).val
  let V : Matrix (Fin d) (Fin d) ℝ := v
  let W : Matrix (Fin d) (Fin d) ℝ := (actualGCoords ρ x).1
  change -(A * V) + A * W = A * (W - V)
  rw [Matrix.mul_sub]
  abel

end Realization
end
end R407

end
