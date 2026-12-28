module
public import R564R566.ConvergenceFactor
public import Mathlib.Probability.ProductMeasure
@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators ENNReal Topology
namespace PTZ.R564R566

universe convU

abbrev DirectionPath := ∀i:ℕ,convRows (convergenceTable i)

def directionMeasure (i:ℕ) : Measure (convRows (convergenceTable i)) :=
  (rowPi (convergenceTable i).w (convergenceTable i).r).toMeasure

instance (i:ℕ) : IsProbabilityMeasure (directionMeasure i) := PMF.toMeasure.isProbabilityMeasure _

def directionPathMeasure : Measure DirectionPath := Measure.infinitePi directionMeasure

instance : IsProbabilityMeasure directionPathMeasure := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi directionMeasure))

def convergencePathCoeff (P:ℕ→ℕ) (p:DirectionPath) (i j:ℕ) : ℤ :=
  if h:j < (convergenceTable i).r then
    ∑x:Fin (2*(convergenceTable i).p-2),
      (P (blockIndex stageDim i ((tensorCoord (convergenceTable i).r (2*(convergenceTable i).p-2)) (⟨j,h⟩,x)).castSucc):ℤ)*
        convDirection (convergenceTable i) (p i ⟨j,h⟩) x
  else 0

theorem convergencePathCoeff_measurable (P:ℕ→ℕ) (i j:ℕ) : Measurable (fun p:DirectionPath=>convergencePathCoeff P p i j) := by
  by_cases h:j < (convergenceTable i).r
  · let f:convRows (convergenceTable i)→ℤ := fun e=>
      ∑x:Fin (2*(convergenceTable i).p-2),
        (P (blockIndex stageDim i ((tensorCoord (convergenceTable i).r (2*(convergenceTable i).p-2)) (⟨j,h⟩,x)).castSucc):ℤ)*
          convDirection (convergenceTable i) (e ⟨j,h⟩) x
    have hf : Measurable f := measurable_of_countable f
    have hh := hf.comp (measurable_pi_apply i : Measurable (fun p:DirectionPath=>p i))
    simpa [Function.comp_def,convergencePathCoeff,h,f] using hh
  · simp [convergencePathCoeff,h]

theorem effectiveCode_path (P:ℕ→ℕ) (p:DirectionPath) (i:ℕ)
    (t:Fin (convergenceTable i).r→Fin (convH (convergenceTable i) 1)) :
    effectiveCode P i (masterEffective (convergenceTable i) (t,p i)) =
      ∑j:Fin (convergenceTable i).r,convergencePathCoeff P p i j.val*( (t j).val+1:ℕ) := by
  let T:=convergenceTable i
  let E:=tensorCoord T.r (2*T.p-2)
  change (∑j:Fin (tensorBlockDim T.r (2*T.p-2)),(P (blockIndex stageDim i j.castSucc):ℤ)*
    tensorPack T.r _ (masterEffective T (t,p i)) j)=_
  rw [←Fintype.sum_equiv E (fun x=>(P (blockIndex stageDim i (E x).castSucc):ℤ)*
    tensorPack T.r _ (masterEffective T (t,p i)) (E x)) _ (fun _=>rfl),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j hj
  rw [convergencePathCoeff,dif_pos j.isLt,sum_mul]
  apply sum_congr rfl
  intro x hx
  have he : tensorPack T.r (2*T.p-2) (masterEffective T (t,p i)) (E (j,x)) =
     masterEffective T (t,p i) j x := by unfold tensorPack;rw [E.symm_apply_apply]
  rw [he,masterEffective_multiplier_literal]
  simp [Pi.smul_apply,nsmul_eq_mul]
  ring

def pathBoxes (P:ℕ→ℕ) (p:DirectionPath) : ParameterBoxes :=
  convergenceBoxes (fun i=>(convergenceTable i).r) (fun i=>(convergenceTable i).D)
    (convergenceM.{convU}) (fun i=>i+3) (convergencePathCoeff P p) (fun i=>(orderPosition P i:ℤ))
    (fun i=>by positivity) convergenceM_pos.{convU}

def terminalSet (P:ℕ→ℕ) (i:ℕ) : Finset ℤ :=
  (Icc (1:ℤ) (convergenceM.{convU} i:ℤ)).image (fun t=>(orderPosition P i:ℤ)*t)

theorem terminalSet_nonempty (P:ℕ→ℕ) (i:ℕ) : (terminalSet.{convU} P i).Nonempty := by
  unfold terminalSet
  refine ⟨(orderPosition P i:ℤ)*1,mem_image.mpr ⟨1,mem_Icc.mpr ⟨le_rfl,?_⟩,rfl⟩⟩
  exact_mod_cast convergenceM_pos.{convU} i

theorem pathBoxes_absorbs (P:ℕ→ℕ) (p:DirectionPath) :
    Absorbs (boxRho (pathBoxes.{convU} P p)) (boxGamma (pathBoxes.{convU} P p))
      (boxTerminals (pathBoxes.{convU} P p)) := by
  unfold pathBoxes
  apply convergenceBoxes_absorbs
  · intro i
    have hLog : 0 ≤ Real.log (1+((convergenceTable i).r:ℝ)) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) (convergenceTable i).r])
    refine le_trans ?_ (convergenceTable i).D_large
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) i]
  · intro i
    have h := (convergenceM_gate.{convU} i).2.2.2.1
    refine le_trans ?_ h
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) i]

def pathParameterLaw (P:ℕ→ℕ) (p:DirectionPath) : IntegerParameterLaw where
  rho:=boxRho (pathBoxes.{convU} P p)
  gamma:=boxGamma (pathBoxes.{convU} P p)
  terminals:=boxTerminals (pathBoxes.{convU} P p)
  rho_prob u i:=lawProb_mul (lawProb_prod _ _ (fun _ _=>scaledLaw_prob _ (uniformIntLaw_prob ((pathBoxes.{convU} P p).H_pos u i))))
    (scaledLaw_prob _ (uniformIntLaw_prob ((pathBoxes.{convU} P p).J_pos u i)))
  gamma_prob u i:=lawProb_prod _ _ (fun _ _=>scaledLaw_prob _ (uniformIntLaw_prob ((pathBoxes.{convU} P p).H_pos u i)))
  nonempty_terminal:=terminalSet_nonempty.{convU} P
  absorption:=pathBoxes_absorbs.{convU} P p

theorem pathParameterLaw_terminal (P:ℕ→ℕ) (p:DirectionPath) :
    (pathParameterLaw.{convU} P p).terminals=terminalSet.{convU} P := rfl

set_option maxHeartbeats 1000000 in
theorem scaledUniform_coeff_measurable {X:Type*} [MeasurableSpace X] {c:X→ℤ} {H:X→ℕ}
    (hc:Measurable c) (hH:Measurable H) (n:ℤ) :
    Measurable (fun x=>(scaledLaw (c x) (uniformIntLaw (H x))).coeff n) := by
  let g:ℤ×ℕ→ℝ:=fun z=>(scaledLaw z.1 (uniformIntLaw z.2)).coeff n
  have hg : Measurable g := measurable_of_countable g
  have hp : Measurable (fun x:X=>(c x,H x)) := hc.prodMk hH
  change Measurable (g∘fun x:X=>(c x,H x))
  exact hg.comp hp

theorem pathGamma_measurable (P:ℕ→ℕ) (i:ℕ) (n:ℤ) :
    Measurable (fun z:DirectionPath×ℝ=>((pathParameterLaw.{convU} P z.1).gamma z.2 i).coeff n) := by
  apply coefficient_prod_measurable (range (convergenceTable i).r)
  intro j q
  exact scaledUniform_coeff_measurable ((convergencePathCoeff_measurable P i j).comp measurable_fst)
    ((stageH_measurable (convergenceTable i).D).comp measurable_snd) q

theorem pathRho_measurable (P:ℕ→ℕ) (i:ℕ) (n:ℤ) :
    Measurable (fun z:DirectionPath×ℝ=>((pathParameterLaw.{convU} P z.1).rho z.2 i).coeff n) := by
  apply coefficient_mul_measurable
  · exact pathGamma_measurable.{convU} P i
  · intro q
    exact scaledUniform_coeff_measurable measurable_const
      ((stageJ_measurable (convergenceM_pos.{convU} i) (i+3)).comp measurable_snd) q

end PTZ.R564R566
