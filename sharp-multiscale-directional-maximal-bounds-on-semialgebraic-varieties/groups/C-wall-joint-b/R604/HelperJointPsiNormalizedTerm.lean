module
public import R604.HelperJointPsiNormalize
@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1000000

def normalizedTermPacket {s d:ℕ}(Ψ:AmbientPacket s)(I:Fin s→Finset (Fin d))(B:ℝ)(hB:1≤B)(p:Fin d→Bool):AmbientPacket d:=
  psiReflectPacket (jointPsiNormalizedPacket Ψ (formalSubsetSum I) B hB) p
    (jointPsiNormalizedPacket_unit Ψ (formalSubsetSum I) B hB)

theorem normalizedTermPacket_unit {s d:ℕ}(Ψ:AmbientPacket s)(I:Fin s→Finset (Fin d))(B:ℝ)(hB:1≤B)(p:Fin d→Bool):
    JointPsiUnitSupport (normalizedTermPacket Ψ I B hB p):=
  psiReflectPacket_unit _ _ _

theorem actual_augmented_substitution_normalized_symbol {n s d q:ℕ}(Ψ:AmbientPacket s)
    (I:Fin s→Finset (Fin d))(B:ℝ)(hB:1≤B)(w:Fin d→Ambient n)(c:Fin d→ℝ)(u:Fin q→Ambient n)(ξ:Ambient n):
    ((jointPsiSubstitutionOp Ψ I B hB w c).mul (actualDirectionalSignProduct u)).value ξ=
      (actualAugmentedPsiSymbol (normalizedTermPacket Ψ I B hB (fun j=>decide (0≤c j))) w u (fun j=>|c j|/(2*B))).value ξ:=by
  have hB0:0<2*B:=by linarith
  let a:=formalSubsetSum I
  change (jointPsiSubstitutionOp Ψ I B hB w c).value ξ*(actualDirectionalSignProduct u).value ξ=
    (normalizedTermPacket Ψ I B hB (fun j=>decide (0≤c j))) (actualPsiArguments w (fun j=>|c j|/(2*B)) ξ)*(actualDirectionalSignProduct u).value ξ
  rw [jointPsiSubstitutionOp_value]
  unfold normalizedTermPacket
  rw [psiReflectPacket_apply,jointPsiNormalizedPacket_apply]
  unfold jointPsiNormalizedValue jointPsiFormalValue
  have h:psiDilateMap d (2*B) (psiReflection (fun j=>decide (0≤c j)) (actualPsiArguments w (fun j=>|c j|/(2*B)) ξ))=
      WithLp.toLp 2 (fun j=>c j*⟪ξ,w j⟫_ℝ):=by
    ext j
    rw [psiDilateMap_coord,psiReflection_coord,actualPsiArguments_coord]
    change 2*B*(psiReflectionSign (fun j=>decide (0≤c j)) j*(|c j|/(2*B)*⟪ξ,w j⟫_ℝ))=_
    calc
      _=(psiReflectionSign (fun j=>decide (0≤c j)) j*|c j|)*⟪ξ,w j⟫_ℝ:=by field_simp
      _=_:=by rw [psiReflection_scaled c j]
  rw [h]
  have heq:jointPsiLinearMap (formalSubsetSum I) (WithLp.toLp 2 (fun j=>c j*⟪ξ,w j⟫_ℝ))=
      WithLp.toLp 2 (fun i=>∑j∈I i,c j*⟪ξ,w j⟫_ℝ):=by
    ext i
    rw [jointPsiLinearMap_coord,formalSubsetSum_apply]
  rw [heq]

theorem actual_augmented_substitution_normalized_le {n s d q:ℕ}{α:Type*}(Ψ:AmbientPacket s)
    (E:Finset α)(w:α→Fin d→Ambient (n+1))(u:α→Fin q→Ambient (n+1))
    (I:Fin s→Finset (Fin d))(B:ℝ)(hB:1≤B)(z:α)(hz:z∈E)(c:Fin d→ℝ)(f:AmbientL2 (n+1)):
    ∀ᵐx:Ambient (n+1)∂volume,
      ENNReal.ofReal ‖actualBoundedMultiplier ((jointPsiSubstitutionOp Ψ I B hB (w z) c).mul (actualDirectionalSignProduct (u z))) f x‖≤
      ⨆p:Fin d→Bool,augmentedPsiMaxRat (normalizedTermPacket Ψ I B hB p) E w u f x:=by
  let p:=fun j=>decide (0≤c j)
  let r:=fun j=>|c j|/(2*B)
  have hR:∀j,0≤r j:=fun j=>div_nonneg (abs_nonneg _) (by linarith)
  rw [actualBoundedMultiplier_symbol_congr _ _ (actual_augmented_substitution_normalized_symbol Ψ I B hB (w z) c (u z)) f]
  filter_upwards [actual_augmentedPsi_radius_nonneg_le (normalizedTermPacket Ψ I B hB p) E w u f hz r hR] with x hx
  exact hx.trans (le_iSup (fun p=>augmentedPsiMaxRat (normalizedTermPacket Ψ I B hB p) E w u f x) p)

end
end R604
