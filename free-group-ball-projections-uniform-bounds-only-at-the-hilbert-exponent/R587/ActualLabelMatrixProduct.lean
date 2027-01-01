module
public import R587.PublicPaperVocabulary
public import R587.ActualLabelMatrixEmbedding
public import R587.ActualLabelConjugateProjection
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
open CStarMatrix
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}

-- R587.labelMatrix is defined in the literal public mathematical vocabulary.

def labelRow (a:Fin k→unitary A)(Q:TracialProjection A)(o:Fin k):CStarMatrix (Fin k) (Fin k) A:=
  ofMatrix (fun i j=>if i=o then (a j:A)*Q.val else 0)

def labelColumn (b:Fin k→unitary A)(Q:TracialProjection A)(o:Fin k):CStarMatrix (Fin k) (Fin k) A:=
  ofMatrix (fun i j=>if j=o then Q.val*(b i:A) else 0)

theorem labelRow_square (a:Fin k→unitary A)(Q:TracialProjection A)(o:Fin k):
    labelRow a Q o*star (labelRow a Q o)=labelSingleEntry o (∑ j:Fin k,labelConjugate a Q.val j):=by
  ext i j
  rw [CStarMatrix.mul_apply,labelSingleEntry_apply]
  change (∑ l:Fin k,(if i=o then (a l:A)*Q.val else 0)*star (if j=o then (a l:A)*Q.val else 0))=_
  by_cases hi:i=o <;> by_cases hj:j=o <;> simp [hi,hj,star_mul,show star Q.val=Q.val from Q.selfadjoint]
  apply Finset.sum_congr rfl
  intro l hl
  unfold labelConjugate
  rw [←mul_assoc, mul_assoc (a l:A),Q.idem,mul_assoc]

theorem labelColumn_square (b:Fin k→unitary A)(Q:TracialProjection A)(o:Fin k):
    star (labelColumn b Q o)*labelColumn b Q o=labelSingleEntry o
      (∑ j:Fin k,labelConjugate (fun j=>star (b j)) Q.val j):=by
  ext i j
  rw [CStarMatrix.mul_apply,labelSingleEntry_apply]
  change (∑ l:Fin k,star (if i=o then Q.val*(b l:A) else 0)*(if j=o then Q.val*(b l:A) else 0))=_
  by_cases hi:i=o <;> by_cases hj:j=o <;> simp [hi,hj,star_mul,show star Q.val=Q.val from Q.selfadjoint]
  apply Finset.sum_congr rfl
  intro l hl
  unfold labelConjugate
  simp only [Unitary.coe_star,star_star]
  rw [mul_assoc,←mul_assoc Q.val Q.val,Q.idem,←mul_assoc]

theorem labelMatrix_product (a b:Fin k→unitary A)(Q:TracialProjection A)(o:Fin k)
    (X:CStarMatrix (Fin k) (Fin k) (CornerType Q)):
    labelRow a Q o*labelCornerMatrixEmbed Q X*labelColumn b Q o=labelSingleEntry o (labelMatrix a b Q X):=by
  ext i j
  rw [CStarMatrix.mul_apply,labelSingleEntry_apply]
  simp only [CStarMatrix.mul_apply,labelCornerMatrixEmbed_apply]
  change ∑ l:Fin k,(∑ v:Fin k,(if i=o then (a v:A)*Q.val else 0)*(X v l:A))*(if j=o then Q.val*(b l:A) else 0)=_
  by_cases hi:i=o <;> by_cases hj:j=o <;> simp [hi,hj]
  unfold labelMatrix
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v hv
  rw [mul_assoc (a v:A) Q.val (X v l:A),(X v l).property.1,mul_assoc (a v:A),
    ←mul_assoc (X v l:A),(X v l).property.2,←mul_assoc]

theorem labelRow_norm (a:Fin k→unitary A)(Q:TracialProjection A)(o:Fin k)
    (h:‖∑i:Fin k,labelConjugate a Q.val i‖≤4):
    ‖labelRow a Q o‖≤2:=by
  have H:=CStarRing.norm_self_mul_star (x:=labelRow a Q o)
  rw [labelRow_square,labelSingleEntry_norm] at H
  nlinarith [norm_nonneg (labelRow a Q o)]

theorem labelColumn_norm (b:Fin k→unitary A)(Q:TracialProjection A)(o:Fin k)
    (h:‖∑i:Fin k,labelConjugate (fun i=>star (b i)) Q.val i‖≤4):
    ‖labelColumn b Q o‖≤2:=by
  have H:=CStarRing.norm_star_mul_self (x:=labelColumn b Q o)
  rw [labelColumn_square,labelSingleEntry_norm] at H
  nlinarith [norm_nonneg (labelColumn b Q o)]

theorem labelMatrix_norm (a b:Fin k→unitary A)(Q:TracialProjection A)(o:Fin k)
    (X:CStarMatrix (Fin k) (Fin k) (CornerType Q))
    (hR:‖labelRow a Q o‖≤2)(hC:‖labelColumn b Q o‖≤2):
    ‖labelMatrix a b Q X‖≤4*‖X‖:=by
  rw [←labelSingleEntry_norm o (labelMatrix a b Q X),←labelMatrix_product]
  calc
    _≤‖labelRow a Q o*labelCornerMatrixEmbed Q X‖*‖labelColumn b Q o‖:=norm_mul_le _ _
    _≤(‖labelRow a Q o‖*‖labelCornerMatrixEmbed Q X‖)*‖labelColumn b Q o‖:=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _≤_:=by
      rw [labelCornerMatrixEmbed_norm]
      nlinarith [norm_nonneg X,norm_nonneg (labelRow a Q o),norm_nonneg (labelColumn b Q o),
        mul_nonneg (sub_nonneg.mpr hR) (norm_nonneg X),
        mul_nonneg (sub_nonneg.mpr hC) (mul_nonneg (norm_nonneg (labelRow a Q o)) (norm_nonneg X))]

theorem labelMatrix_pnorm (τ:ComplexTracialState A)(Q:TracialProjection A)(hQ:0<τ.realTrace Q.val)
    (hk:0<k)(hT:τ.realTrace Q.val=(k:ℝ)⁻¹)(a b:Fin k→unitary A)(o:Fin k)
    (X:CStarMatrix (Fin k) (Fin k) (CornerType Q)){p:ℝ}(hp:1≤p)
    (hR:‖labelRow a Q o‖≤2)(hC:‖labelColumn b Q o‖≤2):
    freeTracialNorm τ.realTrace (labelMatrix a b Q X) p≤
      4*freeTracialNorm (matrixTracialState (actualCornerTrace τ Q hQ) hk).realTrace X p:=by
  let ρ:=matrixTracialState τ hk
  have H:=actual_tracial_right_ideal ρ (labelColumn b Q o) (labelRow a Q o*labelCornerMatrixEmbed Q X) hp
  rw [labelMatrix_product,labelSingleEntry_pnorm τ hk o _ (by linarith:0<p)] at H
  have H₂:=actual_tracial_left_ideal ρ (labelRow a Q o) (labelCornerMatrixEmbed Q X) hp
  rw [labelCornerMatrixEmbed_pnorm τ Q hQ hk X (by linarith:0<p),hT] at H₂
  have hpos:0<((k:ℝ)⁻¹)^(1/p):=Real.rpow_pos_of_pos (inv_pos.mpr (by exact_mod_cast hk)) _
  have hN:=freeTracialNorm_nonneg (matrixTracialState (actualCornerTrace τ Q hQ) hk) X (by linarith:0<p)
  apply le_of_mul_le_mul_left _ hpos
  calc
    _≤‖labelColumn b Q o‖*freeTracialNorm ρ.realTrace (labelRow a Q o*labelCornerMatrixEmbed Q X) p:=H
    _≤‖labelColumn b Q o‖*(‖labelRow a Q o‖*(((k:ℝ)⁻¹)^(1/p)*freeTracialNorm (matrixTracialState (actualCornerTrace τ Q hQ) hk).realTrace X p)):=
      mul_le_mul_of_nonneg_left H₂ (norm_nonneg _)
    _≤_:=by
      have h1:=mul_le_mul hC hR (norm_nonneg _) (by norm_num:0≤(2:ℝ))
      nlinarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg hpos.le hN)]

end R587
