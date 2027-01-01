module
public import R604.ActualSubstitutionKernel

@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap
noncomputable section

def alternativeTermCoeff {d K:ℕ} (J:Fin d→Fin K) (S:Finset (Fin K)) (c:Fin d→ℝ):
    Fin d→ℝ:=fun j=>if J j∈S then c j else 0

def selectedAlternative {K:ℕ} (S:Finset (Fin K)) : Option (Fin K):=
  if h:S.Nonempty then some (Classical.choose h) else none

def alternativeTermList {s d K:ℕ} (I:Fin K→Fin s→Finset (Fin d))
    (S:Finset (Fin K)):Fin s→Finset (Fin d):=
  fun i=>((selectedAlternative S).map (fun j=>I j i)).getD ∅

theorem selectedAlternative_some {K:ℕ} {S:Finset (Fin K)} (hS:S.Nonempty):
    ∃j∈S, selectedAlternative S=some j:=by
  refine ⟨Classical.choose hS,Classical.choose_spec hS,?_⟩
  simp [selectedAlternative,hS]

def alternativeTermOperator {n s d K:ℕ} (I:Fin K→Fin s→Finset (Fin d))
    (J:Fin d→Fin K) (S:Finset (Fin K)) (B:ℝ) (hB:1≤B)
    (w:Fin d→Ambient n) (c:Fin d→ℝ):BoundedFrequencySymbol n:=
  substitutionCutoffOp (alternativeTermList I S) B hB w (alternativeTermCoeff J S c)

def alternativeExtraProduct {n d K:ℕ} (J:Fin d→Fin K) (B:ℝ)
    (w:Fin d→Ambient n) (c:Fin d→ℝ) (σ:Fin K) (ξ:Ambient n):ℂ:=
  ∏j∈Finset.univ.filter (fun j:Fin d=>J j=σ),smoothExtraCutoff (B⁻¹*(c j*⟪ξ,w j⟫_ℝ))

theorem alternativeCoeff_extra_product {n d K:ℕ} (J:Fin d→Fin K) (S:Finset (Fin K)) (B:ℝ)
    (w:Fin d→Ambient n) (c:Fin d→ℝ) (ξ:Ambient n):
    (∏j:Fin d,smoothExtraCutoff (B⁻¹*(alternativeTermCoeff J S c j*⟪ξ,w j⟫_ℝ)))=
      ∏σ∈S,alternativeExtraProduct J B w c σ ξ:=by
  have h0:smoothExtraCutoff 0=1:=smoothExtraCutoff_one (by norm_num)
  have hEq:∀j:Fin d,smoothExtraCutoff (B⁻¹*(alternativeTermCoeff J S c j*⟪ξ,w j⟫_ℝ))=
      if J j∈S then smoothExtraCutoff (B⁻¹*(c j*⟪ξ,w j⟫_ℝ)) else 1:=by
    intro j
    by_cases hj:J j∈S <;> simp [alternativeTermCoeff,hj,h0]
  simp_rw [hEq]
  rw [←Finset.prod_filter]
  symm
  unfold alternativeExtraProduct
  have hMap:∀j∈Finset.univ.filter (fun j:Fin d=>J j∈S),J j∈S:=by simp
  rw [←Finset.prod_fiberwise_of_maps_to hMap]
  apply Finset.prod_congr rfl
  intro σ hσ
  apply Finset.prod_congr _ (fun _ _=>rfl)
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h
    exact ⟨by rwa [h] ,h⟩
  · exact fun h=>h.2

theorem alternativeTermOperator_value {n s d K:ℕ} (I:Fin K→Fin s→Finset (Fin d))
    (J:Fin d→Fin K) (S:Finset (Fin K)) (B:ℝ) (hB:1≤B) (hS:S.Nonempty)
    (w:Fin d→Ambient n) (c:Fin d→ℝ) (v:Fin s→Ambient n) (r:Fin s→ℝ) (ξ:Ambient n)
    (hPart:∀σ i j,j∈I σ i→J j=σ)
    (hExp:∀σ i,r i • v i=∑j∈I σ i,c j • w j):
    (alternativeTermOperator I J S B hB w c).value ξ=
       (∏i:Fin s,smoothMainCutoff (r i*⟪ξ,v i⟫_ℝ))*∏σ∈S,alternativeExtraProduct J B w c σ ξ:=by
  obtain ⟨σ,hσ,hSelect⟩:=selectedAlternative_some hS
  rw [alternativeTermOperator,substitutionCutoffOp_value,alternativeCoeff_extra_product]
  have hI:alternativeTermList I S=I σ:=by funext i;simp [alternativeTermList,hSelect]
  rw [hI]
  have H:∀i, (∑j∈I σ i,alternativeTermCoeff J S c j*⟪ξ,w j⟫_ℝ)=r i*⟪ξ,v i⟫_ℝ:=by
    intro i
    have h:=congrArg (fun y:Ambient n=>⟪ξ,y⟫_ℝ) (hExp σ i)
    rw [inner_smul_right,inner_sum] at h
    simp only [inner_smul_right,RCLike.conj_to_real] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro j hj
    simp [alternativeTermCoeff,hPart σ i j hj,hσ]
  simp_rw [H]

end
end R604
