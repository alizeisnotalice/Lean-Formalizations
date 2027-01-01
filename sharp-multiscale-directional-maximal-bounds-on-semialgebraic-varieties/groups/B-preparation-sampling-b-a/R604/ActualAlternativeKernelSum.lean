module
public import R604.ActualAlternativeKernelTerms

@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap
noncomputable section

def alternativeTermFamily (K:ℕ):Finset (Finset (Fin K)):=
  (Finset.univ:Finset (Fin K)).powerset.erase ∅

theorem alternativeTermFamily_nonempty {K:ℕ} {S:Finset (Fin K)}
    (hS:S∈alternativeTermFamily K):S.Nonempty:=by
  exact Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1

theorem alternativeTermFamily_card (K:ℕ):(alternativeTermFamily K).card≤2^K:=by
  refine (Finset.card_erase_le).trans_eq ?_
  rw [Finset.card_powerset,Finset.card_univ,Fintype.card_fin]

theorem alternative_product_expansion (K:ℕ) (Q:Fin K→ℂ):
    (1-∏σ:Fin K,(1-Q σ))=
      ∑S∈alternativeTermFamily K,-((-1:ℂ)^S.card)*∏σ∈S,Q σ:=by
  rw [Finset.prod_sub (fun _:Fin K=>(1:ℂ)) Q Finset.univ]
  simp only [Finset.prod_const_one,mul_one]
  let F:=fun S:Finset (Fin K)=>(-1:ℂ)^S.card*∏σ∈S,Q σ
  have hEmpty:(∅:Finset (Fin K))∈(Finset.univ:Finset (Fin K)).powerset:=by simp
  have h:=Finset.sum_erase_add _ F hEmpty
  have h0:F ∅=1:=by simp [F]
  rw [h0] at h
  change 1-∑S∈(Finset.univ:Finset (Fin K)).powerset,F S=_
  rw [←h]
  have hEq:(∑S∈alternativeTermFamily K,-((-1:ℂ)^S.card)*∏σ∈S,Q σ)=
    -(∑S∈alternativeTermFamily K,F S):=by
    rw [←Finset.sum_neg_distrib]
    simp only [F,neg_mul]
  rw [hEq]
  change 1-((∑S∈alternativeTermFamily K,F S)+1)=_
  ring

def alternativePhysicalSum {n s d K:ℕ} (I:Fin K→Fin s→Finset (Fin d))
    (J:Fin d→Fin K) (B:ℝ) (hB:1≤B) (w:Fin d→Ambient n) (c:Fin d→ℝ)
    (f:AmbientPacket n) (x:Ambient n):ℂ:=
  ∑S∈alternativeTermFamily K,-((-1:ℂ)^S.card)*
    ∫t,substitutionKernel (alternativeTermList I S) B hB t*
      f (x-formalLinear (fun j=>alternativeTermCoeff J S c j • w j) t)

theorem alternativePhysicalSum_majorant (n s d K:ℕ):
    ∃N:ℕ,∃C:ℝ,0<C∧∀(I:Fin K→Fin s→Finset (Fin d)) (J:Fin d→Fin K) (B:ℝ) (hB:1≤B)
      (w:Fin d→Ambient n) (c:Fin d→ℝ) (f:AmbientPacket n) (x:Ambient n),
      ENNReal.ofReal ‖alternativePhysicalSum I J B hB w c f x‖≤
        ENNReal.ofReal (C*B^N)*groupMaximal ({()}:Finset Unit) (fun _=>w) f x:=by
  obtain ⟨N,C,hC,H⟩:=substitutionCutoffOp_majorant n s d
  refine ⟨N,(2:ℝ)^K*C,by positivity,fun I J B hB w c f x=>?_⟩
  unfold alternativePhysicalSum
  apply (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
  have hTerm:∀S∈alternativeTermFamily K,
      ENNReal.ofReal ‖-((-1:ℂ)^S.card)*
        ∫t,substitutionKernel (alternativeTermList I S) B hB t*
          f (x-formalLinear (fun j=>alternativeTermCoeff J S c j • w j) t)‖≤
        ENNReal.ofReal (C*B^N)*groupMaximal ({()}:Finset Unit) (fun _=>w) f x:=by
    intro S hS
    rw [norm_mul,norm_neg,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    exact H (alternativeTermList I S) B hB w (alternativeTermCoeff J S c) f x
  apply (Finset.sum_le_sum hTerm).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  calc
    _≤(2:ℝ≥0∞)^K*(ENNReal.ofReal (C*B^N)*groupMaximal ({()}:Finset Unit) (fun _=>w) f x):=by
      apply mul_le_mul' _ le_rfl
      exact_mod_cast alternativeTermFamily_card K
    _=_:=by
      rw [←mul_assoc]
      congr 1
      calc
        _=ENNReal.ofReal ((2:ℝ)^K*(C*B^N)):=by
          simp only [ENNReal.ofReal_mul (by positivity:0≤(2:ℝ)^K),ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat]
        _=_:=by congr 1;ring

end
end R604
