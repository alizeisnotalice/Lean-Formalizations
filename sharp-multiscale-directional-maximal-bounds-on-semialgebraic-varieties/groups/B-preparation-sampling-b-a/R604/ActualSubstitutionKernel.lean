module
public import R604.ActualGroupScalePacket

@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap
noncomputable section

def formalSubsetSum {s d:ℕ} (I:Fin s→Finset (Fin d)) (i:Fin s):
    Ambient d→L[ℝ] ℝ:=∑j∈I i,jointCoord d j

theorem formalSubsetSum_apply {s d:ℕ} (I:Fin s→Finset (Fin d)) (i:Fin s) (y:Ambient d):
    formalSubsetSum I i y=∑j∈I i,y j:=by simp [formalSubsetSum,jointCoord_apply]

theorem formalSubsetSum_norm {s d:ℕ} (I:Fin s→Finset (Fin d)) (i:Fin s):
    ‖formalSubsetSum I i‖≤(d:ℝ)+1:=by
  apply (norm_sum_le _ _).trans
  calc
    _≤∑j∈I i,(1:ℝ):=Finset.sum_le_sum (fun j _=>jointCoord_norm j)
    _=((I i).card:ℝ):=by simp
    _≤(d:ℝ)+1:=by
      have h:(I i).card≤d:=by simpa using Finset.card_le_univ (I i)
      exact (by exact_mod_cast h:((I i).card:ℝ)≤d).trans (by linarith)

def substitutionKernel {s d:ℕ} (I:Fin s→Finset (Fin d)) (B:ℝ) (hB:1≤B):
    AmbientPacket d:=𝓕⁻ (jointFormalPacket (formalSubsetSum I) B hB)

def substitutionCutoffOp {n s d:ℕ} (I:Fin s→Finset (Fin d)) (B:ℝ) (hB:1≤B)
    (w:Fin d→Ambient n) (c:Fin d→ℝ):BoundedFrequencySymbol n:=
  formalKernelSymbol (formalLinear (fun j=>c j • w j)) (substitutionKernel I B hB)

theorem substitutionCutoffOp_value {n s d:ℕ} (I:Fin s→Finset (Fin d)) (B:ℝ) (hB:1≤B)
    (w:Fin d→Ambient n) (c:Fin d→ℝ) (ξ:Ambient n):
    (substitutionCutoffOp I B hB w c).value ξ=
      (∏i:Fin s,smoothMainCutoff (∑j∈I i,c j*⟪ξ,w j⟫_ℝ))*
        ∏j:Fin d,smoothExtraCutoff (B⁻¹*(c j*⟪ξ,w j⟫_ℝ)):=by
  change (𝓕 (𝓕⁻ (jointFormalPacket (formalSubsetSum I) B hB)))
    ((formalLinear (fun j=>c j • w j)).adjoint ξ)=_ 
  rw [fourier_fourierInv_eq,jointFormalPacket_apply,jointFormalValue_apply]
  simp only [formalSubsetSum_apply,formalLinear_adjoint_coord,inner_smul_right,RCLike.conj_to_real]

/-- Actual substitution operator: exact equality on all good
frequencies, with the new physical kernel defined independently of
the frequency. The subsets I encode every flattened expansion. -/
theorem substitutionCutoffOp_good {n s d:ℕ} (I:Fin s→Finset (Fin d)) (B:ℝ) (hB:1≤B)
    (w:Fin d→Ambient n) (c:Fin d→ℝ) (ξ:Ambient n) (v:Fin s→Ambient n) (r:Fin s→ℝ)
    (hExp:∀i,r i • v i=∑j∈I i,c j • w j)
    (hGood:∀j:Fin d,∃i:Fin s,|c j*⟪ξ,w j⟫_ℝ|≤B*|r i*⟪ξ,v i⟫_ℝ|):
    (substitutionCutoffOp I B hB w c).value ξ=∏i:Fin s,smoothMainCutoff (r i*⟪ξ,v i⟫_ℝ):=by
  rw [substitutionCutoffOp_value]
  have H:∀i,r i*⟪ξ,v i⟫_ℝ=∑j∈I i,c j*⟪ξ,w j⟫_ℝ:=by
    intro i
    have h:=congrArg (fun y:Ambient n=>⟪ξ,y⟫_ℝ) (hExp i)
    simpa only [inner_sum,inner_smul_right,RCLike.conj_to_real] using h
  simp_rw [←H]
  by_cases hz:(∏i:Fin s,smoothMainCutoff (r i*⟪ξ,v i⟫_ℝ))=0
  · rw [hz,zero_mul]
  · have hNZ:∀i,|r i*⟪ξ,v i⟫_ℝ|≤1:=by
      intro i
      by_contra! hi
      exact hz (Finset.prod_eq_zero (Finset.mem_univ i) (smoothMainCutoff_zero _ hi))
    have H1:∀j:Fin d,smoothExtraCutoff (B⁻¹*(c j*⟪ξ,w j⟫_ℝ))=1:=by
      intro j
      obtain ⟨i,hi⟩:=hGood j
      apply smoothExtraCutoff_one
      have hp:0<B:=by linarith
      rw [abs_mul,abs_of_pos (inv_pos.mpr hp)]
      calc
        _≤B⁻¹*(B*|r i*⟪ξ,v i⟫_ℝ|):=mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hp.le)
        _=|r i*⟪ξ,v i⟫_ℝ|:=by field_simp
        _≤1:=hNZ i
    rw [Finset.prod_eq_one (fun j _=>H1 j),mul_one]

theorem substitutionCutoffOp_physical {n s d:ℕ} (I:Fin s→Finset (Fin d)) (B:ℝ) (hB:1≤B)
    (w:Fin d→Ambient n) (c:Fin d→ℝ) (f:AmbientPacket n):
    (actualBoundedMultiplier (substitutionCutoffOp I B hB w c) (f.toLp 2):Ambient n→ℂ)=ᵐ[volume]
      fun x=>∫t,substitutionKernel I B hB t*f (x-formalLinear (fun j=>c j • w j) t):=
  formalKernel_actualMultiplier_ae _ _ _

/-- Uniform genuine physical convolution bound with arbitrary signs,
zero coefficients, repeated or rank-deficient flattened directions. -/
theorem substitutionCutoffOp_majorant (n s d:ℕ):
    ∃N:ℕ,∃C:ℝ,0<C∧∀(I:Fin s→Finset (Fin d)) (B:ℝ) (hB:1≤B)
      (w:Fin d→Ambient n) (c:Fin d→ℝ) (f:AmbientPacket n) (x:Ambient n),
      ENNReal.ofReal ‖∫t,substitutionKernel I B hB t*f (x-formalLinear (fun j=>c j • w j) t)‖≤
        ENNReal.ofReal (C*B^N)*groupMaximal ({()}:Finset Unit) (fun _=>w) f x:=by
  obtain ⟨N,C,hC,H⟩:=jointFormalKernel_majorant n s d ((d:ℝ)+1) (by linarith [Nat.cast_nonneg (α:=ℝ) d])
  refine ⟨N,C,hC,fun I B hB w c f x=>?_⟩
  apply (H (formalSubsetSum I) B hB (formalSubsetSum_norm I) (fun j=>c j • w j) f x).trans
  exact mul_le_mul' le_rfl (groupMaximal_packet_scaled_le w c f x)

end
end R604
