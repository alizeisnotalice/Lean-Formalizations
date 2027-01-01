module
public import R604.ActualFarBasisFiniteStep

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology
noncomputable section

def farTerminalPacket {n:ℕ}{a c:ℝ}(D:FiberChainData n a c)(hac:a<c):FarBasisPacket D D.b 1:=by
  let t₀:ℝ:=(a+c)/2
  have ht₀:t₀∈Ioo a c:=⟨by dsimp [t₀];linarith,by dsimp [t₀];linarith⟩
  refine ⟨fun _=>D.X D.b t₀,fun _ _=>1,?_,?_,fun _=>continuousOn_const,?_⟩
  · intro q h i
    have hz:q 0 • D.X D.b t₀=0:=by simpa [Fin.sum_univ_one] using h
    have H:=congrArg (fun x:Ambient n=>x (D.pivot D.b)) hz
    have hProd:q 0*D.sign D.b=0:=by
      simpa [PiLp.smul_apply,D.pivot_value D.b le_rfl t₀ ht₀] using H
    have hSign:D.sign D.b≠0:=by intro h;have H:=D.sign_unit D.b le_rfl;rw [h,abs_zero] at H;norm_num at H
    have h0:q 0=0:=(mul_eq_zero.mp hProd).resolve_right hSign
    rwa [show i=0 from Subsingleton.elim _ _]
  · exact fun i k hk=>D.later_zero k D.b hk le_rfl t₀ ht₀
  · intro t ht
    obtain ⟨V,hV⟩:=D.last_constant
    simpa [Fin.sum_univ_one,hV t ht,hV t₀ ht₀]

/-- Full finite backward induction. Only the scalar translation of
the original column functionals is required; no basis family,
frequency choice or operator bound is assumed. -/
theorem actual_far_basis_backward {n:ℕ}{a c:ℝ}(D:FiberChainData n a c)(hac:a<c)
    (L:ℕ)(hL:1≤L){K:ℝ}(hK:0≤K)(hTranslate:FarScalarTranslation D L K):
    ∀m j:ℕ,j+m=D.b→
      ∃Q:Finset (FarBasisPacket D j (m+1)),
       Q.card≤L^(m*(m+1))∧
       ∀t∈Ioo a c,∃P∈Q,∀M:ℝ,0≤M→∀ξ:Ambient n,
         (∀k≤D.b,markerScale D t (markerDistance a c t) k*|⟪ξ,D.X k t⟫_ℝ|≤M*|⟪ξ,D.X 0 t⟫_ℝ|)→
         P.good t ((1+((D.b:ℝ)+1)*K)^m*M) ξ:=by
  classical
  intro m
  induction m with
  |zero=>
    intro j hj
    have h:j=D.b:=by omega
    subst j
    refine ⟨{farTerminalPacket D hac},by simp,?_⟩
    intro t ht
    refine ⟨farTerminalPacket D hac,Finset.mem_singleton_self _,?_⟩
    intro M hM ξ hScalar i
    obtain ⟨V,hV⟩:=D.last_constant
    have ht₀:(a+c)/2∈Ioo a c:=⟨by linarith,by linarith⟩
    change markerScale D t (markerDistance a c t) D.b*|1*⟪ξ,D.X D.b ((a+c)/2)⟫_ℝ|≤_
    rw [hV _ ht₀,one_mul,pow_zero,one_mul]
    simpa [hV t ht] using hScalar D.b le_rfl
  |succ m ih=>
    intro j hj
    have hjb:j<D.b:=by omega
    obtain ⟨P,hP,HP⟩:=ih (j+1) (by omega)
    have H:∀Q:FarBasisPacket D (j+1) (m+1),∃F:(Fin (m+1)→Fin L)→FarBasisPacket D j (m+2),
      ∀t∈Ioo a c,∃u:Fin (m+1)→Fin L,∀M:ℝ,0≤M→∀ξ:Ambient n,
        Q.good t M ξ→
        markerScale D t (markerDistance a c t) j*|⟪ξ,D.X j t⟫_ℝ|≤M*|⟪ξ,D.X 0 t⟫_ℝ|→
        (F u).good t ((1+(((m+1:ℕ):ℝ)+1)*K)*M) ξ:=
      fun Q=>far_basis_finite_step D hac hjb L hK hTranslate Q
    choose F HF using H
    let Q:=P.biUnion (fun p=>(Finset.univ:Finset (Fin (m+1)→Fin L)).image (F p))
    have hQ:Q.card≤L^((m+1)*(m+2)):=by
      apply (Finset.card_biUnion_le).trans
      have hSum:(∑p∈P,((Finset.univ:Finset (Fin (m+1)→Fin L)).image (F p)).card)≤∑p∈P,L^(m+1):=
        Finset.sum_le_sum (fun p _=>Finset.card_image_le.trans (by simp))
      apply hSum.trans
      simp only [Finset.sum_const,nsmul_eq_mul]
      apply (Nat.mul_le_mul_right _ hP).trans
      rw [←pow_add]
      exact Nat.pow_le_pow_right hL (by nlinarith)
    refine ⟨Q,hQ,?_⟩
    intro t ht
    obtain ⟨p,hp,hGood⟩:=HP t ht
    obtain ⟨u,hu⟩:=HF p t ht
    refine ⟨F p u,Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,?_⟩
    intro M hM ξ hScalar
    let R:ℝ:=1+((D.b:ℝ)+1)*K
    have hR:1≤R:=by dsimp [R];nlinarith [Nat.cast_nonneg (α:=ℝ) D.b]
    have hM':0≤R^m*M:=mul_nonneg (pow_nonneg (by linarith) _) hM
    have hmle:M≤R^m*M:=by nth_rw 1 [←one_mul M];exact mul_le_mul_of_nonneg_right (one_le_pow₀ hR) hM
    have hNew:=hu (R^m*M) hM' ξ (hGood M hM ξ hScalar)
      ((hScalar j hjb.le).trans (mul_le_mul_of_nonneg_right hmle (abs_nonneg _)))
    intro i
    apply (hNew i).trans
    have hSize:((m+1:ℕ):ℝ)≤(D.b:ℝ):=by exact_mod_cast (show m+1≤D.b by omega)
    have hR':1+(((m+1:ℕ):ℝ)+1)*K≤R:=by
      dsimp [R]
      nlinarith
    have hBound:=mul_le_mul_of_nonneg_right hR' hM'
    have hEq:R*(R^m*M)=R^(m+1)*M:=by rw [pow_succ];ring
    rw [hEq] at hBound
    exact mul_le_mul_of_nonneg_right hBound (abs_nonneg _)

end
end R604
