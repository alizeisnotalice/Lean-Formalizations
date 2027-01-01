module
public import R604.ActualFarBasisIntegration

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace Topology
noncomputable section

def FarBasisIndependent {n p:ℕ}(U:Fin p→Ambient n):Prop:=
    ∀a:Fin p→ℝ,(∑i:Fin p,a i • U i)=0→∀i,a i=0

theorem far_basis_cons_independent {n p:ℕ}{U:Fin p→Ambient n}
    (hU:FarBasisIndependent U)(V:Ambient n)(i:Fin n)(hV:V i≠0)
    (hZero:∀j,U j i=0):FarBasisIndependent (Fin.cons V U):=by
  intro a hA j
  rw [Fin.sum_univ_succ] at hA
  simp only [Fin.cons_zero,Fin.cons_succ] at hA
  have H:=congrArg (fun x:Ambient n=>x i) hA
  have Hz:a 0*V i=0:=by
    simpa [WithLp.ofLp_add,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,hZero] using H
  have h0:a 0=0:=(mul_eq_zero.mp Hz).resolve_right hV
  rw [h0,zero_smul,zero_add] at hA
  have hS:=hU (fun j=>a j.succ) hA
  refine Fin.cases h0 (fun j=>hS j) j

/-- Exact new fixed vector and inherited higher columns on the
refined piece. The relative translation constants, supplied by
the scalar inverse preparation, are independent of t and ξ. -/
theorem actual_far_basis_step {n p:ℕ}{a c l r:ℝ}(D:FiberChainData n a c)
    {j:ℕ}(hj:j<D.b)(hSub:Ioo l r⊆Ioo a c)
    (U:Fin p→Ambient n)(A:Fin p→ℝ→ℝ)(hU:FarBasisIndependent U)
    (hZero:∀i:Fin p,∀k≤j,U i (D.pivot k)=0)
    (hA:∀i,ContinuousOn (A i) (Ioo l r))
    (hExp:∀t∈Ioo l r,D.X (j+1) t=∑i:Fin p,A i t • U i)
    {t₀:ℝ}(ht₀:t₀∈Ioo l r):
    ∃G:Fin p→ℝ→ℝ,(∀i,∀t∈Ioo l r,HasDerivAt (G i) (D.w j t*A i t) t)∧
      ∀q:Fin p→ℝ,let V:=D.X j t₀+∑i:Fin p,q i • U i
        let U':=Fin.cons V U
        let A':=fun t=>Fin.cons (1:ℝ) (fun i=>G i t-q i)
        FarBasisIndependent U'∧
        (∀i:Fin (p+1),∀k<j,U' i (D.pivot k)=0)∧
        (∀i:Fin (p+1),ContinuousOn (fun t=>A' t i) (Ioo l r))∧
        (∀t∈Ioo l r,D.X j t=∑i:Fin (p+1),A' t i • U' i)∧
        ∀{t ρ K M:ℝ}(ht:t∈Ioo l r)(hK:0≤K)(hM:0≤M)(ξ:Ambient n),
          (∀i,|G i t-q i|≤K*markerDistance a c t*|D.w j t*A i t|)→
          (∀i,markerScale D t (markerDistance a c t) (j+1)*
            |A i t*⟪ξ,U i⟫_ℝ|≤M*|⟪ξ,D.X 0 t⟫_ℝ|)→
          markerScale D t (markerDistance a c t) j*|⟪ξ,D.X j t⟫_ℝ|≤M*|⟪ξ,D.X 0 t⟫_ℝ|→
          ∀i:Fin (p+1),markerScale D t (markerDistance a c t) j*|A' t i*⟪ξ,U' i⟫_ℝ|≤
            (1+((p:ℝ)+1)*K)*M*|⟪ξ,D.X 0 t⟫_ℝ|:=by
  obtain ⟨G,hG,hEq⟩:=far_basis_integrate D hj hSub U A hA hExp ht₀
  refine ⟨G,hG,?_⟩
  intro q
  dsimp only
  let V:=D.X j t₀+∑i:Fin p,q i • U i
  have hPiv:V (D.pivot j)=D.sign j:=by
    unfold V
    simp [WithLp.ofLp_add,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,hZero _ j le_rfl,
      D.pivot_value j hj.le t₀ (hSub ht₀)]
  have hSign:D.sign j≠0:=by
    intro H
    have h:=D.sign_unit j hj.le
    rw [H,abs_zero] at h
    norm_num at h
  have hV:V (D.pivot j)≠0:=hPiv ▸ hSign
  refine ⟨far_basis_cons_independent hU V (D.pivot j) hV (fun i=>hZero i j le_rfl),?_,?_,?_,?_⟩
  · intro i k hk
    refine Fin.cases ?_ (fun u=>hZero u k hk.le) i
    simp only [Fin.cons_zero]
    simp [WithLp.ofLp_add,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,hZero _ k hk.le,
      D.later_zero k j hk hj.le t₀ (hSub ht₀)]
  · intro i
    refine Fin.cases ?_ (fun u=>?_) i
    · simp only [Fin.cons_zero];exact continuousOn_const
    · simp only [Fin.cons_succ]
      have hC:ContinuousOn (G u) (Ioo l r):=fun t ht=>(hG u t ht).continuousAt.continuousWithinAt
      exact hC.sub continuousOn_const
  · intro t ht
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,one_smul,sub_smul,Finset.sum_sub_distrib]
    rw [hEq t ht]
    abel
  · intro t ρ K M ht hK hM ξ hRel hHigher hScalar i
    let S:=markerScale D t (markerDistance a c t) j
    let T:=markerScale D t (markerDistance a c t) (j+1)
    let w:=markerDistance a c t*D.w j t
    have hw:0≤w:=mul_nonneg (markerDistance_pos (hSub ht)).le (D.weight_pos j hj t (hSub ht)).le
    have hS:0≤S:=(markerScale_pos D (hSub ht) (markerDistance_pos (hSub ht)) j hj.le).le
    have hT:T=S*w:=by dsimp [T,S,w];rw [markerScale_succ];ring
    have hh:∀u,|G u t-q u|≤K*w*|A u t|:=by
      intro u
      have H:=hRel u
      rw [abs_mul,abs_of_pos (D.weight_pos j hj t (hSub ht))] at H
      convert H using 1
      dsimp [w]
      ring
    obtain ⟨_,hOld,hNew⟩:=actual_marker_far_algebra_step hS hM hK (abs_nonneg ⟪ξ,D.X 0 t⟫_ℝ)
      hw hT U (fun u=>A u t) (fun u=>G u t) q (D.X j t₀) (D.X j t) ξ (hEq t ht) hh hHigher hScalar
    refine Fin.cases ?_ (fun u=>?_) i
    · simp only [Fin.cons_zero,one_mul]
      exact hNew.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by nlinarith) hM) (abs_nonneg _))
    · simp only [Fin.cons_succ]
      exact (hOld u).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α:=ℝ) p]) hM) (abs_nonneg _))

end
end R604
