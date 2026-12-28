module
public import R533.ActualContactGradientFormula

@[expose] public section
namespace R533.Actual
open Complex Finset Set Real Filter Polynomial
open scoped BigOperators ComplexConjugate Topology
noncomputable section

theorem actual_sidon_inv_lt_one {A B H:ℕ}(hn:normalizedTuple A B H):
    (sidonConstant (fourTuple A B H))⁻¹<1:=by
  obtain ⟨k,b,hk,hb⟩:=normalized_shortest_basis hn
  have hL:0<(relationLength k:ℝ):=by
    have hh:4≤relationLength k:=(actual_shortest_length_even hn hk).2
    exact_mod_cast (by omega:0<relationLength k)
  have h:= (normalized_cL_rough hn hk).2
  have hS:=sidonConstant_inverse_actualCL (by decide:0<4) (fourTuple A B H)
    (fourTuple_injective hn.1 hn.2.1 hn.2.2.1)
  rw[hS,inv_inv]
  have hP:0<2/(relationLength k:ℝ)^2:=by positivity
  exact h.trans_lt (by linarith)

theorem actual_contact_zero_gradient_impossible {A B H:ℕ}(hn:normalizedTuple A B H)
    (p:FourContactParam)(hp:∀i,0<fourContactW (contactX p) i){z:ℂ}(hz:‖z‖=1)
    (hVal:contactRealValue (fourContactE (fourTuple A B H)) p z=(sidonConstant (fourTuple A B H))⁻¹^2):
    ¬(∀j,contactRealGradient (fourContactE (fourTuple A B H)) p z j=0):=by
  intro hG
  let n:=fourTuple A B H
  let Q:=contactP n p z
  let W:=fourContactW (contactX p)
  let v:=contactTerm n p z
  have hS:0<sidonConstant n:=sidonConstant_pos (by decide:0<4) n (fourTuple_injective hn.1 hn.2.1 hn.2.2.1)
  have hQNorm:‖Q‖=(sidonConstant n)⁻¹:=by
    have hh:=fourContact_real_eq n p hz
    change contactRealValue (fourContactE n) p z=‖Q‖^2 at hh
    rw[hVal] at hh
    exact (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr hS.le)).1 hh.symm
  have hQPos:0<‖Q‖:=by rw[hQNorm];exact inv_pos.mpr (sidonConstant_pos (by decide:0<4) n
    (fourTuple_injective hn.1 hn.2.1 hn.2.2.1))
  have hQlt:‖Q‖<1:=by rw[hQNorm];exact actual_sidon_inv_lt_one hn
  have hRe(j:Fin 3):(conj Q*v j.succ).re=(conj Q*v 0).re:=by
    have hh:=contact_gradient_weight n p hz j
    rw[hG (.inl j)] at hh
    change 0=2*(conj Q*(v j.succ-v 0)).re at hh
    rw[mul_sub,Complex.sub_re] at hh
    linarith
  have hAll(i:Fin 4):(conj Q*v i).re=(conj Q*v 0).re:=Fin.cases rfl hRe i
  have hSum:Q=∑i,(W i:ℂ)*v i:=contactP_sum n p z
  have hSq:(conj Q*v 0).re=‖Q‖^2:=by
    have H:(conj Q*Q).re=‖Q‖^2:=by rw[←Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
    have H':(conj Q*(∑i,(W i:ℂ)*v i)).re=‖Q‖^2:=by
      rw[←hSum]
      exact H
    rw[Finset.mul_sum,Complex.re_sum] at H'
    have he(i:Fin 4):(conj Q*((W i:ℂ)*v i)).re=W i*(conj Q*v i).re:=by
      rw[show conj Q*((W i:ℂ)*v i)=(W i:ℂ)*(conj Q*v i) by ring,Complex.mul_re]
      simp
    simp_rw[he,hAll,←Finset.sum_mul] at H'
    rw[show ∑i,W i=1 from fourContactW_sum _,one_mul] at H'
    exact H'
  have hIm:(conj Q*v 2).im=0:=by
    have hh:=contact_gradient_phase n p hz (0:Fin 2)
    rw[hG (.inr 0)] at hh
    change 0=2*(conj Q*((W 2:ℂ)*Complex.I*v 2)).re at hh
    rw[show conj Q*((W 2:ℂ)*Complex.I*v 2)=(W 2:ℂ)*(Complex.I*(conj Q*v 2)) by ring,
       Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.I_re,Complex.I_im] at hh
    simp only[zero_mul,one_mul,zero_sub,sub_zero] at hh
    have hW:0<W 2:=hp 2
    by_contra! h
    exact (mul_ne_zero hW.ne' h) (by linarith)
  have hV:‖v 2‖=1:=by
    unfold v contactTerm
    rw[norm_mul,fourContactV_norm (contactU p) (fun j=>cis_norm _) 2,norm_zpow,hz,one_zpow,one_mul]
  have hComplex:conj Q*v 2=(‖Q‖^2:ℝ):=by
    apply Complex.ext
    · rw[hAll,hSq,Complex.ofReal_re]
    · rw[hIm,Complex.ofReal_im]
  have hN:=congrArg norm hComplex
  rw[norm_mul,norm_conj,hV,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hN
  nlinarith[mul_pos hQPos (sub_pos.mpr hQlt)]

theorem actual_four_contact_two_to_six {A B H:ℕ}(hn:normalizedTuple A B H)
    (p:FourContactParam)(hp:∀i,0<fourContactW (contactX p) i)
    (hOpt:circleNorm (fourTuple A B H) (fourContactCoefficients (contactX p) (contactU p))=
      (sidonConstant (fourTuple A B H))⁻¹):
    ∃m:ℕ,2≤m∧m≤min 6 H∧∃z:Fin m→ℂ,∃w:Fin m→ℝ,
      Function.Injective z∧(∀i,‖z i‖=1)∧(∀i,0<w i)∧
      ActualContactCritical (Rat.castHom ℂ) (fourContactE (fourTuple A B H))
        (fun j=>(contactX p j:ℂ)) (contactU p) z (fun i=>(w i:ℂ))
        (((sidonConstant (fourTuple A B H))⁻¹)^2:ℝ):=by
  obtain ⟨m,hm,hm6,z,w,hI,hz,hw,hc⟩:=actual_four_contact_critical hn p hp hOpt
  have hmH:=actual_contact_count_le_H hn p hp _ z _ hI hz hc
  have hm2:2≤m:=by
    by_contra! h
    have he:m=1:=by omega
    subst m
    have hW:(w 0:ℂ)=1:=by simpa[Fin.sum_univ_one] using hc.weight_sum
    let n:=fourTuple A B H
    let E:=fourContactE n
    have hGrad(j:Fin 3 ⊕ Fin 2):contactRealGradient E p (z 0) j=0:=by
      cases j with
      | inl j=>
        have h:=hc.real_stationary j
        rw[Fin.sum_univ_one,hW,one_mul] at h
        change contactComplexValue (E.partialR j) p (z 0)=0 at h
        simp[contactRealGradient,contactComplexGradient,h]
      | inr j=>
        have h:=hc.unit_stationary j
        rw[Fin.sum_univ_one,hW,one_mul] at h
        change contactComplexValue (E.eulerU (some j)) p (z 0)=0 at h
        simp[contactRealGradient,contactComplexGradient,h]
    have hVal:=congrArg Complex.re (hc.contact_value 0)
    exact (actual_contact_zero_gradient_impossible hn p hp (hz 0) hVal) hGrad
  exact ⟨m,hm2,le_min hm6 hmH,z,w,hI,hz,hw,hc⟩

end
end R533.Actual
