module
public import R533.ActualContactFaces

@[expose] public section
namespace R533.Actual
open Complex Finset Set Real Filter Polynomial
open scoped BigOperators ComplexConjugate Topology
noncomputable section

theorem actual_mass_one_aligned_extremum {A B H:ℕ}(hn:normalizedTuple A B H):
    ∃a:Fin 4→ℂ,coefficientMass a=1∧circleNorm (fourTuple A B H) a=(sidonConstant (fourTuple A B H))⁻¹∧
      a 0=(‖a 0‖:ℂ)∧a 1=(‖a 1‖:ℂ):=by
  let n:=fourTuple A B H
  let S:=sidonConstant n
  have hI:=fourTuple_injective hn.1 hn.2.1 hn.2.2.1
  have hS:0<S:=sidonConstant_pos (by decide:0<4) n hI
  obtain ⟨a,hB,hM,h0,h1⟩:=actual_extremal_first_two_real hn
  change coefficientMass a=S at hM
  let C:ℂ:=(S⁻¹:ℝ)
  let b:Fin 4→ℂ:=fun i=>C*a i
  have hC:‖C‖=S⁻¹:=Complex.norm_of_nonneg (inv_nonneg.mpr hS.le)
  have hMa:circleNorm n a=1:=by
    have hUpper:=circleNorm_le_of_bound _ _ hB
    have hLower:coefficientMass a≤S*circleNorm n a:=
      (sidonConstant_isLeast (by decide:0<4) n hI).1 a _ (circleNorm_bound n a)
    rw[hM] at hLower
    have hLower':S*1≤S*circleNorm n a:=by simpa using hLower
    exact le_antisymm hUpper (le_of_mul_le_mul_left hLower' hS)
  refine ⟨b,?_,?_,?_,?_⟩
  · unfold b
    rw[coefficientMass_mul,hC,hM,inv_mul_cancel₀ hS.ne']
  · change circleNorm n b=S⁻¹
    unfold b
    rw[circleNorm_mul,hC,hMa,mul_one]
  · unfold b
    rw[norm_mul,hC,h0,←Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  · unfold b
    rw[norm_mul,hC,h1,←Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]

theorem actual_aligned_parameter (a:Fin 4→ℂ)(hm:coefficientMass a=1)(h0:a 0=(‖a 0‖:ℂ))
    (h1:a 1=(‖a 1‖:ℂ))(ha:∀i,a i≠0):
    ∃p:FourContactParam,(∀i,0<fourContactW (contactX p) i)∧
      fourContactCoefficients (contactX p) (contactU p)=a:=by
  let p:FourContactParam:=Sum.elim (fun j=>‖a j.succ‖) (fun j=>(a j.succ.succ).arg)
  have hW(i:Fin 4):fourContactW (contactX p) i=‖a i‖:=by
    refine Fin.cases ?_ (fun j=>?_) i
    · unfold coefficientMass at hm
      rw[Fin.sum_univ_succ] at hm
      simp only[fourContactW,Fin.cases_zero,contactX,p,Sum.elim_inl]
      linarith
    · rfl
  refine ⟨p,fun i=>hW i ▸ norm_pos_iff.2 (ha i),?_⟩
  funext i
  unfold fourContactCoefficients
  rw[fourContactW_real,hW]
  fin_cases i
  · simpa[fourContactV,contactU,p] using h0.symm
  · simpa[fourContactV,contactU,p] using h1.symm
  · simpa[fourContactV,contactU,p] using (coefficient_arg_rep (a 2)).symm
  · simpa[fourContactV,contactU,p] using (coefficient_arg_rep (a 3)).symm

theorem actual_contact_or_boundary {A B H:ℕ}(hn:normalizedTuple A B H):
    (∃j:Fin 4,sidonConstant (fourTuple A B H)=sidonConstant (contactFace (fourTuple A B H) j))∨
    ∃m:ℕ,2≤m∧m≤min 6 H∧∃p:FourContactParam,∃z:Fin m→ℂ,∃w:Fin m→ℝ,
      ActualContactCritical (Rat.castHom ℂ) (fourContactE (fourTuple A B H))
        (fun j=>(contactX p j:ℂ)) (contactU p) z (fun i=>(w i:ℂ))
        (((sidonConstant (fourTuple A B H))⁻¹)^2:ℝ):=by
  obtain ⟨a,hm,hOpt,h0,h1⟩:=actual_mass_one_aligned_extremum hn
  by_cases ha:∀i,a i≠0
  · right
    obtain ⟨p,hP,he⟩:=actual_aligned_parameter a hm h0 h1 ha
    obtain ⟨m,hm2,hm6,z,w,hI,hz,hw,hc⟩:=actual_four_contact_two_to_six hn p hP (by rwa[he])
    exact ⟨m,hm2,hm6,p,z,w,hc⟩
  · left
    push_neg at ha
    obtain ⟨j,hj⟩:=ha
    exact ⟨j,actual_contact_boundary_sidon hn a j hj hm hOpt⟩

end
end R533.Actual
