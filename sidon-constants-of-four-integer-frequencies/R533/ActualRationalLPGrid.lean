module
public import R533.ActualSecondNeighborhood
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section
namespace R533.Actual
open Real Set Finset Filter
open scoped BigOperators Topology
noncomputable section

/-- Literal signed rational circle grid Z_N in the paper. -/
def rationalLPGrid (N:ℕ):Set ℂ:=
  {z|∃j:ℤ,-(N:ℤ)≤j∧j<(N:ℤ)∧
    ∃e:ℂ,(e=1∨e= -1)∧z=e*circleRational ((j:ℝ)/(N:ℝ))}

theorem rationalLPGrid_unit {N:ℕ}{z:ℂ}(hz:z∈rationalLPGrid N):‖z‖=1:=by
  obtain ⟨j,_,_,e,he,rfl⟩:=hz
  rcases he with rfl|rfl <;> simp[norm_mul,circleRational_unit]

theorem rationalLPGrid_finite (N:ℕ):(rationalLPGrid N).Finite:=by
  let J:=Set.Icc (-(N:ℤ)) (N:ℤ)
  have hJ:J.Finite:=(Finset.finite_toSet (Finset.Icc (-(N:ℤ)) (N:ℤ))).subset (by intro j hj;simpa [J] using hj)
  let E:Set ℂ:={1,-1}
  have hE:E.Finite:=by simp[E]
  apply ((hJ.prod hE).image (fun p : ℤ × ℂ =>p.2*circleRational ((p.1:ℝ)/(N:ℝ)))).subset
  rintro z ⟨j,hj1,hj2,e,he,rfl⟩
  refine ⟨(j,e),⟨⟨hj1,hj2.le⟩,?_⟩,rfl⟩
  simpa[E] using he

theorem rationalLPGrid_one {N:ℕ}(hN:0<N):(1:ℂ)∈rationalLPGrid N:=by
  refine ⟨0,by omega,by omega,1,Or.inl rfl,?_⟩
  simp[circleRational,circleDen]

theorem arctan_sub_lipschitz (s t:ℝ):|arctan s-arctan t|≤|s-t|:=by
  have H:=Convex.norm_image_sub_le_of_norm_deriv_le
    (s:=Set.univ) (f:=Real.arctan) (𝕜:=ℝ)
    (fun x _=>(Real.hasDerivAt_arctan x).differentiableAt)
    (C:=1) (fun x _=>by
      rw[(Real.hasDerivAt_arctan x).deriv,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact (div_le_one (by positivity)).2 (by nlinarith))
    convex_univ (Set.mem_univ t) (Set.mem_univ s)
  simpa only[Real.norm_eq_abs,one_mul] using H

theorem rationalLPGrid_endpoint (N:ℕ)(hN:0<N)(e:ℂ)(he:e=1∨e= -1):
    e*circleRational (1:ℝ)∈rationalLPGrid N:=by
  refine ⟨-(N:ℤ),le_rfl,by omega,-e,?_ ,?_⟩
  · rcases he with rfl|rfl <;> simp
  · have hR:0<(N:ℝ):=by exact_mod_cast hN
    have hQ:((-(N:ℤ)):ℝ)/(N:ℝ)= -1:=by push_cast;field_simp <;> ring
    rw[Int.cast_neg]
    rw[show -((N:ℤ):ℝ)/(N:ℝ)= -1 from hQ]
    have H:circleRational 1= -circleRational (-1):=by
      unfold circleRational circleDen
      apply Complex.ext <;> simp[Complex.div_re,Complex.div_im,Complex.normSq] <;> norm_num
    rw[H]
    ring

/-- Every unit circle point admits a true angular displacement ≤1/N to
the literal rational grid, including its omitted +N seam. -/
theorem rationalLPGrid_angular {N:ℕ}(hN:0<N){z:ℂ}(hz:‖z‖=1):
    ∃δ:ℝ,|δ|≤1/(N:ℝ)∧z*cis δ∈rationalLPGrid N:=by
  obtain ⟨e,he,t,ht0,ht1,hzEq⟩:=circleRational_cover_signed_full hz
  let j:=round ((N:ℝ)*t)
  have hR:0<(N:ℝ):=by exact_mod_cast hN
  have hj:|(N:ℝ)*t-(j:ℝ)|≤1/2:=abs_sub_round _
  have hjlo:-(N:ℤ)≤j:=by
    by_contra! H
    have H':(j:ℝ)≤ -(N:ℝ)-1:=by exact_mod_cast (show j≤ -(N:ℤ)-1 by omega)
    nlinarith[(abs_le.mp hj).2,mul_le_mul_of_nonneg_left ht0 hR.le]
  have hjhi:j≤(N:ℤ):=by
    by_contra! H
    have H':(N:ℝ)+1≤(j:ℝ):=by exact_mod_cast (show (N:ℤ)+1≤j by omega)
    nlinarith[(abs_le.mp hj).1,mul_le_mul_of_nonneg_left ht1 hR.le]
  let δ:=2*(arctan ((j:ℝ)/(N:ℝ))-arctan t)
  have hStep:|(j:ℝ)/(N:ℝ)-t|≤1/(2*(N:ℝ)):=by
    have h:=hj
    rw[abs_sub_comm] at h
    rw[show (j:ℝ)-(N:ℝ)*t=(N:ℝ)*((j:ℝ)/(N:ℝ)-t) by field_simp <;> ring,abs_mul,abs_of_pos hR] at h
    apply (le_div_iff₀ (by positivity : 0<2*(N:ℝ))).2
    nlinarith
  have hδ:|δ|≤1/(N:ℝ):=by
    unfold δ
    rw[abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have H:=mul_le_mul_of_nonneg_left ((arctan_sub_lipschitz _ _).trans hStep) (by norm_num : (0:ℝ)≤2)
    convert H using 1 <;> ring
  refine ⟨δ,hδ,?_⟩
  have hEq:z*cis δ=e*circleRational ((j:ℝ)/(N:ℝ)):=by
    rw[hzEq,circleRational_arctan,circleRational_arctan]
    rw[mul_assoc,←cis_add]
    congr 1
    unfold δ
    ring_nf
  rw[hEq]
  by_cases hjN:j=(N:ℤ)
  · rw[hjN,Int.cast_natCast,div_self hR.ne']
    exact rationalLPGrid_endpoint N hN e he
  · exact ⟨j,hjlo,lt_of_le_of_ne hjhi hjN,e,he,rfl⟩

end
end R533.Actual
