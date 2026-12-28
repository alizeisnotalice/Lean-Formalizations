module
public import R533.ActualLengthFourDirection

@[expose] public section
namespace R533.Actual
open Real Finset Set Filter
open scoped BigOperators Topology
noncomputable section

theorem row_maximum_even_coordinate {m:ℕ}(k:Fin m→ℤ)(w x:Fin m→ℝ)(i:Fin m)
    (hk:k i=0∨(k i).natAbs=2)
    (hMax:∀y:Fin m→ℝ,phaseCongruent (relationDot k y) (relationDot k x)→cosineWeight w y≤cosineWeight w x):
    0≤w i*cos (x i):=by
  let v:Fin m→ℝ:=Pi.single i 1
  let y:Fin m→ℝ:=fun j=>x j+π*v j
  have hD:relationDot k v=(k i:ℝ):=by unfold relationDot v;rw[←dotProduct,dotProduct_single];simp
  have hEven:∃a:ℤ,k i=2*a:=by
    rcases hk with h|h
    · exact ⟨0,by omega⟩
    · have H:k i=2∨k i= -2:=by omega
      rcases H with H|H
      · exact ⟨1,by omega⟩
      · exact ⟨-1,by omega⟩
  obtain ⟨a,ha⟩:=hEven
  have hy:phaseCongruent (relationDot k y) (relationDot k x):=by
    refine ⟨a,?_⟩
    rw[show relationDot k y=relationDot k x+π*relationDot k v from relationDot_shift _ _ _ _,hD,ha]
    push_cast
    ring
  have hSum:cosineWeight w y=cosineWeight w x-2*w i*cos (x i):=by
    unfold cosineWeight
    have HF(j:Fin m):w j*cos (y j)=w j*cos (x j)-(if j=i then 2*w i*cos (x i) else 0):=by
      by_cases hj:j=i
      · subst j
        simp[y,v,Real.cos_add_pi]
        ring
      · simp[y,v,Pi.single_apply,hj]
    simp_rw[HF,Finset.sum_sub_distrib]
    simp
  have H:=hMax y hy
  linarith

theorem row_maximum_sine_zero {m:ℕ}(k:Fin m→ℤ)(w x v:Fin m→ℝ)(hkv:relationDot k v=0)
    (hMax:∀y:Fin m→ℝ,phaseCongruent (relationDot k y) (relationDot k x)→cosineWeight w y≤cosineWeight w x):
    ∑i,w i*sin (x i)*v i=0:=by
  let F:=fun h:ℝ=>cosineWeight w (fun i=>x i+h*v i)
  have hf:IsMaxOn F univ 0:=by
    intro h _
    have he:relationDot k (fun i=>x i+h*v i)=relationDot k x:=by rw[relationDot_shift,hkv,mul_zero,add_zero]
    simpa[F] using hMax _ (by rw[he];exact phaseCongruent_refl _)
  have hd:HasDerivAt F (∑i,-(w i*sin (x i)*v i)) 0:=by
    unfold F cosineWeight
    apply HasDerivAt.fun_sum
    intro i _
    have H:=((Real.hasDerivAt_cos (x i+0*v i)).comp 0 (((hasDerivAt_id 0).mul_const (v i)).const_add (x i))).const_mul (w i)
    simp only[zero_mul,add_zero,id_eq,one_mul] at H
    convert H using 1
    · funext y;simp[Function.comp_def] <;> ring
    · ring
  have hlocal:IsLocalMax F 0:=Filter.Eventually.of_forall fun t=>hf (mem_univ t)
  have hz:=hlocal.hasDerivAt_eq_zero hd
  rw[Finset.sum_neg_distrib,neg_eq_zero] at hz
  exact hz

theorem row_maximum_ternary_cosine {m:ℕ}(k:Fin m→ℤ)(w x v:Fin m→ℝ)
    (hv:∀i,v i= -1∨v i=0∨v i=1)(hkv:relationDot k v=0)
    (hv0:∀i,v i=0→k i=0∨(k i).natAbs=2)
    (hMax:∀y:Fin m→ℝ,phaseCongruent (relationDot k y) (relationDot k x)→cosineWeight w y≤cosineWeight w x)
    (h:ℝ):cosineWeight w x*cos h≤cosineWeight w (fun i=>x i+h*v i):=by
  let A:ℝ:=∑i,if v i=0 then w i*cos (x i) else 0
  have hA:0≤A:=by
    unfold A
    apply Finset.sum_nonneg
    intro i _
    split_ifs with hi
    · exact row_maximum_even_coordinate k w x i (hv0 i hi) hMax
    · exact le_refl 0
  have he:cosineWeight w (fun i=>x i+h*v i)=A+(cosineWeight w x-A)*cos h-
      sin h*(∑i,w i*sin (x i)*v i):=by
    unfold A cosineWeight
    rw[←Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases hv i with hi|hi|hi
    · simp[hi,Real.cos_add,Real.cos_neg,Real.sin_neg] <;> ring
    · simp[hi]
    · simp[hi,Real.cos_add] <;> ring
  rw[he,row_maximum_sine_zero k w x v hkv hMax,mul_zero,sub_zero]
  nlinarith[mul_nonneg hA (sub_nonneg.mpr (Real.cos_le_one h))]

theorem actual_length_four_cL_bound {A B H:ℕ}(hn:normalizedTuple A B H)
    {k b:Fin 4→ℤ}(hL:rankTwoAffineLattice (fourTuple A B H) k b)(hk:(∑i,k i)=0)
    (hl:relationLength k=4)(hD:2≤transverseDistance k b):
    (Real.sqrt 2/2)*cos (π/transverseDistance k b)≤actualCL (oneDimensionalRows (fourTuple A B H)):=by
  obtain ⟨v,hv,hkv,hbv,hv0⟩:=lengthFour_transverse_direction (b:=b) hk hl
  let n:=fourTuple A B H
  let S:Set ℝ:={v|∃w φ:Fin 4→ℝ,probabilityWeights w∧actualPhaseF (oneDimensionalRows n) w φ=v}
  have hN:S.Nonempty:=by
    refine ⟨actualPhaseF (oneDimensionalRows n) (relationWeight k) (fun _=>0),relationWeight k,(fun _=>0),relationWeight_probability k (by omega),rfl⟩
  apply le_csInf hN
  rintro z ⟨w,φ,hw,rfl⟩
  obtain ⟨x,hx,hMax⟩:=row_maximum k (by omega) w (relationDot k φ)
  obtain ⟨z,hz,hcz⟩:=rank_one_uniform_lower k (by omega) w hw (relationDot k φ)
  let h:=wrappedAngle (relationDot b φ-relationDot b x)/transverseDistance k b
  let y:Fin 4→ℝ:=fun i=>x i+h*v i
  have hDp:0<transverseDistance k b:=by linarith
  have hAbs:|h|≤π/transverseDistance k b:=by
    unfold h
    rw[abs_div,abs_of_pos hDp]
    exact div_le_div_of_nonneg_right (abs_le.mpr (wrappedAngle_mem _)) hDp.le
  have hangle:π/transverseDistance k b≤π/2:=div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hD
  have hcos:cos (π/transverseDistance k b)≤cos h:=by
    rw[←Real.cos_abs h]
    have ha:|h|∈Icc (0:ℝ) π:=⟨abs_nonneg _,by linarith[Real.pi_pos]⟩
    have hb:π/transverseDistance k b∈Icc (0:ℝ) π:=⟨by positivity,by linarith[Real.pi_pos]⟩
    exact Real.antitoneOn_cos ha hb hAbs
  have hsmall:0≤π/transverseDistance k b:=by positivity
  have hnangle:-(π/2)≤π/transverseDistance k b:=by linarith[Real.pi_pos]
  have hcos0:0≤cos (π/transverseDistance k b):=Real.cos_nonneg_of_neg_pi_div_two_le_of_le hnangle hangle
  have hxlow:Real.sqrt 2/2≤cosineWeight w x:=by
    rw[hl,Nat.cast_ofNat,Real.cos_pi_div_four] at hcz
    exact hcz.trans (hMax z hz)
  have hYk:phaseCongruent (relationDot k y) (relationDot k φ):=by
    rw[show relationDot k y=relationDot k x+h*relationDot k v from relationDot_shift _ _ _ _,hkv,mul_zero,add_zero]
    exact hx
  have hYb:phaseCongruent (relationDot b y) (relationDot b φ):=by
    rw[show relationDot b y=relationDot b x+h*relationDot b v from relationDot_shift _ _ _ _,hbv]
    have hmul:h*transverseDistance k b=wrappedAngle (relationDot b φ-relationDot b x):=div_mul_cancel₀ _ hDp.ne'
    rw[hmul,wrappedAngle_eq]
    refine ⟨-toIocDiv Real.two_pi_pos (-π) (relationDot b φ-relationDot b x),?_⟩
    push_cast
    ring
  have hOrbit:phaseOrbit n φ y:=(normalized_twoRow_phaseOrbit hn.2.2.2.1 hL φ y).2 ⟨hYk,hYb⟩
  have hY:cosineWeight w y≤actualPhaseF (oneDimensionalRows n) w φ:=
    (actualPhaseF_isGreatest (oneDimensionalRows n) w φ).2
      ⟨y,(oneDimensionalOrbit_eq n φ y).2 hOrbit,rfl⟩
  have hM:=row_maximum_ternary_cosine k w x v hv hkv hv0 (fun z hz=>hMax z (phaseCongruent_trans hz hx)) h
  exact (mul_le_mul hxlow hcos hcos0 (le_trans (by positivity) hxlow)).trans (hM.trans hY)
end
end R533.Actual
