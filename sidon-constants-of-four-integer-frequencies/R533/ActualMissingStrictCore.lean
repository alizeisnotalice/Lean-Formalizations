module
public import R533.ActualCompactPerturb

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section

theorem phaseCongruent_sin {x y:ℝ}(h:phaseCongruent x y):sin x=sin y:=by
  have H:cis x=cis y:=(cis_congruent_iff _ _).2 h
  have him(t:ℝ):(cis t).im=sin t:=by
    unfold cis
    rw[Circle.coe_exp,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
    simp only[Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,mul_one,zero_add,add_zero]
  have he:=congrArg Complex.im H
  rwa[him,him] at he

theorem congruent_mul_int(g:ℤ){x y:ℝ}(h:phaseCongruent x y):
    phaseCongruent ((g:ℝ)*x) ((g:ℝ)*y):=by
  obtain ⟨z,hz⟩:=h
  refine ⟨g*z,?_⟩
  rw[hz]
  push_cast
  ring

theorem cosine_root_upper {g:ℤ}(hg:0<g){x s:ℝ}(h:phaseCongruent ((g:ℝ)*x) s):
    cos x≤cos (circularDistance s/(g:ℝ)):=by
  have hgR:0<(g:ℝ):=by exact_mod_cast hg
  have hx:phaseCongruent x (wrappedAngle x):=⟨toIocDiv Real.two_pi_pos (-π) x,by rw[wrappedAngle_eq];ring⟩
  have hC:phaseCongruent ((g:ℝ)*wrappedAngle x) s:=phaseCongruent_trans (congruent_mul_int g (phaseCongruent_symm hx)) h
  have hD:circularDistance s≤|(g:ℝ)*wrappedAngle x|:=by
    rw[←circularDistance_congruent hC]
    have H:=(circularDistance_isLeast ((g:ℝ)*wrappedAngle x)).2 (show |(g:ℝ)*wrappedAngle x|∈range (fun z:ℤ=>|(g:ℝ)*wrappedAngle x-(z:ℝ)*(2*π)|) from ⟨0,by simp⟩)
    simpa using H
  rw[abs_mul,abs_of_pos hgR] at hD
  have hb:circularDistance s/(g:ℝ)≤|wrappedAngle x|:=(div_le_iff₀ hgR).2 (by rwa[mul_comm])
  rw[←cos_wrappedAngle x,←Real.cos_abs]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg (circularDistance_bounds s).1 hgR.le)
    (abs_le.mpr (wrappedAngle_mem x)) hb

theorem missing_phase_branch {m:ℕ}(b:Fin m→ℤ)(j:Fin m){g:ℤ}(hb:b j=g)
    (x x₀:Fin m→ℝ)(s:ℝ)(hx₀:x₀ j=0)
    (hx:∀i,i≠j→phaseCongruent (x i) (x₀ i))
    (hs:phaseCongruent (relationDot b x) s):
    phaseCongruent ((g:ℝ)*x j) (s-relationDot b x₀):=by
  classical
  let y:=Function.update x₀ j (x j)
  have hA:phaseCongruent (relationDot b x) (relationDot b y):=relationDot_congruent b (fun i=>by
    by_cases hi:i=j
    · simp[y,hi];exact phaseCongruent_refl _
    · simpa[y,hi] using hx i hi)
  have he:relationDot b y=relationDot b x₀+(g:ℝ)*x j:=by
    unfold relationDot
    rw[←Finset.sum_erase_add _ _ (Finset.mem_univ j),←Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    have hEq:∑i∈Finset.univ.erase j,(b i:ℝ)*y i=∑i∈Finset.univ.erase j,(b i:ℝ)*x₀ i:=by
      apply Finset.sum_congr rfl
      intro i hi
      simp[y,(Finset.mem_erase.mp hi).1]
    rw[hEq]
    simp[y,hx₀,hb]
  have hB:=phaseCongruent_trans (phaseCongruent_symm hA) hs
  rw[he] at hB
  obtain ⟨z,hz⟩:=hB
  exact ⟨z,by linarith⟩

def missingShiftSine {m:ℕ}(k:Fin m→ℤ)(x:Fin m→ℝ):ℝ:=
  ∑i,relationWeight k i*sin (x i)*angleSign (k i)

theorem missingShiftSine_abs {m:ℕ}(k:Fin m→ℤ)(hl:0<relationLength k)(x:Fin m→ℝ):
    |missingShiftSine k x|≤1:=by
  have hw:=relationWeight_probability k hl
  unfold missingShiftSine
  calc
    _≤∑i,|relationWeight k i*sin (x i)*angleSign (k i)|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑i,relationWeight k i:=by
      apply Finset.sum_le_sum
      intro i _
      rw[abs_mul,abs_mul,abs_of_nonneg (hw.1 i)]
      have h1:=mul_le_mul_of_nonneg_left (abs_sin_le_one (x i)) (hw.1 i)
      have h2:=mul_le_mul h1 (angleSign_abs_le (k i)) (abs_nonneg _) (mul_nonneg (hw.1 i) (by norm_num))
      simpa using h2
    _=1:=hw.2

theorem missingShiftSine_branch {m:ℕ}(k:Fin m→ℤ)(hl:0<relationLength k)(x:Fin m→ℝ)(θ:ℝ)
    (h:∀i,k i≠0→phaseCongruent (x i) (angleSign (k i)*θ)):
    missingShiftSine k x=sin θ:=by
  have hw:=relationWeight_probability k hl
  unfold missingShiftSine
  have hT(i:Fin m):relationWeight k i*sin (x i)*angleSign (k i)=relationWeight k i*sin θ:=by
    by_cases H:k i=0
    · simp[relationWeight,H]
    · rw[phaseCongruent_sin (h i H)]
      rcases angleSign_cases _ H with hh|hh <;> simp[hh,Real.sin_neg]
  simp_rw[hT,←Finset.sum_mul,hw.2,one_mul]

theorem missingShiftSine_branch_neg {m:ℕ}(k:Fin m→ℤ)(hl:0<relationLength k)(x:Fin m→ℝ)(θ:ℝ)
    (h:∀i,k i≠0→phaseCongruent (x i) (-(angleSign (k i)*θ))):
    missingShiftSine k x= -sin θ:=by
  have H:=missingShiftSine_branch k hl x (-θ) (fun i hi=>by simpa only[mul_neg] using h i hi)
  simpa only[Real.sin_neg] using H

theorem cos_taylor_upper(a h:ℝ):cos (a+h)≤cos a-h*sin a+h^2/2:=by
  have H:=cos_taylor_lower (a+π) h
  rw[Real.cos_add_pi,Real.sin_add_pi,show a+π+h=a+h+π by ring,Real.cos_add_pi] at H
  linarith

def missingPerturbedWeight {m:ℕ}(k:Fin m→ℤ)(j:Fin m)(δ:ℝ):Fin m→ℝ:=
  fun i=>(1-δ)*relationWeight k i+if i=j then δ else 0

theorem missingPerturbedWeight_prob {m:ℕ}(k:Fin m→ℤ)(hl:0<relationLength k)(j:Fin m)
    {δ:ℝ}(h0:0≤δ)(h1:δ≤1):probabilityWeights (missingPerturbedWeight k j δ):=by
  have hw:=relationWeight_probability k hl
  refine ⟨?_,?_⟩
  · intro i
    unfold missingPerturbedWeight
    split_ifs <;> apply add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (hw.1 i)) <;> positivity
  · unfold missingPerturbedWeight
    rw[Finset.sum_add_distrib,←Finset.mul_sum,hw.2]
    simp

theorem missingPerturbed_bound {m:ℕ}(k:Fin m→ℤ)(hl:0<relationLength k)(j:Fin m)(hj:k j=0)
    (x:Fin m→ℝ)(d δ:ℝ)(h0:0≤δ)(h1:δ≤1):
    cosineWeight (missingPerturbedWeight k j δ) (fun i=>x i+δ*d*angleSign (k i))≤
      cosineWeight (relationWeight k) x+
        δ*(-cosineWeight (relationWeight k) x-d*missingShiftSine k x+cos (x j))+(|d|+d^2/2)*δ^2:=by
  let w:=relationWeight k
  have hw:=relationWeight_probability k hl
  have H:cosineWeight w (fun i=>x i+δ*d*angleSign (k i))≤
      cosineWeight w x-δ*d*missingShiftSine k x+(δ*d)^2/2:=by
    unfold cosineWeight
    have h:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>mul_le_mul_of_nonneg_left (cos_taylor_upper (x i) (δ*d*angleSign (k i))) (hw.1 i)
    simp only[mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib] at h
    have hLin:∑i,w i*(δ*d*angleSign (k i)*sin (x i))=δ*d*missingShiftSine k x:=by
      unfold missingShiftSine
      rw[Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _=>by ring
    have hQuad:∑i,w i*((δ*d*angleSign (k i))^2/2)≤(δ*d)^2/2:=by
      calc
        _=(δ*d)^2/2*∑i,w i*angleSign (k i)^2:=by
          rw[Finset.mul_sum];exact Finset.sum_congr rfl fun i _=>by ring
        _≤(δ*d)^2/2*∑i,w i:=by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum
          intro i _
          have ha:=pow_le_pow_left₀ (abs_nonneg _) (angleSign_abs_le (k i)) 2
          rw[sq_abs,one_pow] at ha
          simpa using mul_le_mul_of_nonneg_left ha (hw.1 i)
        _=_:=by rw[hw.2,mul_one]
    rw[hLin] at h
    linarith
  have hEq:cosineWeight (missingPerturbedWeight k j δ) (fun i=>x i+δ*d*angleSign (k i))=
      (1-δ)*cosineWeight w (fun i=>x i+δ*d*angleSign (k i))+δ*cos (x j):=by
    unfold cosineWeight missingPerturbedWeight
    simp only[add_mul,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum]
    congr 1
    simp only[ite_mul,zero_mul]
    simp[hj,angleSign]
  rw[hEq]
  have hA:=mul_le_mul_of_nonneg_left H (sub_nonneg.mpr h1)
  have hs:=missingShiftSine_abs k hl x
  have hprod:d*missingShiftSine k x≤|d|:=by
    calc
      _≤|d*missingShiftSine k x|:=le_abs_self _
      _=|d| * |missingShiftSine k x|:=abs_mul _ _
      _≤ |d|:=mul_le_of_le_one_right (abs_nonneg _) hs
  have hdq:δ^2*d*missingShiftSine k x≤δ^2 * |d|:=by
    nlinarith[mul_le_mul_of_nonneg_left hprod (sq_nonneg δ)]
  nlinarith[mul_nonneg h0 (sq_nonneg (δ*d))]
end
end R533.Actual
