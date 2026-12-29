module
public import R532.ActualDiagonalAmplitudeSum
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem diagonalLp_sum_real {ι:Type*}(I:Finset ι)(v:ι→ActualL2)(b:ι→ℝ)
    {r:ℝ}(hr:1≤r)(hb:∀i∈I,0≤b i)(hv:∀i∈I,eLpNorm' (v i:ℝ→ℂ) r volume≠⊤):
    let u:=∑i∈I,b i•v i
    eLpNorm' (u:ℝ→ℂ) r volume≠⊤∧
    (eLpNorm' (u:ℝ→ℂ) r volume).toReal≤∑i∈I,b i*(eLpNorm' (v i:ℝ→ℂ) r volume).toReal:=by
  intro u
  have H:eLpNorm' (u:ℝ→ℂ) r volume≤∑i∈I,ENNReal.ofReal (b i)*eLpNorm' (v i:ℝ→ℂ) r volume:=by
    have hA:(u:ℝ→ℂ)=ᵐ[volume]∑i∈I,b i•(v i:ℝ→ℂ):=
      (Lp.coeFn_finsetSum I (fun i=>b i•v i)).trans (eventuallyEq_sum fun i _=>Lp.coeFn_smul _ _)
    rw[eLpNorm'_congr_ae hA]
    refine (eLpNorm'_sum_le (fun i _=> (Lp.aestronglyMeasurable (v i)).const_smul _) hr).trans_eq ?_
    apply Finset.sum_congr rfl
    intro i hi
    rw[eLpNorm'_const_smul (b i) (zero_lt_one.trans_le hr),←ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (hb i hi)]
  have hFin:∀i∈I,ENNReal.ofReal (b i)*eLpNorm' (v i:ℝ→ℂ) r volume≠⊤:=fun i hi=>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hv i hi)
  refine ⟨ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr hFin) H,?_⟩
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hFin) H).trans_eq ?_
  rw[ENNReal.toReal_sum hFin]
  apply Finset.sum_congr rfl
  intro i hi
  rw[ENNReal.toReal_mul,ENNReal.toReal_ofReal (hb i hi)]

theorem diagonalLp_amplitude {r ε:ℝ}(hr:1≤r)(hε:0<ε)(hε1:ε<1):
    ∃C≥0,∀(I:Finset ℤ)(v:ℤ→ActualL2)(l:ℝ),0<l→
      (∀i∈I,eLpNorm' (v i:ℝ→ℂ) r volume≠⊤)→
      let X:=fun i=>(eLpNorm' (v i:ℝ→ℂ) r volume).toReal/l^(1/r)
      let u:=∑i∈I,(2^(i:ℝ):ℝ)•v i
      eLpNorm' (u:ℝ→ℂ) r volume≠⊤∧
      (eLpNorm' (u:ℝ→ℂ) r volume).toReal^r≤
        C*l*∑i∈I,(2^(i:ℝ):ℝ)^r*((X i)^(r*(1-ε))+(X i)^(r*(1+ε))) :=by
  have hr0:=zero_lt_one.trans_le hr
  obtain ⟨C,hC,H⟩:=diagonalAmplitude_sum hr0 hε hε1
  refine ⟨C,hC,?_⟩
  intro I v l hl hv X u
  obtain ⟨hFin,hSum⟩:=diagonalLp_sum_real I v (fun i:ℤ=>(2:ℝ)^(i:ℝ)) hr (fun _ _=>by positivity) hv
  refine ⟨hFin,?_⟩
  have he:∑i∈I,(2^(i:ℝ):ℝ)*(eLpNorm' (v i:ℝ→ℂ) r volume).toReal=
      l^(1/r)*∑i∈I,(2^(i:ℝ):ℝ)*X i:=by
    rw[Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    unfold X
    field_simp [(Real.rpow_pos_of_pos hl (1/r)).ne']
  refine (Real.rpow_le_rpow ENNReal.toReal_nonneg hSum hr0.le).trans ?_
  rw[he,Real.mul_rpow (Real.rpow_nonneg hl.le _) (Finset.sum_nonneg fun i hi=>by dsimp[X];positivity),
    ←Real.rpow_mul hl.le,one_div_mul_cancel hr0.ne',Real.rpow_one]
  have hX:∀i∈I,0≤X i:=fun _ _=>by dsimp[X];positivity
  exact (mul_le_mul_of_nonneg_left (H I X hX) hl.le).trans_eq (by ring)
end
end R532
