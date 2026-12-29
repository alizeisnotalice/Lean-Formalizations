module
public import R532.CFJLZ36.HighWeightedBound

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal Topology ContDiff Interval
noncomputable section
set_option maxHeartbeats 4000000

theorem annulusAdj_scale (α s σ:ℝ){N:ℝ}(hN:0<N)(T:ℝ→ℝ)(g:ℝ→ℂ)(x:ℝ):
    ‖annulusAdj α s s N T g x‖=N^(-(s-σ))*‖annulusAdj α s σ N T g x‖:=by
  unfold annulusAdj
  rw [sub_self,Real.rpow_zero,Complex.ofReal_one,one_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hN.le _),←mul_assoc,←Real.rpow_add hN,neg_add_cancel,Real.rpow_zero,one_mul]

def highSum (α s:ℝ)(I:Finset ℕ)(T:ℝ→ℝ)(g:ℝ→ℂ)(x:ℝ):ℝ:=
  ∑j∈I,‖annulusAdj α s s (freqN j) T g x‖

theorem highSum_measurable {α:ℝ}(hα:0<α)(s:ℝ)(I:Finset ℕ){T:ℝ→ℝ}(hT:Measurable T)
    {g:ℝ→ℂ}(hg:Measurable g):Measurable (highSum α s I T g):=
  Finset.measurable_sum _ (fun j _=>(annulusAdj_measurable hα s s (freqN_ge_one j) hT hg).norm)

theorem highSum_nonneg (α s:ℝ)(I:Finset ℕ)(T:ℝ→ℝ)(g:ℝ→ℂ)(x:ℝ):0≤highSum α s I T g x:=
  Finset.sum_nonneg (fun _ _=>norm_nonneg _)

theorem highSum_bound {α s σ q:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hσ:0≤σ)(hσ':σ<α/2)
    (hq:2<q)(hInterp:s-σ=(1-2/q)*(α/2-σ))(hWeak:WeakAdjointSquare α s σ):
    ∃C>0,∀h:ℕ,∀I:Finset ℕ,(∀j∈I,(h:ℝ)≤(j:ℝ)*α)→
      ∀T:ℝ→ℝ,Measurable T→(∀y,|T y|≤1)→∀g:ℝ→ℂ,Measurable g→Integrable g→
      ∀B≥0,(∀x,‖g x‖≤B)→(∀y,g y≠0→y∈timeCell T h)→
      eLpNorm (highSum α s I T g) (ENNReal.ofReal q) volume≤
        ENNReal.ofReal (C*2^(-(h:ℝ)*(1-2/q)/2))*eLpNorm g (ENNReal.ofReal q) volume:=by
  have hq0:0<q:=by linarith
  obtain ⟨D,hD,hD'⟩:=weightedHighEnergy_bound hα hα1 hs hσ hq hWeak
  obtain ⟨A,hA,K,hK,hR⟩:=high_adjoint_rows (σ:=σ) hα hα1 hs
  obtain ⟨P,hP,hP'⟩:=interpolation_scale_sum hq (show 0<α/2-σ by linarith)
  let C:=P*(A^(q-2)*D)^(1/q)
  have hC:0<C:=by dsimp[C];positivity
  refine ⟨C,hC,?_⟩
  intro h I hI T hT hTb g hg hInt B hB hb hSupport
  let Aₕ:=A*2^(-(h:ℝ)/2)
  have hAₕ:0<Aₕ:=by dsimp[Aₕ];positivity
  let b:=fun j x=>highB α h j g x
  let a:=fun j x=>‖annulusAdj α s σ (freqN j) T g x‖
  let E:=fun x=>∑j∈I,a j x^2*b j x^(q-2)
  have hE:∀x,0≤E x:=fun x=>Finset.sum_nonneg (fun j _=>mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (highB_nonneg _ _ _ _ _) _))
  have hPt (x:ℝ):highSum α s I T g x≤P*(Aₕ^(q-2)*E x)^(1/q):=by
    have H:=hP' I (fun j=>a j x) (fun j=>b j x) Aₕ hAₕ.le (fun _=>norm_nonneg _)
      (fun j=>highB_nonneg _ _ _ _ _) (highB_monotone hα1 h hg hB hb x)
      (fun j hj=>(hR h j (hI j hj) T hT g hg hInt B hB hb hSupport x).1)
    have hL:highSum α s I T g x=∑j∈I,(2:ℝ)^(-(j:ℝ)*(1-2/q)*(α/2-σ))*a j x:=by
      unfold highSum
      apply Finset.sum_congr rfl
      intro j hj
      rw [annulusAdj_scale α s σ (zero_lt_one.trans_le (freqN_ge_one j)),hInterp]
      dsimp [a,freqN]
      rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
      congr 2;ring
    have hE':(∑j∈I,(a j x)^2*(Aₕ*b j x)^(q-2))=Aₕ^(q-2)*E x:=by
      unfold E
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Real.mul_rpow hAₕ.le (highB_nonneg _ _ _ _ _)]
      ring
    rw [←hL,hE'] at H
    exact H
  have hQ:∀x,(highSum α s I T g x)^q≤P^q*Aₕ^(q-2)*E x:=by
    intro x
    refine (Real.rpow_le_rpow (highSum_nonneg _ _ _ _ _ _) (hPt x) hq0.le).trans_eq ?_
    rw [Real.mul_rpow hP.le (Real.rpow_nonneg (by positivity [hE x]) _),←Real.rpow_mul (by positivity [hE x]),
      one_div_mul_cancel hq0.ne',Real.rpow_one,mul_assoc]
  have hS:=weightedHighEnergy_bound hα hα1 hs hσ hq hWeak
  have hEint:(∫⁻x,ENNReal.ofReal (E x))≤ENNReal.ofReal D*(∫⁻x,ENNReal.ofReal (‖g x‖^q)):=
    hD' h I hI T hT hTb g hg hInt B hB hb hSupport
  have hEm:Measurable E:=Finset.measurable_sum _ (fun j _=>
    (((annulusAdj_measurable hα s σ (freqN_ge_one j) hT hg).norm.pow_const (2:ℕ))).mul
      ((highB_measurable _ _ _ hg).pow_const _))
  have hInt':(∫⁻x,ENNReal.ofReal ((highSum α s I T g x)^q))≤
      ENNReal.ofReal (P^q*Aₕ^(q-2)*D)*(∫⁻x,ENNReal.ofReal (‖g x‖^q)):=by
    have H:(∫⁻x,ENNReal.ofReal ((highSum α s I T g x)^q))≤
        ∫⁻x,ENNReal.ofReal (P^q*Aₕ^(q-2))*ENNReal.ofReal (E x):=by
      apply lintegral_mono;intro x
      have he:ENNReal.ofReal (P^q*Aₕ^(q-2)*E x)=ENNReal.ofReal (P^q*Aₕ^(q-2))*ENNReal.ofReal (E x):=
        ENNReal.ofReal_mul (by positivity)
      exact (ENNReal.ofReal_le_ofReal (hQ x)).trans_eq he
    rw [lintegral_const_mul _ hEm.ennreal_ofReal] at H
    exact (H.trans (mul_le_mul_right hEint _)).trans_eq (by rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity)])
  have hQm:Measurable (highSum α s I T g):=highSum_measurable hα s I hT hg
  have hqN:ENNReal.ofReal q≠0:=by positivity
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqN ENNReal.ofReal_ne_top hQm.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hqN ENNReal.ofReal_ne_top hg.aestronglyMeasurable,ENNReal.toReal_ofReal hq0.le]
  have hNorm (x:ℝ):‖highSum α s I T g x‖ₑ^q=ENNReal.ofReal ((highSum α s I T g x)^q):=by
    rw [←ofReal_norm,Real.norm_of_nonneg (highSum_nonneg _ _ _ _ _ _),ENNReal.ofReal_rpow_of_nonneg (highSum_nonneg _ _ _ _ _ _) hq0.le]
  have hgNorm (x:ℝ):‖g x‖ₑ^q=ENNReal.ofReal (‖g x‖^q):=by rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
  simp_rw [hNorm,hgNorm]
  refine (ENNReal.rpow_le_rpow hInt' (one_div_nonneg.mpr hq0.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le),ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hq0.le)]
  congr 2
  dsimp [C,Aₕ]
  rw [Real.mul_rpow (by positivity:0≤P^q*(A*2^(-(h:ℝ)/2))^(q-2)) hD.le,
    Real.mul_rpow (by positivity:0≤P^q) (by positivity),←Real.rpow_mul hP.le,mul_one_div_cancel hq0.ne',Real.rpow_one,
    Real.mul_rpow hA.le (by positivity),Real.mul_rpow (by positivity:0≤A^(q-2)) hD.le,
    Real.mul_rpow (by positivity:0≤A^(q-2)) (by positivity),
    ←Real.rpow_mul (by norm_num:0≤(2:ℝ)),←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
  have he:-(h:ℝ)/2*(q-2)*(1/q)=-(h:ℝ)*(1-2/q)/2:=by field_simp [hq0.ne']
  rw [he]
  ring

end
end R532.CFJLZ36
