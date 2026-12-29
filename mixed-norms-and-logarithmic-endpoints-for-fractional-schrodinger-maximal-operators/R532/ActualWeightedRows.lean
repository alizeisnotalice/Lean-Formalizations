module
public import R532.ActualTimeLorentzFamily
public import R532.ActualLorentzStrong

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def actualInputRaw {I:Finset ℕ}(c p:ℝ)(g:ℕ→ActualL2)(x:ActualInputSpace I):ℂ:=
  (2:ℝ)^(-(x.1.val:ℝ)*c/p)•g x.1.val x.2

theorem actualInputRaw_measurable {I:Finset ℕ}(c p:ℝ)(g:ℕ→ActualL2):
    Measurable (actualInputRaw (I:=I) c p g):=by
  apply measurable_from_prod_countable_right
  intro j
  exact (measurable_const (a:=(2:ℝ)^(-(j.val:ℝ)*c/p))).smul (Lp.stronglyMeasurable (g j.val)).measurable

theorem actualInputRaw_power {I:Finset ℕ}(c p r:ℝ)(hr:0<r)(g:ℕ→ActualL2):
    ∫⁻x,‖actualInputRaw c p g x‖ₑ^r∂actualInputMeasure I c=
      ∑j:I,ENNReal.ofReal ((2:ℝ)^((j.val:ℝ)*c-(j.val:ℝ)*c/p*r))*
        (∫⁻x:ℝ,‖g j.val x‖ₑ^r):=by
  rw [actualInput_lintegral I c _ ((actualInputRaw_measurable c p g).eNorm.pow_const _)]
  apply Finset.sum_congr rfl
  intro j _
  have he(x:ℝ):‖actualInputRaw c p g (j,x)‖ₑ^r=
      ENNReal.ofReal ((2:ℝ)^(-(j.val:ℝ)*c/p*r))*‖g j.val x‖ₑ^r:=by
    unfold actualInputRaw
    rw [enorm_smul,ENNReal.mul_rpow_of_nonneg _ _ hr.le,←ofReal_norm,Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by norm_num) _),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hr.le,←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
  simp_rw [he]
  rw [lintegral_const_mul _ ((Lp.stronglyMeasurable (g j.val)).measurable.eNorm.pow_const _),←mul_assoc]
  unfold actualInputWeight
  rw [←ENNReal.ofReal_mul (by positivity),←Real.rpow_add (by norm_num:0<(2:ℝ))]
  congr 3
  ring

theorem actualInputRaw_memLp {I:Finset ℕ}(c p r:ℝ)(hr:0<r)(g:ℕ→ActualL2)
    (hg:∀j∈I,MemLp (g j:ℝ→ℂ) (ENNReal.ofReal r) volume):
    MemLp (actualInputRaw c p g:ActualInputSpace I→ℂ) (ENNReal.ofReal r) (actualInputMeasure I c):=by
  apply (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hr)).2
  rw [actualNorm_finite _ (actualInputRaw_measurable c p g).aestronglyMeasurable hr,
    eLpNorm'_eq_lintegral_eNorm,actualInputRaw_power c p r hr g]
  apply ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hr.le)
  apply ENNReal.sum_ne_top.mpr
  intro j hj
  have hN:=lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top
    (hg j.val j.property).eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal hr.le] at hN
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN.ne

def actualInputFromRows (I:Finset ℕ)(c p:ℝ)(g:ℕ→ActualL2):ActualWeightedL2 I c:=
  (show MemLp (actualInputRaw c p g:ActualInputSpace I→ℂ) 2 (actualInputMeasure I c) from by
    have H:=actualInputRaw_memLp (I:=I) c p 2 (by norm_num) g (fun j hj=>by simpa using Lp.memLp (g j))
    simpa using H).toLp (actualInputRaw c p g)

theorem actualInputFromRows_ae {I:Finset ℕ}(c p:ℝ)(g:ℕ→ActualL2):
    (actualInputFromRows I c p g:ActualInputSpace I→ℂ)=ᵐ[actualInputMeasure I c]actualInputRaw c p g:=
  MemLp.coeFn_toLp _

theorem actualInputFromRows_memLp {I:Finset ℕ}{p:ℝ}(hp:0<p)(c:ℝ)(g:ℕ→ActualL2)
    (hg:∀j∈I,MemLp (g j:ℝ→ℂ) (ENNReal.ofReal p) volume):
    MemLp (actualInputFromRows I c p g:ActualInputSpace I→ℂ) (ENNReal.ofReal p) (actualInputMeasure I c):=
  (actualInputRaw_memLp c p p hp g hg).ae_eq (actualInputFromRows_ae c p g).symm

theorem actualInputFromRows_power {I:Finset ℕ}{p:ℝ}(hp:0<p)(c:ℝ)(g:ℕ→ActualL2):
    ∫⁻x,‖actualInputFromRows I c p g x‖ₑ^p∂actualInputMeasure I c=
      ∑j∈I,(eLpNorm' (g j:ℝ→ℂ) p volume)^p:=by
  rw [lintegral_congr_ae ((actualInputFromRows_ae c p g).mono fun x hx=>by rw [hx]),
    actualInputRaw_power c p p hp g,←Finset.sum_attach I]
  apply Finset.sum_congr rfl
  intro j hj
  rw [show (j.val:ℝ)*c-(j.val:ℝ)*c/p*p=0 by field_simp <;> ring,
    Real.rpow_zero,ENNReal.ofReal_one,one_mul,lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp]

theorem actualInputFromRows_row {I:Finset ℕ}{p:ℝ}(hp:0<p)(c:ℝ)(g:ℕ→ActualL2)(j:I):
    actualInputScaledRow p j (actualInputFromRows I c p g)=g j.val:=by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul ((2:ℝ)^((j.val:ℝ)*c/p)) (actualInputRow j (actualInputFromRows I c p g)),
    actualInputRow_ae j (actualInputFromRows I c p g),
    actualInputMap_ae I c j (actualInputFromRows_ae c p g)] with x hx hy hz
  unfold actualInputScaledRow
  rw [hx,Pi.smul_apply,hy,hz]
  unfold actualInputRaw
  rw [smul_smul,←Real.rpow_add (by norm_num:0<(2:ℝ)),
    show (j.val:ℝ)*c/p+(-(j.val:ℝ)*c/p)=0 by ring,
    Real.rpow_zero,one_smul]

theorem actualInputFromRows_output (F:ActualTimeFamily)(I:Finset ℕ){p c b:ℝ}(hp:0<p)
    (A:ℕ→ActualL2Operator)(hs:F.s=b+c/p)(hA:∀j,F.B j=(2:ℝ)^(-(j:ℝ)*F.s)•A j)
    (g:ℕ→ActualL2):
    actualWeightedOperator I c b A (actualInputFromRows I c p g)=F.finiteOutput I g:=by
  rw [actualWeighted_sum_crosswalk F I p c b A hp hs hA]
  unfold ActualTimeFamily.finiteOutput
  apply Finset.sum_congr rfl
  intro j hj
  rw [actualInputAllRows,dif_pos hj,actualInputFromRows_row hp c g ⟨j,hj⟩]

end
end R532
