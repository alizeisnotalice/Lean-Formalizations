module
public import R532.ActualCFJLZIntervalL2

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem physicalPhaseDensity_memLp (φ:ℝ → ℝ)(h:ℝ → ℂ)(hφ:Measurable φ)(hh:Measurable h)
    (hLp:MemLp h 2 volume)(z:Plane):MemLp (physicalPhaseDensity φ h z) 2 volume :=by
  have hm:Measurable (physicalPhaseDensity φ h z):=
    (physicalPhaseDensity_measurable φ h hφ hh).comp (measurable_const.prodMk measurable_id)
  apply (hLp.const_mul (1/(2*(Real.pi:ℂ)))).congr_norm hm.aestronglyMeasurable
  exact ae_of_all _ (fun ξ=>by
    rw [physicalPhaseDensity_norm,norm_mul,norm_div,norm_one,norm_mul]
    simp [Complex.norm_real,abs_of_pos Real.pi_pos,div_eq_mul_inv,mul_comm])

theorem physicalPhaseDensity_energy (φ:ℝ → ℝ)(h:ℝ → ℂ){B:ℝ}(hB:0 ≤ B)
    (hEnergy:(∫ξ,‖h ξ‖^2) ≤ B^2)(z:Plane):
    ∫ξ,‖physicalPhaseDensity φ h z ξ‖^2  ≤  (B/(2*Real.pi))^2 :=by
  simp only [physicalPhaseDensity_norm,div_pow]
  rw [integral_div]
  exact div_le_div_of_nonneg_right hEnergy (sq_nonneg _)

def physicalIntervalAmplitude (φ:ℝ → ℝ)(h:ℝ → ℂ)(z:Plane)(a b:ℝ):ℝ:=
  ‖∫ξ in Ico a b,physicalPhaseDensity φ h z ξ‖

def physicalDyadicAmplitude (φ:ℝ → ℝ)(h:ℝ → ℂ)(a b:ℝ)(z:Plane)(n k:ℕ):ℝ:=
  ‖∫ξ in dyadicCell a b n k,physicalPhaseDensity φ h z ξ‖

def physicalDyadicScore (φ:ℝ → ℝ)(h:ℝ → ℂ)(a b ε:ℝ)(z:Plane)(n k:ℕ):ℝ:=
  (dyadicWidth a b n)^(-ε)*physicalDyadicAmplitude φ h a b z n k

theorem physicalDyadicScore_measurable (φ:ℝ → ℝ)(h:ℝ → ℂ)(hφ:Measurable φ)(hh:Measurable h)
    (a b ε:ℝ)(n k:ℕ):Measurable (fun z=>physicalDyadicScore φ h a b ε z n k) :=
  measurable_const.mul ((measurable_frequencyIntegral _ (physicalPhaseDensity_measurable φ h hφ hh) _).norm)

/-- Actual bound for the dyadic score, using the L² density of the same
physical Fourier integral. The decay exponent is strictly positive
when ε=4γ₁<1/2. -/
theorem physicalDyadicScore_bound (φ:ℝ → ℝ)(h:ℝ → ℂ)(hφ:Measurable φ)(hh:Measurable h)
    (hLp:MemLp h 2 volume){B:ℝ}(hB:0 ≤ B)(hEnergy:(∫ξ,‖h ξ‖^2) ≤ B^2)
    {a b ε:ℝ}(hab:a<b)(z:Plane)(n k:ℕ):
    0 ≤ physicalDyadicScore φ h a b ε z n k ∧
      physicalDyadicScore φ h a b ε z n k  ≤ 
        (B/(2*Real.pi))*(b-a)^(1/2-ε)*((1/2:ℝ)^(1/2-ε))^n :=by
  have hw:=dyadicWidth_pos hab n
  let x:=a+(k:ℝ)*dyadicWidth a b n
  let y:=a+((k:ℝ)+1)*dyadicWidth a b n
  have hyx:y-x=dyadicWidth a b n:=by unfold x y;ring
  have hxy:x ≤ y:=by linarith only [hyx,hw]
  have H:=frequencyIntegral_L2 (physicalPhaseDensity_memLp φ h hφ hh hLp z)
    (div_nonneg hB (by positivity [Real.pi_pos])) (physicalPhaseDensity_energy φ h hB hEnergy z) hxy
  rw [hyx] at H
  refine ⟨mul_nonneg (Real.rpow_nonneg hw.le _) (norm_nonneg _),?_⟩
  unfold physicalDyadicScore physicalDyadicAmplitude
  change _*‖∫ξ in Ico x y,physicalPhaseDensity φ h z ξ‖ ≤ _
  apply (mul_le_mul_of_nonneg_left H (Real.rpow_nonneg hw.le _)).trans_eq
  calc
    _=(B/(2*Real.pi))*((dyadicWidth a b n)^(-ε)*(dyadicWidth a b n)^(1/2:ℝ)):=by ring
    _=(B/(2*Real.pi))*(dyadicWidth a b n)^(1/2-ε):=by rw [←Real.rpow_add hw];congr 2;ring
    _=_:=by
      have hEq:dyadicWidth a b n=(b-a)*(1/2:ℝ)^n:=by
        unfold dyadicWidth
        simp [div_eq_mul_inv]
      rw [hEq,Real.mul_rpow (sub_pos.mpr hab).le (pow_nonneg (by norm_num) _),
        ←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤1/2),
        mul_comm (n:ℝ) (1/2-ε),Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤1/2)]
      ring

/-- Actual measurable first maximizer and the interval comparison
before (2.18), with no assumption of concentration in an interval. -/
theorem actual_physical_dyadic_maximum (φ:ℝ → ℝ)(h:ℝ → ℂ)(hφ:Measurable φ)(hh:Measurable h)
    (hLp:MemLp h 2 volume){B:ℝ}(hB:0 ≤ B)(hEnergy:(∫ξ,‖h ξ‖^2) ≤ B^2)
    {a b ε:ℝ}(hab:a<b)(hε:0<ε)(hε2:ε<1/2):
    ∃code:Plane → ℕ,Measurable code ∧
      ∀z,let n:=(Nat.unpair (code z)).1
      let k:=(Nat.unpair (code z)).2
      k<2^n ∧
      ∀c d,a ≤ c → c<d → d ≤ b → 
        physicalIntervalAmplitude φ h z c d  ≤ 
          (2*physicalDyadicAmplitude φ h a b z n k/(dyadicWidth a b n)^ε)*(d-c)^ε/
            (1-(1/2:ℝ)^ε) :=by
  let P:=physicalDyadicScore φ h a b ε
  let C:ℝ:=(B/(2*Real.pi))*(b-a)^(1/2-ε)
  let q:ℝ:=(1/2:ℝ)^(1/2-ε)
  have hC:0 ≤ C:=mul_nonneg (div_nonneg hB (by positivity [Real.pi_pos])) (Real.rpow_nonneg (sub_pos.mpr hab).le _)
  have hq:0 ≤ q:=by positivity
  have hq1:q<1:=Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hε2)
  have hP:∀z n k,k<2^n → 0 ≤ P z n k ∧ P z n k ≤ C*q^n:=
    fun z n k _=>physicalDyadicScore_bound φ h hφ hh hLp hB hEnergy hab z n k
  let code:=fun z=>dyadicMaxCode (P z) C q hC hq hq1 (hP z)
  refine ⟨code,dyadicMax_selection_measurable P (physicalDyadicScore_measurable φ h hφ hh a b ε) C q hC hq hq1 hP,?_⟩
  intro z
  dsimp
  let n:=(Nat.unpair (code z)).1
  let k:=(Nat.unpair (code z)).2
  have H:=dyadicMaxCode_spec (P z) C q hC hq hq1 (hP z)
  have hW:=dyadicWidth_pos hab n
  let Pmax:=physicalDyadicAmplitude φ h a b z n k/(dyadicWidth a b n)^ε
  have hPmax:0 ≤ Pmax:=div_nonneg (norm_nonneg _) (Real.rpow_nonneg hW.le _)
  have hDyad:∀m l,l<2^m → ‖∫x in dyadicCell a b m l,physicalPhaseDensity φ h z x‖ ≤ Pmax*(dyadicWidth a b m)^ε:=by
    intro m l hl
    have H':P z m l ≤ P z n k:=H.2 m l hl
    have hm:=dyadicWidth_pos hab m
    have hEq:P z n k=Pmax:=by unfold P Pmax physicalDyadicScore;rw [Real.rpow_neg hW.le];ring
    rw [hEq] at H'
    unfold P physicalDyadicScore at H'
    rw [Real.rpow_neg hm.le,←div_eq_inv_mul] at H'
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hm ε)).mp H'
  refine ⟨H.1,?_⟩
  intro c d hac hcd hdb
  let ν:Measure ℝ:=volume.restrict (Ico a b)
  haveI:IsFiniteMeasure ν:=⟨by simp [ν,Real.volume_Ico,ENNReal.ofReal_lt_top]⟩
  have hMem:MemLp (physicalPhaseDensity φ h z) 2 ν:=(physicalPhaseDensity_memLp φ h hφ hh hLp z).restrict _
  have hInt:IntegrableOn (physicalPhaseDensity φ h z) (Ico a b):=hMem.integrable (by norm_num)
  have hh:=dyadic_integral_control hab hac hcd hdb hε hPmax (physicalPhaseDensity φ h z) hInt hDyad
  apply hh.trans_eq
  unfold Pmax
  ring

end R532.CFJLZSelection
