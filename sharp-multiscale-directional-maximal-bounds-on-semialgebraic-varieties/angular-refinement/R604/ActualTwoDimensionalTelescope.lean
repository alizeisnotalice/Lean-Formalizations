module
public import R604.ActualTwoDimensionalScale

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section

theorem twoDimensional_log_cost {N:ℕ}(hN:1≤N):
    Real.log (2+(N:ℝ))≤14*(N:ℝ)^(1/4:ℝ):=by
  have h:=log_square_quarter N hN
  have hq:1≤(N:ℝ)^(1/4:ℝ):=Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  have hg:0≤Real.log (2+(N:ℝ)):=Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0≤(N:ℝ)^(1/4:ℝ) by positivity)]

theorem twoDimensional_scalar_telescope {N:ℕ}(hN:1≤N){J:ℕ}
    (hSum:(∑j∈Finset.range J,((2:ℝ)^j)^(1/4:ℝ))≤16*(N:ℝ)^(1/8:ℝ))
    (hTerm:(N:ℝ)/(2:ℝ)^J≤(N:ℝ)^(1/2:ℝ)):
    Real.log (2+(N:ℝ))+
      (∑j∈Finset.range J,(N:ℝ)^(1/8:ℝ)*((2:ℝ)^j)^(1/4:ℝ))+
      ((N:ℝ)/(2:ℝ)^J)^(1/2:ℝ)≤31*(N:ℝ)^(1/4:ℝ):=by
  rw [←Finset.mul_sum]
  have hN₀:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have hM:=mul_le_mul_of_nonneg_left hSum (Real.rpow_nonneg hN₀.le (1/8:ℝ))
  have hP:(N:ℝ)^(1/8:ℝ)*(16*(N:ℝ)^(1/8:ℝ))=16*(N:ℝ)^(1/4:ℝ):=by
    rw [←mul_assoc,mul_comm ((N:ℝ)^(1/8:ℝ)) 16,mul_assoc,←Real.rpow_add hN₀]
    congr 2
    norm_num
  rw [hP] at hM
  have hT:=Real.rpow_le_rpow (by positivity:0≤(N:ℝ)/(2:ℝ)^J) hTerm (by norm_num:0≤(1/2:ℝ))
  rw [←Real.rpow_mul hN₀.le,show (1/2:ℝ)*(1/2)=1/4 by norm_num] at hT
  linarith [twoDimensional_log_cost hN]

theorem ennreal_half_square (a:ℝ≥0∞):(a^2)^(1/2:ℝ)=a:=by
  rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
  norm_num

/-- The original N^(1/4) norm optimization of the finite multiscale
comparison telescope. The expectations are the actual scalar
upper majorants furnished by the group and conflict estimates. -/
theorem actual_twoDimensional_telescope {Ω:Type*}[MeasurableSpace Ω]
    (μ:Measure Ω)[IsProbabilityMeasure μ]{n s d K:ℕ}{α:Type*}{v:α→Fin s→Ambient n}
    (F:Ω→ℕ→ActualComparisonFamily n s d K α v)(J:ℕ)(E:Finset α)(f:AmbientL2 n)
    (I T:Ω→ℝ≥0∞)(D:ℕ→Ω→ℝ≥0∞)(A:ℝ≥0∞)
    (hE:1≤E.card)
    (hSum:(∑j∈Finset.range J,((2:ℝ)^j)^(1/4:ℝ))≤16*(E.card:ℝ)^(1/8:ℝ))
    (hTerm:(E.card:ℝ)/(2:ℝ)^J≤(E.card:ℝ)^(1/2:ℝ))
    (hI:AEMeasurable I μ)(hT:AEMeasurable T μ)(hD:∀j<J,AEMeasurable (D j) μ)
    (hInit:∀ᵐω∂μ,∫⁻x,((F ω 0).maxRat E f x)^2∂volume≤I ω)
    (hLast:∀ᵐω∂μ,∫⁻x,((F ω J).errMaxRat E f x)^2∂volume≤T ω)
    (hDiff:∀ᵐω∂μ,∀j<J,∫⁻x,(comparisonDifferenceMax (F ω j) (F ω (j+1)) E f x)^2∂volume≤D j ω)
    (hEI:(∫⁻ω,I ω∂μ)≤A^2*ENNReal.ofReal (Real.log (2+(E.card:ℝ)))^2*ENNReal.ofReal ‖f‖^2)
    (hET:(∫⁻ω,T ω∂μ)≤A^2*ENNReal.ofReal ((E.card:ℝ)/(2:ℝ)^J)*ENNReal.ofReal ‖f‖^2)
    (hED:∀j<J,(∫⁻ω,D j ω∂μ)≤A^2*
      ENNReal.ofReal ((E.card:ℝ)^(1/4:ℝ)*((2:ℝ)^j)^(1/2:ℝ))*ENNReal.ofReal ‖f‖^2):
    ennL2Size volume (smoothGroupMaxRat E v f)≤
      31*A*ENNReal.ofReal ((E.card:ℝ)^(1/4:ℝ))*ENNReal.ofReal ‖f‖:=by
  let N:ℝ:=E.card
  have hN:0≤N:=Nat.cast_nonneg _
  have hlog:0≤Real.log (2+N):=Real.log_nonneg (by linarith)
  have take:∀u v:ℝ≥0∞,(A^2*u*v*ENNReal.ofReal ‖f‖^2)^(1/2:ℝ)=
      A*u^(1/2:ℝ)*v^(1/2:ℝ)*ENNReal.ofReal ‖f‖:=by
    intro u v
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num:0≤(1/2:ℝ)),ennreal_half_square]
  have H₀:=ENNReal.rpow_le_rpow hEI (by norm_num:0≤(1/2:ℝ))
  have HJ:=ENNReal.rpow_le_rpow hET (by norm_num:0≤(1/2:ℝ))
  have HM:=fun j hj=>ENNReal.rpow_le_rpow (hED j hj) (by norm_num:0≤(1/2:ℝ))
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num:0≤(1/2:ℝ)),ennreal_half_square] at H₀ HJ HM
  have hr:∀j:ℕ,0≤N/(2:ℝ)^j:=fun _=>by positivity
  rw [ENNReal.ofReal_rpow_of_nonneg (hr J) (by norm_num:0≤(1/2:ℝ))] at HJ
  have HM':∀j<J,(∫⁻ω,D j ω∂μ)^(1/2:ℝ)≤A*
      ENNReal.ofReal (N^(1/8:ℝ)*((2:ℝ)^j)^(1/4:ℝ))*ENNReal.ofReal ‖f‖:=by
    intro j hj
    have H:=HM j hj
    have hpos:0≤N^(1/4:ℝ)*((2:ℝ)^j)^(1/2:ℝ):=by positivity
    rw [ENNReal.ofReal_rpow_of_nonneg hpos (by norm_num:0≤(1/2:ℝ)),
      Real.mul_rpow (by positivity) (by positivity),←Real.rpow_mul hN,←Real.rpow_mul (by positivity:0≤(2:ℝ)^j),
      show (1/4:ℝ)*(1/2)=1/8 by norm_num,show (1/2:ℝ)*(1/2)=1/4 by norm_num] at H
    exact H
  apply (actual_comparison_sampling_telescope μ F J E f I T D hI hT hD hInit hLast hDiff).trans
  apply (add_le_add (add_le_add H₀ (Finset.sum_le_sum fun j hj=>HM' j (Finset.mem_range.mp hj))) HJ).trans
  rw [←Finset.sum_mul,←Finset.mul_sum,←add_mul,←add_mul,←mul_add,←mul_add]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun j _=>by positivity),←ENNReal.ofReal_add hlog (Finset.sum_nonneg fun _ _=>by positivity),
    ←ENNReal.ofReal_add (add_nonneg hlog (Finset.sum_nonneg fun _ _=>by positivity)) (by positivity)]
  have H:=ENNReal.ofReal_le_ofReal (twoDimensional_scalar_telescope hE hSum hTerm)
  rw [ENNReal.ofReal_mul (by norm_num:0≤(31:ℝ)),ENNReal.ofReal_ofNat] at H
  exact (mul_le_mul' (mul_le_mul' le_rfl H) le_rfl).trans_eq (by ac_rfl)

end
end R604
