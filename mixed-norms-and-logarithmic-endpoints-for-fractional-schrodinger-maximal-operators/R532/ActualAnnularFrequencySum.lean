module
public import R532.ActualAnnularSmoothFamily

@[expose] public section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter Function FourierTransform Finset
open scoped ENNReal NNReal FourierTransform BigOperators Classical
noncomputable section

def lineSmoothL2 (a r:ℝ)(f:LineL2):LineL2:=𝓕⁻ ((lineCutoffFrequency_mem a r f).toLp _)

theorem lineSmoothL2_ae {a r:ℝ}(hr:0<r)(f:LineL2):
    (lineSmoothL2 a r f:ℝ→ℂ)=ᵐ[volume]lineSmoothOperator a r f:=
  lineSmoothOperator_ae hr f

theorem lineSharp_smooth_same {a r:ℝ}(hr:0<r)(f:LineL2)(x:ℝ):
    lineSharpOperator a r (lineSmoothL2 a r f) x=lineSharpOperator a r f x:=by
  unfold lineSharpOperator
  apply Real.fourierInv_congr_ae
  unfold lineSharpFrequency lineSmoothL2
  rw[fourier_fourierInv_eq]
  filter_upwards [(lineCutoffFrequency_mem a r f).coeFn_toLp] with ξ hξ
  by_cases H:ξ∈Ioc (a-r/2) (a+r/2)
  · rw[indicator_of_mem H,indicator_of_mem H,hξ,lineCutoffFrequency,lineCutoff_one hr (Ioc_subset_Icc_self H),one_mul]
  · simp[H]

theorem lineCutoff_grid_overlap {n:ℕ}(k:Fin n→ℤ)(hk:Injective k)(a₀ r:ℝ)(hr:0<r)(ξ:ℝ):
    (∑i:Fin n,‖lineCutoff (a₀+r*k i) r ξ‖ₑ^(2:ℝ))≤3:=by
  let j:ℤ:=⌊(ξ-a₀)/r⌋
  let S:=Finset.univ.filter (fun i:Fin n=>k i∈Finset.Icc (j-1) (j+1))
  have hS:∀i:Fin n,i∉S→lineCutoff (a₀+r*k i) r ξ=0:=by
    intro i hi
    by_contra H
    have hs:=lineCutoff_support hr H
    have hlow: (ξ-a₀)/r-1≤(k i:ℝ):=by
      have H:ξ-a₀≤r*((k i:ℝ)+1):=by linarith[hs.2]
      have hh: (ξ-a₀)/r≤(k i:ℝ)+1:=(div_le_iff₀ hr).mpr (by simpa [mul_comm] using H)
      linarith
    have hhigh:(k i:ℝ)≤(ξ-a₀)/r+1:=by
      have H:r*((k i:ℝ)-1)≤ξ-a₀:=by linarith[hs.1]
      have hh:(k i:ℝ)-1≤(ξ-a₀)/r:=(le_div_iff₀ hr).mpr (by simpa [mul_comm] using H)
      linarith
    have hj₁:(j:ℝ)≤(ξ-a₀)/r:=Int.floor_le _
    have hj₂:(ξ-a₀)/r<(j:ℝ)+1:=Int.lt_floor_add_one _
    have hlo:(j-1:ℤ)≤k i:=by exact_mod_cast (show (j:ℝ)-1≤(k i:ℝ) by linarith)
    have hhi:k i≤j+1:=by
      have hlt:(k i:ℝ)<(j:ℝ)+2:=by linarith
      have H':k i<j+2:=by exact_mod_cast hlt
      omega
    apply hi
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Icc];exact ⟨hlo,hhi⟩
  have hCard:S.card≤3:=by
    have hSub:S.image k⊆Finset.Icc (j-1) (j+1):=by
      intro z hz
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hi).2
    have H:=Finset.card_le_card hSub
    rw[Finset.card_image_of_injective _ hk,Int.card_Icc] at H
    have hs:(j+1+1-(j-1)).toNat=3:=by omega
    rwa[hs] at H
  calc
    _≤∑i:Fin n,if i∈S then 1 else (0:ℝ≥0∞):=by
      apply Finset.sum_le_sum
      intro i hi
      by_cases H:i∈S
      · simp only[H,if_true]
        rw[←ofReal_norm,show (1:ℝ≥0∞)=(ENNReal.ofReal 1)^(2:ℝ) by simp]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (lineCutoff_norm _ _ _)) (by norm_num)
      · simp [H,hS i H]
    _=S.card:=by simp [Finset.sum_filter,Finset.sum_ite_mem]
    _≤3:=by exact_mod_cast hCard

def frequencySumConstant (p:ℝ):ℝ≥0∞:=
  sharpLpConstant p*((ENNReal.ofReal smoothScale)^p*(ENNReal.ofReal p*(4*3)*ENNReal.ofReal (1/(p-2))))

theorem frequencySumConstant_ne_top {p:ℝ}(hp:0≤p):frequencySumConstant p≠⊤:=by
  unfold frequencySumConstant
  apply ENNReal.mul_ne_top sharpLpConstant_ne_top
  apply ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofReal_ne_top)
  finiteness

/-- The original frequency-sum inequality for disjoint equal-width
grid intervals, physically interpreted on genuine L² input. -/
theorem line_frequency_sum {n:ℕ}(k:Fin n→ℤ)(hk:Injective k)(a₀:ℝ){r p:ℝ}(hr:0<r)(hp:2<p)(hp4:p<4)(f:LineL2):
    (∑i:Fin n,∫⁻x,‖lineSharpOperator (a₀+r*k i) r f x‖ₑ^p)≤
      frequencySumConstant p*(∫⁻x,‖f x‖ₑ^p):=by
  let a:Fin n→ℝ:=fun i=>a₀+r*k i
  have H:=smooth_family_Lp a hr hp 3 (lineCutoff_grid_overlap k hk a₀ r hr) f
  calc
    _≤∑i:Fin n,sharpLpConstant p*(∫⁻x,‖lineSmoothOperator (a i) r f x‖ₑ^p):=by
      apply Finset.sum_le_sum
      intro i hi
      have hi:=lineSharpOperator_Lp (a:=a i) hr hp hp4 (lineSmoothL2 (a i) r f)
      simp_rw[lineSharp_smooth_same hr] at hi
      have he:(∫⁻x,‖lineSmoothL2 (a i) r f x‖ₑ^p)=(∫⁻x,‖lineSmoothOperator (a i) r f x‖ₑ^p):=by
        apply lintegral_congr_ae
        filter_upwards [lineSmoothL2_ae (a:=a i) hr f] with x hx
        rw[hx]
      rwa[he] at hi
    _=sharpLpConstant p*(∑i:Fin n,∫⁻x,‖lineSmoothOperator (a i) r f x‖ₑ^p):=by rw[Finset.mul_sum]
    _≤_:=by
      unfold frequencySumConstant
      rw[mul_assoc]
      exact mul_le_mul' le_rfl H

end
end R532.CFJLZSelection
