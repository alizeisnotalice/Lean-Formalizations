module
public import R532.ActualCFJLZPhysicalStage
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

theorem weightedSix_trivial_children {ι:Type*}(S:Finset ι)(Y:ι→Packet)(W:ι→Plane→ℝ)
    (hS:S.Nonempty)(hW:∀i∈S,∀x,0 < W i x)(hm:∀i∈S,Measurable (W i)):
    weightedSix (∑i∈S,Y i:Packet) (fun x=>∑i∈S,W i x) ≤
      ENNReal.ofReal ((S.card:ℝ)^5)*∑i∈S,weightedSix (Y i) (W i):=by
  let N:=fun x=>∑i∈S,W i x
  have hN:∀x,0 < N x:=fun x=>Finset.sum_pos' (fun i hi=>(hW i hi x).le)
    ⟨hS.choose,hS.choose_spec,hW _ hS.choose_spec x⟩
  have hle(i:ι)(hi:i∈S)(x:Plane):W i x ≤ N x:=Finset.single_le_sum (fun j hj=>(hW j hj x).le) hi
  have Hx(x:Plane):‖(∑i∈S,Y i:Packet) x‖^6 ≤ (S.card:ℝ)^5*∑i∈S,‖Y i x‖^6:=by
    rw [SchwartzMap.sum_apply]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 6).trans
      (pow_sum_le_card_mul_sum_pow (fun i hi=>norm_nonneg (Y i x)) 5)
  have Hm:∀i∈S,Measurable (fun x=>sixthDensity (Y i) x*weightInv (W i) x):=
    fun i hi=>(sixthDensity_measurable (Y i).continuous.measurable).mul (weightInv_measurable (hm i hi))
  unfold weightedSix
  calc
    _ ≤ ∫⁻x,ENNReal.ofReal ((S.card:ℝ)^5)*∑i∈S,sixthDensity (Y i) x*weightInv (W i) x:=by
      apply lintegral_mono
      intro x
      have hh:=ENNReal.ofReal_le_ofReal (Hx x)
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_sum_of_nonneg (fun i hi=>pow_nonneg (norm_nonneg _) _)] at hh
      calc
        _ ≤ (ENNReal.ofReal ((S.card:ℝ)^5)*∑i∈S,sixthDensity (Y i) x)*weightInv N x:=
          mul_le_mul_left hh _
        _ = ENNReal.ofReal ((S.card:ℝ)^5)*∑i∈S,sixthDensity (Y i) x*weightInv N x:=by rw [mul_assoc,Finset.sum_mul]
        _ ≤ _:=by
          apply mul_le_mul_right
          apply Finset.sum_le_sum
          intro i hi
          apply mul_le_mul_right
          apply ENNReal.ofReal_le_ofReal
          exact one_div_le_one_div_of_le (sq_pos_of_pos (hW i hi x)) (pow_le_pow_left₀ (hW i hi x).le (hle i hi x) _)
    _ = _:=by rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ Hm),lintegral_finsetSum _ Hm]

theorem actual_CFJLZ_exceptional_stage {C κ M:ℝ}(hC:0 ≤ C)(hκ:0 < κ)(hM:0 ≤ M){N:ℕ}(hN:0 < N):
    ∃H₀ D:ℝ,1 < H₀ ∧ 1 ≤ D ∧ ∀(v A H cap L:ℝ)(hA:0 < A),
      H₀ ≤ H → A ≤ H → H^(-3:ℝ) ≤ cap →
      ∀{ι:Type*}(S:Finset ι)(Y:ι→Packet)(W:ι→Plane→ℝ),S.Nonempty →
      (S.card:ℝ) ≤ L → (∀i∈S,∀x,0 < W i x) → (∀i∈S,Measurable (W i)) →
      (∀i∈S,weightComparable (W i) C v A H N) → (∀x,∑i∈S,W i x ≤ M) →
      weightedSix (fun x=>massCutoff (fun z=>∑i∈S,W i z) v A H κ cap hA x*(∑i∈S,Y i:Packet) x)
        (fun x=>min (∑i∈S,W i x) cap) ≤
      ENNReal.ofReal (D^2*L^5)*∑i∈S,weightedSix (Y i) (W i):=by
  obtain ⟨H₀,D,hH₀,hD,h⟩:=actual_massCutoff_weight hC hκ hM hN
  refine ⟨H₀,D,hH₀,hD,?_⟩
  intro v A H cap L hA hH hAH hcap ι S Y W hS hL hw hm hcomp hmass
  let P:=fun x=>∑i∈S,W i x
  have hP:∀x,0 < P x:=fun x=>Finset.sum_pos' (fun i hi=>(hw i hi x).le)
    ⟨hS.choose,hS.choose_spec,hw _ hS.choose_spec x⟩
  have hPm:Measurable P:=Finset.measurable_fun_sum _ hm
  have hPc:weightComparable P C v A H N:=by simpa [P] using comparable_sum S W (fun i=>1) (fun i hi=>zero_le_one) hcomp
  have hCp:0 < cap:=(Real.rpow_pos_of_pos (zero_lt_one.trans (hH₀.trans_le hH)) _).trans_le hcap
  have hχ:=h P v A H cap hA hH hAH hcap hPm (fun x=>⟨(hP x).le,hmass x⟩) hPc
  calc
    _ ≤ ENNReal.ofReal (D^2)*weightedSix (∑i∈S,Y i:Packet) P:=
      weightedSix_cutoff_le _ _ _ _ (zero_le_one.trans hD) hP (fun x=>lt_min (hP x) hCp) hχ
        (∑i∈S,Y i:Packet).continuous.measurable hPm
    _ ≤ ENNReal.ofReal (D^2)*(ENNReal.ofReal ((S.card:ℝ)^5)*∑i∈S,weightedSix (Y i) (W i)):=
      mul_le_mul_right (weightedSix_trivial_children S Y W hS hw hm) _
    _ ≤ _:=by
      rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
      apply mul_le_mul_left
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hL _) (sq_nonneg _)

end
end R532.Decoupling
