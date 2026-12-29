module
public import R532.ActualCFJLZLemma27
public import Mathlib.Analysis.Fourier.AddCircle

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform Filter
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000

/-- Fourier coefficients for the original expansion in e^{-iπjs/2}
on the length-four interval [-2,2]. -/
def originalFourierCoeff (f:ℝ→ℂ)(j:ℤ):ℂ:=
    AddCircle.fourierCoeffOn (show (-2:ℝ)<2 by norm_num) f (-j)

theorem originalFourierCoeff_budget (f:ℝ→ℂ)(hf:MemLp f 2 (volume.restrict (Ioc (-2:ℝ) 2)))
    (J:Finset ℤ):∑j∈J,‖originalFourierCoeff f j‖^2≤(1/4)*(∫x in (-2:ℝ)..2,‖f x‖^2):=by
  let c:=fun j:ℤ=>‖AddCircle.fourierCoeffOn (show (-2:ℝ)<2 by norm_num) f j‖^2
  have hs:=AddCircle.hasSum_sq_fourierCoeffOn (by norm_num : (-2:ℝ)<2) hf
  have hs':HasSum c ((1/4)*(∫x in (-2:ℝ)..2,‖f x‖^2)):=by simpa [c,show (2:ℝ)+2=4 by norm_num] using hs
  have ht:∑j∈J.image (fun j:ℤ=>-j),c j≤(1/4)*(∫x in (-2:ℝ)..2,‖f x‖^2):=
    (hs'.summable.sum_le_tsum _ (fun i hi=>sq_nonneg _)).trans_eq hs'.tsum_eq
  rw [Finset.sum_image] at ht
  · exact ht
  · intro i hi j hj h; exact neg_injective h

theorem originalFourierCoeff_integral (f:ℝ→ℂ)(j:ℤ):
    originalFourierCoeff f j=(1/4:ℝ) • ∫s in (-2:ℝ)..2,
      Complex.exp ((↑(Real.pi*(j:ℝ)*s/2):ℂ)*Complex.I)*f s:=by
  rw [originalFourierCoeff,AddCircle.fourierCoeffOn_eq_integral]
  congr 1
  · norm_num
  · apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [show -(-j)=j by omega,AddCircle.fourier_coe_apply]
    congr 1
    congr 1
    push_cast
    ring

/-- Exact grouping budget for half-open intervals [lW,(l+1)W);
same-frequency groups have no repeated Fourier coefficient. -/
theorem actual_CFJLZ_group_parseval_budget {H W:ℝ}(hH:0<H)(hW:0<W)
    (f:ℤ→ℝ→ℂ)(F:Finset ℤ)(S:Finset TubeIndex)(J:TubeIndex→Finset ℤ)
    (hfreq:∀i∈S,i.1∈F)
    (hf:∀m∈F,MemLp (f m) 2 (volume.restrict (Ioc (-2:ℝ) 2)))
    (hgroup:∀i∈S,∀j∈J i,(i.2:ℝ)*W≤tubeTranslation H j ∧ tubeTranslation H j<((i.2:ℝ)+1)*W):
    ∑i∈S,groupedPacketMass H (J i) (originalFourierCoeff (f i.1))≤
      H⁻¹*(1/4)*(∑m∈F,∫x in (-2:ℝ)..2,‖f m x‖^2):=by
  have hrow(m:ℤ)(hm:m∈F):
      ∑i∈S.filter (fun i=>i.1=m),∑j∈J i,‖originalFourierCoeff (f i.1) j‖^2≤
        (1/4)*(∫x in (-2:ℝ)..2,‖f m x‖^2):=by
    let Q:=S.filter (fun i=>i.1=m)
    have hdisj:(↑Q:Set TubeIndex).PairwiseDisjoint J:=by
      intro i hi k hk hik
      apply Finset.disjoint_left.mpr
      intro j hj hj'
      have hi':=Finset.mem_filter.mp hi
      have hk':=Finset.mem_filter.mp hk
      have heq:i.1=k.1:=hi'.2.trans hk'.2.symm
      have hneq:i.2≠k.2:=fun h=>hik (Prod.ext heq h)
      obtain ⟨h₁,h₂⟩:=hgroup i hi'.1 j hj
      obtain ⟨h₃,h₄⟩:=hgroup k hk'.1 j hj'
      rcases lt_or_gt_of_ne hneq with h|h
      · have hh:(i.2:ℝ)+1 ≤ k.2:=by exact_mod_cast (show i.2+1 ≤ k.2 by omega)
        nlinarith [mul_le_mul_of_nonneg_right hh hW.le]
      · have hh:(k.2:ℝ)+1 ≤ i.2:=by exact_mod_cast (show k.2+1 ≤ i.2 by omega)
        nlinarith [mul_le_mul_of_nonneg_right hh hW.le]
    calc
      _ = ∑i∈Q,∑j∈J i,‖originalFourierCoeff (f m) j‖^2:=by
        apply Finset.sum_congr rfl
        intro i hi; rw [(Finset.mem_filter.mp hi).2]
      _ = ∑j∈Q.biUnion J,‖originalFourierCoeff (f m) j‖^2:= (Finset.sum_biUnion hdisj).symm
      _ ≤ _:=originalFourierCoeff_budget (f m) (hf m hm) _
  unfold groupedPacketMass
  rw [←Finset.mul_sum]
  have hh:=Finset.sum_fiberwise_of_maps_to hfreq (fun i:TubeIndex=>∑j∈J i,‖originalFourierCoeff (f i.1) j‖^2)
  rw [←hh]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hH.le)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum hrow

end
end R532.Decoupling
