module
public import R587.PublicPaperVocabulary
public import R587.ActualOrthogonalHilbertSum
@[expose] public section
noncomputable section
namespace R587
open scoped ComplexInnerProductSpace ENNReal
open Set MeasureTheory
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
variable {ι:Type*}[Countable ι]
set_option maxHeartbeats 1000000

-- R587.orthogonalToeplitzEntry is defined in the literal public mathematical vocabulary.

-- R587.orthogonalToeplitzSelected is defined in the literal public mathematical vocabulary.

-- R587.orthogonalToeplitzPair is defined in the literal public mathematical vocabulary.

theorem orthogonalToeplitzEntry_pair (X:ι→H)(hOrth:Pairwise fun i j=>⟪X i,X j⟫=0)
    (hX:Summable fun g=>‖X g‖^2)(r a:ι→ℤ)(I J:Set ℝ)(hI:volume I<⊤)(hJ:volume J<⊤)(b:ℤ):
    HasSum (fun g=>(‖X g‖^2:ℝ)*(if r g+a g≤b then
      toeplitzScalarCoeff I (b-r g)*star (toeplitzScalarCoeff J (b-r g)) else (0:ℂ)))
      ⟪orthogonalToeplitzEntry X r J b,orthogonalToeplitzSelected X r a I b⟫:=by
  let f:=fun g=>toeplitzScalarCoeff J (b-r g)
  let e:=fun g=>if r g+a g≤b then toeplitzScalarCoeff I (b-r g) else 0
  have hb:∀S:Set ℝ,0≤volume.real S/(2*Real.pi):=fun S=>by positivity
  have hf:=orthogonal_scaled_summable X hOrth hX f _ (hb J) (fun g=>toeplitzScalarCoeff_norm_bound J _ hJ)
  have he:=orthogonal_scaled_summable X hOrth hX e _ (hb I) (fun g=>by
    unfold e;split_ifs <;> simp [toeplitzScalarCoeff_norm_bound I _ hI,hb I])
  have H:=orthogonal_scaled_inner_tsum X hOrth f e hf he
  apply H.congr_fun
  intro g
  unfold f e
  split_ifs <;> simp <;> ring

theorem orthogonalToeplitzPair_eq (X:ι→H)(hOrth:Pairwise fun i j=>⟪X i,X j⟫=0)
    (hX:Summable fun g=>‖X g‖^2)(r a:ι→ℤ)(I J:Set ℝ)(hI:volume I<⊤)(hJ:volume J<⊤){k:ℕ}(hk:0<k):
    (orthogonalToeplitzPair X r a I J k).im=
      toeplitzScalarWeightedPair k r a (fun g=>‖X g‖^2) I J:=by
  classical
  let f:=fun (ij:Fin k×Fin k) g=>(‖X g‖^2:ℝ)*(if r g+a g≤(ij.1:ℤ)-(ij.2:ℤ) then
      toeplitzScalarCoeff I ((ij.1:ℤ)-(ij.2:ℤ)-r g)*star (toeplitzScalarCoeff J ((ij.1:ℤ)-(ij.2:ℤ)-r g)) else (0:ℂ))
  have hSum:∀ij:Fin k×Fin k, HasSum (f ij) ⟪orthogonalToeplitzEntry X r J ((ij.1:ℤ)-(ij.2:ℤ)),
      orthogonalToeplitzSelected X r a I ((ij.1:ℤ)-(ij.2:ℤ))⟫:=
    fun ij=>orthogonalToeplitzEntry_pair X hOrth hX r a I J hI hJ _
  have H:HasSum (fun g=>∑ij:Fin k×Fin k,f ij g)
      (∑ij:Fin k×Fin k,⟪orthogonalToeplitzEntry X r J ((ij.1:ℤ)-(ij.2:ℤ)),
      orthogonalToeplitzSelected X r a I ((ij.1:ℤ)-(ij.2:ℤ))⟫):=hasSum_sum (fun ij _=>hSum ij)
  have HE:=H.div_const (k:ℂ)
  have hE:∀g,(∑ij:Fin k×Fin k,f ij g)/(k:ℂ)=(‖X g‖^2:ℝ)*toeplitzScalarEntryPair k (r g) (a g) I J:=by
    intro g
    unfold f toeplitzScalarEntryPair
    rw [←Finset.mul_sum]
    ring
  have HH:=HE.congr_fun (fun g=>(hE g).symm)
  change HasSum _ (orthogonalToeplitzPair X r a I J k) at HH
  rw [←HH.tsum_eq,←Complex.imCLM_apply,Complex.imCLM.map_tsum HH.summable]
  unfold toeplitzScalarWeightedPair
  apply tsum_congr
  intro g
  rw [Complex.imCLM_apply,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]

theorem actual_orthogonal_toeplitz_lemma5_1_pair (X:ι→H)(hOrth:Pairwise fun i j=>⟪X i,X j⟫=0)
    (hX:HasSum (fun g=>‖X g‖^2) 1)(r a:ι→ℤ){k M:ℕ}(hk:0<k)(hM:0<M)
    {h η κ:ℝ}(hh:0<h)(hmax:h≤1/100)(hkh:1600≤(k:ℝ)*h)
    (hη:0≤η)(hη1:η≤1/1000)(hκ:0<κ)(hκ1:κ<1/2)
    (hBad:∑'g,(toeplitzBadSet k h η r a).indicator (fun g=>‖X g‖^2) g≤η):
    κ/(25*(2*Real.pi)^2)*h≤(orthogonalToeplitzPair X r a (paperTimeI h) (paperTimeJ M h κ) k).im:=by
  have hI:volume (paperTimeI h)<⊤:=by unfold paperTimeI;rw [Real.volume_Icc];exact ENNReal.ofReal_lt_top
  have hJ:volume (paperTimeJ M h κ)<⊤:=(measure_mono (paperTimeJ_subset hM hh hκ1.le)).trans_lt (by rw [Real.volume_Icc];exact ENNReal.ofReal_lt_top)
  rw [orthogonalToeplitzPair_eq X hOrth hX.summable r a _ _ hI hJ hk]
  exact actual_toeplitz_coefficient_pairing hk hM r a _ (fun _=>sq_nonneg _) hX.summable hX.tsum_eq hh hmax hkh hη hη1 hκ hκ1 hBad

end R587
