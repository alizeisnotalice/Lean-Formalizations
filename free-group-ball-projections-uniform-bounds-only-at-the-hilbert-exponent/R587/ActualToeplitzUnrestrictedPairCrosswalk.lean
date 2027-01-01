module
public import R587.ActualToeplitzOriginalLocalizedReceivers
public import R587.ActualOrthogonalToeplitzIntegral
@[expose] public section
noncomputable section
namespace R587
open Set Filter MeasureTheory
open scoped ENNReal Topology ComplexInnerProductSpace
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
variable {ι:Type*}

theorem orthogonal_support_countable (X:ι→H)(hX:Summable fun g=>‖X g‖^2):
    (Function.support X).Countable:=by
  have H:=hX.countable_support
  convert H using 1
  ext g
  simp [Function.support]

theorem orthogonal_support_sum (X:ι→H)(hX:HasSum (fun g=>‖X g‖^2) 1):
    HasSum (fun g:Function.support X=>‖X g.val‖^2) 1:=by
  have h:=hX.summable.subtype (fun g=>g∈Function.support X)
  have he: (∑'g:Function.support X,‖X g.val‖^2)=∑'g:ι,‖X g‖^2:=by
    apply tsum_subtype_eq_of_support_subset (f:=fun g=>‖X g‖^2)
    intro g hg
    simpa [Function.support] using hg
  rw [hX.tsum_eq] at he
  exact he ▸ h.hasSum 

theorem orthogonal_support_tsum_smul (X:ι→H)(a:ι→ℂ):
    (∑'g:Function.support X,a g.val•X g.val)=∑'g:ι,a g•X g:=by
  apply tsum_subtype_eq_of_support_subset (f:=fun g=>a g•X g)
  intro g hg
  by_contra hn
  have hz:X g=0:=by simpa [Function.support] using hn
  apply hg
  simp [hz]

/-- No artificial countability hypothesis in the original weighted
selector pairing. The summable squared masses give a genuinely
countable nonzero support; no nonzero coefficient is discarded. -/
theorem paperLemma5_2_arbitrary_orthogonal_pair (X:ι→H)(hOrth:Pairwise fun i j=>⟪X i,X j⟫=0)
    (hX:HasSum (fun g=>‖X g‖^2) 1)(r a:ι→ℤ){k M:ℕ}(hk:0<k)(hM:0<M)
    {h η κ:ℝ}(hh:0<h)(hmax:h≤1/100)(hkh:1600≤(k:ℝ)*h)
    (hη:0≤η)(hη1:η≤1/1000)(hκ:0<κ)(hκ1:κ<1/2)
    (hBad:∑'g,(toeplitzBadSet k h η r a).indicator (fun g=>‖X g‖^2) g≤η):
    κ/(25*(2*Real.pi)^2)*h≤(orthogonalToeplitzPair X r a (paperTimeI h) (paperTimeJ M h κ) k).im:=by
  let J:=Function.support X
  letI:Countable J:=(orthogonal_support_countable X hX.summable).to_subtype
  let Y:J→H:=fun g=>X g.val
  let s:J→ℤ:=fun g=>r g.val
  let b:J→ℤ:=fun g=>a g.val
  have hO:Pairwise fun i j:J=>⟪Y i,Y j⟫=0:=fun i j hij=>hOrth (fun h=>hij (Subtype.ext h))
  have hY:HasSum (fun g=>‖Y g‖^2) 1:=orthogonal_support_sum X hX
  have hB:∑'g,(toeplitzBadSet k h η s b).indicator (fun g=>‖Y g‖^2) g≤η:=by
    have he: (∑' g : J, (toeplitzBadSet k h η s b).indicator (fun g=>‖Y g‖^2) g)=
        ∑'g,(toeplitzBadSet k h η r a).indicator (fun g=>‖X g‖^2) g:=by
      have hsub:Function.support (fun g=> (toeplitzBadSet k h η r a).indicator (fun g=>‖X g‖^2) g)⊆J:=by
        intro g hg
        by_contra hn
        have hz:X g=0:=by simpa [J,Function.support] using hn
        apply hg
        by_cases hx:g∈toeplitzBadSet k h η r a <;> simp [hx,hz]
      rw [←tsum_subtype_eq_of_support_subset hsub]
      apply tsum_congr
      intro g
      rfl
    rwa [he]
  have H:=actual_orthogonal_toeplitz_lemma5_1_pair Y hO hY s b hk hM hh hmax hkh hη hη1 hκ hκ1 hB
  have hEntry (S:Set ℝ)(b':ℤ):orthogonalToeplitzEntry Y s S b'=orthogonalToeplitzEntry X r S b':=
    orthogonal_support_tsum_smul X (fun g=>toeplitzScalarCoeff S (b'-r g))
  have hSel (S:Set ℝ)(b':ℤ):orthogonalToeplitzSelected Y s b S b'=orthogonalToeplitzSelected X r a S b':=
    orthogonal_support_tsum_smul X (fun g=>if r g+a g≤b' then toeplitzScalarCoeff S (b'-r g) else 0)
  unfold orthogonalToeplitzPair at H ⊢
  simpa only [hEntry,hSel] using H

theorem orthogonalCircleField_real_angle (X:ι→H)(r:ι→ℤ)(t:ℝ):
    orthogonalCircleField X r (Circle.exp t)=∑'g,toeplitzPhase ((r g:ℝ)*t)•X g:=by
  unfold orthogonalCircleField
  apply tsum_congr
  intro g
  rw [circleMode_exp_phase]

/-- Actual physical entry integral is exactly the same orthogonal
coefficient sum used in the selector pairing, on the full original
(non-countability-restricted) expansion. -/
theorem orthogonalCircleField_original_entry (X:ι→H)(hOrth:Pairwise fun i j=>⟪X i,X j⟫=0)
    (hX:HasSum (fun g=>‖X g‖^2) 1)(r:ι→ℤ)(I:Set ℝ)(hI:volume I<⊤)(b:ℤ):
    orthogonalToeplitzEntry X r I b=
      (2*Real.pi)⁻¹•∫ t in I,toeplitzPhase (-(b:ℝ)*t)•orthogonalCircleField X r (Circle.exp t):=by
  let J:=Function.support X
  letI:Countable J:=(orthogonal_support_countable X hX.summable).to_subtype
  let Y:J→H:=fun g=>X g.val
  let s:J→ℤ:=fun g=>r g.val
  have hO:Pairwise fun i j:J=>⟪Y i,Y j⟫=0:=fun i j hij=>hOrth (fun h=>hij (Subtype.ext h))
  have hY:HasSum (fun g=>‖Y g‖^2) 1:=orthogonal_support_sum X hX
  have hZ:∀t:ℝ,HasSum (fun g=>toeplitzPhase ((s g:ℝ)*t)•Y g) (orthogonalCircleField X r (Circle.exp t)):=by
    intro t
    have H:=orthogonal_scaled_summable Y hO hY.summable (fun g=>toeplitzPhase ((s g:ℝ)*t)) 1 zero_le_one
      (fun g=>(toeplitzPhase_norm _).le)
    have he:(∑'g:J,toeplitzPhase ((s g:ℝ)*t)•Y g)=orthogonalCircleField X r (Circle.exp t):=by
      rw [orthogonalCircleField_real_angle]
      exact orthogonal_support_tsum_smul X (fun g=>toeplitzPhase ((r g:ℝ)*t))
    exact he ▸ H.hasSum
  have H:=orthogonalToeplitzEntry_integral Y hO hY s _ hZ I hI b
  have he:orthogonalToeplitzEntry Y s I b=orthogonalToeplitzEntry X r I b:=orthogonal_support_tsum_smul X (fun g=>toeplitzScalarCoeff I (b-r g))
  have ht:=H.tsum_eq
  change orthogonalToeplitzEntry Y s I b=∫t in I,(toeplitzPhase (-(b:ℝ)*t)/(2*Real.pi:ℝ))•orthogonalCircleField X r (Circle.exp t) at ht
  rw [he] at ht
  rw [ht]
  rw [←integral_smul]
  apply integral_congr_ae
  filter_upwards with t
  rw [←smul_assoc,Complex.real_smul,Complex.ofReal_inv]
  congr 1
  ring

end R587
