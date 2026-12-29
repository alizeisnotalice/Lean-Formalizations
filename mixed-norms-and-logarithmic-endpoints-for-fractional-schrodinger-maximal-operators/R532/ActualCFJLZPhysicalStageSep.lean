module
public import R532.ActualCFJLZCyclePhaseBounds

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

theorem normalizedCenter_spacing_general {a A X ν ν' L sep0:ℝ}(hA:0 < A)(hX:0 ≤ X)(hL:0 < L)
    (hs:sep0/(A*L) ≤ |ν-ν'|):
    (sep0/phaseHorizontalNormalizer X)/L ≤ |normalizedCenter a A X ν-normalizedCenter a A X ν'|:=by
  let R:=phaseHorizontalNormalizer X
  have hR:0 < R:=phaseHorizontalNormalizer_pos hX
  unfold normalizedCenter
  change (sep0/R)/L ≤ |A*(ν-a)/R-A*(ν'-a)/R|
  rw [show A*(ν-a)/R-A*(ν'-a)/R=(A/R)*(ν-ν') by ring,abs_mul,abs_of_nonneg (by positivity)]
  calc
    _ = (A/R)*(sep0/(A*L)):=by field_simp [hA.ne',hR.ne',hL.ne']
    _ ≤ _:=mul_le_mul_of_nonneg_left hs (by positivity)

/-- Interior recursion with the full original phase geometry, actual
smooth nonnegative compact-frequency kernel, actual N=sum weights and
χ=convolution of the low-N set. No separate parabola cap hypothesis or
cutoff inequality is assumed. -/
theorem actual_CFJLZ_physical_stage_sep {ρ C κ X Y M₂ M₃ c M sep0:ℝ}
    (hρ:0 < ρ)(hC:0 ≤ C)(hκ:0 < κ)(hX:0 ≤ X)(hY:0 ≤ Y)
    (hM₂:0 ≤ M₂)(hM₃:0 ≤ M₃)(hc:0 < c)(hM:0 ≤ M)(hsep0:0 < sep0){N:ℕ}(hN:0 < N):
    ∃H₀:ℝ,1 < H₀ ∧ ∃K:ℝ≥0∞,K<∞ ∧
      ∀n (A H L cap:ℝ)(hA:0 < A),
      L=(2:ℝ)^n → X+2 ≤ L → L^2 ≤ A → A*L^2 ≤ H → H₀ ≤ H → H^(-3:ℝ) ≤ cap →
      ∀(φ:ℝ→ℝ)(a:ℝ),ContDiffOn ℝ 3 φ phaseDomain → a∈phaseDomain →
      c ≤ |iteratedDeriv 2 φ a| →
      (∀x∈phaseDomain,|iteratedDeriv 2 φ x| ≤ M₂ ∧ |iteratedDeriv 3 φ x| ≤ M₃) →
      ∀{ι:Type*}(S:Finset ι)(ν:ι→ℝ)(Ychild:ι→Packet)(W:ι→Plane→ℝ),
      S.Nonempty → (∀i∈S,∀z,0 < W i z) → (∀i∈S,Measurable (W i)) →
      (∀i∈S,weightComparable (W i) C (deriv φ a) A H N) →
      (∀x,∑i∈S,W i x ≤ M) →
      (∀i∈S,|ν i-a| ≤ 2/A ∧ |ν i| ≤ 2) →
      (∀i∈S,∀j∈S,i ≠ j → sep0/(A*L) ≤ |ν i-ν j|) →
      (∀i∈S,ForwardSupport (Ychild i) (phaseBox φ (ν i) (A*L) X Y)) →
      weightedSix
        (fun x=>massCutoff (fun z=>∑i∈S,W i z) (deriv φ a) A H κ cap hA x*(∑i∈S,Ychild i:Packet) x)
        (fun x=>min (∑i∈S,W i x) cap)
      ≤ K*ENNReal.ofReal (L^ρ)*∑i∈S,weightedSix (Ychild i) (W i):=by
  obtain ⟨H₀,D,hH₀,hD,hcut⟩:=actual_massCutoff_weight hC hκ hM hN
  have hR:=normalized_width_nonneg hX
  have hQ:=normalized_thickness_nonneg hX hY hM₂ hM₃ hc
  have hsep:0 < sep0/phaseHorizontalNormalizer X:=by exact div_pos hsep0 (phaseHorizontalNormalizer_pos hX)
  obtain ⟨K,hK,hstage⟩:=actual_CFJLZ_weighted_stage hR hQ hsep hρ hC (zero_le_one.trans hD) N positiveKernel positiveKernel_zero_ne
  refine ⟨H₀,hH₀,K,hK,?_⟩
  intro n A H L cap hA hscale hLarge hAL hAH hH hcap φ a hf ha hcurv hφ ι S ν Ychild W hS hw hWm hWcomp hm hν hspace hYchild
  have hL:1 ≤ L:=by linarith
  have hLp:0 < L:=zero_lt_one.trans_le hL
  have hHp:0 < H:=zero_lt_one.trans (hH₀.trans_le hH)
  have hAH':A ≤ H:=(le_mul_of_one_le_right hA.le (one_le_pow₀ hL)).trans hAH
  have hcap':0 < cap:=(Real.rpow_pos_of_pos hHp _).trans_le hcap
  have hcn:iteratedDeriv 2 φ a ≠ 0:=abs_pos.mp (hc.trans_le hcurv)
  let P:=fun z=>∑i∈S,W i z
  have hP:∀x,0 < P x:=fun x=>Finset.sum_pos' (fun i hi=>(hw i hi x).le)
    ⟨hS.choose,hS.choose_spec,hw _ hS.choose_spec x⟩
  have hPm:Measurable P:=Finset.measurable_fun_sum _ hWm
  have hPcomp:weightComparable P C (deriv φ a) A H N:=by
    have hh:=comparable_sum S W (fun i=>1) (fun i hi=>zero_le_one) hWcomp
    simpa [P] using hh
  have hχ:=hcut P (deriv φ a) A H cap hA hH hAH' hcap hPm (fun x=>⟨(hP x).le,hm x⟩) hPcomp
  apply hstage n (deriv φ a) A H L hA hHp hLp hscale hAH
    (phaseFrequencyMap φ a A X hA hX hcn) (phaseFrequencyCenter φ a) S (normalizedCenter a A X ∘ ν)
    Ychild W (fun x=>min (P x) cap) (massCutoff P (deriv φ a) A H κ cap hA) hS hw hWm hWcomp hPcomp
    (fun x=>lt_min (hP x) hcap') hχ
  · intro i hi j hj hij
    exact normalizedCenter_spacing_general hA hX hLp (hspace i hi j hj hij)
  · intro u i hi ξ hξ
    have hh:=physical_child_normalized_support hf ha hA hL hAL hLarge hX hY hM₂ hM₃ hc hcurv hcn
      (fun x hx=>(hφ x hx).1) (fun x hx=>(hφ x hx).2) (hν i hi).1 (hν i hi).2 (hYchild i hi) u hξ
    rcases hh with ⟨h₁,h₂,h₃⟩
    refine ⟨h₁,?_,?_⟩
    · unfold gridWidth
      rw [div_pow,one_pow,mul_one_div,←hscale]
      exact h₂
    · unfold gridWidth
      rw [mul_one_div,←hscale]
      exact h₃

end
end R532.Decoupling
