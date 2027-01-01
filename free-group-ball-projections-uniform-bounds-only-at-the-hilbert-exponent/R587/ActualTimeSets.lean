module
public import R587.PublicPaperVocabulary
public import R587.ActualToeplitzIntegration
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set
open scoped ENNReal BigOperators

-- R587.paperTimeDelta is defined in the literal public mathematical vocabulary.

-- R587.paperTimeCenter is defined in the literal public mathematical vocabulary.

-- R587.paperTimeI is defined in the literal public mathematical vocabulary.

-- R587.paperTimeJPiece is defined in the literal public mathematical vocabulary.

-- R587.paperTimeJ is defined in the literal public mathematical vocabulary.

theorem paperTimeDelta_pos {M:ℕ}(hM:0<M){h:ℝ}(hh:0<h):0<paperTimeDelta M h:=
  div_pos hh (by exact_mod_cast hM)

theorem paperTimeDelta_mul {M:ℕ}(hM:0<M)(h:ℝ):(M:ℝ)*paperTimeDelta M h=h:=by
  unfold paperTimeDelta
  field_simp [show (M:ℝ)≠0 by exact_mod_cast hM.ne']

theorem paperTimeJPiece_pairwise {M:ℕ}(hM:0<M){h κ:ℝ}(hh:0<h)(hκ:κ<1/2):
    Pairwise (fun i j:Fin M=>Disjoint (paperTimeJPiece M h κ i) (paperTimeJPiece M h κ j)):=by
  intro i j hij
  rw [Set.disjoint_left]
  intro t ht hs
  have hδ:=paperTimeDelta_pos hM hh
  change _ ≤ t ∧ t ≤ _ at ht hs
  dsimp [paperTimeCenter] at ht hs
  have hne:i.val≠j.val:=fun e=>hij (Fin.ext e)
  have hlt:i.val < j.val ∨ j.val < i.val:=lt_or_gt_of_ne hne
  rcases hlt with hij'|hji'
  · have hdiff:((i.val:ℝ)+1) ≤ (j.val:ℝ):=by exact_mod_cast hij'
    nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hdiff),mul_pos hδ (show 0<1-2*κ by linarith)]
  · have hdiff:((j.val:ℝ)+1) ≤ (i.val:ℝ):=by exact_mod_cast hji'
    nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hdiff),mul_pos hδ (show 0<1-2*κ by linarith)]

theorem paperTimeJ_measurable (M:ℕ)(h κ:ℝ):MeasurableSet (paperTimeJ M h κ):=
  MeasurableSet.iUnion (fun _=>measurableSet_Icc)

theorem paperTimeJ_subset {M:ℕ}(hM:0<M){h κ:ℝ}(hh:0<h)(hκ:κ≤1/2):
    paperTimeJ M h κ⊆Icc (3*h) (4*h):=by
  intro t ht
  obtain ⟨j,hj⟩:=mem_iUnion.mp ht
  change _ ≤ t ∧ t≤_ at hj
  dsimp [paperTimeCenter] at hj
  have hδ:=paperTimeDelta_pos hM hh
  have hMδ:=paperTimeDelta_mul hM h
  have hj₀:(0:ℝ) ≤ (j.val:ℝ):=by positivity
  have hjM:(j.val:ℝ)+1≤M:=by exact_mod_cast j.isLt
  exact ⟨by nlinarith [mul_nonneg hj₀ hδ.le,mul_nonneg (show 0≤1/2-κ by linarith) hδ.le],
     by nlinarith [mul_nonneg (sub_nonneg.mpr hjM) hδ.le,mul_nonneg (show 0≤1/2-κ by linarith) hδ.le]⟩

theorem paperTimeJ_real {M:ℕ}(hM:0<M){h κ:ℝ}(hh:0<h)(hκ₀:0≤κ)(hκ:κ<1/2):
    volume.real (paperTimeJ M h κ)=2*κ*h:=by
  classical
  unfold paperTimeJ
  rw [show (⋃ j:Fin M,paperTimeJPiece M h κ j)=(⋃ j∈(Finset.univ:Finset (Fin M)),paperTimeJPiece M h κ j) by simp]
  rw [measureReal_biUnion_finset (fun i hi j hj hij=>paperTimeJPiece_pairwise hM hh hκ hij)
      (fun j _=>measurableSet_Icc) (fun j _=>by unfold paperTimeJPiece;rw [Real.volume_Icc];exact ENNReal.ofReal_ne_top)]
  have hδ:=paperTimeDelta_pos hM hh
  have hMδ:=paperTimeDelta_mul hM h
  have hEach:∀j:Fin M,volume.real (paperTimeJPiece M h κ j)=2*κ*paperTimeDelta M h:=by
    intro j
    rw [paperTimeJPiece,Real.volume_real_Icc_of_le (by nlinarith [mul_nonneg hκ₀ hδ.le])]
    ring
  simp only [hEach,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  nlinarith [congrArg (fun x:ℝ=>2*κ*x) hMδ]

/-- The exact time-set lower integral, with a fixed positive constant
proportional to the original J proportion. This is the scalar
coefficient part of Lemma 5.1, not yet its operator compression. -/
theorem toeplitz_literal_time_pairing {ι:Type*}[Countable ι]{k M:ℕ}(hk:0<k)(hM:0<M)
    (r a:ι→ℤ)(w:ι→ℝ)(hw:∀i,0≤w i)(hws:Summable w)(hsum:∑' i,w i=1)
    {h η κ:ℝ}(hh:0<h)(hmax:h≤1/100)(hkh:1600≤(k:ℝ)*h)
    (hη:0≤η)(hη':η≤1/1000)(hκ₀:0<κ)(hκ:κ<1/2)
    (hbad:∑' i,(toeplitzBadSet k h η r a).indicator w i≤η):
    (κ/(25*(2*Real.pi)^2))*h≤toeplitzPairingIntegral k r a w (paperTimeI h) (paperTimeJ M h κ):=by
  have hsub:=paperTimeJ_subset hM hh hκ.le
  have hIf:volume (paperTimeI h)<⊤:=by unfold paperTimeI; rw [Real.volume_Icc];exact ENNReal.ofReal_lt_top
  have hJf:volume (paperTimeJ M h κ)<⊤:=(measure_mono hsub).trans_lt (by rw [Real.volume_Icc];exact ENNReal.ofReal_lt_top)
  have hsep:∀s∈paperTimeI h,∀t∈paperTimeJ M h κ,h≤t-s ∧ t-s≤5*h:=by
    intro s hs t ht
    obtain ⟨ht₁,ht₂⟩:=hsub ht
    obtain ⟨hs₁,hs₂⟩:=hs
    constructor <;> linarith
  have H:=toeplitzPairingIntegral_lower hk r a w hw hws hsum hh hmax hkh hη hη' hbad
    (paperTimeI h) (paperTimeJ M h κ) measurableSet_Icc (paperTimeJ_measurable ..) hIf hJf hsep
  rw [paperTimeI,Real.volume_real_Icc_of_le hh.le,sub_zero,paperTimeJ_real hM hh hκ₀.le hκ] at H
  change (κ/(25*(2*Real.pi)^2))*h≤toeplitzPairingIntegral k r a w (Icc 0 h) (paperTimeJ M h κ)
  calc
    _=h*(2*κ*h)/(50*h*(2*Real.pi)^2):=by field_simp [hh.ne',Real.pi_ne_zero];ring
    _≤_:=H

end R587
