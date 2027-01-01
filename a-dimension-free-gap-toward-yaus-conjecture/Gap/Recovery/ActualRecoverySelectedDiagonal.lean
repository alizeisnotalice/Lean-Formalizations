module
public import Gap.Recovery.ActualRecoveryRetainedSelection

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Limit
open scoped ENNReal ContDiff NNReal Topology

set_option maxHeartbeats 3500000 in
/-- Positive activated mass on the same actual signed common diagonal.
The physical weights and times are fixed before the diagonal. Returned
obstacle fields belong to all finite coefficient orders and may be used
for the subsequent phase proof. -/
theorem selected_recovery_diagonal
    (I : ℕ→Input) {B : ℝ} (r : CommonTestResponses I B)
    (p : ∀ k,RoundDensityBounds (I k).ρ) {L : NNReal} (hL : LipschitzWith L dyadicAmplitudeCutoff)
    {j : ℕ} (hj : 12287≤j) (hJ : baseMaskErrorConstant L / j < 1/98304)
    (c T : ℕ→ℝ) (hc : ∀ j,0<c j) (hT : ∀ J,0<T J)
    (hTL : Tendsto T atTop (𝓝 0))
    (hTU : ∀ J,2*T J≤commonOrderUpperTime (fun j=>(coefficientOrderParameters L j).ε) J) :
    ∃ Nmin : ℕ→ℕ,∃ K>0,∃ σ : ℕ→ℕ,∃ hσ : StrictMono σ,∃ sign : ℕ→ℝ,
      ∃ hsign : ∀ J,sign J^2=1,∃ α : ℕ→ℝ,
      let r' := signedCommonResponses (restrictCommonResponses r hσ) sign hsign
      let p' := fun k=>p (σ k)
      ∀ᶠ J in atTop,
        0<α J ∧ α J≤1 ∧ α J/T J≤1/(J+1:ℝ) ∧ j≤J ∧ T J≤1/4 ∧
        (graphClipNorm (p' J) (I (σ J)).pair (r'.s J)
          (smoothGraphMap (I (σ J)).dim ⟨r'.a J,(r'.smooth J).2.1⟩))^2≤4 ∧
        ∃ P : RecoveryRetainedSelection (I∘σ) r' p' L (Nmin∘σ) j J J K (T J) (α J) c hc,
          ENNReal.ofReal (Real.log 2/96)*(1/64:ℝ≥0∞)≤P.list.mass ∧
          P.list.mass≤12*((3:ℝ≥0∞)*ENNReal.ofReal (8*Real.log 8+Real.log ((2^52:ℝ)*8)/48)) := by
  obtain ⟨Nmin,hTop⟩ := common_selected_upper_index I r
  obtain ⟨K,hK,σ,hσ,sign,hsign,α,R₀,hSel,hBand⟩ := selected_common_retained_diagonal I r p hL hj hJ T hT Nmin
  let r' := signedCommonResponses (restrictCommonResponses r hσ) sign hsign
  let p' := fun k=>p (σ k)
  let w := c j*(1/4:ℝ)^4
  have hw : 0<w := mul_pos (hc j) (by norm_num)
  have hsignAbs (J : ℕ) : |sign J|=1 := by
    rcases sq_eq_one_iff.mp (hsign J) with h|h <;> rw [h] <;> norm_num
  have hTop' (J : ℕ) : ∀ᵐ x ∂weighted (I (σ J)).ρ,|r'.a J x|<amplitudeLevel (Nmin (σ J)) := by
    filter_upwards [hTop (σ J)] with x hx
    change |sign J*r.a (σ J) x|<_
    rw [abs_mul,hsignAbs J,one_mul]
    exact hx
  have hSmallL : Tendsto (fun J : ℕ=>(6/w)*(1/(J+1:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (6/w)
  refine ⟨Nmin,K,hK,σ,hσ,sign,hsign,α,?_⟩
  filter_upwards [eventually_ge_atTop j,eventually_ge_atTop 7,
      hTL.eventually_lt_const (show (0:ℝ)<1/4 by norm_num),
      hSmallL.eventually_lt_const (show (0:ℝ)<1/64 by norm_num)] with J hjJ h7 hTs hSmall
  obtain ⟨hα,hα₁,hαT,hForm,hBase,hOrd⟩ := hSel J
  obtain ⟨hLow,hMass⟩ := hBand J h7
  have hj₂ : 2≤j := by omega
  have hOrd' (k : ℕ) (hk : k∈Finset.Icc 2 J) :
      HasCoefficientOrder (I∘σ) r' p' (Nmin∘σ) L k J :=
    hOrd k (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega,(Finset.mem_Icc.mp hk).2⟩)
  have hαSmall : 6*α J/(T J*w)≤1/64 := by
    have hEq : 6*α J/(T J*w)=(6/w)*(α J/T J) := by
      field_simp [(hT J).ne',hw.ne']
      <;> ring
    rw [hEq]
    exact (mul_le_mul_of_nonneg_left hαT (div_nonneg (by norm_num) hw.le)).trans hSmall.le
  obtain ⟨P⟩ := choose_recovery_retained_selection (I∘σ) r' p' (Nmin∘σ) L hj₂ hjJ
    hK (hT J) hTs.le hα.le hBase hOrd' (hTop' J) (R₀ J) hLow hMass c hc (hTU J)
  exact ⟨hα,hα₁,hαT,hjJ,hTs.le,hForm,P,P.list_bounds hαSmall⟩

end YauGap.Recovery
