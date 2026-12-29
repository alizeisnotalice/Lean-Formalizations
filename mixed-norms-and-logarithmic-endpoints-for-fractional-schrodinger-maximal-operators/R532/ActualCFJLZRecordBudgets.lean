module
public import R532.ActualCFJLZFiniteChoiceMeas

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal

/-- Each original group lies at a single actual level, hence has at
most H members, independent of the number of ancestor labels. -/
theorem BetaFrequencyTree.group_card_le (T:BetaFrequencyTree)(G:Finset FrequencyNode)
    (r:ℕ)(hG:∀I∈G,T.validNode I ∧ I.1=r):G.card ≤ T.Hnat :=by
  apply (Finset.card_le_card_of_injOn Prod.snd (t:=Finset.range (T.nodeCount r)) ?_ ?_).trans
    (by simpa using T.nodeCount_le r)
  · intro I hI
    have h:=(hG I hI)
    exact Finset.mem_range.mpr (by rw [←h.2];exact h.1.2)
  · intro I hI J hJ hEq
    exact Prod.ext ((hG I hI).2.trans (hG J hJ).2.symm) hEq

theorem BetaFrequencyTree.deleteGroup_perScale_budget (T:BetaFrequencyTree){K θ η γ:ℝ}
    (hK:2 ≤ K)(hHK:T.H ≤ K)(hθ:0 ≤ θ)(hη:0<η)(hγ:η<γ)
    (G:Finset FrequencyNode)(r₀:ℕ)(hG:∀I∈G,T.validNode I ∧ I.1=r₀)(r:ℕ):
    let hK0:0<K:=by linarith
    let s:=1/T.scale r
    let n:=heavyCount (fun j=>(T.nodeDecode j).1=r) (T.deleteGroup (θ:=θ) (η:=η) hK0 G).1
    (n:ℝ) ≤ (1+Real.log T.H)*K^η ∧
      (n:ℝ)*s^γ  ≤  (1+Real.log T.H)*K^(-θ*γ/η) :=by
  dsimp
  let hK0:0<K:=by linarith
  let s:=1/T.scale r
  let n:=heavyCount (fun j=>(T.nodeDecode j).1=r) (T.deleteGroup (θ:=θ) (η:=η) hK0 G).1
  let q:=K^θ*s^η
  have hH1:1 ≤ T.H:=by rw [←T.scale_zero];exact T.scale_one_le 0
  have hLogH:0 ≤ Real.log T.H:=Real.log_nonneg hH1
  have hs:0<s:=by positivity [T.scale_pos r]
  have hq:0<q:=mul_pos (Real.rpow_pos_of_pos hK0 _) (Real.rpow_pos_of_pos hs _)
  have hBase:0 ≤ 1+Real.log T.H:=by linarith
  by_cases hn:n=0
  · change (n:ℝ) ≤ _ ∧ (n:ℝ)*s^γ ≤ _
    rw [hn,Nat.cast_zero,zero_mul]
    exact ⟨mul_nonneg hBase (Real.rpow_nonneg hK0.le _),mul_nonneg hBase (Real.rpow_nonneg hK0.le _)⟩
  · have hnpos:0<n:=Nat.pos_of_ne_zero hn
    have HH:=T.deleteGroup_record_count hK0 G r hnpos
    have hq1:q<1:=HH.1
    obtain ⟨j,hj,hjr⟩:=(heavyCount_pos_iff _ _).mp hnpos
    have hsSmall:s<K^(-θ/η):=by
      have H:=(T.deleteGroup_records_scale hK0 hη G j hj).2
      simpa only [BetaFrequencyTree.recordRadius,hjr] using H
    have hG0:G.Nonempty:=by
      by_contra! he
      have hEmpty:G=∅:=he
      rw [hEmpty] at hj
      unfold BetaFrequencyTree.deleteGroup at hj
      rw [heavyDelete] at hj
      have hnC:¬(heavyCandidates T.nodeCodes T.recordCarrier (T.recordThreshold K θ η) (∅:Finset FrequencyNode)).Nonempty :=by
        simp [heavyCandidates]
        intro x hx; ext i; simp
      simp [dif_neg hnC] at hj
    have hGc:0<(G.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr hG0
    have hlog:Real.log (G.card:ℝ) ≤ Real.log T.H:=Real.log_le_log hGc (by
      rw [←T.Hnat_cast];exact_mod_cast T.group_card_le G r₀ hG)
    have hN:(n:ℝ) ≤ (1+Real.log T.H)/q:=by
      have H:=HH.2
      apply (le_div_iff₀ hq).mpr
      have H':(n:ℝ)*q ≤ (1+Real.log (G.card:ℝ)/q)*q:=mul_le_mul_of_nonneg_right H hq.le
      rw [add_mul,one_mul,div_mul_cancel₀ _ hq.ne'] at H'
      linarith only [H',hlog,hq1]
    have hsLower:1/K ≤ s:=(one_div_le_one_div_of_le T.H_pos hHK).trans
      (one_div_le_one_div_of_le (T.scale_pos _) (T.scale_le_H _))
    have hKg:1 ≤ K^θ:=Real.one_le_rpow (by linarith) hθ
    have hqLower:K^(-η) ≤ q:=by
      unfold q
      calc
        _=(1/K)^η:=by rw [Real.rpow_neg hK0.le,one_div,Real.inv_rpow hK0.le]
        _ ≤ s^η:=Real.rpow_le_rpow (div_nonneg (by norm_num) hK0.le) hsLower hη.le
        _ ≤ _:=by nlinarith only [mul_le_mul_of_nonneg_right hKg (Real.rpow_nonneg hs.le η)]
    constructor
    · change (n:ℝ) ≤ _
      apply hN.trans
      have hInv:1/q ≤ K^η:=by
        rw [Real.rpow_neg hK0.le] at hqLower
        apply (div_le_iff₀ hq).mpr
        have H:=mul_le_mul_of_nonneg_right hqLower (Real.rpow_nonneg hK0.le η)
        rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos hK0 η).ne'] at H
        simpa [mul_comm] using H
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hInv hBase
    · change (n:ℝ)*s^γ ≤ _
      apply (mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hs.le γ)).trans
      have hEq:((1+Real.log T.H)/q)*s^γ =
        (1+Real.log T.H)*K^(-θ)*s^(γ-η):=by
        unfold q
        rw [Real.rpow_neg hK0.le,Real.rpow_sub hs]
        ring
      rw [hEq]
      have hPow:=Real.rpow_le_rpow hs.le hsSmall.le (sub_nonneg.mpr hγ.le)
      apply (mul_le_mul_of_nonneg_left hPow (mul_nonneg hBase (Real.rpow_nonneg hK0.le _))).trans_eq
      rw [←Real.rpow_mul hK0.le, mul_assoc,←Real.rpow_add hK0]
      congr 2
      field_simp [hη.ne']
      ring

end R532.CFJLZSelection
