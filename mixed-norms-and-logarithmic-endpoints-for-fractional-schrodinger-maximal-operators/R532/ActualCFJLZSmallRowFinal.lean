module
public import R532.ActualCFJLZSmallRow

@[expose] public section
namespace R532
open Set Finset MeasureTheory Filter
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option maxHeartbeats 5000000

/-- Original CFJLZ Lemma 2.3 bound in the true small row regime
u <= B delta^(-2 eta), without invoking a general two-ends theorem.
All actual Borel measure selection, physical incidences, and relative
thin rows are retained. No uniform row cardinality hypothesis. -/
theorem cfjlz_actual_lemma23_small_rows {A:Type*}[DecidableEq A]
    {μ:Measure (ℝ×ℝ)}{P:Set (ℝ×ℝ)}(hP:MeasurableSet P)
    (hBox:P⊆Set.Icc (0:ℝ) 1 ×ˢ Set.Icc 0 1)
    {C d V η:ℝ}(hC:0 < C)(hd:0 < d)(hd2:d < 2)(hV:0 ≤ V)(hη:0 < η)(hη4:η < 1/4):
    ∃c δ₀:ℝ,0 < c∧0 < δ₀∧∀δ:ℝ,0 < δ → δ ≤ 1 → δ ≤ δ₀ → 
      (∀z:ℝ×ℝ,∀r:ℝ,δ ≤ r → r ≤ 1 → μ (cfjlzEuclideanBall z r) ≤ ENNReal.ofReal (C*r^d)) → 
      0 < μ.real P → ∀u B F:ℝ,1 ≤ u → 0 < B → 1 ≤ F → u ≤ B*δ^(-2*η) → 
      ∀(v b:A → ℝ)(L:ℝ×ℝ → Finset A)(U:Finset A),
      (∀z∈P,L z⊆U) → 
      (∀z∈P,u ≤ (L z).card) → 
      (∀z∈P,∀a∈L z,|v a| ≤ V) → 
      (∀z∈P,∀a∈L z,|z.1-z.2*v a-b a| ≤ F*δ) → 
      (∀z∈P,∀a b:ℝ,δ ≤ b-a → b-a ≤ 1 → 
        (((L z).filter (fun l=> v l∈Set.Icc a b)).card:ℝ) ≤ ((L z).card:ℝ)*δ^(-η^3)*(b-a)^η) → 
      c*δ^(2*η-d/2)*B^(-1/2:ℝ)*u^(3/2:ℝ)*(μ.real P/C) ≤ F*(U.card:ℝ):=by
  let X:=20+8*V
  have hX:0 < X:=by dsimp[X];positivity
  let c:=1/(90*Real.sqrt (2450*X^d))
  have hc:0 < c:=by dsimp[c];positivity
  let τ:=η^2-η^3
  have hτ:0 < τ:=by dsimp[τ];nlinarith [mul_pos (sq_pos_of_pos hη) (show 0 < 1-η by linarith)]
  let δ₀:ℝ:=(1/2:ℝ)^(1/τ)
  have hδ₀:0 < δ₀:=by dsimp[δ₀];positivity
  refine ⟨c,δ₀,hc,hδ₀,?_⟩
  intro δ hδ hδ1 hδs hFrost hMass u B F hu hB hF hSmall v b L U hU hRow hVb hInc hEnds
  have hη1:η < 1:=by linarith
  have hSmallPower:δ^(η^2-η^3) ≤ 1/2:=by
    change δ^τ ≤ _
    calc
      _ ≤ δ₀^τ:=Real.rpow_le_rpow hδ.le hδs hτ.le
      _=_:=by dsimp[δ₀];rw [←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/2),div_mul_cancel₀ _ hτ.ne',Real.rpow_one]
  obtain ⟨T,hTP,hTm,hTsep,hTcount⟩:=cfjlzMeasure_closed_separated_points hP hBox hδ hδ1 hC hd hd2 hFrost
  obtain ⟨hTcard,hCount⟩:=cfjlz_pair_count_large hδ hδ1 hd T (hTP.trans hBox) hTcount
  let ρ:=δ^η/2
  have hρ:0 < ρ:=by dsimp[ρ];positivity
  have hρ1:ρ ≤ 1:=by dsimp[ρ];linarith [Real.rpow_le_one hδ.le hδ1 hη.le]
  have hPair:∀z∈T,∀a∈L z,(((L z).filter (fun b=> |v a-v b| ≤ ρ)).card:ℝ) ≤ ((L z).card:ℝ)/2:=by
    intro z hz
    exact cfjlz_actual_twoEnds_pairs hδ hδ1 hη hη1 hSmallPower (L z) v (hEnds z (hTP hz))
  have H:=cfjlz_actual_pair_count_bound hδ hd hF hV hρ hρ1 (zero_lt_one.trans_le hu)
    T L v b hCount (fun z hz=> hRow z (hTP hz)) (fun z hz=> hVb z (hTP hz)) (fun z hz=> hInc z (hTP hz)) hPair
  have he:(10+4*V)*F/ρ=X*F*δ^(-η):=by dsimp[ρ,X];rw [Real.rpow_neg hδ.le];ring
  rw [he,Real.mul_rpow (by positivity) (Real.rpow_nonneg hδ.le _),
    Real.mul_rpow hX.le (by positivity),←Real.rpow_mul hδ.le] at H
  have H':(T.card:ℝ)*u^2 ≤ 70*X^d*F^d*δ^(-d*η)*((T.biUnion L).card:ℝ)^2:=by
    rw [show -d*η=(-η)*d by ring]
    linarith only [H]
  rw [Real.div_rpow zero_le_one hδ.le,Real.one_rpow,one_div,←Real.rpow_neg hδ.le] at hTcard
  have hp:=cfjlz_small_row_algebra hδ hδ1 hd hd2 hη hF hB (zero_lt_one.trans_le hu)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hX hSmall hTcard H'
  have hTU:(T.biUnion L)⊆U:=by
    intro a ha
    obtain ⟨z,hz,ha⟩:=Finset.mem_biUnion.mp ha
    exact hU z (hTP hz) ha
  have hMass': c*δ^(2*η-d/2)*B^(-1/2:ℝ)*u^(3/2:ℝ)*(μ.real P/C) ≤ (1/Real.sqrt (2450*X^d))*δ^(2*η+d/2)*B^(-1/2:ℝ)*u^(3/2:ℝ)*(T.card:ℝ):=by
    calc
      _=(1/Real.sqrt (2450*X^d))*δ^(2*η+d/2)*B^(-1/2:ℝ)*u^(3/2:ℝ)*(μ.real P/(90*C*δ^d)):=by
        dsimp[c]
        rw [show 2*η-d/2=(2*η+d/2)+(-d) by ring,Real.rpow_add hδ,Real.rpow_neg hδ.le]
        ring
      _ ≤ _:=mul_le_mul_of_nonneg_left hTm (by positivity)
  exact (hMass'.trans hp).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hTU) (by linarith))

end
end R532
