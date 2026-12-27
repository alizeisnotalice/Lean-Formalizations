module

public import R543.ActualMassCompression

@[expose] public section

namespace R543.Actual

open R339.Actual R339.CSWZ MeasureTheory Finset Filter Set Metric
open scoped ENNReal Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000
local instance (priority := 5000) paramDecEq' (d:ℕ) : DecidableEq (Param d) := Classical.decEq _

/-- Arbitrarily high near-full-dimensional ℓ² flattening of actual finite
probability laws under shared-scale spread, for a fixed number of genuinely
iterated convolutions. The iteration number is uniform in the support box. -/
theorem actual_common_power_flattening {d:ℕ} (hd:0 < d)
    (α β κ C:ℝ) (hα:0 ≤ α) (hαd:α < d) (hβ:0 < β) (hκ:0 < κ) (hC:0 < C) :
    ∃ m:ℕ,0 < m ∧ ∀ R:ℕ,∃J:ℕ,∀j  ≥  J,∀B:Finset (Param d),
      B.Nonempty → GridPoints (dyScale j) B → (∀x∈B,∀i,|x i| ≤ (R:ℝ)) → 
      ∀v:Param d → ℝ,(∀x∈B,0 ≤ v x) → (∑x∈B,v x=1) → commonSpread B v j β κ C → 
      finiteL2Square (powerCarrier B m) (powerWeight B v m)  ≤ 
        (((m+1:ℕ):ℝ)^2)*(dyScale j)^α := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  obtain ⟨ε,hε,H⟩ := actual_all_dyadic_common_flattening
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin d))=d) hd b α β κ hα hαd hβ hκ
  obtain ⟨m,hm⟩ := exists_nat_gt (max (1:ℝ) (α/(2*ε)))
  have hmpos : 0 < m := by
    have hh := (le_max_left (1:ℝ) (α/(2*ε))).trans_lt hm
    exact_mod_cast (show 0 < (m:ℝ) from by linarith)
  have hmBig : α/2 ≤ ε*(m:ℝ) := by
    have hh := (le_max_right (1:ℝ) (α/(2*ε))).trans hm.le
    have hk := (div_le_iff₀ (show 0 < 2*ε by positivity)).mp hh
    nlinarith
  have hTail : ∀ᶠ j:ℕ in atTop,C*(dyScale j)^(2*ε) < 1 :=
    ((dyScale_pos_power_zero (show 0 < 2*ε by positivity)).const_mul C).eventually
      (gt_mem_nhds (by simp : C*0 < 1))
  obtain ⟨J₀,hJ₀⟩ := eventually_atTop.mp hTail
  refine ⟨m,hmpos,?_⟩
  intro R
  obtain ⟨J₁,H₁⟩ := H (m*R)
  have hdecEq : (fun a b : Param d => Fintype.decidablePiFintype a b) = paramDecEq d := Subsingleton.elim _ _
  rw [hdecEq] at H₁
  refine ⟨max J₀ J₁,?_⟩
  intro j hj B hBn hBg hBox v hv hmv hSpread
  let δ := dyScale j
  have hδ:0 < δ := dyScale_pos _
  have hδ1:δ ≤ 1 := dyScale_le_one _
  have hC' : C ≤ δ^(-2*ε) := by
    rw [show -2*ε = -(2*ε) by ring,Real.rpow_neg hδ.le,←one_div,
      le_div_iff₀ (Real.rpow_pos_of_pos hδ _)]
    exact (hJ₀ j ((le_max_left _ _).trans hj)).le
  have hS := commonSpread_mono_constant hC' hSpread
  have hBbox : ∀x∈B,∀i,|x i| ≤ ((m*R:ℕ):ℝ) := by
    intro x hx i
    exact (hBox x hx i).trans (by exact_mod_cast
      (show R ≤ m*R from by simpa using Nat.mul_le_mul_right R (Nat.one_le_iff_ne_zero.mpr hmpos.ne')))
  let F (n:ℕ) := finiteL2 (powerCarrier B n) (powerWeight B v n)
  have hF : ∀n ≤ m,F n ≤ δ^(ε*(n:ℝ))+(n:ℝ)*δ^(α/2) := by
    intro n
    induction n with
    | zero =>
      intro h
      simpa using probability_finiteL2_le_one (powerCarrier B 0) (powerWeight B v 0)
        (fun x _=>powerWeight_nonneg B v hv _ x) (powerWeight_mass B v hmv 0)
    | succ n ih =>
      intro hn
      have hn' : n ≤ m := by omega
      have haBox : ∀x∈powerCarrier B n,∀i,|x i| ≤ ((m*R:ℕ):ℝ) := by
        intro x hx i
        exact (powerCarrier_box B R hBox n x hx i).trans
          (by exact_mod_cast Nat.mul_le_mul_right R hn')
      have hstep := common_flattening_mass_compression (m*R) j α β κ ε hα hε
        (H₁ j ((le_max_right _ _).trans hj)) (powerCarrier B n) B
        (powerCarrier_nonempty B hBn n) hBn (powerCarrier_grid B j hBg n) hBg
        haBox hBbox (powerWeight B v n) v (fun x _=>powerWeight_nonneg B v hv _ x) hv
        (powerWeight_mass B v hmv n) hmv hS
      have hs : F (n+1) ≤ δ^ε*F n+δ^(α/2) := hstep
      have hA : 0  ≤  δ^ε := Real.rpow_nonneg hδ.le _
      have hA1 : δ^ε ≤ 1 := (Real.rpow_le_rpow hδ.le hδ1 hε.le).trans_eq (Real.one_rpow ε)
      have hT : 0 ≤ δ^(α/2) := Real.rpow_nonneg hδ.le _
      calc
        _  ≤  δ^ε*F n+δ^(α/2) := hs
        _  ≤  δ^ε*(δ^(ε*(n:ℝ))+(n:ℝ)*δ^(α/2))+δ^(α/2) :=
          add_le_add (mul_le_mul_of_nonneg_left (ih hn') hA) le_rfl
        _ = δ^ε*δ^(ε*(n:ℝ))+δ^ε*((n:ℝ)*δ^(α/2))+δ^(α/2) := by ring
        _  ≤  δ^ε*δ^(ε*(n:ℝ))+1*((n:ℝ)*δ^(α/2))+δ^(α/2) := by
          exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hA1 (by positivity))) le_rfl
        _ = _ := by rw [←Real.rpow_add hδ];push_cast;ring_nf
  have hLess := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hmBig
  have hmF : F m ≤ (((m+1:ℕ):ℝ))*δ^(α/2) := by
    have hh := (hF m le_rfl).trans (add_le_add hLess (le_refl ((m:ℝ)*δ^(α/2))))
    convert hh using 1 <;> push_cast <;> ring
  have hsq := pow_le_pow_left₀ (finiteL2_nonneg (powerCarrier B m) (powerWeight B v m)) hmF 2
  change (finiteL2 (powerCarrier B m) (powerWeight B v m))^2 ≤ _ at hsq
  rw [finiteL2_sq,mul_pow,←Real.rpow_natCast (δ^(α/2)) 2,←Real.rpow_mul hδ.le] at hsq
  change finiteL2Square (powerCarrier B m) (powerWeight B v m) ≤ ((m+1:ℕ):ℝ)^2*δ^α
  convert hsq using 1
  congr 2 <;> norm_num <;> ring

/-- The actual wide-ANC probability grid law satisfies the power conclusion
with constants uniform over a given nonconcentration family. -/
theorem actual_ANC_grid_power {d:ℕ}(hd:0 < d)(c r₀:ℝ)(hr₀:0 < r₀)
    (φ:ℝ → ℝ)(hφ:ancModulus φ)(α:ℝ)(hα:0 ≤ α)(hαd:α < d):
    ∃m:ℕ,0 < m∧∀R:ℕ,∃J:ℕ,∀j ≥ J,
      ∀(μ:Measure (Param d)) [IsProbabilityMeasure μ],wideGridANC μ c r₀ φ → 
        ∀B:Finset (Param d),B.Nonempty → GridPoints (dyScale j) B → 
          (∀x∈B,∀i,|x i| ≤ (R:ℝ)) →  μ (gridCarrier j B)=1 → 
          finiteL2Square (powerCarrier B m) (powerWeight B (gridWeight μ j) m)  ≤ 
            (((m+1:ℕ):ℝ)^2)*(dyScale j)^α := by
  obtain ⟨β,κ,C,hβ,hκ,hC,H⟩ := actual_ANC_commonSpread (d:=d) c r₀ hr₀ φ hφ
  obtain ⟨m,hm,M⟩ := actual_common_power_flattening hd α β κ C hα hαd hβ hκ hC
  refine ⟨m,hm,?_⟩
  intro R
  obtain ⟨J,hJ⟩ := M R
  refine ⟨J,?_⟩
  intro j hj μ hProb hANC B hBn hBg hBox hMass
  exact hJ j hj B hBn hBg hBox (gridWeight μ j)
    (fun x _=>ENNReal.toReal_nonneg)
    (by rw [gridWeight_sum_eq μ j B hBg,hMass,ENNReal.toReal_one]) (H μ hANC j B hBg)

end
end R543.Actual
