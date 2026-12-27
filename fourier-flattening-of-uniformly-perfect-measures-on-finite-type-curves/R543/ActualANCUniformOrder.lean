module
public import R543.ActualANCCompressionPower

@[expose] public section

namespace R543.Actual
open R339.Actual R339.CSWZ MeasureTheory Set Metric Finset Filter
open scoped ENNReal Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000
local instance (priority := 5000) paramDecEqUniform (d:ℕ) : DecidableEq (Param d) := Classical.decEq _

theorem actual_ANC_commonSpread_uniform_order {d : ℕ} (c : ℝ)
    (φ : ℝ → ℝ) (hmod : ancModulus φ) :
    ∃ β κ : ℝ, 0 < β ∧ 0 < κ ∧ ∀ r₀ > 0, ∃ C : ℝ, 0 < C ∧
      ∀ (μ : Measure (Param d)) [IsProbabilityMeasure μ],
        wideGridANC μ c r₀ φ → ∀ (j : ℕ) (P : Finset (Param d)),
        GridPoints (dyScale j) P → commonSpread P (gridWeight μ j) j β κ C := by
  obtain ⟨K,hK⟩ := exists_nat_gt (max (3:ℝ) (3*c))
  have hK3 : 3 ≤ K := by
    have h := (le_max_left (3:ℝ) (3*c)).trans hK.le
    exact_mod_cast h
  have hKc : 3*c ≤ K := (le_max_right _ _).trans hK.le
  obtain ⟨H,hHall⟩ := exists_dyScale_small (show 0 < 1/(2*((d:ℝ)+1)) by positivity)
  have hHv := hHall H le_rfl
  have hH : 2*dyScale H < 1/((d:ℝ)+1) := by
    field_simp [show ((d:ℝ)+1) ≠ 0 by positivity] at hHv ⊢
    nlinarith
  let N : ℝ := ((2*K+3)^d:ℕ)
  have hN : 0 < N := by unfold N; positivity
  obtain ⟨t₀,ht₀,hφ⟩ := hmod ((1/2)/N) (by positivity)
  let t := min t₀ 1 / 2
  have ht : 0 < t := by unfold t; positivity
  have htt : t < t₀ := by
    have h := min_le_left t₀ (1:ℝ)
    unfold t;linarith
  have ht1 : t < 1 := by
    have h := min_le_right t₀ (1:ℝ)
    unfold t;linarith
  let β := t*dyScale H
  have hβ : 0 < β := mul_pos ht (dyScale_pos _)
  have htβ : β / dyScale H = t := by unfold β;field_simp [ne_of_gt (dyScale_pos H)]
  have hφ' : ((((2*K+3)^d:ℕ):ℝ≥0∞)*ENNReal.ofReal (φ (β/dyScale H))) ≤ 1/2 := by
    rw [htβ]
    have hh := hφ t ht htt
    have hmul : N*((1/2:ℝ)/N) = 1/2 := by field_simp [hN.ne']
    have he : ENNReal.ofReal N = (((2*K+3)^d:ℕ):ℝ≥0∞) := ENNReal.ofReal_natCast _
    rw [←he]
    calc
      _ ≤ ENNReal.ofReal N * ENNReal.ofReal ((1/2)/N) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal hh) _
      _ = ENNReal.ofReal (N*((1/2)/N)) := (ENNReal.ofReal_mul hN.le).symm
      _ = _ := by rw [hmul];norm_num [ENNReal.ofReal_div_of_pos]
  obtain ⟨S₀,hSall⟩ := exists_dyScale_small
    (show 0 < min 1 t / ((K:ℝ)+1) by positivity)
  let S := S₀+1
  have hS : 0 < S := by unfold S;omega
  have hS' : ((K:ℝ)+1)*dyScale S ≤ min 1 t := by
    have hh := hSall S (by unfold S;omega)
    have hm := (lt_div_iff₀ (show 0 < (K:ℝ)+1 by positivity)).mp hh
    nlinarith
  let κ := 1/(S:ℝ)
  have hSr : 0 < (S:ℝ) := by exact_mod_cast hS
  have hκ : 0 < κ := by unfold κ;positivity
  refine ⟨β,κ,hβ,hκ,?_⟩
  intro r₀ hr₀
  obtain ⟨J₀,hJall⟩ := exists_dyScale_small (show 0 < r₀/3 by positivity)
  have hJ₀ : 3*dyScale (J₀+H) ≤ r₀ := by
    have hh := hJall (J₀+H) (by omega)
    linarith
  let C : ℝ := 2*N*2^(((J₀+H:ℕ):ℝ)/(S:ℝ))
  have hC : 0 < C := by unfold C;positivity
  refine ⟨C,hC,?_⟩
  intro μ hProb hANC j P hPg Q hQP I hI hSing
  let G := I.filter (fun i=> J₀ ≤ i ∧ i+H ≤ j)
  obtain ⟨J,hJG,hcard,hgap⟩ := common_residue_chain G S hS
  have hgood : I.card ≤ J₀+H+G.card := common_good_card I j J₀ H hI
  have htot : I.card ≤ J₀+H+S*J.card := by omega
  have hjgood : ∀i∈J,J₀ ≤ i ∧ i+H ≤ j :=
    fun i hi => (Finset.mem_filter.mp (hJG hi)).2
  have hjSing : ∀i∈J,∀x∈Q,actualSingular (Q:Set (Param d)) x (dyScale i) β :=
    fun i hi => hSing i (Finset.mem_filter.mp (hJG hi)).1
  rw [gridWeight_sum_eq μ j Q (gridPoint_subset hPg hQP)]
  have hchain := actual_common_chain μ φ hANC K H S J₀ j hK3 hKc hS β hβ
    (htβ ▸ ht1) hH hJ₀ (hS'.trans (min_le_left _ _))
    (hS'.trans (htβ ▸ min_le_right _ _)) hφ' Q (gridPoint_subset hPg hQP) J hjgood hgap hjSing
  exact hchain.trans (common_card_exponential N hN.le (J₀+H) S I.card J.card hS htot)
 

theorem actual_common_power_uniform_order {d:ℕ} (hd:0 < d)
    (α β κ:ℝ) (hα:0 ≤ α) (hαd:α < d) (hβ:0 < β) (hκ:0 < κ) :
    ∃ m:ℕ,0 < m ∧ ∀ C > 0, ∀ R:ℕ,∃J:ℕ,∀j  ≥  J,∀B:Finset (Param d),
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
  refine ⟨m,hmpos,?_⟩
  intro C hC
  have hTail : ∀ᶠ j:ℕ in atTop,C*(dyScale j)^(2*ε) < 1 :=
    ((dyScale_pos_power_zero (show 0 < 2*ε by positivity)).const_mul C).eventually
      (gt_mem_nhds (by simp : C*0 < 1))
  obtain ⟨J₀,hJ₀⟩ := eventually_atTop.mp hTail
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


theorem actual_ANC_grid_power_uniform_order {d:ℕ}(hd:0 < d)(c:ℝ)
    (φ:ℝ → ℝ)(hφ:ancModulus φ)(α:ℝ)(hα:0 ≤ α)(hαd:α < d):
    ∃m:ℕ,0 < m∧∀r₀ > 0, ∀R:ℕ,∃J:ℕ,∀j ≥ J,
      ∀(μ:Measure (Param d)) [IsProbabilityMeasure μ],wideGridANC μ c r₀ φ → 
        ∀B:Finset (Param d),B.Nonempty → GridPoints (dyScale j) B → 
          (∀x∈B,∀i,|x i| ≤ (R:ℝ)) →  μ (gridCarrier j B)=1 → 
          finiteL2Square (powerCarrier B m) (powerWeight B (gridWeight μ j) m)  ≤ 
            (((m+1:ℕ):ℝ)^2)*(dyScale j)^α := by
  obtain ⟨β,κ,hβ,hκ,H⟩ := actual_ANC_commonSpread_uniform_order (d:=d) c φ hφ
  obtain ⟨m,hm,M⟩ := actual_common_power_uniform_order hd α β κ hα hαd hβ hκ
  refine ⟨m,hm,?_⟩
  intro r₀ hr₀ R
  obtain ⟨C,hC,Hc⟩ := H r₀ hr₀
  obtain ⟨J,hJ⟩ := M C hC R
  refine ⟨J,?_⟩
  intro j hj μ hProb hANC B hBn hBg hBox hMass
  exact hJ j hj B hBn hBg hBox (gridWeight μ j)
    (fun x _=>ENNReal.toReal_nonneg)
    (by rw [gridWeight_sum_eq μ j B hBg,hMass,ENNReal.toReal_one]) (Hc μ hANC j B hBg)

end
end R543.Actual
