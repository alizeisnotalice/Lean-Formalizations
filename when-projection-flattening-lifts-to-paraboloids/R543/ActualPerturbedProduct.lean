module

public import R543.ActualPerturbedSlice

@[expose] public section

namespace R543.Actual
open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

def perturbedProduct {d:ℕ}(E:Fin d → ℝ → EVec d)(z:Fin d → ℝ):EVec d :=
  ∑i:Fin d,perturbedRow E i (z i)

theorem perturbedProduct_continuous {d:ℕ}(hd:0 < d)(E:Fin d → ℝ → EVec d)
    (hE:∀i x y,‖E i x-E i y‖ ≤ perturbationSize d*|x-y|):
    Continuous (perturbedProduct E) := by
  unfold perturbedProduct
  exact continuous_finsetSum _ fun i _=>(perturbedRow_continuous hd E hE i).comp (continuous_apply i)

def perturbedSlice {n:ℕ}(E:Fin (n+1) → ℝ → EVec (n+1))(i:Fin (n+1))
    (z:Fin n → ℝ)(x:ℝ):EVec (n+1) :=
  perturbedRow E i x + ∑j:Fin n,perturbedRow E (i.succAbove j) (z j)

theorem perturbedProduct_slice_eq {n:ℕ}(E:Fin (n+1) → ℝ → EVec (n+1))(i:Fin (n+1))
    (z:Fin n → ℝ)(x:ℝ):
    perturbedProduct E ((MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) i).symm (x,z)) =
      perturbedSlice E i z x := by
  unfold perturbedProduct perturbedSlice
  rw [Fin.sum_univ_succAbove _ i]
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

theorem perturbedSlice_diff {n:ℕ}(E:Fin (n+1) → ℝ → EVec (n+1))(i:Fin (n+1))
    (z:Fin n → ℝ)(x y:ℝ):
    perturbedSlice E i z x-perturbedSlice E i z y =
      perturbedRow E i x-perturbedRow E i y := by
  unfold perturbedSlice
  abel

def productANCModulus (d:ℕ)(C α:ℝ)(t:ℝ):ℝ :=
  max C 1*(5*Real.sqrt (d:ℝ)*t)^α

theorem productANCModulus_small {d:ℕ}(hd:0 < d)(C α:ℝ)(hα:0 < α):
    ancModulus (productANCModulus d C α) := by
  intro ε hε
  let a:=5*Real.sqrt (d:ℝ)
  have ha:0 < a:=by unfold a;positivity
  have hC:0 < max C 1:=lt_of_lt_of_le one_pos (le_max_right _ _)
  let t₀ := (ε/(max C 1))^(1/α)/a
  have ht₀:0 < t₀:=by unfold t₀;positivity
  refine ⟨t₀,ht₀,?_⟩
  intro t ht hlt
  have hscale:a*t ≤ (ε/(max C 1))^(1/α) := by
    have hh := (lt_div_iff₀ ha).mp hlt
    simpa [mul_comm] using hh.le
  have hpow := Real.rpow_le_rpow (mul_nonneg ha.le ht.le) hscale hα.le
  have he : ((ε/(max C 1))^(1/α))^α=ε/(max C 1) := by
    rw [←Real.rpow_mul (by positivity),one_div_mul_cancel hα.ne',Real.rpow_one]
  unfold productANCModulus
  change max C 1*(a*t)^α ≤ ε
  rw [he] at hpow
  exact (mul_le_mul_of_nonneg_left hpow hC.le).trans_eq (by field_simp [hC.ne'])

/-- The actual pushforward of the complete independent line probability
laws under a near-identity perturbation is genuinely enlarged-ball ANC. -/
theorem actual_perturbed_product_ANC {n:ℕ}
    (ν:Fin (n+1) → Measure ℝ)[∀i,IsProbabilityMeasure (ν i)]
    (r₀ C α:ℝ)(hC:0 ≤ C)(hα:0 < α)(hν:∀i,lineWideDecay (ν i) 25 r₀ C α)
    (E:Fin (n+1) → ℝ → EVec (n+1))
    (hE:∀i x y,‖E i x-E i y‖ ≤ perturbationSize (n+1)*|x-y|):
    wideEuclideanANC ((Measure.pi ν).map (perturbedProduct E)) 51 r₀
      (productANCModulus (n+1) C α) := by
  let H:=perturbedProduct E
  have hH:Measurable H := (perturbedProduct_continuous (by omega) E hE).measurable
  intro b r hr hr₀ t ht ht1 v hv a
  obtain ⟨i,hi⟩:=unit_euclidean_large_coord v hv
  let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) i
  let θ:=Measure.pi (fun j:Fin n=>ν (i.succAbove j))
  let S:=ball b r∩euclideanSlab v a (t*r)
  let T:=ball b (51*r)
  have hS:MeasurableSet S:=measurableSet_ball.inter (euclideanSlab_measurable _ _ _)
  have hT:MeasurableSet T:=measurableSet_ball
  have hm := (measurePreserving_piFinSuccAbove ν i).symm e
  have hEq : Measure.map e.symm ((ν i).prod θ)=Measure.pi ν := hm.map_eq
  change ((Measure.pi ν).map H) S  ≤  _ * ((Measure.pi ν).map H) T
  rw [Measure.map_apply hH hS, Measure.map_apply hH hT,←hEq,
      Measure.map_apply e.symm.measurable (hH hS),Measure.map_apply e.symm.measurable (hH hT),
      Measure.prod_apply_symm (e.symm.measurable (hH hS)),
      Measure.prod_apply_symm (e.symm.measurable (hH hT))]
  rw [←lintegral_const_mul _ (measurable_measure_prodMk_right (μ := ν i) (e.symm.measurable (hH hT)))]
  apply lintegral_mono
  intro z
  let g:=perturbedSlice E i z
  have hg:Continuous g:=by
    unfold g perturbedSlice
    exact (perturbedRow_continuous (by omega) E hE i).add continuous_const
  have hU : ∀x y,‖g x-g y‖ ≤ 2*|x-y|:=fun x y=>by
    unfold g
    rw [perturbedSlice_diff]
    exact perturbedRow_upper (by omega) E hE i x y
  have hL : ∀x y,(1/2)*|x-y| ≤ ‖g x-g y‖:=fun x y=>by
    unfold g
    rw [perturbedSlice_diff]
    exact perturbedRow_lower (by omega) E hE i x y
  have hN : ∀x y,perturbationSize (n+1)*|x-y| ≤ |⟪v,g x-g y⟫|:=fun x y=>by
    unfold g
    rw [perturbedSlice_diff]
    exact perturbedRow_normal_lower (by omega) E hE v hv i hi x y
  have hs : ((fun x=> (x,z))⁻¹' (e.symm ⁻¹' (H⁻¹' S)))=g⁻¹' S := by
    ext x
    simp only [Set.mem_preimage]
    rw [show H (e.symm (x,z))=g x from perturbedProduct_slice_eq E i z x]
  have ht' : ((fun x=> (x,z))⁻¹' (e.symm ⁻¹' (H⁻¹' T)))=g⁻¹' T := by
    ext x
    simp only [Set.mem_preimage]
    rw [show H (e.symm (x,z))=g x from perturbedProduct_slice_eq E i z x]
  change (ν i) ((fun x=> (x,z))⁻¹' (e.symm ⁻¹' (H⁻¹' S))) ≤ ENNReal.ofReal (productANCModulus (n+1) C α t)* (ν i) ((fun x=> (x,z))⁻¹' (e.symm ⁻¹' (H⁻¹' T)))
  rw [hs,ht']
  exact line_perturbation_slice (by omega) (ν i) r₀ C α hC hα (hν i) g hg hU hL v hN b a r t hr hr₀ ht ht1

end
end R543.Actual
