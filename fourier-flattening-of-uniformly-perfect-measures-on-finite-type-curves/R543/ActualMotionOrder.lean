module

public import R543.ActualCurveTangentMass

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

/-- For d≥ 2 a finite-type point has its first nonzero motion derivative
strictly before the last available derivative. -/
theorem finiteType_first_motion {d k:ℕ}(hd:2 ≤ d)(hk:2 ≤ k)(γ:ℝ→EVec d){a b:ℝ}
    (hγ:finiteTypeCurve γ a b k){t₀:ℝ}(ht₀:t₀∈Icc a b):
    ∃m:ℕ,m+2 ≤ k ∧ curveJet γ a b (m+1) t₀≠0 ∧
      ∀ j < m,curveJet γ a b (j+1) t₀=0 :=by
  let i₀:Fin d:=⟨0,by omega⟩
  let θ:=EuclideanSpace.basisFun (Fin d) ℝ i₀
  have hθ:‖θ‖=1:=(EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 _
  obtain ⟨i,hi⟩:=unit_normal_nonzero_jet γ hγ t₀ ht₀ θ hθ
  have hex:∃m:ℕ,m < k ∧ curveJet γ a b (m+1) t₀≠0 :=by
    refine ⟨i.val,i.isLt,?_⟩
    intro hz
    simp [hz] at hi
  let m:=Nat.find hex
  have hm: m < k ∧ curveJet γ a b (m+1) t₀≠0:=Nat.find_spec hex
  have hzero:∀ j < m,curveJet γ a b (j+1) t₀=0:=by
    intro j hj
    by_contra hn
    exact Nat.find_min hex hj ⟨by omega,hn⟩
  have hM:m+2 ≤ k:=by
    by_contra! hbad
    have hmk:m+1=k:=by omega
    let w:=curveJet γ a b k t₀
    have hSub:Set.range (fun i:Fin k=>curveJet γ a b (i.val+1) t₀)⊆(ℝ ∙ w :Submodule ℝ (EVec d)):=by
      rintro z ⟨j,rfl⟩
      change curveJet γ a b (j.val+1) t₀∈(ℝ ∙ w :Submodule ℝ (EVec d))
      by_cases hj:j.val < m
      · rw [hzero _ hj];exact Submodule.zero_mem _
      · have he:j.val+1=k:=by omega
        rw [he]
        exact Submodule.mem_span_singleton_self w
    have htop:(⊤:Submodule ℝ (EVec d)) ≤ ℝ ∙ w:=by
      rw [←hγ.2.2 t₀ ht₀]
      exact Submodule.span_le.mpr hSub
    have hdim:=Submodule.finrank_mono htop
    rw [finrank_top,finrank_euclideanSpace_fin] at hdim
    have hw:Module.finrank ℝ (ℝ ∙ w :Submodule ℝ (EVec d)) ≤ 1:=by
      exact (finrank_span_le_card ({w}:Set (EVec d))).trans (by simp)
    omega
  exact ⟨m,hM,hm.2,hzero⟩

/-- Actual stationary tangent factor of γ' at a finite-motion point,
with a Lipschitz factor and strictly positive proportionality to the
first nonzero derivative. -/
theorem finiteType_stationary_factor {d k:ℕ}(γ:ℝ→EVec d){a b:ℝ}
    (hγ:finiteTypeCurve γ a b k){t₀:ℝ}(ht₀:t₀∈Icc a b){m:ℕ}(hm:m+2 ≤ k)
    (hmove:curveJet γ a b (m+1) t₀≠0)(hzero:∀ j < m,curveJet γ a b (j+1) t₀=0):
    ∃V:ℝ→EVec d,∃C≥ 1,
      (∀t∈Icc a b,curveJet γ a b 1 t=(t-t₀)^m•V t) ∧
      (∀x∈Icc a b,∀y∈Icc a b,‖V x-V y‖ ≤ C*|x-y|) ∧ V t₀≠0 :=by
  let f (j:ℕ):ℝ→EVec d:=curveJet γ a b (j+1)
  obtain ⟨C,hC,hLip⟩:=curveJet_lipschitz (j:=m+1) γ hγ (by omega)
  obtain ⟨V,hV,hL,c,hc,hV0⟩:=stationary_factor_iterate ht₀ f m
    (fun j hj=>curveJet_continuousOn γ hγ.1 hγ.2.1 (by omega))
    (fun j hj t ht=>curveJet_hasDerivWithinAt γ hγ.1 hγ.2.1 (by omega) ht)
    hzero (zero_le_one.trans hC) hLip
  refine ⟨V,C,hC,hV,hL,?_⟩
  rw [hV0]
  exact smul_ne_zero hc.ne' hmove

end
end R543.Actual
