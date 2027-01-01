module
public import R604.HelperAugmentedDescent
@[expose] public section
namespace R604
open Set Metric MeasureTheory Filter
open scoped ENNReal ContDiff Topology InnerProductSpace SchwartzMap
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_compactPsi_unit_packet {s:ℕ}(Ψ:Ambient s→ℂ)(hC:HasCompactSupport Ψ)(hS:ContDiff ℝ ∞ Ψ):
    ∃R:ℝ,1≤R∧∃Φ:AmbientPacket s,JointPsiUnitSupport Φ∧∀y,Φ y=Ψ (psiDilateMap s R y):=by
  obtain ⟨r,hr⟩:=(Metric.isBounded_iff_subset_closedBall (0:Ambient s)).mp hC.isBounded
  let R:=max 1 r
  have hR:1≤R:=le_max_left _ _
  have hR0:0<R:=by linarith
  let F:=fun y:Ambient s=>Ψ (psiDilateMap s R y)
  have hB:∀y,F y≠0→∀i,|y i|≤1:=by
    intro y hy i
    have hMem:psiDilateMap s R y∈tsupport Ψ:=subset_closure hy
    have hNorm:‖psiDilateMap s R y‖≤r:=by simpa [mem_closedBall,dist_zero_right] using hr hMem
    have hCoord:|psiDilateMap s R y i|≤‖psiDilateMap s R y‖:=by
      rw [←Real.norm_eq_abs,←jointCoord_apply]
      exact (ContinuousLinearMap.le_opNorm (jointCoord s i) _).trans
        (by simpa using mul_le_mul_of_nonneg_right (jointCoord_norm i) (norm_nonneg (psiDilateMap s R y)))
    have hh:(R*|y i|)≤R:=by
      have H:|psiDilateMap s R y i|≤R:=hCoord.trans (hNorm.trans (le_max_right 1 r))
      rw [psiDilateMap_coord,abs_mul,abs_of_pos hR0] at H
      exact H
    by_contra! h
    have H:=mul_lt_mul_of_pos_left h hR0
    rw [mul_one] at H
    exact (not_lt_of_ge hh) H
  have hF:HasCompactSupport F:=by
    apply IsCompact.of_isClosed_subset (isCompact_closedBall (0:Ambient s) ((s:ℝ)+1)) (isClosed_tsupport _)
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    rw [mem_closedBall,dist_zero_right]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _≤∑_:Fin s,(1:ℝ):=Finset.sum_le_sum fun i _=>by rw [←sq_abs];nlinarith [hB y hy i,abs_nonneg (y i)]
      _=(s:ℝ):=by simp
      _≤((s:ℝ)+1)^2:=by nlinarith [Nat.cast_nonneg (α:=ℝ) s]
  let Φ:=hF.toSchwartzMap (hS.comp (psiDilateMap s R).contDiff)
  exact ⟨R,hR,Φ,hB,fun _=>rfl⟩

theorem compactPsi_radius_scale {n s q:ℕ}(Ψ:AmbientPacket s)(Φ:AmbientPacket s)(R:ℝ)(hR:1≤R)
    (hΦ:∀y,Φ y=Ψ (psiDilateMap s R y))
    (v:Fin s→Ambient n)(u:Fin q→Ambient n)(r:Fin s→ℝ)(ξ:Ambient n):
    (actualAugmentedPsiSymbol Ψ v u r).value ξ=
      (actualAugmentedPsiSymbol Φ v u (fun i=>r i/R)).value ξ:=by
  change Ψ (actualPsiArguments v r ξ)*(actualDirectionalSignProduct u).value ξ=
    Φ (actualPsiArguments v (fun i=>r i/R) ξ)*(actualDirectionalSignProduct u).value ξ
  rw [hΦ]
  congr 2
  ext i
  rw [psiDilateMap_coord,actualPsiArguments_coord,actualPsiArguments_coord]
  field_simp [show R≠0 by linarith]

theorem actual_compactPsi_radius_bound {n s q:ℕ}{α:Type*}(Ψ Φ:AmbientPacket s)(R:ℝ)(hR:1≤R)
    (hΦ:∀y,Φ y=Ψ (psiDilateMap s R y))
    (E:Finset α)(v:α→Fin s→Ambient (n+1))(u:α→Fin q→Ambient (n+1))(f:AmbientL2 (n+1)):
    ∀ᵐx:Ambient (n+1)∂volume,augmentedPsiMaxRat Ψ E v u f x≤augmentedPsiMaxRat Φ E v u f x:=by
  have hAll:∀ᵐx:Ambient (n+1)∂volume,∀z∈E,∀r:Fin s→ℚ,(∀i,0<r i)→
    ENNReal.ofReal ‖actualBoundedMultiplier (actualAugmentedPsiSymbol Ψ (v z) (u z) (fun i=>(r i:ℝ))) f x‖≤augmentedPsiMaxRat Φ E v u f x:=by
    apply (ae_ball_iff E.finite_toSet.countable).mpr;intro z hz
    apply ae_all_iff.mpr;intro r
    by_cases hr:∀i,0<r i
    · rw [actualBoundedMultiplier_symbol_congr _ _ (compactPsi_radius_scale Ψ Φ R hR hΦ (v z) (u z) (fun i=>(r i:ℝ))) f]
      filter_upwards [actual_augmentedPsi_radius_nonneg_le Φ E v u f hz (fun i=>(r i:ℝ)/R)
        (fun i=>div_nonneg (by exact_mod_cast (hr i).le) (by linarith))] with x hx h
      exact hx
    · filter_upwards [] with x hx
      exact (hr hx).elim
  filter_upwards [hAll] with x hx
  unfold augmentedPsiMaxRat
  exact iSup_le (fun z=>iSup_le (fun hz=>iSup_le (fun r=>iSup_le (fun hr=>hx z hz r hr))))

end
end R604
