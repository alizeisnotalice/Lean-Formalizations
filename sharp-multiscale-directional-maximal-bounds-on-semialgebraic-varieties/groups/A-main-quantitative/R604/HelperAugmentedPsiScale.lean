module
public import R604.HelperPsiReflect
@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_augmentedPsi_scaled_multiplier {n s q:ℕ}(Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ)
    (v:Fin s→Ambient n)(u:Fin q→Ambient n)(c:Fin s→ℝ)(b:Fin q→ℝ)(r:Fin s→ℝ)
    (hr:∀i,0≤r i)(f:AmbientL2 n):
    actualBoundedMultiplier (actualAugmentedPsiSymbol Ψ (fun i=>c i • v i) (fun j=>b j • u j) r) f=
      (∏j:Fin q,actualComplexSign (b j)) • actualBoundedMultiplier
      (actualAugmentedPsiSymbol (psiReflectPacket Ψ (fun i=>decide (0≤c i)) hΨ) v u (fun i=>|c i| *r i)) f:=by
  let a:=∏j:Fin q,actualComplexSign (b j)
  let m:=actualAugmentedPsiSymbol (psiReflectPacket Ψ (fun i=>decide (0≤c i)) hΨ) v u (fun i=>|c i| *r i)
  let M:=boundedSymbolSum ({()}:Finset Unit) (fun _=>a) (fun _=>m)
  have hM:actualBoundedMultiplier M f=a • actualBoundedMultiplier m f:=by
    unfold M
    rw [boundedSymbolSum_actual,Finset.sum_singleton]
  change _=a • actualBoundedMultiplier m f
  rw [←hM]
  apply actualBoundedMultiplier_symbol_congr
  intro ξ
  have hV:actualPsiArguments (fun i=>c i • v i) r ξ=psiReflection (fun i=>decide (0≤c i)) (actualPsiArguments v (fun i=>|c i| *r i) ξ):=by
    ext i
    rw [actualPsiArguments_coord,psiReflection_coord,actualPsiArguments_coord,inner_smul_right]
    calc
      _=c i*r i*⟪ξ,v i⟫_ℝ:=by ring
      _=(psiReflectionSign (fun i=>decide (0≤c i)) i*|c i|) *r i*⟪ξ,v i⟫_ℝ:=by rw [psiReflection_scaled c i]
      _=_:=by ring
  have hU:(actualDirectionalSignProduct (fun j=>b j • u j)).value ξ=a*(actualDirectionalSignProduct u).value ξ:=by
    simp only [actualDirectionalSignProduct_value,inner_smul_right,RCLike.conj_to_real,actualComplexSign_mul]
    rw [Finset.prod_mul_distrib]
  change Ψ (actualPsiArguments (fun i=>c i • v i) r ξ)*(actualDirectionalSignProduct (fun j=>b j • u j)).value ξ=
    ∑i∈({()}:Finset Unit),a*m.value ξ
  rw [Finset.sum_singleton,hV,hU]
  change _=a*((psiReflectPacket Ψ (fun i=>decide (0≤c i)) hΨ) (actualPsiArguments v (fun i=>|c i| *r i) ξ)*(actualDirectionalSignProduct u).value ξ)
  rw [psiReflectPacket_apply]
  ring

theorem actual_augmentedPsi_scaled_le {n s q:ℕ}{α:Type*}(Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ)
    (E:Finset α)(v w:α→Fin s→Ambient (n+1))(u U:α→Fin q→Ambient (n+1))
    (c:α→Fin s→ℝ)(b:α→Fin q→ℝ)
    (hv:∀z∈E,∀i,v z i=c z i • w z i)(hu:∀z∈E,∀i,u z i=b z i • U z i)(f:AmbientL2 (n+1)):
    ∀ᵐx:Ambient (n+1)∂volume,augmentedPsiMaxRat Ψ E v u f x≤
       ⨆p:Fin s→Bool,augmentedPsiMaxRat (psiReflectPacket Ψ p hΨ) E w U f x:=by
  have hAll:∀ᵐx:Ambient (n+1)∂volume,∀z∈E,∀r:Fin s→ℚ,(∀i,0<r i)→
      ENNReal.ofReal ‖actualBoundedMultiplier (actualAugmentedPsiSymbol Ψ (v z) (u z) (fun i=>(r i:ℝ))) f x‖≤
        ⨆p:Fin s→Bool,augmentedPsiMaxRat (psiReflectPacket Ψ p hΨ) E w U f x:=by
    apply (ae_ball_iff E.finite_toSet.countable).mpr;intro z hz
    apply ae_all_iff.mpr;intro r
    by_cases hr:∀i,0<r i
    · let p:=fun i=>decide (0≤c z i)
      let t:=fun i=>|c z i| *(r i:ℝ)
      let a:=∏i:Fin q,actualComplexSign (b z i)
      let g:=actualBoundedMultiplier (actualAugmentedPsiSymbol (psiReflectPacket Ψ p hΨ) (w z) (U z) t) f
      have hEq:actualBoundedMultiplier (actualAugmentedPsiSymbol Ψ (v z) (u z) (fun i=>(r i:ℝ))) f=a • g:=by
        rw [funext (hv z hz),funext (hu z hz)]
        exact actual_augmentedPsi_scaled_multiplier Ψ hΨ (w z) (U z) (c z) (b z) _ (fun i=>by exact_mod_cast (hr i).le) f
      have ha:‖a‖≤1:=by
        unfold a
        rw [norm_prod]
        simpa using Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _=>norm_nonneg (actualComplexSign (b z i))) (fun i _=>actualComplexSign_norm (b z i))
      have ht:∀i,0≤t i:=fun i=>mul_nonneg (abs_nonneg _) (by exact_mod_cast (hr i).le)
      filter_upwards [Lp.coeFn_smul a g,actual_augmentedPsi_radius_nonneg_le (psiReflectPacket Ψ p hΨ) E w U f hz t ht] with x hx hL hR
      rw [hEq,hx]
      apply (ENNReal.ofReal_le_ofReal _).trans (hL.trans (le_iSup (fun p=>augmentedPsiMaxRat (psiReflectPacket Ψ p hΨ) E w U f x) p))
      change ‖a • g x‖≤‖g x‖
      rw [norm_smul]
      simpa using mul_le_mul_of_nonneg_right ha (norm_nonneg (g x))
    · filter_upwards [] with x hx;exact (hr hx).elim
  filter_upwards [hAll] with x hx
  unfold augmentedPsiMaxRat
  exact iSup_le (fun z=>iSup_le (fun hz=>iSup_le (fun r=>iSup_le (fun hr=>hx z hz r hr))))

end
end R604
