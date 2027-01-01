module
public import R604.ActualUniformOperatorFamily

@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap Topology
noncomputable section

theorem packetPhysicalKernel_integrable {n d:ℕ}(L:Ambient d→L[ℝ] Ambient n)
    (K:AmbientPacket d)(p:AmbientPacket n)(x:Ambient n):
    Integrable (fun t=>K t*p (x-L t)):=by
  apply (K.integrable.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 p)).mono'
  · exact (show Continuous (fun t=>K t*p (x-L t)) by fun_prop).aestronglyMeasurable
  · filter_upwards [] with t
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ p (x-L t)) (norm_nonneg (K t))).trans_eq (mul_comm _ _)

theorem alternativePhysicalSum_sub {n s d K:ℕ}(I:Fin K→Fin s→Finset (Fin d))
    (J:Fin d→Fin K)(B:ℝ)(hB:1≤B)(w:Fin d→Ambient n)(c:Fin d→ℝ)
    (p q:AmbientPacket n)(x:Ambient n):
    alternativePhysicalSum I J B hB w c (p-q) x=
      alternativePhysicalSum I J B hB w c p x-alternativePhysicalSum I J B hB w c q x:=by
  unfold alternativePhysicalSum
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  rw [←mul_sub]
  congr 1
  simp only [SchwartzMap.sub_apply,mul_sub]
  exact integral_sub (packetPhysicalKernel_integrable _ _ _ _) (packetPhysicalKernel_integrable _ _ _ _)

set_option maxHeartbeats 1000000 in
/-- Literal uniformly valid same-label finite-expansion comparison.
All (even uncountably many) original radius vectors have a single
full-measure density-limit representative; the flattened comparison
group remains independent-radius and the coefficient bound is
polynomial in the original B. -/
theorem actual_alternative_substitution_all_radii (n s d K:ℕ):
    ∃N:ℕ,∃C:ℝ,0<C∧∀{ι:Type*}(E:Finset ι)
      (I:ι→Fin K→Fin s→Finset (Fin d))(J:ι→Fin d→Fin K)
      (B:ℝ)(hB:1≤B)(w:ι→Fin d→Ambient (n+1))
      (c:ι→(Fin s→ℝ)→Fin d→ℝ)(f:AmbientL2 (n+1)),
      ∃R:({z // z∈E})→(Fin s→ℝ)→Ambient (n+1)→ℂ,
        (∀(z:{z // z∈E}) r,(actualBoundedMultiplier (actualAlternativeOperator (I z) (J z) B hB (w z) (c z r)) f:
          Ambient (n+1)→ℂ)=ᵐ[volume] R z r)∧
        ∀ᵐx:Ambient (n+1)∂volume,∀(z:{z // z∈E}) r,
          ENNReal.ofReal ‖R z r x‖≤ENNReal.ofReal (C*B^N)*groupMaximal E w f x:=by
  obtain ⟨N,C,hC,H⟩:=alternativePhysicalSum_majorant (n+1) s d K
  refine ⟨N,C,hC,fun E I J B hB w c f=>?_⟩
  let α:=({z // z∈E})×(Fin s→ℝ)
  let A:α→AmbientL2 (n+1)→L[ℂ] AmbientL2 (n+1):=
    fun z=>actualBoundedMultiplierCLM (actualAlternativeOperator (I z.1) (J z.1) B hB
      (w z.1) (c z.1 z.2))
  let U:α→AmbientPacket (n+1)→Ambient (n+1)→ℂ:=
    fun z=>alternativePhysicalSum (I z.1) (J z.1) B hB (w z.1) (c z.1 z.2)
  have hRep:∀a p,(A a (p.toLp 2):Ambient (n+1)→ℂ)=ᵐ[volume]U a p:=
    fun a p=>actualAlternativeOperator_physical _ _ _ _ _ _ _
  have hLin:∀a p q x,U a (p-q) x=U a p x-U a q x:=
    fun a p q x=>alternativePhysicalSum_sub _ _ _ _ _ _ _ _ _
  have hBound:∀a p x,ENNReal.ofReal ‖U a p x‖≤ENNReal.ofReal (C*B^N)*groupMaximal E w p x:=by
    intro a p x
    exact (H (I a.1) (J a.1) B hB (w a.1) (c a.1 a.2) p x).trans
      (mul_le_mul' le_rfl (groupMaximal_singleton_le E w a.1.property p x))
  obtain ⟨p,hp,R,hR,hAll⟩:=actual_uniform_group_family E w A U (ENNReal.ofReal (C*B^N))
    ENNReal.ofReal_ne_top hRep hLin hBound f
  refine ⟨fun z r=>R (z,r),fun z r=>hR (z,r),?_⟩
  filter_upwards [hAll] with x hx
  exact fun z r=>(hx (z,r)).2

end
end R604
