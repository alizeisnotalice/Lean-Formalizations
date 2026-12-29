module
public import R532.ActualAdjointEndpoint
public import R532.ActualDeletionLebesgue
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

/-- Actual Hilbert adjoints for the finite-annulus operators, with
exactly the original two hypotheses: the second restricted endpoint
and the selected-time TT-star kernel. The scale, exponent relations
and the common time selection are part of the actual data. -/
structure ActualTimeFamily where
  B:ℕ→ActualL2Operator
  K:ℕ→ℝ→ℝ→ℂ
  T:ℝ→ℝ
  a:ℕ→ℝ
  c:ℝ
  C:ℝ
  rho:ℝ
  lam:ℝ
  M:ℝ
  C₁:ℝ
  p:ℝ
  p₁:ℝ
  θ:ℝ
  s:ℝ
  s₀:ℝ
  s₁:ℝ
  v₁:ℝ
  hT:Measurable T
  ha:∀j,0<a j
  hc:0<c
  hC:0<C
  hρ:0<rho
  hLam:1<lam
  hStep:∀j,lam*a j≤a (j+1)
  hM:0≤M
  hC₁:0≤C₁
  hp:1<p
  hp₁:0<p₁
  hθ:0<θ
  hθ1:θ<1
  hpRel:p⁻¹=θ/2+(1-θ)/p₁
  hs:s=θ*s₀+(1-θ)*s₁
  hv₁:0≤v₁
  kernel:∀j x y,x≠y→‖K j x y‖≤M*actualQuadraticEnvelope T (a j) c C ((2:ℝ)^j) rho x y
  repr:∀j,ActualTTstarRepresentation (B j) ((2:ℝ)^j) s s₀ (K j)
  endpoint:∀j,ActualEndpointAdjointBound (B j) ((2:ℝ)^j) s s₁ p₁ v₁ C₁

namespace ActualTimeFamily

def v (F:ActualTimeFamily):ℝ:=F.θ*3/4+(1-F.θ)*F.v₁

def e (F:ActualTimeFamily):ℝ:=F.θ/4

def constant (F:ActualTimeFamily):ℝ:=
  max 1 ((Real.sqrt (F.M*(9+actualRemainderConstant F.rho)))^F.θ*F.C₁^(1-F.θ))

theorem v_pos (F:ActualTimeFamily):0<F.v:=by
  unfold v
  linarith only [F.hθ,mul_nonneg (sub_nonneg.mpr F.hθ1.le) F.hv₁]

theorem e_pos (F:ActualTimeFamily):0<F.e:=div_pos F.hθ (by norm_num)

theorem e_lt_one (F:ActualTimeFamily):F.e<1:=by unfold e;linarith [F.hθ1]

theorem constant_pos (F:ActualTimeFamily):0<F.constant:=zero_lt_one.trans_le (le_max_left _ _)

def adjointENorm (F:ActualTimeFamily)(u:ActualL2)(j:ℕ):ℝ≥0∞:=
  eLpNorm' ((F.B j).adjoint u:ℝ→ℂ) F.p volume

def normalized (F:ActualTimeFamily)(u:ActualL2)(L:ℝ)(j:ℕ):ℝ:=
  (F.adjointENorm u j).toReal/(F.constant*L^F.v)

theorem full (F:ActualTimeFamily)
    (E:Set ℝ)(hE:MeasurableSet E)(hV:volume E≠⊤)(h:ℝ→ℂ)(hh:ActualSupportedTest E h):
    let u:ActualL2:=(actualSupportedTest_memLp hh hE hV).toLp h
    ∀j,F.adjointENorm u j≤ENNReal.ofReal (F.constant*(volume E).toReal^F.v):=by
  intro u j
  by_cases h0:volume E=0
  · have hu:u=0:=actualSupportedTest_Lp_zero hh hE h0
    unfold adjointENorm
    rw [hu,map_zero,eLpNorm'_congr_ae (Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=volume)),eLpNorm'_zero (zero_lt_one.trans F.hp)]
    exact bot_le
  let L:ℝ:=(volume E).toReal
  have hL:0<L:=ENNReal.toReal_pos h0 hV
  have hVol:volume E≤ENNReal.ofReal L:=(ENNReal.ofReal_toReal hV).symm.le
  have H:=actualAdjoint_full_bound (F.B j) F.hT (show 0<(2:ℝ)^j by positivity) F.hρ F.hM
    (zero_lt_one.trans F.hp) F.hp₁ F.hθ F.hθ1 F.hpRel F.hs F.hv₁ F.hC₁ hL
    (F.K j) (F.kernel j) (F.repr j) (F.endpoint j) E hE hV hVol h hh
  refine H.trans (ENNReal.ofReal_le_ofReal ?_)
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL.le _)
  refine le_trans ?_ (le_max_right _ _)
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg F.hC₁ _)
  apply Real.rpow_le_rpow (Real.sqrt_nonneg _) _ F.hθ.le
  apply Real.sqrt_le_sqrt
  exact mul_le_mul_of_nonneg_left (by linarith) F.hM

theorem survivor (F:ActualTimeFamily)
    (E:Set ℝ)(hE:MeasurableSet E)(hV:volume E≠⊤){L δ:ℝ}
    (hL:0<L)(hVol:volume E≤ENNReal.ofReal L)(hδ:0<δ)(hδ1:δ<1/8)
    (h:ℝ→ℂ)(hh:ActualSupportedTest E h)(j:ℕ)
    (hRow:∀x∈E,volume {y|y∈E∧F.c*δ*(L*F.a j)≤|F.T y-F.T x|∧|F.T y-F.T x|≤F.C*δ⁻¹*(L*F.a j)}≤ENNReal.ofReal (δ*L)):
    let u:ActualL2:=(actualSupportedTest_memLp hh hE hV).toLp h
    F.adjointENorm u j≤ENNReal.ofReal (F.constant*L^F.v*(δ^F.e+(actualCriticalScale L j)^F.e)):=by
  intro u
  have H:=actualAdjoint_survivor_bound (F.B j) F.hT (F.ha j) F.hc F.hC (show 0<(2:ℝ)^j by positivity)
    F.hρ F.hM (zero_lt_one.trans F.hp) F.hp₁ F.hθ F.hθ1 F.hpRel F.hs F.hv₁ F.hC₁
    hL hδ hδ1 (F.K j) (F.kernel j) (F.repr j) (F.endpoint j) E hE hV hVol hRow h hh
  have hv:=actualCriticalScale_nonneg hL j
  have hPow:((δ^(1/4:ℝ)+(actualCriticalScale L j)^(1/4:ℝ))^F.θ)≤
      δ^F.e+(actualCriticalScale L j)^F.e:=by
    refine (Real.rpow_add_le_add_rpow (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg hv _) F.hθ.le F.hθ1.le).trans_eq ?_
    rw [←Real.rpow_mul hδ.le,←Real.rpow_mul hv]
    unfold e
    ring_nf
  refine H.trans (ENNReal.ofReal_le_ofReal ?_)
  change _≤F.constant*L^F.v*(δ^F.e+(actualCriticalScale L j)^F.e)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hPow (by have h:=F.constant_pos;positivity))
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg hv _)) _)
  apply mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hL.le _)

theorem normalized_full (F:ActualTimeFamily)
    (E:Set ℝ)(hE:MeasurableSet E)(hV0:volume E≠0)(hV:volume E≠⊤)(h:ℝ→ℂ)(hh:ActualSupportedTest E h):
    let L:ℝ:=(volume E).toReal
    let u:ActualL2:=(actualSupportedTest_memLp hh hE hV).toLp h
    (∀j,0≤F.normalized u L j∧F.normalized u L j≤1)∧
      ∀j,F.adjointENorm u j≠⊤:=by
  intro L u
  have hL:0<L:=ENNReal.toReal_pos hV0 hV
  have hD:0<F.constant*L^F.v:=mul_pos F.constant_pos (Real.rpow_pos_of_pos hL _)
  have H:=F.full E hE hV h hh
  refine ⟨fun j=>⟨div_nonneg ENNReal.toReal_nonneg hD.le,?_⟩,
    fun j=>ne_top_of_le_ne_top ENNReal.ofReal_ne_top (H j)⟩
  apply (div_le_iff₀ hD).2
  rw [one_mul]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (H j)).trans_eq (ENNReal.toReal_ofReal hD.le)

theorem normalized_deletion (F:ActualTimeFamily)
    (E:Set ℝ)(hE:MeasurableSet E)(hV0:volume E≠0)(hV:volume E≠⊤)(h:ℝ→ℂ)(hh:ActualSupportedTest E h)
    {δ:ℝ}(hδ:0<δ)(hδ1:δ<1/8)(S:ℕ→Set ℝ)
    (hS:∀j,MeasurableSet (S j))(hSE:∀j,S j⊆E)
    (hRow:∀j x,x∈E\S j→
      volume {y|y∈E\S j∧F.c*δ*((volume E).toReal*F.a j)≤|F.T y-F.T x|∧
        |F.T y-F.T x|≤F.C*δ⁻¹*((volume E).toReal*F.a j)}≤ENNReal.ofReal (δ*(volume E).toReal)):
    let L:ℝ:=(volume E).toReal
    let u:ActualL2:=(actualSupportedTest_memLp hh hE hV).toLp h
    ∀j,F.normalized u L j≤δ^F.e+(actualCriticalScale L j)^F.e+((volume (S j)).toReal/L)^F.v:=by
  intro L u j
  have hL:0<L:=ENNReal.toReal_pos hV0 hV
  have hVol:volume E=ENNReal.ofReal L:=(ENNReal.ofReal_toReal hV).symm
  let H:=E\S j
  let h₀:=H.indicator h
  let h₁:=(S j).indicator h
  have hH:MeasurableSet H:=hE.diff (hS j)
  have hvH:volume H≠⊤:=ne_top_of_le_ne_top hV (measure_mono diff_subset)
  have hvS:volume (S j)≠⊤:=ne_top_of_le_ne_top hV (measure_mono (hSE j))
  have hh₀:ActualSupportedTest H h₀:=actualSupportedTest_diff hh hE (hS j)
  have hh₁:ActualSupportedTest (S j) h₁:=actualSupportedTest_indicator hh (hS j) (hSE j)
  let u₀:ActualL2:=(actualSupportedTest_memLp hh₀ hH hvH).toLp h₀
  let u₁:ActualL2:=(actualSupportedTest_memLp hh₁ (hS j) hvS).toLp h₁
  have h₀N:=F.survivor H hH hvH hL ((measure_mono diff_subset).trans hVol.le) hδ hδ1 h₀ hh₀ j (hRow j)
  have h₁N:=F.full (S j) (hS j) hvS h₁ hh₁ j
  have hSplit:F.adjointENorm u j≤F.adjointENorm u₀ j+F.adjointENorm u₁ j:=
    actualAdjoint_split hh hE (hS j) (hSE j) hV (F.B j) F.hp.le
  have h:=hSplit.trans (add_le_add h₀N h₁N)
  let A:=F.constant*L^F.v
  let a:=δ^F.e+(actualCriticalScale L j)^F.e
  let b:ℝ:=(volume (S j)).toReal
  have hA:0<A:=mul_pos F.constant_pos (Real.rpow_pos_of_pos hL _)
  have ha:0≤a:=add_nonneg (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg (actualCriticalScale_nonneg hL j) _)
  have hb:0≤b:=ENNReal.toReal_nonneg
  have he:F.adjointENorm u j≤ENNReal.ofReal (A*a+F.constant*b^F.v):=by
    exact h.trans_eq (ENNReal.ofReal_add (mul_nonneg hA.le ha)
      (mul_nonneg F.constant_pos.le (Real.rpow_nonneg hb _))).symm
  have he':(F.adjointENorm u j).toReal≤A*a+F.constant*b^F.v:=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal
      (add_nonneg (mul_nonneg hA.le ha) (mul_nonneg F.constant_pos.le (Real.rpow_nonneg hb _))))
  unfold normalized
  refine (div_le_div_of_nonneg_right he' hA.le).trans_eq ?_
  change (A*a+F.constant*b^F.v)/A=a+(b/L)^F.v
  rw [Real.div_rpow hb hL.le]
  dsimp [A]
  field_simp [F.constant_pos.ne',(Real.rpow_pos_of_pos hL F.v).ne']
  <;> ring

end ActualTimeFamily
end
end R532
