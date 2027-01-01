module
public import R604.ActualConflictSharedProjection

@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section

theorem groupMaximal_image_labels {n s:ℕ}{α β:Type*}[DecidableEq β](E:Finset α)(t:α→β)
    (v:α→Fin s→Ambient n)(w:β→Fin s→Ambient n)(h:∀z∈E,v z=w (t z))
    (f:Ambient n→ℂ)(x:Ambient n):
    groupMaximal E v f x=groupMaximal (E.image t) w f x:=by
  unfold groupMaximal
  apply le_antisymm
  · apply iSup_le;intro z
    apply iSup_le;intro hz
    rw [h z hz]
    exact le_iSup_of_le (t z) (le_iSup_of_le (Finset.mem_image_of_mem t hz) le_rfl)
  · apply iSup_le;intro u
    apply iSup_le;intro hu
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hu
    rw [←h z hz]
    exact le_iSup_of_le z (le_iSup_of_le hz le_rfl)

/-- Actual single comparison group lying on a prepared one-dimensional
family; repeated original labels over the same y do not change the
operator at all. -/
structure PreparedCurveLabels (n s:ℕ)(α:Type*)(E:Finset α)(v:α→Fin s→Ambient n) where
  a:ℝ
  c:ℝ
  hac:a<c
  D:Fin s→FiberChainData n a c
  t:α→ℝ
  ht:∀z∈E,t z∈Ioo a c
  eq:∀z∈E,v z=curveDirections D (t z)

theorem preparedCurveLabels_bound (n s:ℕ):
    ∃C:ℝ≥0∞,C≠⊤∧∀{α:Type*}(E:Finset α)(v:α→Fin s→Ambient (n+1))
      (D:PreparedCurveLabels (n+1) s α E v)(f:AmbientL2 (n+1)),
      (∫⁻x,(groupMaximal E v f x)^2∂volume)≤C*(ENNReal.ofReal (Real.log (2+E.card)))^2*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨C,hC,H⟩:=actual_prepared_curve_log_square n s
  refine ⟨C,hC,fun E v D f=>?_⟩
  simp_rw [groupMaximal_image_labels E D.t v _ D.eq f]
  have hT:∀u∈E.image D.t,u∈Ioo D.a D.c:=by
    intro u hu
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hu
    exact D.ht z hz
  have HH:=H D.D D.hac (E.image D.t) hT f
  have hCard:(E.image D.t).card≤E.card:=Finset.card_image_le
  have hReal:Real.log (2+((E.image D.t).card:ℝ))≤Real.log (2+(E.card:ℝ)):=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_left hCard 2)
  exact HH.trans (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hReal) 2)) le_rfl)

def comparisonDifferenceMax {n s d₁ d₂ K₁ K₂:ℕ}{α:Type*}{v:α→Fin s→Ambient n}
    (F:ActualComparisonFamily n s d₁ K₁ α v)(G:ActualComparisonFamily n s d₂ K₂ α v)
    (E:Finset α)(f:AmbientL2 n)(x:Ambient n):ℝ≥0∞:=
  ⨆z∈E,⨆r:Fin s→ℚ,⨆(_:∀i,0<r i),ENNReal.ofReal ‖comparisonDifference F G z r f x‖

theorem comparisonDifferenceMax_measurable {n s d₁ d₂ K₁ K₂:ℕ}{α:Type*}{v:α→Fin s→Ambient n}
    (F:ActualComparisonFamily n s d₁ K₁ α v)(G:ActualComparisonFamily n s d₂ K₂ α v)
    (E:Finset α)(f:AmbientL2 n):Measurable (comparisonDifferenceMax F G E f):=by
  unfold comparisonDifferenceMax
  apply Measurable.biSup (E:Set α) E.finite_toSet.countable
  intro z hz
  apply Measurable.iSup;intro r
  apply Measurable.iSup;intro hr
  exact (Lp.stronglyMeasurable _).measurable.norm.ennreal_ofReal

theorem comparisonDifferenceMax_shared {n s d₁ d₂ K₁ K₂:ℕ}{α:Type*}{v:α→Fin s→Ambient n}
    (F:ActualComparisonFamily n s d₁ K₁ α v)(G:ActualComparisonFamily n s d₂ K₂ α v)
    (E:Finset α)(f:AmbientL2 n)(S:Set (Ambient n))(hS:MeasurableSet S)
    (hF:∀z∈E,F.bad z⊆S)(hG:∀z∈E,G.bad z⊆S):
    ∀x,comparisonDifferenceMax F G E f x=
      comparisonDifferenceMax F G E (actualFrequencyProjection n S hS f) x:=by
  intro x
  unfold comparisonDifferenceMax
  apply iSup_congr
  intro z
  apply iSup_congr
  intro hz
  apply iSup_congr
  intro r
  rw [comparisonDifference_shared F G z r f S hS (hF z hz) (hG z hz)]

theorem comparisonDifferenceMax_le {n s d₁ d₂ K₁ K₂:ℕ}{α:Type*}{v:α→Fin s→Ambient n}
    (F:ActualComparisonFamily n s d₁ K₁ α v)(G:ActualComparisonFamily n s d₂ K₂ α v)
    (E:Finset α)(f:AmbientL2 n):
    ∀ᵐx:Ambient n∂volume,comparisonDifferenceMax F G E f x≤F.maxRat E f x+G.maxRat E f x:=by
  have H:∀ᵐx:Ambient n∂volume,∀z∈E,∀r:Fin s→ℚ,comparisonDifference F G z r f x=
      actualBoundedMultiplier (G.op z r) f x-actualBoundedMultiplier (F.op z r) f x:=
    (ae_ball_iff E.finite_toSet.countable).mpr (fun z _=>ae_all_iff.mpr (fun r=>Lp.coeFn_sub _ _))
  filter_upwards [H] with x hx
  unfold comparisonDifferenceMax
  apply iSup_le;intro z
  apply iSup_le;intro hz
  apply iSup_le;intro r
  apply iSup_le;intro hr
  rw [hx z hz r]
  have h:=ENNReal.ofReal_le_ofReal (norm_sub_le (actualBoundedMultiplier (G.op z r) f x) (actualBoundedMultiplier (F.op z r) f x))
  rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),add_comm] at h
  apply h.trans
  unfold ActualComparisonFamily.maxRat
  exact add_le_add
    (le_iSup_of_le z (le_iSup_of_le hz (le_iSup_of_le r (le_iSup_of_le hr le_rfl))))
    (le_iSup_of_le z (le_iSup_of_le hz (le_iSup_of_le r (le_iSup_of_le hr le_rfl))))

end
end R604
