module
public import R604.ActualSamplingMassMeasurable

@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter FourierTransform
open scoped ENNReal FourierTransform InnerProductSpace
noncomputable section

/-- Literal finite-alternative comparison data for each original
label and radius vector. Geometry supplies expansions and the
actual good-frequency condition, not an assumed norm bound. -/
structure ActualComparisonFamily (n s d K:ℕ) (α:Type*) (v:α→Fin s→Ambient n) where
  w:α→Fin d→Ambient n
  I:α→Fin K→Fin s→Finset (Fin d)
  J:α→Fin d→Fin K
  coeff:α→(Fin s→ℚ)→Fin d→ℝ
  B:ℝ
  hB:1≤B
  bad:α→Set (Ambient n)
  bad_meas:∀z,MeasurableSet (bad z)
  part:∀z σ i j,j∈I z σ i→J z j=σ
  expansion:∀z (r:Fin s→ℚ) σ i,(r i:ℝ) • v z i=∑j∈I z σ i,coeff z r j • w z j
  good:∀z (r:Fin s→ℚ),∀ᵐξ:Ambient n∂volume,ξ∉bad z→
      ∃σ:Fin K,∀j:Fin d,J z j=σ→∃i:Fin s,
        |coeff z r j*⟪ξ,w z j⟫_ℝ|≤B*|(r i:ℝ)*⟪ξ,v z i⟫_ℝ|

def ActualComparisonFamily.op {n s d K:ℕ} {α:Type*} {v:α→Fin s→Ambient n}
    (F:ActualComparisonFamily n s d K α v) (z:α) (r:Fin s→ℚ):BoundedFrequencySymbol n:=
  actualAlternativeOperator (F.I z) (F.J z) F.B F.hB (F.w z) (F.coeff z r)

def ActualComparisonFamily.proj {n s d K:ℕ} {α:Type*} {v:α→Fin s→Ambient n}
    (F:ActualComparisonFamily n s d K α v) (z:α) (f:AmbientL2 n):AmbientL2 n:=
  actualFrequencyProjection n (F.bad z) (F.bad_meas z) f

def ActualComparisonFamily.err {n s d K:ℕ} {α:Type*} {v:α→Fin s→Ambient n}
    (F:ActualComparisonFamily n s d K α v) (z:α) (r:Fin s→ℚ) (f:AmbientL2 n):AmbientL2 n:=
  actualBoundedMultiplier (actualSmoothGroupSymbol (v z) (fun i=>(r i:ℝ))) f-
    actualBoundedMultiplier (F.op z r) f

theorem ActualComparisonFamily.err_projected {n s d K:ℕ} {α:Type*} {v:α→Fin s→Ambient n}
    (F:ActualComparisonFamily n s d K α v) (z:α) (r:Fin s→ℚ) (f:AmbientL2 n):
    F.err z r f=F.err z r (F.proj z f):=by
  have H:=actualAlternative_good_projection (F.I z) (F.J z) F.B F.hB (F.w z) (F.coeff z r)
    (v z) (fun i=>(r i:ℝ)) (F.bad z) (F.bad_meas z) (F.part z) (F.expansion z r) (F.good z r) f
  unfold ActualComparisonFamily.err ActualComparisonFamily.op ActualComparisonFamily.proj
  dsimp only at H
  rw [H]
  abel

def ActualComparisonFamily.maxRat {n s d K:ℕ} {α:Type*} {v:α→Fin s→Ambient n}
    (F:ActualComparisonFamily n s d K α v) (E:Finset α) (f:AmbientL2 n) (x:Ambient n):ℝ≥0∞:=
  ⨆z∈E,⨆r:Fin s→ℚ,⨆(_:∀i,0<r i),ENNReal.ofReal ‖actualBoundedMultiplier (F.op z r) f x‖

def ActualComparisonFamily.errMaxRat {n s d K:ℕ} {α:Type*} {v:α→Fin s→Ambient n}
    (F:ActualComparisonFamily n s d K α v) (E:Finset α) (f:AmbientL2 n) (x:Ambient n):ℝ≥0∞:=
  ⨆z∈E,⨆r:Fin s→ℚ,⨆(_:∀i,0<r i),ENNReal.ofReal ‖F.err z r f x‖

theorem ActualComparisonFamily.maxRat_measurable {n s d K:ℕ} {α:Type*} {v:α→Fin s→Ambient n}
    (F:ActualComparisonFamily n s d K α v) (E:Finset α) (f:AmbientL2 n):
    Measurable (F.maxRat E f):=by
  unfold ActualComparisonFamily.maxRat
  apply Measurable.biSup (E:Set α) E.finite_toSet.countable
  intro z hz
  apply Measurable.iSup;intro r
  apply Measurable.iSup;intro hr
  exact (Lp.stronglyMeasurable _).measurable.norm.ennreal_ofReal

theorem ActualComparisonFamily.errMaxRat_measurable {n s d K:ℕ} {α:Type*} {v:α→Fin s→Ambient n}
    (F:ActualComparisonFamily n s d K α v) (E:Finset α) (f:AmbientL2 n):
    Measurable (F.errMaxRat E f):=by
  unfold ActualComparisonFamily.errMaxRat
  apply Measurable.biSup (E:Set α) E.finite_toSet.countable
  intro z hz
  apply Measurable.iSup;intro r
  apply Measurable.iSup;intro hr
  exact (Lp.stronglyMeasurable _).measurable.norm.ennreal_ofReal

theorem actualComparisonFamily_pointwise (n s d K:ℕ):
    ∃N:ℕ,∃C:ℝ,0<C∧∀{α:Type*}{v:α→Fin s→Ambient (n+1)}
      (F:ActualComparisonFamily (n+1) s d K α v) (E:Finset α) (f:AmbientL2 (n+1)),
      ∀ᵐx:Ambient (n+1)∂volume,F.maxRat E f x≤ENNReal.ofReal (C*F.B^N)*groupMaximal E F.w f x:=by
  obtain ⟨N,C,hC,H⟩:=actualAlternative_L2_upper n s d K
  refine ⟨N,C,hC,fun F E f=>?_⟩
  have hAll:∀ᵐx:Ambient (n+1)∂volume,∀z∈E,∀r:Fin s→ℚ,
    ENNReal.ofReal ‖actualBoundedMultiplier (F.op z r) f x‖≤
      ENNReal.ofReal (C*F.B^N)*groupMaximal ({()}:Finset Unit) (fun _=>F.w z) f x:=
    (ae_ball_iff E.finite_toSet.countable).mpr (fun z _=>ae_all_iff.mpr (fun r=>H (F.I z) (F.J z) F.B F.hB (F.w z) (F.coeff z r) f))
  filter_upwards [hAll] with x hx
  unfold ActualComparisonFamily.maxRat
  apply iSup_le;intro z
  apply iSup_le;intro hz
  apply iSup_le;intro r
  apply iSup_le;intro hr
  exact (hx z hz r).trans (mul_le_mul' le_rfl (groupMaximal_singleton_le E F.w hz f x))

theorem actualComparisonFamily_original_le {n s d K:ℕ} {α:Type*} {v:α→Fin s→Ambient n}
    (F:ActualComparisonFamily n s d K α v) (E:Finset α) (f:AmbientL2 n):
    ∀ᵐx:Ambient n∂volume,smoothGroupMaxRat E v f x≤F.maxRat E f x+F.errMaxRat E f x:=by
  have hAll:∀ᵐx:Ambient n∂volume,∀z∈E,∀r:Fin s→ℚ,
    F.err z r f x=actualBoundedMultiplier (actualSmoothGroupSymbol (v z) (fun i=>(r i:ℝ))) f x-
      actualBoundedMultiplier (F.op z r) f x:=
    (ae_ball_iff E.finite_toSet.countable).mpr (fun z _=>ae_all_iff.mpr (fun r=>Lp.coeFn_sub _ _))
  filter_upwards [hAll] with x hx
  unfold smoothGroupMaxRat
  apply iSup_le;intro z
  apply iSup_le;intro hz
  apply iSup_le;intro r
  apply iSup_le;intro hr
  have hOrig:actualBoundedMultiplier (actualSmoothGroupSymbol (v z) (fun i=>(r i:ℝ))) f x=
      actualBoundedMultiplier (F.op z r) f x+F.err z r f x:=by rw [hx z hz r];abel
  rw [hOrig]
  have H:ENNReal.ofReal ‖actualBoundedMultiplier (F.op z r) f x+F.err z r f x‖≤
      ENNReal.ofReal ‖actualBoundedMultiplier (F.op z r) f x‖+ENNReal.ofReal ‖F.err z r f x‖:=by
    rw [←ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)
  apply H.trans
  unfold ActualComparisonFamily.maxRat ActualComparisonFamily.errMaxRat
  exact add_le_add
    (le_iSup_of_le z (le_iSup_of_le hz (le_iSup_of_le r (le_iSup (fun _ : ∀i,0<r i=>ENNReal.ofReal ‖actualBoundedMultiplier (F.op z r) f x‖) hr))))
    (le_iSup_of_le z (le_iSup_of_le hz (le_iSup_of_le r (le_iSup (fun _ : ∀i,0<r i=>ENNReal.ofReal ‖F.err z r f x‖) hr))))

end
end R604
