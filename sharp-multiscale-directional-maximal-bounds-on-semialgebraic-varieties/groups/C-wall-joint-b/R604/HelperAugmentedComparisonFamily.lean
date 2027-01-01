module
public import R604.ActualSamplingMassMeasurable
public import R604.HelperAugmentedGeneralCurve

@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter FourierTransform
open scoped ENNReal FourierTransform InnerProductSpace
noncomputable section

/-- Literal finite-alternative comparison data for each original
label and radius vector. Geometry supplies expansions and the
actual good-frequency condition, not an assumed norm bound. -/
structure ActualAugmentedComparisonFamily (n s q d K:ℕ) (α:Type*) (v:α→Fin s→Ambient n) (u:α→Fin q→Ambient n) where
  Ψ:AmbientPacket s
  hΨ:JointPsiUnitSupport Ψ
  signAt:α→Fin q→Ambient n
  w:α→Fin d→Ambient n
  I:α→Fin K→Fin s→Finset (Fin d)
  J:α→Fin d→Fin K
  coeff:α→(Fin s→ℚ)→Fin d→ℝ
  B:ℝ
  hB:1≤B
  bad:α→Set (Ambient n)
  bad_meas:∀z,MeasurableSet (bad z)
  signGood:∀z,∀ᵐξ:Ambient n∂volume,ξ∉bad z→∀i,actualComplexSign ⟪ξ,u z i⟫_ℝ=actualComplexSign ⟪ξ,signAt z i⟫_ℝ
  part:∀z σ i j,j∈I z σ i→J z j=σ
  expansion:∀z (r:Fin s→ℚ) σ i,(r i:ℝ) • v z i=∑j∈I z σ i,coeff z r j • w z j
  good:∀z (r:Fin s→ℚ),∀ᵐξ:Ambient n∂volume,ξ∉bad z→
      ∃σ:Fin K,∀j:Fin d,J z j=σ→∃i:Fin s,
        |coeff z r j*⟪ξ,w z j⟫_ℝ|≤B*|(r i:ℝ)*⟪ξ,v z i⟫_ℝ|

def ActualAugmentedComparisonFamily.op {n s q d K:ℕ} {α:Type*} {v:α→Fin s→Ambient n}{u:α→Fin q→Ambient n}
    (F:ActualAugmentedComparisonFamily n s q d K α v u) (z:α) (r:Fin s→ℚ):BoundedFrequencySymbol n:=
  (jointPsiAlternativeOp F.Ψ (F.I z) (F.J z) F.B F.hB (F.w z) (F.coeff z r)).mul (actualDirectionalSignProduct (F.signAt z))

def ActualAugmentedComparisonFamily.proj {n s q d K:ℕ} {α:Type*} {v:α→Fin s→Ambient n}{u:α→Fin q→Ambient n}
    (F:ActualAugmentedComparisonFamily n s q d K α v u) (z:α) (f:AmbientL2 n):AmbientL2 n:=
  actualFrequencyProjection n (F.bad z) (F.bad_meas z) f

def ActualAugmentedComparisonFamily.err {n s q d K:ℕ} {α:Type*} {v:α→Fin s→Ambient n}{u:α→Fin q→Ambient n}
    (F:ActualAugmentedComparisonFamily n s q d K α v u) (z:α) (r:Fin s→ℚ) (f:AmbientL2 n):AmbientL2 n:=
  actualBoundedMultiplier (actualAugmentedPsiSymbol F.Ψ (v z) (u z) (fun i=>(r i:ℝ))) f-
    actualBoundedMultiplier (F.op z r) f

theorem ActualAugmentedComparisonFamily.err_projected {n s q d K:ℕ} {α:Type*} {v:α→Fin s→Ambient n}{u:α→Fin q→Ambient n}
    (F:ActualAugmentedComparisonFamily n s q d K α v u) (z:α) (r:Fin s→ℚ) (f:AmbientL2 n):
    F.err z r f=F.err z r (F.proj z f):=by
  have H:=augmentedPsiAlternative_good_projection F.Ψ F.hΨ (F.I z) (F.J z) F.B F.hB (F.w z) (F.coeff z r)
    (v z) (fun i=>(r i:ℝ)) (u z) (F.signAt z) (F.bad z) (F.bad_meas z) (F.part z) (F.expansion z r) (F.good z r) (F.signGood z) f
  unfold ActualAugmentedComparisonFamily.err ActualAugmentedComparisonFamily.op ActualAugmentedComparisonFamily.proj
  dsimp only at H
  rw [H]
  abel

def ActualAugmentedComparisonFamily.maxRat {n s q d K:ℕ} {α:Type*} {v:α→Fin s→Ambient n}{u:α→Fin q→Ambient n}
    (F:ActualAugmentedComparisonFamily n s q d K α v u) (E:Finset α) (f:AmbientL2 n) (x:Ambient n):ℝ≥0∞:=
  ⨆z∈E,⨆r:Fin s→ℚ,⨆(_:∀i,0<r i),ENNReal.ofReal ‖actualBoundedMultiplier (F.op z r) f x‖

def ActualAugmentedComparisonFamily.errMaxRat {n s q d K:ℕ} {α:Type*} {v:α→Fin s→Ambient n}{u:α→Fin q→Ambient n}
    (F:ActualAugmentedComparisonFamily n s q d K α v u) (E:Finset α) (f:AmbientL2 n) (x:Ambient n):ℝ≥0∞:=
  ⨆z∈E,⨆r:Fin s→ℚ,⨆(_:∀i,0<r i),ENNReal.ofReal ‖F.err z r f x‖

theorem ActualAugmentedComparisonFamily.maxRat_measurable {n s q d K:ℕ} {α:Type*} {v:α→Fin s→Ambient n}{u:α→Fin q→Ambient n}
    (F:ActualAugmentedComparisonFamily n s q d K α v u) (E:Finset α) (f:AmbientL2 n):
    Measurable (F.maxRat E f):=by
  unfold ActualAugmentedComparisonFamily.maxRat
  apply Measurable.biSup (E:Set α) E.finite_toSet.countable
  intro z hz
  apply Measurable.iSup;intro r
  apply Measurable.iSup;intro hr
  exact (Lp.stronglyMeasurable _).measurable.norm.ennreal_ofReal

theorem ActualAugmentedComparisonFamily.errMaxRat_measurable {n s q d K:ℕ} {α:Type*} {v:α→Fin s→Ambient n}{u:α→Fin q→Ambient n}
    (F:ActualAugmentedComparisonFamily n s q d K α v u) (E:Finset α) (f:AmbientL2 n):
    Measurable (F.errMaxRat E f):=by
  unfold ActualAugmentedComparisonFamily.errMaxRat
  apply Measurable.biSup (E:Set α) E.finite_toSet.countable
  intro z hz
  apply Measurable.iSup;intro r
  apply Measurable.iSup;intro hr
  exact (Lp.stronglyMeasurable _).measurable.norm.ennreal_ofReal

theorem actualAugmentedComparisonFamily_original_le {n s q d K:ℕ} {α:Type*} {v:α→Fin s→Ambient n}{u:α→Fin q→Ambient n}
    (F:ActualAugmentedComparisonFamily n s q d K α v u) (E:Finset α) (f:AmbientL2 n):
    ∀ᵐx:Ambient n∂volume,augmentedPsiMaxRat F.Ψ E v u f x≤F.maxRat E f x+F.errMaxRat E f x:=by
  have hAll:∀ᵐx:Ambient n∂volume,∀z∈E,∀r:Fin s→ℚ,
    F.err z r f x=actualBoundedMultiplier (actualAugmentedPsiSymbol F.Ψ (v z) (u z) (fun i=>(r i:ℝ))) f x-
      actualBoundedMultiplier (F.op z r) f x:=
    (ae_ball_iff E.finite_toSet.countable).mpr (fun z _=>ae_all_iff.mpr (fun r=>Lp.coeFn_sub _ _))
  filter_upwards [hAll] with x hx
  unfold augmentedPsiMaxRat
  apply iSup_le;intro z
  apply iSup_le;intro hz
  apply iSup_le;intro r
  apply iSup_le;intro hr
  have hOrig:actualBoundedMultiplier (actualAugmentedPsiSymbol F.Ψ (v z) (u z) (fun i=>(r i:ℝ))) f x=
      actualBoundedMultiplier (F.op z r) f x+F.err z r f x:=by rw [hx z hz r];abel
  rw [hOrig]
  have H:ENNReal.ofReal ‖actualBoundedMultiplier (F.op z r) f x+F.err z r f x‖≤
      ENNReal.ofReal ‖actualBoundedMultiplier (F.op z r) f x‖+ENNReal.ofReal ‖F.err z r f x‖:=by
    rw [←ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)
  apply H.trans
  unfold ActualAugmentedComparisonFamily.maxRat ActualAugmentedComparisonFamily.errMaxRat
  exact add_le_add
    (le_iSup_of_le z (le_iSup_of_le hz (le_iSup_of_le r (le_iSup (fun _ : ∀i,0<r i=>ENNReal.ofReal ‖actualBoundedMultiplier (F.op z r) f x‖) hr))))
    (le_iSup_of_le z (le_iSup_of_le hz (le_iSup_of_le r (le_iSup (fun _ : ∀i,0<r i=>ENNReal.ofReal ‖F.err z r f x‖) hr))))

end
end R604
