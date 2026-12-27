module
public import R551.ActualTailWeakSets
public import Mathlib.Topology.GDelta.Basic
@[expose] public section
noncomputable section
namespace R551
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

abbrev TailWitness (d l : ℕ) :=
  BoundedAffine d l × (WeakBound (ComplexL2 d) (levelRadius l) ×
    WeakBound (ComplexL2 d) (levelRadius l))

local instance : Fact ((2:ℝ≥0∞)≠⊤) := ⟨by norm_num⟩

def denseSignal (d : ℕ) : ℕ→ComplexL2 d := TopologicalSpace.denseSeq _
theorem denseSignal_range (d : ℕ) : DenseRange (denseSignal d) := TopologicalSpace.denseRange_denseSeq _

def sampleEval {d l : ℕ} (k : Fin (2*d)→ℤ)
    (w : ComplexL2 d) (p : BoundedAffine d l) (f : WeakBound (ComplexL2 d) (levelRadius l)) : ℂ :=
  weakBoundEval (sampleLp w (affineSampleData p k)) f

theorem sampleEval_continuous_first {d l : ℕ} (k : Fin (2*d)→ℤ) :
    Continuous (fun p : ComplexL2 d×TailWitness d l=>sampleEval k p.1 p.2.1 p.2.2.1) :=
  weakBoundEval_joint.comp ((sampleLp_continuous.comp
    (continuous_fst.prodMk ((affineSampleData_continuous k).comp
      (continuous_fst.comp continuous_snd)))).prodMk
    (continuous_fst.comp (continuous_snd.comp continuous_snd)))

theorem sampleEval_continuous_second {d l : ℕ} (k : Fin (2*d)→ℤ) :
    Continuous (fun p : ComplexL2 d×TailWitness d l=>sampleEval k p.1 p.2.1 p.2.2.2) :=
  weakBoundEval_joint.comp ((sampleLp_continuous.comp
    (continuous_fst.prodMk ((affineSampleData_continuous k).comp
      (continuous_fst.comp continuous_snd)))).prodMk
    (continuous_snd.comp (continuous_snd.comp continuous_snd)))

def witnessGap {d l : ℕ} (i j : ℕ) (p : TailWitness d l) : ℝ :=
  ‖weakBoundEval (denseSignal d i) p.2.1*conj (weakBoundEval (denseSignal d j) p.2.1)-
    weakBoundEval (denseSignal d i) p.2.2*conj (weakBoundEval (denseSignal d j) p.2.2)‖

theorem witnessGap_continuous {d l : ℕ} (i j : ℕ) : Continuous (witnessGap (d:=d) (l:=l) i j) := by
  unfold witnessGap
  have h1 (k : ℕ) : Continuous (fun p : TailWitness d l => weakBoundEval (denseSignal d k) p.2.1) :=
    (weakBoundEval_continuous _).comp (continuous_fst.comp continuous_snd)
  have h2 (k : ℕ) : Continuous (fun p : TailWitness d l => weakBoundEval (denseSignal d k) p.2.2) :=
    (weakBoundEval_continuous _).comp (continuous_snd.comp continuous_snd)
  exact ((h1 i).mul (Complex.continuous_conj.comp (h1 j)) |>.sub ((h2 i).mul (Complex.continuous_conj.comp (h2 j)))).norm

def tailBadJoint {d : ℕ} (ε : ℕ→ℝ) (l i j m : ℕ) (S : Finset (Fin (2*d)→ℤ)) :
    Set (ComplexL2 d×TailWitness d l) :=
  {p | p.2.2.1∈weakTailSet ε l ∧ p.2.2.2∈weakTailSet ε l ∧
    1/(m+1:ℝ)≤witnessGap i j p.2 ∧
    ∀ k∉S, ‖sampleEval k p.1 p.2.1 p.2.2.1‖=‖sampleEval k p.1 p.2.1 p.2.2.2‖}

theorem tailBadJoint_closed {d : ℕ} (ε : ℕ→ℝ) (l i j m : ℕ) (S : Finset (Fin (2*d)→ℤ)) :
    IsClosed (tailBadJoint ε l i j m S) := by
  have he : tailBadJoint ε l i j m S =
    (fun p : ComplexL2 d×TailWitness d l=>p.2.2.1) ⁻¹' weakTailSet ε l ∩
    ((fun p : ComplexL2 d×TailWitness d l=>p.2.2.2) ⁻¹' weakTailSet ε l ∩
    ({p : ComplexL2 d×TailWitness d l | 1/(m+1:ℝ)≤witnessGap i j p.2} ∩
    ⋂ k, ⋂ (_ : k∉S), {p : ComplexL2 d×TailWitness d l |
      ‖sampleEval k p.1 p.2.1 p.2.2.1‖=‖sampleEval k p.1 p.2.1 p.2.2.2‖})) := by
    ext p
    simp [tailBadJoint]
  rw [he]
  apply IsClosed.inter ((weakTailSet_closed ε l).preimage (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  apply IsClosed.inter ((weakTailSet_closed ε l).preimage (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  apply IsClosed.inter (isClosed_le continuous_const ((witnessGap_continuous i j).comp continuous_snd))
  exact isClosed_iInter (fun k=>isClosed_iInter (fun _=>isClosed_eq
    (sampleEval_continuous_first k).norm (sampleEval_continuous_second k).norm))

def tailBad {d : ℕ} (ε : ℕ→ℝ) (l i j m : ℕ) (S : Finset (Fin (2*d)→ℤ)) : Set (ComplexL2 d) :=
  Prod.fst '' tailBadJoint ε l i j m S

theorem tailBad_closed {d : ℕ} (ε : ℕ→ℝ) (l i j m : ℕ) (S : Finset (Fin (2*d)→ℤ)) :
    IsClosed (tailBad ε l i j m S) :=
  isClosedMap_fst_of_compactSpace _ (tailBadJoint_closed ε l i j m S)

theorem actualSTFT_congr_signal {d : ℕ} {f g : Space d→ℂ} (h : f=ᵐ[volume] g)
    (w : Space d→ℂ) (z : Space d×Space d) : actualSTFT w f z=actualSTFT w g z := by
  unfold actualSTFT
  apply integral_congr_ae
  filter_upwards [h] with t ht
  rw [ht]

theorem actual_phase_Lp_iff {d : ℕ} (f g : ComplexL2 d) :
    actualPhaseEquivalent (f:Space d→ℂ) (g:Space d→ℂ) ↔ ∃ c : ℂ, ‖c‖=1 ∧ f=c • g := by
  constructor
  · rintro ⟨c,hc,h⟩
    refine ⟨c,hc,?_⟩
    apply Lp.ext
    filter_upwards [h,Lp.coeFn_smul c g] with t ht ht'
    rw [ht]
    exact ht'.symm
  · rintro ⟨c,hc,rfl⟩
    exact ⟨c,hc,Lp.coeFn_smul c g⟩

theorem tail_class_ae {d : ℕ} (ε : ℕ→ℝ) {f g : Space d→ℂ} (h : f=ᵐ[volume] g) :
    timeTailClass ε f ↔ timeTailClass ε g := by
  have he (R : ℕ) : eL2 f (volume.restrict (outside R))=eL2 g (volume.restrict (outside R)) :=
    eLpNorm_congr_ae (ae_restrict_of_ae h)
  unfold timeTailClass
  simp_rw [he]
  exact and_congr_left' (⟨MemLp.ae_eq h,MemLp.ae_eq h.symm⟩)

theorem tailGood_not_bad {d : ℕ} {ε : ℕ→ℝ} (hp : ∀ R,0<ε R) {w : ComplexL2 d}
    (hw : w∈tailGoodComplex ε) (l i j m : ℕ) (S : Finset (Fin (2*d)→ℤ)) :
    w∉tailBad ε l i j m S := by
  intro hwbad
  obtain ⟨⟨w,p,f0,g0⟩,hbad,rfl⟩ := hwbad
  obtain ⟨f,hf,rfl⟩ := weakBoundPoint_surjective f0
  obtain ⟨g,hg,rfl⟩ := weakBoundPoint_surjective g0
  obtain ⟨hF,hG,hgap,hdata⟩ := hbad
  have hft := levelTailSet_stable hp ((weakTailSet_point hp l f hf).mp hF)
  have hgt := levelTailSet_stable hp ((weakTailSet_point hp l g hg).mp hG)
  let A := dataEquiv p
  let S' : Set (AffineSpace d) := affineSampleData p '' ↑S
  have hS' : S'.Finite := S.finite_toSet.image _
  obtain ⟨c,hc,hfg⟩ := hw A p.val.2.2 S' hS' f g hft hgt (by
    intro z hz hzs
    obtain ⟨k,rfl⟩ := (affineSampleData_lattice p z).mp hz
    have hk : k∉S := fun hk=>hzs ⟨k,hk,rfl⟩
    have he := hdata k hk
    simpa [sampleEval,weakBoundEval_point,actualSTFT_inner] using he)
  have hfg' : f=c • g := by
    apply Lp.ext
    filter_upwards [hfg,Lp.coeFn_smul c g] with t ht1 ht2
    exact ht1.trans ht2.symm
  have hh : witnessGap i j (p,weakBoundPoint f hf,weakBoundPoint g hg)=0 := by
    unfold witnessGap
    simp only [weakBoundEval_point]
    rw [hfg',inner_smul_right,inner_smul_right,map_mul]
    have hec : c*conj c=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hc]; norm_num
    rw [show (c*⟪denseSignal d i,g⟫_ℂ)* (conj c*conj ⟪denseSignal d j,g⟫_ℂ)=
      (c*conj c)*(⟪denseSignal d i,g⟫_ℂ*conj ⟪denseSignal d j,g⟫_ℂ) by ring,hec,one_mul,sub_self,norm_zero]
  rw [hh] at hgap
  exact (not_le_of_gt (by positivity : 0<1/(m+1:ℝ))) hgap

end R551
