module

public import R450.HilbertAmplification

@[expose] public section
namespace R450
open Matrix Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace Finset
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology Kronecker NNReal ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {𝕜:Type*}[RCLike 𝕜]
variable {H K:Type*}[NormedAddCommGroup H][InnerProductSpace 𝕜 H][CompleteSpace H]
  [NormedAddCommGroup K][InnerProductSpace 𝕜 K][CompleteSpace K]

abbrev AmpContractions (𝕜:Type*)[RCLike 𝕜](l:ℕ):=
  {W:ℕ→Matrix (Fin l) (Fin l) 𝕜//∀i,‖W i‖≤1}

def finiteAtomicCB (T:ℕ→H→L[𝕜]K)(F:Finset ℕ):ℝ≥0∞:=
  ⨆l:{l:ℕ//0<l},⨆W:AmpContractions 𝕜 l.1,⨆X:{X:HTuple l.1 H//‖X‖≤1},
    ENNReal.ofReal ‖∑i∈F,ampVector (T i) (W.1 i) X.1‖

def infiniteAtomicCB (T:ℕ→H→L[𝕜]K):ℝ≥0∞:=
  ⨆l:{l:ℕ//0<l},⨆W:AmpContractions 𝕜 l.1,⨆X:{X:HTuple l.1 H//‖X‖≤1},
    ENNReal.ofReal ‖∑'i,ampVector (T i) (W.1 i) X.1‖

/-- All finite tensor contractions on the actual Hilbert tuple. -/
def UniformAmpBound (T:ℕ→H→L[𝕜]K)(M:ℝ):Prop:=
  ∀ (l:ℕ)(W:AmpContractions 𝕜 l)(F:Finset ℕ)(X:HTuple l H),
    ‖∑i∈F,ampVector (T i) (W.1 i) X‖≤M*‖X‖

theorem atomic_amp_summable (T:ℕ→H→L[𝕜]K){M:ℝ}(hM:0≤M)
    (h:UniformAmpBound T M)(l:ℕ)(W:AmpContractions 𝕜 l)(X:HTuple l H):
    Summable (fun i=>ampVector (T i) (W.1 i) X):=by
  have H:=hilbert_phase_summable
    (fun i=>ampVector (T i) (W.1 i) X) (fun _=> (1:𝕜))
    (M*‖X‖) 1 zero_lt_one (fun _=>by simp)
  apply (show Summable (fun i=>(1:𝕜)•ampVector (T i) (W.1 i) X)→_ from by simpa)
  apply H
  intro F z hz
  let V:AmpContractions 𝕜 l:=⟨fun i=>z i•W.1 i,fun i=>by rw [norm_smul,hz i,one_mul];exact W.2 i⟩
  simp_rw [←ampVector_smul_matrix]
  exact h l V F X

lemma atomic_amp_limit_bound (T:ℕ→H→L[𝕜]K){M:ℝ}(hM:0≤M)
    (h:UniformAmpBound T M)(l:ℕ)(W:AmpContractions 𝕜 l)(X:HTuple l H):
    ‖∑'i,ampVector (T i) (W.1 i) X‖≤M*‖X‖:=
  le_of_tendsto ((atomic_amp_summable T hM h l W X).hasSum.norm)
    (Eventually.of_forall fun F=>h l W F X)

/-- The actual bounded linear operator obtained from strong convergence of
all finite amplified partial sums. Its value is the literal vector series. -/
def atomicAmpOperator (T:ℕ→H→L[𝕜]K){M:ℝ}(hM:0≤M)
    (h:UniformAmpBound T M)(l:ℕ)(W:AmpContractions 𝕜 l):HTuple l H→L[𝕜]HTuple l K:=
  LinearMap.mkContinuous
    { toFun:=fun X=>∑'i,ampVector (T i) (W.1 i) X
      map_add':=fun X Y=>by
        simp_rw [ampVector_add]
        exact (atomic_amp_summable T hM h l W X).tsum_add (atomic_amp_summable T hM h l W Y)
      map_smul':=fun a X=>by
        simp_rw [ampVector_smul]
        exact (atomic_amp_summable T hM h l W X).tsum_const_smul a }
    M (atomic_amp_limit_bound T hM h l W)

@[simp] lemma atomicAmpOperator_apply (T:ℕ→H→L[𝕜]K){M:ℝ}(hM:0≤M)
    (h:UniformAmpBound T M)(l:ℕ)(W:AmpContractions 𝕜 l)(X:HTuple l H):
    atomicAmpOperator T hM h l W X=∑'i,ampVector (T i) (W.1 i) X:=rfl

theorem atomicAmpOperator_strong (T:ℕ→H→L[𝕜]K){M:ℝ}(hM:0≤M)
    (h:UniformAmpBound T M)(l:ℕ)(W:AmpContractions 𝕜 l)(X:HTuple l H):
    Tendsto (fun F:Finset ℕ=>∑i∈F,ampVector (T i) (W.1 i) X) atTop
      (𝓝 (atomicAmpOperator T hM h l W X)):=
  (atomic_amp_summable T hM h l W X).hasSum

lemma infiniteCB_le_bound (T:ℕ→H→L[𝕜]K){M:ℝ}(hM:0≤M)(h:UniformAmpBound T M):
    infiniteAtomicCB T≤ENNReal.ofReal M:=by
  apply iSup_le
  intro l
  apply iSup_le
  intro W
  apply iSup_le
  intro X
  apply ENNReal.ofReal_le_ofReal
  exact (atomic_amp_limit_bound T hM h l.1 W X.1).trans
    (by simpa using mul_le_mul_of_nonneg_left X.2 hM)

lemma finiteCB_le_bound (T:ℕ→H→L[𝕜]K){M:ℝ}(hM:0≤M)(h:UniformAmpBound T M)(F:Finset ℕ):
    finiteAtomicCB T F≤ENNReal.ofReal M:=by
  apply iSup_le
  intro l
  apply iSup_le
  intro W
  apply iSup_le
  intro X
  apply ENNReal.ofReal_le_ofReal
  exact (h l.1 W F X.1).trans (by simpa using mul_le_mul_of_nonneg_left X.2 hM)

/-- Each finite restriction is realized by the actual infinite atomic map,
through zero extension of the matrix multiplier. -/
lemma finiteCB_le_infiniteCB (T:ℕ→H→L[𝕜]K)(F:Finset ℕ):
    finiteAtomicCB T F≤ infiniteAtomicCB T:=by
  classical
  apply iSup_le
  intro l
  apply iSup_le
  intro W
  apply iSup_le
  intro X
  let V:AmpContractions 𝕜 l.1:=⟨fun i=>if i∈F then W.1 i else 0,fun i=>by
    by_cases hi:i∈F
    · simpa [hi] using W.2 i
    · simp [hi]⟩
  have heq:(∑'i,ampVector (T i) (V.1 i) X.1)=∑i∈F,ampVector (T i) (W.1 i) X.1:=by
    rw [tsum_eq_sum (s:=F) (fun i hi=>by simp [V,hi,ampVector_zero_matrix])]
    apply Finset.sum_congr rfl
    intro i hi
    simp [V,hi]
  rw [←heq]
  exact (le_iSup (fun X:{X:HTuple l.1 H//‖X‖≤1}=>ENNReal.ofReal ‖∑'i,ampVector (T i) (V.1 i) X.1‖) X).trans
    ((le_iSup (fun W:AmpContractions 𝕜 l.1=>⨆X:{X:HTuple l.1 H//‖X‖≤1},ENNReal.ofReal ‖∑'i,ampVector (T i) (W.1 i) X.1‖) V).trans
      (le_iSup (fun l:{l:ℕ//0<l}=>⨆W:AmpContractions 𝕜 l.1,⨆X:{X:HTuple l.1 H//‖X‖≤1},ENNReal.ofReal ‖∑'i,ampVector (T i) (W.1 i) X.1‖) l))

/-- Exact equality of the complete norm of the strong-limit atomic map and
the supremum of the complete norms of all its finite restrictions. -/
theorem infiniteCB_eq_finiteCB (T:ℕ→H→L[𝕜]K){M:ℝ}(hM:0≤M)(h:UniformAmpBound T M):
    infiniteAtomicCB T=⨆F:Finset ℕ,finiteAtomicCB T F:=by
  apply le_antisymm _ (iSup_le fun F=>finiteCB_le_infiniteCB T F)
  let C:=⨆F:Finset ℕ,finiteAtomicCB T F
  have hC:C<⊤:=(iSup_le (fun F=>finiteCB_le_bound T hM h F)).trans_lt ENNReal.ofReal_lt_top
  apply iSup_le
  intro l
  apply iSup_le
  intro W
  apply iSup_le
  intro X
  have hb (F:Finset ℕ):ENNReal.ofReal ‖∑i∈F,ampVector (T i) (W.1 i) X.1‖≤C:=by
    exact (le_iSup (fun X:{X:HTuple l.1 H//‖X‖≤1}=>ENNReal.ofReal ‖∑i∈F,ampVector (T i) (W.1 i) X.1‖) X).trans
      ((le_iSup (fun W:AmpContractions 𝕜 l.1=>⨆X:{X:HTuple l.1 H//‖X‖≤1},ENNReal.ofReal ‖∑i∈F,ampVector (T i) (W.1 i) X.1‖) W).trans
        ((le_iSup (fun l:{l:ℕ//0<l}=>⨆W:AmpContractions 𝕜 l.1,⨆X:{X:HTuple l.1 H//‖X‖≤1},ENNReal.ofReal ‖∑i∈F,ampVector (T i) (W.1 i) X.1‖) l).trans
          (le_iSup (fun F:Finset ℕ=>finiteAtomicCB T F) F)))
  have hbr (F:Finset ℕ):‖∑i∈F,ampVector (T i) (W.1 i) X.1‖≤C.toReal:=by
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.toReal_mono hC.ne (hb F)
  have hlim:=le_of_tendsto ((atomic_amp_summable T hM h l.1 W X.1).hasSum.norm) (Eventually.of_forall hbr)
  have heq:ENNReal.ofReal C.toReal=C:=ENNReal.ofReal_toReal hC.ne
  exact (ENNReal.ofReal_le_ofReal hlim).trans_eq heq

lemma cbNorm_actual_operators (T:ℕ→H→L[𝕜]K){M:ℝ}(hM:0≤M)(h:UniformAmpBound T M):
    infiniteAtomicCB T =
      ⨆l:{l:ℕ//0<l},⨆W:AmpContractions 𝕜 l.1,ENNReal.ofReal ‖atomicAmpOperator T hM h l.1 W‖:=by
  apply le_antisymm
  · apply iSup_le
    intro l
    apply iSup_le
    intro W
    apply iSup_le
    intro X
    have hb:‖atomicAmpOperator T hM h l.1 W X.1‖≤‖atomicAmpOperator T hM h l.1 W‖:=
      ((atomicAmpOperator T hM h l.1 W).le_opNorm X.1).trans (by
        simpa using mul_le_mul_of_nonneg_left X.2 (norm_nonneg (atomicAmpOperator T hM h l.1 W)))
    exact (ENNReal.ofReal_le_ofReal hb).trans
      ((le_iSup (fun W:AmpContractions 𝕜 l.1=>ENNReal.ofReal ‖atomicAmpOperator T hM h l.1 W‖) W).trans
        (le_iSup (fun l:{l:ℕ//0<l}=>⨆W:AmpContractions 𝕜 l.1,ENNReal.ofReal ‖atomicAmpOperator T hM h l.1 W‖) l))
  · apply iSup_le
    intro l
    apply iSup_le
    intro W
    let C:=infiniteAtomicCB T
    have hC:C<⊤:=(infiniteCB_le_bound T hM h).trans_lt ENNReal.ofReal_lt_top
    have hb:‖atomicAmpOperator T hM h l.1 W‖≤C.toReal:=by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm ENNReal.toReal_nonneg
      intro X hX
      have he:ENNReal.ofReal ‖∑'i,ampVector (T i) (W.1 i) X‖≤C:=
        (le_iSup (fun X:{X:HTuple l.1 H//‖X‖≤1}=>ENNReal.ofReal ‖∑'i,ampVector (T i) (W.1 i) X.1‖) ⟨X,hX.le⟩).trans
          ((le_iSup (fun W:AmpContractions 𝕜 l.1=>⨆X:{X:HTuple l.1 H//‖X‖≤1},ENNReal.ofReal ‖∑'i,ampVector (T i) (W.1 i) X.1‖) W).trans
            (le_iSup (fun l:{l:ℕ//0<l}=>⨆W:AmpContractions 𝕜 l.1,⨆X:{X:HTuple l.1 H//‖X‖≤1},ENNReal.ofReal ‖∑'i,ampVector (T i) (W.1 i) X.1‖) l))
      simpa only [atomicAmpOperator_apply,ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.toReal_mono hC.ne he
    exact (ENNReal.ofReal_le_ofReal hb).trans_eq (ENNReal.ofReal_toReal hC.ne)

end
end R450
