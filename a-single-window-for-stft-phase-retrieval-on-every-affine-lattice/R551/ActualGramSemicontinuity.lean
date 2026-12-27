module
public import R551.ActualTailResidual
@[expose] public section
noncomputable section
namespace R551
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def gramWeakPairGap (e : ℕ→E) (m : ℕ) (p : WeakBound E 1×WeakBound E 1) : ℝ :=
  phaseDistance (coordinates (fun i : Fin m=>weakBoundEval (e i) p.1))
    (coordinates (fun i : Fin m=>weakBoundEval (e i) p.2))

theorem gramWeakPairGap_continuous (e : ℕ→E) (m : ℕ) :
    Continuous (gramWeakPairGap e m) := by
  unfold gramWeakPairGap
  have hc : Continuous (coordinates : (Fin m→ℂ)→EuclideanSpace ℂ (Fin m)) := PiLp.continuous_toLp _ _
  exact continuous_phaseDistance.comp
    ((hc.comp (continuous_pi (fun i : Fin m=>(weakBoundEval_continuous (e i)).comp continuous_fst))).prodMk
      (hc.comp (continuous_pi (fun i : Fin m=>(weakBoundEval_continuous (e i)).comp continuous_snd))))

theorem gramValue_ge_iff_weak (e h : ℕ→E) (m N : ℕ) {τ : ℝ} (hτ : 0≤τ) (b : ℝ) :
    b≤gramValue e h m N τ ↔
      ∃ p : WeakBound E 1×WeakBound E 1, b≤gramWeakPairGap e m p ∧
        ∀ j<N, ‖‖weakBoundEval (h j) p.1‖-‖weakBoundEval (h j) p.2‖‖≤τ := by
  constructor
  · intro hb
    obtain ⟨a,c,⟨ha,hc,hd⟩,he,_⟩ := gramValue_attained e h m N hτ
    obtain ⟨f,hf,hfa⟩ := (gramFeasible_iff_signal _ _).mp ha
    obtain ⟨g,hg,hgc⟩ := (gramFeasible_iff_signal _ _).mp hc
    let p : WeakBound E 1×WeakBound E 1 := (weakBoundPoint f (by simpa using hf),weakBoundPoint g (by simpa using hg))
    refine ⟨p,?_ ,?_⟩
    · rw [he] at hb
      have h1 : (fun i : Fin m=>weakBoundEval (e i) p.1)=a ∘ Sum.inl := by
        funext i
        simpa [p,gramFamily,weakBoundEval_point] using (hfa (Sum.inl i)).symm
      have h2 : (fun i : Fin m=>weakBoundEval (e i) p.2)=c ∘ Sum.inl := by
        funext i
        simpa [p,gramFamily,weakBoundEval_point] using (hgc (Sum.inl i)).symm
      simpa [gramWeakPairGap,h1,h2,gramObjective] using hb
    · intro j hj
      have ha' := hfa (Sum.inr ⟨j,hj⟩)
      have hc' := hgc (Sum.inr ⟨j,hj⟩)
      have hobs := hd ⟨j,hj⟩
      rw [ha',hc'] at hobs
      simpa [p,gramFamily,weakBoundEval_point] using hobs
  · rintro ⟨⟨p,q⟩,hb,hd⟩
    obtain ⟨f,hf,rfl⟩ := weakBoundPoint_surjective p
    obtain ⟨g,hg,rfl⟩ := weakBoundPoint_surjective q
    let a (k : Fin m⊕Fin N) := ⟪gramFamily e h m N k,f⟫_ℂ
    let c (k : Fin m⊕Fin N) := ⟪gramFamily e h m N k,g⟫_ℂ
    have hFeasible : GramAdmissible e h m N τ a c := by
      refine ⟨(gramFeasible_iff_signal _ _).mpr ⟨f,by simpa using hf,fun _=>rfl⟩,
        (gramFeasible_iff_signal _ _).mpr ⟨g,by simpa using hg,fun _=>rfl⟩,?_⟩
      intro j
      simpa [a,c,gramFamily,weakBoundEval_point] using hd j j.isLt
    obtain ⟨_,_,_,_,hmax⟩ := gramValue_attained e h m N hτ
    exact (show b≤gramObjective a c by simpa [gramWeakPairGap,gramObjective,a,c,gramFamily,
      weakBoundEval_point,Function.comp_def] using hb).trans (hmax _ _ hFeasible)

theorem gram_strict_open {P : Type*} [TopologicalSpace P] (e : ℕ→E) (h : P→ℕ→E)
    (hh : ∀ j, Continuous (fun p=>h p j)) (m N : ℕ) {τ : ℝ} (hτ : 0≤τ) (b : ℝ) :
    IsOpen {p : P | gramValue e (h p) m N τ<b} := by
  let C : Set (P×(WeakBound E 1×WeakBound E 1)) :=
    {p | b≤gramWeakPairGap e m p.2} ∩
      ⋂ j : ℕ, ⋂ (_ : j<N), {p : P×(WeakBound E 1×WeakBound E 1) |
        ‖‖weakBoundEval (h p.1 j) p.2.1‖-‖weakBoundEval (h p.1 j) p.2.2‖‖≤τ}
  have hC : IsClosed C := by
    apply IsClosed.inter (isClosed_le continuous_const ((gramWeakPairGap_continuous e m).comp continuous_snd))
    apply isClosed_iInter
    intro j
    apply isClosed_iInter
    intro hj
    have h1 : Continuous (fun p : P×(WeakBound E 1×WeakBound E 1)=>
      weakBoundEval (h p.1 j) p.2.1) :=
      weakBoundEval_joint.comp (((hh j).comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
    have h2 : Continuous (fun p : P×(WeakBound E 1×WeakBound E 1)=>
      weakBoundEval (h p.1 j) p.2.2) :=
      weakBoundEval_joint.comp (((hh j).comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
    exact isClosed_le (h1.norm.sub h2.norm).norm continuous_const
  have he : {p : P | gramValue e (h p) m N τ < b}=(Prod.fst '' C)ᶜ := by
    ext p
    simp only [mem_setOf_eq,mem_compl_iff,mem_image,not_lt,not_le]
    constructor
    · intro hp
      rintro ⟨⟨q,v⟩,hv,rfl⟩
      exact (not_le_of_gt hp) ((gramValue_ge_iff_weak e (h q) m N hτ b).mpr
        ⟨v,by simpa [C] using hv⟩)
    · intro hp
      by_contra! hh
      obtain ⟨v,hv⟩ := (gramValue_ge_iff_weak e (h p) m N hτ b).mp hh
      exact hp ⟨(p,v),by simpa [C] using hv,rfl⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ hC).isOpen_compl

theorem supportedSample_restrict {d : ℕ} (K : Set (Space d)) (w : ComplexL2 d) (z : Space d×Space d) :
    supportedSample K w (Lp.memLp w) z =
      LpToLpRestrictCLM (Space d) ℂ ℂ volume 2 K (sampleLp w z) := by
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp ((sample_memLp (Lp.memLp w) z).restrict K),
    LpToLpRestrictCLM_coeFn ℂ K (sampleLp w z),
    ae_restrict_of_ae (MemLp.coeFn_toLp (sample_memLp (Lp.memLp w) z)) (s:=K)] with t h1 h2 h3
  exact h1.trans (h2.trans h3).symm

theorem supportedSample_continuous {d : ℕ} (K : Set (Space d)) (w : ComplexL2 d) :
    Continuous (fun z=>supportedSample K w (Lp.memLp w) z) := by
  simp_rw [supportedSample_restrict]
  exact (LpToLpRestrictCLM (Space d) ℂ ℂ volume 2 K).continuous.comp
    (sampleLp_continuous.comp (continuous_const.prodMk continuous_id))

end R551
