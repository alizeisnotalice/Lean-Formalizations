module
public import R551.ActualTailBadClosed
@[expose] public section
noncomputable section
namespace R551
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

theorem not_bad_tailGood {d : ℕ} {ε : ℕ→ℝ} (hp : ∀ R,0<ε R) {w : ComplexL2 d}
    (h : ∀ l i j m S, w∉tailBad ε l i j m S) : w∈tailGoodComplex ε := by
  classical
  intro A base S hS f g hf hg he
  let F := hf.1.toLp f
  let G := hg.1.toLp g
  have hF : (F:Space d→ℂ)=ᵐ[volume] f := MemLp.coeFn_toLp _
  have hG : (G:Space d→ℂ)=ᵐ[volume] g := MemLp.coeFn_toLp _
  by_contra! hphase
  have hFG : ¬∃ c : ℂ, ‖c‖=1 ∧ F=c • G := by
    rintro ⟨c,hc,hEq⟩
    apply hphase
    have h0 := (actual_phase_Lp_iff F G).mpr ⟨c,hc,hEq⟩
    obtain ⟨a,ha,hag⟩ := h0
    refine ⟨a,ha,?_⟩
    filter_upwards [hF,hG,hag] with t htF htG ht
    simpa [htF,htG] using ht
  obtain ⟨i,j,hne⟩ : ∃ i j,
      ⟪denseSignal d i,F⟫_ℂ*conj ⟪denseSignal d j,F⟫_ℂ≠
        ⟪denseSignal d i,G⟫_ℂ*conj ⟪denseSignal d j,G⟫_ℂ := by
    by_contra! hn
    exact hFG (rankInner_dense_phase _ (denseSignal_range d) hn)
  let D := ‖⟪denseSignal d i,F⟫_ℂ*conj ⟪denseSignal d j,F⟫_ℂ-
      ⟪denseSignal d i,G⟫_ℂ*conj ⟪denseSignal d j,G⟫_ℂ‖
  have hD : 0<D := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨m,hm⟩ : ∃ m : ℕ, 1/D<m := exists_nat_gt _
  have hm' : 1/(m+1:ℝ)≤D := by
    rw [div_le_iff₀ (by positivity),mul_comm D,←div_le_iff₀ hD]
    linarith
  obtain ⟨l₀,hl₀⟩ : ∃ l : ℕ, ‖A.toContinuousLinearMap‖+‖A.symm.toContinuousLinearMap‖+‖base‖<l := exists_nat_gt _
  obtain ⟨l₁,h01,hFn,hFt⟩ := tail_class_level hp F ((tail_class_ae ε hF).mpr hf) l₀
  obtain ⟨l,h1l,hGn,hGt⟩ := tail_class_level hp G ((tail_class_ae ε hG).mpr hg) l₁
  have hFn' : ‖F‖≤(levelRadius l:ℝ) := hFn.trans (by
    simp [levelRadius]; exact_mod_cast h1l)
  have hFt' := levelTail_monotone hp h1l hFt
  have hL : (l₀:ℝ)≤l := by exact_mod_cast h01.trans h1l
  have hA : ‖A.toContinuousLinearMap‖≤l := by
    linarith [norm_nonneg A.symm.toContinuousLinearMap,norm_nonneg base]
  have hB : ‖A.symm.toContinuousLinearMap‖≤l := by
    linarith [norm_nonneg A.toContinuousLinearMap,norm_nonneg base]
  have hb : ‖base‖≤l := by
    linarith [norm_nonneg A.toContinuousLinearMap,norm_nonneg A.symm.toContinuousLinearMap]
  let p : BoundedAffine d l := ⟨affineData A base,affineData_mem A base hA hB hb⟩
  let S₀ : Finset (Fin (2*d)→ℤ) := (hS.preimage (affineSampleData_injective p).injOn).toFinset
  apply h l i j m S₀
  refine ⟨(w,p,weakBoundPoint F hFn',weakBoundPoint G hGn),?_ ,rfl⟩
  refine ⟨(weakTailSet_point hp l F hFn').mpr hFt',(weakTailSet_point hp l G hGn).mpr hGt,?_ ,?_⟩
  · simpa [witnessGap,weakBoundEval_point,D] using hm'
  · intro k hk
    let z := affineSampleData p k
    have hz : FullRankAffinePoint A base z := ⟨k,rfl⟩
    have hzs : z∉S := by
      intro hzs
      apply hk
      simpa [S₀,z] using hzs
    have hh := he z hz hzs
    change ‖sampleEval k w p (weakBoundPoint F hFn')‖=‖sampleEval k w p (weakBoundPoint G hGn)‖
    rw [sampleEval,sampleEval,weakBoundEval_point,weakBoundEval_point,
      ←actualSTFT_inner,←actualSTFT_inner,
      actualSTFT_congr_signal hF,actualSTFT_congr_signal hG]
    exact hh

theorem tailGoodComplex_Gdelta {d : ℕ} {ε : ℕ→ℝ} (hp : ∀ R,0<ε R) :
    IsGδ (tailGoodComplex (d:=d) ε) := by
  have hEq : tailGoodComplex (d:=d) ε =
      ⋂ l : ℕ, ⋂ i : ℕ, ⋂ j : ℕ, ⋂ m : ℕ, ⋂ S : Finset (Fin (2*d)→ℤ), (tailBad ε l i j m S)ᶜ := by
    ext w
    simp only [mem_iInter,mem_compl_iff]
    exact ⟨tailGood_not_bad hp,not_bad_tailGood hp⟩
  rw [hEq]
  exact IsGδ.iInter (fun l=>IsGδ.iInter (fun i=>IsGδ.iInter (fun j=>IsGδ.iInter (fun m=>
    IsGδ.iInter_of_isOpen (fun S=> (tailBad_closed ε l i j m S).isOpen_compl)))))

def realEmbedLp {d : ℕ} (w : RealL2 d) : ComplexL2 d :=
  Complex.ofRealCLM.compLp w

theorem realEmbedLp_continuous {d : ℕ} : Continuous (realEmbedLp (d:=d)) :=
  (Complex.ofRealCLM.compLpL (p:=2) (μ:=volume)).continuous

theorem tailGoodReal_preimage {d : ℕ} (ε : ℕ→ℝ) :
    tailGoodReal (d:=d) ε = realEmbedLp ⁻¹' tailGoodComplex ε := by
  ext w
  have h : (realEmbedLp w:Space d→ℂ)=ᵐ[volume] (fun t=>(w t:ℂ)) := Complex.ofRealCLM.coeFn_compLp w
  exact actualRetrieval_congr_window (h.symm) _

theorem tailGoodReal_Gdelta {d : ℕ} {ε : ℕ→ℝ} (hp : ∀ R,0<ε R) :
    IsGδ (tailGoodReal (d:=d) ε) := by
  rw [tailGoodReal_preimage]
  exact (tailGoodComplex_Gdelta hp).preimage realEmbedLp_continuous

theorem tailGoodPositive_Gdelta {d : ℕ} {ε : ℕ→ℝ} (hp : ∀ R,0<ε R) :
    IsGδ (tailGoodPositive (d:=d) ε) :=
  (tailGoodReal_Gdelta hp).preimage continuous_subtype_val

/-- Literal all three topological spaces in Theorem 1.2. -/
theorem literal_tail_dense_Gdelta {d : ℕ} (hd : 0<d) (ε : ℕ→ℝ)
    (hpos : ∀ n,0<ε n) (hlim : Tendsto ε atTop (𝓝 0)) :
    (Dense (tailGoodComplex (d:=d) ε) ∧ IsGδ (tailGoodComplex (d:=d) ε)) ∧
    (Dense (tailGoodReal (d:=d) ε) ∧ IsGδ (tailGoodReal (d:=d) ε)) ∧
    (Dense (tailGoodPositive (d:=d) ε) ∧ IsGδ (tailGoodPositive (d:=d) ε)) :=
  ⟨⟨tailGoodComplex_dense hd ε hpos hlim,tailGoodComplex_Gdelta hpos⟩,
    ⟨tailGoodReal_dense hd ε hpos hlim,tailGoodReal_Gdelta hpos⟩,
    ⟨tailGoodPositive_dense hd ε hpos hlim,tailGoodPositive_Gdelta hpos⟩⟩

end R551
