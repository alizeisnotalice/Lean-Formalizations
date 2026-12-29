module
public import R532.ActualAnnularBroadPointwise

@[expose] public section
namespace R532.AnnularPhase
open Set MeasureTheory Filter Function R532.CFJLZSelection
open scoped ENNReal NNReal BigOperators Classical
noncomputable section
variable {E:Set ℝ}

/-- Actual sharp broad-versus-narrow pointwise decomposition for
the original input and its localized Hilbert vector, with a single
genuine interval-valued residual test on the whole square. -/
theorem actual_broad_decomposition (P:AnnularPhase (-2) 2)(G:AnnularGraph E)
    (χ:ℝ→ℂ)(hχ:Measurable χ)(hφ:Measurable P.phi)
    (g f:AnnularL2 (volume.restrict (Ioc (-2:ℝ) 2)))
    (K β ζ:ℝ)(hK:1≤K)(hζ:0≤ζ)(N:ℕ)
    (hN:∀j k:ℕ,k<2^j→K^(-100:ℝ)≤annularFreqWidth j→annularFreqWidth j≤K^(-β)→
      (j,k)∈broadAdmissibleMenu K β N):
    ∃lo hi:ℝ→ℝ,Measurable lo∧Measurable hi∧(∀u, -2≤lo u∧hi u≤2)∧
      ∀(Q:Set Plane)(u:ℝ),G.planeMap u∈Q→
      ∀narrow:ℝ,0≤narrow→
      (∀i∈broadAdmissibleMenu K β N,(annularFreqWidth i.1)^(-ζ)*‖P.dyadicForward G χ g i.1 i.2 u‖≤narrow)→
      ‖P.fullForward G χ g u‖≤
      (if G.planeMap u∈annularSharpBroad P.phi (annularFrequencyRep f χ) Q K β ζ
       then ‖P.fullForward G χ f u‖ else 0)+narrow+
      (1+K^(100*ζ))*‖annularFiniteForward (volume.restrict (Ioc (-2:ℝ) 2)) (P.intervalTest G χ lo hi) g u-
        annularFiniteForward (volume.restrict (Ioc (-2:ℝ) 2)) (P.intervalTest G χ lo hi) f u‖:=by
  let J:=broadAdmissibleMenu K β N
  let endpt:=fun i:ℕ×ℕ=>(annularFreqLeft i.1 i.2,annularFreqLeft i.1 (i.2+1))
  let menu:List (ℝ×ℝ):=J.toList.map endpt
  have hmenu:∀x∈menu, -2≤x.1∧x.2≤2:=by
    intro x hx
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx
    exact broadAdmissibleMenu_bounds K β N i (Finset.mem_toList.mp hi)
  obtain ⟨lo,hi,hlo,hhi,hBounds,hMax⟩:=P.intervalMenu_residual G χ hχ hφ g f menu (by norm_num) hmenu
  refine ⟨lo,hi,hlo,hhi,hBounds,?_⟩
  intro Q u hu narrow hnarrow hNC
  let Err:=‖annularFiniteForward (volume.restrict (Ioc (-2:ℝ) 2)) (P.intervalTest G χ lo hi) g u-
        annularFiniteForward (volume.restrict (Ioc (-2:ℝ) 2)) (P.intervalTest G χ lo hi) f u‖
  have hFull:‖P.fullForward G χ g u-P.fullForward G χ f u‖≤Err:=hMax u (-2,2) (by simp)
  have hOther:∀i∈J,‖P.dyadicForward G χ g i.1 i.2 u-P.dyadicForward G χ f i.1 i.2 u‖≤Err:=by
    intro i h
    apply hMax u (endpt i)
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,Finset.mem_toList.mpr h,rfl⟩)
  rw[P.broadPointwise_iff G χ f Q u hu]
  exact annularBroadMenu_pointwise (P.fullForward G χ g u) (P.fullForward G χ f u)
    (fun i=>P.dyadicForward G χ g i.1 i.2 u) (fun i=>P.dyadicForward G χ f i.1 i.2 u)
    K β ζ hK hζ J hN narrow hnarrow hNC Err (norm_nonneg _) hFull hOther
end
end R532.AnnularPhase
