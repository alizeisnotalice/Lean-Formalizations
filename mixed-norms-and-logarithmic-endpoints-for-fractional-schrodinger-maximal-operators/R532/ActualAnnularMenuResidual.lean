module
public import R532.ActualAnnularBroadMenu

@[expose] public section
namespace R532.AnnularPhase
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal
noncomputable section
variable {a b:ℝ}{E:Set ℝ}

theorem intervalLpForward_measurable (P:AnnularPhase a b)(G:AnnularGraph E)(χ:ℝ→ℂ)
    (hχ:Measurable χ)(hφ:Measurable P.phi)(lo hi:ℝ→ℝ)(hlo:Measurable lo)(hhi:Measurable hi)
    (g:AnnularL2 (volume.restrict (Ioc a b))):
    Measurable (annularFiniteForward (volume.restrict (Ioc a b)) (P.intervalTest G χ lo hi) g):=by
  let ν:=volume.restrict (Ioc a b)
  haveI:IsFiniteMeasure ν:=by dsimp[ν];infer_instance
  let g':ℝ→ℂ:=(Lp.memLp g).aestronglyMeasurable.mk g
  have he:annularFiniteForward ν (P.intervalTest G χ lo hi) g=
      annularFiniteForward ν (P.intervalTest G χ lo hi) g':=by
    funext u
    unfold annularFiniteForward
    apply integral_congr_ae
    filter_upwards [(Lp.memLp g).aestronglyMeasurable.ae_eq_mk] with ξ h
    rw[h]
  rw[he]
  exact annularForward_measurable ν _ _ (P.intervalTest_measurable G χ lo hi hχ hφ hlo hhi)
    (Lp.memLp g).aestronglyMeasurable.measurable_mk

/-- A single measurable maximizing interval of the entire finite menu
controls residuals of all cuts, including the full-frequency one. -/
theorem intervalMenu_residual (P:AnnularPhase a b)(G:AnnularGraph E)(χ:ℝ→ℂ)
    (hχ:Measurable χ)(hφ:Measurable P.phi)
    (g f:AnnularL2 (volume.restrict (Ioc a b)))
    (menu:List (ℝ×ℝ))(hab:a≤b)(hmenu:∀x∈menu,a≤x.1∧x.2≤b):
    ∃lo hi:ℝ→ℝ,Measurable lo∧Measurable hi∧(∀u,a≤lo u∧hi u≤b)∧
      (∀u x,x∈(a,b)::menu→
        ‖annularFiniteForward (volume.restrict (Ioc a b)) (P.intervalTest G χ (fun _=>x.1) (fun _=>x.2)) g u-
          annularFiniteForward (volume.restrict (Ioc a b)) (P.intervalTest G χ (fun _=>x.1) (fun _=>x.2)) f u‖≤
        ‖annularFiniteForward (volume.restrict (Ioc a b)) (P.intervalTest G χ lo hi) g u-
          annularFiniteForward (volume.restrict (Ioc a b)) (P.intervalTest G χ lo hi) f u‖):=by
  let ν:=volume.restrict (Ioc a b)
  let v(i:ℝ×ℝ)(u:ℝ):ℝ:=‖annularFiniteForward ν (P.intervalTest G χ (fun _=>i.1) (fun _=>i.2)) g u-
    annularFiniteForward ν (P.intervalTest G χ (fun _=>i.1) (fun _=>i.2)) f u‖
  have hv:∀i,Measurable (v i):=fun _=>
    ((P.intervalLpForward_measurable G χ hχ hφ _ _ measurable_const measurable_const g).sub
      (P.intervalLpForward_measurable G χ hχ hφ _ _ measurable_const measurable_const f)).norm
  obtain ⟨i,hi,hm,hmax,_⟩:=annular_measurable_argmax v hv menu (a,b)
  refine ⟨fun u=>(i u).1,fun u=>(i u).2,measurable_fst.comp hi,measurable_snd.comp hi,?_,?_⟩
  · intro u
    have H:=hm u
    rw[List.mem_cons] at H
    rcases H with h|h
    · change a≤(i u).1∧(i u).2≤b;rw[h];simp
    · exact hmenu _ h
  · intro u x hx
    exact hmax u x hx
end
end R532.AnnularPhase
