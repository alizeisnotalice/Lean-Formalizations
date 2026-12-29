module
public import R532.ActualAnnularWeakDistribution
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function R532.CFJLZSelection
open scoped ENNReal NNReal ContDiff Topology
noncomputable section
set_option maxHeartbeats 3000000

def fractionalChart (α ν:ℝ)(x:ℝ):ℝ:=|ν+x/8|^α

theorem fractionalChart_smoothOn (α ν:ℝ)(hν:1/2 < |ν|):
    ContDiffOn ℝ ∞ (fractionalChart α ν) (Ioo (-4:ℝ) 4):=by
  rcases lt_or_gt_of_ne (show ν≠0 by intro h;rw[h,abs_zero] at hν;linarith) with h|h
  · have hν':ν< -1/2:=by rw[abs_of_neg h] at hν;linarith
    have H:ContDiffOn ℝ ∞ (fun x:ℝ=>-ν-x/8) (Ioo (-4:ℝ) 4):=by fun_prop
    apply (H.rpow_const_of_ne (p:=α) (fun x hx=>by
      have H:0< -ν-x/8:=by linarith[hx.2]
      exact H.ne')).congr
    intro x hx
    unfold fractionalChart
    rw[abs_of_neg (by linarith[hx.2]),show -(ν+x/8)=-ν-x/8 by ring]
  · have hν':1/2<ν:=by rwa[abs_of_pos h] at hν
    have H:ContDiffOn ℝ ∞ (fun x:ℝ=>ν+x/8) (Ioo (-4:ℝ) 4):=by fun_prop
    apply (H.rpow_const_of_ne (p:=α) (fun x hx=>by
      have H:0<ν+x/8:=by linarith[hx.1]
      exact H.ne')).congr
    intro x hx
    unfold fractionalChart
    rw[abs_of_pos (by linarith[hx.1])]

theorem fractionalChart_second (α ν:ℝ)(hν:1/2 < |ν|)(x:ℝ)(hx:x∈Ioo (-4:ℝ) 4):
    iteratedDeriv 2 (fractionalChart α ν) x=(α*(α-1)/64)*|ν+x/8|^(α-2):=by
  have hd(x:ℝ)(hx0:0<ν+x/8):HasDerivAt (fractionalChart α ν) (α/8*(ν+x/8)^(α-1)) x:=by
    have H:= (Real.hasDerivAt_rpow_const (p:=α) (x:=ν+x/8) (Or.inl hx0.ne')).comp x ((hasDerivAt_const x ν).add ((hasDerivAt_id x).div_const 8))
    have he:(fun y:ℝ=>(ν+y/8)^α)=ᶠ[𝓝 x]fractionalChart α ν:=by
      filter_upwards [(isOpen_lt (continuous_const : Continuous (fun _:ℝ=>(0:ℝ))) (continuous_const.add (continuous_id.div_const 8))).mem_nhds hx0] with y hy
      change 0<ν+y/8 at hy
      simp[fractionalChart,abs_of_pos hy]
    convert H.congr_of_eventuallyEq he.symm using 1 <;> ring
  have hdneg(x:ℝ)(hx0:ν+x/8<0):HasDerivAt (fractionalChart α ν) (-α/8*(-ν-x/8)^(α-1)) x:=by
    have hpos:0< -ν-x/8:=by linarith
    have H:= (Real.hasDerivAt_rpow_const (p:=α) (x:=-ν-x/8) (Or.inl hpos.ne')).comp x ((hasDerivAt_const x (-ν)).sub ((hasDerivAt_id x).div_const 8))
    have he:(fun y:ℝ=>(-ν-y/8)^α)=ᶠ[𝓝 x]fractionalChart α ν:=by
      filter_upwards [(isOpen_lt (continuous_const.add (continuous_id.div_const 8)) (continuous_const : Continuous (fun _:ℝ=>(0:ℝ)))).mem_nhds hx0] with y hy
      change ν+y/8<0 at hy
      simp[fractionalChart,abs_of_neg hy,show -(ν+y/8)=-ν-y/8 by ring]
    convert H.congr_of_eventuallyEq he.symm using 1 <;> ring
  have hNZ:ν+x/8≠0:=by
    intro hz
    have hE:ν= -x/8:=by linarith
    rw[hE,abs_div,abs_neg,abs_of_pos (by norm_num:0<(8:ℝ))] at hν
    have hx':|x|<4:=abs_lt.mpr hx
    linarith
  rw[iteratedDeriv_succ,iteratedDeriv_one]
  rcases lt_or_gt_of_ne hNZ with h|h
  · have hpos:0< -ν-x/8:=by linarith
    have HE:(fun y:ℝ=> -α/8*(-ν-y/8)^(α-1))=ᶠ[𝓝 x]deriv (fractionalChart α ν):=by
      filter_upwards [(isOpen_lt (continuous_const.add (continuous_id.div_const 8)) (continuous_const : Continuous (fun _:ℝ=>(0:ℝ)))).mem_nhds h] with y hy
      exact (hdneg y hy).deriv.symm
    rw[←HE.deriv_eq]
    have H:=((Real.hasDerivAt_rpow_const (p:=α-1) (x:=-ν-x/8) (Or.inl hpos.ne')).comp x
      ((hasDerivAt_const x (-ν)).sub ((hasDerivAt_id x).div_const 8))).const_mul (-α/8)
    have H':deriv (fun y:ℝ=> -α/8*(-ν-y/8)^(α-1)) x=(-α/8*((α-1)*(-ν-x/8)^(α-1-1)*(0-1/8))):=H.deriv
    rw[H',abs_of_neg h,show -(ν+x/8)=-ν-x/8 by ring,show α-1-1=α-2 by ring]
    ring_nf
  · have HE:(fun y:ℝ=>α/8*(ν+y/8)^(α-1))=ᶠ[𝓝 x]deriv (fractionalChart α ν):=by
      filter_upwards [(isOpen_lt (continuous_const : Continuous (fun _:ℝ=>(0:ℝ))) (continuous_const.add (continuous_id.div_const 8))).mem_nhds h] with y hy
      exact (hd y hy).deriv.symm
    rw[←HE.deriv_eq]
    have H:=((Real.hasDerivAt_rpow_const (p:=α-1) (x:=ν+x/8) (Or.inl h.ne')).comp x
      ((hasDerivAt_const x ν).add ((hasDerivAt_id x).div_const 8))).const_mul (α/8)
    have H':deriv (fun y:ℝ=>α/8*(ν+y/8)^(α-1)) x=(α/8*((α-1)*(ν+x/8)^(α-1-1)*(0+1/8))):=H.deriv
    rw[H',abs_of_pos h,show α-1-1=α-2 by ring]
    ring_nf

theorem fractionalChart_class (α ν:ℝ)(hα:0<α)(hα1:α<1)(hν:1/2 < |ν|):
    ∃C:ℕ→ℝ,∃c>0,(∀j,0≤C j)∧9*C 2/2≤C 0∧3*C 2≤C 1∧
      ActualCFJLZPhaseClass C c (fractionalChart α ν):=by
  let φ:=fractionalChart α ν
  let I:=Icc (-3:ℝ) 3
  have hI:I⊆Ioo (-4:ℝ) 4:=fun x hx=>⟨by linarith[hx.1],by linarith[hx.2]⟩
  have hSmooth:=fractionalChart_smoothOn α ν hν
  have hCont:∀j,ContinuousOn (iteratedDeriv j φ) I:=by
    intro j
    have H:∀j:ℕ,ContDiffOn ℝ ∞ (iteratedDeriv j φ) (Ioo (-4:ℝ) 4):=by
      intro j
      induction j with
      | zero=>simpa using hSmooth
      | succ j ih=>rw[iteratedDeriv_succ];exact ih.deriv_of_isOpen isOpen_Ioo (by simp)
    exact (H j).continuousOn.mono hI
  have hBound:∀j:ℕ,∃B≥0,∀x∈I,|iteratedDeriv j φ x|≤B:=by
    intro j
    obtain ⟨B,hB⟩:=isCompact_Icc.exists_bound_of_continuousOn (hCont j)
    refine ⟨max 0 B,le_max_left _ _,?_⟩
    intro x hx
    exact (by simpa only[Real.norm_eq_abs] using hB x hx : |iteratedDeriv j φ x|≤B).trans (le_max_right _ _)
  choose B hB hB' using hBound
  let C:=fun j=>if j<2 then B j+5*B 2 else B j
  have hC:∀j,0≤C j:=fun j=>by dsimp[C];split_ifs <;> positivity[hB j,hB 2]
  have hNonzero:∀x∈I,0 < |iteratedDeriv 2 φ x|:=by
    intro x hx
    rw[fractionalChart_second α ν hν x (hI hx),abs_mul,abs_div,abs_mul,abs_of_pos hα,abs_of_neg (by linarith:α-1<0)]
    apply mul_pos
    · exact div_pos (mul_pos hα (by linarith)) (by norm_num)
    · have hN:0 < |ν+x/8|:=by
        apply abs_pos.mpr
        intro he
        have H:|ν|=|x|/8:=by rw[show ν= -x/8 by linarith,abs_div,abs_neg,abs_of_pos (by norm_num:0<(8:ℝ))]
        have HX:|x|≤3:=abs_le.mpr hx
        linarith
      rw[abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_pos_of_pos hN _
  obtain ⟨z,hz,hmin⟩:=isCompact_Icc.exists_isMinOn (show I.Nonempty from ⟨0,by dsimp[I];norm_num⟩) (hCont 2).abs
  let c:=|iteratedDeriv 2 φ z|
  refine ⟨C,c,hNonzero z hz,hC,by dsimp[C];norm_num;linarith[hB 0,hB 2],by dsimp[C];norm_num;linarith[hB 1,hB 2],?_⟩
  refine ⟨hSmooth.mono (fun x hx=>hI ⟨hx.1.le,hx.2.le⟩),?_,?_⟩
  · intro j x hx
    exact (hB' j x ⟨hx.1.le,hx.2.le⟩).trans (by dsimp[C];split_ifs <;> linarith[hB 2])
  · intro x hx
    exact hmin ⟨hx.1.le,hx.2.le⟩
end
end R532
