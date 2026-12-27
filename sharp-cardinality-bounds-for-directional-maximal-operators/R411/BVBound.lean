module

public import R411.ChanTestTransfer
public import R411.ChanDoubleSample
public import R411.FourierIntegralBridge
public import R411.SmoothHilbertPhysical

/-! ## R411.ChanRawAdapter -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 3500000

def chanRawConst (d:ℕ)(K:ℝ):ℝ:=(d+2:ℕ)*(K+d+1)

/-- Convert the synchronous occupied levels into the exact raw Chan tree
with a separate analytic root and terminal leaves. The original
branching at most 2b, literal assigned cap 2q/b^j, and arbitrary-plane
crossing exponents remain. -/
theorem chanRaw_of_levels {d F:ℕ}{Q:Type}[Fintype Q]{y:Q→DVec d}
    {q K A:ℝ}{b J p:ℕ}(hd:2≤d)(hb:2≤b)(hq:1≤q)(hK:0≤K)
    (hJ:(b:ℝ)^J≤q)(hJ':q<(b:ℝ)^(J+1))
    (hy:geometryGeneralPosition y)
    (H:ChanHierarchyLevels d F Q (Fin d↪Q) y (geometryTestFamily y hy) q b J p A)
    (cross:∀ j≤J,(chanMaxCross (H.level j).P (geometryTestFamily y hy):ℝ)≤
      K*(((b:ℝ)^j)^(α d)+((b:ℝ)^j)^(β d)*Real.log (2+q))):
    Nonempty (ActualChanRawTree d b (2*b) (max d (2*b)) F (chanRawConst d K) q Q y):=by
  let P (j:ℕ):= (H.level j).P
  let I (j:ℕ):Type := match j with
    | 0 => Unit
    | j+1 => (P j).I
  let instI (j:ℕ):Fintype (I j):= match j with
    | 0 => inferInstance
    | j+1 => (P j).instI
  letI (j:ℕ):Fintype (I j):=instI j
  let cell (j:ℕ):I j→Set (DVec d) := match j with
    | 0 => fun _=>univ
    | j+1 => (P j).cell
  let leaf (j:ℕ):I j→Bool := match j with
    | 0 => fun _=>false
    | j+1 => fun i=>decide (J≤j ∨ Fintype.card ((P j).fiber i)≤d)
  let path (a:Q):∀ j,I j:=fun j=>match j with
    | 0 => ()
    | j+1 => (P j).path a
  let par (j:ℕ):I (j+1)→I j:=match j with
    | 0 => fun _=>()
    | j+1 => H.parent j
  let L (j:ℕ):ℕ := match j with
    | 0 => 1
    | j+1 => (d+2)*(chanMaxCross (P j) (geometryTestFamily y hy)+d)
  have pathEq (j:ℕ)(a:Q):par j (path a (j+1))=path a j:=by
    cases j with
    | zero=>rfl
    | succ j=>exact H.hPath j a
  have bR:0<(b:ℝ):=by exact_mod_cast (by omega:0<b)
  have b1:1≤(b:ℝ):=by exact_mod_cast (by omega:1≤b)
  have Hlog:0≤Real.log (2+q):=Real.log_nonneg (by linarith)
  have Bβ:0 ≤ β d:=(tree_exponents_order hd).1.le.trans (tree_exponents_order hd).2.1.le
  have Bα:0 ≤ α d:=Bβ.trans (tree_exponents_order hd).2.2.le
  have Bpositive:0≤chanRawConst d K:=by unfold chanRawConst;positivity
  refine ⟨{
    J:=J
    hJ:=hJ
    I:=I
    instI:=instI
    C:=cell
    leaf:=leaf
    par:=par
    path:=path
    hpath:=fun a j=>pathEq j a
    hEnd:=?_ 
    L:=L
    hcross:=?_
    hbranch:=?_
    hL:=?_
    hCard:=?_
    hLeafCard:=?_
    A:=fun j=>(P j).a
    c:=fun j=>(P j).c
    hA:=fun j=>(P j).hA
    hC:=fun j i _=>rfl
    hbounded:=fun j i _=>(P j).hBound i
    hMem:=fun a j _=>(P j).hMem a
    hNonleafCard:=?_ }⟩
  · intro a
    change decide (J≤J ∨ Fintype.card ((P J).fiber ((P J).path a))≤d)=true
    simp
  · intro j hj ξ
    cases j with
    | zero=>
      apply (Finset.card_le_univ _).trans_eq
      change Fintype.card Unit=1
      simp
    | succ j=>
      change (Finset.univ.filter (fun i:(P j).I=>ξ∈(if j+1=0 then univ else
        if leaf (j+1) i then ∅ else actualCrossMask ((P j).cell i)))).card≤_
      simp only [Nat.succ_ne_zero,if_false]
      apply (Finset.card_le_card (t:=Finset.univ.filter (fun i:(P j).I=>ξ∈actualCrossMask ((P j).cell i))) ?_).trans
        (chanMaxCross_actual (P j) hy ξ)
      intro i hi
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
      split_ifs at hi with Hleaf
      · exact False.elim hi
      · exact hi
  · intro j hj i
    cases j with
    | zero=>
      exact ((Finset.card_le_univ _).trans_eq H.hRoot).trans (by omega)
    | succ j=>exact H.hBranch j i
  · intro j hj
    cases j with
    | zero=>
      simp only [L,Nat.cast_one,pow_zero,Real.one_rpow,one_mul]
      exact le_add_of_nonneg_right (mul_nonneg Bpositive (by linarith))
    | succ j=>
      have hj':j≤J:=by omega
      have hT:((b:ℝ)^j)≤(b:ℝ)^(j+1):=pow_le_pow_right₀ b1 (by omega)
      have pa:=Real.rpow_le_rpow (by positivity:(0:ℝ)≤(b:ℝ)^j) hT Bα
      have pb:=Real.rpow_le_rpow (by positivity:(0:ℝ)≤(b:ℝ)^j) hT Bβ
      let U:=((b:ℝ)^j)^(α d)+((b:ℝ)^j)^(β d)*Real.log (2+q)
      let V:=((b:ℝ)^(j+1))^(α d)+((b:ℝ)^(j+1))^(β d)*Real.log (2+q)
      have UV:U≤V:=add_le_add pa (mul_le_mul_of_nonneg_right pb Hlog)
      have V1:1≤V:=by
        have H:=Real.one_le_rpow (one_le_pow₀ b1 (n:=j+1)) Bα
        have H2:=mul_nonneg (Real.rpow_nonneg (by positivity:0≤(b:ℝ)^(j+1)) (β d)) Hlog
        dsimp[V];linarith
      have CM:(chanMaxCross (P j) (geometryTestFamily y hy):ℝ)≤K*V:=(cross j hj').trans (mul_le_mul_of_nonneg_left UV hK)
      have D:(d:ℝ)≤(d:ℝ)*V:=le_mul_of_one_le_right (Nat.cast_nonneg _) V1
      have VC:0≤V:=by linarith
      change (((d+2)*(chanMaxCross (P j) (geometryTestFamily y hy)+d):ℕ):ℝ)≤1+chanRawConst d K*V
      unfold chanRawConst
      push_cast
      have F:=mul_le_mul_of_nonneg_left (add_le_add CM D) (show 0≤(d:ℝ)+2 by positivity)
      nlinarith only [F,show 0≤((d:ℝ)+2)*V by positivity]
  · intro j hj i hl
    have Hc: (Fintype.card ((P j).fiber i):ℝ)≤2*q/chanLevelSize b J j :=(H.level j).hCap i
    rw [show chanLevelSize b J j=(b:ℝ)^j by simp [chanLevelSize,min_eq_left hj]] at Hc
    have e:Fintype.card {a:Q//path a (j+1)=i}=Fintype.card ((P j).fiber i):=by
      apply Fintype.card_congr
      exact Equiv.refl _
    rw [e];exact Hc
  · intro j hj i hl
    have Lf : J≤j ∨ Fintype.card ((P j).fiber i)≤d:=of_decide_eq_true hl
    have eq:Fintype.card {a:Q//path a (j+1)=i}=Fintype.card ((P j).fiber i):=by
      apply Fintype.card_congr
      exact Equiv.refl _
    rw [eq]
    rcases Lf with Jle|small
    · have e:j=J:=by omega
      have C: (Fintype.card ((P j).fiber i):ℝ)≤2*q/(b:ℝ)^J:=by
        have HH:(Fintype.card ((P j).fiber i):ℝ)≤2*q/chanLevelSize b J j:=(H.level j).hCap i
        rw [show chanLevelSize b J j=(b:ℝ)^J by simp [chanLevelSize,min_eq_right Jle]] at HH
        exact HH
      have qv:q<(b:ℝ)*(b:ℝ)^J:=by simpa only [pow_succ'] using! hJ'
      have c:2*q/(b:ℝ)^J<2*(b:ℝ):=(div_lt_iff₀ (by positivity)).mpr (by nlinarith)
      exact (Nat.cast_le.mp (show (Fintype.card ((P j).fiber i):ℝ)≤((2*b:ℕ):ℝ) by push_cast;linarith [C,c])).trans (le_max_right _ _)
    · exact small.trans (le_max_left _ _)
  · intro j i hl
    have Hf:¬(J≤j ∨ Fintype.card ((P j).fiber i)≤d):=of_decide_eq_false hl
    have eq:Fintype.card {a:Q//path a (j+1)=i}=Fintype.card ((P j).fiber i):=by
      apply Fintype.card_congr
      exact Equiv.refl _
    rw [eq];omega

end
end R411

end

/-! ## R411.ChanRawSmall -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 1500000

/-- A small finite label family (including the empty family) has a raw
tree with one terminal cell, with no test family nonemptiness required.
The same uniform b, 2b, max(d,2b), d+3 and Ccross can be used. -/
theorem chanRaw_small {d b:ℕ}{Q:Type}[Fintype Q]{y:Q→DVec d}{q Ccross:ℝ}
    (hd:2≤d)(hb:2≤b)(hq:1≤q)(hC:0≤Ccross)
    (small:Fintype.card Q≤d):
    Nonempty (ActualChanRawTree d b (2*b) (max d (2*b)) (d+3) Ccross q Q y):=by
  let leaf (j:ℕ)(_ : Unit):Bool:=decide (0<j)
  refine ⟨{
    J:=0
    hJ:=by simpa
    I:=fun _=>Unit
    instI:=fun _=>inferInstance
    C:=fun j _=>if j=0 then univ else geometryPolytope (chanRootA d) (chanRootC d)
    leaf:=leaf
    par:=fun _ _=>()
    path:=fun _ _=>()
    hpath:=fun _ _=>rfl
    hEnd:=by intro a;change decide (0<1)=true;decide
    L:=fun _=>1
    hcross:=?_
    hbranch:=?_
    hL:=?_
    hCard:=?_
    hLeafCard:=?_
    A:=fun _ _=>chanRootA d
    c:=fun _ _=>chanRootC d
    hA:=fun _ _ j=>chanRootA_nonzero (by omega) j
    hC:=by intro j i h;simp
    hbounded:=fun _ _ _=>?_
    hMem:=?_
    hNonleafCard:=?_ }⟩
  · intro j hj ξ
    exact (Finset.card_le_univ _).trans_eq (by simp)
  · intro j hj i
    calc
      _≤Fintype.card Unit:=Finset.card_le_univ _
      _=1:=by simp
      _≤2*b:=by omega
  · intro j hj
    have J:j=0:=by omega
    subst j
    simp only [pow_zero,Real.one_rpow,one_mul,Nat.cast_one]
    exact le_add_of_nonneg_right (mul_nonneg hC (by linarith [Real.log_nonneg (show 1≤2+q by linarith)]))
  · intro j hj i hl
    change decide (0<j+1)=false at hl
    simp at hl
  · intro j hj i hl
    have H:Fintype.card {a:Q //()=i}≤Fintype.card Q:=Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have B:=H.trans (small.trans (le_max_left d (2*b)))
    convert B using 1
    congr 1
    exact Subsingleton.elim _ _
  · simpa using! chanRoot_bounded (d:=d) (by omega)
  · intro a j h
    change decide (0<j+1)=false at h
    simp at h
  · intro j i h
    change decide (0<j+1)=false at h
    simp at h

end
end R411

end

/-! ## R411.ChanFinal -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

/-- Chan's actual geometric partition hierarchy, with all finite
hyperplane counting, capacity refinement and global crossing
coordination proved. Uniform in every labelled general-position chart
configuration and every real cardinality bound q≥1. -/
theorem actualChanRawHierarchy_proved (d:ℕ) (hd:2 ≤ d) :
    ActualChanRawHierarchy d := by
  cases d with
  | zero => omega
  | succ r =>
    let d:=r+1
    let F:=d+3
    let K:=chanArrangementConstant d F
    have hK:0 < K := by dsimp[K,chanArrangementConstant];positivity
    obtain ⟨b,m,p,hb,hm,hKb,hGrowth,hPenalty,hp⟩:=
      chanRefinement_parameters (d:=d) hd (d+1) hK (by norm_num : 0 < (2:ℝ))
    let A:=Real.exp 2*(16*(m:ℝ)*2*chanVertexCoeff d b K)
    have hA:0 ≤ A:=by dsimp[A,K,chanVertexCoeff,chanArrangementConstant];positivity
    let K0:=chanHierarchyConst d b A
    have hK0:0 < K0:=by dsimp[K0,chanHierarchyConst];positivity
    let B:=max d (2*b)
    let Ccross:ℝ:=chanRawConst d K0
    have hCcross:0 < Ccross:=by dsimp[Ccross,chanRawConst];positivity
    refine ⟨b,2*b,B,F,Ccross,by omega,by omega,by dsimp[F];omega,hCcross,?_⟩
    intro Q instQ q hq hcard y hy hgen
    by_cases hSmall:Fintype.card Q ≤ d
    · exact chanRaw_small hd (by omega : 2 ≤ b) hq hCcross.le hSmall
    · have hbig:d+1 ≤ Fintype.card Q:=by omega
      letI:Nonempty Q:=Fintype.card_pos_iff.mp (by omega)
      let H:=Fin d ↪ Q
      letI : Nonempty H := Function.Embedding.nonempty_of_card_le (by simpa [H] using! (show d ≤ Fintype.card Q by omega))
      let ξ:H→DVec (d+1):=geometryTestFamily y hgen
      let a(h:H):DVec d:=chanTestTail (ξ h)
      let c(h:H):ℝ:=ξ h 0
      have hFreq:∀ h,actualChartFrequency (c h) (a h)=ξ h:=fun h=>chanTestFreq_tail (ξ h)
      have hyinj:Function.Injective y:=geometryGeneralPosition_injective (by omega : 0 < d) y hgen
      obtain ⟨J,hJ,hJ'⟩:=chanLevelIndex_exists hq (by omega : 2 ≤ b)
      have hCapacity (P:ChanPartitionCells d F Q y) (cap:ℕ) (hcap:0 < cap) : ChanCapacityReceiver P b cap :=
        chanCapacityReceiver_actual (by omega : 0 < d) (by dsimp[F];omega) hcap hyinj P
      obtain ⟨L⟩:=chanHierarchyLevels_exists (r:=r) y a c hd (by omega : 2 ≤ b) hm hy hq hGrowth hKb hPenalty hcard hJ hCapacity
      have hFreqFun : (fun h=>actualChartFrequency (c h) (a h))=geometryTestFamily y hgen := funext hFreq
      rw [hFreqFun] at L
      let f (j:ℕ):ℝ := chanMaxCross (L.level j).P (geometryTestFamily y hgen)
      have hL0:f 0 ≤ 1 := by
        have H1:=chanMaxCross_le_card (L.level 0).P (geometryTestFamily y hgen)
        rw [L.hRoot] at H1
        change (chanMaxCross (L.level 0).P (geometryTestFamily y hgen):ℝ) ≤ 1
        exact_mod_cast H1
      have hLM:Real.log (Fintype.card H:ℝ) ≤ (d:ℝ)*Real.log (2+q):=
        chanTest_log_bound hq hcard
      have hLR (j:ℕ) (hj:j < J) : f (j+1) ≤ (p:ℝ)*f j+2*(b:ℝ)*Real.log (Fintype.card H:ℝ)+
          4*(b:ℝ)*A*((b:ℝ)^j)^(α d) := L.hRec j hj
      have hBound := chanCross_recurrence_bound (d:=d) hd (by omega : 2 ≤ b) hA hq hLM hp f hL0 hLR
      exact chanRaw_of_levels hd (by omega : 2 ≤ b) hq hK0.le hJ hJ' hgen L hBound

/-- All three actual paper theorems, without any assumed Chan hierarchy
or other geometric/analytic target receiver. -/
theorem paper_R411_main_unconditional : PaperR411MainTheorems :=
  paper_R411_main_from_raw_Chan_hierarchy actualChanRawHierarchy_proved

-- Audit in scripts/auxiliary.json
-- Audit in scripts/auxiliary.json
end
end R411

end

/-! ## R411.VerifiedTheorems -/

@[expose] public section
namespace R411

/-- Exact actual statement of paper Theorem 1.1: all three operators,
all finite nonzero direction sets, all n≥3, N≥1, 1<p≤2 and weak (1,1),
including lower witnesses and almost-everywhere principal values. -/
theorem verified_theorem_1_1 : PaperLineTheorem := paper_R411_main_unconditional.1

/-- Exact actual statement of paper Theorem 1.2: direction-dependent
Mikhlin multipliers with the stated seminorms, including sharpness. -/
theorem verified_theorem_1_2 : PaperMikhlinTheorem := paper_R411_main_unconditional.2.1

/-- Exact actual statement of paper Theorem 1.3: thin positive
subspace averages in every codimension ≥2, with arbitrary nonempty
positive radius sets, lower witnesses and weak (1,1). -/
theorem verified_theorem_1_3 : PaperThinTheorem := paper_R411_main_unconditional.2.2

-- Audit in scripts/auxiliary.json
-- Audit in scripts/auxiliary.json
-- Audit in scripts/auxiliary.json
end R411

end

/-! ## R411.OffsetModulation -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

/-- Source-only draft: direct common physical modulation receiver for the
fixed offsets of §8. No claim of kernel acceptance until independently checked. -/
def actualFrequencyShiftModulation {n : ℕ} (t : DVec n) (u : ActualL2 n) : ActualL2 n :=
  (actualFourierL2 n).symm (actualTranslate t (actualFourierL2 n u))

lemma actualFrequencyShiftModulation_norm {n : ℕ} (t : DVec n) (u : ActualL2 n) :
    ‖actualFrequencyShiftModulation t u‖ = ‖u‖ := by
  rw [actualFrequencyShiftModulation, (actualFourierL2 n).symm.norm_map,
    actualTranslate_norm, (actualFourierL2 n).norm_map]

lemma actualFrequencyShiftModulation_continuous {n : ℕ} (t : DVec n) :
    Continuous (actualFrequencyShiftModulation t) := by
  exact (actualFourierL2 n).symm.continuous.comp
    ((actualTranslate t).continuous.comp (actualFourierL2 n).continuous)

lemma actualFourierL2_inverse_on_schwartz {n : ℕ} (f : 𝓢(DVec n,ℂ)) :
    (actualFourierL2 n).symm (schwartzEmbed n f)=
      schwartzEmbed n ((FourierTransform.fourierCLE ℂ 𝓢(DVec n, ℂ)).symm f) := by
  apply (actualFourierL2 n).injective
  rw [LinearIsometryEquiv.apply_symm_apply, actualFourierL2_on_schwartz]
  congr 1
  exact ((FourierTransform.fourierCLE ℂ 𝓢(DVec n, ℂ)).apply_symm_apply f).symm

lemma translateInverseFourier_integral {n : ℕ} (t : DVec n) (f : DInput n) (x : DVec n) :
    𝓕⁻ (fun ξ=>f (ξ+t)) x=(translationPhase (-t)).m x*𝓕⁻ f x := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg,
    translateFourier_integral]
  congr 1
  simp [translationPhase,inner_neg_left,inner_neg_right]

lemma actualSymbolMul_continuous {n : ℕ} (m : ActualSymbol n) : Continuous (actualSymbolMul m) := by
  have H : Continuous (actualFourierMultiplier m) :=
    ((actualFourierMultiplierLM m).mkContinuous m.C (actualFourierMultiplier_norm_le m)).continuous
  have he : actualSymbolMul m = fun f => actualFourierL2 n (actualFourierMultiplier m ((actualFourierL2 n).symm f)) := by
    funext f
    simp [actualFourierMultiplier]
  rw [he]
  exact (actualFourierL2 n).continuous.comp (H.comp (actualFourierL2 n).symm.continuous)

/-- Exact physical common phase, proved using true inverse Schwartz Fourier translation and density, not assumed as an intertwining law. -/
theorem actualFrequencyShiftModulation_eq_mul {n : ℕ} (t : DVec n) (u : ActualL2 n) :
    actualFrequencyShiftModulation t u=actualSymbolMul (translationPhase (-t)) u := by
  refine actualSchwartz_dense.induction_on u (isClosed_eq
    (actualFrequencyShiftModulation_continuous t) (actualSymbolMul_continuous (translationPhase (-t)))) ?_
  intro f
  let g := SchwartzMap.fourierTransformCLM ℂ f
  have he : (FourierTransform.fourierCLE ℂ 𝓢(DVec n, ℂ)).symm g=f :=
    (FourierTransform.fourierCLE ℂ 𝓢(DVec n, ℂ)).symm_apply_apply f
  change actualFrequencyShiftModulation t (schwartzEmbed n f) = actualSymbolMul (translationPhase (-t)) (schwartzEmbed n f)
  rw [actualFrequencyShiftModulation,actualFourierL2_on_schwartz,actualTranslate_schwartz,
    actualFourierL2_inverse_on_schwartz]
  apply Lp.ext
  filter_upwards [((FourierTransform.fourierCLE ℂ 𝓢(DVec n, ℂ)).symm (translateSchwartz t g)).coeFn_toLp (p := 2) (by norm_num) volume,
    actualSymbolMul_ae (translationPhase (-t)) (schwartzEmbed n f), f.coeFn_toLp (p := 2) (by norm_num) volume] with x h1 h2 h3
  change (schwartzEmbed n ((FourierTransform.fourierCLE ℂ 𝓢(DVec n, ℂ)).symm (translateSchwartz t g))) x = _ at h1
  change (schwartzEmbed n f) x = _ at h3
  change (schwartzEmbed n ((FourierTransform.fourierCLE ℂ 𝓢(DVec n, ℂ)).symm (translateSchwartz t g))) x = _
  rw [h1,h2,h3]
  change ((FourierTransform.fourierCLE ℂ 𝓢(DVec n, ℂ)).symm (translateSchwartz t g)) x=(translationPhase (-t)).m x*f x
  rw [FourierTransform.fourierCLE_symm_apply]
  change ((𝓕⁻ (translateSchwartz t g) : 𝓢(DVec n,ℂ)) : DVec n→ℂ) x = _
  rw [← SchwartzMap.fourierInv_coe]
  rw [show (translateSchwartz t g : DVec n→ℂ) = (fun ξ=>g (ξ+t)) from funext (translateSchwartz_apply t g)]
  rw [translateInverseFourier_integral]
  congr 1
  simpa [FourierTransform.fourierCLE_symm_apply,← SchwartzMap.fourierInv_coe] using! congrArg (fun h : 𝓢(DVec n,ℂ)=>h x) he

lemma actualFrequencyShiftModulation_norm_ae {n : ℕ} (t : DVec n) (u : ActualL2 n) :
    ∀ᵐ x : DVec n ∂volume, ‖actualFrequencyShiftModulation t u x‖=‖u x‖ := by
  rw [actualFrequencyShiftModulation_eq_mul]
  filter_upwards [actualSymbolMul_ae (translationPhase (-t)) u] with x hx
  rw [hx,norm_mul]
  have h : ‖(translationPhase (-t)).m x‖=1 := by
    rw [translationPhase,Complex.norm_exp];simp
  rw [h,one_mul]

def fixedHalfspaceSet {n : ℕ} (v : DVec n) (s : ℝ) : Set (DVec n) :=
  {ξ | s < inner ℝ ξ v}
lemma fixedHalfspaceSet_measurable {n : ℕ} (v : DVec n) (s : ℝ) :
    MeasurableSet (fixedHalfspaceSet v s) :=
  measurableSet_lt measurable_const (show Measurable (fun ξ : DVec n => inner ℝ ξ v) by fun_prop)
def actualFixedHalfspace {n : ℕ} (v : DVec n) (s : ℝ) (f : ActualL2 n) : ActualL2 n :=
  actualFourierProjection (fixedHalfspaceSet v s) (fixedHalfspaceSet_measurable v s) f

/-- Exact frequency threshold translation for the common shift. -/
theorem actualFixedHalfspace_shift {n : ℕ} (v t : DVec n) (s : ℝ)
    (ht : inner ℝ t v=s) (u : ActualL2 n) :
    actualFixedHalfspace v s u = actualFrequencyShiftModulation (-t)
      (actualFixedHalfspace v 0 (actualFrequencyShiftModulation t u)) := by
  apply (actualFourierL2 n).injective
  rw [actualFrequencyShiftModulation,LinearIsometryEquiv.apply_symm_apply]
  apply Lp.ext
  have h1 := actualFourierProjection_freq_ae (fixedHalfspaceSet v s) (fixedHalfspaceSet_measurable v s) u
  have h2 := actualTranslate_ae (-t) (actualFourierL2 n (actualFixedHalfspace v 0 (actualFrequencyShiftModulation t u)))
  have h3 := (measurePreserving_add_right (volume : Measure (DVec n)) (-t)).quasiMeasurePreserving.ae
    (actualFourierProjection_freq_ae (fixedHalfspaceSet v 0) (fixedHalfspaceSet_measurable v 0) (actualFrequencyShiftModulation t u))
  have h4 : (actualFourierL2 n (actualFrequencyShiftModulation t u):DVec n→ℂ)=ᵐ[volume]
      fun ξ=>actualFourierL2 n u (ξ+t) := by
    rw [actualFrequencyShiftModulation,LinearIsometryEquiv.apply_symm_apply]
    exact actualTranslate_ae t (actualFourierL2 n u)
  have h5 := (measurePreserving_add_right (volume : Measure (DVec n)) (-t)).quasiMeasurePreserving.ae h4
  filter_upwards [h1,h2,h3,h5] with ξ a b c d
  change (actualFourierL2 n (actualFixedHalfspace v s u)) ξ=_
  change (actualFourierL2 n (actualFixedHalfspace v s u)) ξ = _ at a
  change (actualFourierL2 n (actualFixedHalfspace v 0 (actualFrequencyShiftModulation t u))) (ξ+(-t)) = _ at c
  rw [a,b,c]
  have he : ξ+(-t)∈fixedHalfspaceSet v 0 ↔ ξ∈fixedHalfspaceSet v s := by
    change 0 < inner ℝ (ξ+(-t)) v ↔ s < inner ℝ ξ v
    rw [inner_add_left,inner_neg_left,ht]
    simpa [sub_eq_add_neg] using! (sub_pos : 0 < inner ℝ ξ v - s ↔ s < inner ℝ ξ v)
  by_cases h : ξ∈fixedHalfspaceSet v s
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem (he.mpr h),d]
    congr 1;abel
  · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (fun hn=>h (he.mp hn))]

end
end R411

end

/-! ## R411.BVStep -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000

/-- A right-sampled step approximation: the coefficient increment appears
strictly past the left endpoint. At knots the prior step is exact. -/
def bvStep (m : ℝ→ℂ) (a : ℕ→ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  m (a 0) + ∑ i ∈ Finset.range k, if a i < x then m (a (i+1)) - m (a i) else 0

lemma bvStep_measurable (m : ℝ→ℂ) (a : ℕ→ℝ) (k : ℕ) :
    Measurable (bvStep m a k) := by
  unfold bvStep
  apply measurable_const.add
  exact Finset.measurable_fun_sum _ (fun i _ =>
    measurable_const.piecewise (measurableSet_lt measurable_const measurable_id) measurable_const)

lemma bvStep_variation_sum (m : ℝ→ℂ) (a : ℕ→ℝ) (ha : Monotone a) (k : ℕ)
    (hm : BoundedVariationOn m univ) :
    ∑ i ∈ Finset.range k, ‖m (a (i+1))-m (a i)‖ ≤ (eVariationOn m univ).toReal := by
  have h := eVariationOn.sum_le (f:=m) (s:=univ) (n:=k) ha (fun _=>mem_univ _)
  simp_rw [edist_dist,dist_eq_norm] at h
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)] at h
  have hh := ENNReal.toReal_mono hm h
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hh
  exact hh

lemma bvStep_norm_bound (m : ℝ→ℂ) (a : ℕ→ℝ) (ha : Monotone a) (k : ℕ)
    (hm : BoundedVariationOn m univ) (x : ℝ) :
    ‖bvStep m a k x‖ ≤ ‖m (a 0)‖ + (eVariationOn m univ).toReal := by
  unfold bvStep
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i hi => ?_).trans (bvStep_variation_sum m a ha k hm)
  split_ifs <;> simp

/-- If the strict cut includes exactly an initial segment of the knots,
the complex step sum telescopes to the sampled genuine symbol value. -/
lemma bvStep_eq_prefix (m : ℝ→ℂ) (a : ℕ→ℝ) {k j : ℕ} (hjk : j≤k) (x : ℝ)
    (hx : ∀ i<k, a i<x ↔ i<j) :
    bvStep m a k x = m (a j) := by
  have ht : ∀ i ∈ Finset.range k, (if a i<x then m (a (i+1))-m (a i) else 0) =
      if i<j then m (a (i+1))-m (a i) else 0 := by
    intro i hi
    by_cases h : i<j
    · simp [h,(hx i (Finset.mem_range.mp hi)).mpr h]
    · have hneg : ¬a i<x := fun hh => h ((hx i (Finset.mem_range.mp hi)).mp hh)
      simp only [if_neg h,if_neg hneg]
  unfold bvStep
  rw [Finset.sum_congr rfl ht]
  rw [← Finset.sum_filter]
  have hs : (Finset.range k).filter (fun i=>i<j) = Finset.range j := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    exact ⟨fun h=>h.2,fun h=>⟨h.trans_le hjk,h⟩⟩
  rw [hs]
  have htel (r : ℕ) : m (a 0) + ∑ i ∈ Finset.range r,(m (a (i+1))-m (a i)) = m (a r) := by
    induction r with
    | zero => simp
    | succ r hr =>
      rw [Finset.sum_range_succ,←add_assoc,hr]
      abel
  exact htel j

end
end R411

end

/-! ## R411.BVGrid -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1800000

def bvGrid (j i : ℕ) : ℝ := -(j:ℝ)+(i:ℝ)/((j:ℝ)+1)
def bvGridCount (j : ℕ) : ℕ := 2*j*(j+1)
def bvGridIndex (j : ℕ) (x : ℝ) : ℕ := ⌈(x+(j:ℝ))*((j:ℝ)+1)⌉₊
def bvGridStep (m : ℝ→ℂ) (j : ℕ) : ℝ→ℂ := bvStep m (bvGrid j) (bvGridCount j)

lemma bvGrid_monotone (j : ℕ) : Monotone (bvGrid j) := by
  intro i k h
  unfold bvGrid
  gcongr

lemma bvGrid_index_le (j : ℕ) {x : ℝ} (hx : x≤(j:ℝ)) :
    bvGridIndex j x ≤ bvGridCount j := by
  rw [bvGridIndex,Nat.ceil_le]
  unfold bvGridCount
  push_cast
  have h : 0≤(j:ℝ)+1 := by positivity
  exact (mul_le_mul_of_nonneg_right (add_le_add_left hx (j:ℝ)) h).trans_eq (by ring)

lemma bvGrid_prefix (j i : ℕ) (x : ℝ) :
    bvGrid j i<x ↔ i<bvGridIndex j x := by
  rw [bvGridIndex,Nat.lt_ceil]
  unfold bvGrid
  have h : 0<(j:ℝ)+1 := by positivity
  constructor
  · intro hi
    exact (div_lt_iff₀ h).mp (by linarith)
  · intro hi
    have H := (div_lt_iff₀ h).mpr hi
    linarith

lemma bvGrid_sample_bounds (j : ℕ) {x : ℝ} (hx : -(j:ℝ)≤x) :
    x≤bvGrid j (bvGridIndex j x) ∧
    bvGrid j (bvGridIndex j x) < x+1/((j:ℝ)+1) := by
  have h : 0 < (j:ℝ)+1 := by positivity
  have h0 : 0≤(x+(j:ℝ))*((j:ℝ)+1) := mul_nonneg (by linarith) h.le
  have h1 := Nat.le_ceil ((x+(j:ℝ))*((j:ℝ)+1))
  have h2 := Nat.ceil_lt_add_one h0
  unfold bvGrid bvGridIndex
  constructor
  · have H := (le_div_iff₀ h).mpr h1
    linarith
  · have H : ((⌈(x+(j:ℝ))*((j:ℝ)+1)⌉₊:ℕ):ℝ)/((j:ℝ)+1) < x+(j:ℝ)+1/((j:ℝ)+1) := by
      apply (div_lt_iff₀ h).mpr
      convert h2 using 1
      field_simp
    linarith

lemma bvGridStep_eq (m : ℝ→ℂ) (j : ℕ) {x : ℝ} (hx : x≤(j:ℝ)) :
    bvGridStep m j x = m (bvGrid j (bvGridIndex j x)) := by
  exact bvStep_eq_prefix m (bvGrid j) (bvGrid_index_le j hx) x
    (fun i hi=>bvGrid_prefix j i x)

lemma bvGridStep_tendsto (m : ℝ→ℂ)
    (hm : ∀ x, ContinuousWithinAt m (Ici x) x) (x : ℝ) :
    Tendsto (fun j : ℕ=>bvGridStep m j x) atTop (nhds (m x)) := by
  have hN : ∀ᶠ j : ℕ in atTop, |x|≤(j:ℝ) :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop |x|)
  have hl : ∀ᶠ j : ℕ in atTop, x≤bvGrid j (bvGridIndex j x) := by
    filter_upwards [hN] with j hj
    exact (bvGrid_sample_bounds j (by linarith [neg_abs_le x])).1
  have hu : ∀ᶠ j : ℕ in atTop, bvGrid j (bvGridIndex j x)≤x+1/((j:ℝ)+1) := by
    filter_upwards [hN] with j hj
    exact (bvGrid_sample_bounds j (by linarith [neg_abs_le x])).2.le
  have ht : Tendsto (fun j : ℕ=>x+1/((j:ℝ)+1)) atTop (nhds x) := by
    simpa using! tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  have hsample := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht hl hu
  have hWithin : Tendsto (fun j=>bvGrid j (bvGridIndex j x)) atTop (nhdsWithin x (Ici x)) :=
    tendsto_nhdsWithin_iff.2 ⟨hsample,hl⟩
  have hmt : Tendsto m (nhdsWithin x (Ici x)) (nhds (m x)) := hm x
  apply (hmt.comp hWithin).congr' 
  filter_upwards [hN] with j hj
  exact (bvGridStep_eq m j (by linarith [le_abs_self x])).symm

end
end R411

end

/-! ## R411.BVEndLimit -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1800000

def bvSignedVariation (m : ℝ→ℂ) (x : ℝ) : ℝ := variationOnFromTo m univ 0 x

lemma bvSignedVariation_monotone (m : ℝ→ℂ) (hm : BoundedVariationOn m univ) :
    Monotone (bvSignedVariation m) := by
  intro x y h
  exact variationOnFromTo.monotoneOn hm.locallyBoundedVariationOn (mem_univ (0:ℝ))
    (mem_univ x) (mem_univ y) h

lemma bvSignedVariation_below (m : ℝ→ℂ) (hm : BoundedVariationOn m univ) (x : ℝ) :
    -(eVariationOn m univ).toReal ≤ bvSignedVariation m x := by
  by_cases hx : 0≤x
  · exact (neg_nonpos.mpr ENNReal.toReal_nonneg).trans (variationOnFromTo.nonneg_of_le _ _ hx)
  · rw [bvSignedVariation,variationOnFromTo.eq_of_ge _ _ (le_of_not_ge hx)]
    apply neg_le_neg
    exact ENNReal.toReal_mono hm (eVariationOn.mono m inter_subset_left)

lemma bvSignedVariation_dist_bound (m : ℝ→ℂ) (hm : BoundedVariationOn m univ) {x y : ℝ}
    (hxy : x≤y) : dist (m x) (m y) ≤ bvSignedVariation m y-bvSignedVariation m x := by
  have hT : BoundedVariationOn m (univ ∩ Icc x y) := hm.mono inter_subset_left
  have hD := hT.dist_le (x:=x) (y:=y) ⟨mem_univ _,le_rfl,hxy⟩ ⟨mem_univ _,hxy,le_rfl⟩
  rw [←variationOnFromTo.eq_of_le m univ hxy] at hD
  have ha := variationOnFromTo.add hm.locallyBoundedVariationOn (mem_univ (0:ℝ))
    (mem_univ x) (mem_univ y)
  unfold bvSignedVariation
  linarith

/-- Finite actual complex variation alone supplies the left endpoint limit.
This is not a premise of the intended BV multiplier theorem. -/
theorem actual_bv_exists_left_limit (m : ℝ→ℂ) (hm : BoundedVariationOn m univ) :
    ∃ l : ℂ, Tendsto m atBot (nhds l) := by
  let w := bvSignedVariation m
  have hw : Monotone w := bvSignedVariation_monotone m hm
  have hb : BddBelow (range w) := ⟨-(eVariationOn m univ).toReal,by
    rintro _ ⟨x,rfl⟩
    exact bvSignedVariation_below m hm x⟩
  have ht := tendsto_atBot_ciInf hw hb
  apply cauchy_map_iff_exists_tendsto.mp
  apply Metric.cauchy_iff.mpr
  refine ⟨by infer_instance,?_⟩
  intro ε hε
  obtain ⟨A,hA⟩ := eventually_atBot.mp ((Metric.tendsto_nhds.mp ht) (ε/2) (by positivity))
  refine ⟨m '' Iic A,?_,?_⟩
  · change m ⁻¹' (m '' Iic A) ∈ (atBot : Filter ℝ)
    exact mem_of_superset (eventually_le_atBot A) (fun x hx=>⟨x,hx,rfl⟩)
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have hax := hA x hx
    have hay := hA y hy
    rw [Real.dist_eq] at hax hay
    rcases le_total x y with hxy|hyx
    · exact (bvSignedVariation_dist_bound m hm hxy).trans_lt (by
        change w y-w x<ε
        have hx' := (abs_lt.mp hax).1
        have hy' := (abs_lt.mp hay).2
        linarith)
    · rw [dist_comm]
      exact (bvSignedVariation_dist_bound m hm hyx).trans_lt (by
        change w x-w y<ε
        have hx' := (abs_lt.mp hax).2
        have hy' := (abs_lt.mp hay).1
        linarith)

end
end R411

end

/-! ## R411.BVAdjusted -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1800000

def bvAdjustedStep (m : ℝ→ℂ) (l : ℂ) (j : ℕ) (x : ℝ) : ℂ :=
  l + ∑ i ∈ Finset.range (bvGridCount j),
    if bvGrid j i < x then m (bvGrid j (i+1))-m (bvGrid j i) else 0

lemma bvAdjustedStep_eq (m : ℝ→ℂ) (l : ℂ) (j : ℕ) (x : ℝ) :
    bvAdjustedStep m l j x = bvGridStep m j x + l - m (bvGrid j 0) := by
  unfold bvAdjustedStep bvGridStep bvStep
  abel

lemma bvAdjustedStep_measurable (m : ℝ→ℂ) (l : ℂ) (j : ℕ) :
    Measurable (bvAdjustedStep m l j) := by
  change Measurable (fun x => bvAdjustedStep m l j x)
  simp_rw [bvAdjustedStep_eq]
  exact ((bvStep_measurable m (bvGrid j) (bvGridCount j)).add measurable_const).sub measurable_const

lemma bvAdjustedStep_bound (m : ℝ→ℂ) (l : ℂ) (j : ℕ) (hm : BoundedVariationOn m univ) (x : ℝ) :
    ‖bvAdjustedStep m l j x‖≤‖l‖+(eVariationOn m univ).toReal := by
  unfold bvAdjustedStep
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i hi => ?_).trans (bvStep_variation_sum m (bvGrid j) (bvGrid_monotone j) (bvGridCount j) hm)
  split_ifs <;> simp

lemma bvAdjustedStep_tendsto (m : ℝ→ℂ) (l : ℂ)
    (hr : ∀ x,ContinuousWithinAt m (Ici x) x) (hl : Tendsto m atBot (nhds l)) (x : ℝ) :
    Tendsto (fun j=>bvAdjustedStep m l j x) atTop (nhds (m x)) := by
  have hg : Tendsto (fun j : ℕ=>bvGrid j 0) atTop atBot := by
    have he : (fun j : ℕ=>bvGrid j 0) = (fun j : ℕ=> -(j:ℝ)) := by
      funext j
      simp [bvGrid]
    rw [he]
    exact tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := ((bvGridStep_tendsto m hr x).add (tendsto_const_nhds (x:=l))).sub (hl.comp hg)
  simpa only [bvAdjustedStep_eq,Function.comp_apply,add_sub_cancel_right] using! h

lemma actual_bv_measurable (m : ℝ→ℂ) (hr : ∀ x,ContinuousWithinAt m (Ici x) x) :
    Measurable m := by
  apply measurable_of_tendsto_metrizable (fun j=>bvStep_measurable m (bvGrid j) (bvGridCount j))
  exact tendsto_pi_nhds.2 (bvGridStep_tendsto m hr)

lemma actual_bv_bound (m : ℝ→ℂ) (l : ℂ) (hm : BoundedVariationOn m univ)
    (hr : ∀ x,ContinuousWithinAt m (Ici x) x) (hl : Tendsto m atBot (nhds l)) (x : ℝ) :
    ‖m x‖≤‖l‖+(eVariationOn m univ).toReal :=
  le_of_tendsto_of_tendsto (bvAdjustedStep_tendsto m l hr hl x).norm tendsto_const_nhds
    (Eventually.of_forall fun j=>bvAdjustedStep_bound m l j hm x)

end
end R411

end

/-! ## R411.BVSpectralStep -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1800000

def actualAdjustedBVSymbol {n : ℕ} (m : ℝ→ℂ) (l : ℂ) (j : ℕ)
    (hm : BoundedVariationOn m univ) (v : DVec n) : ActualSymbol n where
  m ξ := bvAdjustedStep m l j (inner ℝ ξ v)
  measurable := (bvAdjustedStep_measurable m l j).comp (by fun_prop)
  C := ‖l‖+(eVariationOn m univ).toReal
  bound ξ := bvAdjustedStep_bound m l j hm _

def actualBVSymbol {n : ℕ} (m : ℝ→ℂ) (l : ℂ) (hm : BoundedVariationOn m univ)
    (hr : ∀ x,ContinuousWithinAt m (Ici x) x) (hl : Tendsto m atBot (nhds l)) (v : DVec n) : ActualSymbol n where
  m ξ := m (inner ℝ ξ v)
  measurable := (actual_bv_measurable m hr).comp (by fun_prop)
  C := ‖l‖+(eVariationOn m univ).toReal
  bound ξ := actual_bv_bound m l hm hr hl _

lemma actualBVStep_component {n : ℕ} (v : DVec n) (s : ℝ) (c : ℂ) (u : ActualL2 n) :
    (actualFourierL2 n (c • actualFixedHalfspace v s u) : DVec n→ℂ) =ᵐ[volume]
      fun ξ=> (if s < inner ℝ ξ v then c else 0)*actualFourierL2 n u ξ := by
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul c (actualFourierL2 n (actualFixedHalfspace v s u)),
    actualFourierProjection_freq_ae (fixedHalfspaceSet v s) (fixedHalfspaceSet_measurable v s) u] with ξ h1 h2
  change (c • actualFourierL2 n (actualFixedHalfspace v s u)) ξ = _
  change (actualFourierL2 n (actualFixedHalfspace v s u)) ξ = _ at h2
  rw [h1,Pi.smul_apply,h2]
  by_cases h : s < inner ℝ ξ v
  · rw [Set.indicator_of_mem (show ξ∈fixedHalfspaceSet v s from h),if_pos h]
    rfl
  · rw [Set.indicator_of_notMem (show ξ∉fixedHalfspaceSet v s from h),if_neg h]
    simp

lemma actualBVStep_partial_sum {n : ℕ} (v : DVec n) (m : ℝ→ℂ) (a : ℕ→ℝ)
    (k : ℕ) (u : ActualL2 n) :
    (actualFourierL2 n (∑ i ∈ Finset.range k, (m (a (i+1))-m (a i)) • actualFixedHalfspace v (a i) u) : DVec n→ℂ) =ᵐ[volume]
      fun ξ=> (∑ i ∈ Finset.range k, if a i < inner ℝ ξ v then m (a (i+1))-m (a i) else 0)*actualFourierL2 n u ξ := by
  induction k with
  | zero =>
    simp only [Finset.sum_range_zero,map_zero,zero_mul]
    exact Lp.coeFn_zero ℂ 2 (volume : Measure (DVec n))
  | succ k ih =>
    rw [Finset.sum_range_succ,map_add]
    filter_upwards [ih,actualBVStep_component v (a k) (m (a (k+1))-m (a k)) u,
      Lp.coeFn_add (actualFourierL2 n (∑ i ∈ Finset.range k, (m (a (i+1))-m (a i)) • actualFixedHalfspace v (a i) u))
        (actualFourierL2 n ((m (a (k+1))-m (a k)) • actualFixedHalfspace v (a k) u))] with ξ h1 h2 h3
    rw [h3,Pi.add_apply,h1,h2,Finset.sum_range_succ,add_mul]

/-- Literal actual spectral identity for the finite adjusted step symbol. -/
theorem actualAdjustedBVMultiplier_eq {n : ℕ} (m : ℝ→ℂ) (l : ℂ) (j : ℕ)
    (hm : BoundedVariationOn m univ) (v : DVec n) (u : ActualL2 n) :
    actualFourierMultiplier (actualAdjustedBVSymbol m l j hm v) u =
      l • u + ∑ i ∈ Finset.range (bvGridCount j),
        (m (bvGrid j (i+1))-m (bvGrid j i)) • actualFixedHalfspace v (bvGrid j i) u := by
  apply (actualFourierL2 n).injective
  rw [map_add,map_smul]
  apply Lp.ext
  filter_upwards [actualFourierMultiplier_freq_ae (actualAdjustedBVSymbol m l j hm v) u,
    actualBVStep_partial_sum v m (bvGrid j) (bvGridCount j) u,
    Lp.coeFn_smul l (actualFourierL2 n u),
    Lp.coeFn_add (l • actualFourierL2 n u)
      (actualFourierL2 n (∑ i ∈ Finset.range (bvGridCount j),
        (m (bvGrid j (i+1))-m (bvGrid j i)) • actualFixedHalfspace v (bvGrid j i) u))] with ξ h1 h2 h3 h4
  rw [h1,h4,Pi.add_apply,h3,h2]
  simp [actualAdjustedBVSymbol,bvAdjustedStep,Pi.smul_apply,smul_eq_mul,add_mul]

end
end R411

end

/-! ## R411.OffsetZero -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- Zero-offset positive-frequency projection on the actual L² space, with
the genuine null hyperplane removed. Development source (not yet replayed). -/
theorem actualFixedHalfspace_zero_eq {n : ℕ} (v : DVec n) (hv : v ≠ 0)
    (u : ActualL2 n) :
    actualFixedHalfspace v 0 u =
      (1/2 : ℂ) • u + (Complex.I/2) • actualFourierMultiplier (actualHilbertSymbol v) u := by
  apply (actualFourierL2 n).injective
  rw [map_add,map_smul,map_smul]
  apply Lp.ext
  filter_upwards [actualFourierProjection_freq_ae (fixedHalfspaceSet v 0)
      (fixedHalfspaceSet_measurable v 0) u,
    actualFourierMultiplier_freq_ae (actualHilbertSymbol v) u,
    Lp.coeFn_add ((1/2 : ℂ) • actualFourierL2 n u)
      ((Complex.I/2) • actualFourierL2 n (actualFourierMultiplier (actualHilbertSymbol v) u)),
    Lp.coeFn_smul (1/2 : ℂ) (actualFourierL2 n u),
    Lp.coeFn_smul (Complex.I/2) (actualFourierL2 n (actualFourierMultiplier (actualHilbertSymbol v) u)),
    actual_inner_ne_zero_ae hv] with ξ hp hH ha h1 h2 hn
  change (actualFourierL2 n (actualFixedHalfspace v 0 u)) ξ = _
  change (actualFourierL2 n (actualFixedHalfspace v 0 u)) ξ = _ at hp
  rw [hp,ha]
  simp only [Pi.add_apply] at *
  rw [h1,h2]
  simp only [Pi.smul_apply] at *
  rw [hH]
  rcases lt_or_gt_of_ne hn with hneg|hpos
  · have he : ξ ∉ fixedHalfspaceSet v 0 := fun hx => (not_lt_of_ge hneg.le) hx
    rw [Set.indicator_of_notMem he]
    simp only [actualHilbertSymbol,hneg,if_pos,smul_eq_mul]
    linear_combination (-(actualFourierL2 n u ξ)/2) * Complex.I_mul_I
  · have he : ξ ∈ fixedHalfspaceSet v 0 := hpos
    rw [Set.indicator_of_mem he]
    simp only [actualHilbertSymbol,not_lt_of_ge hpos.le,if_false,hpos,if_pos,smul_eq_mul]
    linear_combination ((actualFourierL2 n u ξ)/2) * Complex.I_mul_I

/-- Chart-normalized directions admit one common shift for each fixed offset. -/
def actualChartOffsetVector {d : ℕ} (s : ℝ) : DVec (d+1) :=
  (WithLp.equiv 2 _).symm (Fin.cons s (fun _ : Fin d => (0:ℝ)))

lemma actualChartOffset_inner {d : ℕ} (s : ℝ) (y : DVec d) :
    inner ℝ (actualChartOffsetVector (d:=d) s) (actualChartDirection y) = s := by
  rw [← actualChartEval_eq_inner]
  simp [actualChartEval,actualChartOffsetVector]

/-- The actual pointwise family maxima agree after common modulation. -/
theorem actualFixedHalfspace_family_shift_ae {d : ℕ} {Q : Type*} [Countable Q]
    (y : Q → DVec d) (s : ℝ) (u : ActualL2 (d+1)) :
    (fun x => ⨆ a : Q, ‖actualFixedHalfspace (actualChartDirection (y a)) s u x‖ₑ)
      =ᵐ[volume] (fun x => ⨆ a : Q,
        ‖actualFixedHalfspace (actualChartDirection (y a)) 0
          (actualFrequencyShiftModulation (actualChartOffsetVector s) u) x‖ₑ) := by
  have h (a : Q) : ∀ᵐ x : DVec (d+1) ∂volume,
      ‖actualFixedHalfspace (actualChartDirection (y a)) s u x‖ =
      ‖actualFixedHalfspace (actualChartDirection (y a)) 0
        (actualFrequencyShiftModulation (actualChartOffsetVector s) u) x‖ := by
    rw [actualFixedHalfspace_shift _ _ _ (actualChartOffset_inner s (y a))]
    exact actualFrequencyShiftModulation_norm_ae _ _
  filter_upwards [ae_all_iff.mpr h] with x hx
  simp_rw [←ofReal_norm,hx]

end
end R411

end

/-! ## R411.OffsetBound -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2200000

/-- Actual finite labels are mapped onto the true finite set without changing
the maximal Hilbert operator. -/
lemma actualLabelHilbert_eq_finset {n N : ℕ} (v : Fin N → DVec n)
    (f : DInput n) (x : DVec n) :
    actualLabelHilbertMax v f x =
      actualFiniteMax DirectionalKind.Hilbert (Finset.univ.image v) f x := by
  apply le_antisymm
  · apply iSup_le
    intro j
    exact le_iSup (fun w : {w//w∈Finset.univ.image v}=>‖actualHilbertPV w.val f x‖ₑ) ⟨v j,by simp⟩
  · apply iSup_le
    intro w
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp w.property
    change ‖actualHilbertPV w.val f x‖ₑ≤_
    rw [←hj]
    exact le_iSup (fun j=>‖actualHilbertPV (v j) f x‖ₑ) j

lemma actualNormOutput_two {n : ℕ} (u : ActualL2 n) :
    actualOutputLp 2 (fun x => ‖u x‖ₑ) = ENNReal.ofReal ‖u‖ := by
  change actualInputLp 2 u = _
  rw [actualInputLp_two_eLpNorm,← raw_two_eq (Lp.aestronglyMeasurable u),Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u)]

/-- AE bound for the zero-offset family from the triangle inequality and the
actual Fourier multiplier/PV identity. -/
lemma actualFixedHalfspace_family_zero_le {n N : ℕ}
    (v : Fin N→DVec n) (hv : ∀ a,v a≠0) (u : ActualL2 n) :
    (fun x=>⨆ a : Fin N,‖actualFixedHalfspace (v a) 0 u x‖ₑ) ≤ᵐ[volume]
       (fun x=>‖u x‖ₑ+actualLabelHilbertMax v u x) := by
  have h (a : Fin N) : ∀ᵐ x : DVec n ∂volume,
      ‖actualFixedHalfspace (v a) 0 u x‖ₑ ≤ ‖u x‖ₑ+‖actualHilbertPV (v a) u x‖ₑ := by
    let H := actualFourierMultiplier (actualHilbertSymbol (v a)) u
    rw [actualFixedHalfspace_zero_eq _ (hv a)]
    filter_upwards [Lp.coeFn_add ((1/2:ℂ)•u) ((Complex.I/2)•H),
      Lp.coeFn_smul (1/2:ℂ) u, Lp.coeFn_smul (Complex.I/2) H,
      actualHilbertPV_eq_sign_multiplier_all_L2 (v a) (hv a) u] with x ha h1 h2 hp
    change ‖((1/2:ℂ) • u+(Complex.I/2)•H) x‖ₑ≤_
    rw [ha, Pi.add_apply, h1, h2, hp]
    change ‖(1/2:ℂ)*u x+(Complex.I/2)*H x‖ₑ≤‖u x‖ₑ+‖H x‖ₑ
    refine (enorm_add_le _ _).trans ?_
    apply add_le_add
    · simp only [←ofReal_norm,norm_mul]
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
    · simp only [←ofReal_norm,norm_mul]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_of_le_one_left (norm_nonneg _)
      rw [norm_div,Complex.norm_I]
      norm_num
  filter_upwards [ae_all_iff.mpr h] with x hx
  apply iSup_le
  intro a
  exact (hx a).trans (add_le_add_right (le_iSup (fun b : Fin N=>‖actualHilbertPV (v b) u x‖ₑ) a) _)


lemma actualLabelHilbertMax_aemeasurable {n N : ℕ} (v : Fin N→DVec n) (hv : ∀ a,v a≠0)
    (u : ActualL2 n) : AEMeasurable (actualLabelHilbertMax v u) volume := by
  have he : actualLabelHilbertMax v u =ᵐ[volume] fun x => ⨆ a : Fin N,
      ‖actualFourierMultiplier (actualHilbertSymbol (v a)) u x‖ₑ := by
    filter_upwards [ae_all_iff.mpr (fun a=>actualHilbertPV_eq_sign_multiplier_all_L2 (v a) (hv a) u)] with x h
    unfold actualLabelHilbertMax
    simp_rw [h]
  exact (Measurable.iSup (fun a : Fin N =>
    (Lp.stronglyMeasurable (actualFourierMultiplier (actualHilbertSymbol (v a)) u)).measurable.enorm)).aemeasurable.congr he.symm

theorem actualFixedHalfspace_section8_bound {d : ℕ} (hd : 2≤d) :
    ∃ C : ℝ,0<C ∧ ∀ (N : ℕ),1≤N→∀ (y : Fin N→DVec d) (s : ℝ) (u : ActualL2 (d+1)),
      actualOutputLp 2 (fun x=>⨆ a : Fin N,‖actualFixedHalfspace (actualChartDirection (y a)) s u x‖ₑ)
       ≤ ENNReal.ofReal (C*(N:ℝ)^((((d+1:ℕ):ℝ)/2-1)/(((d+1:ℕ):ℝ)-1))) * ENNReal.ofReal ‖u‖ := by
  have hn : 3≤d+1 := by omega
  obtain ⟨c,C,hc,hC,hbound⟩ := (verified_theorem_1_1 (d+1) hn).2.1 DirectionalKind.Hilbert 2 (by norm_num) le_rfl
  refine ⟨1+C,by positivity,?_⟩
  intro N hN y s u
  let v : Fin N→DVec (d+1) := fun a=>actualChartDirection (y a)
  let g := actualFrequencyShiftModulation (actualChartOffsetVector s) u
  have hv (a : Fin N) : v a≠0 := actualChartDirection_nonzero _
  let V := Finset.univ.image v
  have hV : AdmissibleDirections V N := by
    constructor
    · exact (Finset.card_image_le).trans (by simp)
    · intro w hw
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hw
      exact hv a
  have hinput : actualInputLp 2 g = ENNReal.ofReal ‖g‖ := actualNormOutput_two g
  have hg : Measurable (g : DVec (d+1)→ℂ) := (Lp.stronglyMeasurable g).measurable
  have hfin : actualInputLp 2 g<⊤ := by rw [hinput]; exact ENNReal.ofReal_lt_top
  have H := (hbound N hN).1 V hV g hg hfin
  rw [hinput] at H
  have hLabel : actualOutputLp 2 (actualLabelHilbertMax v g) ≤
      ENNReal.ofReal (C * (N:ℝ)^((((d+1:ℕ):ℝ)/2-1)/(((d+1:ℕ):ℝ)-1))) * ENNReal.ofReal ‖g‖ := by
    simpa only [show actualLabelHilbertMax v g = actualFiniteMax DirectionalKind.Hilbert V g from
      funext (actualLabelHilbert_eq_finset v g)] using H
  have he := actualFixedHalfspace_family_shift_ae y s u
  refine (actualOutputLp_two_mono_ae he.le).trans ?_
  change actualOutputLp 2 (fun x=>⨆ a : Fin N,‖actualFixedHalfspace (v a) 0 g x‖ₑ) ≤ _
  refine (actualOutputLp_two_mono_ae (actualFixedHalfspace_family_zero_le v hv g)).trans ?_
  refine (actualOutputLp_two_add hg.enorm.aemeasurable (actualLabelHilbertMax_aemeasurable v hv g)).trans ?_
  rw [actualNormOutput_two]
  refine (add_le_add_right hLabel _).trans ?_
  have hgNorm : ‖g‖=‖u‖ := actualFrequencyShiftModulation_norm _ _
  rw [hgNorm]
  let a : ℝ := ((((d+1:ℕ):ℝ)/2-1)/(((d+1:ℕ):ℝ)-1))
  have ha : 0≤a := by
    have Hn : (3:ℝ)≤((d+1:ℕ):ℝ) := by exact_mod_cast hn
    dsimp [a]
    exact div_nonneg (by linarith) (by linarith)
  have hp : 1≤(N:ℝ)^a := Real.one_le_rpow (by exact_mod_cast hN) ha
  change ENNReal.ofReal ‖u‖+ENNReal.ofReal (C*(N:ℝ)^a)*ENNReal.ofReal ‖u‖ ≤
    ENNReal.ofReal ((1+C)*(N:ℝ)^a)*ENNReal.ofReal ‖u‖
  calc
    _ ≤ ENNReal.ofReal ((N:ℝ)^a)*ENNReal.ofReal ‖u‖ + ENNReal.ofReal (C*(N:ℝ)^a)*ENNReal.ofReal ‖u‖ := by
      apply add_le_add_left
      calc
        _ = 1*ENNReal.ofReal ‖u‖ := by simp
        _ ≤ _ := mul_le_mul_left (by simpa using! ENNReal.ofReal_le_ofReal hp) _
    _ = _ := by rw [←add_mul,←ENNReal.ofReal_add (by positivity) (by positivity)]; congr 2; ring

end
end R411

end

/-! ## R411.BVBound -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2200000

def bvFamilyNorm {n : ℕ} {Q : Type*} (F : Q→ActualL2 n) : ℝ≥0∞ :=
  actualOutputLp 2 (actualFamilyMax F)

lemma bvFamilyNorm_add_le {n : ℕ} {Q : Type*} [Fintype Q]
    (F G : Q→ActualL2 n) :
    bvFamilyNorm (fun a=>F a+G a)≤bvFamilyNorm F+bvFamilyNorm G := by
  have h : actualFamilyMax (fun a=>F a+G a) ≤ᵐ[volume] fun x=>actualFamilyMax F x+actualFamilyMax G x := by
    filter_upwards [ae_all_iff.mpr (fun a : Q=>Lp.coeFn_add (F a) (G a))] with x hx
    unfold actualFamilyMax
    apply iSup_le
    intro a
    change ‖(F a+G a) x‖ₑ≤_
    rw [hx a,Pi.add_apply]
    exact (enorm_add_le _ _).trans (add_le_add (le_iSup (fun b : Q=>‖F b x‖ₑ) a)
      (le_iSup (fun b : Q=>‖G b x‖ₑ) a))
  exact (actualOutputLp_two_mono_ae h).trans
    (actualOutputLp_two_add (actualFamilyMax_measurable F).aemeasurable (actualFamilyMax_measurable G).aemeasurable)

lemma bvFamilyNorm_smul_le {n : ℕ} {Q : Type*} [Fintype Q]
    (c : ℂ) (F : Q→ActualL2 n) :
    bvFamilyNorm (fun a=>c • F a)≤ENNReal.ofReal ‖c‖*bvFamilyNorm F := by
  have h : actualFamilyMax (fun a=>c • F a) ≤ᵐ[volume] fun x=>ENNReal.ofReal ‖c‖*actualFamilyMax F x := by
    filter_upwards [ae_all_iff.mpr (fun a : Q=>Lp.coeFn_smul c (F a))] with x hx
    unfold actualFamilyMax
    apply iSup_le
    intro a
    change ‖(c • F a) x‖ₑ≤_
    rw [hx a,Pi.smul_apply,smul_eq_mul,enorm_mul,←ofReal_norm]
    exact mul_le_mul_right (le_iSup (fun b : Q=>‖F b x‖ₑ) a) _
  exact (actualOutputLp_two_mono_ae h).trans_eq (actualOutputLp_two_const_mul _ ENNReal.ofReal_ne_top _)

lemma bvFamilyNorm_const_le {n : ℕ} {Q : Type*} [Fintype Q] (u : ActualL2 n) :
    bvFamilyNorm (fun _ : Q=>u)≤ENNReal.ofReal ‖u‖ := by
  refine (actualOutputLp_two_mono_ae (Eventually.of_forall fun x=>?_) ).trans_eq (actualSingle_outputLp u)
  unfold actualFamilyMax
  exact iSup_le (fun _=>le_rfl)

lemma bvFamilyNorm_partial_sum_le {n : ℕ} {Q : Type*} [Fintype Q]
    (c : ℂ) (u : ActualL2 n) (F : ℕ→Q→ActualL2 n) (k : ℕ) :
    bvFamilyNorm (fun a=>c • u+∑ i ∈ Finset.range k,F i a)≤
       ENNReal.ofReal ‖c‖*ENNReal.ofReal ‖u‖+∑ i ∈ Finset.range k,bvFamilyNorm (F i) := by
  induction k with
  | zero =>
    simp only [Finset.sum_range_zero,add_zero]
    exact (bvFamilyNorm_smul_le c (fun _ : Q=>u)).trans (mul_le_mul_right (bvFamilyNorm_const_le u) _)
  | succ k ih =>
    have he : (fun a=>c • u+∑ i ∈ Finset.range (k+1),F i a) =
        fun a=> (c • u+∑ i ∈ Finset.range k,F i a)+F k a := by
      funext a; rw [Finset.sum_range_succ,add_assoc]
    rw [he,Finset.sum_range_succ,←add_assoc]
    exact (bvFamilyNorm_add_le _ _).trans (add_le_add_left ih _)

/-- Finite adjusted step maximal bound and the exact same common coefficient
variation budget; arbitrary fixed offset sᵢ but shared by all directions. -/
lemma actualAdjustedBV_family_bound {d N : ℕ} (y : Fin N→DVec d) (u : ActualL2 (d+1))
    (m : ℝ→ℂ) (l : ℂ) (hm : BoundedVariationOn m univ) (j : ℕ)
    (K : ℝ) (hK : 0≤K)
    (hproj : ∀ s : ℝ,bvFamilyNorm (fun a=>actualFixedHalfspace (actualChartDirection (y a)) s u)
      ≤ENNReal.ofReal K*ENNReal.ofReal ‖u‖) :
    bvFamilyNorm (fun a=>actualFourierMultiplier (actualAdjustedBVSymbol m l j hm (actualChartDirection (y a))) u)
    ≤ENNReal.ofReal (‖l‖+K*(eVariationOn m univ).toReal)*ENNReal.ofReal ‖u‖ := by
  let a := bvGrid j
  let k := bvGridCount j
  let c (i : ℕ) := m (a (i+1))-m (a i)
  let F (i : ℕ) (q : Fin N) := c i • actualFixedHalfspace (actualChartDirection (y q)) (a i) u
  have he : (fun q=>actualFourierMultiplier (actualAdjustedBVSymbol m l j hm (actualChartDirection (y q))) u) =
      fun q=>l • u+∑ i ∈ Finset.range k,F i q := by
    funext q
    exact actualAdjustedBVMultiplier_eq m l j hm _ u
  rw [he]
  refine (bvFamilyNorm_partial_sum_le l u F k).trans ?_
  have hi (i : ℕ) : bvFamilyNorm (F i) ≤ ENNReal.ofReal ‖c i‖*(ENNReal.ofReal K*ENNReal.ofReal ‖u‖) :=
    (bvFamilyNorm_smul_le (c i) _).trans (mul_le_mul_right (hproj (a i)) _)
  have hs := Finset.sum_le_sum (s:=Finset.range k) (fun i _=>hi i)
  refine (add_le_add_right hs _).trans ?_
  rw [←Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
  have hV : ∑ i ∈ Finset.range k,‖c i‖≤(eVariationOn m univ).toReal := bvStep_variation_sum m a (bvGrid_monotone j) k hm
  refine (add_le_add_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal hV) _) _).trans_eq ?_
  rw [←mul_assoc,←ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_comm ((eVariationOn m univ).toReal) K,
    ←add_mul,←ENNReal.ofReal_add (norm_nonneg _) (mul_nonneg hK ENNReal.toReal_nonneg)]

/-- Actual common right-continuous bounded variation symbol at original
all labelled directions. End limit exists by the genuine variation theorem,
and no unproved measure representation is assumed. -/
theorem actual_commonBV_section8 {d : ℕ} (hd : 2≤d) :
    ∃ C : ℝ,0<C ∧ ∀ (N : ℕ),1≤N→∀ (y : Fin N→DVec d) (m : ℝ→ℂ)
      (hm : BoundedVariationOn m univ) (hr : ∀ x,ContinuousWithinAt m (Ici x) x),
      ∃ l : ℂ, ∃ hl : Tendsto m atBot (nhds l),∀ u : ActualL2 (d+1),
        bvFamilyNorm (fun q=>actualFourierMultiplier (actualBVSymbol m l hm hr hl (actualChartDirection (y q))) u)
        ≤ ENNReal.ofReal (‖l‖+C*(eVariationOn m univ).toReal*(N:ℝ)^((((d+1:ℕ):ℝ)/2-1)/(((d+1:ℕ):ℝ)-1))) * ENNReal.ofReal ‖u‖ := by
  obtain ⟨C,hC,hP⟩ := actualFixedHalfspace_section8_bound hd
  refine ⟨C,hC,?_⟩
  intro N hN y m hm hr
  obtain ⟨l,hl⟩ := actual_bv_exists_left_limit m hm
  refine ⟨l,hl,?_⟩
  intro u
  let K := C*(N:ℝ)^((((d+1:ℕ):ℝ)/2-1)/(((d+1:ℕ):ℝ)-1))
  have hK : 0≤K := by dsimp [K]; positivity
  have hproj (s : ℝ) : bvFamilyNorm (fun q=>actualFixedHalfspace (actualChartDirection (y q)) s u)
      ≤ENNReal.ofReal K*ENNReal.ofReal ‖u‖ := hP N hN y s u
  let F (j : ℕ) (q : Fin N) := actualFourierMultiplier (actualAdjustedBVSymbol m l j hm (actualChartDirection (y q))) u
  let F₀ (q : Fin N) := actualFourierMultiplier (actualBVSymbol m l hm hr hl (actualChartDirection (y q))) u
  have hF (q : Fin N) : Tendsto (fun j=>F j q) atTop (nhds (F₀ q)) := by
    apply actualMultiplier_tendsto_of_symbols _ _ (‖l‖+(eVariationOn m univ).toReal) (by positivity)
      (fun _=>le_rfl) le_rfl _ u
    exact Eventually.of_forall fun ξ=>bvAdjustedStep_tendsto m l hr hl _
  have hB := actualFamily_bound_closed F F₀ hF
    (ENNReal.ofReal (‖l‖+K*(eVariationOn m univ).toReal)*ENNReal.ofReal ‖u‖)
    (fun j=>actualAdjustedBV_family_bound y u m l hm j K hK hproj)
  have hEq : ‖l‖+K*(eVariationOn m univ).toReal =
      ‖l‖+C*(eVariationOn m univ).toReal*(N:ℝ)^((((d+1:ℕ):ℝ)/2-1)/(((d+1:ℕ):ℝ)-1)) := by
    unfold K;ring
  rw [hEq] at hB
  exact hB

end
end R411

end
