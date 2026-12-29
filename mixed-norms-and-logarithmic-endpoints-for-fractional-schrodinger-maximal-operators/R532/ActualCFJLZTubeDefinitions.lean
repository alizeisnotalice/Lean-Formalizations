module
public import R532.ActualCFJLZFourierSeriesEnergy
public import R532.ActualCFJLZWavepacketKernelBound

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory FourierTransform
open scoped Classical BigOperators ENNReal NNReal Topology FourierTransform SchwartzMap ContDiff

def cfjlzTubeCutoff (s:ℝ):ℂ:=localFrequencyCutoff (s/2)

theorem cfjlzTubeCutoff_one {s:ℝ}(hs:|s|≤1):cfjlzTubeCutoff s=1:=by
  unfold cfjlzTubeCutoff localFrequencyCutoff
  rw [actualLocalCutoff_one ⟨by linarith [(abs_le.mp hs).1],by linarith [(abs_le.mp hs).2]⟩]
  norm_num

theorem cfjlzTubeCutoff_support:Function.support cfjlzTubeCutoff⊆Icc (-2:ℝ) 2:=by
  intro s hs
  have H:=localFrequencyCutoff_support (show localFrequencyCutoff (s/2)≠0 from hs)
  exact ⟨by linarith [H.1],by linarith [H.2]⟩

theorem cfjlzTubeCutoff_norm (s:ℝ):‖cfjlzTubeCutoff s‖≤1:=localFrequencyCutoff_norm _

theorem cfjlzTubeCutoff_smooth:ContDiff ℝ ∞ cfjlzTubeCutoff:=
  localFrequencyCutoff_smooth.comp (contDiff_id.div_const _)

def cfjlzTubeProfile (T:BetaFrequencyTree)(h:ℝ→ℂ)(i:ℕ)(s:ℝ):ℂ:=
  (cfjlzPartition s:ℂ)*h (T.freq i+s/T.H)

def cfjlzTubeCoeff (T:BetaFrequencyTree)(h:ℝ→ℂ)(i:ℕ)(j:ℤ):ℂ:=
  cfjlzFourierCoeff (cfjlzTubeProfile T h i) j

def cfjlzTubeGroup (H W:ℝ)(l:ℤ):Finset ℤ:=
  Finset.Ico ⌈(l:ℝ)*W/(Real.pi*H/2)⌉ ⌈((l:ℝ)+1)*W/(Real.pi*H/2)⌉

def cfjlzTubeShift (H:ℝ)(j:ℤ):ℝ:=Real.pi*(j:ℝ)*H/2

theorem cfjlzTubeGroup_mem {H W:ℝ}(hH:0<H)(l j:ℤ):
    j∈cfjlzTubeGroup H W l ↔ (l:ℝ)*W≤cfjlzTubeShift H j ∧ cfjlzTubeShift H j<((l:ℝ)+1)*W:=by
  have hP:0<Real.pi*H/2:=by positivity
  rw [cfjlzTubeGroup,Finset.mem_Ico,Int.ceil_le,Int.lt_ceil,div_le_iff₀ hP,lt_div_iff₀ hP]
  unfold cfjlzTubeShift
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2,
    show (j:ℝ)*(Real.pi*H/2)=Real.pi*(j:ℝ)*H/2 by ring]

theorem cfjlzTubeGroup_unique {H W:ℝ}(hH:0<H)(hW:0<W)(j:ℤ):
    ∃!l:ℤ,j∈cfjlzTubeGroup H W l:=by
  refine ⟨⌊cfjlzTubeShift H j/W⌋,?_,?_⟩
  · change j∈cfjlzTubeGroup H W ⌊cfjlzTubeShift H j/W⌋
    rw [cfjlzTubeGroup_mem hH]
    exact ⟨(le_div_iff₀ hW).mp (Int.floor_le _),(div_lt_iff₀ hW).mp (Int.lt_floor_add_one _)⟩
  · intro l hl
    change j∈cfjlzTubeGroup H W l at hl
    rw [cfjlzTubeGroup_mem hH] at hl
    exact (Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hW).mpr hl.1,(div_lt_iff₀ hW).mpr hl.2⟩).symm

theorem cfjlzTubeGroup_card {H W:ℝ}(hH:0<H)(hHW:H≤W)(l:ℤ):
    ((cfjlzTubeGroup H W l).card:ℝ)≤2*W/H:=by
  let P:=Real.pi*H/2
  have hp:0<P:=by unfold P;positivity
  let a:ℝ:=(l:ℝ)*W/P
  let b:ℝ:=((l:ℝ)+1)*W/P
  have ha:a≤b:=by unfold a b;apply div_le_div_of_nonneg_right _ hp.le;linarith only [show 0≤W from hH.le.trans hHW]
  have hCeil:(⌈a⌉:ℤ)≤⌈b⌉:=Int.ceil_mono ha
  have hcount:((cfjlzTubeGroup H W l).card:ℝ)=(⌈b⌉:ℤ)-(⌈a⌉:ℤ):=by
    change ((Finset.Ico ⌈a⌉ ⌈b⌉).card:ℝ)=_
    rw [Int.card_Ico]
    have H:(((⌈b⌉-⌈a⌉:ℤ).toNat:ℕ):ℤ)=⌈b⌉-⌈a⌉:=Int.toNat_of_nonneg (sub_nonneg.mpr hCeil)
    exact_mod_cast H
  rw [hcount]
  have hc:((⌈b⌉:ℤ):ℝ)-((⌈a⌉:ℤ):ℝ)≤b-a+1:=by
    linarith [Int.ceil_lt_add_one b,Int.le_ceil a]
  have hπ:2≤Real.pi:=Real.two_le_pi
  have hRat:W/P≤W/H:=by
    apply div_le_div_of_nonneg_left (hH.le.trans hHW) hH
    unfold P
    nlinarith only [mul_le_mul_of_nonneg_right hπ hH.le]
  have he:b-a=W/P:=by unfold a b;ring
  rw [he] at hc
  have hOne:1≤W/H:=(le_div_iff₀ hH).mpr (by simpa using hHW)
  linarith only [hc,hRat,hOne,show 2*W/H=2*(W/H) by ring]

def cfjlzTubeMass (T:BetaFrequencyTree)(h:ℝ→ℂ)(W:ℝ)(i:ℕ)(l:ℤ):ℝ:=
  T.H⁻¹*∑j∈cfjlzTubeGroup T.H W l,‖cfjlzTubeCoeff T h i j‖^2

def cfjlzTubeFrequency (T:BetaFrequencyTree)(h:ℝ→ℂ)(W:ℝ)(i:ℕ)(l:ℤ)(ξ:ℝ):ℂ:=
  cfjlzTubeCutoff (T.H*(ξ-T.freq i))*
    ∑j∈cfjlzTubeGroup T.H W l,cfjlzTubeCoeff T h i j*
      cfjlzFourierMode j (T.H*(ξ-T.freq i))

theorem cfjlzTubeMass_nonneg (T:BetaFrequencyTree)(h:ℝ→ℂ)(W:ℝ)(i:ℕ)(l:ℤ):
    0≤cfjlzTubeMass T h W i l:=by
  unfold cfjlzTubeMass
  positivity [T.H_pos]

theorem cfjlzTubeFrequency_smooth (T:BetaFrequencyTree)(h:ℝ→ℂ)(W:ℝ)(i:ℕ)(l:ℤ):
    ContDiff ℝ ∞ (cfjlzTubeFrequency T h W i l):=by
  unfold cfjlzTubeFrequency
  have hs:ContDiff ℝ ∞ (fun ξ:ℝ=>T.H*(ξ-T.freq i)):=by fun_prop
  apply (cfjlzTubeCutoff_smooth.comp hs).mul
  apply ContDiff.sum
  intro j hj
  apply contDiff_const.mul
  unfold cfjlzFourierMode
  have hh:ContDiff ℝ ∞ (fun x:ℝ=>Real.pi*(j:ℝ)*(T.H*(x-T.freq i))/2):=by fun_prop
  exact ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hh)).neg).cexp

theorem cfjlzTubeFrequency_support (T:BetaFrequencyTree)(h:ℝ→ℂ)(W:ℝ)(i:ℕ)(l:ℤ):
    Function.support (cfjlzTubeFrequency T h W i l)⊆Icc (T.freq i-2/T.H) (T.freq i+2/T.H):=by
  intro ξ hξ
  have H:cfjlzTubeCutoff (T.H*(ξ-T.freq i))≠0:=fun he=>hξ (by simp [cfjlzTubeFrequency,he])
  have hh:=cfjlzTubeCutoff_support H
  have hl:= (div_le_iff₀ T.H_pos).mpr (by linarith only [hh.1]:-(2:ℝ)≤(ξ-T.freq i)*T.H)
  have hu:= (le_div_iff₀ T.H_pos).mpr (by linarith only [hh.2]:(ξ-T.freq i)*T.H≤2)
  change T.freq i-2/T.H≤ξ ∧ ξ≤T.freq i+2/T.H
  constructor
  · linarith only [hl,show -(2:ℝ)/T.H=-(2/T.H) by ring]
  · linarith only [hu]

end R532.CFJLZSelection
