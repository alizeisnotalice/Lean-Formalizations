module
public import R532.ActualABCSmearTube

@[expose] public section
namespace R532.OS29
open Set Finset MeasureTheory Metric
open scoped Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1200000

theorem abcSmear_support {ι:Type*}{d:ℝ}(hd:0<d)
    (S:Finset ι)(f:ι→ℝ)(L U:ℝ)
    (h:∀i∈S,Icc (f i-d/4) (f i+d/4)⊆Icc L U):
    abcSmear d S f (Icc L U)ᶜ=0:=by
  unfold abcSmear
  rw [smul_apply,Measure.finsetSum_apply,smul_eq_mul]
  have hZero:∀i∈S,abcCell d (f i) (Icc L U)ᶜ=0:=by
    intro i hi
    exact le_antisymm ((measure_mono (Set.compl_subset_compl.mpr (h i hi))).trans_eq (abcCell_support hd _)) zero_le
  rw [Finset.sum_eq_zero hZero,mul_zero]

def abcRect (a b c e:ℝ):Set ℂ := {z|z.re∈Icc a b ∧ z.im∈Icc c e}

theorem abcRect_measurable (a b c e:ℝ):MeasurableSet (abcRect a b c e):=by
  exact (measurableSet_Icc.preimage Complex.continuous_re.measurable).inter
    (measurableSet_Icc.preimage Complex.continuous_im.measurable)

theorem abcProductSmear_rect_full {ι κ:Type*}{d:ℝ}(hd:0<d)
    (S:Finset ι)(T:Finset κ)(hS:S.Nonempty)(hT:T.Nonempty)(f:ι→ℝ)(g:κ→ℝ)
    (a b c e:ℝ)
    (hf:∀i∈S,Icc (f i-d/4) (f i+d/4)⊆Icc a b)
    (hg:∀i∈T,Icc (g i-d/4) (g i+d/4)⊆Icc c e):
    abcProductSmear d S T f g (abcRect a b c e)=1:=by
  let μ:=abcSmear d S f
  let ν:=abcSmear d T g
  letI : IsProbabilityMeasure μ:=abcSmear_probability hd S hS f
  letI : IsProbabilityMeasure ν:=abcSmear_probability hd T hT g
  have hμ:μ (Icc a b)=1:=by
    have H:=abcSmear_support hd S f a b hf
    have H0:μ (Icc a b)ᶜ=0:=H
    have he:=measure_add_measure_compl (μ:=μ) (s:=Icc a b) measurableSet_Icc
    rw [H0,add_zero,measure_univ] at he
    exact he
  have hν:ν (Icc c e)=1:=by
    have H:=abcSmear_support hd T g c e hg
    have H0:ν (Icc c e)ᶜ=0:=H
    have he:=measure_add_measure_compl (μ:=ν) (s:=Icc c e) measurableSet_Icc
    rw [H0,add_zero,measure_univ] at he
    exact he
  unfold abcProductSmear
  rw [Measure.map_apply abcComplex_measurable (abcRect_measurable _ _ _ _)]
  change μ.prod ν (Icc a b ×ˢ Icc c e)=1
  rw [Measure.prod_prod,hμ,hν,mul_one]

def abcPosRect : Set ℂ := abcRect (-1/16) (5/16) (3/16) (9/16)
def abcNegRect : Set ℂ := abcRect (-1/16) (5/16) (-9/16) (-3/16)

theorem abcRects_separated (z w:ℂ)(hz:z∈abcPosRect)(hw:w∈abcNegRect):
    (3:ℝ)/8≤dist z w:=by
  rw [dist_eq_norm]
  have h:=Complex.abs_im_le_norm (z-w)
  rw [Complex.sub_im] at h
  have hl:3/8≤z.im-w.im:=by linarith [hz.2.1,hw.2.2]
  exact hl.trans ((le_abs_self _).trans h)

theorem abcPosRect_box : abcPosRect⊆oswBox:=by
  intro z hz
  exact ⟨abs_le.mpr ⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,
    abs_le.mpr ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩

theorem abcNegRect_box : abcNegRect⊆oswBox:=by
  intro z hz
  exact ⟨abs_le.mpr ⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,
    abs_le.mpr ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩

def abcPosLaw (d:ℝ)(X Y:Finset ℤ):Measure ℂ:=abcProductSmear (d/4) X Y
    (fun x:ℤ=>d*(x:ℝ)/4) (fun y:ℤ=>d*(y:ℝ)/4)

def abcNegLaw (d:ℝ)(X Y:Finset ℤ):Measure ℂ:=abcProductSmear (d/4) X Y
    (fun x:ℤ=>d*(x:ℝ)/4) (fun y:ℤ=>-(d*(y:ℝ)/4))

theorem abcLaws_supported {d:ℝ}(hd:0<d)(hd1:d≤1)(X Y:Finset ℤ)(hX:X.Nonempty)(hY:Y.Nonempty)
    (hXb:∀x∈X,d*(x:ℝ)∈Icc (0:ℝ) 1)
    (hYb:∀y∈Y,d*(y:ℝ)∈Icc (1:ℝ) 2):
    abcPosLaw d X Y abcPosRect=1 ∧ abcNegLaw d X Y abcNegRect=1:=by
  have hxb:∀i∈X,Icc (d*(i:ℝ)/4-d/4/4) (d*(i:ℝ)/4+d/4/4)⊆Icc (-1/16:ℝ) (5/16):=by
    intro i hi z hz
    have h:=hXb i hi
    exact ⟨by linarith [hz.1,h.1],by linarith [hz.2,h.2]⟩
  have hyp:∀i∈Y,Icc (d*(i:ℝ)/4-d/4/4) (d*(i:ℝ)/4+d/4/4)⊆Icc (3/16:ℝ) (9/16):=by
    intro i hi z hz
    have h:=hYb i hi
    exact ⟨by linarith [hz.1,h.1],by linarith [hz.2,h.2]⟩
  have hyn:∀i∈Y,Icc (-(d*(i:ℝ)/4)-d/4/4) (-(d*(i:ℝ)/4)+d/4/4)⊆Icc (-9/16:ℝ) (-3/16):=by
    intro i hi z hz
    have h:=hYb i hi
    exact ⟨by linarith [hz.1,h.2],by linarith [hz.2,h.1]⟩
  exact ⟨abcProductSmear_rect_full (by positivity) X Y hX hY _ _ _ _ _ _ hxb hyp,
    abcProductSmear_rect_full (by positivity) X Y hX hY _ _ _ _ _ _ hxb hyn⟩

/-- Scale a genuine discrete relative non-concentration condition by
four, with the exact all-r≥d/4 radius and constant 4^s. -/
theorem abcSlopeNC_quarter {ι:Type*}{d s A:ℝ}(hd:0<d)
    (S:Finset ι)(f:ι→ℝ)(h:abcSlopeNC d s A S f):
    abcSlopeNC (d/4) s (A*4^s) S (fun i=>f i/4):=by
  intro y r hr
  have he:S.filter (fun i=>|f i/4-y|≤r)=S.filter (fun i=>|f i-4*y|≤4*r):=by
    ext i
    rw [Finset.mem_filter,Finset.mem_filter]
    have hEq:|f i-4*y|=4*|f i/4-y|:=by
      rw [show f i-4*y=4*(f i/4-y) by ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
    rw [hEq]
    constructor <;> rintro ⟨hi,hv⟩ <;> exact ⟨hi,by linarith⟩
  rw[he]
  have hh:=h (4*y) (4*r) (by linarith)
  rw [Real.mul_rpow (by norm_num : 0≤(4:ℝ)) (by linarith : 0≤r)] at hh
  exact hh.trans_eq (by ring)

theorem abcSlopeNC_neg {ι:Type*}{d s A:ℝ}
    (S:Finset ι)(f:ι→ℝ)(h:abcSlopeNC d s A S f):
    abcSlopeNC d s A S (fun i=>-f i):=by
  intro y r hr
  have he:S.filter (fun i=>|-f i-y|≤r)=S.filter (fun i=>|f i-(-y)|≤r):=by
    ext i
    rw [Finset.mem_filter,Finset.mem_filter]
    rw [show -f i-y=-(f i-(-y)) by ring,abs_neg]
  rw [he]
  exact h (-y) r hr

end
end R532.OS29
