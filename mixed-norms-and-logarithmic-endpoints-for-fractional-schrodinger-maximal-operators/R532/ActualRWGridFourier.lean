module
public import R532.ActualRWHighMultiplier
public import R532.ActualRWPolyDecay

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset FourierTransform
open scoped Classical ENNReal NNReal Topology BigOperators Interval FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

def rwGridSlope (T:Finset (ℤ×ℤ)):Finset ℤ:=T.image Prod.fst

def rwGridIntercept (T:Finset (ℤ×ℤ))(a:ℤ):Finset ℤ:=
  (T.filter fun t=>t.1=a).image Prod.snd

def rwGridCoeff (T:Finset (ℤ×ℤ))(w:ℝ)(a:ℤ):ℂ:=
  rwPoly (rwGridIntercept T a) (fun _=>1) (-w)

def rwGridPhase (T:Finset (ℤ×ℤ))(w x:ℝ):ℂ:=
  ∑ t∈T,Complex.exp (((-2*Real.pi*((t.1:ℝ)*x+(t.2:ℝ))*w:ℝ):ℂ)*Complex.I)

theorem rwGridIntercept_inj (T:Finset (ℤ×ℤ))(a:ℤ):
    Set.InjOn Prod.snd (↑(T.filter fun t=>t.1=a):Set (ℤ×ℤ)):=by
  intro t ht u hu h
  have h1: t.1=a:=(Finset.mem_filter.mp ht).2
  have h2: u.1=a:=(Finset.mem_filter.mp hu).2
  exact Prod.ext (h1.trans h2.symm) h

theorem rwGrid_card (T:Finset (ℤ×ℤ)):
    (∑a∈rwGridSlope T,(rwGridIntercept T a).card)=T.card:=by
  unfold rwGridSlope rwGridIntercept
  simp_rw [Finset.card_image_of_injOn (rwGridIntercept_inj T _)]
  exact (Finset.card_eq_sum_card_image Prod.fst T).symm

theorem rwGridCoeff_sum (T:Finset (ℤ×ℤ))(w:ℝ)(a:ℤ):
    rwGridCoeff T w a=∑t∈T.filter (fun t=>t.1=a),rwTone t.2 (-w):=by
  unfold rwGridCoeff rwPoly rwGridIntercept
  simp only [one_mul]
  rw [Finset.sum_image (rwGridIntercept_inj T a)]

theorem rwGridPhase_poly (T:Finset (ℤ×ℤ))(w x:ℝ):
    rwGridPhase T w x=rwPoly (rwGridSlope T) (rwGridCoeff T w) (-w*x):=by
  unfold rwGridPhase rwPoly rwGridSlope
  rw [←Finset.sum_fiberwise_of_maps_to (s:=T) (t:=T.image Prod.fst)
    (g:=Prod.fst) (fun _ ht=>Finset.mem_image_of_mem _ ht)]
  apply Finset.sum_congr rfl
  intro a ha
  rw [rwGridCoeff_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  have he:t.1=a:=(Finset.mem_filter.mp ht).2
  unfold rwTone
  rw [←Complex.exp_add]
  congr 1
  push_cast
  rw [←he]
  ring

def rwGridProfile (f:SchwartzMap ℝ ℂ)(T:Finset (ℤ×ℤ))(δ x:ℝ):SchwartzMap ℝ ℂ:=
  ∑t∈T,f.compSubConstCLM ℂ (δ*((t.1:ℝ)*x+(t.2:ℝ)))

theorem rwGridProfile_apply (f:SchwartzMap ℝ ℂ)(T:Finset (ℤ×ℤ))(δ x y:ℝ):
    rwGridProfile f T δ x y=∑t∈T,f (y-δ*((t.1:ℝ)*x+(t.2:ℝ))):=by
  unfold rwGridProfile
  simp [SchwartzMap.compSubConstCLM_apply]

theorem rwGridProfile_fourier (f:SchwartzMap ℝ ℂ)(T:Finset (ℤ×ℤ))(δ x ξ:ℝ):
    (𝓕 (rwGridProfile f T δ x)) ξ=(𝓕 f) ξ*rwGridPhase T (δ*ξ) x:=by
  unfold rwGridProfile rwGridPhase
  rw [fourier_sum]
  simp only [SchwartzMap.sum_apply,rwSchwartz_fourier_translate,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [mul_comm]
  congr 2
  push_cast
  ring

theorem rwGridPhase_continuous (T:Finset (ℤ×ℤ)):
    Continuous (fun z:ℝ×ℝ=>rwGridPhase T z.1 z.2):=by
  unfold rwGridPhase
  fun_prop

theorem rwGridPhase_norm (T:Finset (ℤ×ℤ))(w x:ℝ):
    ‖rwGridPhase T w x‖ ≤ T.card:=by
  unfold rwGridPhase
  apply (norm_sum_le _ _).trans_eq
  calc
    _=∑t∈T,(1:ℝ):=Finset.sum_congr rfl (fun t _=>Complex.norm_exp_ofReal_mul_I _)
    _=_:=by simp

end
end R532
