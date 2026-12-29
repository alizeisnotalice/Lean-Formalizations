module
public import R532.ActualABCSignedCompress
@[expose] public section
namespace R532.OS29
open Finset Set
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 400000
theorem abcCompress_nc (n:ℕ){s m:ℤ}(hm:0 < m)(hs:s=1∨s= -1)
    (X:Finset ℤ){β H:ℝ}(hβ:0 ≤ β)(hH:0 ≤ H)
    (hNC:abcSlopeNC (delta n) β H X (fun x=>delta n*(x:ℝ))):
    abcSlopeNC (delta n) β (H*(m:ℝ)*(2*m:ℝ)^β) (X.image (abcCompressIndex n s m))
      (fun x=>delta n*(x:ℝ)):=by
  let d:=delta n
  have hd:0 < d:=delta_pos n
  have hmR:0 < (m:ℝ):=by exact_mod_cast hm
  have hm1:1 ≤ (m:ℝ):=by exact_mod_cast Int.add_one_le_of_lt hm
  let F:=X.image (abcCompressIndex n s m)
  have hI:@Finset.image ℤ ℤ (Classical.decEq _) (abcCompressIndex n s m) X=F:=by ext z;simp only[F,Finset.mem_image]
  have hCard:(X.card:ℝ) ≤ (m:ℝ)*F.card:=by
    rw[←hI]
    apply abc_image_card_lower X (abcCompressIndex n s m) (m:=(m:ℝ))
    intro z hz
    have he:@Finset.filter ℤ (fun x=>abcCompressIndex n s m x=z) (Classical.decPred _) X = X.filter (fun x=>abcCompressIndex n s m x=z):=by ext x;simp only[Finset.mem_filter]
    rw[he]
    exact abcCompress_fiber n s m hm X z
  intro u r hr
  have hr0:0 < r:=hd.trans_le hr
  let w:ℝ:=s*((m:ℝ)*u-abcReflectShift s)
  have hS:∀x∈X,|d*(abcCompressIndex n s m x:ℝ)-u| ≤ r→|d*(x:ℝ)-w| ≤ 2*(m:ℝ)*r:=by
    intro x hx hnear
    have hErr:=abcCompress_error n (x:=x) hm hs
    have he:|(s*(d*(x:ℝ))+abcReflectShift s)/(m:ℝ)-u| ≤ 2*r:=by
      calc
        _ ≤ |(s*(d*(x:ℝ))+abcReflectShift s)/(m:ℝ)-d*(abcCompressIndex n s m x:ℝ)|+|d*(abcCompressIndex n s m x:ℝ)-u|:=by
          calc
            _=|((s*(d*(x:ℝ))+abcReflectShift s)/(m:ℝ)-d*(abcCompressIndex n s m x:ℝ))+(d*(abcCompressIndex n s m x:ℝ)-u)|:=by congr 1;ring
            _≤_:=abs_add_le _ _
        _ ≤ _:=by rw[abs_sub_comm] at hErr;linarith only[hErr,hnear,hr]
    have H:|(m:ℝ)*((s*(d*(x:ℝ))+abcReflectShift s)/(m:ℝ)-u)|≤(m:ℝ)*(2*r):=by
      rw[abs_mul,abs_of_pos hmR]
      exact mul_le_mul_of_nonneg_left he hmR.le
    have heM:(m:ℝ)*((s*(d*(x:ℝ))+abcReflectShift s)/(m:ℝ)-u)=s*(d*(x:ℝ))+abcReflectShift s-(m:ℝ)*u:=by field_simp
    rw[heM] at H
    rcases hs with rfl|rfl
    · have heV:|((1:ℤ):ℝ)*(d*(x:ℝ))+abcReflectShift 1-(m:ℝ)*u|=|d*(x:ℝ)-w|:=by simp[w,abcReflectShift]
      rw[heV] at H
      linarith only[H]
    · have heV:|((-1:ℤ):ℝ)*(d*(x:ℝ))+abcReflectShift (-1)-(m:ℝ)*u|=|d*(x:ℝ)-w|:=by
        rw[←abs_neg (d*(x:ℝ)-w)]
        congr 1
        norm_num[w,abcReflectShift];ring
      rw[heV] at H
      linarith only[H]
  have hCount:(((F.filter (fun z:ℤ=>|d*(z:ℝ)-u| ≤ r)).card:ℝ)) ≤ 
      ((X.filter (fun x:ℤ=>|d*(x:ℝ)-w| ≤ 2*(m:ℝ)*r)).card:ℝ):=by
    have H:=abc_image_filter_upper X (abcCompressIndex n s m) (fun z:ℤ=>|d*(z:ℝ)-u|≤r) (fun x:ℤ=>|d*(x:ℝ)-w|≤2*(m:ℝ)*r) hS
    rw[hI] at H
    exact_mod_cast H
  have hRadius:d ≤ 2*(m:ℝ)*r:=hr.trans (by nlinarith only[mul_le_mul_of_nonneg_right hm1 hr0.le,hr0])
  have H0:=hNC w (2*(m:ℝ)*r) hRadius
  have hPow:(2*(m:ℝ)*r)^β=(2*(m:ℝ))^β*r^β:=Real.mul_rpow (by positivity) hr0.le
  rw[hPow] at H0
  refine hCount.trans (H0.trans ?_)
  have HH:=mul_le_mul_of_nonneg_left hCard (show 0 ≤ H*((2*(m:ℝ))^β*r^β) by positivity)
  nlinarith only[HH]
end
end R532.OS29
