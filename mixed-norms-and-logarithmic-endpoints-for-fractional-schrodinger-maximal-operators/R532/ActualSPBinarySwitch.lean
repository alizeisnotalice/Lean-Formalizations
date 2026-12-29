module
public import R532.ActualSPBinarySum
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def spSwitch (x y:ℕ→ℕ)(l j:ℕ):ℕ:=if j<l then y j else x j

theorem spSwitch_step_same (x y:ℕ→ℕ)(j k:ℕ)(hk:k≠j):
    spSwitch x y j k=spSwitch x y (j+1) k:=by
  unfold spSwitch
  by_cases h:k<j
  · simp [h,show k<j+1 by omega]
  · simp [h,show ¬k<j+1 by omega]

theorem spSwitch_step_eq (x y:ℕ→ℕ)(j:ℕ)(h:x j=y j):spSwitch x y j=spSwitch x y (j+1):=by
  funext k
  by_cases hk:k=j
  · subst k
    simp [spSwitch,h]
  · exact spSwitch_step_same _ _ _ _ hk

theorem spProfile_exponents {T N:ℕ}{S:Finset ℕ}{b e:ℕ→ℕ}
    (hS:S.Nonempty)(hP:spProfile T N S b e){j:ℕ}(hj:j<N):
    e j≤ T∧(b j=0→e j=T)∧(0<b j→4≤e j):=by
  obtain ⟨p,hp⟩:=hS.image (fun i=>i/(2^T)^(j+1))
  have H:=(hP j hj).2.2 p hp
  exact ⟨H.2.1,H.2.2.2.2.1,fun hb=>(H.2.2.2.2.2 hb).1⟩

theorem spSwitch_digit_cap {T N:ℕ}{S:Finset ℕ}{b e:ℕ→ℕ}
    (L:SPBinaryLeaf T N S b e)(hS:S.Nonempty)(hP:spProfile T N S b e)
    {x y:ℕ→ℕ}(hx:∀k<N,x k<2^(T-e k))(hy:∀k<N,y k<2^(T-e k))
    {j:ℕ}(hj:j<N)(hNe:x j≠y j):
    0<b j∧4≤e j∧
    3*(2:ℝ)^(e j)*(2^T:ℝ)^j≤
      |spBinarySum L (spSwitch x y (j+1))-spBinarySum L (spSwitch x y j)|∧
    |spBinarySum L (spSwitch x y (j+1))-spBinarySum L (spSwitch x y j)| ≤ 9*(2^T:ℝ)^(j+1):=by
  obtain ⟨he,h0,h4⟩:=spProfile_exponents hS hP hj
  have hX:=hx j hj
  have hY:=hy j hj
  have hb:0<b j:=by
    by_contra! h
    have H:e j=T:=h0 (by omega)
    rw [H,Nat.sub_self,pow_zero] at hX hY
    omega
  have hC:2^(T-e j)≤2^T:=Nat.pow_le_pow_right (by norm_num) (by omega)
  have hXle:x j≤2^T:=hX.le.trans hC
  have hYle:y j≤2^T:=hY.le.trans hC
  have hSX:spSwitch x y j j=x j:=by simp [spSwitch]
  have hSY:spSwitch x y (j+1) j=y j:=by simp [spSwitch]
  obtain ⟨hL,hU⟩:=spBinarySum_digit_abs L hj hb
    (fun k hk=>spSwitch_step_same x y j k hk)
    (show spSwitch x y j j≤2^T from hSX.symm ▸ hXle)
    (show spSwitch x y (j+1) j≤2^T from hSY.symm ▸ hYle)
  rw [hSX,hSY] at hL hU
  have hAbs1:1≤ |(y j:ℝ)-(x j:ℝ)|:=by
    rcases lt_or_gt_of_ne hNe with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le))]
      have H:(x j:ℝ)+1≤(y j:ℝ):=by exact_mod_cast (show x j+1≤ y j by omega)
      linarith only [H]
    · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h.le))]
      have H:(y j:ℝ)+1≤(x j:ℝ):=by exact_mod_cast (show y j+1≤ x j by omega)
      linarith only [H]
  have hAbs2:|(y j:ℝ)-(x j:ℝ)| ≤ (2:ℝ)^(T-e j):=by
    have hX':(x j:ℝ)≤ (2:ℝ)^(T-e j):=by exact_mod_cast hX.le
    have hY':(y j:ℝ)≤ (2:ℝ)^(T-e j):=by exact_mod_cast hY.le
    exact abs_le.mpr ⟨by linarith only [hX',show 0≤(y j:ℝ) by positivity],by linarith only [hY',show 0≤(x j:ℝ) by positivity]⟩
  refine ⟨hb,h4 hb,?_,?_⟩
  · have H:3*(2:ℝ)^(e j)*(2^T:ℝ)^j≤3*(2:ℝ)^(e j)*(2^T:ℝ)^j*|(y j:ℝ)-(x j:ℝ)|:=by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hAbs1 (show 0≤3*(2:ℝ)^(e j)*(2^T:ℝ)^j by positivity)
    exact H.trans hL
  · apply hU.trans
    calc
      _≤ 9*(2:ℝ)^(e j)*(2^T:ℝ)^j*(2:ℝ)^(T-e j):=mul_le_mul_of_nonneg_left hAbs2 (by positivity)
      _=9*(2^T:ℝ)^(j+1):=by
        rw [pow_succ]
        have H:(2:ℝ)^(e j)*(2:ℝ)^(T-e j)=(2:ℝ)^T:=by rw [←pow_add,Nat.add_sub_of_le he]
        calc
          _=9*(2^T:ℝ)^j*((2:ℝ)^(e j)*(2:ℝ)^(T-e j)):=by ring
          _=_:=by rw [H];ring

theorem spSwitch_prefix_bound {T N:ℕ}{S:Finset ℕ}{b e:ℕ→ℕ}
    (L:SPBinaryLeaf T N S b e)(hS:S.Nonempty)(hP:spProfile T N S b e)(hT:0<T)
    {x y:ℕ→ℕ}(hx:∀k<N,x k<2^(T-e k))(hy:∀k<N,y k<2^(T-e k)):
    ∀l≤N,|spBinarySum L (spSwitch x y l)-spBinarySum L x| ≤ 18*(2^T:ℝ)^l:=by
  have hM:2≤ (2^T:ℝ):=by exact_mod_cast (show 2≤2^T by simpa using Nat.pow_le_pow_right (by norm_num:0<2) (show 1≤ T by omega))
  intro l
  induction l with
  |zero=>
    intro hl
    have he:spSwitch x y 0=x:=by funext k;simp [spSwitch]
    rw [he,sub_self,abs_zero,pow_zero]
    norm_num
  |succ l ih=>
    intro hl
    have hOld:=ih (by omega)
    have hStep:|spBinarySum L (spSwitch x y (l+1))-spBinarySum L (spSwitch x y l)| ≤ 9*(2^T:ℝ)^(l+1):=by
      by_cases he:x l=y l
      · rw [←spSwitch_step_eq x y l he,sub_self,abs_zero];positivity
      · exact (spSwitch_digit_cap L hS hP hx hy (by omega) he).2.2.2
    have hPow:18*(2^T:ℝ)^l≤ 9*(2^T:ℝ)^(l+1):=by
      rw [pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_right hM (show 0≤ (2^T:ℝ)^l by positivity)]
    linarith only [hOld,hStep,hPow,abs_sub_le (spBinarySum L (spSwitch x y (l+1))) (spBinarySum L (spSwitch x y l)) (spBinarySum L x)]

end
end R532
