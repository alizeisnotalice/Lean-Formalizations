module
public import R604.ActualChainCoefficients
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
noncomputable section

theorem chainSign_on_closed {f:ℝ→ℝ} (hf:Continuous f) {u v:ℝ} (huv:u<v)
    (hz:∀t∈Ioo u v,f t≠0):
    ∃s:ℝ,(s=1∨s= -1)∧∀t∈Icc u v,0≤s*f t:=by
  let m:ℝ:=(u+v)/2
  have hm:m∈Ioo u v:=⟨by dsimp [m];linarith,by dsimp [m];linarith⟩
  have hSame:∀{x y:ℝ},x∈Ioo u v→y∈Ioo u v→f x<0→0<f y→False:=by
    intro x y hx hy hfx hfy
    by_cases hxy:x≤y
    · obtain ⟨t,ht,hft⟩:=(intermediate_value_Icc hxy hf.continuousOn) (show (0:ℝ)∈Icc (f x) (f y) from ⟨hfx.le,hfy.le⟩)
      exact hz t ⟨hx.1.trans_le ht.1,ht.2.trans_lt hy.2⟩ hft
    · obtain ⟨t,ht,hft⟩:=(intermediate_value_Icc' (le_of_not_ge hxy) hf.continuousOn) (show (0:ℝ)∈Icc (f x) (f y) from ⟨hfx.le,hfy.le⟩)
      exact hz t ⟨hy.1.trans_le ht.1,ht.2.trans_lt hx.2⟩ hft
  let s:ℝ:=if 0<f m then 1 else -1
  have hS:s=1∨s= -1:=by unfold s;split <;> simp
  let C:Set ℝ:={t|0≤s*f t}
  have hC:IsClosed C:=isClosed_le continuous_const (continuous_const.mul hf)
  have hSub:Ioo u v⊆C:=by
    intro t ht
    change 0≤s*f t
    unfold s
    split
    · rename_i h
      rw [one_mul]
      by_contra! hbad
      exact hSame ht hm hbad h
    · rename_i h
      rw [neg_one_mul]
      have hfm:f m<0:=lt_of_le_of_ne (le_of_not_gt h) (hz m hm)
      by_contra! hbad
      exact hSame hm ht hfm (by linarith)
  refine ⟨s,hS,fun t ht=>?_⟩
  have H:=closure_minimal hSub hC
  rw [closure_Ioo huv.ne] at H
  exact H ht

def chainSignEndpoint (u v:ℝ) (s:ℕ→ℝ) (j:ℕ):ℝ:=if s j=s (j+1) then u else v

theorem chainSignEndpoint_mem (u v:ℝ) (huv:u≤v) (s:ℕ→ℝ) (j:ℕ):
    chainSignEndpoint u v s j∈Icc u v:=by
  unfold chainSignEndpoint
  split <;> simp [huv]

theorem chainCoefficient_sign {n:ℕ} {a c:ℝ} (D:FiberChainData n a c) (hac:a<c)
    {u v:ℝ} (huv:u≤v) (s:ℕ→ℝ) (hs:∀j,s j=1∨s j= -1)
    (d j:ℕ) (hd:d+j≤D.b) {t:ℝ} (ht:t∈Icc u v):
    0≤s j*s (j+d)*chainCoefficient D (chainSignEndpoint u v s) d j t:=by
  induction d generalizing j t with
  | zero=>
    rw [Nat.add_zero,chainCoefficient,mul_one]
    rcases hs j with h|h <;> rw [h] <;> norm_num
  | succ d ih=>
    have hJ:j<D.b:=by omega
    let e:=chainSignEndpoint u v s
    let F:=fun r=>chainWeightZero D j r*chainCoefficient D e d (j+1) r
    have hInd:∀r∈Icc u v,0≤s (j+1)*s (j+1+d)*chainCoefficient D e d (j+1) r:=fun r hr=>ih (j+1) (by omega) hr
    have hIndex:j+(d+1)=j+1+d:=by omega
    rw [hIndex,chainCoefficient,←intervalIntegral.integral_const_mul]
    change 0≤∫r in e j..t,(s j*s (j+1+d))*F r
    by_cases he:s j=s (j+1)
    · have heq:e j=u:=if_pos he
      rw [heq]
      apply intervalIntegral.integral_nonneg ht.1
      intro r hr
      have H:=mul_nonneg (chainWeightZero_nonneg D j hJ r) (hInd r ⟨hr.1,hr.2.trans ht.2⟩)
      unfold F
      rw [he]
      convert H using 1 <;> ring
    · have heq:e j=v:=if_neg he
      have hop:s j= -s (j+1):=by
        rcases hs j with h|h <;> rcases hs (j+1) with h'|h' <;> rw [h,h'] at he ⊢ <;> first | contradiction | norm_num
      rw [heq,intervalIntegral.integral_symm,←intervalIntegral.integral_neg]
      apply intervalIntegral.integral_nonneg ht.2
      intro r hr
      have H:=mul_nonneg (chainWeightZero_nonneg D j hJ r) (hInd r ⟨ht.1.trans hr.1,hr.2⟩)
      unfold F
      rw [hop]
      convert H using 1 <;> ring

end
end R604
