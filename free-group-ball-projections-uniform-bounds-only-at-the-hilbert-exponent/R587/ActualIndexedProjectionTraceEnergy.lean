module
public import R587.ActualIndexedProjectionOrthogonal
@[expose] public section
noncomputable section
namespace R587.IndexedProjection
open scoped CStarAlgebra ComplexOrder
variable {I:Type} [DecidableEq I]
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

def freeProjectionEnergy (τ:ComplexTracialState A)(x:A):ℝ:=τ.realTrace (star x*x)

theorem freeProjectionEnergy_nonneg (τ:ComplexTracialState A)(x:A):0≤freeProjectionEnergy τ x:=
  τ.realTrace.toPositiveLinearMap.map_nonneg (star_mul_self_nonneg x)

theorem freeProjectionEnergy_add_le (τ:ComplexTracialState A)(x y:A):
    freeProjectionEnergy τ (x+y)≤2*(freeProjectionEnergy τ x+freeProjectionEnergy τ y):=by
  have h:=freeProjectionEnergy_nonneg τ (x-y)
  unfold freeProjectionEnergy at *
  simp only [star_sub,sub_mul,mul_sub,map_sub] at h
  simp only [star_add,add_mul,mul_add,map_add]
  linarith

theorem freeProjectionEnergy_projector (τ:ComplexTracialState A){Q:A}(hQ:Q*Q=Q)(hS:IsSelfAdjoint Q)(x:A):
    freeProjectionEnergy τ (Q*x)=τ.realTrace (star x*Q*x):=by
  unfold freeProjectionEnergy
  rw [star_mul,show star Q=Q from hS]
  rw [mul_assoc (star x) Q,←mul_assoc Q Q x,hQ,mul_assoc]

theorem freeProjectionEnergy_projector_le (τ:ComplexTracialState A){Q:A}(hQ:Q*Q=Q)(hS:IsSelfAdjoint Q)(x:A):
    freeProjectionEnergy τ (Q*x)≤freeProjectionEnergy τ x:=by
  rw [freeProjectionEnergy_projector τ hQ hS]
  have H:=freeProjectionEnergy_nonneg τ ((1-Q)*x)
  have hQ':(1-Q)*(1-Q)=1-Q:=by simp only [sub_mul,mul_sub,one_mul,mul_one,hQ];abel
  have hS':IsSelfAdjoint (1-Q):=by change star (1-Q)=1-Q;rw [star_sub,star_one,hS]
  rw [freeProjectionEnergy_projector τ hQ' hS'] at H
  simp only [mul_sub,mul_one,sub_mul,map_sub] at H
  unfold freeProjectionEnergy
  linarith

def freeProjectionCombination (Q:I→A)(t:ℝ)(S:Finset (List I))(a:List I→ℂ):A:=
  ∑ w∈S,a w • freeProjectionWord Q t w

theorem freeProjectionCombination_inner (τ:ComplexTracialState A)(F:I→StarSubalgebra ℂ A)
    (hF:IndexedFreeFamily τ F)(Q:I→A)(hMem:∀i,Q i∈F i)(hQ:∀i,Q i*Q i=Q i)
    (hS:∀i,IsSelfAdjoint (Q i)){t:ℝ}(hTr:∀i,τ.complexTrace (Q i)=t)
    (S T:Finset (List I))(a b:List I→ℂ)
    (hSC:∀w∈S,w.IsChain (·≠·))(hTC:∀w∈T,w.IsChain (·≠·)):
    τ.complexTrace (star (freeProjectionCombination Q t S a)*freeProjectionCombination Q t T b)=
      ∑w∈S∩T,star (a w)*b w*((t*(1-t):ℝ):ℂ)^w.length:=by
  classical
  unfold freeProjectionCombination
  rw [star_sum,Finset.sum_mul,map_sum]
  calc
    _=∑u∈S,∑v∈T,star (a u)*b v*(if u=v then ((t*(1-t):ℝ):ℂ)^u.length else 0):=by
      apply Finset.sum_congr rfl;intro u hu
      rw [Finset.mul_sum,map_sum]
      apply Finset.sum_congr rfl;intro v hv
      rw [star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,map_smul,smul_eq_mul,freeProjectionWord_inner τ F hF Q hMem hQ hS hTr _ _ (hSC u hu) (hTC v hv)]
    _=_:=by
      rw [show S∩T=S.filter (·∈T) by ext w; simp,Finset.sum_filter]
      apply Finset.sum_congr rfl;intro u hu
      by_cases h:u∈T
      · rw [if_pos h,Finset.sum_eq_single_of_mem u h]
        · simp
        · intro v hv hvu;simp [Ne.symm hvu]
      · rw [if_neg h]
        apply Finset.sum_eq_zero;intro v hv
        have hne:u≠v:=fun e=>h (e.symm ▸ hv)
        simp [hne]

theorem freeProjectionCombination_energy (τ:ComplexTracialState A)(F:I→StarSubalgebra ℂ A)
    (hF:IndexedFreeFamily τ F)(Q:I→A)(hMem:∀i,Q i∈F i)(hQ:∀i,Q i*Q i=Q i)
    (hS:∀i,IsSelfAdjoint (Q i)){t:ℝ}(hTr:∀i,τ.complexTrace (Q i)=t)
    (S:Finset (List I))(a:List I→ℂ)(hSC:∀w∈S,w.IsChain (·≠·)):
    freeProjectionEnergy τ (freeProjectionCombination Q t S a)=
      ∑w∈S,‖a w‖^2*(t*(1-t))^w.length:=by
  have H:=freeProjectionCombination_inner τ F hF Q hMem hQ hS hTr S S a a hSC hSC
  rw [Finset.inter_self] at H
  have R:=congrArg Complex.re H
  unfold freeProjectionEnergy
  rw [←τ.re_eq,R]
  change Complex.reCLM (∑w∈S,star (a w)*a w*((t*(1-t):ℝ):ℂ)^w.length)=_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro w hw
  have he:star (a w)*a w=((‖a w‖^2:ℝ):ℂ):=by rw [←Complex.normSq_eq_norm_sq];exact Complex.normSq_eq_conj_mul_self.symm
  rw [he,←Complex.ofReal_pow,←Complex.ofReal_mul]
  rfl

end R587.IndexedProjection
