module
public import R587.ActualCircleToeplitzCoefficients
@[expose] public section
noncomputable section
namespace R587
open Set Function

theorem actual_hasSum_injective_support {I J:Type*}{f:I→ℝ}{g:J→ℝ}{e:I→J}
    (he:Injective e)(hf:∀i,g (e i)=f i)(h0:∀j∉range e,g j=0){a:ℝ}(h:HasSum f a):HasSum g a:=by
  let E:=Equiv.ofInjective e he
  have hG:HasSum (fun x:range e=>g x.val) a:=by
    apply (E.hasSum_iff).mp
    convert h using 1
    funext i
    change g (e i)=f i
    exact hf i
  apply (hasSum_subtype_iff_of_support_subset (s:=range e) (f:=g) _).mp hG
  intro j hj
  by_contra hn
  exact hj (h0 j hn)

theorem circlePaperWordCoeff_mass (M:ℕ)(hM:0<M):
    HasSum (fun g:PaperGroup=>‖circlePaperWordCoeff M hM g‖^2) 1:=by
  apply actual_hasSum_injective_support (circleTupleGroupWord_injective (M^3))
  · intro x;rw [circlePaperWordCoeff_word]
  · intro g hg;rw [circlePaperWordCoeff_outside M hM hg];simp
  · exact circleTupleMass_hasSum (circlePaperDelta M) (paperTimeAlpha M hM)
      (circlePaperDelta_pos M hM) ((circlePaperDelta_small M hM).trans (by norm_num)) (M^3) 0

theorem circlePaperWordCoeff_length_mass (M:ℕ)(hM:0<M):
    HasSum (fun g:PaperGroup=>(FreeGroup.norm g:ℝ)*‖circlePaperWordCoeff M hM g‖^2)
      (((M^3:ℕ):ℝ)*(1+2/circleWaveNormSq (circlePaperDelta M))):=by
  apply actual_hasSum_injective_support (circleTupleGroupWord_injective (M^3))
  · intro x;rw [circlePaperWordCoeff_word,circleTupleGroupWord_norm,Nat.cast_add]
  · intro g hg;rw [circlePaperWordCoeff_outside M hM hg];simp
  · exact circleTupleMass_total_degree (circlePaperDelta M) (paperTimeAlpha M hM)
      (circlePaperDelta_pos M hM) ((circlePaperDelta_small M hM).trans (by norm_num)) (M^3) 0

theorem circlePaperWordCoeff_bad (M:ℕ)(hM:0<M){k:ℕ}(hk:0<k){η:ℝ}(hη:0≤η)
    (hkη:12*((M^3:ℕ):ℝ)≤η*k):
    ∑'g:PaperGroup,(toeplitzBadSet k circlePaperH η (fun g:PaperGroup=>(FreeGroup.norm g:ℤ)) (fun _=>0)).indicator
      (fun g=>‖circlePaperWordCoeff M hM g‖^2) g≤η:=by
  let w:=fun g:PaperGroup=>‖circlePaperWordCoeff M hM g‖^2
  let bad:=toeplitzBadSet k circlePaperH η (fun g:PaperGroup=>(FreeGroup.norm g:ℤ)) (fun _=>0)
  have hW:Summable w:=(circlePaperWordCoeff_mass M hM).summable
  have hL:=circlePaperWordCoeff_length_mass M hM
  have hB:Summable (bad.indicator w):=hW.indicator _
  have hI:∀g:PaperGroup,bad.indicator w g≤(4/(k:ℝ))*((FreeGroup.norm g:ℝ)*w g):=by
    intro g
    by_cases hg:g∈bad
    · rw [indicator_of_mem hg]
      have hg':(k:ℝ)/4<(FreeGroup.norm g:ℝ):=by
        have H:|((FreeGroup.norm g:ℕ):ℝ)|=(FreeGroup.norm g:ℝ):=abs_of_nonneg (Nat.cast_nonneg _)
        change (k:ℝ)/4 < |(((FreeGroup.norm g:ℕ):ℤ):ℝ)| ∨ η < circlePaperH*abs ((0:ℤ):ℝ) at hg
        push_cast at hg
        rw [H] at hg
        simpa [not_lt.mpr hη] using hg
      have hk':0<(k:ℝ):=by exact_mod_cast hk
      have hRat:1≤4/(k:ℝ)*(FreeGroup.norm g:ℝ):=by
        rw [div_mul_eq_mul_div]
        exact (le_div_iff₀ hk').mpr (by linarith)
      rw [←mul_assoc]
      simpa using mul_le_mul_of_nonneg_right hRat (show 0≤w g from sq_nonneg _)
    · rw [indicator_of_notMem hg]
      exact mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have hSum:=hB.tsum_le_tsum hI (hL.summable.mul_left _)
  rw [tsum_mul_left,hL.tsum_eq] at hSum
  have hD:1≤circleWaveNormSq (circlePaperDelta M):=by unfold circleWaveNormSq; nlinarith [sq_nonneg (circlePaperDelta M)]
  have hBound:2/circleWaveNormSq (circlePaperDelta M)≤2:=(div_le_iff₀ (circleWaveNormSq_pos _)).mpr (by linarith)
  calc
    _≤_:=hSum
    _≤4/(k:ℝ)*(((M^3:ℕ):ℝ)*3):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) (by positivity)
    _=12*((M^3:ℕ):ℝ)/(k:ℝ):=by ring
    _≤η:=(div_le_iff₀ (by exact_mod_cast hk)).mpr hkη

end R587
