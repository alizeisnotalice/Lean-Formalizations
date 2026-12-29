module
public import R532.ActualCFJLZRecordBroadBudget

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology Interval

def treeIntersectionMultiplier (T:BetaFrequencyTree)(I P:FrequencyNode)(ξ:ℝ):ℝ:=
  ∑i ∈ T.freqKeys.filter (fun i=>T.freq i ∈ T.nodeInterval I∩T.nodeInterval P),
    cfjlzPartition (T.H*(ξ-T.freq i))

theorem treeIntersectionMultiplier_laminar (T:BetaFrequencyTree){I P:FrequencyNode}
    (hI:T.validNode I)(hP:T.validNode P):
    (T.ancestor I P∧treeIntersectionMultiplier T I P=treePartitionMultiplier T I)∨
    (T.ancestor P I∧treeIntersectionMultiplier T I P=treePartitionMultiplier T P)∨
    treeIntersectionMultiplier T I P=0 :=by
  rcases T.node_laminar hI.1 hP.1 with h|h|h
  · exact Or.inl ⟨h,by
      funext ξ
      unfold treeIntersectionMultiplier treePartitionMultiplier
      apply Finset.sum_congr _ (fun _ _=>rfl)
      ext i
      simp only [Finset.mem_filter,Set.mem_inter_iff]
      exact ⟨fun H=>⟨H.1,H.2.1⟩,fun H=>⟨H.1,H.2,T.ancestor_interval h hP.1 H.2⟩⟩⟩
  · exact Or.inr (Or.inl ⟨h,by
      funext ξ
      unfold treeIntersectionMultiplier treePartitionMultiplier
      apply Finset.sum_congr _ (fun _ _=>rfl)
      ext i
      simp only [Finset.mem_filter,Set.mem_inter_iff]
      exact ⟨fun H=>⟨H.1,H.2.2⟩,fun H=>⟨H.1,T.ancestor_interval h hI.1 H.2,H.2⟩⟩⟩)
  · exact Or.inr (Or.inr (by
      funext ξ
      unfold treeIntersectionMultiplier
      have he:(T.freqKeys.filter (fun i=>T.freq i ∈ T.nodeInterval I∩T.nodeInterval P))=∅:=by
        apply Finset.not_nonempty_iff_eq_empty.mp
        rintro ⟨i,hi⟩
        exact Set.disjoint_left.mp h (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2
      rw [he,Finset.sum_empty]
      rfl))

theorem ancestor_support_in_big_interval (T:BetaFrequencyTree){J I:FrequencyNode}
    (hJ:T.validNode J)(hI:T.validNode I)(h:T.ancestor J I):
    Function.support (treePartitionMultiplier T J)⊆
      Ioo (T.center I.1 I.2-6/T.scale I.1) (T.center I.1 I.2+6/T.scale I.1):=by
  intro x hx
  have hLow:T.left I.1 I.2 ≤ T.left J.1 J.2:=by
    have hMem:T.left J.1 J.2 ∈ T.nodeInterval J:=by
      exact ⟨le_rfl,(T.center_mem J.1 J.2).1.trans_lt (T.center_mem J.1 J.2).2⟩
    exact (T.ancestor_interval h hI.1 hMem).1
  have hHigh:T.right J.1 J.2 ≤ T.right I.1 I.2:=by
    by_contra! hh
    let y:=max (T.left J.1 J.2) (T.right I.1 I.2)
    have hy:y ∈ T.nodeInterval J:=⟨le_max_left _ _,max_lt ((T.center_mem J.1 J.2).1.trans_lt (T.center_mem J.1 J.2).2) hh⟩
    exact not_lt_of_ge (le_max_right _ _) (T.ancestor_interval h hI.1 hy).2
  have hLo:T.left J.1 J.2-1/T.H<x:=by
    by_contra! he
    exact hx (treePartitionMultiplier_zero T J hJ (Or.inl he))
  have hHi:x<T.right J.1 J.2:=by
    by_contra! he
    exact hx (treePartitionMultiplier_zero T J hJ (Or.inr he))
  have hA:=T.scale_pos I.1
  have hInv:=one_div_le_one_div_of_le hA (T.scale_le_H I.1)
  constructor
  · unfold BetaFrequencyTree.center BetaFrequencyTree.left at *
    linarith only [hLo,hLow,hInv,show (4*(I.2:ℝ)+2)/T.scale I.1-6/T.scale I.1=4*(I.2:ℝ)/T.scale I.1-4/T.scale I.1 by ring,
      show (1:ℝ)/T.scale I.1 ≤ 4/T.scale I.1 by exact div_le_div_of_nonneg_right (by norm_num) hA.le]
  · unfold BetaFrequencyTree.center BetaFrequencyTree.right at *
    linarith only [hHi,hHigh,show (4*(I.2:ℝ)+2)/T.scale I.1+6/T.scale I.1=4*((I.2:ℝ)+1)/T.scale I.1+4/T.scale I.1 by ring,show 0 ≤ 4/T.scale I.1 by positivity]

/-- Literal (2.13): actual m times the actual intersection multiplier,
with a uniform bound in H and no dependence on tree depth. -/
theorem actual_tree_stieltjes_uniform:
    ∃C:ℝ,0<C∧∀(T:BetaFrequencyTree)(I P:FrequencyNode)(hI:T.validNode I)(hP:T.validNode P)
      (φ:ℝ → ℝ)(h:ℝ → ℂ)(hφ:Measurable φ)(hh:Measurable h)(hLp:MemLp h 2 volume)
      (B:ℝ)(hB:0 ≤ B)(hEn:(∫ξ,‖h ξ‖^2) ≤ B^2)
      (m:ℝ → ℂ)(hm:ContDiff ℝ 1 m)(D:ℝ)(hD:0 ≤ D)(hSup:∀x,‖m x‖ ≤ D)
      (hDer:Integrable (deriv m))(hL1:(∫x,‖deriv m x‖) ≤ D)(z:Plane),
        ‖actualPhaseEvolution φ h (fun ξ=>m ξ*(treeIntersectionMultiplier T I P ξ:ℂ)) z‖ ≤ 
          C*D*actualIntervalSup φ h (T.center I.1 I.2-6/T.scale I.1) (T.center I.1 I.2+6/T.scale I.1) z :=by
  obtain ⟨A,hA,hAb⟩:=treePartitionMultiplier_uniform_derivatives 0
  refine ⟨4*(1+A),by linarith,?_⟩
  intro T I P hI hP φ h hφ hh hLp B hB hEn m hm D hD hSup hDer hL1 z
  let a:=T.center I.1 I.2-6/T.scale I.1
  let b:=T.center I.1 I.2+6/T.scale I.1
  have hab:a ≤ b:=by unfold a b;linarith [div_nonneg (by norm_num:0≤(6:ℝ)) (T.scale_pos I.1).le]
  have hDo (J:FrequencyNode)(hJ:T.validNode J)(hAnc:T.ancestor J I):
      ‖actualPhaseEvolution φ h (fun ξ=>m ξ*(treePartitionMultiplier T J ξ:ℂ)) z‖ ≤ 4*(1+A)*D*actualIntervalSup φ h a b z:=by
    let g:=fun x=>(treePartitionMultiplier T J x:ℂ)
    let m':=fun x=>m x*g x
    have hgS:=treePartitionMultiplier_smooth T J hJ
    have hgS':ContDiff ℝ (↑(⊤:ℕ∞)) g:=Complex.ofRealCLM.contDiff.comp hgS
    have hg:ContDiff ℝ 1 g:=hgS'.of_le (by simp)
    have hm':ContDiff ℝ 1 m':=hm.mul hg
    have hSupp:Function.support g⊆Ioo a b:=by
      intro x hx
      apply ancestor_support_in_big_interval T hJ hI hAnc
      intro H
      exact hx (by simp [g,H])
    have hmb:m' b=0:=by
      have he:g b=0:=by by_contra! H;exact (lt_irrefl _ (hSupp H).2)
      simp [m',he]
    have hGsup:∀x,‖g x‖ ≤ 1:=by
      intro x
      unfold g
      rw [Complex.norm_real,Real.norm_of_nonneg (treePartitionMultiplier_range T J hJ x).1]
      exact (treePartitionMultiplier_range T J hJ x).2
    have hgDer:deriv g=fun x=>Complex.ofReal (deriv (treePartitionMultiplier T J) x):=by
      have H:=complex_cast_iterated_deriv (treePartitionMultiplier T J) hgS 1
      simpa only [iteratedDeriv_one] using H
    have hAb':=hAb T J hJ
    rw [iteratedDeriv_one,pow_zero,mul_one] at hAb'
    have hgi:Integrable (deriv g):=by
      rw [hgDer]
      exact Complex.ofRealCLM.integrable_comp hAb'.2.1
    have hg1:(∫x,‖deriv g x‖) ≤ A:=by
      rw [hgDer]
      simpa only [Complex.norm_real,Real.norm_eq_abs] using hAb'.2.2
    have hProdBound:∀x,‖deriv m' x‖ ≤ ‖deriv m x‖+D*‖deriv g x‖:=by
      intro x
      have hmD:= (hm.differentiable (by norm_num) x).hasDerivAt
      have hgD:= (hg.differentiable (by norm_num) x).hasDerivAt
      change ‖deriv (m*g) x‖≤_
      rw [(hmD.mul hgD).deriv]
      calc
        _ ≤ ‖deriv m x*g x‖+‖m x*deriv g x‖:=norm_add_le _ _
        _ ≤ _:=by
          rw [norm_mul,norm_mul]
          exact add_le_add (by simpa using mul_le_mul_of_nonneg_left (hGsup x) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (hSup x) (norm_nonneg _))
    have hIntBound:(∫x in a..b,‖deriv m' x‖) ≤ D*(1+A):=by
      rw [intervalIntegral.integral_of_le hab]
      have hG:Integrable (fun x=>‖deriv m x‖+D*‖deriv g x‖):=
        hDer.norm.add (hgi.norm.const_mul D)
      calc
        _ ≤ ∫x in Ioc a b,‖deriv m x‖+D*‖deriv g x‖:=
          integral_mono_of_nonneg (ae_of_all _ fun x=>norm_nonneg _) hG.integrableOn (ae_of_all _ hProdBound)
        _ ≤ ∫x,‖deriv m x‖+D*‖deriv g x‖:=setIntegral_le_integral hG (ae_of_all _ fun x=>by positivity)
        _=(∫x,‖deriv m x‖)+D*(∫x,‖deriv g x‖):=by rw [integral_add hDer.norm (hgi.norm.const_mul D),integral_const_mul]
        _ ≤ _:=by nlinarith only [hL1,mul_le_mul_of_nonneg_left hg1 hD]
    have hEv:actualPhaseEvolution φ h m' z=∫ξ in a..b,m' ξ*physicalPhaseDensity φ h z ξ:=by
      unfold actualPhaseEvolution
      symm
      apply intervalIntegral.integral_eq_integral_of_support_subset
      intro x hx
      have H:x ∈ Function.support g:=by
        intro H
        exact hx (by simp [m',H])
      exact ⟨(hSupp H).1,(hSupp H).2.le⟩
    change ‖actualPhaseEvolution φ h m' z‖ ≤ _
    rw [hEv]
    have H:=actual_stieltjes_interval φ h hφ hh hLp hB hEn hab z m' hm' hmb
    exact H.trans ((mul_le_mul_of_nonneg_left hIntBound (by positivity [show 0 ≤ actualIntervalSup φ h a b z from ENNReal.toReal_nonneg])).trans_eq (by ring))
  rcases treeIntersectionMultiplier_laminar T hI hP with ⟨ha,hEq⟩|⟨ha,hEq⟩|hEq
  · rw [hEq]
    exact hDo I hI (T.ancestor_refl _)
  · rw [hEq]
    exact hDo P hP ha
  · rw [hEq]
    simp only [Pi.zero_apply,Complex.ofReal_zero,mul_zero,actualPhaseEvolution,zero_mul,integral_zero,norm_zero]
    positivity [show 0 ≤ actualIntervalSup φ h a b z from ENNReal.toReal_nonneg]

end R532.CFJLZSelection
