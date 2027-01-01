module
public import R587.ActualBallExponentExtension
@[expose] public section
noncomputable section
namespace R587
open Set
set_option maxHeartbeats 1000000

theorem ordinaryBounds_two (r N:ℕ):1∈ballOrdinaryBounds r N 2:=by
  refine ⟨by norm_num,?_⟩
  intro A hA
  simpa only [one_mul] using actualBallProjection_two_contract r N A

theorem ordinaryBounds_two_lower (r N:ℕ)(C:ℝ)(hC:C∈ballOrdinaryBounds r N 2):1≤C:=by
  have H:=hC.2 1 (one_mem (groupVN (RankFree r)))
  rwa [actualBallProjection_one_norm,groupTracialLp_one_two,mul_one] at H

theorem amplifiedBounds_two (r N:ℕ):1∈ballAmplifiedBounds r N 2:=by
  refine ⟨by norm_num,?_⟩
  intro k hk A hA
  simpa only [one_mul] using actualAmplifiedBallProjection_two_contract r N k A

theorem amplifiedBounds_two_lower (r N:ℕ)(C:ℝ)(hC:C∈ballAmplifiedBounds r N 2):1≤C:=by
  have h1:∀i j:Fin 1,(1:Matrix (Fin 1) (Fin 1) (GroupOp (RankFree r))) i j∈groupVN (RankFree r):=by
    intro i j
    rw [show i=j from Subsingleton.elim _ _,Matrix.one_apply_eq]
    exact one_mem _
  have H:=hC.2 1 (by norm_num) 1 h1
  rwa [actualAmplifiedBallProjection_identity_two r N 1 (by norm_num),ampTracialLp_identity_two (by norm_num),mul_one] at H

theorem actual_ball_ordinary_all_p (p:ℝ)(hp:1<p):
    ∃ c:ℝ,0<c∧∃ N₀:ℕ,∀r≥2,∀N≥N₀,c*(N:ℝ)^(|1/p-1/2|/8)≤ballOrdinaryNorm r N p:=by
  let S:=fun N p=>ballOrdinaryBounds 2 N p
  have hLow:∀p:ℝ,2<p→p≤4→∃ c:ℝ,0<c∧∃N₀,∀N≥N₀,∀C∈S N p,c*(N:ℝ)^((1/2-1/p)/8)≤C:=by
    intro p hp hp4
    obtain ⟨c,hc,N₀,H⟩:=PaperGenerator.actual_corner_ordinary_proposition9_1 hp hp4
    refine ⟨c,hc,N₀,?_⟩
    intro N hN C hC
    exact (H N hN).trans (csInf_le ⟨0,fun x hx=>hx.1⟩ hC)
  have hI:∀N p t C,4<p→t∈Ioo (0:ℝ) 1→(1-t)/2+t/p=1/4→C∈S N p→C^t∈S N 4:=by
    intro N p t C hp ht hpt hC
    simpa only [Real.one_rpow,one_mul] using ordinaryBounds_interpolation (by norm_num:1<(2:ℝ)) (by linarith:1<p)
      (by norm_num:1<(4:ℝ)) ht hpt (ordinaryBounds_two 2 N) hC
  obtain ⟨c,hc,N₀,H⟩:=ballBounds_extend_all S (by norm_num:0<(8:ℝ))
      (fun N p C hC=>hC.1) (ordinaryBounds_two 2) (ordinaryBounds_two_lower 2) hLow hI
      (fun N p q C hp hq hpq hC=>ordinaryBounds_dual hp hq hpq hC) p hp
  refine ⟨c,hc,N₀,?_⟩
  intro r hr N hN
  unfold ballOrdinaryNorm
  apply le_csInf ⟨_,actual_ballOrdinaryBounds_nonempty r N hp⟩
  intro C hC
  exact H N hN C (ordinaryBounds_rank_transfer hr (by linarith:0<p) hC)

theorem actual_ball_amplified_all_p (p:ℝ)(hp:1<p):
    ∃ c:ℝ,0<c∧∃ N₀:ℕ,∀r≥2,∀N≥N₀,c*(N:ℝ)^(|1/p-1/2|/3)≤ballAmplifiedNorm r N p:=by
  let S:=fun N p=>ballAmplifiedBounds 2 N p
  have hLow:∀p:ℝ,2<p→p≤4→∃ c:ℝ,0<c∧∃N₀,∀N≥N₀,∀C∈S N p,c*(N:ℝ)^((1/2-1/p)/3)≤C:=by
    intro p hp hp4
    obtain ⟨c,hc,H⟩:=actual_circle_CB_all_N_lower hp hp4
    exact ⟨c,hc,1600000,H⟩
  have hI:∀N p t C,4<p→t∈Ioo (0:ℝ) 1→(1-t)/2+t/p=1/4→C∈S N p→C^t∈S N 4:=by
    intro N p t C hp ht hpt hC
    simpa only [Real.one_rpow,one_mul] using amplifiedBounds_interpolation (by norm_num:1<(2:ℝ)) (by linarith:1<p)
      (by norm_num:1<(4:ℝ)) ht hpt (amplifiedBounds_two 2 N) hC
  obtain ⟨c,hc,N₀,H⟩:=ballBounds_extend_all S (by norm_num:0<(3:ℝ))
      (fun N p C hC=>hC.1) (amplifiedBounds_two 2) (amplifiedBounds_two_lower 2) hLow hI
      (fun N p q C hp hq hpq hC=>amplifiedBounds_dual hp hq hpq hC) p hp
  refine ⟨c,hc,N₀,?_⟩
  intro r hr N hN
  unfold ballAmplifiedNorm
  apply le_csInf ⟨_,actual_ballAmplifiedBounds_nonempty r N hp⟩
  intro C hC
  exact H N hN C (amplifiedBounds_rank_transfer hr (by linarith:0<p) hC)

/-- Both exact lower growth exponents at every rank and every sufficiently
large radius, with common constants independent of rank. -/
theorem actual_main_ball_lower (p:ℝ)(hp:1<p):
    ∃ c C:ℝ,0<c∧0<C∧∀r≥2,∀N:ℕ,C≤N→
      c*(N:ℝ)^(|1/p-1/2|/8)≤ballOrdinaryNorm r N p ∧
      c*(N:ℝ)^(|1/p-1/2|/3)≤ballAmplifiedNorm r N p:=by
  obtain ⟨a,ha,Na,Ha⟩:=actual_ball_ordinary_all_p p hp
  obtain ⟨b,hb,Nb,Hb⟩:=actual_ball_amplified_all_p p hp
  let C:ℝ:=max (Na:ℝ) (Nb:ℝ)+1
  refine ⟨min a b,C,lt_min ha hb,by unfold C;positivity,?_⟩
  intro r hr N hN
  have hNa':(Na:ℝ)≤N:=by unfold C at hN;linarith [le_max_left (Na:ℝ) (Nb:ℝ)]
  have hNb':(Nb:ℝ)≤N:=by unfold C at hN;linarith [le_max_right (Na:ℝ) (Nb:ℝ)]
  constructor
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (Ha r hr N (by exact_mod_cast hNa'))
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (Hb r hr N (by exact_mod_cast hNb'))

end R587
