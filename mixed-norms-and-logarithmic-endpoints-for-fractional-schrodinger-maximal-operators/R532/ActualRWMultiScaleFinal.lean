module
public import R532.ActualRWMultiScaleConfig

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 6500000

/-- The full actual multiscale incidence decomposition on the uniform
reference tree used in RW Theorem 4.1. Recursive two-scale refinement
has true common points, exact physical child chart, local retained
mass, and the product bound for arbitrary parents at every scale. -/
theorem rw_actual_prop67_uniform (L:List ℕ) (J:ℕ){s K:ℝ}
    (hs:0 ≤ s) (hs1:s ≤ 1) (hK:4 ≤ K) (hKJ:(2*J+1:ℝ) ≤ K):
    ∀{A C B:ℝ}{M:ℕ},1 ≤ A → 0 ≤ C → 1 ≤ B → 0 < M→
      ∀D:NiceConfig (rwMultiTotal L) s A C M,
      D.P.card ≤ 2^J → D.U.card ≤ 2^J→
      ∀P₀:Finset GridPoint,D.P⊆P₀ → (∀p∈P₀,inBox (rwMultiTotal L) p)→
      (P₀.card:ℝ) ≤ B*D.P.card→
      (∀j ≤ L.length,rwMultiUniform P₀ (rwMultiSuffix L j))→
      Nonempty (RWMultiResult (K:=K) (B:=B) L D P₀):=by
  induction L with
  |nil=>
    intro A C B M hA hC hB hM D hJp hJu P₀ hSub hBox hMass hUniform
    refine ⟨{
      P := D.P
      pos := D.P_pos
      sub := Finset.Subset.rfl
      mass := hMass
      ratio := fun _ => 1
      ratio_one := ?_
      local_data := ?_
      product := ?_ }⟩
    · simp
    · simp
    · simpa using rwMulti_nice_ratio_ge_one hM D
  |cons m L ih=>
    intro A C B M hA hC hB hM D hJp hJu P₀ hSub hBox hMass hUniform
    have hK1:1 ≤ K:=by linarith
    have hKp:0 < K:=by linarith
    have hB1:1 ≤ 2*B*K^3:=one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hK1)
    have hB2:0 < 2*B*K^5:=by positivity
    have hP₀:P₀.Nonempty:=D.P_pos.mono hSub
    have hUm:rwMultiUniform P₀ m:=by simpa [rwMultiSuffix] using hUniform 1 (by simp)
    obtain ⟨Q,P,hP,hP0,hQimg,hQsub,hQmass,hFiber⟩:=
      rwMulti_dense_reference hB D P₀ hSub hUm hMass
    let D₀:=rwMultiRestrictNice D P hP hP0
    have hJp₀:D₀.P.card ≤ 2^J:=(Finset.card_le_card hP).trans hJp
    obtain ⟨S⟩:=actual_OS29_Prop52 (rwMultiTotal L) m J M hs hs1 hA hC hK hKJ hM D₀ hJp₀ hJu
    let Q₀:=P₀.image (coarseLabel m)
    have hQnice:S.coarse.coarseNice.P⊆Q₀:=by
      change S.coarse.Q⊆Q₀
      have h:=S.coarse.Q_sub
      change S.coarse.Q⊆P.image (coarseLabel m) at h
      rw [hQimg] at h
      exact h.trans hQsub
    have hCQ:(Q₀.card:ℝ) ≤ (2*B*K^3)*S.coarse.coarseNice.P.card:=by
      have H:=S.coarse.Q_mass
      change ((P.image (coarseLabel m)).card:ℝ) ≤ K^3*S.coarse.Q.card at H
      rw [hQimg] at H
      calc
        _ ≤ 2*B*Q.card:=hQmass
        _ ≤ 2*B*(K^3*S.coarse.Q.card):=mul_le_mul_of_nonneg_left H (by positivity)
        _ = _:=by change _=2*B*K^3*S.coarse.Q.card;ring
    have hCU:∀j ≤ L.length,rwMultiUniform Q₀ (rwMultiSuffix L j):=by
      intro j hj
      apply rwMulti_uniform_coarse hP₀ hUm
      rw [←rwMultiSuffix_cons]
      exact hUniform (j+1) (by simp;omega)
    have hCQbox:∀q∈Q₀,inBox (rwMultiTotal L) q:=by
      intro q hq
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
      exact coarseLabel_box_general (rwMultiTotal L) m (hBox p hp)
    have hCQcard:S.coarse.coarseNice.P.card ≤ 2^J:=by
      exact (Finset.card_le_card S.coarse.Q_sub).trans (Finset.card_image_le.trans hJp₀)
    have hCUcard:S.coarse.coarseNice.U.card ≤ 2^J:=by
      have hT:S.coarse.coarseNice.U⊆D.U.image (coarseLabel m):=by
        intro T hT
        obtain ⟨q,hq,hT⟩:=Finset.mem_biUnion.mp hT
        exact S.coarse.V_sub q hq hT
      exact (Finset.card_le_card hT).trans (Finset.card_image_le.trans hJu)
    have hAc:1 ≤ A*K^4:=one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hK1)
    have hCc:0 ≤ C+4:=by linarith
    obtain ⟨R⟩:=ih hAc hCc hB1 S.coarse.Mc_pos S.coarse.coarseNice hCQcard hCUcard Q₀ hQnice hCQbox hCQ hCU
    let F:=S.fineP.filter (fun p=>coarseLabel m p∈R.P)
    have hFS:F⊆S.fineP:=Finset.filter_subset _ _
    have hFSub:F⊆D.P:=hFS.trans (S.fine_sub.trans hP)
    have hFImg:F.image (coarseLabel m)=R.P:=by
      apply rwMulti_lift_points
      rw [S.fine_img]
      exact R.sub
    have hF0:F.Nonempty:=by
      obtain ⟨q,hq⟩:=R.pos
      rw [←hFImg] at hq
      obtain ⟨p,hp,he⟩:=Finset.mem_image.mp hq
      exact ⟨p,hp⟩
    have hFfiber:∀q∈R.P,∀hq:q∈S.coarse.Q,pointFiber m F q=(S.locals q hq).P:=by
      intro q hq hq'
      rw [rwMulti_lift_fiber _ _ _ hq,S.fiber_exact q hq' hq']
    have hFiberLoss:∀q∈R.P,((pointFiber m P₀ q).card:ℝ) ≤ (2*B*K^5)*(pointFiber m F q).card:=by
      intro q hq
      have hq':q∈S.coarse.Q:=R.sub hq
      have hqQ:q∈Q:=by
        rw [←hQimg]
        exact S.coarse.Q_sub hq'
      have h1:=hFiber q hqQ
      have h2:((pointFiber m P q).card:ℝ) ≤ K^5*(S.locals q hq').P.card:=(S.locals q hq').P_mass
      rw [hFfiber q hq hq']
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2*B)).trans_eq (by ring))
    have hFmass:(P₀.card:ℝ) ≤ rwMultiLoss K (m::L).length B*F.card:=by
      have H:(Q₀.card:ℝ) ≤ rwMultiLoss K L.length (2*B*K^3)*(F.image (coarseLabel m)).card:=by
        rw [hFImg]
        exact R.mass
      have hFf:∀q∈F.image (coarseLabel m),((pointFiber m P₀ q).card:ℝ) ≤ (2*B*K^5)*(pointFiber m F q).card:=by
        rw [hFImg]
        exact hFiberLoss
      exact rwMulti_lift_mass (hFSub.trans hSub) hUm hB2
        (lt_of_lt_of_le zero_lt_one (rwMultiLoss_ge_one hK hB1 L.length)) H hFf
    let d:ℝ:=(S.coarse.coarseNice.U.card:ℝ)/S.coarse.Mc
    have hd:1 ≤ d:=rwMulti_nice_ratio_ge_one S.coarse.Mc_pos S.coarse.coarseNice
    have hdp:0 < d:=by linarith
    let rhead:ℝ:=K^7*((D.U.card:ℝ)/M)/d
    have hRatio:∀q∈S.coarse.Q,∀hq:q∈S.coarse.Q,(((S.locals q hq).Local.U.card:ℝ)/(S.locals q hq).Ml) ≤ rhead:=by
      intro q hq hq'
      have H:=S.ratio q hq hq'
      change d*(_ : ℝ) ≤ K^7*((D.U.card:ℝ)/M) at H
      exact (le_div_iff₀ hdp).2 (by rwa [mul_comm])
    have hrhead:1 ≤ rhead:=by
      obtain ⟨q,hq⟩:=S.coarse.Q_pos
      exact (rwMulti_nice_ratio_ge_one (S.locals q hq).Ml_pos (S.locals q hq).Local).trans (hRatio q hq hq)
    let ratio : ℕ → ℝ := fun j => match j with
      | 0 => rhead
      | Nat.succ j => R.ratio j
    refine ⟨{
      P := F
      pos := hF0
      sub := hFSub
      mass := hFmass
      ratio := ratio
      ratio_one := ?_
      local_data := ?_
      product := ?_ }⟩
    · intro j hj
      cases j with
      |zero=>exact hrhead
      |succ j=>exact R.ratio_one j (by simpa using hj)
    · intro j hj q hq
      cases j with
      |zero=>
        rw [rwMultiParent_head,hFImg] at hq
        have hq':q∈S.coarse.Q:=R.sub hq
        let E:=(S.locals q hq').Local
        have he:E.P=rwMultiLocal F (m::L) 0 q:=by
          rw [rwMultiLocal_head,hFfiber q hq hq']
          exact (S.locals q hq').local_points
        refine ⟨?_,(S.locals q hq').Ml,(S.locals q hq').Ml_pos,A*K^7,C+2,?_,?_,E,he,hRatio q hq' hq'⟩
        · rw [rwMultiLocal_head,rwMultiLocal_head,rwMulti_local_count,rwMulti_local_count]
          exact (hFiberLoss q hq).trans (mul_le_mul_of_nonneg_right (rwMultiLoss_head_le hK hB L.length) (by positivity))
        · apply mul_le_mul_of_nonneg_left _ (by linarith)
          apply pow_le_pow_right₀ hK1
          simp
        · simp;linarith
      |succ j=>
        rw [rwMultiParent_tail,hFImg] at hq
        have hj':j < L.length:=by simpa using hj
        obtain ⟨hLoss,M',hM',A',C',hA',hC',E,hE,hR⟩:=R.local_data j hj' q hq
        rw [rwMultiLocal_tail,rwMultiLocal_tail,hFImg]
        refine ⟨hLoss.trans (mul_le_mul_of_nonneg_right (rwMultiLoss_tail_le hK hB L.length) (by positivity)),
          M',hM',A',C',?_,?_,E,hE,hR⟩
        · apply hA'.trans
          simp only [List.length_cons]
          rw [show 7*(L.length+1)=4+7*L.length+3 by omega,pow_add,pow_add]
          have h1:1 ≤ K^3:=one_le_pow₀ hK1
          calc
            _ = A*K^4*K^(7*L.length):=rfl
            _ ≤ (A*K^4*K^(7*L.length))*K^3:=le_mul_of_one_le_right (by positivity) h1
            _ = _:=by ring
        · simp only [List.length_cons,Nat.cast_succ]
          linarith
    · simp only [List.length_cons,Finset.prod_range_succ',ratio]
      rw [mul_comm (∏j∈Finset.range L.length,R.ratio j) rhead]
      have hR:=R.product
      have H: rhead*(∏j∈Finset.range L.length,R.ratio j)≤
          rhead*(K^(7*L.length)*d):=mul_le_mul_of_nonneg_left hR (zero_le_one.trans hrhead)
      exact H.trans_eq (by
        dsimp [rhead]
        rw [show 7*(L.length+1)=7+7*L.length by omega,pow_add]
        field_simp [hdp.ne'] <;> ring)

end
end R532.OS29
