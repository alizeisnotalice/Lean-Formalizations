module
public import R532.ActualABCAsymBSGAsymptotic
@[expose] public section
namespace R532.OS29
open Finset Set Filter
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 1500000

/-- Grid-to-real transfer of the strong, asymmetric integer BSG, with
both true original sets retained rather than a formal proxy. -/
theorem abc_asym_bsg_metric {ζ:ℝ}(hζ:0<ζ)(hζ1:ζ≤1):
    ∃ξ:ℝ,0<ξ∧∃n₀:ℕ,∀n≥n₀,∀A Y:Finset ℝ,A.Nonempty→Y.Nonempty→
      (A.card:ℝ)≤(delta n)^(-2:ℝ)→(Y.card:ℝ)≤(delta n)^(-2:ℝ)→
      Set.InjOn (spFloor (delta n)) (↑A:Set ℝ)→Set.InjOn (spFloor (delta n)) (↑Y:Set ℝ)→
      ∀R:Finset (ℝ×ℝ),R⊆A×ˢY→
      (delta n)^ξ*(A.card:ℝ)*Y.card≤R.card→
      spN (delta n) (R.image (fun p=>p.1+p.2))≤(delta n)^(-ξ)*A.card→
      ∃A'⊆A,∃Y'⊆Y,(delta n)^ζ*(A.card:ℝ)≤A'.card∧
        (delta n)^ζ*(Y.card:ℝ)≤Y'.card∧spN (delta n) (A'+Y')≤(delta n)^(-ζ)*A.card:=by
  obtain ⟨η,hη,N,hBSG⟩:=abc_asym_bsg_eventual (show 0<ζ/2 by positivity) (by linarith:ζ/2≤1)
  let ξ:=η/2
  have hξ:0<ξ:=by dsimp[ξ];positivity
  have H1:=abc_delta_const_small (a:=ξ) (C:=2) (e:=1) hξ zero_lt_one
  have H2:=abc_delta_const_small (a:=ζ/2) (C:=2) (e:=1) (by positivity) zero_lt_one
  obtain ⟨M,hM⟩:=eventually_atTop.mp (H1.and H2)
  refine ⟨ξ,hξ,max N M,?_⟩
  intro n hn A Y hA hY hAc hYc hAi hYi R hR hDense hSmall
  obtain ⟨h1,h2⟩:=hM n (le_trans (le_max_right _ _) hn)
  let δ:=delta n
  have hd:0<δ:=delta_pos n
  have hd1:δ≤1:=delta_le_one n
  let AG:=spGrid δ A
  let YG:=spGrid δ Y
  let RG:=R.image (fun p:ℝ×ℝ=>(spFloor δ p.1,spFloor δ p.2))
  have hAG:AG.card=A.card:=Finset.card_image_of_injOn hAi
  have hYG:YG.card=Y.card:=Finset.card_image_of_injOn hYi
  have hRG:RG.card=R.card:=by
    apply Finset.card_image_of_injOn
    intro p hp q hq he
    obtain ⟨hpA,hpY⟩:=Finset.mem_product.mp (hR hp)
    obtain ⟨hqA,hqY⟩:=Finset.mem_product.mp (hR hq)
    exact Prod.ext (hAi hpA hqA (congrArg Prod.fst he)) (hYi hpY hqY (congrArg Prod.snd he))
  have hRGsub:RG⊆AG×ˢYG:=by
    intro z hz
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨hpA,hpY⟩:=Finset.mem_product.mp (hR hp)
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hpA,Finset.mem_image_of_mem _ hpY⟩
  have hRGsmall:((RG.image (fun p=>p.1+p.2)).card:ℝ)≤2*spN δ (R.image (fun p=>p.1+p.2)):=by
    let S:=spGrid δ (R.image (fun p=>p.1+p.2))
    have hSub:RG.image (fun p=>p.1+p.2)⊆S ∪ (S.image (fun z:ℤ=>z-1)):=by
      intro z hz
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
      have hM:spFloor δ (q.1+q.2)∈S:=Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hq)
      rcases spFloor_add δ q.1 q.2 with he|he
      · exact Finset.mem_union_left _ (he ▸ hM)
      · apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨_,hM,by rw[he];ring⟩
    have H: (RG.image (fun p=>p.1+p.2)).card≤2*S.card:=
      (Finset.card_le_card hSub).trans ((Finset.card_union_le _ _).trans (by have H:=Finset.card_image_le (s:=S) (f:=fun z:ℤ=>z-1);omega))
    change ((RG.image (fun p=>p.1+p.2)).card:ℝ)≤2*(S.card:ℝ)
    exact_mod_cast H
  have hRGL:δ^η*(AG.card:ℝ)*YG.card≤RG.card:=by
    rw [hAG,hYG,hRG]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by dsimp[ξ];linarith)) (by positivity)) (by positivity)).trans hDense
  have hRGU:((RG.image (fun p=>p.1+p.2)).card:ℝ)≤δ^(-η)*AG.card:=by
    have H:2*δ^(-ξ)≤δ^(-η):=by
      rw[show -ξ= -η+ξ by dsimp[ξ];ring,Real.rpow_add hd]
      exact (by nlinarith only[mul_le_mul_of_nonneg_right h1.le (Real.rpow_nonneg hd.le (-η))])
    rw[hAG]
    exact hRGsmall.trans ((mul_le_mul_of_nonneg_left hSmall (by norm_num)).trans (by nlinarith only[mul_le_mul_of_nonneg_right H (show 0≤(A.card:ℝ) by positivity)]))
  obtain ⟨P,hP,Q,hQ,hPl,hQl,hSum⟩:=hBSG n (le_trans (le_max_left _ _) hn) AG YG
    (hA.image _) (hY.image _) (hAG ▸ hAc) (hYG ▸ hYc) RG hRGsub hRGL hRGU
  let A':=A.filter (fun a=>spFloor δ a∈P)
  let Y':=Y.filter (fun y=>spFloor δ y∈Q)
  have hAs:A'⊆A:=Finset.filter_subset _ _
  have hYs:Y'⊆Y:=Finset.filter_subset _ _
  have hAl:spGrid δ A'=P:=spGrid_lift δ A P hP
  have hYl:spGrid δ Y'=Q:=spGrid_lift δ Y Q hQ
  have hAP:A'.card=P.card:=by rw[←hAl];symm;exact Finset.card_image_of_injOn (hAi.mono (fun p hp=>hAs hp))
  have hYQ:Y'.card=Q.card:=by rw[←hYl];symm;exact Finset.card_image_of_injOn (hYi.mono (fun p hp=>hYs hp))
  rw[hAG,←hAP] at hPl
  rw[hYG,←hYQ] at hQl
  refine ⟨A',hAs,Y',hYs,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith : ζ/2≤ζ)) (by positivity)).trans hPl
  · exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith : ζ/2≤ζ)) (by positivity)).trans hQl
  · have hS:=spGrid_add_upper δ A' Y'
    rw[hAl,hYl] at hS
    rw[hAG] at hSum
    have H:2*δ^(-(ζ/2))≤δ^(-ζ):=by
      rw[show -(ζ/2)= -ζ+ζ/2 by ring,Real.rpow_add hd]
      nlinarith only[mul_le_mul_of_nonneg_right h2.le (Real.rpow_nonneg hd.le (-ζ))]
    exact hS.trans ((mul_le_mul_of_nonneg_left hSum (by norm_num)).trans (by nlinarith only[mul_le_mul_of_nonneg_right H (show 0≤(A.card:ℝ) by positivity)]))
end
end R532.OS29
