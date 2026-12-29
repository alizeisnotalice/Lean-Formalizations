module
public import R532.ActualAnnularBroadHigh

@[expose] public section
namespace R532
open Set MeasureTheory Filter
open scoped BigOperators NNReal Topology
noncomputable section

theorem annular_broad_largeK (C ζ γ b:ℝ)(hζ:0<ζ)(hγζ:γ<ζ)(hb:0<b):
    ∃K₀≥2,∀K≥K₀,
      2*K^(-b)≤K^(-b/2) ∧
      (2*C+C/(1-(2:ℝ)^(-ζ)))*(2:ℝ)^ζ*K^(-b*(ζ-γ))≤1/2 ∧
      2*C*K^(-93:ℝ)≤1/2:=by
  have hA:Tendsto (fun K:ℝ=>2*K^(-b/2)) atTop (𝓝 0):=by
    have H:0<b/2:=by linarith
    have he: -b/2=-(b/2):=by ring
    simp only [he]
    simpa only [mul_zero] using (tendsto_const_nhds (x:=(2:ℝ))).mul (tendsto_rpow_neg_atTop H)
  have hB:Tendsto (fun K:ℝ=>(2*C+C/(1-(2:ℝ)^(-ζ)))*(2:ℝ)^ζ*K^(-b*(ζ-γ))) atTop (𝓝 0):=by
    have H:0<b*(ζ-γ):=mul_pos hb (sub_pos.mpr hγζ)
    have he: -b*(ζ-γ)=-(b*(ζ-γ)):=by ring
    simp only [he]
    simpa only [mul_zero] using (tendsto_const_nhds (x:=(2*C+C/(1-(2:ℝ)^(-ζ)))*(2:ℝ)^ζ)).mul
      (tendsto_rpow_neg_atTop H)
  have hC:Tendsto (fun K:ℝ=>2*C*K^(-93:ℝ)) atTop (𝓝 0):=by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=(2*C))).mul
      (tendsto_rpow_neg_atTop (show 0<(93:ℝ) by norm_num))
  have hAe:=hA.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
  have hBe:=hB.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  have hCe:=hC.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))
  obtain ⟨K',hK'⟩:=eventually_atTop.mp (hAe.and (hBe.and hCe))
  refine ⟨max 2 K',le_max_left _ _,?_⟩
  intro K hK
  have hK0:0<K:=by linarith [le_trans (le_max_left (2:ℝ) K') hK]
  obtain ⟨h0,h1,h2⟩:=hK' K ((le_max_right _ _).trans hK)
  refine ⟨?_,h1.le,h2.le⟩
  have H:2*K^(-b/2)≤1:=h0.le
  have he:K^(-b)=K^(-b/2)*K^(-b/2):=by rw[←Real.rpow_add hK0];congr 1;ring
  rw[he,←mul_assoc]
  exact (mul_le_mul_of_nonneg_right H (Real.rpow_nonneg hK0.le _)).trans_eq (one_mul _)

end
end R532
