module
public import R604.ActualSmoothTensor
public import R604.ActualGroupNorm

@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter
open scoped ENNReal
noncomputable section

theorem groupRadiusAvg_add_le {n s:ℕ} (v:Fin s→Ambient n) (r:Fin s→ℝ)
    (f g:Ambient n→ℂ) (hf:Measurable f) (hg:Measurable g) (x:Ambient n):
    groupRadiusAvg v r (f+g) x≤groupRadiusAvg v r f x+groupRadiusAvg v r g x:=by
  unfold groupRadiusAvg
  have hF:Measurable (fun t=>ENNReal.ofReal (groupShiftNorm v f x t)):=
    (groupShiftNorm_measurable v hf x).ennreal_ofReal
  have hG:Measurable (fun t=>ENNReal.ofReal (groupShiftNorm v g x t)):=
    (groupShiftNorm_measurable v hg x).ennreal_ofReal
  have hMono:(∫⁻t in groupRadiusBox r,ENNReal.ofReal (groupShiftNorm v (f+g) x t))≤
    ∫⁻t in groupRadiusBox r,ENNReal.ofReal (groupShiftNorm v f x t)+ENNReal.ofReal (groupShiftNorm v g x t):=by
    apply lintegral_mono
    intro t
    change ENNReal.ofReal ‖f (x-∑i:Fin s,t i • v i)+g (x-∑i:Fin s,t i • v i)‖≤ENNReal.ofReal ‖f (x-∑i:Fin s,t i • v i)‖+ENNReal.ofReal ‖g (x-∑i:Fin s,t i • v i)‖
    rw [←ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)
  rw [lintegral_add_left hF] at hMono
  exact (ENNReal.div_le_div hMono le_rfl).trans_eq (by rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,add_mul])

theorem groupMaximal_add_ae {n s:ℕ} {ι:Type*} (E:Finset ι) (v:ι→Fin s→Ambient n)
    (f g:Ambient n→ℂ) (hf:Measurable f) (hg:Measurable g)
    (hf₂:MemLp f 2 volume) (hg₂:MemLp g 2 volume):
    ∀ᵐx:Ambient n∂volume,groupMaximal E v (f+g) x≤groupMaximal E v f x+groupMaximal E v g x:=by
  have hF:∀ᵐx:Ambient n∂volume,∀z∈E,∀r:Fin s→ℝ,(∀i,0<r i)→
    IntegrableOn (groupShiftNorm (v z) f x) (groupRadiusBox r):=
    (ae_ball_iff E.finite_toSet.countable).mpr (fun z _=>groupLocal_integrable (v z) f hf (memLp_two_power_finite hf₂))
  have hG:∀ᵐx:Ambient n∂volume,∀z∈E,∀r:Fin s→ℝ,(∀i,0<r i)→
    IntegrableOn (groupShiftNorm (v z) g x) (groupRadiusBox r):=
    (ae_ball_iff E.finite_toSet.countable).mpr (fun z _=>groupLocal_integrable (v z) g hg (memLp_two_power_finite hg₂))
  have hA:∀ᵐx:Ambient n∂volume,∀z∈E,∀r:Fin s→ℝ,(∀i,0<r i)→
    IntegrableOn (groupShiftNorm (v z) (f+g) x) (groupRadiusBox r):=
    (ae_ball_iff E.finite_toSet.countable).mpr (fun z _=>groupLocal_integrable (v z) (f+g) (hf.add hg) (memLp_two_power_finite (hf₂.add hg₂)))
  filter_upwards [hF,hG,hA] with x hF hG hA
  unfold groupMaximal
  apply iSup_le;intro z
  apply iSup_le;intro hz
  apply iSup_le;intro r
  apply iSup_le;intro hr
  rw [groupAverage_eq_radiusAvg (v z) r hr _ (hf.add hg) x (hA z hz r hr)]
  apply (groupRadiusAvg_add_le (v z) r f g hf hg x).trans
  rw [←groupAverage_eq_radiusAvg (v z) r hr f hf x (hF z hz r hr),←groupAverage_eq_radiusAvg (v z) r hr g hg x (hG z hz r hr)]
  exact add_le_add
    (le_iSup_of_le z (le_iSup_of_le hz (le_iSup_of_le r (le_iSup (fun _ : ∀i,0<r i=>ENNReal.ofReal (groupAverage (v z) r f x)) hr))))
    (le_iSup_of_le z (le_iSup_of_le hz (le_iSup_of_le r (le_iSup (fun _ : ∀i,0<r i=>ENNReal.ofReal (groupAverage (v z) r g x)) hr))))

theorem groupMaximal_Lp_add_ae {n s:ℕ} {ι:Type*} (E:Finset ι) (v:ι→Fin s→Ambient n)
    (f g:AmbientL2 n):
    ∀ᵐx:Ambient n∂volume,groupMaximal E v (f+g:AmbientL2 n) x≤groupMaximal E v f x+groupMaximal E v g x:=by
  have h:=groupMaximal_add_ae E v f g (Lp.stronglyMeasurable f).measurable (Lp.stronglyMeasurable g).measurable (Lp.memLp f) (Lp.memLp g)
  filter_upwards [groupMaximal_ae_eq E v (Lp.coeFn_add f g),h] with x hx h
  rw [hx]
  exact h

end
end R604
