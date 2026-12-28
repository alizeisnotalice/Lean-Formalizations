module
public import R552.ActualDiskCauchyEquation
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem actual_boundary_eq_of_inner_finite {F G:ℂ→ℂ}(S:Finset ℂ)(hS:∀t∈S,‖t‖<1)
    (hF:∀z:ℂ,‖z‖=1→ContinuousAt F z)(hG:∀z:ℂ,‖z‖=1→ContinuousAt G z)
    (hEq:∀w:ℂ,‖w‖<1→w∉S→F w=G w):
    ∀z:ℂ,‖z‖=1→F z=G z:=by
  intro z hz
  have hc:Continuous (fun s:ℝ=>(s:ℂ)*z):=Complex.continuous_ofReal.mul continuous_const
  have hT:Tendsto (fun s:ℝ=>(s:ℂ)*z) (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 z):=by
    simpa using hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds:𝓝[Ioo (0:ℝ) 1] 1≤𝓝 1)
  have hZ:z∉(↑S:Set ℂ):=fun h=>by have H:=hS z h;linarith
  have hN:NeBot (𝓝[Ioo (0:ℝ) 1] 1):=by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw[closure_Ioo (by norm_num:(0:ℝ)≠1)]
    exact ⟨zero_le_one,le_rfl⟩
  letI:=hN
  have he:(fun s:ℝ=>F ((s:ℂ)*z))=ᶠ[𝓝[Ioo (0:ℝ) 1] 1] (fun s:ℝ=>G ((s:ℂ)*z)):=by
    have hE:∀ᶠ s : ℝ in 𝓝[Ioo (0:ℝ) 1] 1,(s:ℂ)*z∉S:=hT.eventually ((S.finite_toSet.isClosed.isOpen_compl).mem_nhds hZ)
    filter_upwards[self_mem_nhdsWithin,hE] with s hs hh
    apply hEq _ _ hh
    rw[norm_mul,hz,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs.1]
    exact hs.2
  exact tendsto_nhds_unique (((hF z hz).tendsto.comp hT).congr' he) ((hG z hz).tendsto.comp hT)

theorem diskH_continuousAt_boundary {t z:ℂ}(ht:‖t‖<1)(hz:‖z‖=1):ContinuousAt (diskH t) z:=by
  unfold diskH
  exact (continuous_const.mul continuous_id).continuousAt.div (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt
    (diskH_den_ne ht hz)

theorem diskHReverse_continuousAt_boundary {t z:ℂ}(ht:‖t‖<1)(hz:‖z‖=1):ContinuousAt (diskHReverse t) z:=by
  unfold diskHReverse
  exact continuous_const.continuousAt.div ((continuous_id.sub continuous_const).continuousAt) (sub_ne_zero.mpr (fun h=>by rw[h] at hz;linarith))

theorem diskK_continuousAt_boundary {α:Multiset ℂ}{p r:ℝ}(hα:∀t∈α,‖t‖<1)(hr0:0<r)(hr1:r<1){z:ℂ}(hz:‖z‖=1):
    ContinuousAt (diskK α p r) z:=by
  have hS:ContinuousAt (fun w:ℂ=>(α.map fun t=>diskH t w).sum) z:=by
    induction α using Multiset.induction_on with
    | empty=>simpa using (continuous_const.continuousAt:ContinuousAt (fun _:ℂ=>(0:ℂ)) z)
    | cons t α ih=>simp only[Multiset.map_cons,Multiset.sum_cons];exact (diskH_continuousAt_boundary (hα t (Multiset.mem_cons_self _ _)) hz).add (ih (fun u hu=>hα u (Multiset.mem_cons_of_mem hu)))
  have hr:‖(r:ℂ)‖<1:=by simpa[Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0] using hr1
  rw[show diskK α p r=(fun w:ℂ=> -((p/2:ℝ):ℂ)*(α.map fun t=>diskH t w).sum+((1+(α.card:ℝ)*p/2:ℝ):ℂ)*diskH (r:ℂ) w) by funext w;exact diskK_factor_formula α p r w]
  exact (hS.const_mul _).add ((diskH_continuousAt_boundary hr hz).const_mul _)

theorem diskKReverse_continuousAt_boundary {α:Multiset ℂ}{p r:ℝ}(hα:∀t∈α,‖t‖<1)(hr0:0<r)(hr1:r<1){z:ℂ}(hz:‖z‖=1):
    ContinuousAt (diskKReverse α p r) z:=by
  have hS:ContinuousAt (fun w:ℂ=>(α.map fun t=>diskHReverse t w).sum) z:=by
    induction α using Multiset.induction_on with
    | empty=>simpa using (continuous_const.continuousAt:ContinuousAt (fun _:ℂ=>(0:ℂ)) z)
    | cons t α ih=>simp only[Multiset.map_cons,Multiset.sum_cons];exact (diskHReverse_continuousAt_boundary (hα t (Multiset.mem_cons_self _ _)) hz).add (ih (fun u hu=>hα u (Multiset.mem_cons_of_mem hu)))
  have hr:‖(r:ℂ)‖<1:=by simpa[Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0] using hr1
  unfold diskKReverse
  exact (hS.const_mul _).add ((diskHReverse_continuousAt_boundary hr hz).const_mul _)

theorem diskH_poisson_boundary {t z:ℂ}(ht:‖t‖<1)(hz:‖z‖=1):
    1+diskH t z+diskHReverse t z=(poissonKernel 0 t z:ℂ):=by
  have hR:herglotzRieszKernel 0 t z=1+2*diskHReverse t z:=by
    simp only[herglotzRieszKernel_def,sub_zero,diskHReverse]
    have hne:z-t≠0:=by intro h;rw[sub_eq_zero.mp h] at hz;linarith
    field_simp[hne]
    ring
  have hH:=diskHReverse_boundary ht hz
  rw[poissonKernel_eq_re_herglotzRieszKernel]
  change 1+diskH t z+diskHReverse t z=((herglotzRieszKernel 0 t z).re:ℂ)
  rw[hR,hH]
  apply Complex.ext <;> simp[Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im] <;> ring

theorem actual_disk_RM_boundary {α:Multiset ℂ}{p r I:ℝ}{M:ℂ→ℂ}(hI:0<I)
    (hα:∀t∈α,‖t‖<1)(hr0:0<r)(hr1:r<1)
    (hMass:(∫x:CirclePoint,(diskBoundaryDensity α p r I (circleCoord x):ℂ)∂circleProbability)=1)
    (hM:AnalyticOnNhd ℂ M (Metric.closedBall 0 1))
    (hEq:∀w:ℂ,‖w‖<1→M w=weightedCauchy (fun x=>diskBoundaryDensity α p r I (circleCoord x)) w)
    (hMt:∀t∈α,M t=1){δ:ℝ}(hδ:M (r:ℂ)-1=(δ:ℂ)):
    ∀z:ℂ,‖z‖=1→z*deriv M z=diskK α p r z*M z-conj (diskK α p r z)*(M z-1)+
      ((1+(α.card:ℝ)*p/2:ℝ):ℂ)*(δ:ℂ)*(poissonKernel 0 (r:ℂ) z:ℂ):=by
  classical
  let m(x:CirclePoint):ℝ:=diskBoundaryDensity α p r I (circleCoord x)
  let b:ℝ:=1+(α.card:ℝ)*p/2
  let S:=insert (r:ℂ) α.toFinset
  let F(z:ℂ):ℂ:=z*deriv M z
  let G(z:ℂ):ℂ:=diskK α p r z*M z-diskKReverse α p r z*(M z-1)+
    (b:ℂ)*(δ:ℂ)*(1+diskH (r:ℂ) z+diskHReverse (r:ℂ) z)
  have hr:‖(r:ℂ)‖<1:=by simpa[Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0] using hr1
  have hS(t:ℂ)(ht:t∈S):‖t‖<1:=by
    rcases Finset.mem_insert.mp ht with h|h
    · rw[h];exact hr
    · exact hα t (Multiset.mem_toFinset.mp h)
  have hm:Continuous m:=(diskBoundaryDensity_continuousOn α p r I hα hr0 hr1).comp_continuous
    (continuous_induced_dom.comp AddCircle.continuous_toCircle)
    (fun x=>by rw[Metric.mem_closedBall,dist_zero_right,Circle.norm_coe])
  have hf(z:ℂ)(hz:‖z‖=1):ContinuousAt F z:=by
    have hZ:z∈Metric.closedBall (0:ℂ) 1:=by rw[Metric.mem_closedBall,dist_zero_right,hz]
    exact continuous_id.continuousAt.mul (hM z hZ).deriv.continuousAt
  have hg(z:ℂ)(hz:‖z‖=1):ContinuousAt G z:=by
    have hZ:z∈Metric.closedBall (0:ℂ) 1:=by rw[Metric.mem_closedBall,dist_zero_right,hz]
    have hC:=(hM z hZ).continuousAt
    exact (((diskK_continuousAt_boundary hα hr0 hr1 hz).mul hC).sub
      ((diskKReverse_continuousAt_boundary hα hr0 hr1 hz).mul (hC.sub continuous_const.continuousAt))).add
      (((continuous_const.continuousAt.add (diskH_continuousAt_boundary hr hz)).add (diskHReverse_continuousAt_boundary hr hz)).const_mul _)
  have hE(w:ℂ)(hw:‖w‖<1)(hW:w∉S):F w=G w:=by
    have hwt(t:ℂ)(ht:t∈α):w≠t:=fun he=>hW (he.symm ▸ Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr ht))
    have hwr:w≠(r:ℂ):=fun he=>hW (he.symm ▸ Finset.mem_insert_self _ _)
    have hN:w∈Metric.ball (0:ℂ) 1:=by simpa[Metric.mem_ball,dist_zero_right] using hw
    have hDev:M=ᶠ[𝓝 w]weightedCauchy m:=by
      filter_upwards[Metric.isOpen_ball.mem_nhds hN] with u hu
      exact hEq u (by simpa[Metric.mem_ball,dist_zero_right] using hu)
    have H:=actual_disk_RM_projection (p:=p) hI hα hr0 hr1 hw
    have hi:Integrable (fun x:CirclePoint=>(m x:ℂ)*diskK α p r (circleCoord x)*diskKernel w (circleCoord x)) circleProbability:=
      (((Complex.continuous_ofReal.comp hm).mul ((diskK_continuousOn hα hr0 hr1).comp_continuous
        (continuous_induced_dom.comp AddCircle.continuous_toCircle) (fun x=>mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _)))).mul (diskKernel_continuous_circle hw)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hj:Integrable (fun x:CirclePoint=>(m x:ℂ)*conj (diskK α p r (circleCoord x))*diskKernel w (circleCoord x)) circleProbability:=
      (((Complex.continuous_ofReal.comp hm).mul (Complex.continuous_conj.comp ((diskK_continuousOn hα hr0 hr1).comp_continuous
        (continuous_induced_dom.comp AddCircle.continuous_toCircle) (fun x=>mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _))))).mul (diskKernel_continuous_circle hw)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change w*deriv (weightedCauchy m) w=∫x:CirclePoint,(m x:ℂ)*(diskK α p r (circleCoord x)-conj (diskK α p r (circleCoord x)))*diskKernel w (circleCoord x)∂circleProbability at H
    simp_rw[mul_sub,sub_mul] at H
    rw[integral_sub hi hj,actual_disk_k_projection hm hα hr0 hr1 hMass hEq hMt hw hδ,
      actual_disk_conj_k_projection hm hα hr0 hr1 hEq hMt hw hwt hwr hδ] at H
    change w*deriv M w=G w
    rw[hDev.deriv_eq,H]
    dsimp[G,b]
    ring
  intro z hz
  have H:=actual_boundary_eq_of_inner_finite S hS hf hg hE z hz
  change z*deriv M z=G z at H
  simpa only[G,b,diskKReverse_boundary hα hr0 hr1 hz,diskH_poisson_boundary hr hz,mul_assoc] using H
end R552
