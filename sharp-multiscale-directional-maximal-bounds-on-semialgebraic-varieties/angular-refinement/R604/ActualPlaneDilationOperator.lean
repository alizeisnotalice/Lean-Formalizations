module
public import R604.ActualPlaneGraphBallMajorant
public import R604.ActualPlaneLineWindow
public import R604.ActualIdentityLineGroupCarrier

@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1500000

/-- The exact rational extended-positive line maximum agrees
with the genuine all-real-radius operator on each fixed
finite family, and is jointly measurable in the true
dilation parameter and spatial input. -/
def planeGraphRatMax {n d:ℕ}(E:Finset (PlaneMatrix n))
    (J:PlaneMatrix n→Matrix (Fin n) (Fin d) ℝ)(f:Ambient n→ℂ)
    (z:Ambient d)(x:Ambient n):ℝ≥0∞:=
  ⨆P∈E,planeLineRatMax (actualGraphLinear (J P) z) f x

theorem planeGraphRatMax_joint_measurable {n d:ℕ}(E:Finset (PlaneMatrix n))
    (J:PlaneMatrix n→Matrix (Fin n) (Fin d) ℝ)(f:Ambient n→ℂ)(hf:Measurable f):
    Measurable (fun p:Ambient d×Ambient n=>planeGraphRatMax E J f p.1 p.2):=by
  unfold planeGraphRatMax planeLineRatMax
  apply Measurable.biSup (E:Set (PlaneMatrix n)) E.finite_toSet.countable
  intro P hP
  apply Measurable.iSup
  intro q
  apply Measurable.iSup
  intro hq
  unfold groupRadiusAvg
  apply Measurable.div_const
  have H:Measurable (fun p:(Ambient d×Ambient n)×Ambient 1=>
      ENNReal.ofReal (groupShiftNorm (fun _:Fin 1=>actualGraphLinear (J P) p.1.1) f p.1.2 p.2)):=
    (hf.comp (by fun_prop)).norm.ennreal_ofReal
  exact H.lintegral_prod_right' (ν:=volume.restrict (groupRadiusBox (fun i=>(q i:ℝ))))

theorem planeGraphRatMax_ae_eq {n d:ℕ}(E:Finset (PlaneMatrix n))
    (J:PlaneMatrix n→Matrix (Fin n) (Fin d) ℝ)(f:Ambient n→ℂ)(hf:Measurable f)
    (hFin:(∫⁻x,ENNReal.ofReal (‖f x‖^2)∂volume)≠⊤)(z:Ambient d):
    planeGraphRatMax E J f z=ᵐ[volume]
      groupMaximal E (fun P (_:Fin 1)=>actualGraphLinear (J P) z) f:=by
  have hGood:∀ᵐx:Ambient n∂volume,∀P∈E,∀r:Fin 1→ℝ,(∀i,0<r i)→
      IntegrableOn (groupShiftNorm (fun _:Fin 1=>actualGraphLinear (J P) z) f x) (groupRadiusBox r):=
    (ae_ball_iff E.finite_toSet.countable).mpr (fun P _=>groupLocal_integrable _ f hf hFin)
  filter_upwards [hGood] with x hx
  unfold planeGraphRatMax planeLineRatMax groupMaximal
  congr 1;funext P
  congr 1;funext hp
  rw [←groupRadiusAvg_allRadii_rat]
  congr 1;funext r
  congr 1;funext hr
  exact (groupAverage_eq_radiusAvg _ _ hr _ hf x (hx P hp r hr)).symm

/-- Physical ball dilation at any radius, then the exact radial
line window with factor 4. The average over the fixed unit ball
takes a single joint positive line-maximum over the original
finite graph chart labels. This is equivalent to the polar
radial estimate but uses only ordinary Euclidean changes of scale. -/
theorem actual_plane_graph_family_dilation {n d:ℕ}(E:Finset (PlaneMatrix n))(e:Fin d↪Fin n)
    (J:PlaneMatrix n→Matrix (Fin n) (Fin d) ℝ)
    (hP:∀P∈E,IsPlaneProjection d P)(hJ:∀P∈E,ActualPlaneGraphChart P e (J P))
    (f:Ambient n→ℂ)(hf:Measurable f)(x:Ambient n):
    planeMaximal d E f x≤actualPlaneGraphFactor n d*(2:ℝ≥0∞)^d*4*
      (∫⁻z in ball (0:Ambient d) 1,planeGraphRatMax E J f z x):=by
  unfold planeMaximal
  refine iSup₂_le fun P hp=>iSup₂_le fun R hR=>?_
  let A:=actualGraphLinear (J P)
  let g:Ambient d→ℝ≥0∞:=fun t=>ENNReal.ofReal ‖f (x-A t)‖
  have hg:Measurable g:=((hf.comp (by unfold A;fun_prop)).norm).ennreal_ofReal
  let K:=((ENNReal.ofReal R)^d)⁻¹*(∫⁻t in ball (0:Ambient d) R,g t)
  have hBall:=actual_plane_graph_ball_majorant (hP P hp) (hJ P hp) hR f hf x
  change ENNReal.ofReal (planeAverage d P R f x)≤actualPlaneGraphFactor n d*K at hBall
  apply hBall.trans
  let ν:=volume.restrict planeUnitWindow
  let η:=volume.restrict (ball (0:Ambient d) 1)
  let W:Ambient 1×Ambient d→ℝ≥0∞:=fun p=>g ((p.1 0*R) • p.2)
  have hW:Measurable W:=hg.comp (by fun_prop)
  have hν:ν Set.univ=1:=by rw [Measure.restrict_apply_univ,planeUnitWindow_volume]
  have hD:K≤(2:ℝ≥0∞)^d*∫⁻u:Ambient 1,∫⁻z:Ambient d,W (u,z)∂η∂ν:=by
    calc
      K=(∫⁻u:Ambient 1,K∂ν):=by rw [lintegral_const,hν,mul_one]
      _≤∫⁻u:Ambient 1,(2:ℝ≥0∞)^d*∫⁻z:Ambient d,W (u,z)∂η∂ν:=by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem planeUnitWindow_measurable] with u hu
        exact actual_plane_ball_dilation_compare hR hu.1 hu.2 g hg
      _=_:=lintegral_const_mul'' _ (hW.lintegral_prod_right').aemeasurable
  rw [lintegral_lintegral_swap hW.aemeasurable] at hD
  have hLine:∀z:Ambient d,(∫⁻u:Ambient 1,W (u,z)∂ν)≤4*planeGraphRatMax E J f z x:=by
    intro z
    have HH:=actual_plane_line_window_majorant (A z) hR f hf x
    have hEq:∀u:Ambient 1,W (u,z)=ENNReal.ofReal ‖f (x-(R*u 0) • A z)‖:=by
      intro u
      simp only [W,g,map_smul,mul_comm]
    simp_rw [hEq]
    apply HH.trans
    apply mul_le_mul' le_rfl
    exact le_iSup_of_le P (le_iSup_of_le hp le_rfl)
  have hM:=planeGraphRatMax_joint_measurable E J f hf
  have hInt:(∫⁻z:Ambient d,∫⁻u:Ambient 1,W (u,z)∂ν∂η)≤4*∫⁻z:Ambient d,planeGraphRatMax E J f z x ∂η:=by
    apply (lintegral_mono hLine).trans_eq
    exact lintegral_const_mul'' _ (hM.comp (by fun_prop:Measurable (fun z:Ambient d=>(z,x)))).aemeasurable
  exact (mul_le_mul' le_rfl (hD.trans (mul_le_mul' le_rfl hInt))).trans_eq (by ac_rfl)

end
end R604
