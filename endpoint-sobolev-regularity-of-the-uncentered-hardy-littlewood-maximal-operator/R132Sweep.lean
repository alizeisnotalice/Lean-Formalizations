module

public import Mathlib
public import R17.GeneralSingleScaleAllRadii

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Real Filter Finset R17
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
namespace PTZ.R132
set_option maxHeartbeats 4300000

/- The sweep and line arguments below adapt R17.GeneralUniformDrop and
R17.GeneralSingleScale. Keeping the test function explicit separates the
geometry of the sweep from the measure used to bound its integral. -/

/-- A moving average produces a nonnegative kernel supported on the six-ball.
Both its supremum and its one-half Hölder seminorm are linear in B. -/
lemma sweep_drop {d : ℕ} [Nonempty (Fin d)] (hd : 2 ≤ d) {ρ δ ε : ℝ}
    (hρ : 0 < ρ) (he : 0 < ε) (he1 : ε ≤ 1) (hbudget : ε*(2+ρ) ≤ 1/(32*(d:ℝ))) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {B : ℝ}, 0 ≤ B → ∀ {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
      (F:I→GeneralPair d B ρ δ) (g:X d→ℝ) (hg:ContDiff ℝ 1 g) (hgS:HasCompactSupport g)
      (J:Set ℝ) (hJ:IsCompact J) (hJn:J.Nonempty) (hJsub:J⊆Set.Icc 1 2)
      (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d)
      (x w:X d) (hw:‖w‖=1) (hwclose:‖w-e i0‖≤1/(16*(d:ℝ)))
      (t:ℝ) (ht:0≤t) (ht1:t≤1)
      (M : ℝ) (_ : ∀ (j : ConeIndex d) (T : X d → ℝ), Measurable T →
        (∀ y, 0 ≤ T y) → (∀ y, |T y| ≤ B*2) →
        (∀ y z, |T y - T z| ≤ B*L*Real.sqrt (dist y z)) →
        Function.support T ⊆ closedBall x 6 →
        -M ≤ ∫ y, fderiv ℝ g y (coneVec e i0 j) * T y),
      generalFiniteBand F g J x - generalFiniteBand F g J (x + t • w)
        ≤ (Fintype.card (ConeIndex d):ℝ) * M := by
  let Cp:ℝ:=bumpNormConstant d ρ
  have hCp : 0≤Cp:=inv_nonneg.mpr (rawBump_integral_pos (d:=d) hρ).le
  let Kp:ℝ≥0:=⟨Cp,hCp⟩
  let Kb:ℝ≥0:=⟨Cp*ρ,mul_nonneg hCp hρ.le⟩
  let eN:ℝ≥0:=⟨ε,he.le⟩
  let K:ℝ≥0:=Kb*eN+2*Kp
  let C0:ℝ:=max ((volume (closedBall (0:X d) (ρ+1))).toReal*(K:ℝ)) 4
  let L := C0 * (1 + ε⁻¹)
  have hC0 : 0 ≤ C0 := (show (0:ℝ) ≤ 4 by norm_num).trans (le_max_right _ _)
  refine ⟨L,mul_nonneg hC0 (by positivity),?_⟩
  intro B hB I _ _ _ F g hg hgS J hJ hJn hJsub e i0 x w hw hwclose t ht ht1 M hLower
  obtain ⟨idx,par,hpar,hm⟩:=generalFiniteBand_exists_maximizer F hρ.le hg.continuous hJ hJn x
  let r:=par.1
  let b:=par.2
  let b0:=b-(F idx).L.anchor
  let c:=x-r • b
  have hr1:1≤r:=(hJsub hpar.1).1
  have hr2:r≤2:=(hJsub hpar.1).2
  have hr:0<r:=one_pos.trans_le hr1
  have hb:‖b‖≤1:=by simpa using (F idx).L.bounded_body hpar.2
  have ha':‖(F idx).L.anchor‖≤1:=by
    have hmem:(F idx).L.anchor∈(F idx).L.body:=(F idx).L.inner_ball (by simpa using hρ.le)
    simpa using (F idx).L.bounded_body hmem
  have hb0:‖b0‖≤2:=(norm_sub_le _ _).trans (by linarith)
  have hle:t*ε≤r:=((mul_le_mul ht1 he1 he.le zero_le_one).trans_eq (by norm_num)).trans hr1
  let co:ConeIndex d→X d→ℝ:=fun j z=>coneCoeff e i0 (velocity w b0 ε z) j
  let f:ConeIndex d→X d→ℝ:=fun j=>weightedBump ρ 2 (co j)
  have hClip (j:ConeIndex d):LipschitzWith eN (co j):=by
    have H:=(coneCoeff_lipschitz e i0 j).comp (velocity_lipschitz w b0 eN)
    have heN : (eN:ℝ)=ε := rfl
    simpa only [co,heN,Function.comp_def,one_mul] using H
  have hCOb (j:ConeIndex d) (z:X d) (hz:z∈ball (0:X d) ρ):0≤co j z ∧ co j z≤(2:ℝ≥0) := by
    have hzn:‖z‖≤ρ:=(show ‖z‖<ρ by simpa using hz).le
    exact coneCoeff_bound e i0 hd (velocity_cone_close e i0 hwclose hb0
      hzn he.le hbudget hd) j
  have hp (j:ConeIndex d):=
    weightedBump_properties hρ (2:ℝ≥0) (hClip j) (hCOb j)
  let u:=coneVec e i0
  have hrep:∀z∈ball (0:X d) ρ,velocity w b0 ε z=∑ j,co j z • u j:=fun z _=>
    (coneFamily_decomposition e i0 hd (velocity w b0 ε z)).symm
  have hS (j:ConeIndex d):HasCompactSupport (f j):=(hp j).2.1
  have hfs (j:ConeIndex d):Function.support (f j)⊆ball (0:X d) ρ:=(hp j).2.2.1
  have hts (j:ConeIndex d):tsupport (f j)⊆closedBall (0:X d) ρ:=
    closure_minimal ((hfs j).trans ball_subset_closedBall) isClosed_closedBall
  have hfn (j:ConeIndex d):∀z,0≤f j z:=(hp j).2.2.2.1
  have hfi (j:ConeIndex d):Integrable (f j) volume:=(hp j).2.2.2.2.1
  have hfmass (j:ConeIndex d):(∫z,f j z ∂volume)≤2:=(hp j).2.2.2.2.2.1
  have hfl (j:ConeIndex d):LipschitzWith K (f j):=(hp j).2.2.2.2.2.2
  have hfm (j:ConeIndex d):Measurable (f j):=(hfl j).continuous.measurable
  have hCT (j:ConeIndex d):translationConstant (f j) K ρ≤C0:=by
    unfold translationConstant C0
    apply max_le (le_max_left _ _)
    have hEq : (∫z,|f j z| ∂volume)=∫z,f j z ∂volume :=
      integral_congr_ae (Eventually.of_forall fun z=>abs_of_nonneg (hfn j z))
    rw [hEq]
    exact (show 2*(∫ z,f j z ∂volume)≤4 by linarith [hfmass j]).trans (le_max_right _ _)
  let T:ConeIndex d→X d→ℝ:=fun j=>generalMovingTerm (F idx).κ (f j) c w b0 r ε t
  have hTprops (j:ConeIndex d) :=
    generalMovingTerm_uniform (F idx).κ (hfl j) (hS j) ρ (hts j) c w b0 hr1 he ht ht1
      (hfn j) (by norm_num :0≤(2:ℝ)) (hfmass j)
  have hTn (j:ConeIndex d):∀y,0≤T j y:=fun y=>((hTprops j).1 y).1
  have hTb (j:ConeIndex d):∀y,|T j y|≤B*2:=fun y=>by
    rw [abs_of_nonneg (hTn j y)]
    exact ((hTprops j).1 y).2
  have hTh (j:ConeIndex d):∀y y',|T j y-T j y'|≤B*L*Real.sqrt (dist y y'):=by
    intro y y'
    refine ((hTprops j).2 y y').trans ?_
    rw [show B * L = B * C0 * (1 + ε⁻¹) by unfold L; ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCT j) hB) (by positivity))
      (Real.sqrt_nonneg _)
  have hTs (j:ConeIndex d):Function.support (T j)⊆closedBall x 6:=by
    have H:=generalMovingTerm_support (F idx).κ c w b0 hρ.le hr ht he.le
      ((hfs j).trans ball_subset_closedBall)
    intro y hy
    have h1 := H hy
    have hdist:dist y c≤r+t*(‖w‖+ε*(‖b0‖+ρ)):=h1
    have hc:dist c x≤2:=by
      rw [dist_eq_norm,show c-x=-(r • b) by dsimp [c];abel,norm_neg,norm_smul,Real.norm_of_nonneg hr.le]
      exact (mul_le_mul hr2 hb (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    have hbudget':ε*(‖b0‖+ρ)≤1:=by
      have hh := (mul_le_mul_of_nonneg_left (add_le_add_left hb0 ρ) he.le).trans hbudget
      have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
      have hh' : 1/(32*(d:ℝ))≤1:=by apply (div_le_iff₀ (by positivity)).mpr;linarith
      exact hh.trans hh'
    have hvel:‖w‖+ε*(‖b0‖+ρ)≤2:=by rw [hw];linarith
    have hmul := mul_le_mul ht1 hvel
      (add_nonneg (norm_nonneg _) (mul_nonneg he.le (add_nonneg (norm_nonneg _) hρ.le)))
      (by norm_num :0≤(1:ℝ))
    change dist y x≤6
    linarith [dist_triangle y c x]
  have hpair (j:ConeIndex d) : -M ≤ ∫ y,fderiv ℝ g y (u j)*T j y ∂volume :=
    hLower j (T j)
      (sweptKernel_measurable (hfm j) ((scaledDensity_measurable (F idx).κ r).comp
        (by fun_prop : Measurable (fun y:X d=>y-c))) ε (-w-ε • b0) t)
      (hTn j) (hTb j) (hTh j) (hTs j)
  have hSum := sum_le_sum (s := (univ : Finset (ConeIndex d))) (fun j _ => hpair j)
  simp only [sum_const,card_univ,nsmul_eq_mul] at hSum
  have hm' : generalFiniteBand F g J x=kernelAvg (F idx).κ g c r:=hm
  have hMove:=general_band_move_swept_decomposition F idx hg hgS hJ hr1 hpar.1 ht he.le hle hpar.2 hρ
    (w:=w) hm' u co f hrep hfi hfm (fun j z=>(hp j).1 z)
  linarith

/-- On a unit ball the reverse-cone energy is controlled by a single common
lower bound for the swept tests of the directional derivatives. -/
lemma sweep_energy {n : ℕ} (hd : 2 ≤ n+1) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ {B : ℝ}, 0 ≤ B →
      ∀ {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
      (F:I→GeneralPair (n+1) B ρ δ) (g:X (n+1)→ℝ) (_:ContDiff ℝ 1 g) (_:HasCompactSupport g)
      {K:ℝ≥0} (_:LipschitzWith K g)
      (J:Set ℝ) (_:IsCompact J) (_:J.Nonempty) (_:J⊆Set.Icc 1 2)
      (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1))) (i0:Fin (n+1))
      (a:X (n+1))
      (M : ℝ) (_ : 0 ≤ M)
      (_ : ∀ (j : ConeIndex (n+1)) (T : X (n+1) → ℝ), Measurable T →
        (∀ y, 0 ≤ T y) → (∀ y, |T y| ≤ B*2) →
        (∀ y z, |T y - T z| ≤ B*L*Real.sqrt (dist y z)) →
        Function.support T ⊆ closedBall a (1+6) →
        -M ≤ ∫ y, fderiv ℝ g y (coneVec e i0 j) * T y),
      (∫ x in reverseConeSet (generalFiniteBand F g J) a (e i0) 1 (generalEta (n+1)),
        ‖gradient (generalFiniteBand F g J) x‖ ∂volume) ≤ C*M := by
  let R : ℝ := 1
  have hR : 0 ≤ R := zero_le_one
  let d:=n+1
  let η:=generalEta d
  have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
  have hη:0<η:=by dsimp [η,generalEta,d];positivity
  let ε:=min 1 (1/(32*(d:ℝ)*(2+ρ)))
  have he:0<ε:=lt_min one_pos (by positivity)
  have he1:ε≤1:=min_le_left _ _
  have hbud:ε*(2+ρ)≤1/(32*(d:ℝ)):=by
    have H:=mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (1/(32*(d:ℝ)*(2+ρ))))
      (add_nonneg (by norm_num : (0:ℝ)≤2) hρ.le)
    refine H.trans_eq ?_
    have h1:0<32*(d:ℝ)*(2+ρ):=by positivity
    field_simp [show (d:ℝ)≠0 by linarith,show 2+ρ≠0 by linarith] <;> ring
  obtain ⟨L,hL0,hDrop⟩ := sweep_drop (d := d) (δ := δ) hd hρ he he1 hbud
  obtain ⟨Cl,hCl,hLine⟩ := generic_reverse_direction_energy (n := n) hη hR hδ
  let Cd : ℝ := Fintype.card (ConeIndex d)
  have hCd : 0 ≤ Cd := Nat.cast_nonneg _
  let C : ℝ := (Fintype.card (ConeIndex d):ℝ)*(Cl*Cd)
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCl hCd)
  refine ⟨L,C,hL0,hC,?_⟩
  intro B hB I _ _ _ F g hg hgS K hLip J hJ hJn hJsub e i0 a M hM hLower
  let G := generalFiniteBand F g J
  let W := testConeDirection e i0
  have hWdrop (j:ConeIndex d):∀x∈closedBall a R,∀t:ℝ,0≤t→t≤1→
      x+t • W j∈closedBall a R→G x-G (x+t • W j)≤Cd*M := by
    intro x hx t ht ht1 _
    have hsub:closedBall x (6)⊆closedBall a (R+6):=by
      intro y hy
      have h1:dist y x≤6:=hy
      have h2:dist x a≤R:=hx
      exact (dist_triangle y x a).trans (by linarith)
    exact hDrop hB F g hg hgS J hJ hJn hJsub e i0 x (W j)
      (testConeDirection_properties e i0 hd j).1
      (testConeDirection_properties e i0 hd j).2 t ht ht1 M
      (fun k T hm hn hb hc hs => hLower k T hm hn hb hc (hs.trans hsub))
  have hL (j:ConeIndex d):
      (∫ x in bandReverseSet G a (W j) R η,‖gradient G x‖ ∂volume)≤Cl*(Cd*M) := by
    obtain ⟨b,hb⟩:=orthonormalBasis_first i0 (W j) (testConeDirection_properties e i0 hd j).1
    have hG:=generalFiniteBand_lipschitz F hρ.le hLip hJ hJn
    have H := hLine G hG a b i0 (Cd*M) (mul_nonneg hCd hM)
      (by rw [hb];exact hWdrop j)
    have hback:∀x,gradient G x≠0→@inner ℝ _ _ (gradient G x) (b i0)≤ -η*‖gradient G x‖→
        ∀t:ℝ,0≤t→t≤δ→G x≤G (x-t • b i0):=by
      intro x hp hdir t ht ht'
      have hdiff:DifferentiableAt ℝ G x:=not_not.mp (fun hn=>hp (gradient_eq_zero_of_not_differentiableAt hn))
      exact generalFiniteBand_back_order F hρ.le hg.continuous hJ hJn one_pos
        (fun r hr=>(hJsub hr).1) hδ.le hdiff.hasGradientAt hp
        (b.orthonormal.norm_eq_one i0) hdir ht (by simpa using ht')
    have H':=H hback
    rwa [hb] at H'
  let S:=reverseConeSet G a (e i0) R η
  let T:ConeIndex d→Set (X (n+1)):=fun j=>bandReverseSet G a (W j) R η
  let f:X (n+1)→ℝ:=fun x=>‖gradient G x‖
  have hSm:MeasurableSet S:=reverseConeSet_measurable G a (e i0) R η
  have hTm:∀j,MeasurableSet (T j):=fun j=>bandReverseSet_measurable G a (W j) R η
  have hfm:Measurable f:=(actual_gradient_measurable G).norm
  have hfn:∀x,0≤f x:=fun _=>norm_nonneg _
  have hfb:∀x,f x≤K:=fun x=>by
    dsimp [f]
    rw [gradient_norm_eq];exact norm_fderiv_le_of_lipschitz ℝ (generalFiniteBand_lipschitz F hρ.le hLip hJ hJn)
  have hSI:Integrable (S.indicator f) volume:=by
    have hSsub:Function.support (S.indicator f)⊆closedBall a R:=by
      intro x hx
      have h:x∈S:=not_not.mp (fun hx'=>hx (indicator_of_notMem hx' _))
      exact h.1
    apply integrable_of_compact_support_bounded (hfm.indicator hSm).aestronglyMeasurable
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a R) hSsub) K.coe_nonneg
    intro x
    by_cases hx:x∈S
    · rw [indicator_of_mem hx,Real.norm_of_nonneg (hfn x)];exact hfb x
    · rw [indicator_of_notMem hx,norm_zero];exact K.coe_nonneg
  have hTI (j:ConeIndex d):Integrable ((T j).indicator f) volume:=by
    have hTsub:Function.support ((T j).indicator f)⊆closedBall a R:=by
      intro x hx
      have h:x∈T j:=not_not.mp (fun hx'=>hx (indicator_of_notMem hx' _))
      exact h.1
    apply integrable_of_compact_support_bounded (hfm.indicator (hTm j)).aestronglyMeasurable
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a R) hTsub) K.coe_nonneg
    intro x
    by_cases hx:x∈T j
    · rw [indicator_of_mem hx,Real.norm_of_nonneg (hfn x)];exact hfb x
    · rw [indicator_of_notMem hx,norm_zero];exact K.coe_nonneg
  have hmon (x:X (n+1)):S.indicator f x≤∑ j,(T j).indicator f x:=by
    have hnon:∀j:ConeIndex d,0≤(T j).indicator f x:=fun j=>
      indicator_nonneg (fun y _=>hfn y) x
    by_cases hx:x∈S
    · rw [indicator_of_mem hx]
      by_cases hp:gradient G x=0
      · rw [show f x=0 by simp [f,hp]]
        exact sum_nonneg (fun j _=>hnon j)
      · obtain ⟨w,hW,_,_,hθ⟩:=general_cone_detect e i0 hd hp hx.2
        have hex:∃j:ConeIndex d,W j=w:=by
          rcases hW with hbase|⟨i,hi,b,hb⟩
          · exact ⟨none,hbase.symm⟩
          · exact ⟨some (i,b),by simp [W,testConeDirection,hi,hb]⟩
        obtain ⟨j,hj⟩:=hex
        have hxT:x∈T j:=⟨hx.1,hp,by rw [hj,real_inner_comm];exact hθ⟩
        have H:=single_le_sum (fun k _=>hnon k) (mem_univ j)
        rwa [indicator_of_mem hxT] at H
    · rw [indicator_of_notMem hx]
      exact sum_nonneg (fun j _=>hnon j)
  have hSumTI : Integrable (fun x=>∑ j,(T j).indicator f x) volume:=
    integrable_finsetSum _ (fun j _=>hTI j)
  have H:=integral_mono hSI hSumTI hmon
  rw [integral_indicator hSm,integral_finsetSum _ (fun j _=>hTI j)] at H
  simp_rw [integral_indicator (hTm _)] at H
  have H' := H.trans (sum_le_sum (fun j _=>hL j))
  simp only [sum_const,card_univ,nsmul_eq_mul] at H'
  have hEq : (Fintype.card (ConeIndex d):ℝ)*(Cl*(Cd*M))=C*M:=by unfold C;ring
  exact H'.trans_eq hEq

end PTZ.R132
