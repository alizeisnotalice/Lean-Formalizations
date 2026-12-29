module
public import R532.OS23.DirectionArc

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 7000000

theorem finite_good_half {ι:Type*}{D:Finset ι}{f:ι → ℝ}{B:ℝ}
    (hB:0<B)(hNon:∀x∈D,0 ≤ f x)(hMass:∑x∈D,f x ≤ B/2*D.card):
    (1/2:ℝ)*D.card ≤ ((D.filter (fun x=>f x ≤ B)).card:ℝ):=by
  let G:=D.filter (fun x=>f x ≤ B)
  let F:=D.filter (fun x=>¬f x ≤ B)
  have hF:B*F.card ≤ ∑x∈D,f x:=by
    calc
      _ = ∑x∈F,B:=by simp [nsmul_eq_mul,mul_comm]
      _  ≤  ∑x∈F,f x:=Finset.sum_le_sum fun x hx=>(lt_of_not_ge (Finset.mem_filter.mp hx).2).le
      _  ≤  _:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x hx _=>hNon x hx)
  have hf:(F.card:ℝ) ≤ (1/2:ℝ)*D.card:=by
    apply (mul_le_mul_iff_right₀ hB).mp
    calc
      _ = B*F.card:=by ring
      _  ≤  B/2*D.card:=hF.trans hMass
      _ = _:=by ring
  have hh:=Finset.card_filter_add_card_filter_not (s:=D) (fun x=>f x ≤ B)
  have hh':(G.card:ℝ)+F.card=D.card:=by exact_mod_cast hh
  change _ ≤ (G.card:ℝ)
  linarith only [hf,hh']

/-- Exact structured reduction, with every high multiplicity set drawn
from the actual original grid, local removal and coarsening. All
scalar requirements below are explicit quantitative budgets. -/
theorem actual_projection_gain_assembly {w m k l:ℕ}{s γ ζdir t σ ζ α β χ W K H N B Cdir:ℝ}
    (hk:0<k)(hkm:2*k ≤ m)(hGap:2*(w*k)+l ≤ w*m)(hl:l ≤ w*k)
    (hσ0:0 ≤ σ)(hσ1:σ ≤ 1)(hζ:0<ζ)(hβ:0 ≤ β)(hβσ:β ≤ σ)
    (hγ:γ=s-ζdir)(hγ0:0 ≤ γ)(hγ1:γ ≤ 1)(hW:1 ≤ W)(hK:1 ≤ K)
    (hH:0<H)(hN:0<N)(hB:0<B)(hCdir:0 ≤ Cdir)
    (hABC:StrongABCAt (w*k) α β γ χ)(hχ:40*ζ ≤ χ)(hα:t-σ+6*ζ ≤ α)
    (hConst:1000*(2*(W+7)+3)^2 ≤ (delta (w*k))^(-ζ))
    (hKbudget:K ≤ (delta (w*k))^(-ζ))(hDirBudget:4*Cdir ≤ (delta (w*k))^(-ζ))
    (hShort:81*(2:ℝ)^(2*l) ≤ (delta (w*k))^(-ζ))
    (hThreshold:16*(delta (w*m-2*(w*k)))^(-σ) ≤ N/(2*(delta (w*k))^(-2*σ+2*ζ)))
    (hBadBudget:(2*(2*W+3)+1)*B ≤ H/2)
    (hRetained:(delta (w*k))^(-2*t+ζ)*K*(K*(delta (w*m-2*(w*k)))^(-t)) ≤ H/2)
    {P:Finset GridPoint}(hP:P.Nonempty)(hBox:∀p∈P,inBox (w*m) p)(hReg:regularCover (w*m) t K P)
    {D:Finset GridPoint}(hD0:D.Nonempty)(hD:horizontalGrid D)(hDbox:∀x∈D,inBox (w*m) x)
    (hU:∀j ≤ m,branchUniformAt D (w*j))
    (hContact:∀q∈branchNodes w m D k,pointNC (delta (w*k)) γ Cdir (branchLocal w m D k (2*k) q))
    (hHigh:∀x∈D,H ≤ ((projectionHigh (w*m) (gridX (delta (w*m)) x) W N P).card:ℝ))
    (hMean:∑x∈D,((allLocalHigh (w*m) l (gridX (delta (w*m)) x) (2*W+30) σ P).card:ℝ) ≤ B/2*D.card):
    False:=by
  let u:=w*k
  let n:=w*m
  let d:=delta u
  let C:=P.image (coarseLabel (n-2*u))
  let M:=d^(-2*σ+2*ζ)
  let W₀:=2*W+30
  let Wbar:=W+7
  let Dgood:=D.filter (fun x=>((allLocalHigh n l (gridX (delta n) x) W₀ σ P).card:ℝ) ≤ B)
  have hGoodMass:(1/2:ℝ)*D.card ≤ Dgood.card:=finite_good_half hB (fun x hx=>Nat.cast_nonneg _) hMean
  have hDgood0:Dgood.Nonempty:=by
    apply Finset.card_pos.mp
    have hPos:0<(D.card:ℝ):=by exact_mod_cast hD0.card_pos
    exact_mod_cast (show 0<(Dgood.card:ℝ) by linarith)
  have hDGood:Dgood ⊆ D:=Finset.filter_subset _ _
  obtain ⟨E,hE,hEsub,hEbox,hEgrid,hEshort,hENC⟩:=
    actual_direction_arc hkm (by rwa [←hγ]) (by rwa [←hγ]) hCdir (show 0<(1/2:ℝ) by norm_num)
      hD hDbox hDGood hDgood0 hGoodMass (hU (m-2*k) (by omega)) (by rwa [←hγ])
  have hDepth:w*(m-2*k)=n-2*u:=by
    dsimp [n,u];rw [Nat.mul_sub_left_distrib,←Nat.mul_assoc,Nat.mul_comm w 2,Nat.mul_assoc]
  rw [hDepth] at hEsub
  have hbn:2*u ≤ n:=by omega
  have hC0:C.Nonempty:=hP.image _
  have hCbox:∀p∈C,inBox (2*u) p:=by
    intro p hp;obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    exact coarseLabel_box_general (2*u) (n-2*u) (by rw [show 2*u+(n-2*u)=n by omega];exact hBox q hq)
  have hCreg:regularCover (2*u) t K C:=by
    apply regular_cover_coarse
    rwa [show 2*u+(n-2*u)=n by omega]
  have hCreg':regularCover (2*u) t (d^(-ζ)) C:=regular_cover_enlarge hKbudget hCreg
  have hCcard:(C.card:ℝ) ≤ K*(delta (2*u))^(-t):=regular_cover_root_count hCbox hCreg
  have hCcard':(C.card:ℝ) ≤ K*d^(-2*t):=by
    rw [delta_double,←Real.rpow_natCast,←Real.rpow_mul (delta_pos _).le] at hCcard
    exact hCcard.trans_eq (by congr 2;ring)
  have hOrigin:∀θ∈E,∃x∈Dgood,gridX (delta (2*u)) (coarseLabel (n-2*u) x)=θ:=by
    intro θ hθ
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp (hEsub hθ)
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
    exact ⟨x,hx,rfl⟩
  let origin:=fun θ:ℝ=>if h:θ∈E then (hOrigin θ h).choose else (0,0)
  have hOriginGood:∀θ∈E,origin θ∈Dgood := by
    intro θ hθ
    dsimp [origin];rw [dif_pos hθ]
    exact (hOrigin θ hθ).choose_spec.1
  have hOriginEq:∀θ∈E,gridX (delta (2*u)) (coarseLabel (n-2*u) (origin θ))=θ:=by
    intro θ hθ
    dsimp [origin];rw [dif_pos hθ]
    exact (hOrigin θ hθ).choose_spec.2
  let oldθ:=fun θ=>gridX (delta n) (origin θ)
  have hOld:∀ θ ∈ E, |oldθ θ| ≤ 1:=by
    intro θ hθ
    have hBox' := box_coordinates (hDbox _ (hDGood (hOriginGood θ hθ)))
    change |gridX (delta n) (origin θ)| ≤ 1
    rw [abs_of_nonneg hBox'.1];exact hBox'.2.1.le
  have hSnap:∀ θ ∈ E, |oldθ θ-θ| ≤ delta (2*u):=by
    intro θ hθ
    have hOff:=offsets_general (2*u) (n-2*u) (origin θ)
    rw [show 2*u+(n-2*u)=n by omega,hOriginEq θ hθ] at hOff
    change |gridX (delta n) (origin θ)-θ| ≤ _
    rw [abs_of_nonneg hOff.1];exact hOff.2.1.le
  let R:=fun θ=>retainedCoarseSource n (2*u) l (oldθ θ) W W₀ M σ P
  let F:=fun θ=>(R θ).image (coarseLabel (n-2*u))
  have hFsub:∀θ∈E,F θ ⊆ C:=fun θ hθ=>Finset.image_subset_image retained_source_subset
  have hFhigh:∀θ∈E,F θ ⊆ projectionHigh (2*u) θ Wbar M C:=by
    intro θ hθ
    exact retained_coarse_high hbn (hOld θ hθ) (hSnap θ hθ) hBox
  have hRmass:∀θ∈E,H/2 ≤ (R θ).card:=by
    intro θ hθ
    have hBad:((allLocalHigh n l (oldθ θ) W₀ σ P).card:ℝ) ≤ B:=(Finset.mem_filter.mp (hOriginGood θ hθ)).2
    have h:=scale_replace_retained hGap (hOld θ hθ) (by linarith : 0 ≤ W) (by dsimp [W₀];linarith) hN
      (Real.rpow_pos_of_pos (delta_pos _) _) hThreshold (hHigh _ (hDGood (hOriginGood θ hθ))) hBad
    change H-(2*(2*W+3)+1)*B ≤ (R θ).card at h
    linarith only [h,hBadBudget]
  have hFmass:∀θ∈E,d^ζ*C.card ≤ (F θ).card:=by
    intro θ hθ
    have h:=retained_coarse_mass (θ:=oldθ θ) (W:=W) (W₀:=W₀) (M:=M) (l:=l) (σ:=σ) hbn (by linarith : 0 ≤ K) hReg
    change (R θ).card ≤ (F θ).card*(K*(delta (n-2*u))^(-t)) at h
    have hMul:0<K*(delta (n-2*u))^(-t):=mul_pos (by linarith) (Real.rpow_pos_of_pos (delta_pos _) _)
    apply (mul_le_mul_iff_left₀ hMul).mp
    calc
      _  ≤  (d^ζ*(K*d^(-2*t)))*(K*(delta (n-2*u))^(-t)):=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hCcard' (Real.rpow_nonneg (delta_pos _).le _)) hMul.le
      _ = (d^(-2*t+ζ)*K)*(K*(delta (n-2*u))^(-t)):=by
        rw [Real.rpow_add (delta_pos _)];ring
      _  ≤  H/2:=hRetained
      _  ≤  _:= (hRmass θ hθ).trans h
  have hEcopy:=hE
  obtain ⟨θ₁,hθ₁⟩:=hEcopy
  have hCmass:d^(-2*t+ζ) ≤ C.card:=by
    have h:=retained_coarse_mass (θ:=oldθ θ₁) (W:=W) (W₀:=W₀) (M:=M) (l:=l) (σ:=σ) hbn (by linarith : 0 ≤ K) hReg
    change (R θ₁).card ≤ (F θ₁).card*(K*(delta (n-2*u))^(-t)) at h
    have hMul:0<K*(delta (n-2*u))^(-t):=mul_pos (by linarith) (Real.rpow_pos_of_pos (delta_pos _) _)
    have hh:d^(-2*t+ζ)*K ≤ (F θ₁).card:=(mul_le_mul_iff_left₀ hMul).mp
      (hRetained.trans ((hRmass θ₁ hθ₁).trans h))
    exact (le_mul_of_one_le_right (Real.rpow_nonneg (delta_pos _).le _) hK).trans (hh.trans (by exact_mod_cast Finset.card_le_card (hFsub θ₁ hθ₁)))
  have hSafe:∀θ∈E,∀p∈F θ,safeProjectionPoint (2*u) l θ (W₀-1) σ C p:=by
    intro θ hθ p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    exact safe_coarse_of_no_bad hbn (by linarith) (hSnap θ hθ) hBox (retained_source_subset hq) (Finset.mem_sdiff.mp hq).2
  have h16:16 ≤ d^(-ζ):=by
    have h:1 ≤ 2*(W+7)+3:=by linarith
    nlinarith only [hConst,mul_le_mul_of_nonneg_right h (show 0 ≤ 2*(W+7)+3 by linarith),h]
  have hLong:32*(Wbar+4+6) ≤ d^(-ζ):=by
    have hC:1 ≤ 2*(W+7)+3:=by linarith
    have hC2:2*(W+7)+3 ≤ (2*(W+7)+3)^2:=by nlinarith [mul_le_mul_of_nonneg_right hC (show 0 ≤ 2*(W+7)+3 by linarith)]
    dsimp [Wbar];nlinarith only [hConst,hC2,hW]
  have hLocal:∀θ∈E,∀p∈F θ,((localTubeNear (2*u) θ 1 (2*d) C p).card:ℝ) ≤ d^(-σ-ζ):=by
    intro θ hθ p hp
    exact (safePoint_local_half hl (by dsimp [W₀];linarith) (hSafe θ hθ p hp)).trans (by
      change 16*d^(-σ) ≤ d^(-σ-ζ)
      rw [sub_eq_add_neg,Real.rpow_add (show 0<d from delta_pos _)]
      exact (mul_le_mul_of_nonneg_right h16 (Real.rpow_nonneg (delta_pos _).le _)).trans_eq (by ring))
  have hCoarse:∀θ∈E,∀p∈F θ,((coarseTubeStrip u θ (Wbar+4) C p).card:ℝ) ≤ d^(-σ-ζ):=by
    intro θ hθ p hp
    have hθ':|θ| ≤ 1:=by rw [abs_of_nonneg (hEbox θ hθ).1];exact (hEbox θ hθ).2.le
    exact (safePoint_coarse_half hl hθ' (by dsimp [Wbar,W₀];linarith) hCbox (hFsub θ hθ hp) (hSafe θ hθ p hp)).trans (by
      change 16*d^(-σ) ≤ d^(-σ-ζ)
      rw [sub_eq_add_neg,Real.rpow_add (show 0<d from delta_pos _)]
      exact (mul_le_mul_of_nonneg_right h16 (Real.rpow_nonneg (delta_pos _).le _)).trans_eq (by ring))
  have hRange:∀θ∈E,∀p∈F θ,∀r ≥ d,
      ((coarseTubeRange u θ (Wbar+4) (3*r) C p).card:ℝ) ≤ d^(-ζ)*(r/d)^σ:=by
    intro θ hθ p hp
    have hθ':|θ| ≤ 1:=by rw [abs_of_nonneg (hEbox θ hθ).1];exact (hEbox θ hθ).2.le
    exact safePoint_range_half hθ' (by dsimp [Wbar];linarith) (by dsimp [Wbar,W₀];linarith) hσ0 hσ1 hCbox
      (hFsub θ hθ hp) (hSafe θ hθ p hp) hShort hLong
  have hEabs:∀θ∈E,|θ| ≤ 1:=by intro θ hθ;rw [abs_of_nonneg (hEbox θ hθ).1];exact (hEbox θ hθ).2.le
  have hENC':∀θ₀∈E,lineNC d γ (d^(-ζ)) (normalizedDirections u θ₀ E):=by
    intro θ hθ z r hr
    have h:=hENC θ hθ z r hr
    rw [←hγ] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((by ring : 2*Cdir/(1/2:ℝ)=4*Cdir).trans_le hDirBudget)
      (Real.rpow_nonneg ((delta_pos _).le.trans hr) _)) (by positivity))
  exact actual_structured_powers (W:=Wbar) hABC hβ hβσ (by dsimp [Wbar];linarith) hζ hχ hα hConst C hC0 hCbox hCreg' hCmass E hE hEabs hEgrid hEshort hENC' F hFhigh hFmass hLocal hCoarse hRange

end
end R532.OS23
