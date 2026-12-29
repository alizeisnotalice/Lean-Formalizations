module
public import R532.OS23.ProjectionSafe

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5500000

theorem safePoint_near {n l j k:ℕ}{θ W σ:ℝ}{P:Finset GridPoint}{p:GridPoint}
    (h:safeProjectionPoint n l θ W σ P p)(hj:j ≤ n)(hk:k+l ≤ j):
    ((localTubeNear j θ W (4*delta k) (P.image (coarseLabel (n-j))) (coarseLabel (n-j) p)).card:ℝ)
       ≤ 16*(delta (j-k))^(-σ):=(h j hj k hk).le

theorem safePoint_local_half {m l:ℕ}{θ W σ:ℝ}{P:Finset GridPoint}{p:GridPoint}
    (hl:l ≤ m)(hW:1 ≤ W)(h:safeProjectionPoint (2*m) l θ W σ P p):
    ((localTubeNear (2*m) θ 1 (2*delta m) P p).card:ℝ) ≤ 16*(delta m)^(-σ):=by
  have hh:=safePoint_near (j:=2*m) (k:=m) h le_rfl (by omega)
  have hZero:coarseLabel 0=id:=by funext x;unfold coarseLabel gridBase;simp
  rw [Nat.sub_self,hZero,Finset.image_id,id_eq,show 2*m-m=m by omega] at hh
  have hsub:localTubeNear (2*m) θ 1 (2*delta m) P p ⊆ localTubeNear (2*m) θ W (4*delta m) P p:=by
    intro x hx
    obtain ⟨hxP,hxProj,hxDist⟩:=Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxP,hxProj.trans (mul_le_mul_of_nonneg_right hW (delta_pos _).le),hxDist.trans (by linarith [delta_pos m])⟩
  exact (by exact_mod_cast Finset.card_le_card hsub : ((localTubeNear (2*m) θ 1 (2*delta m) P p).card:ℝ) ≤ 
    (localTubeNear (2*m) θ W (4*delta m) P p).card).trans hh

theorem coarseStrip_near_mass {m:ℕ}{θ W W₀:ℝ}{P:Finset GridPoint}{p:GridPoint}
    (hθ:|θ| ≤ 1)(hW:W+2 ≤ W₀):
    ∀x∈coarseTubeStrip m θ W P p,
      x∈P.image (coarseLabel m)∧
      |regularProjection m θ x-regularProjection m θ (coarseLabel m p)| ≤ W₀*delta m:=by
  intro x hx
  obtain ⟨hxP,hxProj⟩:=Finset.mem_filter.mp hx
  have hpErr:=projection_coarse_error (m:=m) hθ p
  have hTr:=abs_sub_le (regularProjection m θ x) (regularProjection (2*m) θ p) (regularProjection m θ (coarseLabel m p))
  refine ⟨hxP,?_⟩
  have hMul:=mul_le_mul_of_nonneg_right hW (delta_pos m).le
  linarith only [hxProj,hpErr,hTr,hMul]

theorem safePoint_coarse_half {m l:ℕ}{θ W W₀ σ:ℝ}{P:Finset GridPoint}{p:GridPoint}
    (hl:l ≤ m)(hθ:|θ| ≤ 1)(hW:W+2 ≤ W₀)(hP:∀x∈P,inBox (2*m) x)(hp:p∈P)
    (h:safeProjectionPoint (2*m) l θ W₀ σ P p):
    ((coarseTubeStrip m θ W P p).card:ℝ) ≤ 16*(delta m)^(-σ):=by
  have hh:=safePoint_near (j:=m) (k:=0) h (by omega) (by omega)
  rw [show 2*m-m=m by omega,Nat.sub_zero] at hh
  have hq:inBox m (coarseLabel m p):=coarseLabel_box m (hP p hp)
  have hsub:coarseTubeStrip m θ W P p ⊆ localTubeNear m θ W₀ (4*delta 0) (P.image (coarseLabel m)) (coarseLabel m p):=by
    intro x hx
    obtain ⟨hxP,hxProj⟩:=coarseStrip_near_mass hθ hW x hx
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hxP
    have hDist:=box_dist_le_one hq (coarseLabel_box m (hP v hv))
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hv,hxProj,hDist.trans (by norm_num [delta])⟩
  exact (by exact_mod_cast Finset.card_le_card hsub : ((coarseTubeStrip m θ W P p).card:ℝ) ≤ 
    (localTubeNear m θ W₀ (4*delta 0) (P.image (coarseLabel m)) (coarseLabel m p)).card).trans hh

theorem grid_ball_card_bound {m:ℕ}{P:Finset GridPoint}{p:GridPoint}{R:ℝ}(hR:0 ≤ R):
    (((P.filter (fun x=>gridDist (delta m) p x ≤ R)).card):ℝ) ≤ (2*R/delta m+1)^2:=by
  let Q:=P.filter (fun x=>gridDist (delta m) p x ≤ R)
  let X:=Q.image Prod.fst
  let Y:=Q.image Prod.snd
  have hX:∀z∈X,|delta m*(z:ℝ)-gridX (delta m) p| ≤ R:=by
    intro z hz;obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hz
    rw [←show gridX (delta m) q=delta m*(q.1:ℝ) by rfl,abs_sub_comm]
    exact (max_le_iff.mp (Finset.mem_filter.mp hq).2).1
  have hY:∀z∈Y,|delta m*(z:ℝ)-gridY (delta m) p| ≤ R:=by
    intro z hz;obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hz
    rw [←show gridY (delta m) q=delta m*(q.2:ℝ) by rfl,abs_sub_comm]
    exact (max_le_iff.mp (Finset.mem_filter.mp hq).2).2
  have hXC:=integer_interval_count (delta m) (delta_pos m) (gridX (delta m) p) R hR X hX
  have hYC:=integer_interval_count (delta m) (delta_pos m) (gridY (delta m) p) R hR Y hY
  have hsub:Q ⊆ X.product Y:=fun x hx=>Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx,Finset.mem_image_of_mem _ hx⟩
  calc
    _  ≤  ((X.product Y).card:ℝ):=by exact_mod_cast Finset.card_le_card hsub
    _ = (X.card:ℝ)*Y.card:=by simp
    _  ≤  _:=by
      rw [pow_two]
      exact mul_le_mul hXC hYC (Nat.cast_nonneg _) (by positivity [delta_pos m])

theorem coarseRange_near {m:ℕ}{θ W W₀ r:ℝ}{P:Finset GridPoint}{p:GridPoint}
    (hθ:|θ| ≤ 1)(hW:0 ≤ W)(hW₀:W+2 ≤ W₀)(hr:delta m ≤ r):
    ∀x∈coarseTubeRange m θ W (3*r) P p,
      x∈P.image (coarseLabel m)∧
      |regularProjection m θ x-regularProjection m θ (coarseLabel m p)| ≤ W₀*delta m∧
      gridDist (delta m) (coarseLabel m p) x ≤ (W+6)*r:=by
  intro x hx
  obtain ⟨hxStrip,hxX⟩:=Finset.mem_filter.mp hx
  obtain ⟨hxP,hxProj⟩:=coarseStrip_near_mass hθ (show W+2 ≤ W+2 by rfl) x hxStrip
  have hOff:=offsets_general m m p
  rw [show m+m=2*m by omega] at hOff
  have hOffX:|gridX (delta (2*m)) p-gridX (delta m) (coarseLabel m p)| ≤ delta m:=by rw [abs_of_nonneg hOff.1];exact hOff.2.1.le
  have hX:|gridX (delta m) x-gridX (delta m) (coarseLabel m p)| ≤ 4*r:=by
    have hh:=abs_sub_le (gridX (delta m) x) (gridX (delta (2*m)) p) (gridX (delta m) (coarseLabel m p))
    linarith only [hh,hxX,hOffX,hr]
  have hY:|gridY (delta m) x-gridY (delta m) (coarseLabel m p)| ≤ (W+6)*r:=by
    rw [show gridY (delta m) x-gridY (delta m) (coarseLabel m p)=
      (regularProjection m θ x-regularProjection m θ (coarseLabel m p))-θ*(gridX (delta m) x-gridX (delta m) (coarseLabel m p)) by unfold regularProjection;ring]
    have hTr:=abs_sub_le (regularProjection m θ x-regularProjection m θ (coarseLabel m p)) 0
      (θ*(gridX (delta m) x-gridX (delta m) (coarseLabel m p)))
    simp only [sub_zero,zero_sub,abs_neg,abs_mul] at hTr
    have hMul:=mul_le_mul hθ hX (abs_nonneg _) (by norm_num : 0 ≤ (1:ℝ))
    have hR:=mul_le_mul_of_nonneg_left hr (show 0 ≤ W+2 by linarith)
    linarith only [hTr,hxProj,hMul,hR]
  refine ⟨hxP,hxProj.trans (mul_le_mul_of_nonneg_right hW₀ (delta_pos _).le),?_⟩
  rw [gridDist_symm]
  exact max_le (hX.trans (by nlinarith [mul_nonneg hW ((delta_pos _).le.trans hr)])) hY

/-- On the genuine half-scale support, every good point has the
along-tube power bound at all radii. Short gaps cost only the trivial
integer grid count; long gaps use actual sparse-slice bounds. -/
theorem safePoint_range_half {m l:ℕ}{θ W W₀ σ B:ℝ}{P:Finset GridPoint}{p:GridPoint}
    (hθ:|θ| ≤ 1)(hW:0 ≤ W)(hW₀:W+2 ≤ W₀)(hσ:0 ≤ σ)(hσ1:σ ≤ 1)
    (hP:∀x∈P,inBox (2*m) x)(hp:p∈P)
    (h:safeProjectionPoint (2*m) l θ W₀ σ P p)
    (hShort:81*(2:ℝ)^(2*l) ≤ B)(hLong:32*(W+6) ≤ B):
    ∀r ≥ delta m,((coarseTubeRange m θ W (3*r) P p).card:ℝ) ≤ B*(r/delta m)^σ:=by
  intro r hr
  let R:=min 1 ((W+6)*r)
  have hr0:0<r:=(delta_pos _).trans_le hr
  have hR:delta m ≤ R:=le_min (delta_le_one m) (hr.trans (le_mul_of_one_le_left hr0.le (by linarith)))
  have hR1:R ≤ 1:=min_le_left _ _
  obtain ⟨k,hk,hRδ,hδR⟩:=branch_discrete_grid_scale (w:=1) (l:=m) (by simpa using hR) hR1
  simp only [one_mul,pow_one] at hRδ hδR
  let Q:=P.image (coarseLabel m)
  let q:=coarseLabel m p
  have hqBox:inBox m q:=coarseLabel_box m (hP p hp)
  have hQBox:∀x∈Q,inBox m x:=by
    intro x hx;obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx;exact coarseLabel_box m (hP y hy)
  have hSub:coarseTubeRange m θ W (3*r) P p ⊆ localTubeNear m θ W₀ (4*delta k) Q q:=by
    intro x hx
    obtain ⟨hxQ,hxP,hxDist⟩:=coarseRange_near hθ hW hW₀ hr x hx
    have hDistance: gridDist (delta m) q x ≤ R:=le_min (box_dist_le_one hqBox (hQBox x hxQ)) hxDist
    exact Finset.mem_filter.mpr ⟨hxQ,hxP,hDistance.trans (hRδ.trans (by linarith [delta_pos k]))⟩
  have hCard:((coarseTubeRange m θ W (3*r) P p).card:ℝ) ≤ (localTubeNear m θ W₀ (4*delta k) Q q).card:=by exact_mod_cast Finset.card_le_card hSub
  have hrRatio:1 ≤ r/delta m:=(le_div_iff₀ (delta_pos _)).mpr (by simpa using hr)
  by_cases hGap:k+l ≤ m
  · have hh:=safePoint_near (j:=m) (k:=k) h (by omega) hGap
    rw [show 2*m-m=m by omega] at hh
    have hδRatio:delta k/delta m=(delta (m-k))⁻¹:=by
      have hE:delta m=delta k*delta (m-k):=by rw [←delta_add,show k+(m-k)=m by omega]
      rw [hE];field_simp [(delta_pos _).ne']
    have hδR':delta k ≤ 2*(W+6)*r:=hδR.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) |>.trans_eq (by ring)
    have hBounded:(delta k/delta m)^σ ≤ 2*(W+6)*(r/delta m)^σ:=by
      calc
        _  ≤  (2*(W+6)*(r/delta m))^σ:=Real.rpow_le_rpow (div_nonneg (delta_pos k).le (delta_pos m).le) (by
          have hh:=div_le_div_of_nonneg_right hδR' (delta_pos m).le
          simpa [mul_div_assoc] using hh) hσ
        _ = _:=Real.mul_rpow (by nlinarith only [hW]) (div_nonneg hr0.le (delta_pos m).le)
        _  ≤  _:=mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by linarith) hσ1).trans_eq (by simp)) (Real.rpow_nonneg (div_nonneg hr0.le (delta_pos m).le) _)
    rw [hδRatio,Real.inv_rpow (delta_pos _).le,←Real.rpow_neg (delta_pos _).le] at hBounded
    exact hCard.trans (hh.trans (by
      calc
        _  ≤  16*(2*(W+6)*(r/delta m)^σ):=mul_le_mul_of_nonneg_left hBounded (by norm_num)
        _ = 32*(W+6)*(r/delta m)^σ:=by ring
        _  ≤  _:=mul_le_mul_of_nonneg_right hLong (Real.rpow_nonneg (div_nonneg hr0.le (delta_pos m).le) _)))
  · have hsub:localTubeNear m θ W₀ (4*delta k) Q q ⊆ Q.filter (fun x=>gridDist (delta m) q x ≤ 4*delta k):=by
      intro x hx
      obtain ⟨hxQ,hxP,hxDist⟩:=Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxQ,hxDist⟩
    have hGrid:=grid_ball_card_bound (m:=m) (P:=Q) (p:=q) (R:=4*delta k) (by positivity [delta_pos k])
    have hC:((localTubeNear m θ W₀ (4*delta k) Q q).card:ℝ) ≤ _ :=
      (by exact_mod_cast Finset.card_le_card hsub :
         ((localTubeNear m θ W₀ (4*delta k) Q q).card:ℝ) ≤ (Q.filter (fun x=>gridDist (delta m) q x ≤ 4*delta k)).card).trans hGrid
    have hRatio:=grid_delta_ratio hk
    have h1:1 ≤ (2:ℝ)^l:=one_le_pow₀ (by norm_num)
    have h2:delta k/delta m ≤ (2:ℝ)^l:=hRatio.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
    have hGridBig:(2*(4*delta k)/delta m+1)^2 ≤ 81*(2:ℝ)^(2*l):=by
      have hh:2*(4*delta k)/delta m+1 ≤ 9*(2:ℝ)^l:=by rw [show 2*(4*delta k)/delta m=8*(delta k/delta m) by ring];linarith
      have hPos:0 ≤ 2*(4*delta k)/delta m+1:=by positivity [delta_pos k,delta_pos m]
      exact (pow_le_pow_left₀ hPos hh 2).trans_eq (by rw [mul_pow,←pow_mul,Nat.mul_comm l 2];norm_num)
    have hBound:=hGridBig.trans hShort
    exact hCard.trans (hC.trans (hBound.trans (le_mul_of_one_le_right (le_trans (by positivity) hShort) (Real.one_le_rpow hrRatio hσ))))

end
end R532.OS23
