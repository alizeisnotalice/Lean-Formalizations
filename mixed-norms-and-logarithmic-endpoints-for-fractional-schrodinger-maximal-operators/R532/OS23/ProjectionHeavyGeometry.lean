module
public import R532.OS23.ProjectionOverlap

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

def heavyCellKey (m:ℕ)(θ:ℝ)(p:GridPoint):GridPoint×ℤ:=
    (coarseLabel m p,stripKey (2*m) m θ p)

def heavyCell (m:ℕ)(θ:ℝ)(F:Finset GridPoint)(k:GridPoint×ℤ):Finset GridPoint:=
    F.filter (fun p=>heavyCellKey m θ p=k)

theorem stripKey_eq_fine_parent (m:ℕ)(θ:ℝ)(p:GridPoint):
    stripKey (2*m) m θ p=projectionKey (2*m) θ p/gridBase m:=by
  let a:=stripKey (2*m) m θ p
  obtain ⟨k,hk0,hk1,hk⟩:=abcChartA_range (a:=a) (show stripKey (2*m) m θ p=a by rfl)
  change delta m*(projectionKey (2*m) θ p:ℝ)-(a:ℝ)=delta m*(k:ℝ) at hk
  have he: ((projectionKey (2*m) θ p:ℤ):ℝ)=(k:ℝ)+(a:ℝ)*(gridBase m:ℝ):=by
    apply (mul_left_cancel₀ (delta_pos m).ne')
    have hh:=congrArg (fun x:ℝ=>(a:ℝ)*x) (delta_mul_base m)
    nlinarith only [hh,hk]
  have he':projectionKey (2*m) θ p=k+a*gridBase m:=by exact_mod_cast he
  rw [he',Int.add_mul_ediv_right _ _ (gridBase_pos m).ne']
  have hkD:k/gridBase m=0:=Int.ediv_eq_zero_of_lt_abs hk0 (by rwa [abs_of_pos (gridBase_pos m)])
  rw [hkD,zero_add]

theorem heavy_cell_count {m:ℕ}{θ:ℝ}(hθ:|θ|≤1)(F:Finset GridPoint):
    ((F.image (heavyCellKey m θ)).card:ℝ) ≤ 6*((F.image (coarseLabel m)).card:ℝ):=by
  let S:=F.image (heavyCellKey m θ)
  let Q:=F.image (coarseLabel m)
  have hImg:S.image Prod.fst=Q:=by simp [S,Q,heavyCellKey,Finset.image_image,Function.comp_def]
  have hFiber:∀q∈Q,((S.filter (fun z=>z.1=q)).card:ℝ) ≤ 6:=by
    intro q hq
    obtain ⟨p,hp,hpq⟩:=Finset.mem_image.mp hq
    let T:=S.filter (fun z=>z.1=q)
    let A:=T.image Prod.snd
    have hA:T.card=A.card:=by
      symm
      apply Finset.card_image_of_injOn
      intro b hb c hc he
      exact Prod.ext ((Finset.mem_filter.mp hb).2.trans (Finset.mem_filter.mp hc).2.symm) he
    have hB:∀b∈A,|(b:ℝ)-(stripKey (2*m) m θ p:ℝ)|≤3:=by
      intro b hb
      obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hb
      obtain ⟨hzS,hzz⟩:=Finset.mem_filter.mp hz
      obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hzS
      change coarseLabel m r=q at hzz
      have ho:=offsets_general m m p
      have hO:=offsets_general m m r
      rw [show m+m=2*m by omega,hpq] at ho
      rw [show m+m=2*m by omega,hzz] at hO
      have hDist:gridDist (delta (2*m)) r p ≤ delta m:=max_le
        (abs_le.mpr ⟨by linarith [ho.1,ho.2.1,hO.1,hO.2.1],by linarith [ho.1,ho.2.1,hO.1,hO.2.1]⟩)
        (abs_le.mpr ⟨by linarith [ho.2.2.1,ho.2.2.2,hO.2.2.1,hO.2.2.2],by linarith [ho.2.2.1,ho.2.2.2,hO.2.2.1,hO.2.2.2]⟩)
      have hDist':|regularProjection (2*m) θ r-regularProjection (2*m) θ p|≤2*delta m:=
        (projection_diff_lipschitz hθ r p).trans (by linarith)
      have hh:=R532.spFloor_close (delta_pos m) (show 0 ≤ 2*delta m by positivity [delta_pos m]) hDist'
      rw [mul_div_cancel_right₀ _ (delta_pos m).ne'] at hh
      norm_num at hh
      exact hh
    -- The two coordinates within one coarse cell have projection
    -- diameter at most 2 Δ, so the occupied integer strip indices
    -- have diameter at most 3; the generous constant 6 suffices.
    have hDiam:∀b∈A,∀c∈A,|(b:ℝ)-(c:ℝ)|≤3:=by
      intro b hb c hc
      obtain ⟨zb,hzb,rfl⟩:=Finset.mem_image.mp hb
      obtain ⟨zc,hzc,rfl⟩:=Finset.mem_image.mp hc
      obtain ⟨hzbS,hzbq⟩:=Finset.mem_filter.mp hzb
      obtain ⟨hzcS,hzcq⟩:=Finset.mem_filter.mp hzc
      obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hzbS
      obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hzcS
      change coarseLabel m r=q at hzbq
      change coarseLabel m u=q at hzcq
      have ho:=offsets_general m m u
      have hO:=offsets_general m m r
      rw [show m+m=2*m by omega,hzcq] at ho
      rw [show m+m=2*m by omega,hzbq] at hO
      have hDist:gridDist (delta (2*m)) r u ≤ delta m:=max_le
        (abs_le.mpr ⟨by linarith [ho.1,ho.2.1,hO.1,hO.2.1],by linarith [ho.1,ho.2.1,hO.1,hO.2.1]⟩)
        (abs_le.mpr ⟨by linarith [ho.2.2.1,ho.2.2.2,hO.2.2.1,hO.2.2.2],by linarith [ho.2.2.1,ho.2.2.2,hO.2.2.1,hO.2.2.2]⟩)
      have hDist':|regularProjection (2*m) θ r-regularProjection (2*m) θ u|≤2*delta m:=
        (projection_diff_lipschitz hθ r u).trans (by linarith)
      have hh:=R532.spFloor_close (delta_pos m) (show 0 ≤ 2*delta m by positivity [delta_pos m]) hDist'
      rw [mul_div_cancel_right₀ _ (delta_pos m).ne'] at hh
      norm_num at hh
      exact hh
    change (T.card:ℝ) ≤ _
    rw [hA]
    exact (R532.oswInteger_diameter_card A (D:=3) (by norm_num) hDiam).trans (by norm_num)
  change (S.card:ℝ) ≤ _
  rw [Finset.card_eq_sum_card_image Prod.fst S,Nat.cast_sum,hImg]
  exact (Finset.sum_le_sum hFiber).trans_eq (by simp [nsmul_eq_mul,mul_comm,Q])

theorem heavy_cell_projection_lower {m:ℕ}{θ R:ℝ}{F P:Finset GridPoint}{k:GridPoint×ℤ}
    (hF:F⊆P)(hR:0 < R)
    (hLocal:∀p∈F,((localTubeNear (2*m) θ 1 (2*delta m) P p).card:ℝ) ≤ R):
    ((heavyCell m θ F k).card:ℝ)/R ≤ (projectionCells (2*m) θ (heavyCell m θ F k)).card:=by
  let Q:=heavyCell m θ F k
  have hFiber:∀a∈projectionCells (2*m) θ Q,((projectionFiber (2*m) θ Q a).card:ℝ) ≤ R:=by
    intro a ha
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp ha
    have hsub:projectionFiber (2*m) θ Q (projectionKey (2*m) θ p)⊆localTubeNear (2*m) θ 1 (2*delta m) P p:=by
      intro q hq
      obtain ⟨hqQ,hqK⟩:=Finset.mem_filter.mp hq
      have hpF:=(Finset.mem_filter.mp hp)
      have hqF:=(Finset.mem_filter.mp hqQ)
      have he:coarseLabel m p=coarseLabel m q:=congrArg Prod.fst (hpF.2.trans hqF.2.symm)
      have hOffP:=offsets_general m m p
      have hOffQ:=offsets_general m m q
      rw [show m+m=2*m by omega,he] at hOffP
      rw [show m+m=2*m by omega] at hOffQ
      refine Finset.mem_filter.mpr ⟨hF hqF.1,?_,?_⟩
      · simpa using projection_key_dist hqK
      · unfold gridDist
        exact max_le
          (abs_le.mpr ⟨by linarith [hOffP.1,hOffP.2.1,hOffQ.1,hOffQ.2.1,delta_pos m],by linarith [hOffP.1,hOffP.2.1,hOffQ.1,hOffQ.2.1,delta_pos m]⟩)
          (abs_le.mpr ⟨by linarith [hOffP.2.2.1,hOffP.2.2.2,hOffQ.2.2.1,hOffQ.2.2.2,delta_pos m],by linarith [hOffP.2.2.1,hOffP.2.2.2,hOffQ.2.2.1,hOffQ.2.2.2,delta_pos m]⟩)
    exact (by exact_mod_cast Finset.card_le_card hsub : ((projectionFiber (2*m) θ Q (projectionKey (2*m) θ p)).card:ℝ)≤
      (localTubeNear (2*m) θ 1 (2*delta m) P p).card).trans (hLocal p (Finset.mem_filter.mp hp).1)
  apply (div_le_iff₀ hR).mpr
  rw [projection_partition (2*m) θ Q,Nat.cast_sum]
  exact (Finset.sum_le_sum hFiber).trans_eq (by simp [nsmul_eq_mul,Q])

end
end R532.OS23
