module
public import R532.OS23.RegularPatch

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4500000

def patchShift (q:GridPoint):GridPoint:=(5-q.1,5-q.2)

def projectionPatch (d:ℕ)(P:Finset GridPoint)(q:GridPoint):Finset GridPoint:=
  P.filter (fun p=>inBox (d+4) (gridTranslate (patchShift q) d p))

theorem patch_contains_near {k d:ℕ}{P:Finset GridPoint}{p v q:GridPoint}
    (hq:coarseLabel d p=q)(hv:v∈P)(hD:gridDist (delta (k+d)) p v≤4*delta k):
    v∈projectionPatch d P q:=by
  refine Finset.mem_filter.mpr ⟨hv,?_⟩
  have hpx:=offsets_general k d p
  rw [hq] at hpx
  obtain ⟨hx,hy⟩:=max_le_iff.mp hD
  rw [abs_sub_comm] at hx hy
  obtain ⟨hx1,hx2⟩:=abs_le.mp hx
  obtain ⟨hy1,hy2⟩:=abs_le.mp hy
  have hD0:0<delta (k+d):=delta_pos _
  have hBase:=delta_mul_subscale_base k d
  have hDx0:0≤gridX (delta (k+d)) v-gridX (delta k) q+5*delta k:=by linarith only [hpx.1,hx1,delta_pos k]
  have hDx1:gridX (delta (k+d)) v-gridX (delta k) q+5*delta k<16*delta k:=by linarith only [hpx.2.1,hx2,delta_pos k]
  have hDy0:0≤gridY (delta (k+d)) v-gridY (delta k) q+5*delta k:=by linarith only [hpx.2.2.1,hy1,delta_pos k]
  have hDy1:gridY (delta (k+d)) v-gridY (delta k) q+5*delta k<16*delta k:=by linarith only [hpx.2.2.2,hy2,delta_pos k]
  have hX:gridX (delta (k+d)) (gridTranslate (patchShift q) d v)=
      gridX (delta (k+d)) v-gridX (delta k) q+5*delta k:=by
    unfold gridX gridTranslate patchShift
    push_cast
    calc
      _ = delta (k+d)*(v.1:ℝ)+(5-(q.1:ℝ))*(delta (k+d)*(gridBase d:ℝ)):=by ring
      _ = _:=by rw [hBase];ring
  have hY:gridY (delta (k+d)) (gridTranslate (patchShift q) d v)=
      gridY (delta (k+d)) v-gridY (delta k) q+5*delta k:=by
    unfold gridY gridTranslate patchShift
    push_cast
    calc
      _ = delta (k+d)*(v.2:ℝ)+(5-(q.2:ℝ))*(delta (k+d)*(gridBase d:ℝ)):=by ring
      _ = _:=by rw [hBase];ring
  let z:=gridTranslate (patchShift q) d v
  have hD16:delta (k+d)*(gridBase (d+4):ℝ)=16*delta k:=by
    rw [gridBase_add];push_cast;rw [←mul_assoc,hBase];norm_num [gridBase];ring
  change inBox (d+4) z
  unfold inBox
  have h1:(0:ℝ)≤z.1:=(mul_nonneg_iff_of_pos_left hD0).mp (by change 0≤gridX _ z;rw [hX];exact hDx0)
  have h2:(z.1:ℝ)<gridBase (d+4):=(mul_lt_mul_iff_right₀ hD0).mp (by
    rw [hD16];change gridX _ z<_;rw [hX];exact hDx1)
  have h3:(0:ℝ)≤z.2:=(mul_nonneg_iff_of_pos_left hD0).mp (by change 0≤gridY _ z;rw [hY];exact hDy0)
  have h4:(z.2:ℝ)<gridBase (d+4):=(mul_lt_mul_iff_right₀ hD0).mp (by
    rw [hD16];change gridY _ z<_;rw [hY];exact hDy1)
  exact ⟨by exact_mod_cast h1,by exact_mod_cast h2,by exact_mod_cast h3,by exact_mod_cast h4⟩

theorem patch_projection_diff (k d:ℕ)(a:GridPoint)(θ:ℝ)(p v:GridPoint):
    regularProjection (d+4) θ (gridTranslate a d v)-regularProjection (d+4) θ (gridTranslate a d p)=
    (delta (d+4)/delta (k+d))*(regularProjection (k+d) θ v-regularProjection (k+d) θ p):=by
  unfold regularProjection gridX gridY gridTranslate
  push_cast
  field_simp [(delta_pos (k+d)).ne'] <;> ring

theorem projection_direction_difference {n:ℕ}{θ θ':ℝ}{p v:GridPoint}(hp:inBox n p)(hv:inBox n v)
    (hθ:|θ-θ'|≤A*delta n):
    |(regularProjection n θ' v-regularProjection n θ' p)-(regularProjection n θ v-regularProjection n θ p)|≤A*delta n:=by
  have hDist:=box_dist_le_one hp hv
  have hX:|gridX (delta n) v-gridX (delta n) p|≤1:=by
    rw [abs_sub_comm];exact (max_le_iff.mp hDist).1
  unfold regularProjection
  rw [show θ'*gridX (delta n) v+gridY (delta n) v-(θ'*gridX (delta n) p+gridY (delta n) p)-
      (θ*gridX (delta n) v+gridY (delta n) v-(θ*gridX (delta n) p+gridY (delta n) p))=
        (θ'-θ)*(gridX (delta n) v-gridX (delta n) p) by ring,abs_mul,abs_sub_comm θ' θ]
  exact (mul_le_mul_of_nonneg_left hX (abs_nonneg _)).trans (by simpa using hθ)

/-- Exact local multiplicity produces a high point of the translated
patch, after snapping the physical direction by at most A grid cells. -/
theorem projection_local_patch_high {k d:ℕ}{P:Finset GridPoint}{p q:GridPoint}
    (hp:p∈P)(hq:coarseLabel d p=q){θ θ' W A M:ℝ}(hW:0≤W)(hθ:|θ-θ'|≤A*delta (d+4))
    (hHigh:M≤((localTubeNear (k+d) θ W (4*delta k) P p).card:ℝ)):
    gridTranslate (patchShift q) d p∈projectionHigh (d+4) θ' (W+A) M
      ((projectionPatch d P q).image (gridTranslate (patchShift q) d)):=by
  let T:=gridTranslate (patchShift q) d
  let Q:=projectionPatch d P q
  have hNon:0 ≤ (4:ℝ)*delta k:=mul_nonneg (by norm_num) (delta_pos k).le
  have hpQ:p∈Q:=patch_contains_near (k:=k) hq hp (by simpa [gridDist] using hNon)
  have hsub:(localTubeNear (k+d) θ W (4*delta k) P p).image T ⊆
      projectionNear (d+4) θ' (W+A) (Q.image T) (T p):=by
    intro v hv
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨hxP,hxNear,hxD⟩:=Finset.mem_filter.mp hx
    have hxQ:x∈Q:=patch_contains_near hq hxP hxD
    have hpBox:inBox (d+4) (T p):=(Finset.mem_filter.mp hpQ).2
    have hxBox:inBox (d+4) (T x):=(Finset.mem_filter.mp hxQ).2
    have hh:=projection_direction_difference hpBox hxBox hθ
    have hProj:|regularProjection (d+4) θ (T x)-regularProjection (d+4) θ (T p)|≤W*delta (d+4):=by
      rw [patch_projection_diff,abs_mul,abs_of_nonneg (div_nonneg (delta_pos _).le (delta_pos _).le)]
      calc
        _ ≤ delta (d+4)/delta (k+d)*(W*delta (k+d)):=mul_le_mul_of_nonneg_left hxNear (div_nonneg (delta_pos _).le (delta_pos _).le)
        _ = _:=by field_simp [(delta_pos (k+d)).ne'] <;> ring
    have hT:=abs_sub_le (regularProjection (d+4) θ' (T x)-regularProjection (d+4) θ' (T p))
      (regularProjection (d+4) θ (T x)-regularProjection (d+4) θ (T p)) 0
    simp only [sub_zero] at hT
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hxQ,by linarith only [hT,hh,hProj]⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hpQ,hHigh.trans (by
    have h:=Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (gridTranslate_inj _ _)] at h
    exact_mod_cast h)⟩

end
end R532.OS23
