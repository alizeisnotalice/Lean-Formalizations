module
public import R532.OS23.ProjectionBase

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

def stripKey (n m:ℕ)(θ:ℝ)(p:GridPoint):ℤ:=⌊regularProjection n θ p/delta m⌋

def stripPoints (n m:ℕ)(θ:ℝ)(a:ℤ)(P:Finset GridPoint):Finset GridPoint:=
    P.filter (fun p=>stripKey n m θ p=a)

def abcChart (m:ℕ)(θ:ℝ)(a:ℤ)(p:GridPoint):ℝ×ℝ:=
    (delta m*(projectionKey (2*m) θ p:ℝ)-(a:ℝ),gridX (delta m) (coarseLabel m p))

def abcChartA (m:ℕ)(θ:ℝ)(a:ℤ)(P:Finset GridPoint):Finset ℝ:=
    (P.image (abcChart m θ a)).image Prod.fst

def abcChartB (m:ℕ)(θ:ℝ)(a:ℤ)(P:Finset GridPoint):Finset ℝ:=
    (P.image (abcChart m θ a)).image Prod.snd

def abcChartG (m:ℕ)(θ:ℝ)(a:ℤ)(P:Finset GridPoint):Finset (ℝ×ℝ):=
    P.image (abcChart m θ a)

theorem abcChartA_range {m:ℕ}{θ:ℝ}{a:ℤ}{p:GridPoint}(hp:stripKey (2*m) m θ p=a):
    ∃k:ℤ,0≤k∧k<gridBase m∧(abcChart m θ a p).1=delta m*k:=by
  let k:=projectionKey (2*m) θ p-a*gridBase m
  have hFine:=R532.spFloor_error (delta_pos (2*m)) (regularProjection (2*m) θ p)
  change delta (2*m)*(projectionKey (2*m) θ p:ℝ)≤regularProjection (2*m) θ p∧
    regularProjection (2*m) θ p<delta (2*m)*((projectionKey (2*m) θ p:ℝ)+1) at hFine
  have hCoarse:=R532.spFloor_error (delta_pos m) (regularProjection (2*m) θ p)
  change delta m*(stripKey (2*m) m θ p:ℝ)≤regularProjection (2*m) θ p∧
      regularProjection (2*m) θ p<delta m*((stripKey (2*m) m θ p:ℝ)+1) at hCoarse
  rw [hp] at hCoarse
  have he:delta (2*m)*(gridBase m:ℝ)=delta m:=delta_fine_mul_base m
  have h1:(a*gridBase m:ℤ)≤projectionKey (2*m) θ p:=by
    by_contra! hbad
    have h:(projectionKey (2*m) θ p:ℝ)+1≤((a*gridBase m:ℤ):ℝ):=by exact_mod_cast (show projectionKey (2*m) θ p+1≤a*gridBase m by omega)
    have hh:=mul_le_mul_of_nonneg_left h (delta_pos (2*m)).le
    push_cast at hh
    rw [show delta (2*m)*((a:ℝ)*(gridBase m:ℝ))=delta m*(a:ℝ) by rw [←he];ring] at hh
    linarith only [hh,hFine.2,hCoarse.1]
  have h2:projectionKey (2*m) θ p<(a+1)*gridBase m:=by
    by_contra! hh
    have hh':(((a+1)*gridBase m:ℤ):ℝ)≤(projectionKey (2*m) θ p:ℝ):=by exact_mod_cast hh
    have h:=mul_le_mul_of_nonneg_left hh' (delta_pos (2*m)).le
    push_cast at h
    rw [show delta (2*m)*(((a:ℝ)+1)*(gridBase m:ℝ))=delta m*((a:ℝ)+1) by rw [←he];ring] at h
    linarith only [h,hFine.1,hCoarse.2]
  refine ⟨k,by dsimp [k];omega,by dsimp [k];rw [add_mul,one_mul] at h2;omega,?_⟩
  dsimp [abcChart,k]
  push_cast
  have h:=congrArg (fun x:ℝ=>(a:ℝ)*x) (delta_mul_base m)
  nlinarith only [h]

theorem abcChartB_range {m:ℕ}{θ:ℝ}{a:ℤ}{p:GridPoint}(hp:inBox (2*m) p):
    ∃k:ℤ,0≤k∧k<gridBase m∧(abcChart m θ a p).2=delta m*k:=by
  have h:=coarseLabel_box m hp
  exact ⟨(coarseLabel m p).1,h.1,h.2.1,rfl⟩

theorem abcChartG_subset_product {m:ℕ}{θ:ℝ}{a:ℤ}{P Q:Finset GridPoint}(hQ:Q⊆P):
    abcChartG m θ a Q⊆(abcChartA m θ a P).product (abcChartB m θ a P):=by
  intro z hz
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
  exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (hQ hp)),
    Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (hQ hp))⟩

theorem abcChartG_near_projection {m:ℕ}{θ₀ θ:ℝ}{a:ℤ}
    (hθ:|θ-θ₀|≤delta m)(P:Finset GridPoint):
    R532.spNear (delta m) 2
      ((abcChartG m θ₀ a P).image (fun z=>z.1+((θ-θ₀)/delta m)*z.2))
      (P.image (fun p=>regularProjection (2*m) θ p/delta m-a)):=by
  intro z hz
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hz
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
  refine ⟨regularProjection (2*m) θ p/delta m-a,Finset.mem_image_of_mem _ hp,?_⟩
  have hδ:=delta_pos m
  have hFloor:=R532.spFloor_error (delta_pos (2*m)) (regularProjection (2*m) θ₀ p)
  change delta (2*m)*(projectionKey (2*m) θ₀ p:ℝ)≤regularProjection (2*m) θ₀ p∧
      regularProjection (2*m) θ₀ p<delta (2*m)*((projectionKey (2*m) θ₀ p:ℝ)+1) at hFloor
  have hD:delta (2*m)=delta m*delta m:=by rw [delta_double,pow_two]
  have hE1:|delta m*(projectionKey (2*m) θ₀ p:ℝ)-regularProjection (2*m) θ₀ p/delta m|≤delta m:=by
    rw [abs_le]
    constructor <;> apply (mul_le_mul_iff_right₀ hδ).mp <;>
      field_simp [hδ.ne'] <;> rw [hD] at hFloor <;> nlinarith only [hFloor.1,hFloor.2]
  have hOff:=offsets_general m m p
  rw [show m+m=2*m by omega] at hOff
  have hE2:|((θ-θ₀)/delta m)*(gridX (delta m) (coarseLabel m p)-gridX (delta (2*m)) p)|≤delta m:=by
    rw [abs_mul,abs_div,abs_of_pos hδ]
    have h1:|θ-θ₀|/delta m≤1:=(div_le_one hδ).mpr hθ
    have h2:|gridX (delta m) (coarseLabel m p)-gridX (delta (2*m)) p|≤delta m:=by
      rw [abs_sub_comm,abs_of_nonneg hOff.1];exact hOff.2.1.le
    exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have he:(abcChart m θ₀ a p).1+((θ-θ₀)/delta m)*(abcChart m θ₀ a p).2-
      (regularProjection (2*m) θ p/delta m-a)=
      (delta m*(projectionKey (2*m) θ₀ p:ℝ)-regularProjection (2*m) θ₀ p/delta m)+
      ((θ-θ₀)/delta m)*(gridX (delta m) (coarseLabel m p)-gridX (delta (2*m)) p):=by
    simp only [abcChart,regularProjection]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (by linarith)

theorem abcChart_shifted_cover (m:ℕ)(θ:ℝ)(a:ℤ)(P:Finset GridPoint):
    R532.spN (delta m) (P.image (fun p=>regularProjection (2*m) θ p/delta m-a))=
      (projectionCells (2*m) θ P).card:=by
  have he:∀p:GridPoint,R532.spFloor (delta m) (regularProjection (2*m) θ p/delta m-a)=
      projectionKey (2*m) θ p-a*gridBase m:=by
    intro p
    have hδ:=delta_pos m
    have hD:delta (2*m)=delta m*delta m:=by rw [delta_double,pow_two]
    have hA:(a:ℝ)/delta m=(a*gridBase m:ℤ):=by
      push_cast
      field_simp [hδ.ne']
      have h:=congrArg (fun x:ℝ=>(a:ℝ)*x) (delta_mul_base m)
      nlinarith only [h]
    unfold R532.spFloor projectionKey
    rw [sub_div,div_div,hA,←hD,Int.floor_sub_intCast]
  unfold R532.spN R532.spGrid projectionCells
  rw [Finset.image_image]
  have hh:P.image (R532.spFloor (delta m) ∘ (fun p=>regularProjection (2*m) θ p/delta m-a))=
      (P.image (projectionKey (2*m) θ)).image (fun k:ℤ=>k-a*gridBase m):=by
    rw [Finset.image_image]
    exact Finset.image_congr (fun p _=>he p)
  rw [hh,Finset.card_image_of_injective _ (fun (x y:ℤ) h=>by omega)]

/-- Literal equation (4.89)/(4.92): the actual image of the points
in the thin strip, not a fictitious Cartesian projection. -/
theorem abcChart_projection_upper {m:ℕ}{θ₀ θ:ℝ}{a:ℤ}(hθ:|θ-θ₀|≤delta m)(P:Finset GridPoint):
    R532.spN (delta m)
      ((abcChartG m θ₀ a P).image (fun z=>z.1+((θ-θ₀)/delta m)*z.2))≤
      7*(projectionCells (2*m) θ P).card:=by
  have h:=R532.spNear_grid_bound (delta_pos m) (show 0≤(2:ℝ) by norm_num) (abcChartG_near_projection (a:=a) hθ P)
  rw [abcChart_shifted_cover] at h
  norm_num at h
  exact h

def localTubeNear (n:ℕ)(θ W R:ℝ)(P:Finset GridPoint)(p:GridPoint):Finset GridPoint:=
    P.filter (fun q=>|regularProjection n θ q-regularProjection n θ p|≤W*delta n∧
      gridDist (delta n) p q≤R)

theorem abcChart_same_cell_local {m:ℕ}{θ:ℝ}{a:ℤ}{p q:GridPoint}(hθ:|θ|≤1)(h:abcChart m θ a p=abcChart m θ a q):
    |regularProjection (2*m) θ q-regularProjection (2*m) θ p|≤delta (2*m)∧
      gridDist (delta (2*m)) p q≤2*delta m:=by
  have h1:=congrArg Prod.fst h
  have h2:=congrArg Prod.snd h
  change delta m*(projectionKey (2*m) θ p:ℝ)-a=delta m*(projectionKey (2*m) θ q:ℝ)-a at h1
  change gridX (delta m) (coarseLabel m p)=gridX (delta m) (coarseLabel m q) at h2
  have hKey:projectionKey (2*m) θ q=projectionKey (2*m) θ p:=by
    have he: (projectionKey (2*m) θ q:ℝ)=(projectionKey (2*m) θ p:ℝ):=
      mul_left_cancel₀ (delta_pos m).ne' (by linarith)
    exact_mod_cast he
  have hNear:=projection_key_dist hKey
  refine ⟨hNear,?_⟩
  have hp:=offsets_general m m p
  have hq:=offsets_general m m q
  rw [show m+m=2*m by omega] at hp hq
  have hX:|gridX (delta (2*m)) q-gridX (delta (2*m)) p|≤delta m:=by
    exact abs_le.mpr ⟨by linarith [hp.1,hp.2.1,hq.1,hq.2.1,h2],by linarith [hp.1,hp.2.1,hq.1,hq.2.1,h2]⟩
  have hY:|gridY (delta (2*m)) q-gridY (delta (2*m)) p|≤2*delta m:=by
    rw [show gridY (delta (2*m)) q-gridY (delta (2*m)) p=
      (regularProjection (2*m) θ q-regularProjection (2*m) θ p)-θ*(gridX (delta (2*m)) q-gridX (delta (2*m)) p) by unfold regularProjection;ring]
    have h0:=abs_sub_le (regularProjection (2*m) θ q-regularProjection (2*m) θ p) 0 (θ*(gridX (delta (2*m)) q-gridX (delta (2*m)) p))
    simp only [sub_zero,zero_sub,abs_neg,abs_mul] at h0
    apply h0.trans
    have hh:=mul_le_mul hθ hX (abs_nonneg _) (by norm_num : 0≤(1:ℝ))
    have hd:=delta_add_le_right m m
    rw [show m+m=2*m by omega] at hd
    linarith
  rw [gridDist_symm]
  exact max_le (hX.trans (by linarith [delta_pos m])) hY

/-- Every anisotropic projected label has at most the literal local
thin-tube multiplicity of a point in that label. This is the actual
graph-mass counting inequality for (4.88). -/
theorem abcChart_card_lower {m:ℕ}{θ:ℝ}{a:ℤ}{P Q:Finset GridPoint}{R:ℝ}
    (hθ:|θ|≤1)(hQ:Q⊆P)(hR:0 < R)
    (hLocal:∀p∈Q,((localTubeNear (2*m) θ 1 (2*delta m) P p).card:ℝ)≤R):
    (Q.card:ℝ)/R≤(abcChartG m θ a Q).card:=by
  have hFiber:∀z∈abcChartG m θ a Q,((Q.filter (fun p=>abcChart m θ a p=z)).card:ℝ)≤R:=by
    intro z hz
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
    have hsub:Q.filter (fun q=>abcChart m θ a q=abcChart m θ a p)⊆localTubeNear (2*m) θ 1 (2*delta m) P p:=by
      intro q hq
      obtain ⟨hqQ,hqe⟩:=Finset.mem_filter.mp hq
      have hh:=abcChart_same_cell_local hθ hqe.symm
      exact Finset.mem_filter.mpr ⟨hQ hqQ,by simpa using hh⟩
    exact (by exact_mod_cast Finset.card_le_card hsub : ((Q.filter (fun q=>abcChart m θ a q=abcChart m θ a p)).card:ℝ)≤
      (localTubeNear (2*m) θ 1 (2*delta m) P p).card).trans (hLocal p hp)
  apply (div_le_iff₀ hR).mpr
  rw [Finset.card_eq_sum_card_image (abcChart m θ a) Q,Nat.cast_sum]
  exact (Finset.sum_le_sum hFiber).trans_eq (by simp [abcChartG,nsmul_eq_mul])

end
end R532.OS23
