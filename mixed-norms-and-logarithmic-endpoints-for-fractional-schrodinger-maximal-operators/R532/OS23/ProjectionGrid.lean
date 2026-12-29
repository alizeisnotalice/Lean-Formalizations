module
public import R532.OS29.BranchPad
public import R532.ActualSPGridAlgebra

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

/-- Physical affine projection, with vertical coordinate used as
the intercept variable on the dual tube parameter family. -/
def regularProjection (n:ℕ)(θ:ℝ)(p:GridPoint):ℝ:=
    θ*gridX (delta n) p+gridY (delta n) p

def projectionKey (n:ℕ)(θ:ℝ)(p:GridPoint):ℤ:=
    ⌊regularProjection n θ p/delta n⌋

def projectionCells (n:ℕ)(θ:ℝ)(P:Finset GridPoint):Finset ℤ:=
    P.image (projectionKey n θ)

def projectionFiber (n:ℕ)(θ:ℝ)(P:Finset GridPoint)(a:ℤ):Finset GridPoint:=
    P.filter (fun p=>projectionKey n θ p=a)

def projectionRealSet (n:ℕ)(θ:ℝ)(P:Finset GridPoint):Finset ℝ:=
    P.image (regularProjection n θ)

theorem projectionCells_spN (n:ℕ)(θ:ℝ)(P:Finset GridPoint):
    R532.spN (delta n) (projectionRealSet n θ P)=(projectionCells n θ P).card:=by
  simp [R532.spN,R532.spGrid,R532.spFloor,projectionRealSet,projectionCells,projectionKey,Finset.image_image,Function.comp_def]
  rfl

theorem projection_key_dist {n:ℕ}{θ:ℝ}{p q:GridPoint}(h:projectionKey n θ p=projectionKey n θ q):
    |regularProjection n θ p-regularProjection n θ q|≤delta n:=by
  have hp1:=Int.floor_le (regularProjection n θ p/delta n)
  have hp2:=Int.lt_floor_add_one (regularProjection n θ p/delta n)
  have hq1:=Int.floor_le (regularProjection n θ q/delta n)
  have hq2:=Int.lt_floor_add_one (regularProjection n θ q/delta n)
  unfold projectionKey at h
  rw [h] at hp1 hp2
  have hp:= (abs_le.mpr (show -(1:ℝ) ≤ regularProjection n θ p/delta n-regularProjection n θ q/delta n∧
      regularProjection n θ p/delta n-regularProjection n θ q/delta n≤1 by constructor <;> linarith))
  rw [←sub_div,abs_div,abs_of_pos (delta_pos n)] at hp
  simpa only [one_mul] using (div_le_iff₀ (delta_pos n)).mp hp

theorem projection_diff_lipschitz {n:ℕ}{θ:ℝ}(hθ:|θ|≤1)(p q:GridPoint):
    |regularProjection n θ p-regularProjection n θ q|≤2*gridDist (delta n) p q:=by
  unfold regularProjection
  rw [show θ*gridX (delta n) p+gridY (delta n) p-(θ*gridX (delta n) q+gridY (delta n) q)=
      θ*(gridX (delta n) p-gridX (delta n) q)+(gridY (delta n) p-gridY (delta n) q) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  calc
    _ ≤ 1*|gridX (delta n) p-gridX (delta n) q|+|gridY (delta n) p-gridY (delta n) q|:=by gcongr
    _ ≤ _:=by
      unfold gridDist
      linarith [le_max_left |gridX (delta n) p-gridX (delta n) q| |gridY (delta n) p-gridY (delta n) q|,
        le_max_right |gridX (delta n) p-gridX (delta n) q| |gridY (delta n) p-gridY (delta n) q|]

theorem projection_partition (n:ℕ)(θ:ℝ)(P:Finset GridPoint):
    P.card=∑a∈projectionCells n θ P,(projectionFiber n θ P a).card:=by
  exact Finset.card_eq_sum_card_image (projectionKey n θ) P

/-- Literal fine tube through a point, not an assigned multiplicity. -/
def projectionNear (n:ℕ)(θ W:ℝ)(P:Finset GridPoint)(p:GridPoint):Finset GridPoint:=
    P.filter (fun q=>|regularProjection n θ q-regularProjection n θ p|≤W*delta n)

def projectionHigh (n:ℕ)(θ W M:ℝ)(P:Finset GridPoint):Finset GridPoint:=
    P.filter (fun p=>M≤(projectionNear n θ W P p).card)

theorem projection_fiber_subset_near {n:ℕ}{θ W:ℝ}{P:Finset GridPoint}{p:GridPoint}
    (hW:1 ≤ W):projectionFiber n θ P (projectionKey n θ p)⊆projectionNear n θ W P p:=by
  intro q hq
  obtain ⟨hqP,hqeq⟩:=Finset.mem_filter.mp hq
  exact Finset.mem_filter.mpr ⟨hqP,(projection_key_dist hqeq).trans (by nlinarith [delta_pos n])⟩

theorem projection_fiber_card_of_good {n:ℕ}{θ W M:ℝ}{P Q:Finset GridPoint}(hQ:Q⊆P)(hW:1 ≤ W)
    (hGood:∀p∈Q,p∉projectionHigh n θ W M P):
    ∀a∈projectionCells n θ Q,((projectionFiber n θ Q a).card:ℝ)≤M:=by
  intro a ha
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp ha
  have hh: (projectionNear n θ W P p).card < M:=by
    have hg:=hGood p hp
    simp only [projectionHigh,Finset.mem_filter,hQ hp,true_and,not_le] at hg
    exact hg
  have hsub:projectionFiber n θ Q (projectionKey n θ p)⊆projectionFiber n θ P (projectionKey n θ p):=
    Finset.filter_subset_filter _ hQ
  exact (by exact_mod_cast Finset.card_le_card (hsub.trans (projection_fiber_subset_near hW)) :
    ((projectionFiber n θ Q (projectionKey n θ p)).card:ℝ)≤(projectionNear n θ W P p).card).trans hh.le

/-- Precise dense-subset consequence of a sparse high-multiplicity
set, the last counting step in OS23 Corollary 4.9. -/
theorem projection_dense_lower {n:ℕ}{θ W M η:ℝ}{P Q:Finset GridPoint}(hW:1 ≤ W)(hM:0 < M)(hη:0 ≤ η)
    (hQ:Q⊆P)(hMass:η*P.card≤Q.card)
    (hHigh:((projectionHigh n θ W M P).card:ℝ)≤η/2*P.card):
    η/2*P.card/M ≤ (projectionCells n θ Q).card:=by
  let G:=Q\projectionHigh n θ W M P
  have hG:G⊆Q:=Finset.sdiff_subset
  have hGC:η/2*P.card≤G.card:=by
    have hh:Q.card ≤ G.card+(projectionHigh n θ W M P).card:=by
      dsimp [G]
      have he:=Finset.card_sdiff_add_card_inter Q (projectionHigh n θ W M P)
      have hm:=Finset.card_le_card (Finset.inter_subset_right : Q∩projectionHigh n θ W M P⊆projectionHigh n θ W M P)
      omega
    have hh':(Q.card:ℝ)≤G.card+(projectionHigh n θ W M P).card:=by exact_mod_cast hh
    linarith
  have hEach:=projection_fiber_card_of_good (hG.trans hQ) hW (fun p hp=>(Finset.mem_sdiff.mp hp).2)
  have hSum:(G.card:ℝ)≤M*(projectionCells n θ G).card:=by
    rw [projection_partition n θ G,Nat.cast_sum]
    exact (Finset.sum_le_sum hEach).trans_eq (by simp [mul_comm])
  apply (div_le_iff₀ hM).2
  exact hGC.trans (hSum.trans (by
    have h:=mul_le_mul_of_nonneg_left (show ((projectionCells n θ G).card:ℝ)≤(projectionCells n θ Q).card by
      exact_mod_cast Finset.card_le_card (Finset.image_subset_image hG)) hM.le
    simpa [mul_comm] using h))

end
end R532.OS23
