module
public import R532.ActualWWGlobalCFJLZRowCounts

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 6000000

def wwCFJLZAllCells {α:Type*}(N:ℕ)(κ:ℝ)(T:Finset (ℝ×ℝ))(v:α → ℝ)(a:α):Finset TubeLabel:=
  T.image (fun z=>wwCFJLZGridTube N κ z (v a))

theorem wwCFJLZ_union_label_count {α:Type*}[DecidableEq α](N:ℕ){κ δ F:ℝ}(hκ:0<κ)(hδ:0<δ)
    (hdlo:κ*δ/16 ≤ delta N)(hF:1 ≤ F)
    (T:Finset (ℝ×ℝ))(A:Finset α)(v b:α → ℝ)(L:(ℝ×ℝ) → Finset α)
    (hLA:∀z ∈ T,L z⊆A)(hInc:∀z ∈ T,∀a ∈ L z,|z.1-z.2*v a-b a| ≤ F*δ):
    (((T.biUnion (fun z=>wwCFJLZRow N κ z v (L z))).card):ℝ) ≤ 35*F*A.card:=by
  let d:=delta N
  let V(a:α):Finset TubeLabel:=(T.filter (fun z=>a ∈ L z)).image (fun z=>wwCFJLZGridTube N κ z (v a))
  have hPer:∀a ∈ A,((V a).card:ℝ) ≤ 35*F:=by
    intro a ha
    let U:=(V a).image Prod.snd
    have hInj:Set.InjOn Prod.snd (↑(V a):Set TubeLabel):=by
      intro p hp q hq he
      obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hp
      obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hq
      exact Prod.ext rfl he
    have hCount:=integer_interval_count d (delta_pos N) (κ*b a) (κ*F*δ+d) (by positivity [show 0 ≤ F by linarith,delta_pos N]) U (by
      intro j hj
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hj
      obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hp
      obtain ⟨hzT,hza⟩:=Finset.mem_filter.mp hz
      have H:=wwCFJLZTube_round N κ (v a) z
      have H':=hInc z hzT a hza
      change |gridY d (wwCFJLZGridTube N κ z (v a))-κ*b a| ≤ κ*F*δ+d
      apply abs_le.mpr
      have HL:=mul_le_mul_of_nonneg_left (abs_le.mp H').1 hκ.le
      have HU:=mul_le_mul_of_nonneg_left (abs_le.mp H').2 hκ.le
      constructor <;> linarith [H.2.2.1,H.2.2.2,HL,HU])
    have hScale:2*(κ*F*δ+d)/d+1 ≤ 35*F:=by
      have H:κ*δ ≤16*d:=by linarith
      have HF:=mul_le_mul_of_nonneg_right H (show 0 ≤ F by linarith)
      have HH:(35*F-1)*d ≥ 2*(κ*F*δ+d):=by nlinarith [mul_le_mul_of_nonneg_right hF (delta_pos N).le]
      have H':2*(κ*F*δ+d)/d ≤35*F-1:=(div_le_iff₀ (delta_pos N)).mpr HH
      linarith
    rw [show U.card=(V a).card from Finset.card_image_of_injOn hInj] at hCount
    exact hCount.trans hScale
  have hSub:T.biUnion (fun z=>wwCFJLZRow N κ z v (L z))⊆A.biUnion V:=by
    intro p hp
    obtain ⟨z,hz,hp⟩:=Finset.mem_biUnion.mp hp
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hp
    exact Finset.mem_biUnion.mpr ⟨a,hLA z hz ha,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hz,ha⟩)⟩
  calc
    _ ≤ ((A.biUnion V).card:ℝ):=by exact_mod_cast Finset.card_le_card hSub
    _ ≤ ∑a∈A,((V a).card:ℝ):=by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑a∈A,35*F:=Finset.sum_le_sum hPer
    _=_:=by simp [mul_comm]

end
end R532.OS29
