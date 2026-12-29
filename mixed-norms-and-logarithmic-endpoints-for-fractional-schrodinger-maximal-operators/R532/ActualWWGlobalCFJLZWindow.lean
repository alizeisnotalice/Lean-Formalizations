module
public import R532.ActualWWGlobalDyadicInterval
public import R532.ActualWWGlobalCoarseRows

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 5000000

def wwGlobalHorizontalWindow (d:ℝ)(Y:Finset TubeLabel)(a r:ℝ):Finset TubeLabel:=
  Y.filter (fun T=>|gridX d T-a| ≤ r)

/-- A single actual dyadic window of maximal relative β-density.
Every smaller window has true relative β-NC in the chosen window.
There is no branching-profile or uniform-shade assumption. -/
theorem wwGlobal_density_window (N:ℕ)(Y:Finset TubeLabel)(hY:Y.Nonempty){β:ℝ}(hβ:0 ≤ β)(hβ1:β ≤ 1)
    (hSlope:∀T ∈ Y,|gridX (delta N) T| ≤ 1):
    ∃n ≤ N,∃a:ℝ,∃W⊆Y,W.Nonempty∧
      W=wwGlobalHorizontalWindow (delta N) Y a (delta n)∧
      (Y.card:ℝ)*(delta n)^β ≤ W.card∧
      ∀b r:ℝ,delta N ≤ r → ((wwGlobalHorizontalWindow (delta N) W b r).card:ℝ) ≤ 4*(r/delta n)^β*W.card:=by
  let d:=delta N
  have hd:0<d:=delta_pos _
  let C:Finset ℝ:=insert 0 (Y.image (gridX d))
  let J:=C.product (Finset.range (N+1))
  have hZero:(0,0) ∈ J:=Finset.mem_product.mpr ⟨Finset.mem_insert_self _ _,Finset.mem_range.mpr (by omega)⟩
  let score:=fun z:ℝ×ℕ=>((wwGlobalHorizontalWindow d Y z.1 (delta z.2)).card:ℝ)/(delta z.2)^β
  obtain ⟨z,hz,hMax⟩:=Finset.exists_max_image J score ⟨_,hZero⟩
  obtain ⟨a,n⟩:=z
  have ha:a ∈ C:=(Finset.mem_product.mp hz).1
  have hn:n ≤ N:=Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hz).2)
  let R:=delta n
  have hR:0<R:=delta_pos _
  let W:=wwGlobalHorizontalWindow d Y a R
  have hFull:wwGlobalHorizontalWindow d Y 0 (delta 0)=Y:=by
    unfold wwGlobalHorizontalWindow
    apply Finset.filter_true_of_mem
    intro T hT
    have H:delta 0=1:=by norm_num [delta]
    rw [H,sub_zero];exact hSlope T hT
  have hM:=hMax (0,0) hZero
  have hMS:(Y.card:ℝ) ≤ (W.card:ℝ)/R^β:=by
    change (score (0,0)) ≤ (W.card:ℝ)/R^β at hM
    unfold score at hM
    dsimp at hM
    rw [hFull,show delta 0=1 by norm_num [delta],Real.one_rpow,div_one] at hM
    exact hM
  have hMW:(Y.card:ℝ)*R^β ≤ W.card:=(le_div_iff₀ (Real.rpow_pos_of_pos hR _)).mp hMS
  have hW0:W.Nonempty:=by
    apply Finset.card_pos.mp
    have H:0<(Y.card:ℝ):=by exact_mod_cast hY.card_pos
    exact_mod_cast (mul_pos H (Real.rpow_pos_of_pos hR _)).trans_le hMW
  refine ⟨n,hn,a,W,Finset.filter_subset _ _,hW0,rfl,hMW,?_⟩
  intro b r hr
  have hr0:0<r:=hd.trans_le hr
  let U:=wwGlobalHorizontalWindow d W b r
  have hUsub:U⊆Y:=(Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  by_cases hr1:2*r ≤ 1
  · by_cases hU:U.Nonempty
    · obtain ⟨T,hT⟩:=hU
      have hT':T ∈ Y:=hUsub hT
      have hCenter:gridX d T ∈ C:=Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hT')
      obtain ⟨k,hk,hkr,hkr2⟩:=wwGlobal_dyadic_width_select N (r:=2*r) (by linarith) hr1
      let m:=N-k
      have hm:m ≤ N:=Nat.sub_le _ _
      have hR':delta m=d*(2:ℝ)^k:=(wwGlobalDyadicWidth hk).symm
      have hWidth:2*r ≤ delta m∧delta m ≤ 4*r:=by rw [hR'];constructor <;> linarith
      let V:=wwGlobalHorizontalWindow d Y (gridX d T) (delta m)
      have hUV:U⊆V:=by
        intro S hS
        have hS':S ∈ Y:=hUsub hS
        have h1:|gridX d S-b| ≤ r:=(Finset.mem_filter.mp hS).2
        have h2:|gridX d T-b| ≤ r:=(Finset.mem_filter.mp hT).2
        have H:=abs_sub_le (gridX d S) b (gridX d T)
        rw [abs_sub_comm b (gridX d T)] at H
        exact Finset.mem_filter.mpr ⟨hS',by linarith [H,hWidth.1]⟩
      have hBound:=hMax (gridX d T,m) (Finset.mem_product.mpr ⟨hCenter,Finset.mem_range.mpr (by omega)⟩)
      have hScore:(V.card:ℝ)/(delta m)^β ≤ (W.card:ℝ)/R^β:=hBound
      have hPow:(delta m/R)^β ≤ 4*(r/R)^β:=by
        calc
          _ ≤ (4*r/R)^β:=Real.rpow_le_rpow (by positivity [delta_pos m]) (div_le_div_of_nonneg_right hWidth.2 hR.le) hβ
          _ ≤ _:=by
            rw [mul_div_assoc,Real.mul_rpow (by norm_num) (by positivity)]
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
            have H:=Real.rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ) ≤ 4) hβ1
            rwa [Real.rpow_one] at H
      have hV:(V.card:ℝ) ≤ (delta m/R)^β*W.card:=by
        have H:=(div_le_iff₀ (Real.rpow_pos_of_pos (delta_pos m) _)).mp hScore
        rw [Real.div_rpow (delta_pos m).le hR.le]
        exact H.trans_eq (by ring)
      exact (by exact_mod_cast Finset.card_le_card hUV : (U.card:ℝ) ≤ _).trans (hV.trans (mul_le_mul_of_nonneg_right hPow (Nat.cast_nonneg _)))
    · change (U.card:ℝ)≤_
      rw [show U=∅ from Finset.not_nonempty_iff_eq_empty.mp hU]
      simp;positivity
  · have hrHalf:1 ≤ 2*r:=by linarith
    have hPow:(1/R)^β ≤ 2*(r/R)^β:=by
      calc
        _ ≤ (2*r/R)^β:=Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hrHalf hR.le) hβ
        _ ≤ _:=by
          rw [mul_div_assoc,Real.mul_rpow (by norm_num) (by positivity)]
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
          have H:=Real.rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ) ≤ 2) hβ1
          rwa [Real.rpow_one] at H
    have HM:(Y.card:ℝ) ≤ (1/R)^β*W.card:=by
      rw [Real.div_rpow (by norm_num) hR.le,Real.one_rpow]
      exact hMS.trans_eq (by ring)
    calc
      (U.card:ℝ) ≤ (Y.card:ℝ):=by exact_mod_cast Finset.card_le_card hUsub
      _ ≤ (1/R)^β*W.card:=HM
      _ ≤ (2*(r/R)^β)*W.card:=mul_le_mul_of_nonneg_right hPow (Nat.cast_nonneg _)
      _ ≤ 4*(r/R)^β*W.card:=by nlinarith [show 0 ≤ (r/R)^β*W.card by positivity]

/-- The original two-ends relative bound forces the maximal-density
window scale to stay true macroscopically large. -/
theorem wwGlobal_density_window_radius {δ η β C R M W:ℝ}
    (hδ:0<δ)(hδ1:δ ≤ 1)(hη:0<η)(hβ:0 ≤ β)(hGap:β<η-η^2)
    (hC:0<C)(hR:0<R)(hR1:R ≤ 1)(hM:0<M)
    (hUpper:W ≤ C*M*δ^(-η^3)*R^η)(hLower:M*R^β ≤ W)
    (hSmall:C*δ^(η*(η-β)-η^3)<1):
    δ^η ≤ R:=by
  by_contra! h
  have hpow:R^(η-β) ≤ (δ^η)^(η-β):=Real.rpow_le_rpow hR.le h.le (by linarith [sq_nonneg η])
  rw [←Real.rpow_mul hδ.le] at hpow
  have H:1 ≤ C*δ^(-η^3)*R^(η-β):=by
    have H':M*R^β ≤ C*M*δ^(-η^3)*R^η:=hLower.trans hUpper
    rw [Real.rpow_sub hR]
    rw [←mul_div_assoc]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hR β)).mpr
    have H'':R^β≤C*δ^(-η^3)*R^η:=by exact (le_of_mul_le_mul_left (show M*R^β≤M*(C*δ^(-η^3)*R^η) by convert H' using 1 <;> ring) hM)
    simpa using H''
  have H':C*δ^(-η^3)*R^(η-β) ≤ C*δ^(-η^3)*δ^(η*(η-β)):=mul_le_mul_of_nonneg_left hpow (by positivity)
  rw [show C*δ^(-η^3)*δ^(η*(η-β))=C*(δ^(-η^3)*δ^(η*(η-β))) by ring,←Real.rpow_add hδ,show -η^3+η*(η-β)=η*(η-β)-η^3 by ring] at H'
  exact (not_lt_of_ge (H.trans H')) hSmall

end
end R532.OS29
