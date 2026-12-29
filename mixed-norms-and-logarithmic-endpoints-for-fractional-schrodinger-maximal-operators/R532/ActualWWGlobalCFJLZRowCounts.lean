module
public import R532.ActualWWGlobalCFJLZPointKT
public import R532.ActualWWGlobalCFJLZWindow

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 6000000

def wwCFJLZRow {α:Type*}(N:ℕ)(κ:ℝ)(z:ℝ×ℝ)(v:α → ℝ)(L:Finset α):Finset TubeLabel:=
  L.image (fun a=>wwCFJLZGridTube N κ z (v a))

theorem wwCFJLZ_window_preimage {α:Type*}(N:ℕ){κ δ:ℝ}(hκ:0<κ)(hδ:0<δ)(hdlo:κ*δ/16 ≤ delta N)
    (z:ℝ×ℝ)(v:α → ℝ)(L:Finset α)(a r:ℝ)(hr:delta N ≤ r):
    ∃lo hi:ℝ,δ ≤ hi-lo ∧ hi-lo ≤ 18*r/κ ∧
      (wwGlobalHorizontalWindow (delta N) (wwCFJLZRow N κ z v L) a r).card ≤
        (L.filter (fun l=>v l ∈ Icc lo hi)).card:=by
  let lo:ℝ:=(a-r)/(2*κ)
  let hi:ℝ:=(a+2*r)/(2*κ)+δ
  have hR:0<r:=(delta_pos N).trans_le hr
  have hWidth:hi-lo=3*r/(2*κ)+δ:=by unfold lo hi;ring
  refine ⟨lo,hi,?_,?_,?_⟩
  · rw [hWidth]; have H:0 ≤ 3*r/(2*κ):=by positivity
    linarith
  · rw [hWidth]
    have H:κ*δ ≤ 16*r:=by linarith
    apply (le_div_iff₀ hκ).mpr
    field_simp [hκ.ne']
    nlinarith
  · let U:=wwGlobalHorizontalWindow (delta N) (wwCFJLZRow N κ z v L) a r
    let S:=L.filter (fun l=>v l ∈ Icc lo hi)
    have hSub:U⊆S.image (fun l=>wwCFJLZGridTube N κ z (v l)):=by
      intro T hT
      obtain ⟨hTL,hTd⟩:=Finset.mem_filter.mp hT
      obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp hTL
      have hT':=wwCFJLZTube_round N κ (v l) z
      refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hl,?_⟩)
      constructor
      · unfold lo;apply (div_le_iff₀ (show 0<2*κ by positivity)).mpr
        linarith [(abs_le.mp hTd).1,hT'.1]
      · unfold hi
        have hH:2*κ*v l ≤ a+2*r:=by linarith [(abs_le.mp hTd).2,hT'.2.1,hr]
        have hHv: v l ≤ (a+2*r)/(2*κ):=(le_div_iff₀ (show 0<2*κ by positivity)).mpr (by linarith)
        linarith
    exact (Finset.card_le_card hSub).trans Finset.card_image_le

theorem wwCFJLZ_row_absolute {α:Type*}(N:ℕ){κ δ β B V:ℝ}(hκ:0<κ)(hδ:0<δ)(hδ1:δ ≤ 1)
    (hdlo:κ*δ/16 ≤ delta N)(hdhi:delta N ≤ κ*δ/8)(hβ:0 ≤ β)(hβ1:β ≤ 1)(hB:0 ≤ B)(hV:0 ≤ V)
    (z:ℝ×ℝ)(v:α → ℝ)(L:Finset α)(hVb:∀l ∈ L,|v l| ≤ V)
    (hCount:∀a b:ℝ,δ ≤ b-a → b-a ≤ 1 → ((L.filter (fun l=>v l ∈ Icc a b)).card:ℝ) ≤ B*((b-a)/δ)^β):
    ∀a r:ℝ,delta N ≤ r → ((wwGlobalHorizontalWindow (delta N) (wwCFJLZRow N κ z v L) a r).card:ℝ) ≤
      3*(⌈2*V⌉₊+1:ℝ)*B*(r/delta N)^β:=by
  intro a r hr
  obtain ⟨lo,hi,hWlo,hWhi,hCard⟩:=wwCFJLZ_window_preimage N hκ hδ hdlo z v L a r hr
  have hC:=cfjlzSlope_interval_all hδ hδ1 hβ hB hV v L hVb hCount lo hi hWlo
  obtain hd:=delta_pos N
  have hr0:=hd.trans_le hr
  have hScale:(hi-lo)/δ ≤ 3*(r/delta N):=by
    apply (div_le_iff₀ hδ).mpr
    calc
      _ ≤ 18*r/κ:=hWhi
      _ ≤ _:=by
        have H:18*delta N ≤ 3*κ*δ:=by nlinarith [hdhi,mul_pos hκ hδ]
        have H':18/κ ≤ 3*δ/delta N:=by
          apply (div_le_div_iff₀ hκ hd).mpr
          linarith
        calc
          _=(18/κ)*r:=by ring
          _ ≤ (3*δ/delta N)*r:=mul_le_mul_of_nonneg_right H' hr0.le
          _=_:=by ring
  have hPow:((hi-lo)/δ)^β ≤ 3*(r/delta N)^β:=by
    calc
      _ ≤ (3*(r/delta N))^β:=Real.rpow_le_rpow (by positivity [hδ.le.trans hWlo]) hScale hβ
      _ ≤ _:=by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ1).trans_eq (Real.rpow_one _)
  exact (by exact_mod_cast hCard : (_:ℝ) ≤ _).trans (hC.trans
    (by calc
      _ ≤ (⌈2*V⌉₊+1:ℝ)*B*(3*(r/delta N)^β):=mul_le_mul_of_nonneg_left hPow (by positivity)
      _=_:=by ring))

theorem wwCFJLZ_row_relative {α:Type*}(N:ℕ){κ δ η:ℝ}(hκ:0<κ)(hδ:0<δ)(hδ1:δ ≤ 1)(hη:0 ≤ η)
    (hdlo:κ*δ/16 ≤ delta N)(hdhi:delta N ≤ κ*δ/8)
    (z:ℝ×ℝ)(v:α → ℝ)(L:Finset α)
    (hSep:∀a ∈ L,∀b ∈ L,a≠b → 10*δ ≤ |v a-v b|)
    (hCount:∀a b:ℝ,δ ≤ b-a → b-a ≤ 1 → ((L.filter (fun l=>v l ∈ Icc a b)).card:ℝ) ≤
      (L.card:ℝ)*δ^(-η^3)*(b-a)^η):
    ∀a r:ℝ,delta N ≤ r → ((wwGlobalHorizontalWindow (delta N) (wwCFJLZRow N κ z v L) a r).card:ℝ) ≤
      ((wwCFJLZRow N κ z v L).card:ℝ)*δ^(-η^3)*(18/κ)^η*r^η:=by
  intro a r hr
  obtain ⟨lo,hi,hWlo,hWhi,hCard⟩:=wwCFJLZ_window_preimage N hκ hδ hdlo z v L a r hr
  have hR:0<r:=(delta_pos N).trans_le hr
  have hE:(18*r/κ)^η=(18/κ)^η*r^η:=by
    rw [show 18*r/κ=(18/κ)*r by ring,Real.mul_rpow (by positivity) hR.le]
  have hRow:(wwCFJLZRow N κ z v L).card=L.card:=Finset.card_image_of_injOn (wwCFJLZGridTube_inj N hκ hδ hdhi z v L hSep)
  rw [hRow]
  by_cases hW:hi-lo ≤ 1
  · have H:=hCount lo hi hWlo hW
    have HP:=Real.rpow_le_rpow (hδ.le.trans hWlo) hWhi hη
    rw [hE] at HP
    exact (by exact_mod_cast hCard : (_:ℝ) ≤ _).trans (H.trans (by
      convert mul_le_mul_of_nonneg_left HP (show 0 ≤ (L.card:ℝ)*δ^(-η^3) by positivity) using 1 <;> ring))
  · have hP:1 ≤ (18*r/κ)^η:=Real.one_le_rpow (by linarith) hη
    have hD:1 ≤ δ^(-η^3):=Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (neg_nonpos.mpr (by positivity))
    rw [hE] at hP
    calc
      _ ≤ (L.card:ℝ):=by exact_mod_cast hCard.trans (Finset.card_filter_le _ _)
      _ ≤ _:=by
        calc
          _ ≤ (L.card:ℝ)*δ^(-η^3):=le_mul_of_one_le_right (by positivity) hD
          _ ≤ _:=by
            convert le_mul_of_one_le_right (show 0 ≤ (L.card:ℝ)*δ^(-η^3) by positivity) hP using 1 <;> ring

end
end R532.OS29
