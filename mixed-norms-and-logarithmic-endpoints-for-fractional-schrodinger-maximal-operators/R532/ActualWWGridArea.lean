module
public import R532.ActualWWDiskShade

@[expose] public section
namespace R532
open Set Finset Filter MeasureTheory Metric
open scoped Classical Topology BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 4000000

def wwPlaneCell (δ:ℝ)(p:ℤ×ℤ)(w:ℂ):Prop:=
  δ*(p.1:ℝ) ≤ w.re∧w.re < δ*((p.1:ℝ)+1)∧
  δ*(p.2:ℝ) ≤ w.im∧w.im < δ*((p.2:ℝ)+1)

def wwPlaneColor (p:ℤ×ℤ):ℤ×ℤ:=(p.1%3,p.2%3)

theorem wwPlaneColor_bound (U:Finset (ℤ×ℤ)):(U.image wwPlaneColor).card ≤ 9:=by
  let Q:=(Finset.Icc (0:ℤ) 2).product (Finset.Icc (0:ℤ) 2)
  have hSub:U.image wwPlaneColor⊆Q:=by
    intro z hz
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨Int.emod_nonneg _ (by norm_num),by have H:=Int.emod_lt_of_pos p.1 (by norm_num : (0:ℤ) < 3);change p.1%3 ≤ 2;omega⟩,
      Finset.mem_Icc.mpr ⟨Int.emod_nonneg _ (by norm_num),by have H:=Int.emod_lt_of_pos p.2 (by norm_num : (0:ℤ) < 3);change p.2%3 ≤ 2;omega⟩⟩
  exact (Finset.card_le_card hSub).trans (by simp [Q,Finset.card_product,Int.card_Icc])

theorem wwPlane_sameColor_sep {δ:ℝ}(hδ:0 < δ){p q:ℤ×ℤ}{z w:ℂ}
    (hColor:wwPlaneColor p=wwPlaneColor q)(hpq:p≠q)
    (hz:wwPlaneCell δ p z)(hw:wwPlaneCell δ q w):
    2*δ ≤ dist z w:=by
  have h1:p.1%3=q.1%3:=congrArg Prod.fst hColor
  have h2:p.2%3=q.2%3:=congrArg Prod.snd hColor
  have hA:=Int.emod_add_mul_ediv p.1 3
  have hB:=Int.emod_add_mul_ediv q.1 3
  have hC:=Int.emod_add_mul_ediv p.2 3
  have hD:=Int.emod_add_mul_ediv q.2 3
  have H:(p.1+3 ≤ q.1∨q.1+3 ≤ p.1)∨(p.2+3 ≤ q.2∨q.2+3 ≤ p.2):=by
    by_contra! hBad
    have Hp:p.1=q.1:=by omega
    have Hq:p.2=q.2:=by omega
    exact hpq (Prod.ext Hp Hq)
  rw [dist_eq_norm]
  rcases H with h|h
  · apply le_trans _ (Complex.abs_re_le_norm (z-w))
    rw [Complex.sub_re]
    rcases h with h|h
    · have H:((p.1:ℝ)+3) ≤ q.1:=by exact_mod_cast h
      have H':δ*((p.1:ℝ)+3) ≤ δ*q.1:=mul_le_mul_of_nonneg_left H hδ.le
      have H'':2*δ ≤ w.re-z.re:=by linarith [hz.2.1,hw.1]
      rw [abs_sub_comm]
      exact H''.trans (le_abs_self _)
    · have H:((q.1:ℝ)+3) ≤ p.1:=by exact_mod_cast h
      have H':δ*((q.1:ℝ)+3) ≤ δ*p.1:=mul_le_mul_of_nonneg_left H hδ.le
      exact (show 2*δ ≤ z.re-w.re by linarith [hz.1,hw.2.1]).trans (le_abs_self _)
  · apply le_trans _ (Complex.abs_im_le_norm (z-w))
    rw [Complex.sub_im]
    rcases h with h|h
    · have H:((p.2:ℝ)+3) ≤ q.2:=by exact_mod_cast h
      have H':δ*((p.2:ℝ)+3) ≤ δ*q.2:=mul_le_mul_of_nonneg_left H hδ.le
      rw [abs_sub_comm]
      exact (show 2*δ ≤ w.im-z.im by linarith [hz.2.2.2,hw.2.2.1]).trans (le_abs_self _)
    · have H:((q.2:ℝ)+3) ≤ p.2:=by exact_mod_cast h
      have H':δ*((q.2:ℝ)+3) ≤ δ*p.2:=mul_le_mul_of_nonneg_left H hδ.le
      exact (show 2*δ ≤ z.im-w.im by linarith [hz.2.2.1,hw.2.2.2]).trans (le_abs_self _)

/-- Real area lower bound for actual occupied physical grid cells.
No artificial occupation metric: each label carries an actual disk
contained in the measured union. -/
theorem ww_actual_grid_area_lower {δ:ℝ}(hδ:0 < δ)(U:Finset (ℤ×ℤ))(w:(ℤ×ℤ) → ℂ)
    (hW:∀p∈U,wwPlaneCell δ p (w p))
    (E:Set ℂ)(hE:(volume:Measure ℂ) E≠⊤)
    (hDisk:∀p∈U,ball (w p) δ⊆E):
    Real.pi*δ^2*(U.card:ℝ)/9 ≤ (volume:Measure ℂ).real E:=by
  by_cases hU:U.Nonempty
  · let Q:=U.image wwPlaneColor
    let n:=fun c=> (U.filter (fun p=> wwPlaneColor p=c)).card
    obtain ⟨c,hc,hMax⟩:=Finset.exists_max_image Q n (hU.image _)
    let V:=U.filter (fun p=> wwPlaneColor p=c)
    have hMass:U.card ≤ 9*V.card:=by
      rw [Finset.card_eq_sum_card_image wwPlaneColor U]
      calc
        _ ≤ ∑i∈Q,V.card:=Finset.sum_le_sum hMax
        _=Q.card*V.card:=by simp
        _ ≤ _:=Nat.mul_le_mul_right _ (wwPlaneColor_bound U)
    have hV:V⊆U:=Finset.filter_subset _ _
    have hSep:∀p∈V,∀q∈V,p≠q → 2*δ ≤ dist (w p) (w q):=by
      intro p hp q hq hpq
      exact wwPlane_sameColor_sep hδ ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) hpq (hW p (hV hp)) (hW q (hV hq))
    have hDisj:∀p∈V,∀q∈V,p≠q → Disjoint (ball (w p) δ) (ball (w q) δ):=by
      intro p hp q hq hpq
      apply Set.disjoint_left.mpr
      intro z hpz hqz
      have H:=dist_triangle (w p) z (w q)
      rw [dist_comm (w p) z] at H
      linarith only [H,hSep p hp q hq hpq,mem_ball.mp hpz,mem_ball.mp hqz]
    have hSub:(⋃p∈V,ball (w p) δ)⊆E:=iUnion₂_subset fun p hp=> hDisk p (hV hp)
    have hArea:(volume:Measure ℂ).real (⋃p∈V,ball (w p) δ)=Real.pi*δ^2*(V.card:ℝ):=by
      rw [measureReal_biUnion_finset hDisj (fun _ _=> Metric.isOpen_ball.measurableSet)]
      simp_rw [Measure.real,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hδ.le]
      simp[mul_comm]
    have H: (U.card:ℝ)/9 ≤ V.card:=(div_le_iff₀ (by norm_num : (0:ℝ) < 9)).2 (by exact_mod_cast (by omega : U.card ≤ V.card*9))
    calc
      _=Real.pi*δ^2*((U.card:ℝ)/9):=by ring
      _ ≤ Real.pi*δ^2*(V.card:ℝ):=mul_le_mul_of_nonneg_left H (by positivity)
      _ ≤ _:=hArea.symm.le.trans (measureReal_mono hSub hE)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hU,Finset.card_empty,Nat.cast_zero,mul_zero,zero_div]
    exact ENNReal.toReal_nonneg

end
end R532
