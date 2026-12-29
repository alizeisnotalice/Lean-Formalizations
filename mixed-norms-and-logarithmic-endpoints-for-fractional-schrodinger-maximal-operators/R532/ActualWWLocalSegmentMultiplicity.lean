module
public import R532.ActualWWNearParallelChartCompare
public import R532.ActualWWNearParallelMultiplicity

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5500000

/-- A true finite parameter family of diameter at most twice the
coarse scale in both coordinates meets at most 49 coarse grid cells. -/
theorem ww_actual_small_grid_diameter_parents (n l:ℕ)(P:Finset GridPoint)(p:GridPoint)
    (hP:∀q∈P,|gridX (delta (n+l)) q-gridX (delta (n+l)) p| ≤ 2*delta n ∧
      |gridY (delta (n+l)) q-gridY (delta (n+l)) p| ≤ 2*delta n):
    ((P.image (coarseLabel l)).card:ℝ) ≤ 49:=by
  let Q:=P.image (coarseLabel l)
  let Z:=Q.image Prod.fst
  let W:=Q.image Prod.snd
  let d:=delta n
  have hd:0 < d:=delta_pos _
  have hX:∀x∈Z,|d*(x:ℝ)-gridX d (coarseLabel l p)| ≤ 3*d:=by
    intro x hx
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hq
    have hA:=offsets_general n l p
    have hB:=offsets_general n l r
    obtain ⟨h1,h2⟩:=abs_le.mp (hP r hr).1
    change |gridX d (coarseLabel l r)-gridX d (coarseLabel l p)| ≤ 3*d
    exact abs_le.mpr ⟨by linarith [hA.1,hA.2.1,hB.1,hB.2.1],by linarith [hA.1,hA.2.1,hB.1,hB.2.1]⟩
  have hY:∀y∈W,|d*(y:ℝ)-gridY d (coarseLabel l p)| ≤ 3*d:=by
    intro y hy
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hq
    have hA:=offsets_general n l p
    have hB:=offsets_general n l r
    obtain ⟨h1,h2⟩:=abs_le.mp (hP r hr).2
    change |gridY d (coarseLabel l r)-gridY d (coarseLabel l p)| ≤ 3*d
    exact abs_le.mpr ⟨by linarith [hA.2.2.1,hA.2.2.2,hB.2.2.1,hB.2.2.2],by linarith [hA.2.2.1,hA.2.2.2,hB.2.2.1,hB.2.2.2]⟩
  have hZ: (Z.card:ℝ) ≤ 7:=by
    have H:=integer_interval_count d hd (gridX d (coarseLabel l p)) (3*d) (by positivity) Z hX
    have he:2*(3*d)/d+1=7:=by field_simp [hd.ne'] <;> ring
    rwa[he] at H
  have hW:(W.card:ℝ) ≤ 7:=by
    have H:=integer_interval_count d hd (gridY d (coarseLabel l p)) (3*d) (by positivity) W hY
    have he:2*(3*d)/d+1=7:=by field_simp [hd.ne'] <;> ring
    rwa[he] at H
  have hProd:Q⊆Z.product W:=fun q hq=>Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hq,Finset.mem_image_of_mem _ hq⟩
  calc
    (Q.card:ℝ) ≤ ((Z.product W).card:ℝ):=by exact_mod_cast Finset.card_le_card hProd
    _=(Z.card:ℝ)*W.card:=by exact_mod_cast (Finset.card_product Z W)
    _ ≤ 7*7:=mul_le_mul hZ hW (Nat.cast_nonneg _) (by norm_num)
    _=49:=by norm_num

/-- Local physical line segment multiplicity from the actual
anisotropically coarsened incidence multiplicity. No claim of
bounded multiplicity is made before the genuine smaller-scale
recursion gives the bound μ. -/
theorem ww_actual_local_segment_multiplicity (l n:ℕ){C μ:ℝ}(hC:0 ≤ C)(hμ:0 ≤ μ)
    (P:Finset GridPoint)(Y:GridPoint→Finset TubeLabel)
    (hI:∀p∈P,∀T∈Y p,incidence (delta (n+l)) C p T ∧ |gridX (delta (n+l)) T| ≤ 1)
    (hBound:∀q:GridPoint,∀v:TubeLabel,
      ((P.filter (fun p=>coarseLabel l p=q ∧ ∃T∈Y p,localTube n l q T=v)).card:ℝ) ≤ μ)
    (Q:TubeLabel)(a:GridPoint):
    ((P.filter (fun p=>wwPhysicalPointChart l n Q p=a ∧ ∃T∈Y p,coarseLabel n T=Q)).card:ℝ) ≤
      49*(11+4*C)*μ:=by
  classical
  let F:=P.filter (fun p=>wwPhysicalPointChart l n Q p=a ∧ ∃T∈Y p,coarseLabel n T=Q)
  by_cases hF:F.Nonempty
  · obtain ⟨p,hp⟩:=hF
    have hF':∀q∈F,q∈P∧wwPhysicalPointChart l n Q q=a ∧ ∃T∈Y q,coarseLabel n T=Q:=by
      intro q hq;exact Finset.mem_filter.mp hq
    obtain ⟨T,hT,hT'⟩:=(hF' p hp).2.2
    have hQ:|gridX (delta l) Q| ≤ 1:=by
      rw[←hT']
      apply coarse_slope_general l n
      rw[Nat.add_comm l n]
      exact (hI p (hF' p hp).1 T hT).2
    have hDiam:∀q∈F,|gridX (delta (n+l)) q-gridX (delta (n+l)) p| ≤ 2*delta n ∧
        |gridY (delta (n+l)) q-gridY (delta (n+l)) p| ≤ 2*delta n:=by
      intro q hq
      let x:=gridX (delta (n+l)) q-gridX (delta (n+l)) p
      let y:=gridY (delta (n+l)) q-gridY (delta (n+l)) p
      let z:=gridX (delta l) Q
      have H:=ww_physicalPointChart_same l n Q q p ((hF' q hq).2.1.trans (hF' p hp).2.1.symm)
      change |y| ≤ delta n ∧ |x-z*y| ≤ delta (n+l) at H
      have hProd:|z*y| ≤ delta n:=by
        rw[abs_mul];exact (mul_le_mul hQ H.1 (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
      have hX:|x| ≤ 2*delta n:=by
        rw[show x=x-z*y+z*y by ring]
        exact (abs_add_le _ _).trans (by linarith [H.2,hProd,delta_add_le_left n l])
      exact ⟨hX,by linarith [H.1,delta_pos n]⟩
    have hParent:=ww_actual_small_grid_diameter_parents n l F p hDiam
    let U:=F.image (coarseLabel l)
    let G:=fun q=>F.filter (fun p=>coarseLabel l p=q)
    let Tof:=fun p:GridPoint=>if hp:p∈F then ((hF' p hp).2.2).choose else 0
    have hTof:∀p∈F,Tof p∈Y p∧coarseLabel n (Tof p)=Q:=by
      intro p hp;dsimp[Tof];rw[dif_pos hp];exact ((hF' p hp).2.2).choose_spec
    have hGroup:∀q∈U,((G q).card:ℝ) ≤ (11+4*C)*μ:=by
      intro q hq
      obtain ⟨p,hp,he⟩:=Finset.mem_image.mp hq
      let v:=fun p=>localTube n l q (Tof p)
      let V:=(G q).image v
      let Z:=V.image Prod.snd
      have hCompare:∀v'∈V,v'.1=(coarseLabel n (Tof p)).1 ∧
          |gridY (delta l) v'-gridY (delta l) (v p)| ≤ (5+2*C)*delta l:=by
        intro v' hv'
        obtain ⟨p',hp',rfl⟩:=Finset.mem_image.mp hv'
        obtain ⟨hp'F,hpq⟩:=Finset.mem_filter.mp hp'
        have H' :=ww_actual_near_parallel_chart_compare l n Q (Tof p') (Tof p) p' p q hC
          (hTof p' hp'F).2 (hTof p hp).2 hpq he
          (hI p' (hF' p' hp'F).1 (Tof p') (hTof p' hp'F).1).1
          (hI p (hF' p hp).1 (Tof p) (hTof p hp).1).1
          ((hF' p' hp'F).2.1.trans (hF' p hp).2.1.symm)
        exact ⟨H'.1,H'.2⟩
      have hInj:Set.InjOn Prod.snd (↑V:Set TubeLabel):=fun x hx y hy he=>
        Prod.ext ((hCompare x hx).1.trans (hCompare y hy).1.symm) he
      have hZ:∀z∈Z,|delta l*(z:ℝ)-gridY (delta l) (v p)| ≤ (5+2*C)*delta l:=by
        intro z hz
        obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hz
        exact (hCompare T hT).2
      have hVC:(V.card:ℝ) ≤ 11+4*C:=by
        have H':=integer_interval_count (delta l) (delta_pos l) (gridY (delta l) (v p))
          ((5+2*C)*delta l) (mul_nonneg (by linarith) (delta_pos l).le) Z hZ
        have he':2*((5+2*C)*delta l)/delta l+1=11+4*C:=by field_simp [(delta_pos l).ne'] <;> ring
        rw[he',show Z.card=V.card from Finset.card_image_of_injOn hInj] at H'
        exact H'
      have hFib:∀z∈V,(((G q).filter (fun p=>v p=z)).card:ℝ) ≤ μ:=by
        intro z hz
        have hs:(G q).filter (fun p=>v p=z)⊆P.filter (fun p=>coarseLabel l p=q∧∃T∈Y p,localTube n l q T=z):=by
          intro p hp
          obtain ⟨hp,hz'⟩:=Finset.mem_filter.mp hp
          obtain ⟨hpF,hpq⟩:=Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨(hF' p hpF).1,hpq,Tof p,(hTof p hpF).1,hz'⟩
        exact (by exact_mod_cast Finset.card_le_card hs : (_:ℝ) ≤ _).trans (hBound q z)
      calc
        _=∑z∈V,(((G q).filter (fun p=>v p=z)).card:ℝ):=by rw[←Nat.cast_sum];exact_mod_cast Finset.card_eq_sum_card_image v (G q)
        _ ≤ ∑z∈V,μ:=Finset.sum_le_sum hFib
        _=(V.card:ℝ)*μ:=by simp[nsmul_eq_mul]
        _ ≤ _:=mul_le_mul_of_nonneg_right hVC hμ
    calc
      (F.card:ℝ)=∑q∈U,((G q).card:ℝ):=by rw[←Nat.cast_sum];exact_mod_cast Finset.card_eq_sum_card_image (coarseLabel l) F
      _ ≤ ∑q∈U,(11+4*C)*μ:=Finset.sum_le_sum hGroup
      _=(U.card:ℝ)*((11+4*C)*μ):=by simp[nsmul_eq_mul]
      _ ≤ _:=by
        have hNonneg:0 ≤ (11+4*C)*μ:=mul_nonneg (by linarith) hμ
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hParent hNonneg
  · change (F.card:ℝ) ≤ _
    rw[Finset.not_nonempty_iff_eq_empty.mp hF,Finset.card_empty,Nat.cast_zero]
    positivity

end
end R532.OS29
