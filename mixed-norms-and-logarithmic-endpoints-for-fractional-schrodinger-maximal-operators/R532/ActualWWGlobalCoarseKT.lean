module
public import R532.OS29.ScaleChart
public import R532.ActualWWCoarseKatzTao

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 4000000

/-- Literal label coordinate map; no new model of a physical point. -/
def wwGlobalGridCoord (d:ℝ)(p:GridPoint):ℝ×ℝ:=(gridX d p,gridY d p)

theorem wwGlobalGridCoord_inj {d:ℝ}(hd:0<d):Function.Injective (wwGlobalGridCoord d):=by
  intro p q he
  have hx: d*(p.1:ℝ)=d*(q.1:ℝ):=congrArg Prod.fst he
  have hy: d*(p.2:ℝ)=d*(q.2:ℝ):=congrArg Prod.snd he
  apply Prod.ext
  · exact_mod_cast (mul_left_cancel₀ hd.ne' hx)
  · exact_mod_cast (mul_left_cancel₀ hd.ne' hy)

theorem wwGlobal_grid_floor_error {d:ℝ}(hd:0<d)(x:ℝ):
    0≤x-d*(⌊x/d⌋:ℤ)∧x-d*(⌊x/d⌋:ℤ)<d:=by
  have h1:((⌊x/d⌋:ℤ):ℝ)*d≤x:=(le_div_iff₀ hd).mp (Int.floor_le _)
  have h2:x<(((⌊x/d⌋:ℤ):ℝ)+1)*d:=(div_lt_iff₀ hd).mp (Int.lt_floor_add_one _)
  exact ⟨by linarith,by linarith⟩

theorem wwGlobal_grid_KT_euclidean {d t K:ℝ}(hd:0<d)(ht:0≤t)(ht2:t≤2)(hK:0≤K)(P:Finset GridPoint)
    (hKT:∀q:GridPoint,∀r:ℝ,d≤r→((P.filter (fun p=>gridDist d q p≤r)).card:ℝ)≤K*(r/d)^t):
    ∀q:ℝ×ℝ,∀r:ℝ,d≤r→
      (((P.image (wwGlobalGridCoord d)).filter (fun z=>z∈cfjlzEuclideanBall q r)).card:ℝ)≤4*K*(r/d)^t:=by
  intro q r hr
  let q₀:GridPoint:=(⌊q.1/d⌋,⌊q.2/d⌋)
  have hr0:0<r:=hd.trans_le hr
  let U:=P.filter (fun p=>gridDist d q₀ p≤2*r)
  have hSub:(P.image (wwGlobalGridCoord d)).filter (fun z=>z∈cfjlzEuclideanBall q r)⊆U.image (wwGlobalGridCoord d):=by
    intro z hz
    obtain ⟨hz₁,hz₂⟩:=Finset.mem_filter.mp hz
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz₁
    change (gridX d p-q.1)^2+(gridY d p-q.2)^2<r^2 at hz₂
    have hx:|gridX d p-q.1|≤r:=by apply abs_le.mpr; constructor <;> nlinarith [sq_nonneg (gridY d p-q.2)]
    have hy:|gridY d p-q.2|≤r:=by apply abs_le.mpr; constructor <;> nlinarith [sq_nonneg (gridX d p-q.1)]
    have hqX:|gridX d q₀-q.1|≤d:=by
      change |d*(⌊q.1/d⌋:ℤ)-q.1|≤d
      apply abs_le.mpr
      constructor <;> linarith [(wwGlobal_grid_floor_error hd q.1).1,(wwGlobal_grid_floor_error hd q.1).2]
    have hqY:|gridY d q₀-q.2|≤d:=by
      change |d*(⌊q.2/d⌋:ℤ)-q.2|≤d
      apply abs_le.mpr
      constructor <;> linarith [(wwGlobal_grid_floor_error hd q.2).1,(wwGlobal_grid_floor_error hd q.2).2]
    refine Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,?_⟩,rfl⟩
    unfold gridDist
    apply max_le
    · have H:=abs_sub_le (gridX d q₀) q.1 (gridX d p)
      rw [abs_sub_comm q.1 (gridX d p)] at H
      linarith
    · have H:=abs_sub_le (gridY d q₀) q.2 (gridY d p)
      rw [abs_sub_comm q.2 (gridY d p)] at H
      linarith
  have hFine:=hKT q₀ (2*r) (by linarith)
  have hR:(2:ℝ)^t≤4:=by
    calc
      _≤(2:ℝ)^(2:ℝ):=Real.rpow_le_rpow_of_exponent_le (by norm_num) ht2
      _=4:=by rw [Real.rpow_two];norm_num
  have hScale:(2*r/d)^t=(2:ℝ)^t*(r/d)^t:=by rw [mul_div_assoc,Real.mul_rpow (by norm_num) (div_nonneg hr0.le hd.le)]
  calc
    _≤(U.card:ℝ):=by exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_image_le
    _≤K*(2*r/d)^t:=hFine
    _≤_:=by rw [hScale];calc
      _≤K*(4*(r/d)^t):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR (Real.rpow_nonneg (by positivity) _)) hK
      _=_:=by ring

/-- A real Euclidean coarse selection from the existing Katz--Tao
measure theorem. Fine points are retained, not replaced by hypothetical
coarse points. All dimensions 0<t<2 and arbitrary bounded unit-grid
families are included. -/
theorem wwGlobal_coarse_KT (n l:ℕ){t K:ℝ}(ht:0<t)(ht2:t<2)(hK:1≤K)
    (P:Finset GridPoint)(hP:∀p∈P,inBox (n+l) p)
    (hKT:∀q:GridPoint,∀r:ℝ,delta (n+l)≤r→((P.filter (fun p=>gridDist (delta (n+l)) q p≤r)).card:ℝ)≤K*(r/delta (n+l))^t):
    ∃Q⊆P,Set.InjOn (coarseLabel l) (↑Q:Set GridPoint)∧
      (P.card:ℝ)≤1440*K*(delta n/delta (n+l))^t*Q.card∧
      (∀q:GridPoint,∀r:ℝ,delta n≤r→(((Q.image (coarseLabel l)).filter (fun p=>gridDist (delta n) q p≤r)).card:ℝ)≤315*(r/delta n)^t):=by
  let d:=delta (n+l)
  let D:=delta n
  have hd:0<d:=delta_pos _
  have hD:0<D:=delta_pos _
  have hdD:d≤D:=delta_add_le_left _ _
  by_cases hN:n=0
  · subst n
    have hD1:D=1:=by norm_num [D,delta]
    by_cases hEmpty:P=∅
    · subst P
      exact ⟨∅,by simp,by simp,by simp,fun q r hr=>by simp only [Finset.image_empty,Finset.filter_empty,Finset.card_empty,Nat.cast_zero];exact mul_nonneg (by norm_num : (0:ℝ)≤315) (Real.rpow_nonneg (div_nonneg ((delta_pos 0).le.trans hr) (delta_pos 0).le) _)⟩
    · obtain ⟨p,hp⟩:=Finset.nonempty_iff_ne_empty.mpr hEmpty
      refine ⟨{p},Finset.singleton_subset_iff.mpr hp,by simp [Set.InjOn],?_,?_⟩
      · have hWhole:P.filter (fun p'=>gridDist d p p'≤1)=P:=Finset.filter_true_of_mem (fun p' hp'=>box_dist_le_one (hP _ hp) (hP _ hp'))
        have H:=hKT p 1 (delta_le_one _)
        change ((P.filter (fun p'=>gridDist d p p'≤1)).card:ℝ)≤_ at H
        rw [hWhole] at H
        simp only [Finset.card_singleton,Nat.cast_one,mul_one,hD1]
        exact H.trans (by change K*(1/d)^t≤1440*K*(D/d)^t;rw [hD1];exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by positivity) _))
      · intro q r hr
        have hr1:1≤r:=by norm_num [delta] at hr;exact hr
        have hR:1≤(r/delta 0)^t:=by norm_num [delta];exact Real.one_le_rpow hr1 ht.le
        have H:((( ({p}:Finset GridPoint).image (coarseLabel l)).filter (fun p'=>gridDist (delta 0) q p'≤r)).card:ℝ)≤1:=by
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
        exact H.trans (by linarith)
  · have hND:1≤n:=by omega
    have h2D:2*D≤1:=by
      obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le hND
      change 2*delta n≤1
      rw [hk,delta_add]
      have hHalf:delta 1=1/2:=by norm_num [delta]
      rw [hHalf]
      nlinarith [delta_le_one k]
    let E:=P.image (wwGlobalGridCoord d)
    have hE:(↑E:Set (ℝ×ℝ))⊆Icc (0:ℝ) 1×ˢIcc (0:ℝ) 1:=by
      intro z hz
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
      obtain ⟨h1,h2,h3,h4⟩:=box_coordinates (hP p hp)
      exact ⟨⟨h1,h2.le⟩,⟨h3,h4.le⟩⟩
    have hFine:=wwGlobal_grid_KT_euclidean hd ht.le ht2.le (by linarith) P hKT
    obtain ⟨S,hS,hMass,hSep,hBall⟩:=ww_coarse_KatzTao hE hd (show d≤2*D by linarith) h2D
      (show 0<4*K by linarith) ht ht2 (fun q r hr _=>hFine q r hr)
    let Q:=P.filter (fun p=>wwGlobalGridCoord d p∈S)
    have hQ:Q⊆P:=Finset.filter_subset _ _
    have hImage:Q.image (wwGlobalGridCoord d)=S:=by
      ext z;constructor
      · intro hz;obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
        exact (Finset.mem_filter.mp hp).2
      · intro hz;obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp (hS hz)
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp,hz⟩)
    have hCard:Q.card=S.card:=by rw [←hImage,Finset.card_image_of_injective _ (wwGlobalGridCoord_inj hd)]
    have hEcard:E.card=P.card:=Finset.card_image_of_injective _ (wwGlobalGridCoord_inj hd)
    have hInj:Set.InjOn (coarseLabel l) (↑Q:Set GridPoint):=by
      intro p hp q hq he
      by_contra hne
      have H:=hSep (wwGlobalGridCoord d p) (Finset.mem_filter.mp hp).2 (wwGlobalGridCoord d q)
        (Finset.mem_filter.mp hq).2 (fun h=>hne (wwGlobalGridCoord_inj hd h))
      have h1:=offsets_general n l p
      have h2:=offsets_general n l q
      rw [he] at h1
      change (2*D)^2≤(gridX d p-gridX d q)^2+(gridY d p-gridY d q)^2 at H
      have hx:|gridX d p-gridX d q|<D:=by
        rw [abs_lt];exact ⟨by linarith [h1.1,h1.2.1,h2.1,h2.2.1],by linarith [h1.1,h1.2.1,h2.1,h2.2.1]⟩
      have hy:|gridY d p-gridY d q|<D:=by
        rw [abs_lt];exact ⟨by linarith [h1.2.2.1,h1.2.2.2,h2.2.2.1,h2.2.2.2],by linarith [h1.2.2.1,h1.2.2.2,h2.2.2.1,h2.2.2.2]⟩
      have hx2: (gridX d p-gridX d q)^2<D^2:=sq_lt_sq.mpr ((abs_of_pos hD).symm ▸ hx)
      have hy2: (gridY d p-gridY d q)^2<D^2:=sq_lt_sq.mpr ((abs_of_pos hD).symm ▸ hy)
      nlinarith
    refine ⟨Q,hQ,hInj,?_,?_⟩
    · rw [hEcard,←hCard] at hMass
      have hPow:(2*D/d)^t≤4*(D/d)^t:=by
        rw [mul_div_assoc,Real.mul_rpow (by norm_num) (div_nonneg hD.le hd.le)]
        gcongr
        calc
          _≤(2:ℝ)^(2:ℝ):=Real.rpow_le_rpow_of_exponent_le (by norm_num) ht2.le
          _=4:=by rw [Real.rpow_two];norm_num
      exact hMass.trans (by change 90*(4*K)*(2*D/d)^t*Q.card≤1440*K*(D/d)^t*Q.card;calc
        _≤90*(4*K)*(4*(D/d)^t)*Q.card:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by linarith)) (Nat.cast_nonneg _)
        _=_:=by ring)
    · intro q r hr
      let F:=(Q.image (coarseLabel l)).filter (fun p=>gridDist D q p≤r)
      let B:=Q.filter (fun p=>gridDist D q (coarseLabel l p)≤r)
      have hFB:B.image (coarseLabel l)=F:=by
        ext x; constructor
        · intro hx; obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
          obtain ⟨hpQ,hpR⟩:=Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hpQ,hpR⟩
        · intro hx; obtain ⟨hxQ,hxR⟩:=Finset.mem_filter.mp hx
          obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hxQ
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp,hxR⟩)
      have hC:(F.card:ℝ)≤B.card:=by rw [←hFB];exact_mod_cast Finset.card_image_le
      have hr0:0<r:=hD.trans_le hr
      have hPow:((3*r)/(2*D))^t≤9*(r/D)^t:=by
        have hS:((3*r)/(2*D))^t≤((3*r)/D)^t:=Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left (by positivity) hD (by linarith)) ht.le
        have hT:((3*r)/D)^t=(3:ℝ)^t*(r/D)^t:=by rw [mul_div_assoc,Real.mul_rpow (by norm_num) (div_nonneg hr0.le hD.le)]
        rw [hT] at hS
        exact hS.trans (mul_le_mul_of_nonneg_right (by calc
          _≤(3:ℝ)^(2:ℝ):=Real.rpow_le_rpow_of_exponent_le (by norm_num) ht2.le
          _=9:=by rw [Real.rpow_two];norm_num) (Real.rpow_nonneg (by positivity) _))
      by_cases hr3:3*r≤1
      · let z:=wwGlobalGridCoord D q
        have hSub:B.image (wwGlobalGridCoord d)⊆S.filter (fun w=>w∈cfjlzEuclideanBall z (3*r)):=by
          intro w hw
          obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hw
          obtain ⟨hpQ,hpdist⟩:=Finset.mem_filter.mp hp
          have hS':wwGlobalGridCoord d p∈S:=(Finset.mem_filter.mp hpQ).2
          have H:=offsets_general n l p
          have hx₁:|gridX D (coarseLabel l p)-gridX D q|≤r:=by
            rw [abs_sub_comm];exact (le_max_left _ _).trans hpdist
          have hy₁:|gridY D (coarseLabel l p)-gridY D q|≤r:=by
            rw [abs_sub_comm];exact (le_max_right _ _).trans hpdist
          have hx:|gridX d p-gridX D q|≤2*r:=by
            apply abs_le.mpr
            constructor <;> linarith [H.1,H.2.1,(abs_le.mp hx₁).1,(abs_le.mp hx₁).2]
          have hy:|gridY d p-gridY D q|≤2*r:=by
            apply abs_le.mpr
            constructor <;> linarith [H.2.2.1,H.2.2.2,(abs_le.mp hy₁).1,(abs_le.mp hy₁).2]
          refine Finset.mem_filter.mpr ⟨hS',?_⟩
          change (gridX d p-gridX D q)^2+(gridY d p-gridY D q)^2<(3*r)^2
          have hxx: (gridX d p-gridX D q)^2≤(2*r)^2:=sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity:0≤2*r)];exact hx)
          have hyy: (gridY d p-gridY D q)^2≤(2*r)^2:=sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity:0≤2*r)];exact hy)
          nlinarith [sq_pos_of_pos hr0]
        have hB:(B.card:ℝ)≤((S.filter (fun w=>w∈cfjlzEuclideanBall z (3*r))).card:ℝ):=by
          rw [←Finset.card_image_of_injective B (wwGlobalGridCoord_inj hd)]
          exact_mod_cast Finset.card_le_card hSub
        exact hC.trans (hB.trans ((hBall z (3*r) (by linarith) hr3).trans (by nlinarith [hPow])))
      · have hWhole:S.filter (fun w=>w∈cfjlzEuclideanBall (1/2,1/2) 1)=S:=by
          apply Finset.filter_true_of_mem
          intro z hz
          have H:=hE (hS hz)
          change (z.1-1/2)^2+(z.2-1/2)^2<1^2
          have hx:|z.1-1/2|≤1/2:=abs_le.mpr ⟨by linarith [H.1.1],by linarith [H.1.2]⟩
          have hy:|z.2-1/2|≤1/2:=abs_le.mpr ⟨by linarith [H.2.1],by linarith [H.2.2]⟩
          have hx2:(z.1-1/2)^2≤(1/2:ℝ)^2:=sq_le_sq.mpr (by norm_num;exact hx)
          have hy2:(z.2-1/2)^2≤(1/2:ℝ)^2:=sq_le_sq.mpr (by norm_num;exact hy)
          nlinarith
        have H:=hBall (1/2,1/2) 1 h2D le_rfl
        rw [hWhole] at H
        have hR:(1/(2*D))^t≤(3*r/(2*D))^t:=Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_right (by linarith) (by positivity)) ht.le
        have hB:(B.card:ℝ)≤S.card:=by rw [←hCard];exact_mod_cast Finset.card_filter_le _ _
        exact hC.trans (hB.trans (H.trans (by nlinarith [hR,hPow])))

end
end R532.OS29
