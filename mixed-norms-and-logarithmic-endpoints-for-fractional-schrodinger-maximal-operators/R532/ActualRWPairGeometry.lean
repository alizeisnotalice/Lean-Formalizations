module
public import R532.ActualRWProp44

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def rwCellCorner (δ:ℝ)(p:ℤ×ℤ):ℝ×ℝ:=(δ*p.1,δ*p.2)

def rwCornerDistance (δ:ℝ)(p q:ℤ×ℤ):ℝ:=
  max |(rwCellCorner δ p).1-(rwCellCorner δ q).1| |(rwCellCorner δ p).2-(rwCellCorner δ q).2|

theorem rwIncidence_corner_residual {δ:ℝ}(hδ:0<δ){p t:ℤ×ℤ}
    (hP:rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hT:-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)(hInc:rwIncident δ p t):
    |(rwCellCorner δ p).2-(rwCellCorner δ t).1*(rwCellCorner δ p).1-
      (rwCellCorner δ t).2| ≤4*δ:=by
  obtain ⟨z,⟨q,hq,rfl⟩,u,hu,hLine⟩:=hInc
  let a:=rwCellCorner δ t
  let b:=rwCellCorner δ p
  have hb:b∈rwCell δ p:=rwCell_lower_mem hδ p
  have ha:a∈rwCell δ t:=rwCell_lower_mem hδ t
  obtain ⟨hX,hY⟩:=rwCell_coordinate_close hb hq
  obtain ⟨hA,hB⟩:=rwCell_coordinate_close hu ha
  have hU:|u.1| ≤1:=abs_le.mpr ⟨le_trans hT.1 hu.1.1,hu.1.2.le.trans hT.2⟩
  have hP1:|b.1| ≤1:=abs_le.mpr ⟨by linarith [(hP hb).1.1],(hP hb).1.2.le⟩
  have H₁:|u.1*(q.1-b.1)| ≤δ:=by
    rw [abs_mul,abs_sub_comm q.1 b.1]
    exact (mul_le_mul_of_nonneg_right hU (abs_nonneg _)).trans (by simpa using hX.le)
  have H₂:|(u.1-a.1)*b.1| ≤δ:=by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hP1 (abs_nonneg _)).trans (by simpa using hA.le)
  change q.2=u.1*q.1+u.2 at hLine
  have he:b.2-a.1*b.1-a.2=(b.2-q.2)+u.1*(q.1-b.1)+(u.1-a.1)*b.1+(u.2-a.2):=by rw [hLine];ring
  change |b.2-a.1*b.1-a.2| ≤4*δ
  rw [he]
  have hT₁:=abs_add_le (b.2-q.2) (u.1*(q.1-b.1))
  have hT₂:=abs_add_le ((b.2-q.2)+u.1*(q.1-b.1)) ((u.1-a.1)*b.1)
  have hT₃:=abs_add_le ((b.2-q.2)+u.1*(q.1-b.1)+(u.1-a.1)*b.1) (u.2-a.2)
  linarith only [hY,hB,H₁,H₂,hT₁,hT₂,hT₃]

theorem rwCommonTube_pair_residual {δ:ℝ}(hδ:0<δ){p q t:ℤ×ℤ}
    (hP:rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hQ:rwCell δ q⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hT:-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)
    (hp:rwIncident δ p t)(hq:rwIncident δ q t):
    |((rwCellCorner δ p).2-(rwCellCorner δ q).2)-
      (rwCellCorner δ t).1*((rwCellCorner δ p).1-(rwCellCorner δ q).1)| ≤8*δ:=by
  let a:=rwCellCorner δ t
  let b:=rwCellCorner δ p
  let c:=rwCellCorner δ q
  have H₁:=rwIncidence_corner_residual hδ hP hT hp
  have H₂:=rwIncidence_corner_residual hδ hQ hT hq
  change |b.2-c.2-a.1*(b.1-c.1)| ≤8*δ
  rw [show b.2-c.2-a.1*(b.1-c.1)=(b.2-a.1*b.1-a.2)-(c.2-a.1*c.1-a.2) by ring]
  have H:=abs_add_le (b.2-a.1*b.1-a.2) (-(c.2-a.1*c.1-a.2))
  rw [←sub_eq_add_neg,abs_neg] at H
  exact H.trans (by linarith only [H₁,H₂])

theorem rwCornerDistance_le_one {δ:ℝ}(hδ:0<δ){p q:ℤ×ℤ}
    (hp:rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hq:rwCell δ q⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1):
    rwCornerDistance δ p q≤1:=by
  have hp':=hp (rwCell_lower_mem hδ p)
  have hq':=hq (rwCell_lower_mem hδ q)
  apply max_le
  · change |δ*p.1-δ*q.1| ≤1
    exact abs_le.mpr ⟨by linarith [hp'.1.1,hq'.1.2],by linarith [hp'.1.2,hq'.1.1]⟩
  · change |δ*p.2-δ*q.2| ≤1
    exact abs_le.mpr ⟨by linarith [hp'.2.1,hq'.2.2],by linarith [hp'.2.2,hq'.2.1]⟩

theorem rwCommonTube_horizontal_lower {δ:ℝ}(hδ:0<δ){p q t:ℤ×ℤ}
    (hp:rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hq:rwCell δ q⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (ht:-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)(hpt:rwIncident δ p t)(hqt:rwIncident δ q t)
    (hFar:16*δ≤rwCornerDistance δ p q):
    rwCornerDistance δ p q/2≤ |(rwCellCorner δ p).1-(rwCellCorner δ q).1|:=by
  let x:ℝ:=(rwCellCorner δ p).1-(rwCellCorner δ q).1
  let y:ℝ:=(rwCellCorner δ p).2-(rwCellCorner δ q).2
  let a:ℝ:=(rwCellCorner δ t).1
  have hA:|a| ≤1:=abs_le.mpr ⟨ht.1,by dsimp[a,rwCellCorner];nlinarith only [ht.2,hδ]⟩
  have hE:|y-a*x| ≤8*δ:=rwCommonTube_pair_residual hδ hp hq ht hpt hqt
  have hY:|y| ≤ |x|+8*δ:=by
    have H:=abs_add_le (y-a*x) (a*x)
    rw [sub_add_cancel,abs_mul] at H
    have H₂:|a| *|x| ≤ |x|:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right hA (abs_nonneg x)
    linarith only [H,H₂,hE]
  have hD:rwCornerDistance δ p q≤ |x|+8*δ:=max_le (by linarith) hY
  change rwCornerDistance δ p q/2≤ |x|
  linarith only [hD,hFar]

theorem rwCommonTube_parameter_distance {δ:ℝ}(hδ:0<δ){p q t u:ℤ×ℤ}
    (hp:rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hq:rwCell δ q⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (ht:-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)(hu:-1≤δ*u.1∧δ*((u.1:ℝ)+1)≤1)
    (hpt:rwIncident δ p t)(hqt:rwIncident δ q t)(hpu:rwIncident δ p u)(hqu:rwIncident δ q u)
    (hFar:16*δ≤rwCornerDistance δ p q):
    dist (rwComplexPoint (rwCellCorner δ t)) (rwComplexPoint (rwCellCorner δ u))<
      100*δ/rwCornerDistance δ p q:=by
  let w:=rwCornerDistance δ p q
  have hw:0<w:=(by positivity : 0<16*δ).trans_le hFar
  have hw1:w≤1:=rwCornerDistance_le_one hδ hp hq
  let x:ℝ:=(rwCellCorner δ p).1-(rwCellCorner δ q).1
  let y:ℝ:=(rwCellCorner δ p).2-(rwCellCorner δ q).2
  let a:=rwCellCorner δ t
  let b:=rwCellCorner δ u
  have hX: w/2≤ |x|:=rwCommonTube_horizontal_lower hδ hp hq ht hpt hqt hFar
  have hX0:0< |x|:=(by positivity : 0<w/2).trans_le hX
  have hE₁:|y-a.1*x| ≤8*δ:=rwCommonTube_pair_residual hδ hp hq ht hpt hqt
  have hE₂:|y-b.1*x| ≤8*δ:=rwCommonTube_pair_residual hδ hp hq hu hpu hqu
  have H:|((a.1-b.1)*x)| ≤16*δ:=by
    rw [show (a.1-b.1)*x=(y-b.1*x)-(y-a.1*x) by ring]
    have H₀:=abs_add_le (y-b.1*x) (-(y-a.1*x))
    rw [←sub_eq_add_neg,abs_neg] at H₀
    exact H₀.trans (by linarith only [hE₁,hE₂])
  rw [abs_mul] at H
  have hA:|a.1-b.1| ≤32*δ/w:=by
    apply (le_div_iff₀ hw).2
    have HH:=mul_le_mul_of_nonneg_left hX (abs_nonneg (a.1-b.1))
    nlinarith only [HH,H]
  have hP1:|(rwCellCorner δ p).1| ≤1:=by
    have H₀:=hp (rwCell_lower_mem hδ p)
    change |δ*p.1| ≤1
    exact abs_le.mpr ⟨by linarith [H₀.1.1],H₀.1.2.le⟩
  have hB:|a.2-b.2| ≤40*δ/w:=by
    let p':=rwCellCorner δ p
    have H₁:=rwIncidence_corner_residual hδ hp ht hpt
    have H₂:=rwIncidence_corner_residual hδ hp hu hpu
    change |p'.2-a.1*p'.1-a.2| ≤4*δ at H₁
    change |p'.2-b.1*p'.1-b.2| ≤4*δ at H₂
    have he:a.2-b.2=(p'.2-b.1*p'.1-b.2)-(p'.2-a.1*p'.1-a.2)-(a.1-b.1)*p'.1:=by ring
    rw [he]
    have hV:|(a.1-b.1)*p'.1| ≤32*δ/w:=by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hP1 (abs_nonneg _)).trans (by simpa only [mul_one] using hA)
    have H₃:=abs_add_le (p'.2-b.1*p'.1-b.2) (-(p'.2-a.1*p'.1-a.2))
    rw [←sub_eq_add_neg,abs_neg] at H₃
    have H₄:=abs_add_le ((p'.2-b.1*p'.1-b.2)-(p'.2-a.1*p'.1-a.2)) (-((a.1-b.1)*p'.1))
    rw [←sub_eq_add_neg,abs_neg] at H₄
    have hδw:δ≤δ/w:=by apply (le_div_iff₀ hw).2;simpa only [mul_one] using mul_le_mul_of_nonneg_left hw1 hδ.le
    rw [show 32*δ/w=32*(δ/w) by ring] at hV
    rw [show 40*δ/w=40*(δ/w) by ring]
    linarith only [H₁,H₂,H₃,H₄,hV,hδw]
  change dist (rwComplexPoint a) (rwComplexPoint b)<100*δ/w
  change dist (Complex.mk a.1 a.2) (Complex.mk b.1 b.2)<100*δ/w
  rw [Complex.dist_mk,Real.sqrt_lt (by positivity : 0≤(a.1-b.1)^2+(a.2-b.2)^2) (by positivity)]
  have H₁:=pow_le_pow_left₀ (abs_nonneg _) hA 2
  have H₂:=pow_le_pow_left₀ (abs_nonneg _) hB 2
  rw [sq_abs] at H₁ H₂
  have hP:0<δ/w:=div_pos hδ hw
  rw [show 32*δ/w=32*(δ/w) by ring] at H₁
  rw [show 40*δ/w=40*(δ/w) by ring] at H₂
  rw [show 100*δ/w=100*(δ/w) by ring]
  nlinarith only [H₁,H₂,sq_pos_of_pos hP]

end
end R532
