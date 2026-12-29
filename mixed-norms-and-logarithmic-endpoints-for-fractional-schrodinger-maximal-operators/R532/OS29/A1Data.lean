module
public import R532.OS29.RealProduct

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 3000000

structure A1Input (n:ℕ)(s t K C:ℝ) where
  P : Finset GridPoint
  U : Finset TubeLabel
  rows : GridPoint→Finset TubeLabel
  point_pos : P.Nonempty
  point_box : ∀p∈P,inBox (2*n) p
  point_nc : pointNC (delta (2*n)) t K P
  row_pos : ∀p∈P,(rows p).Nonempty
  row_sub : ∀p∈P,rows p⊆U
  row_nc : ∀p∈P,slopeNC (delta (2*n)) s K (rows p)
  row_inc : ∀p∈P,∀T∈rows p,incidence (delta (2*n)) C p T∧|gridX (delta (2*n)) T|≤1
  point_cover : ((P.image (coarseLabel n)).card:ℝ)≤K*(delta n)^(-t)
  tube_cover : ((U.image (coarseLabel n)).card:ℝ)≤K*((delta n)^(-s))^2
  tube_count : (U.card:ℝ)≤K*((delta n)^(-s))^4

theorem delta_inv_rpow_two (n:ℕ)(s:ℝ):(delta (2*n))^(-s)=((delta n)^(-s))^2:=by
  rw [delta_double,pow_two,Real.mul_rpow (delta_pos n).le (delta_pos n).le,pow_two]

theorem gridBox_card (n:ℕ)(P:Finset GridPoint)(hP:∀p∈P,inBox n p):
    P.card≤(2^n:ℕ)^2:=by
  let I:=Finset.Ico (0:ℤ) (gridBase n)
  have hsub:P⊆I.product I:=by
    intro p hp
    obtain ⟨h1,h2,h3,h4⟩:=hP p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨h1,h2⟩,Finset.mem_Ico.mpr ⟨h3,h4⟩⟩
  have hI:I.card=2^n:=by
    dsimp [I]; rw [Int.card_Ico]; simp only [sub_zero,gridBase]; norm_cast
  exact (Finset.card_le_card hsub).trans_eq (by change #(I ×ˢ I)=_; rw [Finset.card_product,hI,pow_two])

theorem delta_inv_base (n:ℕ):(delta n)^(-1:ℝ)=(2:ℝ)^n:=by
  rw [Real.rpow_neg_one]
  apply inv_eq_of_mul_eq_one_right
  rw [delta_mul_pow]

theorem delta_inv_pow_le_base (n:ℕ){s:ℝ}(hs:s≤1):
    (delta n)^(-s)≤(2:ℝ)^n:=
  (Real.rpow_le_rpow_of_exponent_ge (delta_pos n) (delta_le_one n) (neg_le_neg hs)).trans_eq (delta_inv_base n)

theorem pow_growth {K:ℝ}(hK:1≤K){a b:ℕ}(h:a≤b):K^a≤K^b:=pow_le_pow_right₀ hK h
theorem loss_one_le {K:ℝ}(hK:1≤K)(a:ℕ):1≤K^a:=one_le_pow₀ hK
theorem loss_pos {K:ℝ}(hK:1≤K)(a:ℕ):0<K^a:=(lt_of_lt_of_le zero_lt_one (loss_one_le hK a))
theorem loss_mul {K a b:ℝ}{i j:ℕ}(ha:0≤a)(hb:0≤b)(hai:a≤K^i)(hbj:b≤K^j):a*b≤K^(i+j):=by
  rw [pow_add]
  exact mul_le_mul hai hbj hb (ha.trans hai)

theorem loss_rpow_le {K x s:ℝ}(hK:1≤K)(hx:1≤x)(hxK:x≤K)(hs:s≤1):x^s≤K:=
  (Real.rpow_le_rpow_of_exponent_le hx hs).trans (by simpa using hxK)

theorem abs_rpow_inverse {d s:ℝ}(hd:0<d):d^s*d^(-s)=1:=by rw [←Real.rpow_add hd,add_neg_cancel,Real.rpow_zero]

theorem A1_fine_rows {n:ℕ}{s t K C:ℝ}(hs:0≤s)(hK:4≤K)(D:A1Input n s t K C):
    ∃rows:GridPoint→Finset TubeLabel,
      (∀p∈D.P,rows p⊆D.rows p∧
        ((delta n)^(-s))^2/K^2≤(rows p).card∧(rows p).card≤((delta n)^(-s))^2∧
        slopeNC (delta (2*n)) s (K^2) (rows p)∧Set.InjOn (gridX (delta (2*n))) (rows p)):=by
  have hA:1≤K:=by linarith
  have hKp:0<K:=by linarith
  have h:∀p:GridPoint,∃row:Finset TubeLabel,∀hp:p∈D.P,
      row⊆D.rows p∧((delta n)^(-s))^2/K^2≤(row.card:ℝ)∧(row.card:ℝ)≤((delta n)^(-s))^2∧
      slopeNC (delta (2*n)) s (K^2) row∧Set.InjOn (gridX (delta (2*n))) row:=by
    intro p
    by_cases hp:p∈D.P
    · obtain ⟨row,hsub,hrow0,hl,hu,hNC,hInj⟩:=slope_thin (delta_pos (2*n)) (delta_le_one (2*n)) hs hA (D.rows p) (D.row_pos p hp) (D.row_nc p hp)
      rw [delta_inv_rpow_two] at hl hu
      refine ⟨row,fun _=>⟨hsub,?_,hu,?_,hInj⟩⟩
      · apply le_trans _ hl
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      · intro u r hr
        exact (hNC u r hr).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith : 4*K≤K^2)
          (Real.rpow_nonneg ((delta_pos (2*n)).trans_le hr).le _)) (by positivity))
    · exact ⟨∅,fun hp'=>False.elim (hp hp')⟩
  choose rows hrows using h
  exact ⟨rows,hrows⟩

end
end R532.OS29
