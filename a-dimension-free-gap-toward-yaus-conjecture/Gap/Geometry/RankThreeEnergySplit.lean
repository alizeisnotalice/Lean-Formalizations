module

public import Gap.Geometry.RankThreeHorizontal

/-! # Horizontal and stabilizer components of the genuine three-tensor energy -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

theorem rankThreeLieEnergy_split (hn : 0 < n) {V : Amb n → RankThree n}
    (hV : ContDiff ℝ ∞ V) (hT : TangentRankThree V)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ∃ b : OrthonormalBasis (Fin (n+1)) ℝ (roundTangent x),
      rankThreeLieEnergy V x = rankThreeGradientSq V x +
        (1/(2*(n : ℝ))) * ∑ i, ∑ j,
          ‖rankThreeSlot (planeKilling (b i : Amb n) (b j : Amb n)) (V x)‖^2 := by
  obtain ⟨b,e,hz,he⟩ := exists_round_adapted_basis hn hx
  use b
  let r := Real.sqrt (n : ℝ)
  let K := fun i j => planeKilling (e i) (e j)
  let H := fun i j => ‖rankThreeLieDerivative (K i j) V x‖^2
  let D := fun i : Fin (n+1) => ‖covDRankThree V x (b i : Amb n)‖^2
  let J := fun i j => planeKilling (b i : Amb n) (b j : Amb n)
  let B := fun i j => ‖rankThreeSlot (J i j) (V x)‖^2
  have hr : r^2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hr' : r ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hR : r*(n : ℝ)⁻¹ = r⁻¹ := by rw [← hr]; field_simp
  have ht (i : Fin (n+1)) : ⟪(b i : Amb n),x⟫_ℝ = 0 :=
    (real_inner_comm x (b i : Amb n)).trans
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).property)
  have h00 : H 0 0 = 0 := by
    have hK : K 0 0 = 0 := by
      ext1 w
      change planeKilling (e 0) (e 0) w = 0
      rw [planeKilling_apply,sub_self]
    have h0 : rankThreeLieDerivative (0 : End n) V x = 0 := by
      apply rankThree_ext
      intro a b c
      rw [rankThreeLieDerivative_pair]
      have hz (u : Amb n) : (0 : End n) u = 0 := rfl
      simp only [hz,map_zero,rankThreePair,WithLp.ofLp_zero,Pi.zero_apply,inner_zero_right,
        mul_zero,zero_mul,Finset.sum_const_zero,add_zero]
    change ‖rankThreeLieDerivative (K 0 0) V x‖^2 = 0
    simp only [hK,h0,norm_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true]
  have h01 (i : Fin (n+1)) : H 0 i.succ = (n : ℝ)*D i := by
    let u : Amb n := b i
    let a := (n : ℝ)⁻¹ • x
    let L := planeKilling a u
    have hL : L = (n : ℝ)⁻¹ • planeKilling x u := planeKilling_smul_first _ _ _
    have hLx : L x = u := hL ▸ (planeKilling_horizontal hn hx (ht i)).1
    have hHor (w : Amb n) : proj x (L (proj x w)) = 0 := by
      rw [hL]
      exact DFunLike.congr_fun (planeKilling_horizontal hn hx (ht i)).2 w
    have hK : K 0 i.succ = r • L := by
      change planeKilling (e 0) (e i.succ) = r • L
      rw [hz,he,hL,planeKilling_smul_first,smul_smul,hR]
    change ‖rankThreeLieDerivative (K 0 i.succ) V x‖^2 = _
    rw [hK,rankThreeLieDerivative_smul_generator,norm_smul,mul_pow,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),hr]
    rw [show L = planeKilling a u from rfl,rankThreeLieDerivative_of_horizontal_planar hn a u hV hT hx hHor]
    rw [show planeKilling a u x = u from hLx]
  have h10 (i : Fin (n+1)) : H i.succ 0 = H 0 i.succ := by
    have hK : K i.succ 0 = (-1 : ℝ) • K 0 i.succ := by
      change planeKilling (e i.succ) (e 0) = (-1 : ℝ) • planeKilling (e 0) (e i.succ)
      rw [planeKilling_swap (e i.succ) (e 0),neg_one_smul]
    change ‖rankThreeLieDerivative (K i.succ 0) V x‖^2 = ‖rankThreeLieDerivative (K 0 i.succ) V x‖^2
    rw [hK,rankThreeLieDerivative_smul_generator,neg_one_smul,norm_neg]
  have h11 (i j : Fin (n+1)) : H i.succ j.succ = B i j := by
    have hK : K i.succ j.succ = J i j := by
      change planeKilling (e i.succ) (e j.succ) = _
      rw [he,he]
    have hJ : J i j x = 0 := by
      change planeKilling (b i : Amb n) (b j : Amb n) x = 0
      rw [planeKilling_apply,ht,ht,zero_smul,zero_smul,sub_self]
    change ‖rankThreeLieDerivative (K i.succ j.succ) V x‖^2 = _
    rw [hK,rankThreeLieDerivative,hJ,map_zero,zero_add]
  have hD0 : ‖covDRankThree V x (e 0)‖^2 = 0 := by
    have hp : proj x (e 0) = 0 := by rw [hz,map_smul,proj_position_zero hn hx,smul_zero]
    rw [covDRankThree,hp,map_zero,map_zero,norm_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  have hD : rankThreeGradientSq V x = ∑ i, D i := by
    rw [rankThreeGradientSq_eq_basis V x e,Fin.sum_univ_succ,hD0,zero_add]
    simp only [he,D]
  have hRows (i : Fin (n+1)) : (∑ j : Fin (n+2), H i.succ j) =
      H i.succ 0 + ∑ j : Fin (n+1), H i.succ j.succ :=
    Fin.sum_univ_succ (f := fun j : Fin (n+2) => H i.succ j)
  rw [rankThreeLieEnergy_eq_basis V x e,hD]
  change (1/(2*(n : ℝ)))*(∑ i, ∑ j, H i j) =
    (∑ i, D i) + (1/(2*(n : ℝ)))*(∑ i, ∑ j, B i j)
  rw [Fin.sum_univ_succ (f := fun i => ∑ j, H i j), Fin.sum_univ_succ (f := H 0),h00,zero_add]
  simp_rw [hRows,h10,h01,h11,Finset.sum_add_distrib,← Finset.mul_sum]
  field_simp
  ring

theorem rankThreeGradientSq_le_lieEnergy (hn : 0 < n) {V : Amb n → RankThree n}
    (hV : ContDiff ℝ ∞ V) (hT : TangentRankThree V) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    rankThreeGradientSq V x ≤ rankThreeLieEnergy V x := by
  obtain ⟨b,hb⟩ := rankThreeLieEnergy_split hn hV hT hx
  rw [hb]
  have hp : 0 ≤ (1/(2*(n : ℝ))) * ∑ i, ∑ j,
      ‖rankThreeSlot (planeKilling (b i : Amb n) (b j : Amb n)) (V x)‖^2 := by positivity
  linarith

end YauGap.Geometry
