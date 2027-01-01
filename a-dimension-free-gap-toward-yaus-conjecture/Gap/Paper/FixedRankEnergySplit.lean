module
public import Gap.Paper.FixedRankHorizontal
public import Gap.Geometry.RankThreeEnergySplit

@[expose] public noncomputable section
namespace YauGap.Geometry
open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
set_option maxHeartbeats 1600000
variable {n k:ℕ}
theorem fixedRankLieEnergy_eq_basis (V : Amb n → FixedRank n k) (x : Amb n)
    (b : OrthonormalBasis (Fin (n+2)) ℝ (Amb n)) :
    fixedRankLieEnergy V x =
      (1/(2*(n : ℝ))) * ∑ i, ∑ j, ‖fixedRankLieDerivative (planeKilling (b i) (b j)) V x‖^2 := by
  let A : End n →ₗ[ℝ] FixedRank n k :=
    { toFun := fun K => fixedRankLieDerivative K V x
      map_add' := fun K J => fixedRankLieDerivative_add_generator K J V x
      map_smul' := fun r K => fixedRankLieDerivative_smul_generator r K V x }
  let L : FixedRank n k →ₗ[ℝ] FixedRank n k →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun U T => ⟪U,T⟫_ℝ)
      (by intro u v w; rw [inner_add_left])
      (by intro a u v; rw [real_inner_smul_left,smul_eq_mul])
      (by intro u v w; rw [inner_add_right])
      (by intro a u v; rw [real_inner_smul_right,smul_eq_mul])
  have he (K : End n) : L (A K) (A K) = ‖fixedRankLieDerivative K V x‖^2 := by
    change ⟪A K,A K⟫_ℝ = ‖A K‖^2
    exact real_inner_self_eq_norm_sq _
  have h := plane_generator_bilinear_basis_eq A L (EuclideanSpace.basisFun (Fin (n+2)) ℝ) b
  simp only [he] at h
  exact congrArg (fun r : ℝ => (1/(2*(n : ℝ)))*r) h

theorem fixedRankLieEnergy_split (hn : 0 < n) {V : Amb n → FixedRank n k}
    (hV : ContDiff ℝ ∞ V) (hT : TangentFixedRank V)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ∃ b : OrthonormalBasis (Fin (n+1)) ℝ (roundTangent x),
      fixedRankLieEnergy V x = fixedRankGradientSq V x +
        (1/(2*(n : ℝ))) * ∑ i, ∑ j,
          ‖fixedRankLieDerivative (planeKilling (b i : Amb n) (b j : Amb n)) V x‖^2 := by
  obtain ⟨b,e,hz,he⟩ := exists_round_adapted_basis hn hx
  use b
  let r := Real.sqrt (n : ℝ)
  let K := fun i j => planeKilling (e i) (e j)
  let H := fun i j => ‖fixedRankLieDerivative (K i j) V x‖^2
  let D := fun i : Fin (n+1) => ‖covDFixedRank V x (b i : Amb n)‖^2
  let J := fun i j => planeKilling (b i : Amb n) (b j : Amb n)
  let B := fun i j => ‖fixedRankLieDerivative (J i j) V x‖^2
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
    have h0 : fixedRankLieDerivative (0 : End n) V x = 0 := by
      unfold fixedRankLieDerivative
      exact map_zero _
    change ‖fixedRankLieDerivative (K 0 0) V x‖^2 = 0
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
    change ‖fixedRankLieDerivative (K 0 i.succ) V x‖^2 = _
    rw [hK,fixedRankLieDerivative_smul_generator,norm_smul,mul_pow,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),hr]
    rw [show L = planeKilling a u from rfl,fixedRankLieDerivative_of_horizontal_planar hn a u hV hT hx hHor]
    rw [show planeKilling a u x = u from hLx]
  have h10 (i : Fin (n+1)) : H i.succ 0 = H 0 i.succ := by
    have hK : K i.succ 0 = (-1 : ℝ) • K 0 i.succ := by
      change planeKilling (e i.succ) (e 0) = (-1 : ℝ) • planeKilling (e 0) (e i.succ)
      rw [planeKilling_swap (e i.succ) (e 0),neg_one_smul]
    change ‖fixedRankLieDerivative (K i.succ 0) V x‖^2 = ‖fixedRankLieDerivative (K 0 i.succ) V x‖^2
    rw [hK,fixedRankLieDerivative_smul_generator,neg_one_smul,norm_neg]
  have h11 (i j : Fin (n+1)) : H i.succ j.succ = B i j := by
    have hK : K i.succ j.succ = J i j := by
      change planeKilling (e i.succ) (e j.succ) = _
      rw [he,he]
    change ‖fixedRankLieDerivative (K i.succ j.succ) V x‖^2 = ‖fixedRankLieDerivative (J i j) V x‖^2
    rw [hK]
  have hD0 : ‖covDFixedRank V x (e 0)‖^2 = 0 := by
    have hp : proj x (e 0) = 0 := by rw [hz,map_smul,proj_position_zero hn hx,smul_zero]
    rw [covDFixedRank,hp,map_zero,map_zero,norm_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  have hD : fixedRankGradientSq V x = ∑ i, D i := by
    rw [fixedRankGradientSq_eq_basis V x e,Fin.sum_univ_succ,hD0,zero_add]
    simp only [he,D]
  have hRows (i : Fin (n+1)) : (∑ j : Fin (n+2), H i.succ j) =
      H i.succ 0 + ∑ j : Fin (n+1), H i.succ j.succ :=
    Fin.sum_univ_succ (f := fun j : Fin (n+2) => H i.succ j)
  rw [fixedRankLieEnergy_eq_basis V x e,hD]
  change (1/(2*(n : ℝ)))*(∑ i, ∑ j, H i j) =
    (∑ i, D i) + (1/(2*(n : ℝ)))*(∑ i, ∑ j, B i j)
  rw [Fin.sum_univ_succ (f := fun i => ∑ j, H i j), Fin.sum_univ_succ (f := H 0),h00,zero_add]
  simp_rw [hRows,h10,h01,h11,Finset.sum_add_distrib,← Finset.mul_sum]
  field_simp
  ring

theorem fixedRankGradientSq_le_lieEnergy (hn : 0 < n) {V : Amb n → FixedRank n k}
    (hV : ContDiff ℝ ∞ V) (hT : TangentFixedRank V) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    fixedRankGradientSq V x ≤ fixedRankLieEnergy V x := by
  obtain ⟨b,hb⟩ := fixedRankLieEnergy_split hn hV hT hx
  rw [hb]
  have hp : 0 ≤ (1/(2*(n : ℝ))) * ∑ i, ∑ j,
      ‖fixedRankLieDerivative (planeKilling (b i : Amb n) (b j : Amb n)) V x‖^2 := by positivity
  linarith

end YauGap.Geometry
