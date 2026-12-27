module
public import R551.ActualLatticeReturn
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
@[expose] public section
noncomputable section
namespace R551
open Filter Topology Set Metric

def placementCode {Q N : ℕ} (p : Fin Q × Fin N) : ℕ :=
  (p.2.val+1)*(N+1)^p.1.val

theorem placementCode_pos {Q N : ℕ} (p : Fin Q × Fin N) :
    0<placementCode p := by unfold placementCode; positivity

theorem placementCode_injective {Q N : ℕ} :
    Function.Injective (placementCode (Q:=Q) (N:=N)) := by
  intro p q he
  have hlt (p q : Fin Q × Fin N) (hpq : p.1.val<q.1.val) :
      placementCode p < placementCode q := by
    unfold placementCode
    have hb : 0<(N+1)^p.1.val := by positivity
    calc _ ≤ N*(N+1)^p.1.val := Nat.mul_le_mul_right _ (by omega)
      _ < (N+1)*(N+1)^p.1.val := Nat.mul_lt_mul_of_pos_right (by omega) hb
      _ = (N+1)^(p.1.val+1) := by rw [pow_succ'] <;> ring
      _ ≤ (N+1)^q.1.val := Nat.pow_le_pow_right (by positivity) (by omega)
      _ ≤ _ := by
        nth_rw 1 [←one_mul ((N+1)^q.1.val)]
        exact Nat.mul_le_mul_right _ (by omega)
  have h1 : p.1=q.1 := by
    apply Fin.ext
    rcases lt_trichotomy p.1.val q.1.val with h|h|h
    · exact False.elim ((ne_of_lt (hlt p q h)) he)
    · exact h
    · exact False.elim ((ne_of_lt (hlt q p h)) he.symm)
  apply Prod.ext h1
  apply Fin.ext
  unfold placementCode at he
  rw [h1] at he
  have hh := Nat.eq_of_mul_eq_mul_right (by positivity : 0<(N+1)^q.1.val) he
  omega

theorem finite_net_space {d : ℕ} (J δ : ℝ) (hJ : 0≤J) (hδ : 0<δ) :
    ∃ Q : ℕ, ∃ a : Fin Q→Space d,
      (∀ i, ‖a i‖≤J) ∧ (∀ x : Space d, ‖x‖≤J → ∃ i, ‖x-a i‖<δ) := by
  obtain ⟨t,htS,hfin,htcover⟩ := (isCompact_closedBall (0:Space d) J).finite_cover_balls hδ
  letI : Fintype t := hfin.fintype
  let e := Fintype.equivFin t
  let Q := Fintype.card t
  let a (i : Fin Q) : Space d := (e.symm i).val
  refine ⟨Q,a,fun i => ?_,fun x hx => ?_⟩
  · exact (show ‖a i‖≤J by simpa [a,Metric.mem_closedBall,dist_zero_right] using htS (e.symm i).property)
  · have he := htcover (show x∈closedBall (0:Space d) J by simpa [Metric.mem_closedBall,dist_zero_right] using hx)
    simp only [mem_iUnion,mem_ball,dist_eq_norm] at he
    obtain ⟨y,hy,hxy⟩ := he
    exact ⟨e ⟨y,hy⟩,by simpa [a] using hxy⟩

/-- Finite placement with a predetermined number of sample centres before any
minimum distance is imposed. Every full-rank lattice with bounded basis norm
and a frequency lift in the prescribed time ball is handled simultaneously. -/
theorem actual_finite_placement {d : ℕ} (hd : 0<d) (J δ : ℝ) (hJ : 0≤J) (hδ : 0<δ) :
    ∃ N : ℕ, ∀ L : ℝ, 0≤L → ∃ X : Fin N→Space d,
      (∀ i, L<‖X i‖) ∧
      (∀ i j, i≠j → L<‖X i-X j‖) ∧
      ∀ (A : (Fin (2*d)→ℝ) ≃L[ℝ] (Space d × Space d)),
        ‖A.toContinuousLinearMap‖≤J →
        ∀ (b : Space d × Space d) (x η : Space d),
          ‖x‖≤J → FullRankAffinePoint A b (x,η) →
          ∃ i z, FullRankAffinePoint A b z ∧ ‖z.1-X i‖<δ ∧ ‖z.2-η‖<δ := by
  obtain ⟨Q,a,ha,hanet⟩ := finite_net_space J (δ/2) hJ (by positivity) (d:=d)
  obtain ⟨e,he⟩ := exists_unit_space hd
  obtain ⟨M,hM⟩ : ∃ M : ℕ, 1+2*J/δ < M := exists_nat_gt _
  have hMpos : 0<M := by
    have h1 : 0≤2*J/δ := by positivity
    exact Nat.cast_pos.mp (show 0<(M:ℝ) by linarith)
  have hMd : J*(M:ℝ)⁻¹<δ/2 := by
    rw [←div_eq_mul_inv]
    apply (div_lt_iff₀ (by exact_mod_cast hMpos)).2
    have hm := (div_lt_iff₀ hδ).mp (show 2*J/δ < (M:ℝ) by linarith)
    -- use direct multiplication after comparison
    nlinarith
  let K := M^(2*d)
  let N := Fintype.card (Fin Q × Fin K)
  let E := Fintype.equivFin (Fin Q × Fin K)
  refine ⟨N,fun L hL => ?_⟩
  let D := L+2*J+1
  have hD : 0<D := by dsimp [D]; linarith
  let Y (p : Fin Q × Fin K) : Space d := a p.1+(D*(placementCode p:ℝ)) • e
  let X (i : Fin N) := Y (E.symm i)
  have hfar (p : Fin Q × Fin K) : L<‖Y p‖ := by
    have hcode : 1≤(placementCode p:ℝ) := by exact_mod_cast placementCode_pos p
    have hnorm : ‖(D*(placementCode p:ℝ)) • e‖=D*(placementCode p:ℝ) := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),he,mul_one]
    have hh := norm_sub_norm_le ((D*(placementCode p:ℝ)) • e) (-a p.1)
    rw [hnorm,norm_neg,sub_neg_eq_add,add_comm ((D*(placementCode p:ℝ)) • e)] at hh
    change D*(placementCode p:ℝ)-‖a p.1‖≤‖Y p‖ at hh
    nlinarith [ha p.1,mul_le_mul_of_nonneg_left hcode hD.le]
  have hsep (p q : Fin Q × Fin K) (hpq : p≠q) : L<‖Y p-Y q‖ := by
    have hcode : |(placementCode p:ℝ)-(placementCode q:ℝ)|≥1 := by
      have hne : placementCode p≠placementCode q := fun h => hpq (placementCode_injective h)
      rcases lt_or_gt_of_ne hne with hl|hl
      · rw [abs_of_nonpos (by exact sub_nonpos.mpr (by exact_mod_cast hl.le)),neg_sub]
        exact_mod_cast (show (1:ℤ) ≤ (placementCode q:ℤ)-(placementCode p:ℤ) by omega)
      · rw [abs_of_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast hl.le))]
        exact_mod_cast (show (1:ℤ) ≤ (placementCode p:ℤ)-(placementCode q:ℤ) by omega)
    let Z := (D*((placementCode p:ℝ)-(placementCode q:ℝ))) • e
    have hn : ‖Z‖=D*|(placementCode p:ℝ)-(placementCode q:ℝ)| := by
      simp [Z,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hD,he]
    have hZ : Y p-Y q = Z+(a p.1-a q.1) := by dsimp [Y,Z]; module
    have ht := norm_sub_norm_le Z (-(a p.1-a q.1))
    rw [hn,norm_neg,sub_neg_eq_add,←hZ] at ht
    have hA := norm_sub_le (a p.1) (a q.1)
    nlinarith [ha p.1,ha q.1,mul_le_mul_of_nonneg_left hcode hD.le]
  refine ⟨X,fun i => hfar _,fun i j hij => hsep _ _ (fun h => hij (E.symm.injective h)),?_⟩
  intro A hA b x η hx hz
  obtain ⟨i,hi⟩ := hanet x hx
  let y := (D*((K+1)^i.val:ℝ)) • e
  obtain ⟨l,hl,hl',z,hz',hzt,hzf⟩ := positive_return_near_sample A b x η y M hMpos hA hMd hz
  have hlK : l≤K := hl'
  let p : Fin Q × Fin K := (i,⟨l-1,by omega⟩)
  have hcode : (placementCode p:ℝ) = (l:ℝ)*((K+1)^i.val:ℝ) := by
    have hl' : l-1+1=l := by omega
    simp [placementCode,p,hl']
  have hcenter : X (E p) = a i+(l:ℝ) • y := by
    dsimp [X,Y,y]
    rw [E.symm_apply_apply,hcode,smul_smul]
    congr 1 <;> ring
  refine ⟨E p,z,hz',?_ ,hzf.trans (by linarith)⟩
  rw [hcenter]
  have hzt' := norm_sub_le (z.1-(x+(l:ℝ) • y)) (a i-x)
  have hEq : z.1-(x+(l:ℝ) • y)-(a i-x)=z.1-(a i+(l:ℝ) • y) := by abel
  rw [hEq,norm_sub_rev (a i) x] at hzt'
  exact hzt'.trans_lt (by linarith)

end R551
