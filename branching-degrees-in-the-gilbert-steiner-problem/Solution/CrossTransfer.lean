module

public import Solution.StarTransfer
public import Gilbert.CrossFinal
public import Gilbert.CrowdedLevels

@[expose] public section
noncomputable section
open scoped Classical RealInnerProductSpace

namespace PalomarGilbertSteiner
open GS.EqualLadder GS.Signs GS.JointLower
variable {d : ℕ}

/-- Directions for the one-level construction with the transverse cross-polytope. -/
def crossDirection (p : ℝ) (u : Space d) (v : Fin (d - 1) → Space d)
    (i : Fin (2 * (d - 1))) : Space d :=
  let h := ((2 * (d - 1) : ℕ) : ℝ) ^ (p - 1)
  let w := ∑ j : Fin (d - 1),
    if i.val = j.val then v j else if i.val = d - 1 + j.val then -v j else 0
  h • u + Real.sqrt (1 - h ^ 2) • w


/-- The first block lists positive directions and the second lists their negatives. -/
def crossIndex (q : ℕ) : Fin q × Bool ≃ Fin (2*q) :=
  let f := fun i : Fin q × Bool => (⟨if i.2 then i.1.val else q + i.1.val,
    by split_ifs <;> omega⟩ : Fin (2*q))
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    have e := congrArg Fin.val h
    cases a <;> cases b <;> simp [f] at e ⊢ <;> omega,by simp [mul_comm]⟩)

/-- The coordinate definition agrees with the usual signed latitude formula. -/
lemma crossIndex_apply (p : ℝ) (u : Space d) (v : Fin (d-1) → Space d)
    (i : Fin (d-1) × Bool) :
    let b := (2*((d-1:ℕ):ℝ))^(p-1)
    crossDirection p u v (crossIndex (d-1) i) =
      b • u + Real.sqrt (1-b^2) • anti v i := by
  rcases i with ⟨i,a⟩
  have eq : (∑ j : Fin (d-1),
      if (crossIndex (d-1) (i,a)).val = j.val then v j
      else if (crossIndex (d-1) (i,a)).val = d-1+j.val then -v j else 0) = anti v (i,a) := by
    rw [Finset.sum_eq_single i]
    · cases a <;> simp [crossIndex,anti,bit] <;> first | (intro hh; have hi := i.isLt; omega) | (split_ifs <;> first | rfl | omega) | omega
    · intro j _ hj
      have hij : i.val ≠ j.val := fun e => hj (Fin.ext e.symm)
      cases a <;> simp [crossIndex] <;> split_ifs <;> first | rfl | omega
    · simp
  dsimp only [crossDirection]
  rw [eq]
  push_cast
  <;> rfl

/-- The geometric star built from distinct unit directions has one additional source edge. -/
lemma star_degree {n : ℕ} (hn : 0 < n) (e : Fin n → Space d)
    (he : Function.Injective e) (u : Space d) (hu : ‖u‖ = 1) :
    degree (star (-u) e (fun _ => 1) (fun _ => 1)) 0 = n+1 := by
  have hne : -u ≠ 0 := neg_ne_zero.mpr (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))
  let f := fun i => ((0 : Space d),e i)
  have hf : Function.Injective f := fun _ _ eq => he (congrArg Prod.snd eq)
  have hs : (-u,(0 : Space d)) ∉ Finset.univ.image f := by
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    exact hne (congrArg Prod.fst hi).symm
  have hm : (∑ _ : Fin n, (1:ℝ)) ≠ 0 := by simp [hn.ne']
  have hedges : (star (-u) e (fun _ => 1) (fun _ => 1)).edges =
      insert (-u,0) (Finset.univ.image f) := by
    simp only [star,one_smul,if_neg (not_or.mpr ⟨hne,hm⟩),f]
  unfold degree
  rw [hedges,Finset.filter_true_of_mem,Finset.card_insert_of_notMem hs,
    Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_fin]
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact Or.inr rfl
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact Or.inl rfl

/-- All subset norms depend only on the Gram matrix of the sink directions.
This allows the axial and transverse frames to be chosen independently. -/
lemma frame_norm {q : ℕ} (p : ℝ) (u : Space d) (hu : ‖u‖ = 1)
    (v : Fin q → Space d) (hv : Orthonormal ℝ v) (hperp : ∀ j, ⟪u,v j⟫ = 0)
    (E : Fin q → Space q) (hE : Orthonormal ℝ E) (I : Finset (Fin q × Bool)) :
    let b := (2*(q:ℝ))^(p-1)
    ‖∑ i ∈ I, (b • u + Real.sqrt (1-b^2) • anti v i)‖ =
      ‖∑ i ∈ I, crossDirs E p i‖ := by
  dsimp only
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,sum_inner,sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum,inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hrev (a) : ⟪v a,u⟫ = 0 := (real_inner_comm _ _).trans (hperp a)
  simp only [crossDirs,latitude,GS.Multiscale.cat_inner,anti,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,hrev,hperp,
    real_inner_self_eq_norm_sq,hu,one_pow,mul_zero,zero_mul,add_zero,zero_add,mul_one,
    orthonormal_iff_ite.mp hv,orthonormal_iff_ite.mp hE]
  rw [norm_smul,Real.norm_eq_abs,hu,mul_one,sq_abs,pow_two]

/-- Corollary 4.1. The antipodal orthonormal construction is an optimal star of
degree 2d−1 exactly in the stated parameter region. -/
theorem cross_polytope (hd : 4 ≤ d) (p : ℝ) (hp : 1 / 2 < p) (hp' : p < 1)
    (u : Space d) (hu : ‖u‖ = 1) (v : Fin (d - 1) → Space d)
    (hv : Orthonormal ℝ v) (hperp : ∀ j, ⟪u, v j⟫ = 0) :
    let G := star (-u) (crossDirection p u v) (fun _ => 1) (fun _ => 1)
    (Optimal p G ∧ degree G 0 = 2 * d - 1) ↔
      ((d : ℝ) - 2) * (2 * (d : ℝ) - 2) ^ (-2 * (1 - p)) ≤
        ((d : ℝ) - 1) ^ (2 * p - 1) - 1 := by
  let q := d-1
  have hq : 3 ≤ q := by unfold q; omega
  let E : Fin q → Space q := EuclideanSpace.basisFun (Fin q) ℝ
  have hE : Orthonormal ℝ E := (EuclideanSpace.basisFun (Fin q) ℝ).orthonormal
  let b := (2*(q:ℝ))^(p-1)
  let c := Real.sqrt (1-b^2)
  let e := crossDirection p u v
  let ι := crossIndex q
  have ee (i : Fin q × Bool) : e (ι i) = b • u + c • anti v i :=
    crossIndex_apply p u v i
  have norm_eq (I : Finset (Fin q × Bool)) :
      ‖∑ i ∈ I, e (ι i)‖ = ‖∑ i ∈ I, crossDirs E p i‖ := by
    simp only [ee]
    exact frame_norm p u hu v hv hperp E hE I
  have unit (j) : ‖e j‖ = 1 := by
    obtain ⟨i,rfl⟩ := ι.surjective j
    have hi := norm_eq {i}
    simpa [crossDirs_unit hq E hE hp'] using hi
  obtain ⟨hb,hb'⟩ := cross_latitude_range hq hp'
  change 0 < b at hb
  change b < 1 at hb'
  have hc : 0 < c := Real.sqrt_pos.mpr (by nlinarith)
  have inj : Function.Injective e := by
    have hi : Function.Injective (anti v) := anti_injective v hv.norm_eq_one
      (μ:=0) le_rfl zero_lt_one (by intro i j ne; rw [hv.2 ne,abs_zero])
    intro i j hij
    obtain ⟨a,rfl⟩ := ι.surjective i
    obtain ⟨a',rfl⟩ := ι.surjective j
    rw [ee,ee] at hij
    exact congrArg ι (hi (smul_right_injective _ hc.ne' (add_left_cancel hij)))
  have sep (i) : -u ≠ e i := by
    obtain ⟨j,rfl⟩ := ι.surjective i
    intro h
    have he := congrArg (fun y => ⟪u,y⟫) h
    simp only [ee,inner_neg_right,real_inner_self_eq_norm_sq,hu,one_pow,inner_add_right,
      real_inner_smul_right,anti,hperp,mul_zero,add_zero,mul_one] at he
    linarith
  have bal : (∑ i, e i) = ((2*q:ℕ):ℝ)^p • u := by
    rw [← ι.sum_comp e]
    have hz : (∑ i, c • anti v i) = 0 := by rw [← Finset.smul_sum,anti_sum_all,smul_zero]
    simp only [ee,Finset.sum_add_distrib,hz,add_zero,
      Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
      ← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    rw [Nat.mul_comm q 2]
    push_cast
    have h : (2*(q:ℝ))*b = (2*(q:ℝ))^p := by
      unfold b
      have hi := Real.rpow_add (by positivity : 0 < 2*(q:ℝ)) (1:ℝ) (p-1)
      rw [Real.rpow_one,show 1+(p-1)=p by ring] at hi
      exact hi.symm
    rw [h]
    change ((2*(q:ℝ))^p) • u + (∑ i : Fin q × Bool,c • anti v i) = _
    rw [hz,add_zero]
  have data : SinkData e (fun _ => 1) (fun _ => 1) :=
    ⟨fun i => ⟨unit i,one_pos,one_pos⟩,by simpa using inj⟩
  have criterion := (star_criterion p hp hp' e _ _ data).1 u 1 hu one_pos
    (fun i => by simpa using sep i)
  have main : Optimal p (star (-u) e (fun _ => 1) (fun _ => 1)) ↔
      ∀ I : Finset (Fin (2*q)), ‖∑ i ∈ I, e i‖ ≤ (I.card:ℝ)^p := by
    simpa [SubsetTests,bal,q] using criterion
  have dg := star_degree (by omega : 0 < 2*q) e inj u hu
  have deg : degree (star (-u) e (fun _ => 1) (fun _ => 1)) 0 = 2*d-1 := by
    change degree (star (-u) e (fun _ => 1) (fun _ => 1)) 0 = 2*q+1 at dg
    unfold q at dg
    omega
  dsimp only
  rw [and_iff_left deg,main]
  have target : ((d:ℝ)-2) * (2*(d:ℝ)-2)^(-2*(1-p)) ≤ ((d:ℝ)-1)^(2*p-1)-1 ↔
      crossEndpoint q p := by
    have hq' : (q:ℝ) = (d:ℝ)-1 := by unfold q; rw [Nat.cast_sub (by omega),Nat.cast_one]
    unfold crossEndpoint
    rw [hq',show (d:ℝ)-1-1=(d:ℝ)-2 by ring,show 2*((d:ℝ)-1)=2*(d:ℝ)-2 by ring,
      show -2*(1-p)=2*(p-1) by ring]
  rw [target,← crossCuts_iff_endpoint hq E hE hp hp']
  constructor
  · intro h I
    have t := h (I.map ι.toEmbedding)
    rw [Finset.sum_map,Finset.card_map] at t
    rw [← norm_eq]
    exact t
  · intro h I
    have t := h (I.map ι.symm.toEmbedding)
    rw [← norm_eq,Finset.sum_map,Finset.card_map] at t
    simpa using t

end PalomarGilbertSteiner
