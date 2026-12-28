module
public import Mathlib
@[expose] public section
noncomputable section
open scoped commutatorElement
namespace PTZ.R564R566

-- Index n=0 denotes the entire group, i.e. gamma_(n+1) in the article.
def freeLC (G : Type*) [Group G] (n : ℕ) : Subgroup G :=
  (⊤ : Subgroup G).lowerCentralSeries n

instance freeLC_normal (G : Type*) [Group G] (n : ℕ) : (freeLC G n).Normal := by
  unfold freeLC
  infer_instance

def squareEnd (α : Type*) : FreeGroup α →* FreeGroup α :=
  FreeGroup.lift fun a => FreeGroup.of a ^ 2

theorem squareEnd_of {α : Type*} (a : α) :
    squareEnd α (FreeGroup.of a) = FreeGroup.of a ^ 2 := by
  simp [squareEnd]

abbrev lcQuot (G : Type*) [Group G] (n : ℕ) := G ⧸ freeLC G (n+1)

def lcMap (G : Type*) [Group G] (n : ℕ) : G →* lcQuot G n :=
  QuotientGroup.mk' (freeLC G (n+1))

theorem lcMap_central {G : Type*} [Group G] (n : ℕ) {x : G}
    (hx : x ∈ freeLC G n) (y : G) :
    Commute (lcMap G n x) (lcMap G n y) := by
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [← map_commutatorElement]
  apply (QuotientGroup.eq_one_iff _).mpr
  exact Subgroup.commutator_mem_commutator hx (Subgroup.mem_top y)

theorem lcMap_central_all {G : Type*} [Group G] (n : ℕ) {x : G}
    (hx : x ∈ freeLC G n) (y : lcQuot G n) :
    Commute (lcMap G n x) y := by
  obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective (freeLC G (n+1)) y
  exact lcMap_central n hx z

theorem freeSquare_base {α : Type*} (x : FreeGroup α) :
    lcMap (FreeGroup α) 0 (squareEnd α x) = lcMap (FreeGroup α) 0 (x^2) := by
  let q := lcMap (FreeGroup α) 0
  change q (squareEnd α x) = q (x^2)
  induction x using FreeGroup.induction_on with
  | one => simp
  | of a => rw [squareEnd_of]
  | inv_of a ha => simp only [map_inv,map_pow] at *; rw [ha,inv_pow]
  | mul x y hx hy =>
    simp only [map_mul,map_pow] at *
    rw [hx,hy]
    exact ((lcMap_central 0 (show x ∈ freeLC (FreeGroup α) 0 from Subgroup.mem_top x) y).mul_pow 2).symm

theorem image_commutator_central {G : Type*} [Group G] (n : ℕ)
    {a : G} (ha : a ∈ freeLC G n) (b : G) (q : lcQuot G (n+1)) :
    Commute ⁅lcMap G (n+1) a,lcMap G (n+1) b⁆ q := by
  rw [← map_commutatorElement]
  exact lcMap_central_all (n+1) (Subgroup.commutator_mem_commutator ha (Subgroup.mem_top b)) q

def centralCommHom {G : Type*} [Group G] (n : ℕ) (a : G) (ha : a ∈ freeLC G n) :
    G →* lcQuot G (n+1) where
  toFun b := ⁅lcMap G (n+1) a,lcMap G (n+1) b⁆
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul,commutatorElement_mul_right_eq_mul_conj]
    have h := image_commutator_central n ha y (lcMap G (n+1) x)
    calc
      _ = ⁅lcMap G (n+1) a,lcMap G (n+1) x⁆ *
          (lcMap G (n+1) x * ⁅lcMap G (n+1) a,lcMap G (n+1) y⁆ *
           (lcMap G (n+1) x)⁻¹) := by group
      _ = _ := by rw [← h.eq]; group

theorem centralCommHom_apply {G : Type*} [Group G] (n : ℕ) (a : G) (ha : a ∈ freeLC G n) (b : G) :
    centralCommHom n a ha b = ⁅lcMap G (n+1) a,lcMap G (n+1) b⁆ := rfl

theorem centralCommHom_square {α : Type*} (n : ℕ) (a : FreeGroup α)
    (ha : a ∈ freeLC (FreeGroup α) n) (b : FreeGroup α) :
    centralCommHom n a ha (squareEnd α b) = centralCommHom n a ha b ^ 2 := by
  let h := centralCommHom n a ha
  change h (squareEnd α b) = h b ^ 2
  induction b using FreeGroup.induction_on with
  | one => simp
  | of c => rw [squareEnd_of,map_pow]
  | inv_of c hc => simp only [map_inv] at *; rw [hc,inv_pow]
  | mul x y hx hy =>
    simp only [map_mul] at *
    rw [hx,hy]
    exact ((image_commutator_central n ha x (h y)).mul_pow 2).symm

theorem squareEnd_LC {α : Type*} (n : ℕ) :
    ∀ x ∈ freeLC (FreeGroup α) n,
      lcMap (FreeGroup α) n (squareEnd α x) =
        lcMap (FreeGroup α) n (x ^ (2^(n+1))) := by
  induction n with
  | zero => intro x hx; exact freeSquare_base x
  | succ n ih =>
    intro x hx
    let G := FreeGroup α
    let q := lcMap G (n+1)
    let m := 2^(n+1)
    change q (squareEnd α x) = q (x ^ (2^(n+1+1)))
    change x ∈ Subgroup.closure {z : G | ∃ a ∈ freeLC G n, ∃ b ∈ (⊤ : Subgroup G), ⁅a,b⁆=z} at hx
    refine Subgroup.closure_induction (p:=fun z _ =>
      q (squareEnd α z) = q (z ^ (2^(n+1+1)))) ?_ ?_ ?_ ?_ hx
    · rintro z ⟨a,ha,b,hb,rfl⟩
      have he := ih a ha
      have hd : squareEnd α a / (a^m) ∈ freeLC G (n+1) := by
        apply (QuotientGroup.eq_iff_div_mem).mp
        exact he
      have hdc := lcMap_central_all (n+1) hd (q (squareEnd α b))
      have he' : q (squareEnd α a) = q (squareEnd α a / (a^m)) * q (a^m) := by
        rw [← map_mul]; congr 1; simp [div_eq_mul_inv,mul_assoc]
      rw [map_commutatorElement,map_commutatorElement]
      rw [he',commutatorElement_mul_left_eq_conj_mul]
      have hZero : ⁅q (squareEnd α a / a ^ m),q (squareEnd α b)⁆ = 1 :=
        commutatorElement_eq_one_iff_mul_comm.mpr hdc.eq
      have hC : Commute (q (squareEnd α a / a ^ m))
          ⁅q (a^m),q (squareEnd α b)⁆ := by
        exact lcMap_central_all (n+1) hd _
      rw [hZero,mul_one,hC.eq]
      simp [mul_assoc]
      have hL : Commute (q a) ⁅q a,q (squareEnd α b)⁆ :=
        (image_commutator_central n ha (squareEnd α b) (q a)).symm
      have hR : Commute (q a) ⁅q a,q b⁆ :=
        (image_commutator_central n ha b (q a)).symm
      have hh := centralCommHom_square n a ha b
      rw [centralCommHom_apply,centralCommHom_apply] at hh
      change ⁅q a,q (squareEnd α b)⁆ = ⁅q a,q b⁆^2 at hh
      rw [←hL.commutatorElement_pow_left m,hh,←pow_mul]
      rw [show 2^(n+1+1)=2*m by dsimp [m]; rw [pow_succ]; omega]
    · simp
    · intro a b ha hb ea eb
      simp only [map_mul,map_pow] at *
      rw [ea,eb]
      exact ((lcMap_central (n+1) ha b).mul_pow _).symm
    · intro a ha ea
      simp only [map_inv,map_pow] at *
      rw [ea,inv_pow]

end PTZ.R564R566
