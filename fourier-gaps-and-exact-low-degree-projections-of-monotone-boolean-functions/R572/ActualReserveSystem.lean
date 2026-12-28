module
public import R572.ActualReserveBudget
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

structure ReserveSystem (n d:ℕ) where
  embedding : ∀ op:ReserveOperation n d,Fin (reserveDegree op)×Fin 3 ↪ Fin n
  primary : ∀ op,switchPrimary (embedding op)=reserveMonomial op
  code : ReserveDirection n d→Cube (n/2)
  separated : ∀i j,i≠j → 6*d<(differingCoords (code i) (code j)).card

theorem exists_reserveSystem {n d:ℕ} (hnd:3*d≤n)
    (hCode:Fintype.card (ReserveDirection n d)*(lowIndex (n/2) (6*d)).card≤2^(n/2)) :
    Nonempty (ReserveSystem n d) := by
  have hE:∀op:ReserveOperation n d,∃e:Fin (reserveDegree op)×Fin 3↪Fin n,switchPrimary e=reserveMonomial op := by
    intro op
    have h:=reserveDegree_le op
    exact exists_switch_embedding (reserveMonomial op) (by change 3*reserveDegree op≤n;omega)
  choose e he using hE
  obtain ⟨c,hc⟩:=exists_separated_labels (n/2) (6*d) hCode
  exact ⟨⟨e,he,c,hc⟩⟩

def ReserveSystem.base {n d:ℕ} (D:ReserveSystem n d) (op:ReserveOperation n d) (a:Cube (reserveDegree op)):Cube n :=
  pairCode (D.code ⟨op,a⟩)

def ReserveSystem.vertex {n d:ℕ} (D:ReserveSystem n d) (z:ReservePoint n d):Cube n :=
  switchVertex (D.embedding z.1) (D.base z.1) z.2.1 z.2.2

def ReserveSystem.pointWeight {n d:ℕ} (z:ReservePoint n d):ℝ :=
  switchSign (reservePolarity z.1)*switchWeight z.2.1 z.2.2

theorem ReserveSystem.pointWeight_abs {n d:ℕ} (z:ReservePoint n d) : |ReserveSystem.pointWeight z|=1 := by
  unfold ReserveSystem.pointWeight
  rw [abs_mul,switchWeight_abs,mul_one]
  cases reservePolarity z.1 <;> norm_num [switchSign]

theorem ReserveSystem.pointWeight_values {n d:ℕ} (z:ReservePoint n d) : ReserveSystem.pointWeight z=1∨ReserveSystem.pointWeight z= -1 :=
  (abs_eq (by norm_num)).mp (ReserveSystem.pointWeight_abs z)

theorem ReserveSystem.vertex_incomparable {n d:ℕ} (D:ReserveSystem n d) {x y:ReservePoint n d} (hxy:x≠y) :
    ¬D.vertex x≤D.vertex y ∧ ¬D.vertex y≤D.vertex x := by
  rcases x with ⟨op,a,b⟩
  rcases y with ⟨op',a',b'⟩
  by_cases he:op=op'
  · subst op'
    by_cases ha:a=a'
    · subst a'
      have hb:b≠b':=fun h=>hxy (by rw [h])
      exact switch_same_direction_incomparable (D.embedding op) (D.base op) a hb
    · have hDir:(⟨op,a⟩:ReserveDirection n d)≠⟨op,a'⟩ := by
        intro h
        exact ha (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      exact switched_codes_incomparable (reserveDegree_le op) (reserveDegree_le op)
        (D.embedding op) (D.embedding op) (fun a=>D.code ⟨op,a⟩) (fun a=>D.code ⟨op,a⟩) a b a' b' (D.separated _ _ hDir)
  · have hDir:(⟨op,a⟩:ReserveDirection n d)≠⟨op',a'⟩ := fun h=>he (congrArg Sigma.fst h)
    exact switched_codes_incomparable (reserveDegree_le op) (reserveDegree_le op')
      (D.embedding op) (D.embedding op') (fun a=>D.code ⟨op,a⟩) (fun a=>D.code ⟨op',a⟩) a b a' b' (D.separated _ _ hDir)

theorem ReserveSystem.vertex_injective {n d:ℕ} (D:ReserveSystem n d) : Function.Injective D.vertex := by
  intro x y he
  by_contra! h
  exact (D.vertex_incomparable h).1 (he ▸ le_rfl)

def ReserveSystem.points {n d:ℕ} (D:ReserveSystem n d):Finset (Cube n) := Finset.univ.image D.vertex

theorem ReserveSystem.points_antichain {n d:ℕ} (D:ReserveSystem n d) : isAntichain D.points := by
  intro x hx y hy hne
  obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hy
  exact D.vertex_incomparable (fun h=>hne (congrArg D.vertex h))

theorem ReserveSystem.points_nonempty {n d:ℕ} (D:ReserveSystem n d) : D.points.Nonempty := by
  obtain ⟨z⟩:=reservePoint_nonempty n d
  exact ⟨D.vertex z,Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩⟩

theorem ReserveSystem.points_card {n d:ℕ} (D:ReserveSystem n d) :
    D.points.card=Fintype.card (ReservePoint n d) := by unfold ReserveSystem.points;rw [Finset.card_image_of_injective _ D.vertex_injective,Finset.card_univ]

theorem ReserveSystem.point_weight_interval {n d:ℕ} (D:ReserveSystem n d) {x:Cube n} (hx:x∈D.points) :
    weight x≤n/2+3*d ∧ n/2≤weight x+3*d := by
  obtain ⟨⟨op,a,b⟩,_,rfl⟩:=Finset.mem_image.mp hx
  have h:=switch_vertex_weight_interval (D.embedding op) (fun a=>D.code ⟨op,a⟩) a b
  change weight (D.vertex ⟨op,a,b⟩)≤n/2+3*reserveDegree op ∧ n/2≤weight (D.vertex ⟨op,a,b⟩)+3*reserveDegree op at h
  have hd:=reserveDegree_le op
  constructor <;> omega

def ReserveSystem.preset {n d:ℕ} (D:ReserveSystem n d) (x:Cube n) : Bool :=
  decide (∃z:ReservePoint n d,D.vertex z=x∧ReserveSystem.pointWeight z= -1)

theorem ReserveSystem.preset_vertex {n d:ℕ} (D:ReserveSystem n d) (z:ReservePoint n d) :
    D.preset (D.vertex z)=true↔ReserveSystem.pointWeight z= -1 := by
  unfold ReserveSystem.preset
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨u,hu,hW⟩
    have he:=D.vertex_injective hu
    rwa [he] at hW
  · intro hW
    exact ⟨z,rfl,hW⟩

theorem ReserveSystem.preset_flip_change {n d:ℕ} (D:ReserveSystem n d) (z:ReservePoint n d) :
    boolVal (!(D.preset (D.vertex z)))-boolVal (D.preset (D.vertex z))=ReserveSystem.pointWeight z := by
  rcases ReserveSystem.pointWeight_values z with h|h
  · have he:D.preset (D.vertex z)=false := by
      cases hp:D.preset (D.vertex z)
      · rfl
      · have he:ReserveSystem.pointWeight z= -1:=(D.preset_vertex z).mp hp
        linarith
    rw [he,h];norm_num [boolVal]
  · rw [(D.preset_vertex z).mpr h,h]
    norm_num [boolVal]

end R572
