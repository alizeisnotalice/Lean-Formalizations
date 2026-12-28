module
public import R564R566.OrderedIsolation
@[expose] public section
noncomputable section
namespace PTZ.R564R566

def normalizedLetter {B : Type*} [DecidableEq B] (b0 b : B) :
    FreeGroup {z:B // z ≠ b0} := if h : b≠b0 then FreeGroup.of ⟨b,h⟩ else 1

theorem normalizedLetter_base {B : Type*} [DecidableEq B] (b0 : B) :
    normalizedLetter b0 b0 = 1 := by simp [normalizedLetter]

theorem normalizedLetter_square {B : Type*} [DecidableEq B] (b0 b : B) :
    squareEnd _ (normalizedLetter b0 b) = normalizedLetter b0 b ^ 2 := by
  unfold normalizedLetter
  split <;> simp [squareEnd_of]

def normalizedProjection {E B : Type*} [DecidableEq B] (b0 : B) (row : E→B) :
    FreeGroup E →* FreeGroup {z:B // z≠b0} := FreeGroup.lift (normalizedLetter b0 ∘ row)

theorem normalizedProjection_square {E B : Type*} [DecidableEq B] (b0 : B) (row : E→B) (w : FreeGroup E) :
    normalizedProjection b0 row (squareEnd E w) = squareEnd _ (normalizedProjection b0 row w) := by
  have h : (normalizedProjection b0 row).comp (squareEnd E) =
      (squareEnd _).comp (normalizedProjection b0 row) := by
    apply FreeGroup.ext_hom
    intro e
    simp [normalizedProjection,squareEnd_of,normalizedLetter_square]
  exact DFunLike.congr_fun h w

theorem label_square {E A : Type*} [CommGroup A] (lab : FreeGroup E →* A) (w : FreeGroup E) :
    lab (squareEnd E w) = lab w ^ 2 := by
  have h : lab.comp (squareEnd E) = (powMonoidHom 2).comp lab := by
    apply FreeGroup.ext_hom
    intro e
    simp [squareEnd_of]
  exact DFunLike.congr_fun h w

theorem raise_one_level {p : ℕ} [Fact p.Prime] {I E : Type*}
    {B : I→Type*} [∀ i,DecidableEq (B i)] (b0 : ∀ i,B i) (row : E→∀ i,B i)
    (lab : FreeGroup E→*Multiplicative (ZMod p)) (n : ℕ) (w : FreeGroup E)
    (hFactor : (2:ZMod p)-(2^(n+1):ℕ)≠0)
    (hw : ∀ i,normalizedProjection (b0 i) (fun e=>row e i) w ∈ freeLC _ n)
    (hnon : lab w ≠ 1) :
    ∃ v : FreeGroup E, (∀ i,normalizedProjection (b0 i) (fun e=>row e i) v ∈ freeLC _ (n+1)) ∧ lab v≠1 := by
  refine ⟨squareEnd E w / w^(2^(n+1)),?_,?_⟩
  · intro i
    let π := normalizedProjection (b0 i) (fun e=>row e i)
    change π (squareEnd E w / w^(2^(n+1))) ∈ freeLC _ (n+1)
    rw [map_div,map_pow,normalizedProjection_square]
    exact QuotientGroup.eq_iff_div_mem.mp (squareEnd_LC n _ (hw i))
  · intro he
    apply hnon
    have hh := congrArg Multiplicative.toAdd he
    rw [map_div,map_pow,label_square] at hh
    change (2:ℕ) • (lab w).toAdd - (2^(n+1):ℕ) • (lab w).toAdd = 0 at hh
    rw [nsmul_eq_mul,nsmul_eq_mul,←sub_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left hFactor

theorem raise_all_levels {p : ℕ} [Fact p.Prime] {I E : Type*}
    {B : I→Type*} [∀ i,DecidableEq (B i)] (b0 : ∀ i,B i) (row : E→∀ i,B i)
    (lab : FreeGroup E→*Multiplicative (ZMod p)) (depth : ℕ) (hdepth : 1≤depth)
    (hFactor : ∀ n,1≤n→n<depth→(2:ZMod p)-(2^(n+1):ℕ)≠0)
    (w : FreeGroup E)
    (hw : ∀ i,normalizedProjection (b0 i) (fun e=>row e i) w ∈ freeLC _ 1)
    (hnon : lab w≠1) :
    ∃ v : FreeGroup E, (∀ i,normalizedProjection (b0 i) (fun e=>row e i) v ∈ freeLC _ depth) ∧ lab v≠1 := by
  have h : ∀ n,1≤n→n≤depth→∃ v : FreeGroup E,
      (∀ i,normalizedProjection (b0 i) (fun e=>row e i) v ∈ freeLC _ n) ∧ lab v≠1 := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => intro h; exact ⟨w,hw,hnon⟩
    | succ n hn ih =>
      intro hle
      obtain ⟨v,hv,hl⟩ := ih (by omega)
      exact raise_one_level b0 row lab n v (hFactor n hn (by omega)) hv hl
  exact h depth hdepth le_rfl

end PTZ.R564R566
