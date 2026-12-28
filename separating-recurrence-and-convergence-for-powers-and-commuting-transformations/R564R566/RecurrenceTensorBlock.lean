module
public import R564R566.ActualFiniteTable
public import R564R566.MixedRadixLiteral
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open Finset MeasureTheory
namespace PTZ.R564R566

def tensorBlockDim (r d:ℕ) : ℕ := Fintype.card (Fin r×Fin d)

def tensorCoord (r d:ℕ) : Fin r×Fin d ≃ Fin (tensorBlockDim r d) := Fintype.equivFin _

def tensorUnpack (r d:ℕ) (x:Fin (tensorBlockDim r d)→ℤ) : Fin r→Lattice d :=
  fun j i=>x (tensorCoord r d (j,i))

def tensorPack (r d:ℕ) (x:Fin r→Lattice d) : Fin (tensorBlockDim r d)→ℤ :=
  fun i=>x ((tensorCoord r d).symm i).1 ((tensorCoord r d).symm i).2

def tensorPackAdd (r d:ℕ) : (Fin r→Lattice d) ≃+ (Fin (tensorBlockDim r d)→ℤ) where
  toFun:=tensorPack r d
  invFun:=tensorUnpack r d
  left_inv x:=by ext j i; simp [tensorPack,tensorUnpack]
  right_inv x:=by ext i; simp [tensorPack,tensorUnpack]
  map_add' x y:=rfl

def tensorBlockA (p r:ℕ) [Fact p.Prime] (x y:Fin (tensorBlockDim r (2*p-2))→ℤ) : UnitAddCircle :=
  ∑ j:Fin r,circularA p (tensorUnpack r (2*p-2) x j) (tensorUnpack r (2*p-2) y j)

def tensorBlockB (p r:ℕ) [Fact p.Prime] (x y:Fin (tensorBlockDim r (2*p-2))→ℤ) : UnitAddCircle :=
  ∑ j:Fin r,circularB p (tensorUnpack r (2*p-2) x j) (tensorUnpack r (2*p-2) y j)

def tensorBlockLabel (p r:ℕ) [Fact p.Prime] (h:Fin (tensorBlockDim r (2*p-2))→ℤ) : UnitAddCircle :=
  ZMod.toAddCircle (∑ j:Fin r,labelQ p (tensorUnpack r (2*p-2) h j))

theorem tensorBlockLabel_pack (p r:ℕ) [Fact p.Prime] (h:Fin r→Lattice (2*p-2)) :
    tensorBlockLabel p r (tensorPack r _ h)=ZMod.toAddCircle (∑j,labelQ p (h j)) := by
  simp only [tensorBlockLabel]
  rw [show tensorUnpack r (2*p-2) (tensorPack r (2*p-2) h) = h from (tensorPackAdd r _).left_inv h]

theorem physical_step_circuit {p:ℕ} [Fact p.Prime] (hp:2 < p)
    (e:PhysicalRow (2*p-2)) (x y:Lattice (2*p-2)) :
    circularA p (x+physicalStep e) y-circularA p x y+
      circularB p x (y+physicalStep e)-circularB p x y=ZMod.toAddCircle (labelQ p (physicalStep e)) := by
  rcases physicalStep_direction e with ⟨i,t,ht⟩|⟨t,ht⟩
  · rw [ht]
    exact circle_increment_of_label (direction_axis hp x t i).1
  · rw [ht]
    exact circle_increment_of_label (direction_diag hp x t).1

theorem physical_step_label_neg {p:ℕ} [Fact p.Prime] (hp:2 < p) (e:PhysicalRow (2*p-2)) :
    labelQ p (-physicalStep e) = -labelQ p (physicalStep e) := by
  rcases physicalStep_direction e with ⟨i,t,ht⟩|⟨t,ht⟩
  · rw [ht,←neg_smul]
    rw [(direction_axis hp 0 t i).2,(direction_axis hp 0 (-t) i).2,neg_zero]
  · rw [ht,←neg_smul]
    rw [(direction_diag hp 0 t).2,(direction_diag hp 0 (-t)).2,Int.cast_neg]

def tensorRowDigits (p r:ℕ) (S:Finset (PhysicalRow (2*p-2))) :
    Finset (Fin (tensorBlockDim r (2*p-2))→ℤ) :=
  univ.image fun e:Fin r→S=>tensorPack r (2*p-2) (fun j=>physicalStep (e j).val)

def tensorRecDigits (p r:ℕ) [Fact p.Prime] (S:Finset (PhysicalRow (2*p-2))) (w:ℝ) :
    Finset (Fin (tensorBlockDim r (2*p-2))→ℤ) :=
  (tensorRowDigits p r S).filter fun h=>h=0 ∨ 3*w/2≤‖tensorBlockLabel p r h‖

theorem tensorRecDigits_zero {p r:ℕ} [Fact p.Prime] {S:Finset (PhysicalRow (2*p-2))}
    (h0:physicalZero _ ∈ S) (w:ℝ) : 0∈tensorRecDigits p r S w := by
  rw [tensorRecDigits,mem_filter]
  refine ⟨?_,Or.inl rfl⟩
  apply mem_image.mpr
  refine ⟨fun _=>⟨physicalZero _,h0⟩,mem_univ _,?_⟩
  simp only [physicalZero_step]
  ext i; rfl

theorem tensorRecDigits_neg {p r:ℕ} [Fact p.Prime] (hp:2 < p) {S:Finset (PhysicalRow (2*p-2))}
    (hSym:∀e∈S,physicalNeg e∈S) {w:ℝ} {h:Fin (tensorBlockDim r (2*p-2))→ℤ}
    (hh:h∈tensorRecDigits p r S w) : -h∈tensorRecDigits p r S w := by
  rw [tensorRecDigits,mem_filter] at hh ⊢
  obtain ⟨hm,hh⟩ := hh
  obtain ⟨e,he,rfl⟩ := mem_image.mp hm
  let g : Fin r→S := fun j=>⟨physicalNeg (e j).val,hSym _ (e j).property⟩
  have hg : tensorPack r (2*p-2) (fun j=>physicalStep (g j).val) =
      -tensorPack r (2*p-2) (fun j=>physicalStep (e j).val) := by
    ext i; simp [g,tensorPack,physicalNeg_step]
  refine ⟨mem_image.mpr ⟨g,mem_univ _,hg⟩,?_⟩
  rcases hh with hh|hh
  · exact Or.inl (by simp [hh])
  · right
    rw [←hg,tensorBlockLabel_pack]
    rw [tensorBlockLabel_pack] at hh
    simp only [g,physicalNeg_step,physical_step_label_neg hp,sum_neg_distrib,map_neg,norm_neg]
    exact hh

theorem tensor_circuit {p r:ℕ} [Fact p.Prime] (hp:2 < p) {S:Finset (PhysicalRow (2*p-2))} {w:ℝ}
    {h:Fin (tensorBlockDim r (2*p-2))→ℤ} (hh:h∈tensorRecDigits p r S w)
    (x y:Fin (tensorBlockDim r (2*p-2))→ℤ) :
    tensorBlockA p r (x+h) y - tensorBlockA p r x y +
      tensorBlockB p r x (y+h)-tensorBlockB p r x y = tensorBlockLabel p r h := by
  rw [tensorRecDigits,mem_filter] at hh
  obtain ⟨e,_,rfl⟩ := mem_image.mp hh.1
  unfold tensorBlockA tensorBlockB
  rw [tensorBlockLabel_pack,map_sum]
  simp only [←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl; intro j hj
  have hP : tensorUnpack r (2*p-2) (tensorPack r (2*p-2) (fun j=>physicalStep (e j).val)) =
      fun j=>physicalStep (e j).val := (tensorPackAdd r (2*p-2)).left_inv (fun j=>physicalStep (e j).val)
  have he : tensorUnpack r (2*p-2) (x+tensorPack r _ (fun j=>physicalStep (e j).val)) =
      tensorUnpack r (2*p-2) x+fun j=>physicalStep (e j).val := by
    change (tensorPackAdd r _).symm (x+tensorPack r _ _) = _
    rw [map_add]; exact congrArg (_+·) hP
  have hy : tensorUnpack r (2*p-2) (y+tensorPack r _ (fun j=>physicalStep (e j).val)) =
      tensorUnpack r (2*p-2) y+fun j=>physicalStep (e j).val := by
    change (tensorPackAdd r _).symm (y+tensorPack r _ _) = _
    rw [map_add]; exact congrArg (_+·) hP
  rw [he,hy]
  exact physical_step_circuit hp (e j).val _ _

theorem halfPrime_label_large {p:ℕ} [Fact p.Prime] (hp:2 < p) {w:ℝ}
    (hLarge: 3*w/2≤1/2-1/(p:ℝ)) :
    3*w/2≤‖ZMod.toAddCircle ((p/2:ℕ):ZMod p)‖ := by
  have hp0 : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hlt : p/2 < p := by omega
  rw [ZMod.toAddCircle_apply,ZMod.val_natCast_of_lt hlt]
  have hupper : ((p/2:ℕ):ℝ)/(p:ℝ)≤1/2 := by
    apply (div_le_iff₀ hp0).mpr
    have h : 2*(p/2)≤p := by omega
    have hh : (2:ℝ)*((p/2:ℕ):ℝ)≤(p:ℝ) := by exact_mod_cast h
    linarith
  have hnon : 0≤((p/2:ℕ):ℝ)/(p:ℝ) := by positivity
  rw [(AddCircle.norm_coe_eq_abs_iff (p:=1) (by norm_num)).mpr (by rw [abs_of_nonneg hnon]; norm_num; exact hupper),
    abs_of_nonneg hnon]
  apply hLarge.trans
  have hlow : p≤2*(p/2)+1 := by omega
  have hlow' : (p:ℝ)≤2*((p/2:ℕ):ℝ)+1 := by exact_mod_cast hlow
  apply (le_div_iff₀ hp0).mpr
  field_simp
  nlinarith

end PTZ.R564R566
