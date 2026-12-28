module
public import R564R566.ExtractionRates
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open Finset MeasureTheory
namespace PTZ.R564R566

theorem cyclicOrder_gt {k K:ℕ} (hK:0 < K) : K < cyclicOrder k K := by
  unfold cyclicOrder
  rw [Nat.add_mul]
  omega

def intervalColumn (k K:ℕ) (hK:0 < K) : Fin K ↪ ZMod (cyclicOrder k K) where
  toFun i := (i.val+1:ℕ)
  inj' i j h := by
    letI : NeZero (cyclicOrder k K) := ⟨(lt_trans hK (cyclicOrder_gt (k:=k) hK)).ne'⟩
    have hi : i.val+1 < cyclicOrder k K := lt_of_le_of_lt (by omega) (cyclicOrder_gt hK)
    have hj : j.val+1 < cyclicOrder k K := lt_of_le_of_lt (by omega) (cyclicOrder_gt hK)
    have he := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] at he
    exact Fin.ext (by omega)

theorem intervalColumn_val (k K:ℕ) (hK:0 < K) (i:Fin K) :
    (intervalColumn k K hK i).val=i.val+1 := by
  letI : NeZero (cyclicOrder k K) := ⟨(lt_trans hK (cyclicOrder_gt (k:=k) hK)).ne'⟩
  exact ZMod.val_natCast_of_lt (lt_of_le_of_lt (by omega) (cyclicOrder_gt hK))

variable {Y:Type*} [Fintype Y] [DecidableEq Y]

def intervalPair (k K:ℕ) (hK:0 < K) : Y×Fin K ↪ Y×ZMod (cyclicOrder k K) where
  toFun x := (x.1,intervalColumn k K hK x.2)
  inj' x y h := by
    have h1 := congrArg (fun z:Y×ZMod (cyclicOrder k K)=>z.1) h
    have h2 := congrArg (fun z:Y×ZMod (cyclicOrder k K)=>z.2) h
    exact Prod.ext h1 ((intervalColumn k K hK).injective h2)

def cyclicExtension (k K:ℕ) (π:Y×Fin K→ℝ) (i:Y×ZMod (cyclicOrder k K)) : ℝ :=
  if h:0 < i.2.val ∧ i.2.val ≤ K then π (i.1,⟨i.2.val-1,by omega⟩) else 0

theorem cyclicExtension_apply (k K:ℕ) (hK:0 < K) (π:Y×Fin K→ℝ) (i:Y×Fin K) :
    cyclicExtension k K π (intervalPair k K hK i)=π i := by
  unfold cyclicExtension
  have he : (intervalPair k K hK i).2.val=i.2.val+1 := intervalColumn_val k K hK i.2
  have h:0 < (intervalPair k K hK i).2.val ∧ (intervalPair k K hK i).2.val ≤ K := by rw [he];omega
  rw [dif_pos h]
  congr 1
  exact Prod.ext rfl (Fin.ext (by change ((intervalPair k K hK i).2.val-1)=i.2.val; omega))

theorem intervalPair_range (k K:ℕ) (hK:0 < K) (i:Y×ZMod (cyclicOrder k K)) :
    i∈(univ : Finset (Y×Fin K)).map (intervalPair k K hK) ↔ 0 < i.2.val ∧ i.2.val ≤ K := by
  letI : NeZero (cyclicOrder k K) := ⟨(lt_trans hK (cyclicOrder_gt (k:=k) hK)).ne'⟩
  rw [mem_map]
  constructor
  · rintro ⟨j,_,rfl⟩
    change 0 < (intervalColumn k K hK j.2).val ∧ (intervalColumn k K hK j.2).val ≤ K
    rw [intervalColumn_val]
    omega
  · intro h
    let j:Y×Fin K := (i.1,⟨i.2.val-1,by omega⟩)
    refine ⟨j,mem_univ _,Prod.ext rfl ?_⟩
    apply ZMod.val_injective
    change (intervalColumn k K hK j.2).val=i.2.val
    rw [intervalColumn_val]
    dsimp [j];omega

theorem cyclicExtension_nonneg {k K:ℕ} {π:Y×Fin K→ℝ} (hπ:∀i,0 ≤ π i) (i:Y×ZMod (cyclicOrder k K)) :
    0 ≤ cyclicExtension k K π i := by unfold cyclicExtension;split<;>simp [hπ]

theorem cyclicExtension_sum {k K:ℕ} [NeZero (cyclicOrder k K)] (hK:0 < K) (π:Y×Fin K→ℝ) :
    ∑i,cyclicExtension k K π i=∑i,π i := by
  classical
  rw [←sum_subset (show (univ:Finset (Y×Fin K)).map (intervalPair k K hK) ⊆ univ from subset_univ _)]
  · rw [sum_map]
    exact sum_congr rfl (fun i hi=>cyclicExtension_apply k K hK π i)
  · intro i hi hn
    unfold cyclicExtension
    rw [dif_neg (fun h=>hn ((intervalPair_range k K hK i).mpr h))]

theorem cyclicExtension_cap {k K:ℕ} (π:Y×Fin K→ℝ) {M:ℝ} (hM:0 < M) (hCap:∀s,∑y,π (y,s) ≤ 1/M)
    (s:ZMod (cyclicOrder k K)) : ∑y,cyclicExtension k K π (y,s) ≤ 1/M := by
  by_cases h:0 < s.val ∧ s.val ≤ K
  · simpa only [cyclicExtension,dif_pos h] using hCap ⟨s.val-1,by omega⟩
  · simp only [cyclicExtension,dif_neg h,sum_const_zero]; positivity

theorem cyclicExtension_weighted {k K:ℕ} [NeZero (cyclicOrder k K)] (hK:0 < K) (π:Y×Fin K→ℝ)
    (F:Y×ZMod (cyclicOrder k K)→ℂ) :
    (∑i,(cyclicExtension k K π i:ℂ)*F i)=∑i,(π i:ℂ)*F (intervalPair k K hK i) := by
  classical
  rw [←sum_subset (show (univ:Finset (Y×Fin K)).map (intervalPair k K hK) ⊆ univ from subset_univ _)]
  · rw [sum_map]
    exact sum_congr rfl (fun i hi=>by rw [cyclicExtension_apply])
  · intro i hi hn
    have h : cyclicExtension k K π i=0 := by unfold cyclicExtension;rw [dif_neg (fun h=>hn ((intervalPair_range k K hK i).mpr h))]
    simp [h]

end PTZ.R564R566
