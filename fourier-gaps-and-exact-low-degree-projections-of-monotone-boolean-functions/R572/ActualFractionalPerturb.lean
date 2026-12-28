module
public import R572.ActualFractionalKernel
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def perturbLimit (h z:ℝ) : ℝ := if 0<z then (1-h)/z else h/(-z)

theorem perturbLimit_pos {h z:ℝ} (hh:0<h∧h<1) (hz:z≠0) : 0<perturbLimit h z := by
  unfold perturbLimit
  split_ifs with hZ
  · exact div_pos (sub_pos.mpr hh.2) hZ
  · exact div_pos hh.1 (neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hZ) hz))

theorem perturbLimit_interval {h z t:ℝ} (hh:0<h∧h<1) (hz:z≠0) (ht:0≤t) (htl:t≤perturbLimit h z) :
    h+t*z∈Icc (0:ℝ) 1 := by
  unfold perturbLimit at htl
  by_cases hp:0<z
  · rw [if_pos hp] at htl
    have H: t*z≤1-h:=(le_div_iff₀ hp).mp htl
    exact ⟨by linarith [mul_nonneg ht hp.le],by linarith⟩
  · rw [if_neg hp] at htl
    have hn:z<0:=lt_of_le_of_ne (le_of_not_gt hp) hz
    have H:t*(-z)≤h:=(le_div_iff₀ (neg_pos.mpr hn)).mp htl
    exact ⟨by linarith,by linarith [mul_nonpos_of_nonneg_of_nonpos ht hn.le,hh.2]⟩

theorem perturbLimit_end {h z:ℝ} (hh:0<h∧h<1) (hz:z≠0) :
    h+perturbLimit h z*z=0∨h+perturbLimit h z*z=1 := by
  unfold perturbLimit
  by_cases hp:0<z
  · rw [if_pos hp];right;field_simp <;> ring
  · rw [if_neg hp];left;field_simp <;> ring

theorem fractional_perturbation {n d:ℕ} (A:Finset (Cube n)) (H:Cube n→ℝ)
    (hRange:∀x,H x∈Icc (0:ℝ) 1)
    (hLarge:(lowIndex n d).card<(fractionalSet A H).card) :
    ∃ F:Cube n→ℝ, (∀x,F x∈Icc (0:ℝ) 1) ∧ (∀x∉A,F x=H x) ∧
      (∀S:Finset (Fin n),S.card≤d→moment F S=moment H S) ∧
      (fractionalSet A F).card<(fractionalSet A H).card := by
  let J:=fractionalSet A H
  obtain ⟨z,⟨x,hx,hxz⟩,hZero,hNull⟩:=fractional_null_vector (d:=d) J hLarge
  let K:=J.filter (fun x=>z x≠0)
  have hK:K.Nonempty:=⟨x,Finset.mem_filter.mpr ⟨hx,hxz⟩⟩
  obtain ⟨y,hy,hMin⟩:=Finset.exists_min_image K (fun x=>perturbLimit (H x) (z x)) hK
  let t:=perturbLimit (H y) (z y)
  have hyJ:y∈J:=(Finset.mem_filter.mp hy).1
  have hyz:z y≠0:=(Finset.mem_filter.mp hy).2
  have hyF:0<H y ∧ H y<1:=(Finset.mem_filter.mp hyJ).2
  have ht:0<t:=perturbLimit_pos hyF hyz
  let F:=fun x=>H x+t*z x
  have hFR (x:Cube n):F x∈Icc (0:ℝ) 1 := by
    by_cases hz:z x=0
    · unfold F;rw [hz,mul_zero,add_zero];exact hRange x
    · have hJ:x∈J:=by by_contra! h;exact hz (hZero x h)
      have hK:x∈K:=Finset.mem_filter.mpr ⟨hJ,hz⟩
      exact perturbLimit_interval (Finset.mem_filter.mp hJ).2 hz ht.le (hMin x hK)
  have hEnd:F y=0∨F y=1:=perturbLimit_end hyF hyz
  have hEq (x:Cube n) (hx:x∉J):F x=H x:=by unfold F;rw [hZero x hx,mul_zero,add_zero]
  have hEqA (x:Cube n) (hx:x∉A):F x=H x:=hEq x (fun h=>hx (Finset.mem_filter.mp h).1)
  have hSub:fractionalSet A F⊆J := by
    intro x hx
    by_contra! h
    have he:=hEq x h
    have hh:=Finset.mem_filter.mp hx
    rw [he] at hh
    exact h (Finset.mem_filter.mpr hh)
  have hyN:y∉fractionalSet A F := by
    intro h
    have hh:= (Finset.mem_filter.mp h).2
    rcases hEnd with h|h <;> linarith [hh.1,hh.2]
  refine ⟨F,hFR,hEqA,?_,?_⟩
  · intro S hS
    unfold F;rw [moment_add_smul,hNull S hS,mul_zero,add_zero]
  · exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSub,fun h=>hyN (h.symm ▸ hyJ)⟩)

theorem fractional_reduce {n d:ℕ} (A:Finset (Cube n)) (H:Cube n→ℝ)
    (hRange:∀x,H x∈Icc (0:ℝ) 1) :
    ∃ F:Cube n→ℝ, (∀x,F x∈Icc (0:ℝ) 1) ∧ (∀x∉A,F x=H x) ∧
      (∀S:Finset (Fin n),S.card≤d→moment F S=moment H S) ∧
      (fractionalSet A F).card≤(lowIndex n d).card := by
  let good (F:Cube n→ℝ):Prop:=(∀x,F x∈Icc (0:ℝ) 1) ∧ (∀x∉A,F x=H x) ∧
      (∀S:Finset (Fin n),S.card≤d→moment F S=moment H S)
  have hex:∃ k:ℕ,∃ F:Cube n→ℝ,good F ∧ (fractionalSet A F).card=k :=
    ⟨(fractionalSet A H).card,H,⟨hRange,fun _ _=>rfl,fun _ _=>rfl⟩,rfl⟩
  obtain ⟨F,hF,hCard⟩:=Nat.find_spec hex
  refine ⟨F,hF.1,hF.2.1,hF.2.2,?_⟩
  by_contra! hLarge
  obtain ⟨U,hUrange,hUout,hMom,hLess⟩:=fractional_perturbation (d:=d) A F hF.1 hLarge
  have hGood:good U := ⟨hUrange,fun x hx=>(hUout x hx).trans (hF.2.1 x hx),
    fun S hS=>(hMom S hS).trans (hF.2.2 S hS)⟩
  have hMin:=Nat.find_min' hex (show ∃ V:Cube n→ℝ,good V∧(fractionalSet A V).card=(fractionalSet A U).card from ⟨U,hGood,rfl⟩)
  omega

end R572
