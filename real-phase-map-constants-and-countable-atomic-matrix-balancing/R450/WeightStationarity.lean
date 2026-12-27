module

public import R450.WeightSaddle
public import R450.MatrixDifferential
public import R450.DualStateTrace

@[expose] public section
namespace R450
open Matrix Set Filter
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable {𝕜:Type*} [RCLike 𝕜]
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
variable {k:ι→ℕ}

def varyAt (Z:WeightPair 𝕜 k) (i:ι) (D:Matrix (Fin (k i)) (Fin (k i)) 𝕜) (t:ℝ):
    WeightPair 𝕜 k :=
  (Function.update Z.1 i (congrPath (Z.1 i) D t),
    Function.update Z.2 i ((congrPath (Z.1 i) D t)⁻¹))

lemma varyAt_zero {Z:WeightPair 𝕜 k} (hZ:admissible Z) (i:ι) (D:Matrix (Fin (k i)) (Fin (k i)) 𝕜):
    varyAt Z i D 0=Z := by
  unfold varyAt
  rw [congrPath_zero,←(admissible_posDef hZ i).2.2,Function.update_eq_self,Function.update_eq_self]

lemma varyAt_eventually_admissible {Z:WeightPair 𝕜 k}(hZ:admissible Z)(i:ι)
    (D:Matrix (Fin (k i)) (Fin (k i)) 𝕜):
    ∀ᶠ t:ℝ in 𝓝 0,admissible (varyAt Z i D t) := by
  have hz:∀ᶠ t:ℝ in 𝓝 0,(congrPath (Z.1 i) D t).PosDef :=
    congrPath_eventually_posDef (admissible_posDef hZ i).1 D
  filter_upwards [hz] with t ht
  intro j
  by_cases hj:j=i
  · subst j
    simp only [varyAt,Function.update_self]
    exact ⟨ht.posSemidef,(Matrix.posDef_inv_iff.mpr ht).posSemidef,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ht.isUnit)⟩
  · simpa [varyAt,Function.update_of_ne hj] using hZ j

lemma varyAt_continuousAt {Z:WeightPair 𝕜 k}(hZ:admissible Z)(i:ι)
    (D:Matrix (Fin (k i)) (Fin (k i)) 𝕜):
    ContinuousAt (varyAt Z i D) 0 := by
  have h1:=congrPath_continuousAt (Z.1 i) D
  have h2:=congrPath_inv_continuousAt (admissible_posDef hZ i).1 D
  have hA: ContinuousAt (fun t:ℝ=>Function.update Z.1 i (congrPath (Z.1 i) D t)) 0 :=
    (continuousAt_const (y:=Z.1)).update i h1
  have hB: ContinuousAt (fun t:ℝ=>Function.update Z.2 i ((congrPath (Z.1 i) D t)⁻¹)) 0 :=
    (continuousAt_const (y:=Z.2)).update i h2
  exact hA.prodMk hB

lemma varyAt_norm_bound {Z:WeightPair 𝕜 k}(hZ:admissible Z)(i:ι)
    (D:Matrix (Fin (k i)) (Fin (k i)) 𝕜):
    ∀ᶠ t:ℝ in 𝓝 0,‖varyAt Z i D t‖≤‖Z‖+1 := by
  have h:ContinuousAt (fun t=>‖varyAt Z i D t‖) 0:=(varyAt_continuousAt hZ i D).norm
  have ht:Tendsto (fun t=>‖varyAt Z i D t‖) (𝓝 0) (𝓝 ‖Z‖):=by
    change Tendsto (fun t=>‖varyAt Z i D t‖) (𝓝 0) (𝓝 ‖varyAt Z i D 0‖) at h
    rw [varyAt_zero hZ] at h
    exact h
  exact ht.eventually (Iic_mem_nhds (by linarith:‖Z‖<‖Z‖+1))

def atomValue (U:Matrix n (Fin (k i)) 𝕜)(V:Matrix m (Fin (k i)) 𝕜)
    (ρ:Matrix n n 𝕜)(σ:Matrix m m 𝕜)
    (A B:Matrix (Fin (k i)) (Fin (k i)) 𝕜):ℝ :=
  rtrace (A*compression U ρ)+rtrace (B*compression V σ)

lemma stateValue_sum_atoms (U:∀i,Matrix n (Fin (k i)) 𝕜)(V:∀i,Matrix m (Fin (k i)) 𝕜)
    (Z:WeightPair 𝕜 k) (ρσ:StatePair 𝕜 n m) :
    stateValue U V Z ρσ=∑i,atomValue (U i) (V i) ρσ.1 ρσ.2 (Z.1 i) (Z.2 i) := by
  unfold stateValue atomValue
  rw [trace_leftSum,trace_leftSum,Finset.sum_add_distrib]

lemma varying_stateValue (U:∀i,Matrix n (Fin (k i)) 𝕜)(V:∀i,Matrix m (Fin (k i)) 𝕜)
    {Z:WeightPair 𝕜 k}(hZ:admissible Z)(ρσ:StatePair 𝕜 n m)
    (i:ι)(D:Matrix (Fin (k i)) (Fin (k i)) 𝕜)(t:ℝ):
    stateValue U V (varyAt Z i D t) ρσ =
      stateValue U V Z ρσ +
      atomValue (U i) (V i) ρσ.1 ρσ.2 (congrPath (Z.1 i) D t) ((congrPath (Z.1 i) D t)⁻¹) -
      atomValue (U i) (V i) ρσ.1 ρσ.2 (Z.1 i) (Z.2 i) := by
  rw [stateValue_sum_atoms,stateValue_sum_atoms]
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),←Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have heq:
      (∑j∈Finset.univ.erase i,atomValue (U j) (V j) ρσ.1 ρσ.2 ((varyAt Z i D t).1 j) ((varyAt Z i D t).2 j))
      =∑j∈Finset.univ.erase i,atomValue (U j) (V j) ρσ.1 ρσ.2 (Z.1 j) (Z.2 j) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [varyAt,Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [heq]
  simp only [varyAt,Function.update_self]
  ring

/-- Selected active states satisfy the genuine matrix stationarity equation at
every atom. No nonsingularity of either state compression is used. -/
theorem active_states_at_minimum [Nonempty n] [Nonempty m]
    (U:∀i,Matrix n (Fin (k i)) 𝕜)(V:∀i,Matrix m (Fin (k i)) 𝕜)
    {Z:WeightPair 𝕜 k}(hZ:admissible Z)
    (hmin:∀Y,admissible Y→costSum U V Z≤costSum U V Y):
    ∃ ρσ:StatePair 𝕜 n m,ρσ∈stateSet ∧ stateValue U V Z ρσ=costSum U V Z ∧
      ∀i,compression (V i) ρσ.2=Z.1 i*compression (U i) ρσ.1*Z.1 i := by
  obtain ⟨ρσ,hρσ,hactive,hlocal⟩:=state_saddle_at_minimum U V hZ hmin
  refine ⟨ρσ,hρσ,hactive,fun i=>?_⟩
  apply congrPath_stationary (Z.1 i) (compression (U i) ρσ.1) (compression (V i) ρσ.2)
    (admissible_posDef hZ i).1 (compress_psd _ hρσ.1.1) (compress_psd _ hρσ.2.1)
  intro D
  filter_upwards [varyAt_eventually_admissible hZ i D,varyAt_norm_bound hZ i D] with t ht htn
  have hh:=hlocal (varyAt Z i D t) (relaxed_of_admissible ht) htn
  rw [varying_stateValue U V hZ] at hh
  have heq:atomValue (U i) (V i) ρσ.1 ρσ.2 (Z.1 i) (Z.2 i)≤
      atomValue (U i) (V i) ρσ.1 ρσ.2 (congrPath (Z.1 i) D t) ((congrPath (Z.1 i) D t)⁻¹):=by linarith
  simpa [atomValue,congrPath_zero,(admissible_posDef hZ i).2.2] using heq

end
end R450
