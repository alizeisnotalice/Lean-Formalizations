module

public import Mathlib.Analysis.Normed.Lp.LittleLp.Single
public import Mathlib.Analysis.Normed.Lp.LittleLp.Complete
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Tactic

@[expose] public section

/-! Genuine finite-to-countable synthesis in a complete normed space and
finite row/column Schur bounds. This supplies the Banach-space right inverse
for the countable quilt sequence after the actual analytic bounds. -/
namespace R466.CD
noncomputable section
open Classical Filter
open scoped ENNReal BigOperators Topology

variable {ι Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
abbrev CDLp (ι : Type*) (p : ℝ≥0∞) := lp (fun _:ι=>ℂ) p

section synthesis
variable {p:ℝ≥0∞} [Fact (1≤p)] (hp : p≠⊤)
variable (V : ι→Y) (C : ℝ) (hC : 0≤C)
variable (hV : ∀ (s : Finset ι) (c : ι→ℂ),
    ‖∑i∈s,c i•V i‖≤C*‖∑i∈s,lp.single p i (c i)‖)

include hp hC hV in
theorem bounded_synthesis_summable (b : CDLp ι p) :
    Summable (fun i=>b i•V i) := by
  apply summable_iff_vanishing_norm.mpr
  intro ε hε
  have ht : 0<ε/(C+1) := div_pos hε (by linarith)
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp (lp.hasSum_single hp b).summable _ ht
  refine ⟨s,fun t ht' => ?_⟩
  exact (hV t b).trans_lt (by
    have hh:=hs t ht'
    have hN : 0≤‖∑i∈t,lp.single p i (b i)‖:=norm_nonneg _
    have hC' : 0<C+1 := by linarith
    have h := (lt_div_iff₀ hC').mp hh
    nlinarith)

include hp hV hC in
theorem bounded_synthesis_norm (b : CDLp ι p) :
    ‖∑'i,b i•V i‖≤C*‖b‖ := by
  have hx := (bounded_synthesis_summable hp V C hC hV b).hasSum.norm
  have hy := (lp.hasSum_single hp b).norm.const_mul C
  exact le_of_tendsto_of_tendsto hx hy (Eventually.of_forall fun s=>hV s b)

include hp hV hC in
def boundedSynthesis : CDLp ι p→L[ℂ]Y := by
  let L : CDLp ι p→ₗ[ℂ]Y :=
    { toFun := fun b=>∑'i,b i•V i
      map_add' := by
        intro b c
        simp only [FunLike.coe_add,Pi.add_apply,add_smul]
        exact (bounded_synthesis_summable hp V C hC hV b).tsum_add
          (bounded_synthesis_summable hp V C hC hV c)
      map_smul' := by
        intro a b
        simp only [FunLike.coe_smul,Pi.smul_apply,mul_smul]
        simpa only [smul_assoc,RingHom.id_apply] using
          (bounded_synthesis_summable hp V C hC hV b).tsum_const_smul a }
  exact L.mkContinuous C (bounded_synthesis_norm hp V C hC hV)

include hp hV hC in
theorem boundedSynthesis_norm (b : CDLp ι p) :
    ‖boundedSynthesis hp V C hC hV b‖≤C*‖b‖ :=
  bounded_synthesis_norm hp V C hC hV b

include hp hV hC in
set_option maxHeartbeats 1000000 in
theorem boundedSynthesis_single (j : ι) (c : ℂ) :
    boundedSynthesis hp V C hC hV (lp.single p j c)=c•V j := by
  change (∑'i,((lp.single p j c : CDLp ι p)) i•V i)=_
  rw [tsum_eq_single j]
  · simp
  · intro i hi; simp [lp.single_apply,hi]

end synthesis

lemma weighted_rpow_bound {J : Finset ι} (a z : ι→ℝ) {p δ : ℝ}
    (hp:1≤p) (hδ:0<δ) (ha:∀i∈J,0≤a i) (hz:∀i∈J,0≤z i)
    (hRow:∑i∈J,a i≤δ) :
    (∑i∈J,a i*z i)^p≤δ^(p-1)*∑i∈J,a i*z i^p := by
  let s:=∑i∈J,a i
  have hs : 0 ≤ s :=Finset.sum_nonneg ha
  by_cases h0:s=0
  · have ha0 : ∀i∈J,a i=0 := Finset.sum_eq_zero_iff_of_nonneg ha |>.mp h0
    have hA : ∑i∈J,a i*z i=0 := Finset.sum_eq_zero fun i hi=>by rw [ha0 i hi,zero_mul]
    have hB : ∑i∈J,a i*z i^p=0 := Finset.sum_eq_zero fun i hi=>by rw [ha0 i hi,zero_mul]
    rw [hA,hB,Real.zero_rpow (show p≠0 by linarith),mul_zero]
  have hs':0<s:=lt_of_le_of_ne hs (Ne.symm h0)
  have hW : ∑i∈J,a i/s=1 := by rw [←Finset.sum_div]; exact div_self h0
  have h := Real.rpow_arith_mean_le_arith_mean_rpow J
    (fun i=>a i/s) z (fun i hi=>div_nonneg (ha i hi) hs) hW hz hp
  have he : ∀i∈J,a i/s*z i=a i*z i/s := by intro i hi; ring
  have he' : ∀i∈J,a i/s*z i^p=a i*z i^p/s := by intro i hi; ring
  rw [Finset.sum_congr rfl he,Finset.sum_congr rfl he',←Finset.sum_div,←Finset.sum_div,
    Real.div_rpow (Finset.sum_nonneg fun i hi=>mul_nonneg (ha i hi) (hz i hi)) hs] at h
  have hS:0<s^p:=Real.rpow_pos_of_pos hs' _
  have hR := (div_le_iff₀ hS).mp h
  have he'' : (∑i∈J,a i*z i^p)/s*s^p=s^(p-1)*∑i∈J,a i*z i^p := by
    rw [div_eq_mul_inv,mul_assoc,←Real.rpow_neg_one,←Real.rpow_add hs']
    ring_nf
  rw [he''] at hR
  exact hR.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs hRow (by linarith))
    (Finset.sum_nonneg fun i hi=>mul_nonneg (ha i hi) (Real.rpow_nonneg (hz i hi) _)))

/-- Actual finite row/column Schur inequality for any real p≥1. -/
theorem finite_complex_schur (I J : Finset ι) (E : ι→ι→ℂ) (c:ι→ℂ)
    {p δ : ℝ} (hp:1≤p) (hδ:0<δ)
    (hr : ∀i,∑j∈J,‖E i j‖≤δ) (hc : ∀j,∑i∈I,‖E i j‖≤δ) :
    ∑i∈I,‖∑j∈J,E i j*c j‖^p ≤ δ^p*∑j∈J,‖c j‖^p := by
  calc
    _ ≤ ∑i∈I,δ^(p-1)*∑j∈J,‖E i j‖*‖c j‖^p := by
      apply Finset.sum_le_sum
      intro i hi
      exact (Real.rpow_le_rpow (norm_nonneg _)
        (by simpa only [norm_mul] using norm_sum_le J (fun j=>E i j*c j)) (by linarith)).trans
        (weighted_rpow_bound (fun j=>‖E i j‖) (fun j=>‖c j‖) hp hδ
          (fun j _=>norm_nonneg _) (fun j _=>norm_nonneg _) (hr i))
    _ = δ^(p-1)*∑j∈J,(∑i∈I,‖E i j‖)*‖c j‖^p := by
      rw [←Finset.mul_sum,Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_mul]
    _ ≤ δ^(p-1)*∑j∈J,δ*‖c j‖^p := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun j hj=>mul_le_mul_of_nonneg_right (hc j) (by positivity)
    _ = _ := by
      rw [←Finset.mul_sum,←mul_assoc, ← Real.rpow_add_one hδ.ne']
      congr 2
      ring

section matrix
variable {p:ℝ≥0∞} [Fact (1≤p)] (hp:p≠⊤)
variable (E:ι→ι→ℂ) {δ:ℝ} (hδ:0<δ)
variable (hr : ∀i (J:Finset ι),∑j∈J,‖E i j‖≤δ)
variable (hc : ∀j (I:Finset ι),∑i∈I,‖E i j‖≤δ)

include hp hδ hr hc in
lemma schur_column_mem (j : ι) : Memℓp (fun i=>E i j) p := by
  apply memℓp_gen' (C:=δ^p.toReal)
  intro I
  have hp' : 1≤p.toReal := by simpa using (ENNReal.toReal_mono hp (Fact.out : (1:ℝ≥0∞)≤p))
  simpa using (finite_complex_schur I {j} E (fun _=>1) hp' hδ
    (fun i=>hr i {j}) (fun j=>hc j I))

def schurColumn (j : ι) : CDLp ι p := ⟨fun i=>E i j,schur_column_mem hp E hδ hr hc j⟩

include hp hδ hr hc in
lemma schur_finite_synthesis (J : Finset ι) (c:ι→ℂ) :
    ‖∑j∈J,c j•schurColumn hp E hδ hr hc j‖≤δ*‖∑j∈J,lp.single p j (c j)‖ := by
  have hp' : 1≤p.toReal := by simpa using (ENNReal.toReal_mono hp (Fact.out : (1:ℝ≥0∞)≤p))
  have hp0 : 0<p.toReal := by linarith
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp0).mp
  rw [Real.mul_rpow hδ.le (norm_nonneg _),lp.norm_sum_single hp0,lp.norm_rpow_eq_tsum hp0]
  apply Real.tsum_le_of_sum_le (fun i=>Real.rpow_nonneg (norm_nonneg _) _)
  intro I
  simp only [FunLike.coe_sum,Finset.sum_apply,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul]
  have H := finite_complex_schur I J E c hp' hδ (fun i=>hr i J) (fun j=>hc j I)
  convert H using 4
  apply Finset.sum_congr rfl
  intro j hj
  change c j*E _ j = E _ j*c j
  ring

def schurMap : CDLp ι p→L[ℂ]CDLp ι p :=
  boundedSynthesis hp (schurColumn hp E hδ hr hc) δ hδ.le (schur_finite_synthesis hp E hδ hr hc)

include hp hδ hr hc in
theorem schurMap_norm : ‖schurMap hp E hδ hr hc‖≤δ := by
  apply ContinuousLinearMap.opNorm_le_bound _ hδ.le
  exact boundedSynthesis_norm hp _ _ _ _

include hp hδ hr hc in
lemma schurMap_single (i j : ι) (c : ℂ) :
    (schurMap hp E hδ hr hc (lp.single p j c)) i=c*E i j := by
  unfold schurMap
  rw [boundedSynthesis_single]
  rfl

end matrix

/-- A genuine inverse provided by the Banach algebra geometric series. -/
theorem one_add_surjective {p:ℝ≥0∞} [Fact (1≤p)]
    (E : CDLp ι p→L[ℂ]CDLp ι p) (hE : ‖E‖<1) :
    Function.Surjective (1+E : CDLp ι p→L[ℂ]CDLp ι p) := by
  let U : (CDLp ι p→L[ℂ]CDLp ι p)ˣ := Units.oneSub (-E) (by simpa using hE)
  have hU : (U:CDLp ι p→L[ℂ]CDLp ι p)=1+E := by rw [Units.val_oneSub,sub_neg_eq_add]
  intro b
  refine ⟨((U⁻¹: (CDLp ι p→L[ℂ]CDLp ι p)ˣ):CDLp ι p→L[ℂ]CDLp ι p) b,?_⟩
  rw [←hU]
  have h := congrArg (fun T:CDLp ι p→L[ℂ]CDLp ι p=>T b) U.val_inv
  change (U:CDLp ι p→L[ℂ]CDLp ι p) (((U⁻¹: (CDLp ι p→L[ℂ]CDLp ι p)ˣ):CDLp ι p→L[ℂ]CDLp ι p) b)=b
  change (U:CDLp ι p→L[ℂ]CDLp ι p) (((U⁻¹: (CDLp ι p→L[ℂ]CDLp ι p)ˣ):CDLp ι p→L[ℂ]CDLp ι p) b)=b at h
  exact h

end
end R466.CD
