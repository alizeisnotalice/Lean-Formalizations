module

public import R466.ActualCDPolydiscAtoms

@[expose] public section

/-! Uniform cross-scale interaction for the actual higher Szegő evaluation
matrix. Old poles may be anywhere in the open bidisc. The new poles need
only have arbitrarily small product Hardy weight; no unproved corona
interpolation interface is required. -/
namespace R466.CD
noncomputable section
open Classical Complex
open scoped BigOperators ComplexConjugate ENNReal

def cdBoundaryGap (z:CDPoint) : ℝ := ∏j,(1-‖z j‖)

lemma cdBoundaryGap_pos {z:CDPoint} (hz:cdDisk z) : 0<cdBoundaryGap z :=
  Finset.prod_pos fun j _=>by have h:=hz j; positivity

lemma cdBoundaryGap_le_one {z:CDPoint} (hz:cdDisk z) : cdBoundaryGap z≤1 := by
  unfold cdBoundaryGap
  exact Finset.prod_le_one₀ (fun j _=>sub_nonneg.mpr (hz j).le) (fun j _=>by linarith [norm_nonneg (z j)])

lemma cdWeight_le_one {z:CDPoint} (hz:cdDisk z) : cdWeight z≤1 := by
  unfold cdWeight
  exact Finset.prod_le_one₀ (fun j _=>by have := hz j; nlinarith [norm_nonneg (z j)])
    (fun j _=>by nlinarith [sq_nonneg ‖z j‖])

lemma cdDenom_gap {z w:CDPoint} (hz:cdDisk z) (hw:cdDisk w) :
    cdBoundaryGap z≤cdDenom z w := by
  unfold cdBoundaryGap cdDenom
  apply Finset.prod_le_prod₀ (fun j _=>sub_nonneg.mpr (hz j).le)
  intro j _
  have h:=norm_sub_norm_le (1:ℂ) (conj (z j)*w j)
  rw [norm_one,norm_mul,norm_conj] at h
  nlinarith [mul_le_mul_of_nonneg_left (hw j).le (norm_nonneg (z j))]

def evalAbs (L:ℕ) (p:ℝ) (z w:CDPoint) : ℝ :=
  cdWeight z^(1/p)*cdWeight w^((L:ℝ)-1/p)/cdDenom z w^L

lemma evalAbs_nonneg (L:ℕ) (p:ℝ) {z w:CDPoint} (hz:cdDisk z) (hw:cdDisk w) :
    0≤evalAbs L p z w := by
  unfold evalAbs
  exact div_nonneg (mul_nonneg (Real.rpow_nonneg (cdWeight_pos hz).le _) (Real.rpow_nonneg (cdWeight_pos hw).le _)) (pow_nonneg (cdDenom_pos hz hw).le _)

lemma cdDenom_symm (z w:CDPoint) : cdDenom z w=cdDenom w z := by
  unfold cdDenom
  apply Finset.prod_congr rfl
  intro j _
  rw [←norm_conj]
  congr 1
  simp [mul_comm]

lemma evalAbs_cross_both {L:ℕ} (hL:2≤L) {p:ℝ} (hp:1≤p) (hp2:p≤2)
    {z w:CDPoint} (hz:cdDisk z) (hw:cdDisk w) {v:ℝ} (hv:0<v) (hv1:v≤1)
    (hW:cdWeight w≤v) :
    evalAbs L p z w≤v^(1/2:ℝ)/(cdBoundaryGap z)^L ∧
      evalAbs L p w z≤v^(1/2:ℝ)/(cdBoundaryGap z)^L := by
  have hp0 : 0<p := by linarith
  have hp1 : 0<1/p := by positivity
  have hpL : 1≤(L:ℝ)-1/p := by
    have h:= (div_le_one hp0).mpr hp
    have hL' : (2:ℝ)≤L := by exact_mod_cast hL
    linarith
  have hpH : (1:ℝ)/2≤1/p := by exact (div_le_div_iff₀ (by norm_num) hp0).mpr (by linarith)
  have hZ:=cdWeight_pos hz
  have hW0:=cdWeight_pos hw
  have hGap:=cdBoundaryGap_pos hz
  have hz1:=cdWeight_le_one hz
  have hw1:=cdWeight_le_one hw
  have hNew (q:ℝ) (hq:1/2≤q) :
      cdWeight w^q≤v^(1/2:ℝ) := by
    exact (Real.rpow_le_rpow hW0.le hW (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_ge hv hv1 hq)
  have hOld (q:ℝ) (hq:0≤q) : cdWeight z^q≤1 :=
    Real.rpow_le_one hZ.le hz1 hq
  have hDen:=pow_le_pow_left₀ hGap.le (cdDenom_gap hz hw) L
  constructor
  · unfold evalAbs
    calc
      _ ≤ (1*v^(1/2:ℝ))/cdDenom z w^L := div_le_div_of_nonneg_right
        (mul_le_mul (hOld _ hp1.le) (hNew _ (by linarith)) (Real.rpow_nonneg hW0.le _) zero_le_one) (pow_nonneg (cdDenom_pos hz hw).le _)
      _ ≤ _ := by rw [one_mul]; exact div_le_div_of_nonneg_left (by positivity) (pow_pos hGap _) hDen
  · unfold evalAbs
    rw [cdDenom_symm w z]
    calc
      _ ≤ (v^(1/2:ℝ)*1)/cdDenom z w^L := div_le_div_of_nonneg_right
        (mul_le_mul (hNew _ hpH) (hOld _ (by linarith)) (Real.rpow_nonneg hZ.le _) (Real.rpow_nonneg hv.le _)) (pow_nonneg (cdDenom_pos hz hw).le _)
      _ ≤ _ := by rw [mul_one]; exact div_le_div_of_nonneg_left (by positivity) (pow_pos hGap _) hDen

lemma gram_cross_bound {z w:CDPoint} (hz:cdDisk z) (hw:cdDisk w) {v:ℝ} (hv:0≤v)
    (hW:cdWeight w≤v) : cdGramSq z w≤v/(cdBoundaryGap z)^2 := by
  unfold cdGramSq
  have hDen:=pow_le_pow_left₀ (cdBoundaryGap_pos hz).le (cdDenom_gap hz hw) 2
  calc
    _ ≤ (1*v)/(cdDenom z w)^2 := div_le_div_of_nonneg_right
      (mul_le_mul (cdWeight_le_one hz) hW (cdWeight_pos hw).le zero_le_one) (by positivity)
    _ ≤ _ := by rw [one_mul]; exact div_le_div_of_nonneg_left hv (sq_pos_of_pos (cdBoundaryGap_pos hz)) hDen

/-- Finite old poles admit a common arbitrarily small new weight, controlling
both evaluation directions simultaneously for every 1≤p≤2. -/
theorem crossScale_choose_weight {A:Type} [Fintype A] (old:A→CDPoint) (hOld:∀a,cdDisk (old a))
    (L:ℕ) (hL:2≤L) {η:ℝ} (hη:0<η) :
    ∃v:ℝ,0<v ∧ v≤1 ∧
      ∀w:CDPoint,cdDisk w→cdWeight w≤v→
        ∀a,cdGramSq (old a) w≤η ∧ cdGramSq w (old a)≤η ∧
          ∀p:ℝ,1≤p→p≤2→evalAbs L p (old a) w≤η ∧ evalAbs L p w (old a)≤η := by
  let D : ℝ := ∏a:A,cdBoundaryGap (old a)
  have hD : 0<D := Finset.prod_pos fun a _=>cdBoundaryGap_pos (hOld a)
  have hDle : ∀a,D≤cdBoundaryGap (old a) := by
    intro a
    unfold D
    have hh:=Finset.prod_le_prod_of_subset_of_le_one₀
      (s:={a}) (t:=Finset.univ) (f:=fun b:A=>cdBoundaryGap (old b))
      (Finset.subset_univ _) (fun b _=>(cdBoundaryGap_pos (hOld b)).le)
      (fun b _ _=>cdBoundaryGap_le_one (hOld b))
    simpa using hh
  let v:=min 1 (min (η*D^2) ((η*D^L)^2))
  have hv:0<v:=by unfold v; positivity
  have hv1:v≤1:=min_le_left _ _
  have hvG:v≤η*D^2:=(min_le_right _ _).trans (min_le_left _ _)
  have hvE:v≤(η*D^L)^2:=(min_le_right _ _).trans (min_le_right _ _)
  refine ⟨v,hv,hv1,?_⟩
  intro w hw hW a
  have hGap := cdBoundaryGap_pos (hOld a)
  have hg := gram_cross_bound (hOld a) hw hv.le hW
  have hg' : v/(cdBoundaryGap (old a))^2≤η := by
    apply (div_le_iff₀ (sq_pos_of_pos hGap)).mpr
    exact hvG.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD.le (hDle a) _) hη.le)
  refine ⟨hg.trans hg',by rw [cdGramSq_symm]; exact hg.trans hg',?_⟩
  intro p hp hp2
  have H := evalAbs_cross_both hL hp hp2 (hOld a) hw hv hv1 hW
  have hPow : v^(1/2:ℝ)≤η*D^L := by
    have h:0<η*D^L:=by positivity
    have HH:=Real.rpow_le_rpow hv.le hvE (by norm_num:0≤(1:ℝ)/2)
    rw [←Real.rpow_natCast (η*D^L) 2,←Real.rpow_mul h.le] at HH
    norm_num at HH
    exact HH
  have hE : v^(1/2:ℝ)/(cdBoundaryGap (old a))^L≤η :=
    (div_le_iff₀ (pow_pos hGap _)).mpr
      (hPow.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD.le (hDle a) _) hη.le))
  exact ⟨H.1.trans hE,H.2.trans hE⟩

end
end R466.CD
