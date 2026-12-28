module
public import R533.ActualFullSupportSharpOrder
public import R533.ActualMissingTwoBranches

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section

def fullSign {m:ℕ}(k:Fin m→ℤ):Fin m→ℝ:=fun i=>angleSign (k i)
def fullB0 {m:ℕ}(k b:Fin m→ℤ):Fin m→ℝ:=
  fun i=>(b i:ℝ)-(relationDot b (fullSign k)/(relationLength k:ℝ))*(k i:ℝ)
def fullM {m:ℕ}(k b:Fin m→ℤ):ℝ:=∑i,(fullB0 k b i)^2/relationWeight k i
def fullAlpha {m:ℕ}(k b:Fin m→ℤ):ℝ:=(π/(relationLength k:ℝ))*relationDot b (fullSign k)
def fullA {m:ℕ}(k b:Fin m→ℤ):ℝ:=halfCircularDistance (fullAlpha k b)

theorem fullWeight_pos {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)(i:Fin m):
    0<relationWeight k i:=by
  unfold relationWeight
  have h:0<(k i).natAbs:=by have hh:=hk i;omega
  have hL:0<relationLength k:=by omega
  positivity

theorem fullWeight_lower {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)(i:Fin m):
    (relationLength k:ℝ)⁻¹≤relationWeight k i:=by
  unfold relationWeight
  rw[←one_div]
  apply div_le_div_of_nonneg_right
  · exact_mod_cast (show 1≤(k i).natAbs by have hh:=hk i;omega)
  · positivity

theorem fullSign_sq {m:ℕ}(k:Fin m→ℤ)(hk:∀i,k i≠0)(i:Fin m):(fullSign k i)^2=1:=by
  rcases angleSign_cases (k i) (hk i) with h|h <;> simp[fullSign,h]

theorem fullSign_abs {m:ℕ}(k:Fin m→ℤ)(hk:∀i,k i≠0)(i:Fin m):|fullSign k i|=1:=by
  rcases angleSign_cases (k i) (hk i) with h|h <;> simp[fullSign,h]

theorem fullK_eq_weight_sign {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)(i:Fin m):
    (k i:ℝ)=(relationLength k:ℝ)*relationWeight k i*fullSign k i:=by
  unfold relationWeight fullSign
  have hL:(relationLength k:ℝ)≠0:=by exact_mod_cast (show relationLength k≠0 by omega)
  rw[show (relationLength k:ℝ)*((k i).natAbs/(relationLength k:ℝ))=((k i).natAbs:ℝ) by field_simp]
  exact (natAbs_mul_angleSign (k i)).symm

theorem fullSign_relation {m:ℕ}(k:Fin m→ℤ):relationDot k (fullSign k)=(relationLength k:ℝ):=by
  unfold relationDot fullSign
  simp_rw[angleSign_mul,←Nat.cast_sum]
  rfl

theorem fullB0_sign_zero {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k):
    ∑i,fullB0 k b i*fullSign k i=0:=by
  unfold fullB0
  simp_rw[sub_mul,Finset.sum_sub_distrib]
  have H:∑i,relationDot b (fullSign k)/(relationLength k:ℝ)*(k i:ℝ)*fullSign k i=
      (relationDot b (fullSign k)/(relationLength k:ℝ))*relationDot k (fullSign k):=by
    unfold relationDot
    rw[Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw[H,fullSign_relation]
  change relationDot b (fullSign k)-relationDot b (fullSign k)/(relationLength k:ℝ)*(relationLength k:ℝ)=0
  have hL:(relationLength k:ℝ)≠0:=by exact_mod_cast (show relationLength k≠0 by omega)
  rw[div_mul_cancel₀ _ hL,sub_self]

theorem fullB0_eval {m:ℕ}(k b:Fin m→ℤ)(z:Fin m→ℝ)(hz:relationDot k z=0):
    ∑i,fullB0 k b i*z i=relationDot b z:=by
  unfold fullB0 relationDot at *
  simp_rw[sub_mul,Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum,hz,mul_zero,sub_zero]

theorem fullM_pos {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)
    (hInd:¬∃lam:ℝ,∀i,(b i:ℝ)=lam*(k i:ℝ)):
    0<fullM k b:=by
  have hN:∃i,fullB0 k b i≠0:=by
    by_contra! h
    apply hInd
    refine ⟨relationDot b (fullSign k)/(relationLength k:ℝ),fun i=>?_⟩
    exact sub_eq_zero.mp (h i)
  obtain ⟨i,hi⟩:=hN
  unfold fullM
  exact (div_pos (sq_pos_of_ne_zero hi) (fullWeight_pos k hl hk i)).trans_le
    (Finset.single_le_sum (fun j _=>div_nonneg (sq_nonneg _) (fullWeight_pos k hl hk j).le) (mem_univ i))

theorem fullB0_tangent_direction {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0):
    let v:Fin m→ℝ:=fun i=>fullB0 k b i/relationWeight k i
    relationDot k v=0∧relationDot b v=fullM k b:=by
  let v:Fin m→ℝ:=fun i=>fullB0 k b i/relationWeight k i
  have hK:relationDot k v=0:=by
    unfold relationDot v
    have H(i:Fin m):(k i:ℝ)*(fullB0 k b i/relationWeight k i)=
      (relationLength k:ℝ)*(fullB0 k b i*fullSign k i):=by
      rw[fullK_eq_weight_sign k hl i]
      field_simp [ne_of_gt (fullWeight_pos k hl hk i)] <;> ring
    simp_rw[H,←Finset.mul_sum,fullB0_sign_zero k b hl,mul_zero]
  refine ⟨hK,?_⟩
  rw[←fullB0_eval k b v hK]
  unfold v fullM
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem fullM_weighted_cauchy {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)
    (z:Fin m→ℝ):
    (∑i,fullB0 k b i*z i)^2≤fullM k b*(∑i,relationWeight k i*(z i)^2):=by
  let f:Fin m→ℝ:=fun i=>fullB0 k b i/√(relationWeight k i)
  let g:Fin m→ℝ:=fun i=>√(relationWeight k i)*z i
  have H:=Finset.sum_mul_sq_le_sq_mul_sq (s:=Finset.univ) f g
  have hFG(i:Fin m):f i*g i=fullB0 k b i*z i:=by
    unfold f g
    field_simp [ne_of_gt (Real.sqrt_pos.2 (fullWeight_pos k hl hk i))] <;> ring
  have hF(i:Fin m):(f i)^2=(fullB0 k b i)^2/relationWeight k i:=by
    unfold f
    rw[div_pow,Real.sq_sqrt (fullWeight_pos k hl hk i).le]
  have hG(i:Fin m):(g i)^2=relationWeight k i*(z i)^2:=by
    unfold g
    rw[mul_pow,Real.sq_sqrt (fullWeight_pos k hl hk i).le]
  simp_rw[hFG,hF,hG] at H
  exact H

theorem fullM_D_bounds {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)(hNon:∃i,k i≠0):
    transverseDistance k b^2≤fullM k b∧fullM k b≤4*(m:ℝ)*(relationLength k:ℝ)*transverseDistance k b^2:=by
  obtain ⟨lam,v,hD,hKv,hv,hBv⟩:=transverseDistance_dual k b hNon
  have hM:0≤fullM k b:=Finset.sum_nonneg fun i _=>div_nonneg (sq_nonneg _) (fullWeight_pos k hl hk i).le
  have hC:=fullM_weighted_cauchy k b hl hk v
  rw[fullB0_eval k b v hKv,hBv] at hC
  have hW:∑i,relationWeight k i*(v i)^2≤1:=by
    calc
      _≤∑i,relationWeight k i*1:=Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left
        (by have hh:=pow_le_pow_left₀ (abs_nonneg _) (hv i) 2;simpa using hh)
        (fullWeight_pos k hl hk i).le
      _=1:=by simp[(relationWeight_probability k (by omega)).2]
  refine ⟨hC.trans (by simpa using mul_le_mul_of_nonneg_left hW hM),?_⟩
  let D:=transverseDistance k b
  let r:Fin m→ℝ:=fun i=>(b i:ℝ)-lam*(k i:ℝ)
  have hMass:∑i,|r i|=D:=hD
  have hD0:0≤D:=by rw[←hMass];positivity
  have hB(i:Fin m):fullB0 k b i=r i-((∑j,r j*fullSign k j)/(relationLength k:ℝ))*(k i:ℝ):=by
    have hS:(∑j,r j*fullSign k j)=relationDot b (fullSign k)-lam*(relationLength k:ℝ):=by
      unfold r
      simp_rw[sub_mul,Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum]
      change relationDot b (fullSign k)-lam*relationDot k (fullSign k)=_
      rw[fullSign_relation]
    rw[hS]
    unfold fullB0 r
    have hL:(relationLength k:ℝ)≠0:=by exact_mod_cast (show relationLength k≠0 by omega)
    field_simp <;> ring
  have hAbsS:|∑j,r j*fullSign k j|≤D:=by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp_rw[abs_mul,fullSign_abs k hk,mul_one,hMass]
    exact le_rfl
  have hAbs(i:Fin m):|fullB0 k b i|≤2*D:=by
    rw[hB]
    calc
      _≤|r i|+|((∑j,r j*fullSign k j)/(relationLength k:ℝ))*(k i:ℝ)|:=abs_sub _ _
      _≤D+D:=by
        apply add_le_add
        · rw[←hMass]
          exact Finset.single_le_sum (f:=fun j=>|r j|) (fun _ _=>abs_nonneg _) (mem_univ i)
        · rw[abs_mul,abs_div,abs_of_nonneg (by positivity:(0:ℝ)≤relationLength k)]
          have he:|(k i:ℝ)|≤(relationLength k:ℝ):=by
            rw[relationLength_real]
            exact Finset.single_le_sum (f:=fun j=>|(k j:ℝ)|) (fun _ _=>abs_nonneg _) (mem_univ i)
          have hlp:0<(relationLength k:ℝ):=by exact_mod_cast (show 0<relationLength k by omega)
          calc
            _≤(D/(relationLength k:ℝ))*(relationLength k:ℝ):=mul_le_mul (div_le_div_of_nonneg_right hAbsS hlp.le) he (abs_nonneg _) (by positivity)
            _=D:=div_mul_cancel₀ _ hlp.ne'
      _=_:=by ring
  unfold fullM
  calc
    _≤∑i,4*(relationLength k:ℝ)*D^2:=by
      apply Finset.sum_le_sum
      intro i _
      have hs:(fullB0 k b i)^2≤4*D^2:=by
        rw[←sq_abs]
        nlinarith[pow_le_pow_left₀ (abs_nonneg _) (hAbs i) 2]
      have hR: (relationWeight k i)⁻¹≤(relationLength k:ℝ):=by
        have hlp:0<(relationLength k:ℝ):=by exact_mod_cast (show 0<relationLength k by omega)
        exact (inv_le_comm₀ (fullWeight_pos k hl hk i) hlp).2 (fullWeight_lower k hl hk i)
      rw[div_eq_mul_inv]
      nlinarith[mul_le_mul hs hR (inv_nonneg.mpr (fullWeight_pos k hl hk i).le) (by positivity:(0:ℝ)≤4*D^2)]
    _=4*(m:ℝ)*(relationLength k:ℝ)*D^2:=by simp;ring

end
end R533.Actual
