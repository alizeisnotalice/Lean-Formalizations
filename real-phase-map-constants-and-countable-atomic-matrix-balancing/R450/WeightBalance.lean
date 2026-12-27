module

public import R450.MatrixWeights

@[expose] public section
namespace R450
open Matrix Set Filter
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
noncomputable section
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

variable {𝕜:Type*} [RCLike 𝕜]
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
variable {k:ι→ℕ}

def scaleWeight (t:ℝ) (Z:WeightPair 𝕜 k):WeightPair 𝕜 k :=
  (fun i=>t • Z.1 i,fun i=>t⁻¹ • Z.2 i)

lemma scaleWeight_admissible {Z:WeightPair 𝕜 k}(h:admissible Z){t:ℝ}(ht:0<t):
    admissible (scaleWeight t Z) := by
  intro i
  obtain ⟨hA,hB,hI⟩:=h i
  refine ⟨hA.smul ht.le,hB.smul (inv_nonneg.mpr ht.le),?_⟩
  change (t • Z.1 i)*(t⁻¹ • Z.2 i)=1
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,mul_inv_cancel₀ ht.ne',one_smul,hI]

lemma leftSum_smul (U:∀i,Matrix n (Fin (k i)) 𝕜) (A:Internal 𝕜 k)(t:ℝ):
    leftSum U (fun i=>t • A i)=t • leftSum U A := by
  unfold leftSum
  simp only [Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

lemma costA_smul (U:∀i,Matrix n (Fin (k i)) 𝕜) (A:Internal 𝕜 k){t:ℝ}(ht:0≤t):
    costA U (fun i=>t • A i)=t*costA U A := by
  unfold costA
  rw [leftSum_smul,RCLike.real_smul_eq_coe_smul (K:=𝕜),norm_smul,RCLike.norm_ofReal,abs_of_nonneg ht]

lemma costSum_scale (U:∀i,Matrix n (Fin (k i)) 𝕜) (V:∀i,Matrix m (Fin (k i)) 𝕜)
    (Z:WeightPair 𝕜 k) {t:ℝ} (ht:0<t):
    costSum U V (scaleWeight t Z)=t*costA U Z.1+t⁻¹*costA V Z.2 := by
  unfold costSum scaleWeight
  rw [costA_smul U Z.1 ht.le,costA_smul V Z.2 (inv_nonneg.mpr ht.le)]

lemma costA_pos (U:∀i,Matrix n (Fin (k i)) 𝕜) (hU:∀i,Function.Injective (U i).mulVec)
    {A:Internal 𝕜 k}(hA:∀i,(A i).PosDef)(i:ι)(hi:0<k i):0<costA U A := by
  by_contra! h
  have hz:costA U A=0:=le_antisymm h (costA_nonneg U A)
  choose L hL using fun i=>matrix_left_inverse (U i) (hU i)
  have hh:=factor_norm_bound U L hL (fun j=>(hA j).posSemidef) i
  rw [hz,mul_zero] at hh
  have hAz:A i=0:=norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
  let j:Fin (k i):=⟨0,hi⟩
  have hp:0<(A i) j j:=(hA i).diag_pos
  rw [hAz] at hp
  exact (lt_irrefl (0:𝕜)) hp

lemma balanced_scaling_real {a b:ℝ} (ha:0<a)(hb:0<b):
    ∃ t:ℝ,0<t∧t*a=Real.sqrt (a*b)∧t⁻¹*b=Real.sqrt (a*b) := by
  let t:=Real.sqrt (a*b)/a
  have hs:0<Real.sqrt (a*b):=Real.sqrt_pos.mpr (mul_pos ha hb)
  have hp:0<t:=div_pos hs ha
  refine ⟨t,hp,?_,?_⟩
  · unfold t
    field_simp [ha.ne']
  · unfold t
    rw [inv_div]
    have hsq:=Real.sq_sqrt (mul_nonneg ha.le hb.le)
    field_simp [hs.ne']
    nlinarith

lemma real_geom_le_half_add {a b:ℝ}(ha:0≤a)(hb:0≤b):
    2*Real.sqrt (a*b)≤a+b := by
  have hs:=Real.sq_sqrt (mul_nonneg ha hb)
  have hp:=Real.sqrt_nonneg (a*b)
  have hx:(2*Real.sqrt (a*b))^2≤(a+b)^2:=by nlinarith [sq_nonneg (a-b)]
  exact le_of_sq_le_sq hx (add_nonneg ha hb)

/-- The genuine Euclidean matrix balancing infimum is attained by PD weights
with equal two costs. -/
theorem balance_attained (U:∀i,Matrix n (Fin (k i)) 𝕜) (V:∀i,Matrix m (Fin (k i)) 𝕜)
    (hU:∀i,Function.Injective (U i).mulVec) (hV:∀i,Function.Injective (V i).mulVec)
    (hn:∃i,0<k i):
    ∃ Z:WeightPair 𝕜 k,admissible Z ∧
      costA U Z.1=balanceCost U V ∧ costA V Z.2=balanceCost U V ∧
      ∀Y,admissible Y→costSum U V Z≤costSum U V Y := by
  obtain ⟨Z,hZ,hmin⟩:=weight_minimum_sum U V hU hV
  obtain ⟨i,hi⟩:=hn
  let a:=costA U Z.1
  let b:=costA V Z.2
  have ha:0<a:=costA_pos U hU (fun j=>(admissible_posDef hZ j).1) i hi
  have hb:0<b:=costA_pos V hV (fun j=>(admissible_posDef hZ j).2.1) i hi
  obtain ⟨t,ht,h₁,h₂⟩:=balanced_scaling_real ha hb
  have hf:=hmin (scaleWeight t Z) (scaleWeight_admissible hZ ht)
  rw [costSum_scale U V Z ht] at hf
  change a+b≤t*a+t⁻¹*b at hf
  rw [h₁,h₂] at hf
  have hEq:a=b := by
    have hh:2*Real.sqrt (a*b)=a+b:=le_antisymm (real_geom_le_half_add ha.le hb.le) (by linarith)
    have hs:=Real.sq_sqrt (mul_nonneg ha.le hb.le)
    have he:(a-b)^2=0:=by nlinarith [congrArg (fun x:ℝ=>x^2) hh]
    nlinarith [sq_nonneg (a-b)]
  have hGeom:costGeom U V Z=a:=by
    unfold costGeom
    change Real.sqrt (a*b)=a
    rw [←hEq,Real.sqrt_mul_self ha.le]
  have hbound:∀Y:WeightPair 𝕜 k,admissible Y→a≤costGeom U V Y := by
    intro Y hY
    have hu:0<costA U Y.1:=costA_pos U hU (fun j=>(admissible_posDef hY j).1) i hi
    have hv:0<costA V Y.2:=costA_pos V hV (fun j=>(admissible_posDef hY j).2.1) i hi
    obtain ⟨s,hs,hsa,hsb⟩:=balanced_scaling_real hu hv
    have hh:=hmin (scaleWeight s Y) (scaleWeight_admissible hY hs)
    rw [costSum_scale U V Y hs,hsa,hsb] at hh
    change a+b≤_ at hh
    unfold costGeom
    linarith
  have hInf:balanceCost U V=a := by
    unfold balanceCost
    apply le_antisymm
    · apply csInf_le
      · refine ⟨0,?_⟩
        rintro x ⟨Y,hY,rfl⟩
        exact Real.sqrt_nonneg _
      · exact ⟨Z,hZ,hGeom⟩
    · apply le_csInf
      · exact ⟨a,Z,hZ,hGeom⟩
      · rintro x ⟨Y,hY,rfl⟩
        exact hbound Y hY
  refine ⟨Z,hZ,?_,?_,hmin⟩
  · exact hInf.symm
  · exact hEq.symm.trans hInf.symm

end
end R450
