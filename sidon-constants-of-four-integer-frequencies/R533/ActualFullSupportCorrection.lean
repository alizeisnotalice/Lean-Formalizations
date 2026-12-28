module
public import R533.ActualFullSupportQuadratic

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section

theorem fullB0_abs_bound {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)(i:Fin m):
    |fullB0 k b i|≤√(fullM k b):=by
  have hM:0≤fullM k b:=Finset.sum_nonneg fun j _=>div_nonneg (sq_nonneg _) (fullWeight_pos k hl hk j).le
  have hW:relationWeight k i≤1:=by
    have hS:=Finset.single_le_sum (f:=relationWeight k)
      (fun j _=>(fullWeight_pos k hl hk j).le) (mem_univ i)
    rw[(relationWeight_probability k (by omega)).2] at hS
    exact hS
  have hSq:(fullB0 k b i)^2/relationWeight k i≤fullM k b:=
    Finset.single_le_sum (fun j _=>div_nonneg (sq_nonneg _) (fullWeight_pos k hl hk j).le) (mem_univ i)
  have h:fullB0 k b i^2≤fullM k b:=by
    have hh:fullB0 k b i^2≤fullM k b*relationWeight k i:=(div_le_iff₀ (fullWeight_pos k hl hk i)).1 hSq
    exact hh.trans (mul_le_of_le_one_right hM hW)
  exact (Real.le_sqrt (abs_nonneg _) hM).2 (by rw[sq_abs];exact h)

theorem fullWeight_inv_le {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)(i:Fin m):
    (relationWeight k i)⁻¹≤(relationLength k:ℝ):=by
  have hL:0<(relationLength k:ℝ):=by exact_mod_cast (show 0<relationLength k by omega)
  exact (inv_le_comm₀ (fullWeight_pos k hl hk i) hL).2 (fullWeight_lower k hl hk i)

theorem fullTan_pos {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k):
    0<tan (π/(relationLength k:ℝ)):=by
  rw[Real.tan_eq_sin_div_cos]
  have hθ:=branch_theta_pos k hl
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith[hθ.2.1,Real.pi_pos])) hθ.2.2

def fullCorrection {m:ℕ}(k b:Fin m→ℤ)(Δ:Fin m→ℝ)(s e:ℝ):Fin m→ℝ:=
  fun i=>fullZStar k Δ e i+
    (wrappedAngle (s-e*(fullAlpha k b-fullBeta k b Δ))/fullM k b)*(fullB0 k b i/relationWeight k i)

theorem fullCorrection_exact {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)
    (hM:0<fullM k b)(Δ:Fin m→ℝ)(hΔ:∑i,Δ i=0)(T s e:ℝ)(he:e=1∨e= -1):
    relationDot k (fullCorrection k b Δ s e)=0∧
    phaseCongruent (relationDot b (fullCorrection k b Δ s e)) (s-e*fullAlpha k b)∧
    fullBranchQuadratic k Δ T e (fullCorrection k b Δ s e)=fullBranchValue k b Δ T s e:=by
  let v:Fin m→ℝ:=fun i=>fullB0 k b i/relationWeight k i
  let t:=wrappedAngle (s-e*(fullAlpha k b-fullBeta k b Δ))
  let h:=t/fullM k b
  let z:=fullCorrection k b Δ s e
  obtain ⟨hK,hB⟩:=fullB0_tangent_direction k b hl hk
  change relationDot k v=0 at hK
  change relationDot b v=fullM k b at hB
  have hZK:relationDot k z=0:=by
    change relationDot k (fun i=>fullZStar k Δ e i+h*v i)=0
    rw[relationDot_shift,fullZStar_tangent k hl hk Δ hΔ e,hK,mul_zero,add_zero]
  have hZB:relationDot b z= -e*fullBeta k b Δ+t:=by
    change relationDot b (fun i=>fullZStar k Δ e i+h*v i)=_
    rw[relationDot_shift,fullZStar_transverse k b hl hk Δ hΔ e,hB]
    unfold h
    rw[div_mul_cancel₀ _ hM.ne']
  have hCong:phaseCongruent (relationDot b z) (s-e*fullAlpha k b):=by
    rw[hZB]
    refine ⟨-toIocDiv Real.two_pi_pos (-π) (s-e*(fullAlpha k b-fullBeta k b Δ)),?_⟩
    unfold t
    rw[wrappedAngle_eq]
    push_cast
    ring
  refine ⟨hZK,hCong,?_⟩
  rw[fullBranch_complete_square k hl hk Δ z T e he]
  have heq:∑i,relationWeight k i*(z i-fullZStar k Δ e i)^2=
    (circularDistance (s-e*(fullAlpha k b-fullBeta k b Δ)))^2/fullM k b:=by
    have H(i:Fin m):relationWeight k i*(z i-fullZStar k Δ e i)^2=
        h^2*((fullB0 k b i)^2/relationWeight k i):=by
      unfold z fullCorrection
      change relationWeight k i*(fullZStar k Δ e i+h*(fullB0 k b i/relationWeight k i)-fullZStar k Δ e i)^2=_
      ring_nf
      field_simp [ne_of_gt (fullWeight_pos k hl hk i)] <;> ring
    simp_rw[H,←Finset.mul_sum]
    change h^2*fullM k b=_
    unfold h circularDistance t
    rw[sq_abs]
    field_simp [hM.ne']
  rw[heq]
  unfold fullBranchValue
  field_simp [hM.ne'] <;> ring

theorem fullCorrection_bound {m:ℕ}(k b:Fin m→ℤ)(hl:4≤relationLength k)(hk:∀i,k i≠0)
    (hM:0<fullM k b)(hD:0<transverseDistance k b)(hDM:transverseDistance k b^2≤fullM k b)
    (Δ:Fin m→ℝ)(B:ℝ)(hB:0≤B)(hΔ:∀i,|Δ i|≤B/transverseDistance k b)
    (s e:ℝ)(he:e=1∨e= -1)(i:Fin m):
    |fullCorrection k b Δ s e i|≤
      ((relationLength k:ℝ)*(tan (π/(relationLength k:ℝ))*B+π))/transverseDistance k b:=by
  let D:=transverseDistance k b
  let l:ℝ:=relationLength k
  let θ:=π/l
  let M:=fullM k b
  have hT:0<tan θ:=fullTan_pos k hl
  have hS:0<√M:=Real.sqrt_pos.2 hM
  have hDle:D≤√M:=(Real.le_sqrt hD.le hM.le).2 hDM
  have hS2:(√M)^2=M:=Real.sq_sqrt hM.le
  have hR:0<relationWeight k i:=fullWeight_pos k hl hk i
  have heabs:|-e|=1:=by rcases he with rfl|rfl <;> norm_num
  have hZ:|fullZStar k Δ e i|≤l*tan θ*B/D:=by
    unfold fullZStar
    rw[abs_mul,abs_mul,heabs,abs_of_pos hT,abs_div,abs_mul,fullSign_abs k hk,one_mul,one_mul,abs_of_pos hR]
    have H:|Δ i|/relationWeight k i≤(B/D)*l:=by
      rw[div_eq_mul_inv]
      exact mul_le_mul (hΔ i) (fullWeight_inv_le k hl hk i) (inv_nonneg.mpr hR.le) (by positivity)
    calc
      _≤tan θ*(B/D*l):=mul_le_mul_of_nonneg_left H hT.le
      _=_:=by ring
  have hB0:|fullB0 k b i|/relationWeight k i≤√M*l:=by
    rw[div_eq_mul_inv]
    exact mul_le_mul (fullB0_abs_bound k b hl hk i) (fullWeight_inv_le k hl hk i) (inv_nonneg.mpr hR.le) (Real.sqrt_nonneg _)
  have hAngle:|wrappedAngle (s-e*(fullAlpha k b-fullBeta k b Δ))|≤π:=abs_le.mpr (wrappedAngle_mem _)
  have hCorr:(|wrappedAngle (s-e*(fullAlpha k b-fullBeta k b Δ))|/M)*(|fullB0 k b i|/relationWeight k i)≤π*l/D:=by
    calc
      _≤(π/M)*(√M*l):=mul_le_mul (div_le_div_of_nonneg_right hAngle hM.le) hB0 (by positivity) (by positivity)
      _=π*l/√M:=by rw[←hS2,Real.sqrt_sq_eq_abs,abs_of_pos hS];field_simp [hS.ne'] <;> ring
      _≤π*l/D:=div_le_div_of_nonneg_left (by positivity) hD hDle
  unfold fullCorrection
  refine (abs_add_le _ _).trans ?_
  rw[abs_mul,abs_div,abs_div,abs_of_pos hM,abs_of_pos hR]
  change _≤l*(tan θ*B+π)/D
  calc
    _≤l*tan θ*B/D+π*l/D:=add_le_add hZ hCorr
    _=_:=by ring

end
end R533.Actual
