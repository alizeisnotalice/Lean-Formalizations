module
public import R533.ActualContactOneImpossible
public import R533.ActualMinimalCardinality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

@[expose] public section
namespace R533.Actual
open Complex Finset Set Real Filter Polynomial
open scoped BigOperators ComplexConjugate Topology
noncomputable section

def contactFace (n:Fin 4→ℤ)(j:Fin 4):Fin 3→ℤ:=n∘j.succAbove

def contactFaceHeight (n:Fin 3→ℤ):ℕ:=
  (n 2-n 0).natAbs / Int.gcd (n 1-n 0) (n 2-n 0)

theorem fourTuple_strictMono {A B H:ℕ}(hn:normalizedTuple A B H):
    StrictMono (fourTuple A B H):=by
  intro i j hij
  have hA:=hn.1;have hAB:=hn.2.1;have hBH:=hn.2.2.1
  fin_cases i <;> fin_cases j <;> simp[fourTuple] at * <;> omega

theorem actual_face_sidon_formula (n:Fin 3→ℤ)(hn:StrictMono n):
    2≤contactFaceHeight n∧sidonConstant n=(Real.cos (π/(2*(contactFaceHeight n:ℝ))))⁻¹:=by
  let a:=n 1-n 0
  let b:=n 2-n 0
  have h01:n 0<n 1:=hn (by decide)
  have h12:n 1<n 2:=hn (by decide)
  have ha:0<a:=by dsimp[a];omega
  have hab:a<b:=by dsimp[a,b];omega
  have hg:0<Int.gcd a b:=by
    by_contra! h
    have hz:Int.gcd a b=0:=by omega
    have hd:=Int.gcd_dvd_left a b
    rw[hz,Int.natCast_zero,zero_dvd_iff] at hd
    omega
  obtain ⟨g,A,B,hg',hcop,hA,hB⟩:=Int.exists_gcd_one' hg
  have hgI:0<(g:ℤ):=by exact_mod_cast hg'
  have hA':0<A:=by
    by_contra! H
    have hh:=mul_nonpos_of_nonpos_of_nonneg H hgI.le
    omega
  have hB':A<B:=by
    by_contra! H
    have hh:=mul_le_mul_of_nonneg_right H hgI.le
    omega
  have hHeight:contactFaceHeight n=B.natAbs:=by
    change b.natAbs / Int.gcd a b=B.natAbs
    have hG:g=Int.gcd a b:=by
      have h1:=Int.gcd_mul_left (g:ℤ) A B
      rw[mul_comm (g:ℤ) A,mul_comm (g:ℤ) B,←hA,←hB,hcop,Int.natAbs_natCast,mul_one] at h1
      exact h1.symm
    rw[←hG,hB,Int.natAbs_mul,Int.natAbs_natCast,Nat.mul_div_cancel _ hg']
  constructor
  · rw[hHeight]
    omega
  · have he:n=(fun i=>(g:ℤ)*tripleTuple A B i+n 0):=by
      funext i
      fin_cases i <;> simp[tripleTuple]
      · dsimp[a] at hA;linarith[mul_comm (g:ℤ) A]
      · dsimp[b] at hB;linarith[mul_comm (g:ℤ) B]
    rw[hHeight,←complexSign_constant_eq_sidon,he,
      signOperatorConstant_shift (fun i=>(g:ℤ)*tripleTuple A B i) (n 0) complexSign,
      signOperatorConstant_scale (tripleTuple A B) hgI.ne' complexSign,
      complexSign_constant_eq_sidon,(triple_exact_real_complex hA' hB' hcop).2,
      triple_relation_length hA' hB']
    push_cast
    rfl

theorem contact_face_mass (n:Fin 4→ℤ)(a:Fin 4→ℂ)(j:Fin 4)(ha:a j=0):
    coefficientMass (a∘j.succAbove)=coefficientMass a:=by
  unfold coefficientMass
  conv_rhs=>rw[Fin.sum_univ_succAbove _ j]
  simp[ha,Function.comp_def]

theorem contact_face_eval (n:Fin 4→ℤ)(a:Fin 4→ℂ)(j:Fin 4)(ha:a j=0)(z:ℂ):
    evalLaurent (contactFace n j) (a∘j.succAbove) z=evalLaurent n a z:=by
  unfold evalLaurent contactFace
  conv_rhs=>rw[Fin.sum_univ_succAbove _ j]
  simp[ha,Function.comp_def]

theorem contact_face_norm (n:Fin 4→ℤ)(a:Fin 4→ℂ)(j:Fin 4)(ha:a j=0):
    circleNorm (contactFace n j) (a∘j.succAbove)=circleNorm n a:=by
  unfold circleNorm
  simp_rw[contact_face_eval n a j ha]

theorem contact_face_sidon_le (n:Fin 4→ℤ)(hn:Function.Injective n)(j:Fin 4):
    sidonConstant (contactFace n j)≤sidonConstant n:=by
  have hf:Function.Injective (contactFace n j):=hn.comp (Fin.strictMono_succAbove j).injective
  apply (sidonConstant_isLeast (by decide:0<3) _ hf).2
  intro b M hB
  let a:Fin 4→ℂ:=j.insertNth 0 b
  have ha:a j=0:=Fin.insertNth_apply_same _ _ _
  have hb:a∘j.succAbove=b:=Fin.insertNth_comp_succAbove _ _ _
  have hP:laurentBound n a M:=by
    intro z hz
    rw[←contact_face_eval n a j ha z,hb]
    exact hB z hz
  have H:=(sidonConstant_isLeast (by decide:0<4) n hn).1 a _ hP
  rwa[←contact_face_mass n a j ha,hb] at H

theorem actual_contact_boundary_sidon {A B H:ℕ}(hn:normalizedTuple A B H)(a:Fin 4→ℂ)(j:Fin 4)
    (ha:a j=0)(hm:coefficientMass a=1)(hOpt:circleNorm (fourTuple A B H) a=(sidonConstant (fourTuple A B H))⁻¹):
    sidonConstant (fourTuple A B H)=sidonConstant (contactFace (fourTuple A B H) j):=by
  let n:=fourTuple A B H
  have hi:=fourTuple_injective hn.1 hn.2.1 hn.2.2.1
  have hf:Function.Injective (contactFace n j):=hi.comp (Fin.strictMono_succAbove j).injective
  apply le_antisymm _ (contact_face_sidon_le n hi j)
  have h:=(sidonConstant_isLeast (by decide:0<3) _ hf).1 (a∘j.succAbove) _
    (circleNorm_bound (contactFace n j) (a∘j.succAbove))
  rw[contact_face_mass n a j ha,contact_face_norm n a j ha,hm,hOpt] at h
  have hS:0<sidonConstant n:=sidonConstant_pos (by decide:0<4) n hi
  rw[←div_eq_mul_inv] at h
  simpa only[one_mul] using (le_div_iff₀ hS).mp h

/-- Actual original Chebyshev factor for a three-point face. -/
def contactFaceFactor (h:ℕ):ℚ[X]:=(Polynomial.Chebyshev.T ℚ h).comp (2*X-1)+1

theorem contactFaceFactor_root {h:ℕ}(hh:0<h):
    (contactFaceFactor h).eval₂ (Rat.castHom ℝ) (Real.cos (π/(2*(h:ℝ)))^2)=0:=by
  have hDouble:2*Real.cos (π/(2*(h:ℝ)))^2-1=Real.cos (π/(h:ℝ)):=by
    rw[←Real.cos_two_mul]
    congr 1
    field_simp
  unfold contactFaceFactor
  rw[eval₂_add,eval₂_comp]
  have hEval:(2*X-1:ℚ[X]).eval₂ (Rat.castHom ℝ) (Real.cos (π/(2*(h:ℝ)))^2)=Real.cos (π/(h:ℝ)):=by
    simp[eval₂_sub,hDouble]
  rw[hEval,←eval_map,Polynomial.Chebyshev.map_T,Polynomial.Chebyshev.T_real_cos]
  have h0:(h:ℝ)≠0:=by positivity
  simp[show (h:ℝ)*(π/(h:ℝ))=π by field_simp]

end
end R533.Actual
