module
public import R533.ActualContactEliminant
public import R533.ActualLPRootIsolation

@[expose] public section
namespace R533.Actual
open Polynomial Finset Set Real
open scoped BigOperators
noncomputable section

theorem contactFaceFactor_degree {h:ℕ}(hh:0<h):(contactFaceFactor h).natDegree=h:=by
  have hAff:(2*X-C 1:ℚ[X]).natDegree=1:=by
    rw[show (2*X-C 1:ℚ[X])=C 2*X+C (-1) by rw[map_neg,Polynomial.C_ofNat (R:=ℚ) 2];ring,natDegree_add_C]
    exact natDegree_C_mul_X (2:ℚ) (by norm_num)
  unfold contactFaceFactor
  rw[show (1:ℚ[X])=C 1 by simp,natDegree_add_C,natDegree_comp,Polynomial.Chebyshev.natDegree_T,hAff,mul_one,Int.natAbs_natCast]

theorem contactFaceFactor_ne_zero {h:ℕ}(hh:0<h):contactFaceFactor h≠0:=by
  intro H
  have h:=contactFaceFactor_degree hh
  rw[H,natDegree_zero] at h
  omega

def actualFourEliminantFactor (n:Fin 4→ℤ)(m:ℕ):ℚ[X]:=
  contactExactEliminant (I:=Fin m) (fourContactE n)

def actualFourRawCandidate (A B H:ℕ):ℚ[X]:=
  (X-1)*
  (∏j:Fin 4,contactFaceFactor (contactFaceHeight (contactFace (fourTuple A B H) j)))*
  (∏m∈Finset.Icc 2 (min 6 H),actualFourEliminantFactor (fourTuple A B H) m)

def actualFourCandidate (A B H:ℕ):ℚ[X]:=
  UniqueFactorizationMonoid.radical (actualFourRawCandidate A B H)

theorem actualFourRawCandidate_ne_zero {A B H:ℕ}(hn:normalizedTuple A B H):
    actualFourRawCandidate A B H≠0:=by
  unfold actualFourRawCandidate
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · simpa using X_sub_C_ne_zero (1:ℚ)
  · apply Finset.prod_ne_zero_iff.2
    intro j _
    exact contactFaceFactor_ne_zero (by
      have h:2≤contactFaceHeight (contactFace (fourTuple A B H) j):=
        (actual_face_sidon_formula _ ((fourTuple_strictMono hn).comp (Fin.strictMono_succAbove j))).1
      omega)
  · apply Finset.prod_ne_zero_iff.2
    intro m _
    exact contactExactEliminant_ne_zero _

theorem actualFourCandidate_squarefree (A B H:ℕ):Squarefree (actualFourCandidate A B H):=
  UniqueFactorizationMonoid.squarefree_radical

theorem actualFourRawCandidate_root {A B H:ℕ}(hn:normalizedTuple A B H):
    (actualFourRawCandidate A B H).eval₂ (Rat.castHom ℝ) ((sidonConstant (fourTuple A B H))⁻¹^2)=0:=by
  let n:=fourTuple A B H
  let T:ℝ:=(sidonConstant n)⁻¹^2
  let ρ:=Polynomial.eval₂RingHom (Rat.castHom ℝ) T
  change ρ (actualFourRawCandidate A B H)=0
  unfold actualFourRawCandidate
  rw[map_mul,map_mul,map_prod,map_prod]
  rcases actual_contact_or_boundary hn with ⟨j,hj⟩|⟨m,hm2,hm6,p,z,w,hc⟩
  · have hF:=actual_face_sidon_formula (contactFace n j) ((fourTuple_strictMono hn).comp (Fin.strictMono_succAbove j))
    have hP:ρ (contactFaceFactor (contactFaceHeight (contactFace n j)))=0:=by
      change (contactFaceFactor (contactFaceHeight (contactFace n j))).eval₂ (Rat.castHom ℝ) T=0
      unfold T n
      rw[hj,hF.2,inv_inv]
      exact contactFaceFactor_root (by omega)
    have hProd:(∏j:Fin 4,ρ (contactFaceFactor (contactFaceHeight (contactFace (fourTuple A B H) j))))=0:=
      Finset.prod_eq_zero (Finset.mem_univ j) hP
    rw[hProd,mul_zero,zero_mul]
  · have hP:ρ (actualFourEliminantFactor n m)=0:=by
      have h:=actual_contact_exactEliminant_root (fourContactE n) (Rat.castHom ℂ) (T:ℂ)
        (fun j=>(contactX p j:ℂ)) (contactU p) z (fun i=>(w i:ℂ)) hc
      change (actualFourEliminantFactor n m).eval₂ (Rat.castHom ℂ) (T:ℂ)=0 at h
      apply Complex.ofReal_injective
      rw[Complex.ofReal_zero]
      have hHom:Complex.ofRealHom.comp (Rat.castHom ℝ)=Rat.castHom ℂ:=by ext; simp
      change Complex.ofRealHom (ρ (actualFourEliminantFactor n m))=0
      rw[show Complex.ofRealHom (ρ (actualFourEliminantFactor n m))=
        (actualFourEliminantFactor n m).eval₂ (Complex.ofRealHom.comp (Rat.castHom ℝ)) (T:ℂ) by
          exact Polynomial.hom_eval₂ (actualFourEliminantFactor n m) (Rat.castHom ℝ) Complex.ofRealHom T,hHom]
      exact h
    have hProd:(∏m∈Finset.Icc 2 (min 6 H),ρ (actualFourEliminantFactor (fourTuple A B H) m))=0:=
      Finset.prod_eq_zero (Finset.mem_Icc.2 ⟨hm2,hm6⟩) hP
    rw[hProd,mul_zero]

theorem actualFourCandidate_root {A B H:ℕ}(hn:normalizedTuple A B H):
    (actualFourCandidate A B H).eval₂ (Rat.castHom ℝ) ((sidonConstant (fourTuple A B H))⁻¹^2)=0:=
  radical_eval₂_zero (actualFourRawCandidate_ne_zero hn) _ _ (actualFourRawCandidate_root hn)

/-- Literal original rational polynomial, actual extremal value and
finite termination of the eight-real-variable rational LP selection.
The separate quantitative degree estimate is not used or included. -/
theorem actual_contact_selection_rule {A B H:ℕ}(hn:normalizedTuple A B H):
    actualFourCandidate A B H≠0∧Squarefree (actualFourCandidate A B H)∧
    (actualFourCandidate A B H).eval₂ (Rat.castHom ℝ) ((sidonConstant (fourTuple A B H))⁻¹^2)=0∧
    ∃m:ℕ,∀k:ℕ,m≤k→
      let N:ℕ:=(H+2)*2^k
      {x:ℝ|(actualFourCandidate A B H).eval₂ (Rat.castHom ℝ) x=0}∩
        Icc ((rationalLPUpper A B H N)⁻¹^2) ((rationalLPLower A B H N)⁻¹^2)=
        {(sidonConstant (fourTuple A B H))⁻¹^2}:=by
  have hNe:actualFourCandidate A B H≠0:=UniqueFactorizationMonoid.radical_ne_zero
  refine ⟨hNe,actualFourCandidate_squarefree A B H,actualFourCandidate_root hn,?_⟩
  let P:=actualFourCandidate A B H
  have hRoot:(P.map (algebraMap ℚ ℝ)).IsRoot ((sidonConstant (fourTuple A B H))⁻¹^2):=by
    unfold Polynomial.IsRoot
    rw[Polynomial.eval_map]
    exact actualFourCandidate_root hn
  have hMap:Rat.castHom ℝ=algebraMap ℚ ℝ:=by rfl
  simpa only[Polynomial.IsRoot,Polynomial.eval_map,hMap,P] using actual_polynomial_root_isolation hn P hNe hRoot

end
end R533.Actual
