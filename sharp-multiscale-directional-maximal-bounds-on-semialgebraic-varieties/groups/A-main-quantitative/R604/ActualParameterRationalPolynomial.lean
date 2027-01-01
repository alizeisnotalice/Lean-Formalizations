module
public import R604.ActualRationalSignCells

@[expose] public section
namespace R604
open Polynomial
noncomputable section

abbrev ParameterRationalPolynomial (n:ℕ):=List (ParameterRational n)

def ParameterRationalPolynomial.valid {n:ℕ}(P:ParameterRationalPolynomial n)(x:Ambient n):Prop:=
  ∀r∈P,r.valid x

def ParameterRationalPolynomial.value {n:ℕ}(P:ParameterRationalPolynomial n)(x:Ambient n):Polynomial ℝ:=
  match P with
  | []=>0
  | r::rs=>C (r.value x)+X*(ParameterRationalPolynomial.value rs x)

def rationalPolynomialAdd {n:ℕ} (P Q:ParameterRationalPolynomial n):ParameterRationalPolynomial n:=
  match P,Q with
  | [],Q=>Q
  | P,[]=>P
  | r::rs,s::ss=>r.add s::rationalPolynomialAdd rs ss

def rationalPolynomialScale {n:ℕ}(a:ParameterRational n)(P:ParameterRationalPolynomial n):ParameterRationalPolynomial n:=
  P.map (a.mul ·)

def rationalPolynomialShift {n:ℕ}(k:ℕ)(P:ParameterRationalPolynomial n):ParameterRationalPolynomial n:=
  List.replicate k (ParameterRational.ofPolynomial 0)++P

theorem rationalPolynomialAdd_valid {n:ℕ}(P Q:ParameterRationalPolynomial n)(x:Ambient n)
    (hP:P.valid x)(hQ:Q.valid x):
    (rationalPolynomialAdd P Q).valid x:=by
  induction P generalizing Q with
  | nil=>exact hQ
  | cons r rs ih=>
    cases Q with
    | nil=>exact hP
    | cons s ss=>
      intro q hq
      simp only [rationalPolynomialAdd,List.mem_cons] at hq
      rcases hq with rfl|hq
      · exact ParameterRational.add_valid r s x (hP r (by simp)) (hQ s (by simp))
      · exact ih ss (fun t ht=>hP t (by simp [ht])) (fun t ht=>hQ t (by simp [ht])) q hq

theorem rationalPolynomialAdd_value {n:ℕ}(P Q:ParameterRationalPolynomial n)(x:Ambient n)
    (hP:P.valid x)(hQ:Q.valid x):
    (rationalPolynomialAdd P Q).value x=P.value x+Q.value x:=by
  induction P generalizing Q with
  | nil=>simp [rationalPolynomialAdd,ParameterRationalPolynomial.value]
  | cons r rs ih=>
    cases Q with
    | nil=>simp [rationalPolynomialAdd,ParameterRationalPolynomial.value]
    | cons s ss=>
      simp only [rationalPolynomialAdd,ParameterRationalPolynomial.value]
      rw [ParameterRational.add_value r s x (hP r (by simp)) (hQ s (by simp))]
      rw [ih ss (fun t ht=>hP t (by simp [ht])) (fun t ht=>hQ t (by simp [ht]))]
      simp only [map_add]
      ring

theorem rationalPolynomialScale_valid {n:ℕ}(a:ParameterRational n)(P:ParameterRationalPolynomial n)
    (x:Ambient n)(ha:a.valid x)(hP:P.valid x):(rationalPolynomialScale a P).valid x:=by
  intro r hr
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hr
  exact ParameterRational.mul_valid _ _ _ ha (hP q hq)

theorem rationalPolynomialScale_value {n:ℕ}(a:ParameterRational n)(P:ParameterRationalPolynomial n)
    (x:Ambient n):(rationalPolynomialScale a P).value x=C (a.value x)*P.value x:=by
  induction P with
  | nil=>simp [rationalPolynomialScale,ParameterRationalPolynomial.value]
  | cons r rs ih=>
    simp only [rationalPolynomialScale,List.map_cons,ParameterRationalPolynomial.value]
    rw [show ParameterRationalPolynomial.value (List.map (a.mul ·) rs) x=C (a.value x)*ParameterRationalPolynomial.value rs x from ih]
    rw [ParameterRational.mul_value,map_mul]
    ring

theorem rationalPolynomialShift_valid {n:ℕ}(k:ℕ)(P:ParameterRationalPolynomial n)
    (x:Ambient n)(hP:P.valid x):(rationalPolynomialShift k P).valid x:=by
  intro r hr
  rcases List.mem_append.mp hr with h|h
  · obtain ⟨_,rfl⟩:=List.mem_replicate.mp h
    exact ParameterRational.ofPolynomial_valid _ _
  · exact hP r h

theorem rationalPolynomialShift_value {n:ℕ}(k:ℕ)(P:ParameterRationalPolynomial n)
    (x:Ambient n):(rationalPolynomialShift k P).value x=X^k*P.value x:=by
  induction k with
  | zero=>simp [rationalPolynomialShift]
  | succ k ih=>
    simp only [rationalPolynomialShift,List.replicate_succ,List.cons_append,ParameterRationalPolynomial.value,
      ParameterRational.ofPolynomial_value,saEval,map_zero,pow_succ]
    rw [show ((List.replicate k (ParameterRational.ofPolynomial 0)++P):ParameterRationalPolynomial n).value x=X^k*P.value x from ih]
    ring

end
end R604
