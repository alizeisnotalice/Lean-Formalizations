module
public import R533.ActualPhaseMinimax
public import R533.ActualCirclePhases
public import R533.ActualFourSpecial
public import Mathlib.Data.Int.GCD

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section

def affineRelation {m:ℕ}(n k:Fin m→ℤ):Prop:=
  (∑i,k i)=0∧(∑i,k i*n i)=0

def rankTwoAffineLattice {m:ℕ}(n k b:Fin m→ℤ):Prop:=
  ∀u,affineRelation n u↔∃p q:ℤ,∀i,u i=p*k i+q*b i

theorem twoRows_are_relations {m:ℕ}{n k b:Fin m→ℤ}(h:rankTwoAffineLattice n k b):
    affineRelation n k∧affineRelation n b:=
  ⟨(h k).2 ⟨1,0,by simp⟩,(h b).2 ⟨0,1,by simp⟩⟩

/-- Actual Bezout lift for a normalized tuple. -/
theorem normalized_four_bezout {A B H:ℕ}(h:Nat.gcd A (Nat.gcd B H)=1):
    ∃q:Fin 4→ℤ,(∑i,q i)=0∧(∑i,q i*fourTuple A B H i)=1:=by
  let a:=Nat.gcdA A (Nat.gcd B H)
  let b:=Nat.gcdB A (Nat.gcd B H)
  let u:=Nat.gcdA B H
  let v:=Nat.gcdB B H
  have H₁:(A:ℤ)*a + (Nat.gcd B H:ℤ)*b=1:=by
    rw[←Nat.gcd_eq_gcd_ab,h];norm_num
  have H₂:(B:ℤ)*u+(H:ℤ)*v=(Nat.gcd B H:ℤ):=(Nat.gcd_eq_gcd_ab B H).symm
  refine ⟨![-a-b*u-b*v,a,b*u,b*v],?_,?_⟩
  · simp[Fin.sum_univ_four]; ring
  · simp[Fin.sum_univ_four,fourTuple]
    linear_combination H₁+b*H₂

theorem affine_orbit_all_relations {m:ℕ}(n:Fin m→ℤ)
    (j:Fin m)(hj:n j=0)(q:Fin m→ℤ)(hq₀:∑i,q i=0)(hq₁:∑i,q i*n i=1)
    (φ x:Fin m→ℝ):
    phaseOrbit n φ x↔∀u:Fin m→ℤ,affineRelation n u→
      phaseCongruent (relationDot u x) (relationDot u φ):=by
  constructor
  · rintro ⟨s,t,h⟩ u hu
    choose z hz using h
    refine ⟨∑i,u i*z i,?_⟩
    unfold relationDot
    simp_rw[hz,mul_add,Finset.sum_add_distrib,←mul_assoc,←Finset.sum_mul]
    push_cast
    have h0:∑i,(u i:ℝ)=0:=by exact_mod_cast hu.1
    have h1:∑i,(u i:ℝ)*(n i:ℝ)=0:=by exact_mod_cast hu.2
    rw[h0,h1]
    ring
  · intro h
    let s:=x j-φ j
    let t:=∑i,(q i:ℝ)*(x i-φ i)
    refine ⟨s,t,fun i=>?_⟩
    let u:Fin m→ℤ:=Pi.single i (1:ℤ)-Pi.single j (1:ℤ)-(n i) • q
    have hu:affineRelation n u:=by
      constructor
      · simp only[u,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_sub_distrib,←Finset.mul_sum,
          hq₀,mul_zero]
        classical
        simp
      · simp only[u,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum,hq₁,mul_one]
        rw[←dotProduct,←dotProduct,single_dotProduct,single_dotProduct,hj]
        ring
    obtain ⟨z,hz⟩:=h u hu
    have he (a:Fin m→ℝ):relationDot u a=a i-a j-(n i:ℝ)*(∑k,(q k:ℝ)*a k):=by
      classical
      unfold relationDot
      have hv (l k:Fin m):(((Pi.single l (1:ℤ):Fin m→ℤ) k:ℤ):ℝ)=(Pi.single l (1:ℝ):Fin m→ℝ) k:=by
        by_cases H:l=k <;> simp[Pi.single_apply,H,eq_comm]
      simp only[u,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sub,Int.cast_mul,hv,sub_mul,
        Finset.sum_sub_distrib,mul_assoc,←Finset.mul_sum]
      rw[←dotProduct,←dotProduct,single_dotProduct,single_dotProduct]
      ring
    rw[he,he] at hz
    refine ⟨z,?_⟩
    unfold s t
    simp_rw[mul_sub,Finset.sum_sub_distrib]
    linarith

theorem affine_relation_congruent_combination {m:ℕ}(k b u:Fin m→ℤ)(p q:ℤ)
    (hu:∀i,u i=p*k i+q*b i)(φ x:Fin m→ℝ)
    (hk:phaseCongruent (relationDot k x) (relationDot k φ))
    (hb:phaseCongruent (relationDot b x) (relationDot b φ)):
    phaseCongruent (relationDot u x) (relationDot u φ):=by
  obtain ⟨p',hp'⟩:=hk
  obtain ⟨q',hq'⟩:=hb
  refine ⟨p*p'+q*q',?_⟩
  unfold relationDot at *
  simp_rw[hu,Int.cast_add,Int.cast_mul,add_mul,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum]
  push_cast
  linear_combination (p:ℝ)*hp'+(q:ℝ)*hq'

theorem normalized_twoRow_phaseOrbit {A B H:ℕ}(h:Nat.gcd A (Nat.gcd B H)=1)
    {k b:Fin 4→ℤ}(hL:rankTwoAffineLattice (fourTuple A B H) k b)(φ x:Fin 4→ℝ):
    phaseOrbit (fourTuple A B H) φ x↔
      phaseCongruent (relationDot k x) (relationDot k φ)∧
      phaseCongruent (relationDot b x) (relationDot b φ):=by
  obtain ⟨q,hq₀,hq₁⟩:=normalized_four_bezout h
  rw[affine_orbit_all_relations _ 0 (by simp[fourTuple]) q hq₀ hq₁]
  constructor
  · intro h
    exact ⟨h k (twoRows_are_relations hL).1,h b (twoRows_are_relations hL).2⟩
  · rintro ⟨hk,hb⟩ u hu
    obtain ⟨p,q,he⟩:=(hL u).1 hu
    exact affine_relation_congruent_combination k b u p q he φ x hk hb

end
end R533.Actual
