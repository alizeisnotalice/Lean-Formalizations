module
public import R533.ActualRankOneMinimax
public import Mathlib.RingTheory.Ideal.IsPrincipal
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section
namespace R533.Actual
open Finset Set
open scoped BigOperators
noncomputable section

/-- Rows are the true frequency coordinates and the common-phase row. -/
def integerRelation {m r:ℕ}(A:Fin r→Fin m→ℤ)(u:Fin m→ℤ):Prop:=
  ∀j,∑i,u i*A j i=0

def rankOneLattice {m r:ℕ}(A:Fin r→Fin m→ℤ)(k:Fin m→ℤ):Prop:=
  ∀u,integerRelation A u↔∃c:ℤ,∀i,u i=c*k i

theorem generator_relation {m r:ℕ}{A:Fin r→Fin m→ℤ}{k:Fin m→ℤ}
    (h:rankOneLattice A k):integerRelation A k:=
  (h k).2 ⟨1,by simp⟩

theorem rankOneLattice_bezout {m r:ℕ}{A:Fin r→Fin m→ℤ}{k:Fin m→ℤ}
    (h:rankOneLattice A k)(hk:∃i,k i≠0):
    ∃v:Fin m→ℤ,∑i,k i*v i=1:=by
  let I:Ideal ℤ:=Ideal.span (range k)
  obtain ⟨g,hg⟩:=Submodule.IsPrincipal.principal I
  have hd (i:Fin m):g∣k i:=by
    have hm:k i∈I:=Ideal.subset_span ⟨i,rfl⟩
    rw[hg] at hm
    exact (Ideal.mem_span_singleton).mp hm
  choose b hb using hd
  obtain ⟨j,hj⟩:=hk
  have hg0:g≠0:=by intro h0; exact hj (by rw[hb j,h0,zero_mul])
  have hB:integerRelation A b:=by
    intro j'
    have H:=generator_relation h j'
    simp_rw[hb] at H
    have he:g*(∑i,b i*A j' i)=0:=by
      rw[Finset.mul_sum];convert H using 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    exact (mul_eq_zero.mp he).resolve_left hg0
  obtain ⟨c,hc⟩:=(h b).1 hB
  have hgc:g*c=1:=by
    have H: (g*c)*k j=1*k j:=by rw[mul_assoc,←hc j,←hb j,one_mul] 
    exact mul_right_cancel₀ hj H
  have hone: (1:ℤ)∈I:=by
    rw[hg,Ideal.mem_span_singleton]
    exact ⟨c,hgc.symm⟩
  obtain ⟨v,hv⟩:=(Submodule.mem_span_range_iff_exists_fun ℤ).mp hone
  refine ⟨v,?_⟩
  convert hv using 1
  apply Finset.sum_congr rfl
  intro i _
  simp[smul_eq_mul,mul_comm]

theorem rational_vector_clear {m:ℕ}(x:Fin m→ℚ):
    ∃N:ℕ,0<N∧∃u:Fin m→ℤ,∀i,(u i:ℚ)=(N:ℚ)*x i:=by
  classical
  let N:=∏i:Fin m,(x i).den
  have hN:0<N:=Finset.prod_pos fun i _=>Rat.den_pos _
  have hd(i:Fin m):(x i).den ∣ N:=Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose c hc using hd
  refine ⟨N,hN,fun i=>(c i:ℤ)*(x i).num,?_⟩
  intro i
  have hi:(N:ℚ)=(x i).den*(c i:ℚ):=by exact_mod_cast hc i
  have hmul:(x i).den*(x i)=(x i).num := by
    calc
      _=(x i)*((x i).den:ℚ):=by ring
      _=_:= (eq_div_iff (by exact_mod_cast (x i).den_nz : ((x i).den:ℚ)≠0)).mp (Rat.num_div_den (x i)).symm
  rw[hi]
  push_cast
  linear_combination -(c i:ℚ)*hmul

theorem rational_relation_single {m r:ℕ}{A:Fin r→Fin m→ℤ}{k:Fin m→ℤ}
    (h:rankOneLattice A k)(x:Fin m→ℚ)(hx:∀j,∑i,x i*(A j i:ℚ)=0):
    ∃q:ℚ,∀i,x i=q*(k i:ℚ):=by
  obtain ⟨N,hN,u,hu⟩:=rational_vector_clear x
  have hU:integerRelation A u:=by
    intro j
    have H:∑i,(u i:ℚ)*(A j i:ℚ)=0:=by
      simp_rw[hu,mul_assoc,←Finset.mul_sum,hx j,mul_zero]
    exact_mod_cast H
  obtain ⟨c,hc⟩:=(h u).1 hU
  refine ⟨(c:ℚ)/N,fun i=>?_⟩
  have hN':(N:ℚ)≠0:=by exact_mod_cast hN.ne'
  have H: (N:ℚ)*x i=(c:ℚ)*(k i:ℚ):=by
    rw[←hu i]
    exact_mod_cast hc i
  field_simp
  linear_combination H

end
end R533.Actual
