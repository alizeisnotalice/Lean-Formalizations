module
public import R533.ActualRelationLattice

@[expose] public section
namespace R533.Actual
open Finset Set LinearMap
open scoped BigOperators
noncomputable section

def frequencySpan (K:Type*) [Field K] [CharZero K] {m r:ℕ}(A:Fin r→Fin m→ℤ):
    Submodule K (Fin m→K):=Submodule.span K (range (fun j i=>(A j i:K)))

def relationBilin (K:Type*)[Field K](m:ℕ):LinearMap.BilinForm K (Fin m→K):=
  dotProductBilin K K

theorem relationBilin_refl (K:Type*)[Field K](m:ℕ):
    (relationBilin K m).IsRefl:=by
  intro x y h
  change dotProduct x y=0 at h
  change dotProduct y x=0
  rwa[dotProduct_comm]

theorem relationBilin_nondegenerate (K:Type*)[Field K](m:ℕ):
    (relationBilin K m).Nondegenerate:=by
  classical
  constructor
  · intro x hx
    funext i
    have H:=hx (Pi.single i 1)
    change dotProduct x (Pi.single i 1)=0 at H
    simpa[dotProduct_single] using H
  · intro x hx
    funext i
    have H:=hx (Pi.single i 1)
    change dotProduct (Pi.single i 1) x=0 at H
    simpa[single_dotProduct] using H

theorem frequency_orthogonal_iff (K:Type*)[Field K][CharZero K]{m r:ℕ}
    (A:Fin r→Fin m→ℤ)(x:Fin m→K):
    x∈(relationBilin K m).orthogonal (frequencySpan K A)↔
      ∀j,∑i,x i*(A j i:K)=0:=by
  constructor
  · intro h j
    have H:=h (fun i=>(A j i:K)) (Submodule.subset_span ⟨j,rfl⟩)
    change (∑i,(A j i:K)*x i)=0 at H
    simpa[mul_comm] using H
  · intro h
    rw[LinearMap.BilinForm.mem_orthogonal_iff]
    intro v hv
    obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun K).mp hv
    rw[←hc]
    simp only[map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
    have he(j:Fin r):(relationBilin K m) (fun i=>(A j i:K)) x=0:=by
      change (∑i,(A j i:K)*x i)=0
      simpa[mul_comm] using h j
    simp[he]

theorem rational_span_eq_ker {m r:ℕ}{A:Fin r→Fin m→ℤ}{k:Fin m→ℤ}
    (h:rankOneLattice A k)(x:Fin m→ℚ):
    x∈frequencySpan ℚ A↔∑i,(k i:ℚ)*x i=0:=by
  constructor
  · intro hx
    have hk:(fun i=>(k i:ℚ))∈(relationBilin ℚ m).orthogonal (frequencySpan ℚ A):=
      (frequency_orthogonal_iff _ _ _).2 fun j=>by exact_mod_cast generator_relation h j
    have H:=hk x hx
    change ∑i,x i*(k i:ℚ)=0 at H
    simpa[mul_comm] using H
  · intro hx
    rw[←LinearMap.BilinForm.orthogonal_orthogonal (relationBilin_nondegenerate ℚ m)
      (relationBilin_refl ℚ m) (frequencySpan ℚ A)]
    rw[LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy
    obtain ⟨q,hq⟩:=rational_relation_single h y ((frequency_orthogonal_iff _ _ _).1 hy)
    change (∑i,y i*x i)=0
    simp_rw[hq,mul_assoc,←Finset.mul_sum,hx,mul_zero]

theorem cast_frequency_span {m r:ℕ}(A:Fin r→Fin m→ℤ)(x:Fin m→ℚ)
    (hx:x∈frequencySpan ℚ A):
    (fun i=>(x i:ℝ))∈frequencySpan ℝ A:=by
  obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun ℚ).mp hx
  refine (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨fun j=>(c j:ℝ),?_⟩
  funext i
  have H:=congrFun hc i
  simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at H ⊢
  exact_mod_cast H

theorem real_span_eq_ker {m r:ℕ}{A:Fin r→Fin m→ℤ}{k:Fin m→ℤ}
    (h:rankOneLattice A k)(hk:∃j,k j≠0)(x:Fin m→ℝ):
    x∈frequencySpan ℝ A↔relationDot k x=0:=by
  constructor
  · intro hx
    have hk':(fun i=>(k i:ℝ))∈(relationBilin ℝ m).orthogonal (frequencySpan ℝ A):=
      (frequency_orthogonal_iff _ _ _).2 fun j=>by exact_mod_cast generator_relation h j
    have H:=hk' x hx
    change (∑i,x i*(k i:ℝ))=0 at H
    simpa[relationDot,mul_comm] using H
  · intro hx
    obtain ⟨j,hj⟩:=hk
    have hjQ:(k j:ℚ)≠0:=by exact_mod_cast hj
    have hjR:(k j:ℝ)≠0:=by exact_mod_cast hj
    let v:Fin m→Fin m→ℚ:=fun i=>Pi.single i (1:ℚ)-((k i:ℚ)/(k j:ℚ)) • Pi.single j (1:ℚ)
    have hv(i:Fin m):v i∈frequencySpan ℚ A:=by
      apply (rational_span_eq_ker h _).2
      change ∑s,(k s:ℚ)*((Pi.single i (1:ℚ) : Fin m→ℚ) s-(k i:ℚ)/(k j:ℚ)*(Pi.single j (1:ℚ) : Fin m→ℚ) s)=0
      simp_rw[mul_sub,Finset.sum_sub_distrib,show ∀s:Fin m,(k s:ℚ)*((k i:ℚ)/(k j:ℚ)*(Pi.single j (1:ℚ) : Fin m→ℚ) s)=
         ((k i:ℚ)/(k j:ℚ))*((k s:ℚ)*(Pi.single j (1:ℚ) : Fin m→ℚ) s) by intro; ring,←Finset.mul_sum]
      rw[←dotProduct,←dotProduct,dotProduct_single_one,dotProduct_single_one]
      field_simp <;> ring
    have hc(i:Fin m):(fun z=>(v i z:ℝ))∈frequencySpan ℝ A:=cast_frequency_span A _ (hv i)
    have hsum:(∑i,x i • (fun z=>(v i z:ℝ)))∈frequencySpan ℝ A:=
      Submodule.sum_mem _ fun i _=>Submodule.smul_mem _ _ (hc i)
    have he:(∑i,x i • (fun z=>(v i z:ℝ)))=x:=by
      funext z
      have hcast(i:Fin m):(v i z:ℝ)=(Pi.single i (1:ℝ) : Fin m→ℝ) z-(k i:ℝ)/(k j:ℝ)*(Pi.single j (1:ℝ) : Fin m→ℝ) z:=by
        simp only[v,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_intCast]
        have hS(a:Fin m):(((Pi.single a (1:ℚ) : Fin m→ℚ) z:ℚ):ℝ)=(Pi.single a (1:ℝ) : Fin m→ℝ) z:=by
          by_cases h:a=z <;> simp[Pi.single_apply,h,eq_comm]
        rw[hS,hS]
      simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hcast,mul_sub,Finset.sum_sub_distrib]
      have hf:(∑i,x i*(Pi.single i (1:ℝ) : Fin m→ℝ) z)=x z:=by simp[Pi.single_apply,Finset.sum_ite_eq',eq_comm]
      rw[hf]
      have hzero:(∑i,x i*((k i:ℝ)/(k j:ℝ)*(Pi.single j (1:ℝ) : Fin m→ℝ) z))=0:=by
        calc
          _=(∑i,(k i:ℝ)*x i)*((k j:ℝ)⁻¹*(Pi.single j (1:ℝ) : Fin m→ℝ) z):=by rw[Finset.sum_mul];apply Finset.sum_congr rfl;intro i _;ring
          _=0:=by rw[show (∑i,(k i:ℝ)*x i)=0 from hx,zero_mul]
      rw[hzero,sub_zero]
    rw[←he]
    exact hsum
end
end R533.Actual
