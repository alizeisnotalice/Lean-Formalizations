module
public import R587.ActualToeplitzTriangle
@[expose] public section
noncomputable section
namespace R587
open Set Filter
open scoped BigOperators

def toeplitzSeries (f:ℤ→ℝ)(z:ℂ):ℂ:=∑' b, (f b:ℂ)*z^b

def toeplitzDifference (f:ℤ→ℝ)(b:ℤ):ℝ:=f b-f (b-1)

def toeplitzFinite (f:ℤ→ℝ):Prop:=∃l u:ℤ,∀b, b<l∨u<b→f b=0

theorem toeplitzFinite_difference {f:ℤ→ℝ}(hf:toeplitzFinite f):
    toeplitzFinite (toeplitzDifference f):=by
  obtain ⟨l,u,h⟩:=hf
  refine ⟨l,u+1,fun b hb=>?_⟩
  unfold toeplitzDifference
  rw [h b (by omega),h (b-1) (by omega),sub_self]

theorem toeplitzFinite_summable {f:ℤ→ℝ}(hf:toeplitzFinite f)(g:ℤ→ℂ):
    Summable (fun b=>(f b:ℂ)*g b):=by
  obtain ⟨l,u,h⟩:=hf
  apply summable_of_ne_finset_zero (s:=Finset.Icc l u)
  intro b hb
  rw [h b (by simp only [Finset.mem_Icc,not_and_or,not_le] at hb;omega),Complex.ofReal_zero,zero_mul]

theorem toeplitzSeries_mul_sub {f:ℤ→ℝ}(hf:toeplitzFinite f){z:ℂ}(hz:z≠0):
    (1-z)*toeplitzSeries f z=toeplitzSeries (toeplitzDifference f) z:=by
  have h₁:=toeplitzFinite_summable hf (fun b=>z^b)
  have hf₂:toeplitzFinite (fun b=>f (b-1)):=by
    obtain ⟨l,u,h⟩:=hf
    exact ⟨l+1,u+1,fun b hb=>h _ (by omega)⟩
  have h₂:=toeplitzFinite_summable hf₂ (fun b=>z^b)
  have hShift:(∑' b:ℤ, (f (b-1):ℂ)*z^b)=z*(∑' b:ℤ,(f b:ℂ)*z^b):=by
    rw [←(Equiv.addRight (1:ℤ)).tsum_eq (fun b:ℤ=>(f (b-1):ℂ)*z^b)]
    simp only [Equiv.coe_addRight,add_sub_cancel_right,zpow_add₀ hz,zpow_one]
    rw [←tsum_mul_left]
    congr with b
    ring
  unfold toeplitzSeries toeplitzDifference
  simp only [Complex.ofReal_sub,sub_mul]
  rw [h₁.tsum_sub h₂,hShift]
  ring

theorem toeplitzWeight_finite (k:ℕ)(r:ℤ):
    toeplitzFinite (fun b=>toeplitzWeight k (r+b)):=by
  refine ⟨-(k:ℤ)-r,(k:ℤ)-r,fun b hb=>toeplitzWeight_zero ?_⟩
  rw [le_abs]
  omega

def toeplitzTrunc (k:ℕ)(r a:ℤ)(b:ℤ):ℝ:=
  if a≤b then toeplitzWeight k (r+b) else 0

def toeplitzTailSlope (k:ℕ)(r a:ℤ)(b:ℤ):ℝ:=
  if a<b then toeplitzSlope k (r+b) else 0

def toeplitzAtom (a:ℤ)(c:ℝ)(b:ℤ):ℝ:=if b=a then c else 0

theorem toeplitzTrunc_finite (k:ℕ)(r a:ℤ):toeplitzFinite (toeplitzTrunc k r a):=by
  obtain ⟨l,u,h⟩:=toeplitzWeight_finite k r
  refine ⟨l,u,fun b hb=>?_⟩
  unfold toeplitzTrunc
  simp [h b hb]

theorem toeplitzTailSlope_finite (k:ℕ)(r a:ℤ):toeplitzFinite (toeplitzTailSlope k r a):=by
  obtain ⟨l,u,h⟩:=toeplitzFinite_difference (toeplitzWeight_finite k r)
  refine ⟨l,u,fun b hb=>?_⟩
  have hs:toeplitzSlope k (r+b)=toeplitzDifference (fun j=>toeplitzWeight k (r+j)) b:=by
    unfold toeplitzSlope toeplitzDifference
    rw [show r+b-1=r+(b-1) by ring]
  simp [toeplitzTailSlope,hs,h b hb]

theorem toeplitzAtom_finite (a:ℤ)(c:ℝ):toeplitzFinite (toeplitzAtom a c):=
  ⟨a,a,fun b hb=>if_neg (by omega)⟩

theorem toeplitzTrunc_difference (k:ℕ)(r a b:ℤ):
    toeplitzDifference (toeplitzTrunc k r a) b=
      toeplitzAtom a (toeplitzWeight k (r+a)) b+toeplitzTailSlope k r a b:=by
  unfold toeplitzDifference toeplitzTrunc toeplitzAtom toeplitzTailSlope toeplitzSlope
  split_ifs <;> try omega
  all_goals first | subst b; simp | simp [show r+b-1=r+(b-1) by ring]

theorem toeplitzTailSlope_difference (k:ℕ)(r a b:ℤ):
    toeplitzDifference (toeplitzTailSlope k r a) b=
      toeplitzAtom (a+1) (toeplitzSlope k (r+a+1)) b+
        (if a+1<b then toeplitzSlope k (r+b)-toeplitzSlope k (r+b-1) else 0):=by
  unfold toeplitzDifference toeplitzTailSlope toeplitzAtom
  split_ifs <;> try omega
  all_goals first | subst b; simp [add_assoc] | simp [show r+b-1=r+(b-1) by ring]

theorem toeplitzSeries_atom (a:ℤ)(c:ℝ)(z:ℂ):
    toeplitzSeries (toeplitzAtom a c) z=(c:ℂ)*z^a:=by
  unfold toeplitzSeries toeplitzAtom
  rw [tsum_eq_single a]
  · simp
  · intro b hb
    simp [hb]

theorem toeplitzSeries_add {f g:ℤ→ℝ}(hf:toeplitzFinite f)(hg:toeplitzFinite g)(z:ℂ):
    toeplitzSeries (fun b=>f b+g b) z=toeplitzSeries f z+toeplitzSeries g z:=by
  unfold toeplitzSeries
  simp only [Complex.ofReal_add,add_mul]
  exact (toeplitzFinite_summable hf _).tsum_add (toeplitzFinite_summable hg _)

def toeplitzKernel (k:ℕ)(r a:ℤ)(z:ℂ):ℂ:=toeplitzSeries (toeplitzTrunc k r a) z

theorem toeplitzKernel_first (k:ℕ)(r a:ℤ){z:ℂ}(hz:z≠0):
    (1-z)*toeplitzKernel k r a z=
      (toeplitzWeight k (r+a):ℂ)*z^a+toeplitzSeries (toeplitzTailSlope k r a) z:=by
  unfold toeplitzKernel
  rw [toeplitzSeries_mul_sub (toeplitzTrunc_finite ..) hz]
  rw [show toeplitzDifference (toeplitzTrunc k r a) = fun b=>toeplitzAtom a (toeplitzWeight k (r+a)) b+toeplitzTailSlope k r a b from funext (toeplitzTrunc_difference k r a)]
  rw [toeplitzSeries_add (toeplitzAtom_finite ..) (toeplitzTailSlope_finite ..),toeplitzSeries_atom]

end R587
