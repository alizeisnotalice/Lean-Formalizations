module
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section

/-- Split a genuine finite sum into two selected coordinates and the rest. -/
theorem sum_two_split {l:ℕ}(f:Fin l→ℝ){i j:Fin l}(hij:i≠j):
    (∑ k,f k)=f i+f j+∑ k∈((Finset.univ.erase i).erase j),f k := by
  classical
  have hi : i∈(Finset.univ : Finset (Fin l)):=by simp
  have hj : j∈(Finset.univ.erase i : Finset (Fin l)):=by simp [hij.symm]
  have h1:=Finset.sum_erase_add (s:=Finset.univ) (f:=f) hi
  have h2:=Finset.sum_erase_add (s:=Finset.univ.erase i) (f:=f) hj
  linarith

theorem angle_pair_le {l:ℕ}(x:Fin l→ℝ)(hx:∀i,0≤x i)(hs:∑i,x i=π)
    {i j:Fin l}(hij:i≠j):x i+x j≤π :=by
  rw[sum_two_split x hij] at hs
  have h:(0:ℝ)≤∑ k∈((Finset.univ.erase i).erase j),x k:=Finset.sum_nonneg fun k _=>hx k
  linarith

/-- Exact finite Jensen with equality characterization on the concavity interval. -/
theorem angle_sum_cos_small {l:ℕ}(hl:0<l)(x:Fin l→ℝ)
    (hx:∀i,0≤x i∧x i≤π/2)(hs:∑i,x i=π):
    (∑i,cos (x i))≤(l:ℝ)*cos (π/l) ∧
      ((∑i,cos (x i))=(l:ℝ)*cos (π/l)→∀i,x i=π/l) :=by
  classical
  have hlR:0<(l:ℝ):=by exact_mod_cast hl
  let w:Fin l→ℝ:=fun _=>(l:ℝ)⁻¹
  have hw:∀i∈(Finset.univ:Finset (Fin l)),0<w i:=fun _ _=>inv_pos.mpr hlR
  have hw1:(∑i,w i)=1:=by simp [w,hlR.ne']
  have hmem:∀i∈(Finset.univ:Finset (Fin l)),x i∈Icc (-(π/2)) (π/2):=
    fun i _=>⟨by linarith[Real.pi_pos,(hx i).1],(hx i).2⟩
  have havg:(∑i,w i • x i)=π/(l:ℝ):=by
    simp only[w,smul_eq_mul,←Finset.mul_sum,hs]
    ring
  have hcos:(∑i,w i • cos (x i))=(l:ℝ)⁻¹*(∑i,cos (x i)):=by
    simp only[w,smul_eq_mul,←Finset.mul_sum]
  have hj:=strictConcaveOn_cos_Icc.concaveOn.le_map_sum
    (fun i hi=>(hw i hi).le) hw1 hmem
  rw[havg,hcos] at hj
  have hbound:(∑i,cos (x i))≤(l:ℝ)*cos (π/l):=by
    rw [mul_comm (l:ℝ)]
    apply (div_le_iff₀ hlR).mp
    simpa only[div_eq_mul_inv,mul_comm _ ((l:ℝ)⁻¹)] using hj
  refine ⟨hbound,fun he i=>?_⟩
  have hJ:(cos (∑i,w i • x i))≤∑i,w i • cos (x i):=by
    rw[havg,hcos,he]
    field_simp [hlR.ne'] <;> exact le_rfl
  have H:=strictConcaveOn_cos_Icc.eq_of_map_sum_le hw hw1 hmem hJ
  have heq:(∑j,x j)=(l:ℝ)*x i:=by
    trans ∑_j:Fin l,x i
    · exact Finset.sum_congr rfl fun j hj=>H hj (Finset.mem_univ i)
    · simp
  apply (eq_div_iff hlR.ne').mpr
  linarith

/-- Actual two-angle averaging; the cosine sum cannot decrease if
the two nonnegative angles have total at most π. -/
theorem cosine_pair_average {a b:ℝ}(ha:0≤a)(hb:0≤b)(h:a+b≤π):
    cos a+cos b≤2*cos ((a+b)/2) :=by
  rw[Real.cos_add_cos]
  have hc:0≤cos ((a+b)/2):=Real.cos_nonneg_of_mem_Icc ⟨by linarith[Real.pi_pos],by linarith⟩
  exact mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)

/-- The true global angular inequality, including equality, without
any assumption that each angle lies in the concavity interval. -/
theorem angle_sum_cos_simplex {l:ℕ}(hl:4≤l)(x:Fin l→ℝ)
    (hx:∀i,0≤x i)(hs:∑i,x i=π):
    (∑i,cos (x i))≤(l:ℝ)*cos (π/l) ∧
      ((∑i,cos (x i))=(l:ℝ)*cos (π/l)→∀i,x i=π/l) :=by
  classical
  by_cases hsmall:∀i,x i≤π/2
  · exact angle_sum_cos_small (by omega) x (fun i=>⟨hx i,hsmall i⟩) hs
  push_neg at hsmall
  obtain ⟨i,hi⟩:=hsmall
  let j:Fin l:=if i=⟨0,by omega⟩ then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have hij:i≠j:=by
    unfold j
    split
    · rename_i h
      rw[h]
      intro H
      have H':=(congrArg Fin.val H)
      norm_num at H'
    · assumption
  let y:Fin l→ℝ:=fun k=>if k=i∨k=j then (x i+x j)/2 else x k
  have hyi:y i=(x i+x j)/2:=by simp[y]
  have hyj:y j=(x i+x j)/2:=by simp[y]
  have hrest (k:Fin l)(hk:k∈((Finset.univ.erase i).erase j)):y k=x k:=by
    have h1:k≠j:=(Finset.mem_erase.mp hk).1
    have h2:k≠i:=(Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp[y,h1,h2]
  have hyS:(∑k,y k)=π:=by
    rw[sum_two_split y hij,hyi,hyj]
    rw[sum_two_split x hij] at hs
    have hEq:(∑k∈((Finset.univ.erase i).erase j),y k)=(∑k∈((Finset.univ.erase i).erase j),x k):=Finset.sum_congr rfl hrest
    linarith
  have hysmall (k:Fin l):0≤y k∧y k≤π/2:=by
    by_cases h:k=i∨k=j
    · simp only [y,if_pos h]
      have hb:=angle_pair_le x hx hs hij
      exact ⟨by linarith [hx i,hx j],by linarith⟩
    · simp only [y,if_neg h]
      have hk:k≠i:=fun he=>h (Or.inl he)
      have hb:=angle_pair_le x hx hs hk
      exact ⟨hx k,by linarith⟩
  have hY:=angle_sum_cos_small (by omega) y hysmall hyS
  have hXY:(∑k,cos (x k))≤∑k,cos (y k):=by
    rw[sum_two_split (fun k=>cos (x k)) hij,sum_two_split (fun k=>cos (y k)) hij,hyi,hyj]
    have hEq:(∑k∈((Finset.univ.erase i).erase j),cos (y k))=(∑k∈((Finset.univ.erase i).erase j),cos (x k)):=
      Finset.sum_congr rfl fun k hk=>congrArg cos (hrest k hk)
    have hpair:=cosine_pair_average (hx i) (hx j) (angle_pair_le x hx hs hij)
    linarith
  refine ⟨hXY.trans hY.1,fun he=>?_⟩
  have hYe:(∑k,cos (y k))=(l:ℝ)*cos (π/l):=le_antisymm hY.1 (he ▸ hXY)
  have hval:=hY.2 hYe i
  rw[hyi] at hval
  have hlR:(4:ℝ)≤(l:ℝ):=by exact_mod_cast hl
  have hp:π/(l:ℝ)≤π/4:=div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hlR
  exfalso
  linarith[hx j]
end
end R533.Actual
