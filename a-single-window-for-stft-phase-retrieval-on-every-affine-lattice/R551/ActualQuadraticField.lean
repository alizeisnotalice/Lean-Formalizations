module
public import R551.ActualBoxPath
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
@[expose] public section
noncomputable section
namespace R551
open Set

def quadraticField (K : Subfield ℝ) (r : ℝ) (hrr : r^2∈K) (hr : r∉K) : Subfield ℝ where
  carrier := {x | ∃ a∈K, ∃ b∈K, x=a+b*r}
  zero_mem' := ⟨0,K.zero_mem,0,K.zero_mem,by ring⟩
  one_mem' := ⟨1,K.one_mem,0,K.zero_mem,by ring⟩
  add_mem' := by
    rintro x y ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
    exact ⟨a+c,K.add_mem ha hc,b+d,K.add_mem hb hd,by ring⟩
  neg_mem' := by
    rintro x ⟨a,ha,b,hb,rfl⟩
    exact ⟨-a,K.neg_mem ha,-b,K.neg_mem hb,by ring⟩
  mul_mem' := by
    rintro x y ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
    refine ⟨a*c+b*d*r^2,K.add_mem (K.mul_mem ha hc) (K.mul_mem (K.mul_mem hb hd) hrr),
      a*d+b*c,K.add_mem (K.mul_mem ha hd) (K.mul_mem hb hc),by ring⟩
  inv_mem' := by
    rintro x ⟨a,ha,b,hb,rfl⟩
    by_cases hx : a+b*r=0
    · exact ⟨0,K.zero_mem,0,K.zero_mem,by rw [hx,inv_zero]; ring⟩
    · let D := a^2-b^2*r^2
      have hD : D∈K := K.sub_mem (K.pow_mem ha _) (K.mul_mem (K.pow_mem hb _) hrr)
      have hD0 : D≠0 := by
        intro hz
        have hq : (a+b*r)*(a-b*r)=0 := by dsimp [D] at hz; nlinarith
        have hab : a-b*r=0 := (mul_eq_zero.mp hq).resolve_left hx
        by_cases hB : b=0
        · apply hx; simp [hB] at hab ⊢; exact hab
        · apply hr
          have he : a/b=r := (div_eq_iff hB).2 (by linarith)
          exact he ▸ K.div_mem ha hb
      refine ⟨a/D,K.div_mem ha hD,-b/D,K.div_mem (K.neg_mem hb) hD,?_⟩
      field_simp [hx,hD0]
      dsimp [D]
      ring

theorem quadraticField_le {K : Subfield ℝ} {r : ℝ} {hrr : r^2∈K} {hr : r∉K} :
    K≤quadraticField K r hrr hr := fun x hx=>⟨x,hx,0,K.zero_mem,by ring⟩

theorem quadraticField_root {K : Subfield ℝ} {r : ℝ} {hrr : r^2∈K} {hr : r∉K} :
    r∈quadraticField K r hrr hr := ⟨0,K.zero_mem,1,K.one_mem,by ring⟩

theorem quadraticField_square_split {K : Subfield ℝ} {r x : ℝ} {hrr : r^2∈K} {hr : r∉K}
    (hx : x∈quadraticField K r hrr hr) (hs : x^2∈K) :
    (x∈K) ∨ ∃ b∈K,x=b*r := by
  obtain ⟨a,ha,b,hb,rfl⟩ := hx
  have he : (2*a*b)*r=(a+b*r)^2-a^2-b^2*r^2 := by ring
  have hm : (2*a*b)*r∈K := he ▸ (K.sub_mem (K.sub_mem hs (K.pow_mem ha _)) (K.mul_mem (K.pow_mem hb _) hrr))
  have hc : 2*a*b∈K := K.mul_mem (K.mul_mem (natCast_mem K 2) ha) hb
  have hzero : 2*a*b=0 := by
    by_contra hne
    apply hr
    have hv := K.div_mem hm hc
    rwa [mul_div_cancel_left₀ r hne] at hv
  rcases mul_eq_zero.mp hzero with hab|hb0
  · have ha0 : a=0 := (mul_eq_zero.mp hab).resolve_left (by norm_num)
    exact Or.inr ⟨b,hb,by rw [ha0,zero_add]⟩
  · exact Or.inl (by simpa [hb0] using ha)

end R551
