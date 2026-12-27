module

public import R163.ActualTuckerParity
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.FieldTheory.AlgebraicClosure

/-! ## R163.ActualTuckerBarycenter -/

@[expose] public section

/-! Metric realization of the exact combinatorial subdivisions.
Every vertex is an actual barycenter of a nested nonempty face; pairwise
distance shrinks by the standard dimension/(dimension+1) factor. -/
namespace R163.Actual.Tucker
open scoped BigOperators
open Set

noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def bary (s:List E) : E := (s.length:ℝ)⁻¹ • s.sum

@[simp] theorem bary_singleton (v:E) : bary [v]=v := by simp [bary]

theorem bary_neg (s:List E) : bary (s.map Neg.neg)=-(bary s) := by
  have hs : (s.map Neg.neg).sum= -s.sum := by
    induction s with
    | nil => simp
    | cons a s ih => simp [ih,add_comm]
  simp [bary,hs,smul_neg]

theorem bary_weights (s:List E) (hs:0<s.length) :
    ∑ _i : Fin s.length, (s.length:ℝ)⁻¹=1 := by simp [show (s.length:ℝ)≠0 by exact_mod_cast hs.ne']

theorem bary_eq_finset (s:List E) :
    bary s=∑ i:Fin s.length,(s.length:ℝ)⁻¹ • s.get i := by
  rw [bary,←Finset.smul_sum,←List.sum_ofFn,List.ofFn_get]

theorem bary_mem_convex {S:Set E} (hS:Convex ℝ S) {s:List E} (hs:0<s.length)
    (hm:∀ x∈s,x∈S) : bary s∈S := by
  rw [bary_eq_finset]
  apply hS.sum_mem
  · intro i hi; positivity
  · exact bary_weights s hs
  · intro i hi; exact hm _ (s.get_mem i)

theorem norm_bary_sub_le {s:List E} (hs:0<s.length) (y:E) (D:ℝ)
    (h:∀ x∈s,‖x-y‖≤D) : ‖bary s-y‖≤D := by
  have he : bary s-y=∑ i : Fin s.length,(s.length:ℝ)⁻¹ • (s.get i-y) := by
    simp only [smul_sub,Finset.sum_sub_distrib,←bary_eq_finset]
    rw [←Finset.sum_smul,bary_weights s hs,one_smul]
  rw [he]
  apply (norm_sum_le _ _).trans
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0≤(s.length:ℝ)⁻¹ by positivity)]
  calc
    _≤∑ _i:Fin s.length,(s.length:ℝ)⁻¹*D := Finset.sum_le_sum (fun i hi=>mul_le_mul_of_nonneg_left (h _ (s.get_mem i)) (by positivity))
    _=D := by rw [←Finset.sum_mul,bary_weights s hs,one_mul]

theorem norm_bary_pair_le {s t:List E} (hs:0<s.length) (ht:0<t.length) (D:ℝ)
    (h:∀ x∈s,∀ y∈t,‖x-y‖≤D) : ‖bary s-bary t‖≤D := by
  apply norm_bary_sub_le hs _ _ 
  intro x hx
  rw [norm_sub_rev]
  apply norm_bary_sub_le ht
  intro y hy
  rw [norm_sub_rev]
  exact h x hx y hy

theorem exists_perm_append_of_sublist {V:Type*} {s t:List V} (h:s.Sublist t) :
    ∃ u,t.Perm (s++u) := by
  induction h with
  | slnil => exact ⟨[],List.Perm.nil⟩
  | cons a h ih =>
    obtain ⟨u,hu⟩:=ih
    exact ⟨a::u,(hu.cons a).trans List.perm_middle.symm⟩
  | cons_cons a h ih =>
    obtain ⟨u,hu⟩:=ih
    exact ⟨u,hu.cons a⟩

theorem bary_perm {s t:List E} (h:s.Perm t) : bary s=bary t := by
  unfold bary
  rw [h.length_eq,h.sum_eq]

theorem bary_append_coeff {s t:List E} (hs:0<s.length) (ht:0<t.length) :
    bary (s++t)-bary s=((t.length:ℝ)/((s.length:ℝ)+(t.length:ℝ))) • (bary t-bary s) := by
  have hS : (s.length:ℝ)≠0 := by exact_mod_cast hs.ne'
  have hT : (t.length:ℝ)≠0 := by exact_mod_cast ht.ne'
  have hST : (s.length:ℝ)+(t.length:ℝ)≠0 := by positivity
  simp only [bary,List.length_append,Nat.cast_add,List.sum_append,smul_add,smul_sub,smul_smul,div_eq_mul_inv]
  have h1 : (((s.length:ℝ)+(t.length:ℝ))⁻¹ - (s.length:ℝ)⁻¹)=
      -((t.length:ℝ)*((s.length:ℝ)+(t.length:ℝ))⁻¹*(s.length:ℝ)⁻¹) := by
    field_simp <;> ring
  have h2 : (t.length:ℝ)*((s.length:ℝ)+(t.length:ℝ))⁻¹*(t.length:ℝ)⁻¹=
      ((s.length:ℝ)+(t.length:ℝ))⁻¹ := by field_simp <;> ring
  rw [h2,add_sub_right_comm,←sub_smul,h1,neg_smul]
  abel

theorem bary_nested_contraction {s t:List E} (h:s.Sublist t) (hs:0<s.length)
    (d:ℕ) (hd:t.length≤d) (D:ℝ) (hD:0≤D)
    (hdiam:∀ x∈t,∀ y∈t,‖x-y‖≤D) :
    ‖bary t-bary s‖≤((d:ℝ)-1)/(d:ℝ)*D := by
  obtain ⟨u,hu⟩:=exists_perm_append_of_sublist h
  have hlen:=hu.length_eq
  rw [List.length_append] at hlen
  have hd1:1≤d := by omega
  have hh:1≤(d:ℝ):=by exact_mod_cast hd1
  have hq:0≤((d:ℝ)-1)/(d:ℝ) := div_nonneg (sub_nonneg.mpr hh) (by positivity)
  by_cases hz:u=[]
  · subst u
    simp only [List.append_nil] at hu
    rw [bary_perm hu,sub_self,norm_zero]
    exact mul_nonneg hq hD
  · have hU:0<u.length:=List.length_pos_iff_ne_nil.mpr hz
    have hD2 : ‖bary u-bary s‖≤D := by
      apply norm_bary_pair_le hU hs
      intro x hx y hy
      exact hdiam x (hu.mem_iff.mpr (List.mem_append_right _ hx)) y (h.mem hy)
    rw [bary_perm hu,bary_append_coeff hs hU,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply (mul_le_mul_of_nonneg_left hD2 (by positivity : 0≤(u.length:ℝ)/((s.length:ℝ)+(u.length:ℝ)))).trans
    apply mul_le_mul_of_nonneg_right _ hD
    have hn:0<(s.length:ℝ)+(u.length:ℝ) := by positivity
    have hdp:0<(d:ℝ):=by exact_mod_cast hd1
    have hsum : (s.length:ℝ)+(u.length:ℝ)≤(d:ℝ) := by exact_mod_cast (hlen ▸ hd)
    have hs1:1≤(s.length:ℝ) := by exact_mod_cast hs
    apply (div_le_div_iff₀ hn hdp).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (le_of_lt hdp)]

theorem subdivision_flags {s t:List E} (ht:t∈subdivide bary s) :
    ∃ flags:List (List E), t=flags.map bary ∧
      (∀ u∈flags,0<u.length ∧ u.Sublist s) ∧
      flags.Pairwise (fun u v=>v.Sublist u) := by
  induction hn:s.length using Nat.strong_induction_on generalizing s t with
  | ind n ih =>
    cases s with
    | nil => simp at ht; exact ⟨[],ht,by simp,by simp⟩
    | cons v s =>
      rw [subdivide_cons,cone,List.mem_map] at ht
      obtain ⟨w,hw,rfl⟩:=ht
      obtain ⟨u,hu,hwu⟩:=List.mem_flatMap.mp hw
      have hlen:=face_length hu
      have hlt:u.length<n := by omega
      obtain ⟨flags,hf,hsub,hpair⟩:=ih u.length hlt hwu rfl
      have hu':u.Sublist (v::s):=face_sublist hu
      refine ⟨(v::s)::flags,by simp [hf],?_,List.Pairwise.cons ?_ hpair⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact ⟨by simp,List.Sublist.refl _⟩
        · exact ⟨(hsub a ha).1,(hsub a ha).2.trans hu'⟩
      · intro a ha
        exact (hsub a ha).2.trans hu'

theorem subdivide_convex {S:Set E} (hS:Convex ℝ S) {s t:List E}
    (hs:∀ x∈s,x∈S) (ht:t∈subdivide bary s) : ∀ x∈t,x∈S := by
  obtain ⟨flags,rfl,hsub,hpair⟩:=subdivision_flags ht
  intro x hx
  obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hx
  apply bary_mem_convex hS (hsub u hu).1
  intro y hy
  exact hs y ((hsub u hu).2.mem hy)

theorem nested_pair_total {V:Type*} {l:List (List V)} (h:l.Pairwise (fun u v=>v.Sublist u))
    {u v:List V} (hu:u∈l) (hv:v∈l) : u.Sublist v ∨ v.Sublist u := by
  induction l generalizing u v with
  | nil => simp at hu
  | cons w l ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp hu with hu0|huL
    · subst u
      rcases List.mem_cons.mp hv with hv0|hvL
      · subst v; exact Or.inl (List.Sublist.refl _)
      · exact Or.inr (h.1 v hvL)
    · rcases List.mem_cons.mp hv with hv0|hvL
      · subst v; exact Or.inl (h.1 u huL)
      · exact ih h.2 huL hvL

theorem subdivide_diameter {s t:List E} (d:ℕ) (hd:s.length≤d)
    (D:ℝ) (hD:0≤D) (hs:∀ x∈s,∀ y∈s,‖x-y‖≤D) (ht:t∈subdivide bary s) :
    ∀ x∈t,∀ y∈t,‖x-y‖≤((d:ℝ)-1)/(d:ℝ)*D := by
  obtain ⟨flags,rfl,hsub,hpair⟩:=subdivision_flags ht
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hx
  obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hy
  have htodo : ∀ a∈flags,∀ b∈flags,b.Sublist a→
      ‖bary a-bary b‖≤((d:ℝ)-1)/(d:ℝ)*D := by
    intro a ha b hb hba
    apply bary_nested_contraction hba (hsub b hb).1 d ((hsub a ha).2.length_le.trans hd) D hD
    exact fun x hx y hy=>hs x ((hsub a ha).2.mem hx) y ((hsub a ha).2.mem hy)
  have htot:=nested_pair_total hpair hu hv
  rcases htot with h|h
  · rw [norm_sub_rev]; exact htodo v hv u hu h
  · exact htodo u hu v hv h

end
end R163.Actual.Tucker

end

/-! ## R163.ActualTuckerSphere -/

@[expose] public section

/-! Real l¹ sphere and actual flat octahedral hemisphere subdivisions.
All refined points stay on the sphere, and every simplex has vanishing
mesh as the number of refinements tends to infinity. -/
namespace R163.Actual.Tucker
open Set
open scoped BigOperators
noncomputable section

abbrev Space (d:ℕ) := Fin d→ℝ

def L1Sphere (d:ℕ) : Set (Space d) := {x|∑ i,|x i|=1}

def axisPoint (d j:ℕ) : Space d := fun i=>if i.val=j then 1 else 0

def Signed (d:ℕ) (σ:Space d) : Prop := ∀ i,σ i=1 ∨ σ i= -1

def FaceRegion {d:ℕ} (σ:Space d) : Set (Space d) :=
  {x|(∀ i,0≤σ i*x i) ∧ ∑ i,σ i*x i=1}

theorem faceRegion_convex {d:ℕ} (σ:Space d) : Convex ℝ (FaceRegion σ) := by
  intro x hx y hy a b ha hb hab
  change (∀ i,0≤σ i*x i) ∧ ∑ i,σ i*x i=1 at hx
  change (∀ i,0≤σ i*y i) ∧ ∑ i,σ i*y i=1 at hy
  change (∀ i,0≤σ i*(a*x i+b*y i)) ∧ ∑ i,σ i*(a*x i+b*y i)=1
  constructor
  · intro i
    nlinarith [mul_nonneg ha (hx.1 i),mul_nonneg hb (hy.1 i)]
  · have he : ∑ i,σ i*(a*x i+b*y i)=a*(∑ i,σ i*x i)+b*(∑ i,σ i*y i) := by
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi; ring
    rw [he,hx.2,hy.2,mul_one,mul_one,hab]

theorem signed_face_abs {d:ℕ} {σ x:Space d} (hs:Signed d σ) (hx:x∈FaceRegion σ) :
    ∀ i,|x i|=σ i*x i := by
  intro i
  have h:=hx.1 i
  rcases hs i with h1|h1
  · rw [h1,one_mul] at h ⊢
    exact abs_of_nonneg h
  · rw [h1,neg_one_mul] at h ⊢
    exact abs_of_nonpos (by linarith)

theorem face_region_sphere {d:ℕ} {σ:Space d} (hs:Signed d σ) :
    FaceRegion σ⊆L1Sphere d := by
  intro x hx
  exact (Finset.sum_congr rfl (fun i _=>signed_face_abs hs hx i)).trans hx.2

theorem faceRegion_neg {d:ℕ} {σ x:Space d} (hx:x∈FaceRegion σ) : -x∈FaceRegion (-σ) := by
  change (∀ i,0≤ -σ i * -x i) ∧ ∑ i,(-σ i)*(-x i)=1
  change (∀ i,0≤σ i*x i) ∧ ∑ i,σ i*x i=1 at hx
  simpa only [neg_mul_neg] using hx

theorem signed_neg {d:ℕ} {σ:Space d} (hs:Signed d σ) : Signed d (-σ) := by
  intro i
  rcases hs i with h|h <;> simp [Pi.neg_apply,h]

def modifySign {d:ℕ} (σ:Space d) (j:ℕ) : Space d := fun i=>if i.val=j then 1 else σ i

theorem signed_modify {d:ℕ} {σ:Space d} (hs:Signed d σ) (j:ℕ) :
    Signed d (modifySign σ j) := by
  intro i
  by_cases h:i.val=j <;> simp [modifySign,h,hs i]

theorem faceRegion_modify {d:ℕ} {σ x:Space d} (hx:x∈FaceRegion σ) (j:ℕ)
    (h:∀ i:Fin d,i.val=j→x i=0) : x∈FaceRegion (modifySign σ j) := by
  have he : ∀ i,(modifySign σ j i)*x i=σ i*x i := by
    intro i
    by_cases hi:i.val=j
    · simp [h i hi]
    · simp [modifySign,hi]
  exact ⟨fun i=>he i ▸ hx.1 i,(Finset.sum_congr rfl (fun i _=>he i)).trans hx.2⟩

theorem axis_face {d j:ℕ} (hj:j<d) (σ:Space d) :
    axisPoint d j∈FaceRegion (modifySign σ j) := by
  change (∀ i,0 ≤ modifySign σ j i*axisPoint d j i) ∧ ∑ i,modifySign σ j i*axisPoint d j i=1
  constructor
  · intro i; by_cases hi:i.val=j <;> simp [modifySign,axisPoint,hi]
  · rw [Finset.sum_eq_single (⟨j,hj⟩:Fin d)]
    · simp [modifySign,axisPoint]
    · intro i hi hne
      have hh : i.val≠j := fun hh=>hne (Fin.ext hh)
      simp [modifySign,axisPoint,hh]
    · simp

theorem hemisphere_coord_support {d:ℕ} (k:ℕ) {s:List (Space d)}
    (hs:s∈hemisphere Neg.neg (axisPoint d) k) :
    ∀ x∈s,∀ i:Fin d,k < i.val→x i=0 := by
  induction k generalizing s with
  | zero =>
    simp [hemisphere] at hs
    subst s
    intro x hx i hi
    simp only [List.mem_singleton] at hx
    subst x
    simp [axisPoint,show i.val≠0 by omega]
  | succ k ih =>
    rw [hemisphere,cone,List.mem_map] at hs
    obtain ⟨t,ht,rfl⟩:=hs
    intro x hx i hi
    rcases List.mem_cons.mp hx with rfl|hx
    · simp [axisPoint,show i.val≠k+1 by omega]
    · rcases List.mem_append.mp ht with ht|ht
      · exact ih ht x hx i (by omega)
      · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
        obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
        simp [ih hu y hy i (by omega)]

theorem initial_hemisphere_face {d k:ℕ} (hk:k<d) {s:List (Space d)}
    (hs:s∈hemisphere Neg.neg (axisPoint d) k) :
    ∃ σ:Space d,Signed d σ ∧ ∀ x∈s,x∈FaceRegion σ := by
  induction k generalizing s with
  | zero =>
    simp [hemisphere] at hs
    subst s
    refine ⟨modifySign (fun _=>1) 0,signed_modify (fun _=>Or.inl rfl) _,?_⟩
    intro x hx
    simp only [List.mem_singleton] at hx
    subst x
    exact axis_face hk _
  | succ k ih =>
    rw [hemisphere,cone,List.mem_map] at hs
    obtain ⟨t,ht,rfl⟩:=hs
    rcases List.mem_append.mp ht with ht|ht
    · obtain ⟨σ,hσ,hface⟩:=ih (by omega) ht
      refine ⟨modifySign σ (k+1),signed_modify hσ _,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact axis_face hk _
      · exact faceRegion_modify (hface x hx) _ (fun i hi=>hemisphere_coord_support k ht x hx i (by omega))
    · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp ht
      obtain ⟨σ,hσ,hface⟩:=ih (by omega) hu
      refine ⟨modifySign (-σ) (k+1),signed_modify (signed_neg hσ) _,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact axis_face hk _
      · obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
        apply faceRegion_modify (faceRegion_neg (hface y hy))
        intro i hi
        simp [hemisphere_coord_support k hu y hy i (by omega)]

theorem sphere_norm_le_one {d:ℕ} {x:Space d} (hx:x∈L1Sphere d) : ‖x‖≤1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr
  intro i
  rw [Real.norm_eq_abs,←show (∑ j,|x j|)=1 from hx]
  exact Finset.single_le_sum (fun j hj=>abs_nonneg (x j)) (Finset.mem_univ i)

theorem sphere_ne_zero {d:ℕ} {x:Space d} (hx:x∈L1Sphere d) : x≠0 := by
  rintro rfl
  simp [L1Sphere] at hx

theorem sphere_neg_mem {d:ℕ} {x:Space d} (hx:x∈L1Sphere d) : -x∈L1Sphere d := by
  change (∑ i,|(-x i)|)=1
  change (∑ i,|x i|)=1 at hx
  simpa only [abs_neg] using hx

theorem sphere_closed (d:ℕ) : IsClosed (L1Sphere d) := by
  exact isClosed_eq (continuous_finsetSum _ (fun i _=>(continuous_apply i).abs)) continuous_const

theorem sphere_compact (d:ℕ) : IsCompact (L1Sphere d) := by
  apply (Metric.isCompact_iff_isClosed_bounded).mpr
  refine ⟨sphere_closed d,(Metric.isBounded_closedBall (x:=(0:Space d)) (r:=1)).subset ?_⟩
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact sphere_norm_le_one hx

theorem sphere_nonempty {d:ℕ} (hd:0<d) : (L1Sphere d).Nonempty := by
  refine ⟨axisPoint d 0,face_region_sphere (signed_modify (fun _=>Or.inl rfl) _) (axis_face hd (fun _=>1))⟩

theorem refined_sphere_face {d k:ℕ} (hk:k<d) (N:ℕ) {s:List (Space d)}
    (hs:s∈iterRefine bary N (hemisphere Neg.neg (axisPoint d) k)) :
    ∃ σ:Space d,Signed d σ ∧ ∀ x∈s,x∈FaceRegion σ := by
  induction N generalizing s with
  | zero => exact initial_hemisphere_face hk hs
  | succ N ih =>
    obtain ⟨t,ht,hst⟩:=List.mem_flatMap.mp hs
    obtain ⟨σ,hσ,hface⟩:=ih ht
    exact ⟨σ,hσ,subdivide_convex (faceRegion_convex σ) hface hst⟩

theorem refined_hemisphere_sphere {d k:ℕ} (hk:k<d) (N:ℕ) {s:List (Space d)}
    (hs:s∈iterRefine bary N (hemisphere Neg.neg (axisPoint d) k)) :
    ∀ x∈s,x∈L1Sphere d := by
  obtain ⟨σ,hσ,hface⟩:=refined_sphere_face hk N hs
  exact fun x hx=>face_region_sphere hσ (hface x hx)

theorem refined_hemisphere_mesh {d k:ℕ} (hk:k<d) (N:ℕ) {s:List (Space d)}
    (hs:s∈iterRefine bary N (hemisphere Neg.neg (axisPoint d) k)) :
    ∀ x∈s,∀ y∈s,‖x-y‖≤2*(((d:ℝ)-1)/(d:ℝ))^N := by
  have hpos:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hd1:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
  have hq:0≤((d:ℝ)-1)/(d:ℝ):=div_nonneg (sub_nonneg.mpr hd1) hpos.le
  induction N generalizing s with
  | zero =>
    intro x hx y hy
    simp only [pow_zero,mul_one]
    have hS:=refined_hemisphere_sphere hk 0 hs
    exact (norm_sub_le x y).trans (by linarith [sphere_norm_le_one (hS x hx),sphere_norm_le_one (hS y hy)])
  | succ N ih =>
    obtain ⟨t,ht,hst⟩:=List.mem_flatMap.mp hs
    have hlen:=iterRefine_length bary N (k+1) (hemisphere Neg.neg (axisPoint d) k)
      (fun u hu=>hemisphere_length Neg.neg (axisPoint d) hu) t ht
    have H:=subdivide_diameter d (by omega : t.length≤d) (2*(((d:ℝ)-1)/(d:ℝ))^N)
      (by positivity) (ih ht) hst
    intro x hx y hy
    apply (H x hx y hy).trans_eq
    rw [pow_succ]
    ring

end
end R163.Actual.Tucker

end

/-! ## R163.ActualBorsukUlam -/

@[expose] public section

/-! Actual finite-dimensional Borsuk--Ulam odd-zero theorem, independently
from a proved mod-two barycentric-subdivision obstruction. The proof uses
only compactness, uniform continuity, and the geometric mesh bound. -/
namespace R163.Actual.Tucker
open Set
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

def goodIndices {d m:ℕ} (F:Space d→Space m) (δ:ℝ) (x:Space d) : Finset (Fin m) :=
  Finset.univ.filter (fun i=>δ ≤ |F x i|)

def chosenIndex {d m:ℕ} (F:Space d→Space m) (δ:ℝ) (hm:0 < m) (x:Space d) : Fin m :=
  if h:(goodIndices F δ x).Nonempty then (goodIndices F δ x).min' h else ⟨0,hm⟩

def actualLabel {d m:ℕ} (F:Space d→Space m) (δ:ℝ) (hm:0 < m) (x:Space d) : Label m :=
  (chosenIndex F δ hm x,decide (0 ≤ F x (chosenIndex F δ hm x)))

theorem goodIndices_nonempty {d m:ℕ} (F:Space d→Space m) (δ:ℝ) (hm:0 < m)
    (x:Space d) (hδ:δ ≤ ‖F x‖) : (goodIndices F δ x).Nonempty := by
  have hn : (Finset.univ:Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,Finset.mem_univ _⟩
  obtain ⟨i,hi,hmax⟩:=Finset.exists_max_image Finset.univ (fun i:Fin m=>|F x i|) hn
  have he : ‖F x‖ ≤ |F x i| := by
    apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    intro j
    rw [Real.norm_eq_abs]
    exact hmax j (Finset.mem_univ _)
  exact ⟨i,Finset.mem_filter.mpr ⟨hi,hδ.trans he⟩⟩

theorem chosenIndex_good {d m:ℕ} (F:Space d→Space m) (δ:ℝ) (hm:0 < m)
    (x:Space d) (hx:δ ≤ ‖F x‖) : δ ≤ |F x (chosenIndex F δ hm x)| := by
  have he:=goodIndices_nonempty F δ hm x hx
  unfold chosenIndex
  rw [dif_pos he]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ he)).2

theorem goodIndices_neg {d m:ℕ} (F:Space d→Space m) (hF:∀ x,F (-x)= -(F x))
    (δ:ℝ) (x:Space d) : goodIndices F δ (-x)=goodIndices F δ x := by
  unfold goodIndices
  simp only [hF,Pi.neg_apply,abs_neg]

theorem chosenIndex_neg {d m:ℕ} (F:Space d→Space m) (hF:∀ x,F (-x)= -(F x))
    (δ:ℝ) (hm:0 < m) (x:Space d) : chosenIndex F δ hm (-x)=chosenIndex F δ hm x := by
  unfold chosenIndex
  rw [goodIndices_neg F hF]

theorem actualLabel_flip {d m:ℕ} (F:Space d→Space m) (hF:∀ x,F (-x)= -(F x))
    (δ:ℝ) (hδ:0 < δ) (hm:0 < m) (x:Space d) (hx:δ ≤ ‖F x‖) :
    actualLabel F δ hm (-x)=flipLabel (actualLabel F δ hm x) := by
  unfold actualLabel flipLabel
  rw [chosenIndex_neg F hF,hF]
  simp only [Pi.neg_apply]
  let a:=F x (chosenIndex F δ hm x)
  have ha:δ ≤ |a|:=chosenIndex_good F δ hm x hx
  change (chosenIndex F δ hm x,decide (0≤ -a))=(chosenIndex F δ hm x,!(decide (0≤a)))
  by_cases hp:0≤a
  · have hpos:0<a:=lt_of_lt_of_le hδ (abs_of_nonneg hp ▸ ha)
    simp [hp,not_le.mpr (neg_neg_of_pos hpos)]
  · have hn:a<0:=lt_of_not_ge hp
    simp [hp,neg_nonneg.mpr hn.le]

theorem label_pair_compatible {d m:ℕ} (F:Space d→Space m) (δ:ℝ) (hδ:0 < δ) (hm:0 < m)
    (x y:Space d) (hx:δ ≤ ‖F x‖) (hy:δ ≤ ‖F y‖) (hclose:‖F x-F y‖<δ)
    (hr:(actualLabel F δ hm x).1=(actualLabel F δ hm y).1) :
    actualLabel F δ hm x=actualLabel F δ hm y := by
  let i:=chosenIndex F δ hm x
  have hir:i=chosenIndex F δ hm y:=hr
  have hxa:δ ≤ |F x i|:=chosenIndex_good F δ hm x hx
  have hya:δ ≤ |F y i|:=hir.symm ▸ chosenIndex_good F δ hm y hy
  have hd:|F x i-F y i|<δ:=by
    exact (norm_le_pi_norm (F x-F y) i).trans_lt hclose
  unfold actualLabel
  change (i,decide (0 ≤ F x i))=(chosenIndex F δ hm y,decide (0 ≤ F y (chosenIndex F δ hm y)))
  rw [←hir]
  by_cases hxp:0 ≤ F x i <;> by_cases hyp:0 ≤ F y i
  · simp [hxp,hyp]
  · rw [abs_of_nonneg hxp] at hxa
    rw [abs_of_neg (lt_of_not_ge hyp)] at hya
    have hlt : 0<F x i-F y i := by linarith
    rw [abs_of_pos hlt] at hd
    exfalso; linarith
  · rw [abs_of_neg (lt_of_not_ge hxp)] at hxa
    rw [abs_of_nonneg hyp] at hya
    have hlt:F x i-F y i < 0 := by linarith
    rw [abs_of_neg hlt] at hd
    exfalso; linarith
  · simp [hxp,hyp]

theorem actual_odd_zero_fin {d m:ℕ} (hd:m < d) (F:Space d→Space m)
    (hF:Continuous F) (hodd:∀ x,F (-x)= -(F x)) :
    ∃ x≠0,F x=0 := by
  by_cases hm:m=0
  · subst m
    have hn:0 < d:=hd
    obtain ⟨x,hx⟩:=sphere_nonempty hn
    exact ⟨x,sphere_ne_zero hx,funext (fun i=>Fin.elim0 i)⟩
  · have hm':0 < m:=Nat.pos_of_ne_zero hm
    by_contra h
    push_neg at h
    have hd':0 < d:=by omega
    obtain ⟨x₀,hx₀,hmin⟩:=(sphere_compact d).exists_isMinOn (sphere_nonempty hd') hF.norm.continuousOn
    let δ:=‖F x₀‖
    have hδ : 0 < δ := norm_pos_iff.mpr (h x₀ (sphere_ne_zero hx₀))
    have hlow : ∀ x∈L1Sphere d,δ ≤ ‖F x‖ := fun x hx=>hmin hx
    have hu:UniformContinuousOn F (L1Sphere d):=(sphere_compact d).uniformContinuousOn_of_continuous hF.continuousOn
    obtain ⟨η,hη,hclose⟩:=Metric.uniformContinuousOn_iff.mp hu δ hδ
    have hdpos:0<(d:ℝ):=by exact_mod_cast hd'
    have hq : ((d:ℝ)-1)/(d:ℝ)<1 := (div_lt_iff₀ hdpos).mpr (by ring_nf; norm_num)
    obtain ⟨N,hN⟩:=exists_pow_lt_of_lt_one (show 0<η/2 by positivity) hq
    let lab:=actualLabel F δ hm'
    apply no_antipodal_rank_label Neg.neg neg_neg (axisPoint d) bary bary_neg (bary_singleton _) N lab
    · intro k hk s hs x hx
      have hxS:=refined_hemisphere_sphere (show k < d by omega) N hs x hx
      exact actualLabel_flip F hodd δ hδ hm' x (hlow x hxS)
    · intro k hk s hs
      intro a ha b hb hr
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp ha
      obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hb
      have hS:=refined_hemisphere_sphere (show k < d by omega) N hs
      have hxy:‖x-y‖<η:=(refined_hemisphere_mesh (show k < d by omega) N hs x hx y hy).trans_lt (by linarith)
      have hfclose:=hclose x (hS x hx) y (hS y hy) (by simpa only [dist_eq_norm] using hxy)
      exact label_pair_compatible F δ hδ hm' x y (hlow x (hS x hx)) (hlow y (hS y hy))
        (by simpa only [dist_eq_norm] using hfclose) hr

end
end R163.Actual.Tucker

namespace R163.Actual
noncomputable section

/-- Genuine finite continuous odd zero; former topological premise of
R163 is now a theorem, with no new mathematical or logical assumptions. -/
theorem finiteOddZero_proved : FiniteOddZero := by
  intro α β hα hβ hcard F hF hodd
  let eα:=Fintype.equivFin α
  let eβ:=Fintype.equivFin β
  let emb:Tucker.Space (Fintype.card α)→(α→ℝ):=fun x a=>x (eα a)
  let proj:(β→ℝ)→Tucker.Space (Fintype.card β):=fun y i=>y (eβ.symm i)
  let G:=fun x=>proj (F (emb x))
  have hGc:Continuous G := (continuous_pi (fun i=>continuous_apply (eβ.symm i))).comp
    (hF.comp (continuous_pi (fun a=>continuous_apply (eα a))))
  have hGodd : ∀ x,G (-x)= -(G x) := by
    intro x
    change proj (F (-(emb x)))= -(proj (F (emb x)))
    rw [hodd]
    rfl
  obtain ⟨x,hx,hG⟩:=Tucker.actual_odd_zero_fin hcard G hGc hGodd
  refine ⟨emb x,?_,?_⟩
  · intro h0
    apply hx
    funext i
    have h:=congrFun h0 (eα.symm i)
    simpa [emb] using h
  · funext b
    have h:=congrFun hG (eβ b)
    simpa [G,proj] using h

end
end R163.Actual

end

/-! ## R163.ActualRealDimension -/

@[expose] public section

/-! Actual real-versus-complex projection dimension comparison via
transcendence degree of genuine coordinate rings and polynomial identity
on real open sets. This is the comparison part of the Barone–Basu bridge,
not the quantitative component count itself. -/
namespace R163.Actual
open Set MvPolynomial Ideal Algebra
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 250000

theorem actual_irred_trdeg {n d : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsIrreducibleAlgebraic V) (hd : complexDimension V=(d:WithBot ℕ∞)) :
    Algebra.trdeg ℂ (CoordRing n⧸MvPolynomial.vanishingIdeal ℂ V)=(d:Cardinal) := by
  obtain ⟨g,M,hgi,hgint,hM⟩ := actual_exact_linear_normalization hV hd
  let I := MvPolynomial.vanishingIdeal ℂ V
  let A := CoordRing n⧸I
  letI : I.IsPrime := hV.2
  letI : IsDomain A := Ideal.Quotient.isDomain I
  let f := g.toRingHom
  letI : Algebra (CoordRing d) A := f.toAlgebra
  letI : IsScalarTower ℂ (CoordRing d) A := IsScalarTower.of_algebraMap_eq' (by
    ext c
    exact (g.commutes c).symm)
  letI : FaithfulSMul (CoordRing d) A :=
    (faithfulSMul_iff_algebraMap_injective (CoordRing d) A).2 hgi
  letI : Algebra.IsIntegral (CoordRing d) A := ⟨hgint⟩
  have H := trdeg_add_eq ℂ (CoordRing d) (A:=A)
  rw [trdeg_eq_zero (R:=CoordRing d) (A:=A),add_zero,MvPolynomial.trdeg_of_isDomain] at H
  simpa [A,Cardinal.mk_fin] using H.symm

/-- A genuine complex linear image into a higher-dimensional space lies
in the zero set of a nonzero polynomial. -/
theorem actual_irred_image_polynomial {n d s : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsIrreducibleAlgebraic V) (hd : complexDimension V=(d:WithBot ℕ∞))
    (hds : d<s) (π : ComplexCoords n→ₗ[ℂ]ComplexCoords s) :
    ∃ p : CoordRing s,p≠0 ∧ ∀ x∈V,MvPolynomial.eval (π x) p=0 := by
  let I := MvPolynomial.vanishingIdeal ℂ V
  let A := CoordRing n⧸I
  let u := fun i : Fin s=>Ideal.Quotient.mk I (linearComponentPoly π i)
  let f : CoordRing s→ₐ[ℂ]A := MvPolynomial.aeval u
  have hfi : ¬Function.Injective f := by
    intro h
    have hu : AlgebraicIndependent ℂ u := algebraicIndependent_iff_injective_aeval.mpr h
    have H := hu.cardinalMk_le_trdeg
    rw [Cardinal.mk_fin,show Algebra.trdeg ℂ A=(d:Cardinal) from actual_irred_trdeg hV hd] at H
    have H' : s≤d := by exact_mod_cast H
    omega
  obtain ⟨p,hp,hzero⟩ : ∃ p : CoordRing s,p≠0 ∧ f p=0 := by
    by_contra h
    apply hfi
    apply (RingHom.injective_iff_ker_eq_bot f.toRingHom).2
    apply le_antisymm _ bot_le
    intro p hp
    by_contra hn
    exact h ⟨p,hn,hp⟩
  have he : f=(Ideal.Quotient.mkₐ ℂ I).comp (MvPolynomial.aeval (linearComponentPoly π)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X]
    rw [MvPolynomial.aeval_X]
    rfl
  refine ⟨p,hp,fun x hx=>?_⟩
  rw [he] at hzero
  have hpI : complexLinearPullback π p∈I := Ideal.Quotient.eq_zero_iff_mem.mp hzero
  rw [←complexLinearPullback_eval]
  exact hpI x hx

theorem actual_image_polynomial_of_dim_lt {n s : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsAlgebraic V) (hd : complexDimension V<(s:WithBot ℕ∞))
    (π : ComplexCoords n→ₗ[ℂ]ComplexCoords s) :
    ∃ p : CoordRing s,p≠0 ∧ ∀ x∈V,MvPolynomial.eval (π x) p=0 := by
  classical
  obtain ⟨m,P,d,hcov,hP⟩ := actual_finite_irred_cover hV
  have hds (i : Fin m) : d i<s := by
    have H := (hP i).2.2.trans_lt hd
    rw [(hP i).2.1] at H
    exact_mod_cast H
  choose p hp hval using fun i=>actual_irred_image_polynomial (hP i).1 (hP i).2.1 (hds i) π
  refine ⟨∏ i,p i,Finset.prod_ne_zero_iff.mpr (fun i _=>hp i),fun x hx=>?_⟩
  rw [hcov] at hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hval i x hi)

/-- A true complex polynomial vanishing on a nonempty real open set is
zero: restrict it to each affine complex line from a point of that open
set; infinitely many real line parameters are roots. -/
theorem complexPoly_zero_of_real_open {n : ℕ} (p : CoordRing n) (U : Set (RealCoords n))
    (hU : IsOpen U) (hne : U.Nonempty) (hp : ∀ x∈U,MvPolynomial.eval (realEmbed x) p=0) :
    p=0 := by
  obtain ⟨a,ha⟩ := hne
  apply complexPoly_eq_zero_of_real_eval
  intro y
  let f := fun t : ℝ=>a+t•(y-a)
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hpre := hf.isOpen_preimage U hU
  have h0 : (0:ℝ)∈f ⁻¹' U := by simpa [f] using ha
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hpre 0 h0
  let q := linePoly (realEmbed a) (realEmbed (y-a)) p
  have hroots : {t : ℂ | q.IsRoot t}.Infinite := by
    apply ((Set.Ioo_infinite (show -ε<ε by linarith)).image Complex.ofReal_injective.injOn).mono
    rintro t ⟨r,hr,rfl⟩
    have hfr : f r∈U := hball (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]; exact hr)
    change q.eval (r:ℂ)=0
    rw [linePoly_eval,←show realEmbed (f r)=realEmbed a+(r:ℂ)•realEmbed (y-a) from by
      ext i; simp [f,realEmbed,Pi.add_apply,Pi.smul_apply,smul_eq_mul]]
    exact hp _ hfr
  have hq := q.eq_zero_of_infinite_isRoot hroots
  have H := congrArg (Polynomial.eval (1:ℂ)) hq
  rw [linePoly_eval,Polynomial.eval_zero] at H
  have he : realEmbed a+(1:ℂ)•realEmbed (y-a)=realEmbed y := by
    ext i
    simp [realEmbed,Pi.add_apply,Pi.sub_apply]
  rwa [he] at H

/-- The actual real dimension <= complex dimension statement in its
projection-interior form, even for a non-real-defined reducible locus. -/
theorem actual_real_projection_empty_interior {n s : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsAlgebraic V) (hd : complexDimension V<(s:WithBot ℕ∞))
    (π : RealCoords n→ₗ[ℝ]RealCoords s) (πC : ComplexCoords n→ₗ[ℂ]ComplexCoords s)
    (hπ : ∀ x,πC (realEmbed x)=realEmbed (π x)) :
    interior (π '' realPart V)=∅ := by
  obtain ⟨p,hp,hzero⟩ := actual_image_polynomial_of_dim_lt hV hd πC
  by_contra h
  apply hp
  apply complexPoly_zero_of_real_open p _ isOpen_interior (Set.nonempty_iff_ne_empty.mpr h)
  intro z hz
  obtain ⟨x,hx,rfl⟩ := interior_subset hz
  rw [←hπ]
  exact hzero (realEmbed x) hx

def realLinearMatrix {n s : ℕ} (π : RealCoords n→ₗ[ℝ]RealCoords s) : Fin s→RealCoords n :=
  fun i j=>π (Pi.single j 1) i

theorem realLinearMatrix_projection_eq {n s : ℕ} (π : RealCoords n→ₗ[ℝ]RealCoords s) :
    realMatrixProjection (realLinearMatrix π)=π := by
  classical
  apply LinearMap.ext
  intro x
  have hx : (∑ j : Fin n,x j • (Pi.single j (1:ℝ):RealCoords n))=x := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hjn; simp [Ne.symm hjn]
    · simp
  funext i
  have H := congrArg (fun x=>π x i) hx
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at H
  change (∑ j : Fin n,π (Pi.single j 1) i*x j)=π x i
  simpa only [mul_comm] using H

/-- All actual linear projections, in particular all coordinate
projections, to dimension above the bound have empty interior. -/
def ProjectionDimensionLE {n : ℕ} (S : Set (RealCoords n)) (d : ℕ) : Prop :=
  ∀ s : ℕ,d<s → ∀ π : RealCoords n→ₗ[ℝ]RealCoords s,interior (π '' S)=∅

theorem actual_real_dimension_le_complex {n d : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsAlgebraic V) (hd : complexDimension V≤(d:WithBot ℕ∞)) :
    ProjectionDimensionLE (realPart V) d := by
  intro s hs π
  let M := realLinearMatrix π
  have hπ : realMatrixProjection M=π := realLinearMatrix_projection_eq π
  have hlt : complexDimension V<(s:WithBot ℕ∞) :=
    hd.trans_lt (by exact_mod_cast hs)
  exact actual_real_projection_empty_interior hV hlt π (complexMatrixProjection M)
    (fun x=>by rw [←hπ]; exact matrixProjection_real_compatible M x)

theorem dim_lt_nat_of_add_one_le {a : WithBot ℕ∞} {k : ℕ} (h : a+1≤(k:WithBot ℕ∞)) :
    a<(k:WithBot ℕ∞) := by
  induction a using WithBot.recBotCoe with
  | bot => exact WithBot.bot_lt_coe _
  | coe a =>
    induction a using ENat.recTopCoe with
    | top =>
      have H : (⊤:ℕ∞)+1≤(k:ℕ∞) := by exact_mod_cast h
      simp at H
    | coe a =>
      have H : a+1≤k := by exact_mod_cast h
      exact_mod_cast (show a<k by omega)

/-- Exact real dimension receiver needed for all translated intersections
in the paper's component count, without assuming a model dimension. -/
theorem actual_real_dimension_of_add_one_le {n k : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsAlgebraic V) (hk : 1≤k) (hd : complexDimension V+1≤(k:WithBot ℕ∞)) :
    ProjectionDimensionLE (realPart V) (k-1) := by
  intro s hs π
  let M := realLinearMatrix π
  have hπ : realMatrixProjection M=π := realLinearMatrix_projection_eq π
  have hlt : complexDimension V<(s:WithBot ℕ∞) :=
    (dim_lt_nat_of_add_one_le hd).trans_le (by exact_mod_cast (show k ≤ s from by omega))
  exact actual_real_projection_empty_interior hV hlt π (complexMatrixProjection M)
    (fun x=>by rw [←hπ]; exact matrixProjection_real_compatible M x)

end
end R163.Actual

end

/-! ## R163.ActualPartitionSigns -/

@[expose] public section

/-! The exact finite sign-pattern iteration of polynomial bisection and
the geometric degree-clock budget. These are the actual finite projected
points, with points on zero sets omitted from all sign cells. -/
namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

def signPred (u : ℝ) (s : Bool) : Prop := if s then 0<u else u<0

instance (u : ℝ) (s : Bool) : Decidable (signPred u s) := by unfold signPred; infer_instance

def polynomialSignCell {k r : ℕ} (A : Finset (RealCoords k))
    (P : Fin r→RealPoly k) (s : Fin r→Bool) : Finset (RealCoords k) :=
  A.filter (fun x=>∀ i,signPred (MvPolynomial.eval x (P i)) (s i))

theorem polynomialSignCell_snoc {k r : ℕ} (A : Finset (RealCoords k))
    (P : Fin r→RealPoly k) (q : RealPoly k) (s : Fin (r+1)→Bool) :
    polynomialSignCell A (Fin.snoc P q) s=
      (polynomialSignCell A P (fun i=>s i.castSucc)).filter
        (fun x=>signPred (MvPolynomial.eval x q) (s (Fin.last r))) := by
  classical
  ext x
  simp only [polynomialSignCell,Finset.mem_filter]
  constructor
  · rintro ⟨hx,h⟩
    exact ⟨⟨hx,fun i=>by simpa only [Fin.snoc_castSucc] using h i.castSucc⟩,
      by simpa only [Fin.snoc_last] using h (Fin.last r)⟩
  · rintro ⟨⟨hx,h⟩,hl⟩
    refine ⟨hx,fun i=>?_⟩
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simpa only [Fin.snoc_last] using hl
    · simpa only [Fin.snoc_castSucc] using h j

theorem power_clock_bisector_count {k r : ℕ} (hk : 0<k) :
    2^r<(2^(r/k+1)+1)^k := by
  have hmod := Nat.mod_lt r hk
  have he := Nat.mod_add_div r k
  have hs : r<(r/k+1)*k := by rw [Nat.add_mul,one_mul,mul_comm (r/k) k]; omega
  calc
    _ < 2^((r/k+1)*k) := Nat.pow_lt_pow_right (by decide) hs
    _ = (2^(r/k+1))^k := pow_mul 2 _ _
    _ ≤ _ := Nat.pow_le_pow_left (by omega) k

/-- Each true sign cell has at most 2^{-r} of the points. At step i use
monomials with exponents at most 2^{floor(i/k)+1} in every coordinate;
their total degree is no more than k times that number. -/
theorem actual_sign_partition_iteration (H : FinitePolynomialBisect) {k : ℕ} (hk : 0<k)
    (A : Finset (RealCoords k)) (r : ℕ) :
    ∃ P : Fin r→RealPoly k,
      (∀ i,P i≠0 ∧ (P i).totalDegree≤k*2^(i.val/k+1)) ∧
      ∀ s : Fin r→Bool, 2^r*(polynomialSignCell A P s).card≤A.card := by
  classical
  induction r with
  | zero =>
    refine ⟨Fin.elim0,fun i=>Fin.elim0 i,?_⟩
    intro s
    simp [polynomialSignCell]
  | succ r ih =>
    obtain ⟨P,hP,hbal⟩ := ih
    let e : (Fin r→Bool)≃Fin (2^r) :=
      (Fintype.equivFin (Fin r→Bool)).trans (finCongr (by simp [Fintype.card_fun]))
    let B := fun i : Fin (2^r)=>polynomialSignCell A P (e.symm i)
    obtain ⟨q,hq,hqd,hqbal⟩ := H k (2^(r/k+1)) (2^r) (power_clock_bisector_count hk) B
    refine ⟨Fin.snoc P q,fun i=>?_,fun s=>?_⟩
    · refine Fin.lastCases ?_ (fun j=>?_) i
      · simpa only [Fin.snoc_last,Fin.val_last] using And.intro hq hqd
      · simpa only [Fin.snoc_castSucc,Fin.val_castSucc] using hP j
    · let s' : Fin r→Bool := fun i=>s i.castSucc
      have H' := hqbal (e s')
      simp only [B,Equiv.symm_apply_apply] at H'
      have hnew : 2*(polynomialSignCell A (Fin.snoc P q) s).card≤
          (polynomialSignCell A P s').card := by
        rw [polynomialSignCell_snoc]
        change 2*((polynomialSignCell A P s').filter (fun x=>signPred (MvPolynomial.eval x q) (s (Fin.last r)))).card≤_
        cases hs : s (Fin.last r)
        · simpa [signPred,hs] using H'.2
        · simpa [signPred,hs] using H'.1
      calc
        _ = 2^r*(2*(polynomialSignCell A (Fin.snoc P q) s).card) := by rw [pow_succ]; ring
        _ ≤ 2^r*(polynomialSignCell A P s').card := Nat.mul_le_mul_left _ hnew
        _ ≤ _ := hbal s'

/-- Exponential schedule in blocks of k cuts, with geometric rather than
logarithmic accumulated degree. -/
theorem actual_power_clock_sum {k : ℕ} (hk : 0<k) (L : ℕ) :
    (∑ i ∈ Finset.range (k*L),k*2^(i/k+1))+2*k^2=2*k^2*2^L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.mul_succ,Finset.sum_range_add]
    have H : (∑ i ∈ Finset.range k,k*2^((k*L+i)/k+1))=k^2*2^(L+1) := by
      rw [Finset.sum_congr rfl (fun i hi=>show k*2^((k*L+i)/k+1)=k*2^(L+1) from by
        rw [Nat.mul_add_div hk,Nat.div_eq_of_lt (Finset.mem_range.mp hi),add_zero])]
      simp
      ring
    rw [H]
    calc
      _ = ((∑ x ∈ Finset.range (k*L),k*2^(x/k+1))+2*k^2)+k^2*2^(L+1) := by ring
      _ = _ := by rw [ih]; simp only [pow_succ 2 L]; ring

theorem actual_sign_partition_degree {k : ℕ} (hk : 0<k) (L : ℕ)
    (P : Fin (k*L)→RealPoly k)
    (hP : ∀ i,(P i).totalDegree≤k*2^(i.val/k+1)) :
    (∏ i,P i).totalDegree≤2*k^2*2^L := by
  calc
    _ ≤ ∑ i,(P i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i : Fin (k*L),k*2^(i.val/k+1) := Finset.sum_le_sum (fun i hi=>hP i)
    _ ≤ _ := by
      rw [Fin.sum_univ_eq_sum_range (fun i=>k*2^(i/k+1)) (k*L)]
      have H := actual_power_clock_sum hk L
      omega

/-- True connected cells of the actual product polynomial are contained
in individual sign cells: continuous image into the real line and the
intermediate value property prevent a sign change without a zero. -/
theorem actual_component_subset_signCell {k r : ℕ} (A : Finset (RealCoords k))
    (P : Fin r→RealPoly k) (z : RealCoords k) (hz : MvPolynomial.eval z (∏ i,P i)≠0) :
    (A.filter (fun y=>y∈connectedComponentIn {y | MvPolynomial.eval y (∏ i,P i)≠0} z)) ⊆
      polynomialSignCell A P (fun i=> decide (0<MvPolynomial.eval z (P i))) := by
  classical
  let U := {y : RealCoords k | MvPolynomial.eval y (∏ i,P i)≠0}
  let C := connectedComponentIn U z
  have hzC : z∈C := mem_connectedComponentIn hz
  have hCU : C⊆U := connectedComponentIn_subset U z
  have hne (y : RealCoords k) (hy : y∈C) (i : Fin r) : MvPolynomial.eval y (P i)≠0 := by
    have H := hCU hy
    change MvPolynomial.eval y (∏ i,P i)≠0 at H
    rw [map_prod] at H
    exact (Finset.prod_ne_zero_iff.mp H) i (Finset.mem_univ _)
  intro y hy
  obtain ⟨hyA,hyC⟩ := Finset.mem_filter.mp hy
  apply Finset.mem_filter.mpr
  refine ⟨hyA,?_⟩
  intro i
  let f := fun x=>MvPolynomial.eval x (P i)
  have hpre : (f '' C).OrdConnected :=
    (isPreconnected_connectedComponentIn.image f ((MvPolynomial.continuous_eval (P i)).continuousOn)).ordConnected
  have hnz : (0:ℝ)∉f '' C := by
    rintro ⟨x,hx,he⟩
    exact hne x hx i he
  have hzi : f z∈f '' C := ⟨z,hzC,rfl⟩
  have hyi : f y∈f '' C := ⟨y,hyC,rfl⟩
  by_cases hpos : 0<f z
  · have hypos : 0<f y := by
      by_contra H
      exact hnz (hpre.out hyi hzi ⟨le_of_not_gt H,hpos.le⟩)
    simpa [f,signPred,hpos] using hypos
  · have hzneg : f z<0 := lt_of_le_of_ne (le_of_not_gt hpos) (hne z hzC i)
    have hyneg : f y<0 := by
      by_contra H
      exact hnz (hpre.out hzi hyi ⟨hzneg.le,le_of_not_gt H⟩)
    simpa [f,signPred,hpos] using hyneg

end
end R163.Actual

end

/-! ## R163.ActualGKFromOddZero -/

@[expose] public section

/-! Guth–Katz polynomial partitioning in the exact finite-point form used by
R163, from the one remaining topological premise FiniteOddZero. The actual
finite points, real degree, connected cells and dimension-only constants
are not modeled. -/
namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

theorem actual_dimension_le_ambient {n k : ℕ} {V : Set (ComplexCoords n)}
    (hd : complexDimension V=(k:WithBot ℕ∞)) : k≤n := by
  have H := ringKrullDim_le_of_surjective (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal ℂ V)) Ideal.Quotient.mk_surjective
  rw [actual_polynomial_krullDim] at H
  change complexDimension V≤(n:WithBot ℕ∞) at H
  rw [hd] at H
  exact_mod_cast H

/-- True all-degree selection for each actual finite real point set. -/
theorem actual_polynomial_partition_from_bisectors (H : FinitePolynomialBisect)
    {k D : ℕ} (hk : 0<k) (hD : 0<D) (A : Finset (RealCoords k)) :
    ∃ q : RealPoly k,q≠0 ∧ q.totalDegree≤D ∧
      ∀ z,MvPolynomial.eval z q≠0→
        ((A.filter (fun y=>y∈connectedComponentIn {y | MvPolynomial.eval y q≠0} z)).card:ℝ)
        ≤ ((4*k^2:ℕ):ℝ)^k*(A.card:ℝ)/(D:ℝ)^k := by
  classical
  have hDpos : 0<(D:ℝ)^k := by positivity
  by_cases hc : D<2*k^2
  · refine ⟨1,one_ne_zero,by simp,fun z hz=>?_⟩
    apply (le_div_iff₀ hDpos).2
    have hcard : ((A.filter fun y=>y∈connectedComponentIn {y | MvPolynomial.eval y (1:RealPoly k)≠0} z).card:ℝ)≤A.card := by
      exact_mod_cast Finset.card_filter_le A _
    have hpow : (D:ℝ)^k≤((4*k^2:ℕ):ℝ)^k := by
      exact_mod_cast Nat.pow_le_pow_left (show D≤4*k^2 by omega) k
    calc
      _ ≤ (A.card:ℝ)*(D:ℝ)^k := mul_le_mul_of_nonneg_right hcard hDpos.le
      _ ≤ (A.card:ℝ)*((4*k^2:ℕ):ℝ)^k := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := mul_comm _ _
  · let L := Nat.findGreatest (fun l=>2*k^2*2^l≤D) D
    have hL : 2*k^2*2^L≤D := Nat.findGreatest_spec (P:=fun l=>2*k^2*2^l≤D) (m:=0) (n:=D) (by omega) (by simpa using le_of_not_gt hc)
    have h2L : 2^L≤D := by
      have h1 : 1≤2*k^2 := Nat.succ_le_iff.mpr (by positivity)
      exact (show 2^L≤2*k^2*2^L by simpa using Nat.mul_le_mul_right (2^L) h1).trans hL
    have hL1 : L+1≤D := (Nat.lt_pow_self (n:=L) (a:=2) (by decide)).trans_le h2L
    have hhigh : D<2*k^2*2^(L+1) := by
      by_contra HH
      have hh : 2*k^2*2^(L+1)≤D := le_of_not_gt HH
      have hm := Nat.le_findGreatest (P:=fun l=>2*k^2*2^l≤D) (m:=L+1) (n:=D) hL1 hh
      change L+1≤L at hm
      omega
    have he : 2*k^2*2^(L+1)=4*k^2*2^L := by rw [pow_succ 2 L]; ring
    have hDupper : D≤4*k^2*2^L := le_of_lt (hhigh.trans_eq he)
    obtain ⟨P,hP,hbal⟩ := actual_sign_partition_iteration H hk A (k*L)
    let q := ∏ i,P i
    have hq : q≠0 := Finset.prod_ne_zero_iff.mpr (fun i _=>(hP i).1)
    have hqd : q.totalDegree≤D := (actual_sign_partition_degree hk L P (fun i=>(hP i).2)).trans hL
    refine ⟨q,hq,hqd,fun z hz=>?_⟩
    let F := A.filter (fun y=>y∈connectedComponentIn {y | MvPolynomial.eval y q≠0} z)
    let s := fun i=> decide (0<MvPolynomial.eval z (P i))
    have hcard : F.card≤(polynomialSignCell A P s).card :=
      Finset.card_le_card (actual_component_subset_signCell A P z hz)
    have hsize : 2^(k*L)*F.card≤A.card := (Nat.mul_le_mul_left _ hcard).trans (hbal s)
    have hsizeR : (2:ℝ)^(k*L)*(F.card:ℝ)≤A.card := by exact_mod_cast hsize
    have hpow : (D:ℝ)^k≤((4*k^2:ℕ):ℝ)^k*(2:ℝ)^(k*L) := by
      have H := Nat.pow_le_pow_left hDupper k
      rw [mul_pow,←pow_mul,mul_comm L k] at H
      exact_mod_cast H
    change (F.card:ℝ)≤_
    apply (le_div_iff₀ hDpos).2
    calc
      _ ≤ (F.card:ℝ)*(((4*k^2:ℕ):ℝ)^k*(2:ℝ)^(k*L)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ((4*k^2:ℕ):ℝ)^k*((2:ℝ)^(k*L)*(F.card:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsizeR (by positivity)

def partitionConstant (n : ℕ) : ℝ := ((4*(n+1)^2:ℕ):ℝ)^n

theorem partitionConstant_pos (n : ℕ) : 0<partitionConstant n := by unfold partitionConstant; positivity

theorem partitionConstant_mono_dim {k n : ℕ} (hk : k≤n) :
    ((4*k^2:ℕ):ℝ)^k≤partitionConstant n := by
  have hb : 4*k^2≤4*(n+1)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hA := Nat.pow_le_pow_left hb k
  have hp : 0<4*(n+1)^2 := by positivity
  have hB := Nat.pow_le_pow_right hp hk
  unfold partitionConstant
  exact_mod_cast hA.trans hB

/-- Exact named R163 polynomial partition statement, derived only from
the standard odd-map zero theorem. Uniform C_n and literal degree D. -/
theorem actual_polynomialPartitionBridge_of_odd_zero (H : FiniteOddZero) (n : ℕ) :
    PolynomialPartitionBridge n (partitionConstant n) := by
  classical
  intro k B D V hV A hk hD
  have hkn := actual_dimension_le_ambient hV.2.1
  obtain ⟨q,hq,hd,hbal⟩ := actual_polynomial_partition_from_bisectors
    (actual_polynomial_bisector_of_odd_zero H) (show 0<k by omega) (show 0<D by omega) A
  refine ⟨q,hq,hd,fun z hz=>(hbal z hz).trans ?_⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (partitionConstant_mono_dim hkn) (by positivity)) (by positivity)

end
end R163.Actual

namespace R163.Actual
noncomputable section
attribute [local instance] Classical.propDecidable

theorem actual_partition_constant_mono {n : ℕ} {C C' : ℝ}
    (hCC : C≤C') (h : PolynomialPartitionBridge n C) : PolynomialPartitionBridge n C' := by
  intro k B D V hV A hk hD
  obtain ⟨q,hq,hd,hbal⟩ := h k B D V hV A hk hD
  refine ⟨q,hq,hd,fun z hz=>(hbal z hz).trans ?_⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCC (by positivity)) (by positivity)

theorem actual_component_constant_mono {n : ℕ} {C C' : ℝ}
    (hCC : C≤C') (h : ComponentCountBridge n C) : ComponentCountBridge n C' := by
  intro k B D W hk hB hD hW hd F hF hFE π q hq t
  obtain ⟨hf,hb⟩ := h k B D W hk hB hD hW hd F hF hFE π q hq t
  refine ⟨hf,hb.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC (by positivity)) (by positivity)

/-- Remaining foundation premises after deriving actual polynomial
partition from the standard topological odd-map theorem, and after the
actual wall dimension and finite decomposition are proved separately.
Wall degree and the Barone–Basu component bound are still not discharged. -/
structure RemainingFoundations (n : ℕ) where
  oddZero : FiniteOddZero
  C : ℝ
  C_pos : 0<C
  wall : WallDegreeBridge n
  components : ComponentCountBridge n C

def RemainingFoundations.completeHigher {n : ℕ} (G : RemainingFoundations n) :
    RemainingHigherGeometryBridges n :=
  ⟨max (partitionConstant n) G.C,
    G.C_pos.trans_le (le_max_right _ _),
    actual_partition_constant_mono (le_max_left _ _) (actual_polynomialPartitionBridge_of_odd_zero G.oddZero n),
    G.wall,actual_component_constant_mono (le_max_right _ _) G.components⟩

theorem actual_energy_epsilon_foundations (n : ℕ) (G : RemainingFoundations n)
    (k : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ C L : ℝ,0<C ∧ 0≤L ∧
      ∀ B : ℕ,1≤B → ∀ V : Set (ComplexCoords n), VarietyBudget k B V →
        ¬ContainsRealLine (realPart V) → ∀ A : Finset (RealCoords n),
          (A:Set (RealCoords n))⊆realPart V →
            (addEnergy A:ℝ)≤C*(B:ℝ)^L*(A.card:ℝ)^(exponent k+ε) :=
  actual_energy_epsilon_remaining n G.completeHigher k ε hε

theorem actual_energy_log_foundations (n : ℕ) (G : RemainingFoundations n)
    (k B : ℕ) (hk : 3≤k) (hB : 1≤B) :
    ∃ C L : ℝ,0<C ∧ 0≤L ∧
      ∀ V : Set (ComplexCoords n), VarietyBudget k B V →
        ¬ContainsRealLine (realPart V) → ∀ A : Finset (RealCoords n),
          (A:Set (RealCoords n))⊆realPart V →
            (addEnergy A:ℝ)≤C*(A.card:ℝ)^(exponent k)*(Real.log (2+A.card))^L :=
  actual_energy_log_remaining n G.completeHigher k B hk hB

end
end R163.Actual

end

/-! ## R163.ActualBBReceiver -/

@[expose] public section

/-! Real Barone–Basu receiver with explicit polynomial cuts and actual
projection-interior dimension. The remaining BB premise is the classical
quantitative count for three real polynomials; all complex-to-real,
degree and affine-cut details of R163 are supplied by Lean proofs. -/
namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

def realAffineComponentPoly {n s : ℕ} (π : RealCoords n→ₗ[ℝ] RealCoords s)
    (t : RealCoords n) (i : Fin s) : RealPoly n :=
  (∑ j : Fin n,MvPolynomial.C (π (Pi.single j 1) i)*MvPolynomial.X j)-MvPolynomial.C (π t i)

theorem realAffineComponentPoly_eval {n s : ℕ} (π : RealCoords n→ₗ[ℝ] RealCoords s)
    (t x : RealCoords n) (i : Fin s) :
    MvPolynomial.eval x (realAffineComponentPoly π t i)=π (x-t) i := by
  rw [show π (x-t)=π x-π t by exact map_sub π x t]
  simp only [realAffineComponentPoly,map_sub,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,Pi.sub_apply]
  congr 1
  exact congrFun (congrArg (fun L : RealCoords n→ₗ[ℝ]RealCoords s=>L x)
    (realLinearMatrix_projection_eq π)) i

theorem realAffineComponentPoly_degree {n s : ℕ} (π : RealCoords n→ₗ[ℝ] RealCoords s)
    (t : RealCoords n) (i : Fin s) : (realAffineComponentPoly π t i).totalDegree≤1 := by
  unfold realAffineComponentPoly
  apply (totalDegree_sub _ _).trans
  rw [totalDegree_C,max_eq_left (Nat.zero_le _)]
  apply totalDegree_finsetSum_le
  intro j hj
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X,zero_add])

def realAffinePullback {n s : ℕ} (π : RealCoords n→ₗ[ℝ]RealCoords s)
    (t : RealCoords n) (q : RealPoly s) : RealPoly n :=
  MvPolynomial.aeval (realAffineComponentPoly π t) q

theorem realAffinePullback_eval {n s : ℕ} (π : RealCoords n→ₗ[ℝ]RealCoords s)
    (t : RealCoords n) (q : RealPoly s) (x : RealCoords n) :
    MvPolynomial.eval x (realAffinePullback π t q)=MvPolynomial.eval (π (x-t)) q := by
  have H : (MvPolynomial.aeval x).comp (MvPolynomial.aeval (realAffineComponentPoly π t))=
      MvPolynomial.aeval (π (x-t)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    exact realAffineComponentPoly_eval π t x i
  exact congrArg (fun F : RealPoly s→ₐ[ℝ]ℝ=>F q) H

theorem realAffinePullback_degree {n s : ℕ} (π : RealCoords n→ₗ[ℝ]RealCoords s)
    (t : RealCoords n) (q : RealPoly s) : (realAffinePullback π t q).totalDegree≤q.totalDegree := by
  classical
  let F : RealPoly s→ₐ[ℝ]RealPoly n := MvPolynomial.aeval (realAffineComponentPoly π t)
  change (F q).totalDegree≤_
  have he : F q=∑ m∈q.support,F (MvPolynomial.monomial m (q.coeff m)) := by
    rw [←map_sum,q.support_sum_monomial_coeff]
  rw [he]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [monomial_eq,Finsupp.prod_fintype]
  simp only [map_mul,map_prod,map_pow,F,MvPolynomial.aeval_X,MvPolynomial.aeval_C,MvPolynomial.algebraMap_eq]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  have hsum : ∑ i : Fin s,(realAffineComponentPoly π t i^m i).totalDegree≤∑ i,m i := by
    apply Finset.sum_le_sum
    intro i hi
    exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (realAffineComponentPoly_degree π t i))
  apply hsum.trans
  have hsumEq : m.sum (fun _ e=>e)=∑ i,m i := Finsupp.sum_fintype _ _ (fun _=>rfl)
  rw [←hsumEq]
  exact le_totalDegree hm
  exact fun _=>pow_zero _

/-- Remaining Barone–Basu quantitative theorem in its genuine real-space
form, with actual polynomial degrees and real projection dimension. It is
an ordinary premise, and no proof of this theorem is asserted here. -/
def RealPolynomialComponentBound (n : ℕ) (C : ℝ) : Prop :=
  ∀ k B D : ℕ,2≤k→1≤B→4*B≤D→
    ∀ F P Q : RealPoly n,
      F.totalDegree≤2*B→ P.totalDegree≤D → Q.totalDegree≤D →
      ProjectionDimensionLE {x | MvPolynomial.eval x F=0} (k-1)→
      let X := {x | MvPolynomial.eval x F=0}∩
        {x | MvPolynomial.eval x P≠0}∩{x | MvPolynomial.eval x Q≠0}
      (componentsOf X).Finite ∧ ((componentsOf X).ncard:ℝ)≤C*(B:ℝ)^n*(D:ℝ)^(k-1)

theorem actual_componentCountBridge_of_real_BB {n : ℕ} {C : ℝ}
    (H : RealPolynomialComponentBound n C) : ComponentCountBridge n C := by
  intro k B D W hk hB hD hW hd F hF he π q hq t
  let P := realAffinePullback π.toLinearMap 0 q
  let Q := realAffinePullback π.toLinearMap t q
  have hP : P.totalDegree≤D := (realAffinePullback_degree _ _ _).trans hq
  have hQ : Q.totalDegree≤D := (realAffinePullback_degree _ _ _).trans hq
  have hdim : ProjectionDimensionLE {x | MvPolynomial.eval x F=0} (k-1) := by
    rw [he]
    exact actual_real_dimension_of_add_one_le hW (by omega) hd
  have hcut : realPart W∩π ⁻¹' {z | MvPolynomial.eval z q≠0}∩
      (fun x=>π (x-t)) ⁻¹' {z | MvPolynomial.eval z q≠0}=
      {x | MvPolynomial.eval x F=0}∩{x | MvPolynomial.eval x P≠0}∩
        {x | MvPolynomial.eval x Q≠0} := by
    rw [←he]
    ext x
    simp only [mem_inter_iff,mem_setOf_eq,mem_preimage,P,Q,realAffinePullback_eval,sub_zero,
      ContinuousLinearMap.coe_coe]
  change (componentsOf _).Finite ∧ _
  rw [hcut]
  exact H k B D hk hB hD F P Q hF hP hQ hdim

end
end R163.Actual

namespace R163.Actual
noncomputable section
attribute [local instance] Classical.propDecidable

structure RemainingClassicalFoundations (n : ℕ) where
  oddZero : FiniteOddZero
  C : ℝ
  C_pos : 0<C
  wallDegree : WallDegreeBridge n
  realBB : RealPolynomialComponentBound n C

def RemainingClassicalFoundations.completeFoundations {n : ℕ}
    (G : RemainingClassicalFoundations n) : RemainingFoundations n :=
  ⟨G.oddZero,G.C,G.C_pos,G.wallDegree,actual_componentCountBridge_of_real_BB G.realBB⟩

theorem actual_energy_epsilon_classical_foundations (n : ℕ) (G : RemainingClassicalFoundations n)
    (k : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ C L : ℝ,0<C ∧ 0≤L ∧
      ∀ B : ℕ,1≤B → ∀ V : Set (ComplexCoords n), VarietyBudget k B V →
        ¬ContainsRealLine (realPart V) → ∀ A : Finset (RealCoords n),
          (A:Set (RealCoords n))⊆realPart V →
            (addEnergy A:ℝ)≤C*(B:ℝ)^L*(A.card:ℝ)^(exponent k+ε) :=
  actual_energy_epsilon_foundations n G.completeFoundations k ε hε

theorem actual_energy_log_classical_foundations (n : ℕ) (G : RemainingClassicalFoundations n)
    (k B : ℕ) (hk : 3≤k) (hB : 1≤B) :
    ∃ C L : ℝ,0<C ∧ 0≤L ∧
      ∀ V : Set (ComplexCoords n), VarietyBudget k B V →
        ¬ContainsRealLine (realPart V) → ∀ A : Finset (RealCoords n),
          (A:Set (RealCoords n))⊆realPart V →
            (addEnergy A:ℝ)≤C*(A.card:ℝ)^(exponent k)*(Real.log (2+A.card))^L :=
  actual_energy_log_foundations n G.completeFoundations k B hk hB

end
end R163.Actual

end

/-! ## R163.ActualBorsukTransfer -/

@[expose] public section

/-! The former odd-map zero premise is discharged by the actual
finite-dimensional Borsuk--Ulam proof. Only the identified degree and
real component count inputs remain. -/
namespace R163.Actual
noncomputable section
attribute [local instance] Classical.propDecidable

theorem actual_polynomial_partition_unconditional (n:ℕ) :
    PolynomialPartitionBridge n (partitionConstant n) :=
  actual_polynomialPartitionBridge_of_odd_zero finiteOddZero_proved n

structure RemainingDegreeFoundations (n:ℕ) where
  C : ℝ
  C_pos : 0<C
  wallDegree : WallDegreeBridge n
  realBB : RealPolynomialComponentBound n C

def RemainingDegreeFoundations.complete {n:ℕ} (G:RemainingDegreeFoundations n) :
    RemainingClassicalFoundations n :=
  ⟨finiteOddZero_proved,G.C,G.C_pos,G.wallDegree,G.realBB⟩

theorem actual_energy_epsilon_degree_foundations (n : ℕ) (G : RemainingDegreeFoundations n)
    (k : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ C L : ℝ,0<C ∧ 0≤L ∧
      ∀ B : ℕ,1≤B → ∀ V : Set (ComplexCoords n), VarietyBudget k B V →
        ¬ContainsRealLine (realPart V) → ∀ A : Finset (RealCoords n),
          (A:Set (RealCoords n))⊆realPart V →
            (addEnergy A:ℝ)≤C*(B:ℝ)^L*(A.card:ℝ)^(exponent k+ε) :=
  actual_energy_epsilon_classical_foundations n G.complete k ε hε

theorem actual_energy_log_degree_foundations (n : ℕ) (G : RemainingDegreeFoundations n)
    (k B : ℕ) (hk : 3≤k) (hB : 1≤B) :
    ∃ C L : ℝ,0<C ∧ 0≤L ∧
      ∀ V : Set (ComplexCoords n), VarietyBudget k B V →
        ¬ContainsRealLine (realPart V) → ∀ A : Finset (RealCoords n),
          (A:Set (RealCoords n))⊆realPart V →
            (addEnergy A:ℝ)≤C*(A.card:ℝ)^(exponent k)*(Real.log (2+A.card))^L :=
  actual_energy_log_classical_foundations n G.complete k B hk hB

end
end R163.Actual

end

/-! ## R163.ActualSylvester -/

@[expose] public section

/-! Genuine coefficient Sylvester determinant for a fixed positive-degree
first polynomial and a second polynomial of bounded degree, including
padded or zero second polynomial. No resultant theorem is postulated. -/
namespace R163.Actual
open Polynomial
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1500000

def sylvesterColumn {R:Type*} [CommRing R] {d D:ℕ} (f g:Polynomial R) (j:Fin (D+d)) :
    Polynomial R := Fin.addCases (fun i:Fin D=>f*X^i.val) (fun i:Fin d=>g*X^i.val) j

def sylvesterMatrix {R:Type*} [CommRing R] (d D:ℕ) (f g:Polynomial R) :
    Matrix (Fin (D+d)) (Fin (D+d)) R := fun i j=>(sylvesterColumn f g j).coeff i.val

def sylvester {R:Type*} [CommRing R] (d D:ℕ) (f g:Polynomial R) : R :=
  (sylvesterMatrix d D f g).det

theorem sylvesterColumn_degree {R:Type*} [CommRing R] {d D:ℕ} (f g:Polynomial R)
    (hf:f.natDegree≤d) (hg:g.natDegree≤D) (j:Fin (D+d)) :
    (sylvesterColumn f g j).natDegree<D+d := by
  cases j using Fin.addCases
  · rw [sylvesterColumn,Fin.addCases_left]
    rename_i j
    apply (natDegree_mul_le).trans_lt
    have hh:=natDegree_X_pow_le (R:=R) j.val
    omega
  · rw [sylvesterColumn,Fin.addCases_right]
    rename_i j
    apply (natDegree_mul_le).trans_lt
    have hh:=natDegree_X_pow_le (R:=R) j.val
    omega

theorem sylvesterColumn_eval {R:Type*} [CommRing R] {d D:ℕ} (f g:Polynomial R)
    (a:R) (hf:f.eval a=0) (hg:g.eval a=0) (j:Fin (D+d)) :
    (sylvesterColumn f g j).eval a=0 := by
  cases j using Fin.addCases
  · simp [sylvesterColumn,hf]
  · simp [sylvesterColumn,hg]

theorem sylvester_zero_of_common_root {d D:ℕ} (f g:Polynomial ℂ)
    (hd:0<d) (hf:f.natDegree=d) (hg:g.natDegree≤D)
    (a:ℂ) (hfa:f.eval a=0) (hga:g.eval a=0) : sylvester d D f g=0 := by
  apply Matrix.exists_vecMul_eq_zero_iff.mp
  refine ⟨fun i=>a^i.val,?_,?_⟩
  · intro h
    have he:=congrFun h ⟨0,by omega⟩
    simp at he
  · funext j
    change ∑ i:Fin (D+d),a^i.val*(sylvesterColumn f g j).coeff i.val=0
    simp_rw [mul_comm (a^_)]
    rw [Fin.sum_univ_eq_sum_range (fun i=>(sylvesterColumn f g j).coeff i*a^i)]
    rw [←Polynomial.eval_eq_sum_range' (sylvesterColumn_degree f g hf.le hg j)]
    exact sylvesterColumn_eval f g a hfa hga j

def coeffBlock {R:Type*} [CommRing R] {d:ℕ} (u:Fin d→R) : Polynomial R :=
  ∑ i:Fin d, Polynomial.C (u i)*X^i.val

theorem coeffBlock_coeff {R:Type*} [CommRing R] {d:ℕ} (u:Fin d→R) (i:Fin d) :
    (coeffBlock u).coeff i.val=u i := by
  unfold coeffBlock
  rw [Polynomial.finsetSum_coeff,Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,show i.val≠j.val from fun h=>hji (Fin.ext h.symm)]
  · simp

theorem coeffBlock_degree {R:Type*} [CommRing R] [Nontrivial R] {d:ℕ} (u:Fin d→R) :
    (coeffBlock u).degree<d := by
  unfold coeffBlock
  exact Polynomial.degree_sum_fin_lt _

theorem commonRoot_of_not_coprime (f g:Polynomial ℂ) (hf:f≠0) (hc:¬IsCoprime f g) :
    ∃ a:ℂ,f.eval a=0 ∧ g.eval a=0 := by
  let D:=EuclideanDomain.gcd f g
  have hn : ¬IsUnit D:=fun hu=>hc (EuclideanDomain.gcd_isUnit_iff.mp hu)
  have h0:D≠0 := by
    intro hz
    have hh:=EuclideanDomain.gcd_dvd_left f g
    rw [show EuclideanDomain.gcd f g=D from rfl,hz,zero_dvd_iff] at hh
    exact hf hh
  have hd:D.degree≠0 := by
    intro hz
    have hnD:D.natDegree=0:=natDegree_eq_of_degree_eq_some hz
    rw [eq_C_of_natDegree_eq_zero hnD] at hn
    exact hn (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by intro hz'; exact h0 (by rw [eq_C_of_natDegree_eq_zero hnD,hz',map_zero]))))
  obtain ⟨a,ha⟩:=IsAlgClosed.exists_root D hd
  exact ⟨a,(Polynomial.isRoot_gcd_iff_isRoot_left_right.mp ha).1,(Polynomial.isRoot_gcd_iff_isRoot_left_right.mp ha).2⟩

theorem sylvester_common_root_of_zero {d D:ℕ} (f g:Polynomial ℂ)
    (hd:0<d) (hf:f.natDegree=d) (hg:g.natDegree≤D)
    (h:sylvester d D f g=0) : ∃ a:ℂ,f.eval a=0 ∧ g.eval a=0 := by
  have hf0:f≠0 := by intro hz; simp [hz] at hf; omega
  apply commonRoot_of_not_coprime f g hf0
  intro hcop
  obtain ⟨z,hz,hM⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr h
  let w:=coeffBlock (fun i:Fin D=>z (Fin.castAdd d i))
  let v:=coeffBlock (fun i:Fin d=>z (Fin.natAdd D i))
  have hp : f*w+g*v=∑ j:Fin (D+d),Polynomial.C (z j)*sylvesterColumn f g j := by
    rw [Fin.sum_univ_add]
    unfold w v coeffBlock
    simp only [sylvesterColumn,Fin.addCases_left,Fin.addCases_right,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring
  have hdeg : (f*w+g*v).natDegree<D+d := by
    rw [hp]
    refine (Polynomial.natDegree_sum_le_of_forall_le _ _ (n:=D+d-1) ?_).trans_lt (by omega)
    intro j hj
    exact (natDegree_C_mul_le _ _).trans (Nat.le_sub_one_of_lt (sylvesterColumn_degree f g hf.le hg j))
  have hsum0 : f*w+g*v=0 := by
    ext i
    by_cases hi:i<D+d
    · have he:=congrFun hM (⟨i,hi⟩:Fin (D+d))
      rw [hp,Polynomial.finsetSum_coeff]
      change ∑ j:Fin (D+d),(Polynomial.C (z j)*sylvesterColumn f g j).coeff i=0
      simp only [Polynomial.coeff_C_mul]
      change (∑ j:Fin (D+d),(sylvesterColumn f g j).coeff i*z j)=0 at he
      simpa only [mul_comm] using he
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_le (Nat.le_of_not_gt hi)),Polynomial.coeff_zero]
  have hdvd:f∣v := hcop.dvd_of_dvd_mul_left (show f∣g*v by
    refine ⟨-w,?_⟩
    rw [mul_neg,eq_neg_iff_add_eq_zero,add_comm]
    exact hsum0)
  have hv0:v=0 := by
    by_cases hzero:v=0
    · exact hzero
    · exfalso
      have hh:=natDegree_le_of_dvd hdvd hzero
      have hdv : v.degree<d := coeffBlock_degree (fun i:Fin d=>z (Fin.natAdd D i))
      rw [degree_eq_natDegree hzero] at hdv
      rw [hf] at hh
      exact not_lt_of_ge hh (WithBot.coe_lt_coe.mp hdv)
  have hw0:w=0 := (mul_eq_zero.mp (by simpa [hv0] using hsum0)).resolve_left hf0
  apply hz
  funext j
  cases j using Fin.addCases
  · exact (coeffBlock_coeff (fun i:Fin D=>z (Fin.castAdd d i)) _).symm.trans (by rw [show coeffBlock _=w from rfl,hw0,Polynomial.coeff_zero]; rfl)
  · exact (coeffBlock_coeff (fun i:Fin d=>z (Fin.natAdd D i)) _).symm.trans (by rw [show coeffBlock _=v from rfl,hv0,Polynomial.coeff_zero]; rfl)

theorem sylvester_zero_iff {d D:ℕ} (f g:Polynomial ℂ) (hd:0<d)
    (hf:f.natDegree=d) (hg:g.natDegree≤D) :
    sylvester d D f g=0 ↔ ∃ a:ℂ,f.eval a=0 ∧ g.eval a=0 :=
  ⟨sylvester_common_root_of_zero f g hd hf hg,
    fun ⟨a,ha,hb⟩=>sylvester_zero_of_common_root f g hd hf hg a ha hb⟩

end
end R163.Actual

end

/-! ## R163.ActualSylvesterDegree -/

@[expose] public section

/-! Exact asymmetric weighted determinant degree. If the two input
polynomials have total degrees d and D (including the eliminated
coordinate), the true Sylvester determinant has parameter degree ≤dD.
This follows from the permutation row-degree conservation, not a
black-box Bezout theorem. -/
namespace R163.Actual
open Set Polynomial MvPolynomial
open scoped BigOperators
noncomputable section

def columnBudget (d D:ℕ) (j:Fin (D+d)) : ℕ :=
  Fin.addCases (fun i:Fin D=>d+i.val) (fun i:Fin d=>D+i.val) j

theorem columnBudget_sum (d D:ℕ) :
    ∑ j:Fin (D+d),columnBudget d D j=d*D+∑ j:Fin (D+d),j.val := by
  rw [Fin.sum_univ_add,Fin.sum_univ_add]
  simp only [columnBudget,Fin.addCases_left,Fin.addCases_right]
  change (Finset.univ.sum (fun i : Fin D => d + i.val)) + (Finset.univ.sum (fun j : Fin d => D + j.val)) = d*D + ((Finset.univ.sum (fun i : Fin D => i.val)) + (Finset.univ.sum (fun j : Fin d => D+j.val)))
  simp [Finset.sum_add_distrib]
  ring

def WeightedDegreeLE {n:ℕ} (P:Polynomial (CoordRing n)) (d:ℕ) : Prop :=
  ∀ i,P.coeff i≠0→(P.coeff i).totalDegree+i≤d

theorem weightedDegree_natDegree {n d:ℕ} {P:Polynomial (CoordRing n)} (h:WeightedDegreeLE P d) :
    P.natDegree≤d := by
  by_cases hP:P=0
  · simp [hP]
  · exact (Nat.le_add_left _ _).trans (h P.natDegree (by simpa only [Polynomial.leadingCoeff] using (leadingCoeff_ne_zero.mpr hP)))

theorem weightedDegree_finSucc {n:ℕ} (P:CoordRing (n+1)) :
    WeightedDegreeLE (MvPolynomial.finSuccEquiv ℂ n P) P.totalDegree :=
  fun i hi=>totalDegree_coeff_finSuccEquiv_add_le P i hi

theorem weightedDegree_mono {n d D:ℕ} {P:Polynomial (CoordRing n)} (h:WeightedDegreeLE P d) (hD:d≤D) :
    WeightedDegreeLE P D := fun i hi=>(h i hi).trans hD

theorem sylvesterColumn_weightedDegree {n d D:ℕ} {f g:Polynomial (CoordRing n)}
    (hf:WeightedDegreeLE f d) (hg:WeightedDegreeLE g D) (j:Fin (D+d)) :
    WeightedDegreeLE (sylvesterColumn f g j) (columnBudget d D j) := by
  cases j using Fin.addCases
  · rename_i j
    rw [sylvesterColumn,columnBudget,Fin.addCases_left,Fin.addCases_left]
    intro i hi
    rw [Polynomial.coeff_mul_X_pow'] at hi ⊢
    by_cases hji:j.val ≤ i
    · rw [if_pos hji] at hi ⊢
      have H:=hf (i-j.val) hi
      omega
    · rw [if_neg hji] at hi
      exact False.elim (hi rfl)
  · rename_i j
    rw [sylvesterColumn,columnBudget,Fin.addCases_right,Fin.addCases_right]
    intro i hi
    rw [Polynomial.coeff_mul_X_pow'] at hi ⊢
    by_cases hji:j.val ≤ i
    · rw [if_pos hji] at hi ⊢
      have H:=hg (i-j.val) hi
      omega
    · rw [if_neg hji] at hi
      exact False.elim (hi rfl)

theorem sylvester_weighted_degree {n d D:ℕ} {f g:Polynomial (CoordRing n)}
    (hf:WeightedDegreeLE f d) (hg:WeightedDegreeLE g D) :
    (sylvester d D f g).totalDegree≤d*D := by
  unfold sylvester
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro σ hσ
  apply (totalDegree_smul_le _ _).trans
  by_cases hz:(∏ i:Fin (D+d),sylvesterMatrix d D f g (σ i) i)=0
  · simp [hz]
  · apply (totalDegree_finsetProd _ _).trans
    have he : ∀ i:Fin (D+d),(sylvesterMatrix d D f g (σ i) i).totalDegree+(σ i).val≤columnBudget d D i := by
      intro i
      exact (sylvesterColumn_weightedDegree hf hg i) (σ i).val
        ((Finset.prod_ne_zero_iff.mp hz) i (Finset.mem_univ i))
    have hb:=Finset.sum_le_sum (fun i (_:i∈Finset.univ)=>he i)
    rw [Finset.sum_add_distrib,columnBudget_sum] at hb
    rw [Equiv.sum_comp σ Fin.val] at hb
    omega

theorem sylvesterColumn_map {R S:Type*} [CommRing R] [CommRing S]
    (e:R→+*S) {d D:ℕ} (f g:Polynomial R) (j:Fin (D+d)) :
    (sylvesterColumn f g j).map e=sylvesterColumn (f.map e) (g.map e) j := by
  cases j using Fin.addCases <;> simp [sylvesterColumn,Polynomial.map_mul,Polynomial.map_pow]

theorem sylvester_map {R S:Type*} [CommRing R] [CommRing S]
    (e:R→+*S) (d D:ℕ) (f g:Polynomial R) :
    e (sylvester d D f g)=sylvester d D (f.map e) (g.map e) := by
  unfold sylvester
  rw [RingHom.map_det]
  congr 1
  ext i j
  change e ((sylvesterColumn f g j).coeff i.val)=(sylvesterColumn (f.map e) (g.map e) j).coeff i.val
  rw [←Polynomial.coeff_map,sylvesterColumn_map]

theorem sylvester_specialize_zero_iff {n d D:ℕ} {f g:Polynomial (CoordRing n)}
    (hf:f.Monic) (hfd:f.natDegree=d) (hd:0<d) (hg:WeightedDegreeLE g D)
    (y:ComplexCoords n) :
    MvPolynomial.eval y (sylvester d D f g)=0 ↔
      ∃ a:ℂ,(f.map (MvPolynomial.eval y)).eval a=0 ∧ (g.map (MvPolynomial.eval y)).eval a=0 := by
  rw [sylvester_map]
  exact sylvester_zero_iff _ _ hd ((hf.natDegree_map _).trans hfd) (natDegree_map_le.trans (weightedDegree_natDegree hg))

end
end R163.Actual

end

/-! ## R163.ActualProjectionElimination -/

@[expose] public section

/-! Genuine elimination of a finite family over one monic equation. A
single complex parameter combines the other equations. The resultant
vanishes for every parameter exactly when all equations have a common
root, and the degree bound is independent of the size of the family. -/
namespace R163.Actual
open Set Polynomial MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

def eliminationCombo {n m:ℕ} (G:Fin m→Polynomial (CoordRing n)) (t:ℂ) :
    Polynomial (CoordRing n) :=
  ∑ i:Fin m,Polynomial.C (MvPolynomial.C (t^i.val))*G i

theorem eliminationCombo_weight {n m D:ℕ} (G:Fin m→Polynomial (CoordRing n))
    (h:∀ i,WeightedDegreeLE (G i) D) (t:ℂ) : WeightedDegreeLE (eliminationCombo G t) D := by
  intro k hk
  simp only [eliminationCombo,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul] at hk ⊢
  by_cases hkd:k≤D
  · have he : (∑ i:Fin m,MvPolynomial.C (t^i.val)*(G i).coeff k).totalDegree≤D-k := by
      apply totalDegree_finsetSum_le
      intro i hi
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_C,zero_add]
      by_cases hz:(G i).coeff k=0
      · simp [hz]
      · have H:=h i k hz
        omega
    omega
  · exfalso
    apply hk
    apply Finset.sum_eq_zero
    intro i hi
    have hz:(G i).coeff k=0 := by
      by_contra hn
      have H:=h i k hn
      omega
    rw [hz,mul_zero]

theorem eliminationCombo_eval {n m:ℕ} (G:Fin m→Polynomial (CoordRing n))
    (t:ℂ) (y:ComplexCoords n) (a:ℂ) :
    ((eliminationCombo G t).map (MvPolynomial.eval y)).eval a=
      (coeffBlock (fun i=>((G i).map (MvPolynomial.eval y)).eval a)).eval t := by
  unfold eliminationCombo coeffBlock
  rw [Polynomial.map_sum]
  change Polynomial.evalRingHom a (∑ i:Fin m, (Polynomial.C (MvPolynomial.C (t^i.val))*G i).map (MvPolynomial.eval y)) =
    Polynomial.evalRingHom t (∑ i:Fin m,Polynomial.C (((G i).map (MvPolynomial.eval y)).eval a)*Polynomial.X^i.val)
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Polynomial.map_mul,Polynomial.eval_mul]
  ring

/-- The exact projected zero set, using all parameter Sylvester polynomials. -/
theorem monic_elimination_iff {n m d D:ℕ} {f:Polynomial (CoordRing n)}
    (hf:f.Monic) (hfd:f.natDegree=d) (hd:0<d) (G:Fin m→Polynomial (CoordRing n))
    (hG:∀ i,WeightedDegreeLE (G i) D) (y:ComplexCoords n) :
    (∃ a:ℂ,(f.map (MvPolynomial.eval y)).eval a=0 ∧
      ∀ i,((G i).map (MvPolynomial.eval y)).eval a=0) ↔
    ∀ t:ℂ,MvPolynomial.eval y (sylvester d D f (eliminationCombo G t))=0 := by
  constructor
  · rintro ⟨a,ha,hGa⟩ t
    apply (sylvester_specialize_zero_iff hf hfd hd (eliminationCombo_weight G hG t) y).mpr
    refine ⟨a,ha,?_⟩
    rw [eliminationCombo_eval]
    simp [coeffBlock,hGa]
  · intro h
    by_contra hno
    push_neg at hno
    let F:=f.map (MvPolynomial.eval y)
    let R: Set ℂ:={a|F.IsRoot a}
    let K:=fun a:ℂ=>coeffBlock (fun i=>((G i).map (MvPolynomial.eval y)).eval a)
    have hR:R.Finite:=Polynomial.finite_setOf_isRoot (hf.map _).ne_zero
    have hK:∀ a∈R,K a≠0 := by
      intro a ha hz
      obtain ⟨i,hi⟩:=hno a ha
      apply hi
      rw [←coeffBlock_coeff (fun i=>((G i).map (MvPolynomial.eval y)).eval a) i,show coeffBlock _=K a from rfl,hz,Polynomial.coeff_zero]
    let Bad: Set ℂ:=⋃ a∈R,{t|(K a).IsRoot t}
    have hBad:Bad.Finite:=hR.biUnion (fun a ha=>Polynomial.finite_setOf_isRoot (hK a ha))
    obtain ⟨t,ht⟩:=hBad.exists_notMem
    obtain ⟨a,ha,hGa⟩:=(sylvester_specialize_zero_iff hf hfd hd (eliminationCombo_weight G hG t) y).mp (h t)
    apply ht
    apply mem_iUnion.mpr
    refine ⟨a,mem_iUnion.mpr ⟨ha,?_⟩⟩
    show (K a).eval t=0
    rw [eliminationCombo_eval] at hGa
    exact hGa

theorem monic_elimination_degree {n m d D:ℕ} {f:Polynomial (CoordRing n)}
    (hf:WeightedDegreeLE f d) (G:Fin m→Polynomial (CoordRing n))
    (hG:∀ i,WeightedDegreeLE (G i) D) (t:ℂ) :
    (sylvester d D f (eliminationCombo G t)).totalDegree≤d*D :=
  sylvester_weighted_degree hf (eliminationCombo_weight G hG t)

/-- Arbitrary family of bounded-degree equations can be replaced by a
finite subfamily with the very same zero set. -/
theorem finite_equations_subfamily {n:ℕ} (S:Set (CoordRing n)) :
    ∃ (m:ℕ) (P:Fin m → CoordRing n), (∀ i,P i∈S) ∧
      {x:ComplexCoords n|∀ p∈S,MvPolynomial.eval x p=0}={x|∀ i,MvPolynomial.eval x (P i)=0} := by
  let I:=Ideal.span S
  obtain ⟨A,hAf,hA⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian (R:=CoordRing n) (M:=CoordRing n) I)
  have hA' : (hAf.toFinset : Set (CoordRing n))⊆Submodule.span (CoordRing n) S := by
    rw [hAf.coe_toFinset]
    change A⊆(I : Set (CoordRing n))
    rw [←hA]
    exact Submodule.subset_span
  obtain ⟨F,hFS,hAF⟩ := Submodule.subset_span_finite_of_subset_span hA'
  have hspan : Ideal.span (F:Set (CoordRing n))=I := by
    apply le_antisymm
    · exact Ideal.span_mono hFS
    · change I≤Submodule.span (CoordRing n) ↑F
      rw [←hA,Submodule.span_le]
      rw [←hAf.coe_toFinset]
      exact hAF
  let P:Fin F.card → CoordRing n:=fun i=>(F.equivFin.symm i).val
  refine ⟨F.card,P,fun i=>hFS (F.equivFin.symm i).2,?_⟩
  change {x|∀ p∈S,MvPolynomial.eval x p=0}={x|∀ i,MvPolynomial.eval x (P i)=0}
  rw [←complex_zeroLocus_span,show Ideal.span S=I from rfl,←hspan,complex_zeroLocus_span]
  ext x
  constructor
  · intro hx i
    exact hx (P i) (F.equivFin.symm i).2
  · intro hx p hp
    simpa [P] using hx (F.equivFin ⟨p,hp⟩)

end
end R163.Actual

end

/-! ## R163.ActualFiniteSystemBound -/

@[expose] public section

/-! A genuine elementary uniform finite-complex-zero-set bound obtained by
successive monic elimination, preserving all finite fibers. It is weaker
than the sharp multivariable Bezout bound, but every constant is proved. -/
namespace R163.Actual
open Set Polynomial MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

theorem aeval_linear_totalDegree {n s:ℕ} (u:Fin s → CoordRing n) (hu:∀ i,(u i).totalDegree≤1)
    (P:CoordRing s) : (MvPolynomial.aeval u P).totalDegree≤P.totalDegree := by
  let F:CoordRing s→ₐ[ℂ] CoordRing n:=MvPolynomial.aeval u
  change (F P).totalDegree≤_
  have he : F P=∑ m∈P.support,F (MvPolynomial.monomial m (P.coeff m)) := by
    rw [←map_sum,P.support_sum_monomial_coeff]
  rw [he]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [monomial_eq,Finsupp.prod_fintype]
  simp only [map_mul,map_prod,map_pow,F,MvPolynomial.aeval_X,MvPolynomial.aeval_C,MvPolynomial.algebraMap_eq]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  have hsum:∑ i:Fin s,(u i^m i).totalDegree≤∑ i,m i :=
    Finset.sum_le_sum (fun i _=>(totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hu i)))
  apply hsum.trans
  have He:m.sum (fun _ e=>e)=∑ i,m i := Finsupp.sum_fintype _ _ (fun _=>rfl)
  rw [←He]
  exact le_totalDegree hm
  exact fun _=>pow_zero _

theorem linearSubst_totalDegree {n:ℕ} (c:RealCoords (n+1)) (P:CoordRing (n+1)) :
    (linearSubst c P).totalDegree≤P.totalDegree := by
  unfold linearSubst
  apply aeval_linear_totalDegree
  intro i
  cases i using Fin.cases
  · simp only [Fin.cases_zero]
    exact (totalDegree_mul _ _).trans (by simp)
  · simp only [Fin.cases_succ]
    apply (totalDegree_add _ _).trans
    exact max_le (by simp) ((totalDegree_mul _ _).trans (by simp))

theorem linearElim_weighted_degree {n:ℕ} (c:RealCoords (n+1)) (P:CoordRing (n+1)) :
    WeightedDegreeLE (linearElimHom c P) P.totalDegree := by
  apply weightedDegree_mono (weightedDegree_finSucc (linearSubst c P))
  exact linearSubst_totalDegree c P

theorem weightedDegree_scale {n d:ℕ} {P:Polynomial (CoordRing n)}
    (h:WeightedDegreeLE P d) (a:ℂ) : WeightedDegreeLE (Polynomial.C (MvPolynomial.C a)*P) d := by
  intro i hi
  rw [Polynomial.coeff_C_mul] at hi ⊢
  have hn: P.coeff i≠0 := fun h=>hi (by rw [h,mul_zero])
  have H:=h i hn
  have hdeg: (MvPolynomial.C a*P.coeff i).totalDegree≤(P.coeff i).totalDegree :=
    (totalDegree_mul _ _).trans (by simp)
  omega

theorem polynomial_root_ncard_le {P:Polynomial ℂ} (hP:P≠0) :
    {a:ℂ|P.IsRoot a}.ncard≤P.natDegree := by
  have hset : {a:ℂ|P.IsRoot a}=(P.roots.toFinset:Set ℂ) := by
    ext a; simp [Polynomial.mem_roots hP]
  rw [hset,Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans (by
    have h:=Polynomial.card_roots hP
    rw [degree_eq_natDegree hP] at h
    exact WithBot.coe_le_coe.mp h)

theorem ncard_le_mul_image_of_fibers {X Y:Type*} (T:Set X) (hT:T.Finite) (f:X→Y) (d:ℕ)
    (h:∀ y,(T∩f⁻¹' {y}).ncard≤d) : T.ncard≤(f '' T).ncard*d := by
  let U:Finset Y:=(hT.image f).toFinset
  let A:=fun y:Y=>(hT.subset (Set.inter_subset_left (t:=f⁻¹' {y}))).toFinset
  have he : hT.toFinset=U.biUnion A := by
    ext x
    simp only [Set.Finite.mem_toFinset,Finset.mem_biUnion,U,A,Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨f x,⟨x,hx,rfl⟩,hx,rfl⟩
    · rintro ⟨y,hy,hx,he⟩
      exact hx
  rw [Set.ncard_eq_toFinset_card T hT,he,Set.ncard_eq_toFinset_card (f '' T) (hT.image f)]
  change (U.biUnion A).card≤U.card*d
  apply (Finset.card_biUnion_le).trans
  calc
    _≤∑ y∈U,d := Finset.sum_le_sum (fun y hy=>by
      change (hT.subset (Set.inter_subset_left (t:=f⁻¹' {y}))).toFinset.card≤d
      rw [←Set.ncard_eq_toFinset_card _ (hT.subset (Set.inter_subset_left (t:=f⁻¹' {y})))];exact h y)
    _=_ := by simp

def systemZeros {n m:ℕ} (P:Fin m → CoordRing n) : Set (ComplexCoords n) :=
  {x|∀ i,MvPolynomial.eval x (P i)=0}

theorem finite_system_nonzero {n m:ℕ} (P:Fin m → CoordRing (n+1))
    (h:(systemZeros P).Finite) : ∃ i,P i≠0 := by
  by_contra hn
  push_neg at hn
  have he : systemZeros P=univ := by ext x; simp [systemZeros,hn]
  rw [he] at h
  have hinf : (Set.univ:Set (ComplexCoords (n+1))).Infinite :=
    Set.infinite_univ
  exact hinf h

theorem system_projection_direction {n m:ℕ} {P:Fin m → CoordRing (n+1)} (D:ℕ)
    (hP:∀ i,(P i).totalDegree≤D)
    (i:Fin m) (hPi:P i≠0) (hd:0<(P i).totalDegree)
    (c:RealCoords (n+1)) (hc:∀ i,c i≠0)
    (hcTop:MvPolynomial.eval (realEmbed c) (homogeneousComponent (P i).totalDegree (P i))≠0) :
    ∃ (m':ℕ) (Q:Fin m' → CoordRing n),
      (hypersurfaceFiberLine c) '' systemZeros P=systemZeros Q ∧
      (∀ j,(Q j).totalDegree≤D^2) ∧
      (∀ y,(systemZeros P∩(hypersurfaceFiberLine c)⁻¹' {y}).Finite ∧ (systemZeros P∩(hypersurfaceFiberLine c)⁻¹' {y}).ncard≤D) := by
  let d:=(P i).totalDegree
  let L:=hypersurfaceFiberLine c
  let G:=fun j:Fin m=>linearElimHom c (P j)
  let a:=MvPolynomial.eval (realEmbed c) (homogeneousComponent d (P i))
  have ha:a≠0 := hcTop
  have hTtop:=linearElim_top hc hcTop
  let F:=Polynomial.C (MvPolynomial.C a⁻¹)*G i
  have hm:F.Monic := by
    apply monic_C_mul_of_mul_leadingCoeff_eq_one
    change MvPolynomial.C a⁻¹*(linearElimHom c (P i)).leadingCoeff=1
    rw [hTtop.2,←map_mul,inv_mul_cancel₀ ha,map_one]
  have hFd:F.natDegree=d := by
    unfold F G
    rw [Polynomial.natDegree_C_mul (by simp [ha]),hTtop.1]
  have hFw:WeightedDegreeLE F d := weightedDegree_scale (linearElim_weighted_degree c (P i)) a⁻¹
  have hGw:∀ j,WeightedDegreeLE (G j) D := fun j=>weightedDegree_mono (linearElim_weighted_degree c (P j)) (hP j)
  have hFzero : ∀ y:ComplexCoords n,∀ t:ℂ,
      (F.map (MvPolynomial.eval y)).eval t=0 ↔
        ((G i).map (MvPolynomial.eval y)).eval t=0 := by
    intro y t
    simp [F,Polynomial.map_mul,ha]
  let S:Set (CoordRing n):=Set.range (fun t:ℂ=>sylvester d D F (eliminationCombo G t))
  obtain ⟨m',Q,hQ,hQeq⟩:=finite_equations_subfamily S
  refine ⟨m',Q,?_,?_,?_⟩
  · change L '' systemZeros P={x|∀ j,MvPolynomial.eval x (Q j)=0}
    rw [←hQeq]
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      let t:ℂ:=z 0/(c 0:ℂ)
      have hparam := hypersurfaceFiberLine_reconstruct (hc 0) (y:=L z) rfl
      have hGz:∀ j,((G j).map (MvPolynomial.eval (L z))).eval t=0 := by
        intro j
        change ((linearElimHom c (P j)).map (MvPolynomial.eval (L z))).eval t=0
        rw [linearElim_eval_specialized,←hparam]
        exact hz j
      have hSylv:∀ u:ℂ,MvPolynomial.eval (L z) (sylvester d D F (eliminationCombo G u))=0 :=
        (monic_elimination_iff hm hFd hd G hGw (L z)).mp ⟨t,(hFzero _ _).mpr (hGz i),hGz⟩
      intro q hq
      obtain ⟨u,rfl⟩:=hq
      exact hSylv u
    · intro hy
      have hSylv:∀ u:ℂ,MvPolynomial.eval y (sylvester d D F (eliminationCombo G u))=0 :=
        fun u=>hy _ ⟨u,rfl⟩
      obtain ⟨t,ht,hGt⟩:=(monic_elimination_iff hm hFd hd G hGw y).mpr hSylv
      refine ⟨Fin.cons ((c 0:ℂ)*t) (fun j=>y j+(c j.succ:ℂ)*t),?_,hypersurfaceFiberLine_param (hc 0) y t⟩
      intro j
      exact (linearElim_eval_specialized (P j) c y t).symm.trans (hGt j)
  · intro j
    obtain ⟨t,ht⟩:=hQ j
    rw [←ht]
    exact (monic_elimination_degree hFw G hGw t).trans (by have H:=hP i; change d≤D at H; simpa [pow_two] using Nat.mul_le_mul_right D H)
  · intro y
    let F_y:=F.map (MvPolynomial.eval y)
    have hFy:F_y.natDegree=d := (hm.natDegree_map _).trans hFd
    have hn:F_y≠0:=(hm.map _).ne_zero
    let proj:=fun z:ComplexCoords (n+1)=>z 0/(c 0:ℂ)
    let T:=systemZeros P∩L⁻¹' {y}
    let R:={t:ℂ|F_y.IsRoot t}
    have hR:R.Finite:=Polynomial.finite_setOf_isRoot hn
    have hsub:∀ z∈T,proj z∈R := by
      intro z hz
      have hparam:=hypersurfaceFiberLine_reconstruct (hc 0) (y:=y) hz.2
      apply (hFzero y _).mpr
      change ((linearElimHom c (P i)).map (MvPolynomial.eval y)).eval (z 0/(c 0:ℂ))=0
      rw [linearElim_eval_specialized,←hparam]
      exact hz.1 i
    have hinj:InjOn proj T := by
      intro z hz w hw hzw
      change z 0/(c 0:ℂ)=w 0/(c 0:ℂ) at hzw
      rw [hypersurfaceFiberLine_reconstruct (hc 0) (y:=y) hz.2,
        hypersurfaceFiberLine_reconstruct (hc 0) (y:=y) hw.2,hzw]
    have hT:T.Finite:=Set.Finite.of_finite_image (f:=proj) (hR.subset (Set.image_subset_iff.mpr hsub)) hinj
    refine ⟨hT,?_⟩
    exact (Set.ncard_le_ncard_of_injOn proj hsub hinj hR).trans
      ((polynomial_root_ncard_le hn).trans (hFy ▸ hP i))


theorem finite_system_projection {n m:ℕ} {P:Fin m → CoordRing (n+1)} (D:ℕ)
    (hP:∀ i,(P i).totalDegree≤D) (hT:(systemZeros P).Finite)
    (i:Fin m) (hPi:P i≠0) (hd:0<(P i).totalDegree) :
    ∃ (L:ComplexCoords (n+1) →ₗ[ℂ] ComplexCoords n) (m':ℕ) (Q:Fin m' → CoordRing n),
      L '' systemZeros P=systemZeros Q ∧
      (∀ j,(Q j).totalDegree≤D^2) ∧
      (∀ y,(systemZeros P∩L⁻¹' {y}).ncard≤D) := by
  obtain ⟨c,hc,htop⟩:=exists_real_linear_direction hPi
  obtain ⟨m',Q,hproj,hQ,hfiber⟩:=system_projection_direction D hP i hPi hd c hc htop
  exact ⟨hypersurfaceFiberLine c,m',Q,hproj,hQ,fun y=>(hfiber y).2⟩

/-- Coarse explicit finite-system bound. The exponent 2^n−1 arises from
one-dimensional elimination with degree squaring and fiber cardinal D. -/
theorem actual_finite_system_bound (n m D:ℕ) (hD:1≤D) (P:Fin m → CoordRing n)
    (hP:∀ i,(P i).totalDegree≤D) (hT:(systemZeros P).Finite) :
    (systemZeros P).ncard≤D^(2^n-1) := by
  induction n generalizing m D with
  | zero =>
    simp only [pow_zero,Nat.sub_self,pow_zero]
    exact Set.ncard_le_one_iff_subsingleton.mpr (fun _ _ _ _=>Subsingleton.elim _ _)
  | succ n ih =>
    obtain ⟨i,hi⟩:=finite_system_nonzero P hT
    by_cases hzero:(P i).totalDegree=0
    · have he:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hzero
      let a:ℂ:=(P i).coeff 0
      have ha:P i=MvPolynomial.C a:=he
      have hane:a≠0:=fun h=>hi (by rw [ha,h,map_zero])
      have hempty:systemZeros P=∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have h:=hx i
        rw [ha,MvPolynomial.eval_C] at h
        exact hane h
      simp [hempty]
    · obtain ⟨L,m',Q,hL,hQ,hfiber⟩:=finite_system_projection D hP hT i hi (Nat.pos_of_ne_zero hzero)
      have hQfin: (systemZeros Q).Finite:=hL ▸ hT.image L
      have hB:=ih m' (D^2) (Nat.succ_le_of_lt (pow_pos (by omega : 0<D) 2)) Q hQ hQfin
      apply (ncard_le_mul_image_of_fibers _ hT L D hfiber).trans
      rw [hL]
      apply (Nat.mul_le_mul_right D hB).trans
      rw [←pow_mul,←pow_succ]
      have H:0<(2:ℕ)^n := by positivity
      have hexp:2*(2^n-1)+1=2^(n+1)-1 := by rw [pow_succ]; omega
      rw [hexp]

end
end R163.Actual

end

/-! ## R163.ActualGoingDown -/

@[expose] public section

/-! Going down via a finite invariant overring, then by embedding in a
finite Galois normal closure of the finite algebra's generators. -/
namespace R163.Actual
open Set Ideal Algebra
open scoped Pointwise
noncomputable section
set_option maxHeartbeats 1500000

theorem actual_goingDown_of_invariant (A S B G:Type*) [CommRing A] [CommRing S]
    [CommRing B] [IsDomain B] [Algebra A S] [Algebra S B] [Algebra A B] [IsScalarTower A S B]
    [Algebra.IsIntegral A B] [Algebra.IsIntegral S B] [Group G] [Finite G]
    [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G]
    (hAB:Function.Injective (algebraMap A B)) (hSB:Function.Injective (algebraMap S B)) :
    Algebra.HasGoingDown A S := by
  constructor
  intro p hp Q hQ hpQ
  haveI : p.IsPrime:=hp
  haveI : Q.IsPrime:=hQ
  let q:=Q.comap (algebraMap A S)
  haveI : q.IsPrime:=hQ.comap _
  obtain ⟨R,hR,hRQ⟩:=Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain Q
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hSB]; exact bot_le)
  haveI : R.IsPrime:=hR
  obtain ⟨P,hP,hPp⟩:=Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S:=B) p
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hAB]; exact bot_le)
  haveI:P.IsPrime:=hP
  have hRp:R.comap (algebraMap A B)=q := by
    have hh : R.comap (algebraMap S B)=Q := hRQ
    rw [IsScalarTower.algebraMap_eq A S B,←Ideal.comap_comap,hh]
  obtain ⟨T,hPT,hT,hTq⟩:=Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime q P (by rw [hPp]; exact hpQ.le)
  haveI:T.IsPrime:=hT
  obtain ⟨g,hg⟩:=Algebra.IsInvariant.exists_smul_of_under_eq A B G T R
    (by simp only [Ideal.under_def,hTq,hRp])
  let J:=g • P
  haveI:J.IsPrime:=Ideal.IsPrime.smul g
  have hJR : J≤R := by
    rw [hg]
    unfold J
    rw [Ideal.pointwise_smul_eq_comap,Ideal.pointwise_smul_eq_comap]
    exact Ideal.comap_mono hPT
  let I:=J.comap (algebraMap S B)
  haveI:I.IsPrime:=(show J.IsPrime from inferInstance).comap _
  refine ⟨I,?_,inferInstance,?_⟩
  · change J.comap (algebraMap S B)≤Q
    rw [←hRQ]
    exact Ideal.comap_mono hJR
  · constructor
    symm
    change I.comap (algebraMap A S)=p
    unfold I J
    rw [Ideal.comap_comap,←IsScalarTower.algebraMap_eq A S B]
    change (g • P).under A=p
    rw [Ideal.under_smul]
    exact hPp

/-- Actual going-down for an integral domain finite over a normal
characteristic-zero domain. No going-down theorem is a premise. -/
theorem actual_goingDown_integrallyClosed (A S:Type*) [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CharZero A] [CommRing S] [IsDomain S] [Algebra A S]
    [NoZeroSMulDivisors A S] [Module.Finite A S] [Algebra.IsIntegral A S] :
    Algebra.HasGoingDown A S := by
  -- Mathlib 4.38 supplies going-down for every integral extension of an
  -- integrally closed domain. Preserve the original stronger input scope.
  haveI : Module.IsTorsionFree A S := inferInstance
  haveI : FaithfulSMul A S := (faithfulSMul_iff_algebraMap_injective A S).mpr
    ((Module.isTorsionFree_iff_algebraMap_injective).mp inferInstance)
  infer_instance

end
end R163.Actual

end

/-! ## R163.ActualConeAvoidance -/

@[expose] public section

/-! The cone of lines through any prescribed exterior point of a
d-dimensional irreducible affine locus is contained in a polynomial zero
set whenever the ambient dimension is >d+1. This allows monic linear
elimination without losing a prescribed exterior point. -/
namespace R163.Actual
open Set MvPolynomial Ideal Algebra
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 500000

theorem actual_cone_polynomial {n d:ℕ} {V:Set (ComplexCoords n)} (hV:IsIrreducibleAlgebraic V)
    (hd:complexDimension V=(d:WithBot ℕ∞)) (hn:d+1<n) (x:ComplexCoords n) :
    ∃ p:CoordRing n,p≠0 ∧ ∀ z∈V,∀ t:ℂ,
      MvPolynomial.eval (fun i=>t*(z i-x i)) p=0 := by
  let I:=MvPolynomial.vanishingIdeal ℂ V
  let A:=CoordRing n⧸I
  letI:I.IsPrime:=hV.2
  letI:IsDomain A:=Ideal.Quotient.isDomain I
  let B:=MvPolynomial Unit A
  let u:Fin n→B:=fun i=>MvPolynomial.C (Ideal.Quotient.mk I (MvPolynomial.X i-MvPolynomial.C (x i)))*MvPolynomial.X ()
  let f:CoordRing n→ₐ[ℂ] B:=MvPolynomial.aeval u
  have htrdeg : Algebra.trdeg ℂ B=(d+1:Cardinal) := by
    rw [←trdeg_add_eq ℂ A (A:=B),show Algebra.trdeg ℂ A=(d:Cardinal) from actual_irred_trdeg hV hd]
    rw [MvPolynomial.trdeg_of_isDomain,Cardinal.mk_unit,Cardinal.lift_one]
  have hfi:¬Function.Injective f := by
    intro hi
    have hu : AlgebraicIndependent ℂ u := hi
    have H:=hu.cardinalMk_le_trdeg
    rw [Cardinal.mk_fin,htrdeg,←Nat.cast_one,←Nat.cast_add] at H
    have H':n≤d+1:=by exact_mod_cast H
    omega
  obtain ⟨p,hp,hz⟩ : ∃ p:CoordRing n,p≠0 ∧ f p=0 := by
    by_contra h
    apply hfi
    apply (RingHom.injective_iff_ker_eq_bot f.toRingHom).mpr
    apply eq_bot_iff.mpr
    intro a ha
    by_contra hne
    exact h ⟨a,(fun he=>hne (he ▸ Ideal.zero_mem _)),ha⟩
  refine ⟨p,hp,?_⟩
  intro z hzV t
  let e:=evaluationOnVariety V z hzV
  let ev:B→+*ℂ:=MvPolynomial.eval₂Hom e (fun _=>t)
  have he : ev.comp f.toRingHom=MvPolynomial.eval (fun i=>t*(z i-x i)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,MvPolynomial.eval_C]
      change ev (f (MvPolynomial.C a))=a
      rw [show f (MvPolynomial.C a)=algebraMap ℂ B a from MvPolynomial.aeval_C u a]
      rw [IsScalarTower.algebraMap_apply ℂ A B]
      change ev (MvPolynomial.C (algebraMap ℂ A a))=a
      rw [show ev (MvPolynomial.C (algebraMap ℂ A a))=e (algebraMap ℂ A a) from MvPolynomial.eval₂Hom_C _ _ _]
      change e (Ideal.Quotient.mk I (MvPolynomial.C a))=a
      rw [evaluationOnVariety_mk,MvPolynomial.eval_C]
    · intro i
      change ev (f (MvPolynomial.X i))=_
      rw [show f (MvPolynomial.X i)=u i from MvPolynomial.aeval_X u i]
      unfold u
      rw [map_mul]
      change (MvPolynomial.eval₂Hom e (fun _=>t)) (MvPolynomial.C (Ideal.Quotient.mk I (MvPolynomial.X i-MvPolynomial.C (x i))))*
        (MvPolynomial.eval₂Hom e (fun _=>t)) (MvPolynomial.X ())=MvPolynomial.eval _ (MvPolynomial.X i)
      rw [MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',MvPolynomial.eval_X]
      change e (Ideal.Quotient.mk I (MvPolynomial.X i-MvPolynomial.C (x i)))*t=t*(z i-x i)
      rw [evaluationOnVariety_mk,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,mul_comm]
  rw [←he,RingHom.comp_apply]
  change ev (f p)=0
  rw [hz,map_zero]

theorem actual_avoiding_monic_direction {n d:ℕ} {V:Set (ComplexCoords (n+1))}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(d:WithBot ℕ∞))
    (hn:d+1<n+1) {x:ComplexCoords (n+1)} (hx:x∉V) {F:CoordRing (n+1)} (hF:F≠0) :
    ∃ c:RealCoords (n+1),(∀ i,c i≠0) ∧
      MvPolynomial.eval (realEmbed c) (homogeneousComponent F.totalDegree F)≠0 ∧
      hypersurfaceFiberLine c x∉(hypersurfaceFiberLine c) '' V := by
  obtain ⟨p,hp,hcone⟩:=actual_cone_polynomial hV hd hn x
  let P:CoordRing (n+1):=p*homogeneousComponent F.totalDegree F*(∏ i : Fin (n+1), MvPolynomial.X i)
  have hP:P≠0:=mul_ne_zero (mul_ne_zero hp (topHomogeneous_ne_zero hF)) (Finset.prod_ne_zero_iff.mpr (fun i _=>MvPolynomial.X_ne_zero i))
  obtain ⟨c,hc⟩ : ∃ c:RealCoords (n+1), MvPolynomial.eval (realEmbed c) P≠0 := by
    by_contra! h
    exact hP (complexPoly_eq_zero_of_real_eval P h)
  unfold P at hc
  simp only [map_mul,map_prod,MvPolynomial.eval_X] at hc
  have hpa:=left_ne_zero_of_mul (left_ne_zero_of_mul hc)
  have htop:=right_ne_zero_of_mul (left_ne_zero_of_mul hc)
  have hcne:∀ i,c i≠0 := by
    intro i hi
    exact (right_ne_zero_of_mul hc) (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [realEmbed,hi]))
  refine ⟨c,hcne,htop,?_⟩
  rintro ⟨z,hz,he⟩
  let t:ℂ:=z 0/(c 0:ℂ)-x 0/(c 0:ℂ)
  have hline : ∀ i,z i-x i=t*(c i:ℂ) := by
    have hcn:(c 0:ℂ)≠0:=by exact_mod_cast hcne 0
    intro i
    cases i using Fin.cases with
    | zero => dsimp [t]; field_simp <;> ring
    | succ j =>
      have H:=congrFun he j
      change z j.succ-(c j.succ:ℂ)/(c 0:ℂ)*z 0=x j.succ-(c j.succ:ℂ)/(c 0:ℂ)*x 0 at H
      dsimp [t]
      linear_combination H
  have ht:t≠0 := by
    intro ht
    apply hx
    have hzx : z=x:=by funext i; exact sub_eq_zero.mp (by rw [hline,ht,zero_mul])
    rwa [←hzx]
  have heC : (fun i=>t⁻¹*(z i-x i))=realEmbed c := by
    funext i
    rw [hline,←mul_assoc,inv_mul_cancel₀ ht,one_mul]
    rfl
  exact hpa (heC ▸ hcone z hz t⁻¹)

end
end R163.Actual

end
