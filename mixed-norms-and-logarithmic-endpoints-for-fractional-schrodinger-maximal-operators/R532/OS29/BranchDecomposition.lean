module
public import R532.OS29.BranchContactCover

@[expose] public section
namespace R532.OS29
open Set Filter Finset MeasureTheory
open scoped Classical Topology ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 4000000

structure BranchDecomposition (f:ℝ→ℝ)(s ε:ℝ) where
  size : ℕ
  a : Fin size→ℝ
  b : Fin size→ℝ
  u : Fin size→ℝ
  good : Fin size→Bool
  bounds : ∀i,0≤a i∧a i<b i∧b i≤1
  slopes : ∀i,u i∈Icc s 2
  affine : ∀i,good i=true→branchAffine f (a i) (b i) (u i) ε
  normal : ∀i,good i=false→u i=s∧branchNormal f (a i) (b i) s ε
  disjoint : Pairwise (fun i j=>Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))
  total : 1-ε≤∑i,(b i-a i)

/-- Genuine finite interval decomposition. Excursions of the actual
future minimum yield superlinear normal intervals; on the contact set
one-dimensional differentiability and Vitali give affine intervals. -/
theorem actual_branch_decomposition {f:ℝ→ℝ}{s ε:ℝ}(hLip:LipschitzWith 2 f)
    (hf0:f 0=0)(hs:0≤s)(hs2:s≤2)(hε:0<ε)
    (hLow:∀x∈Icc (0:ℝ) 1,s*x≤f x):Nonempty (BranchDecomposition f s ε):=by
  let g:=branchExcess f s
  have hg:Continuous g:=hLip.continuous.sub (continuous_const.mul continuous_id)
  have h0:(0:ℝ)∈futureContact g:=futureContact_zero (by simp [g,branchExcess,hf0])
    (fun x hx=>sub_nonneg.mpr (hLow x hx))
  obtain ⟨S,hS⟩:=excursion_finite_approx hg h0 (show 0<ε/2 by positivity)
  let E:=⋃p∈S,Icc p.val.1 p.val.2
  have hE:IsClosed E:=S.finite_toSet.isClosed_biUnion (fun _ _=>isClosed_Icc)
  obtain ⟨G⟩:=actual_contact_affine_family (s:=s) hLip (show 0<ε/2 by positivity) hE
  let X:= (↑S) ⊕ Fin G.size
  let k:=Fintype.card X
  let e:=Fintype.equivFin X
  let a₀:X→ℝ:=Sum.elim (fun p=>p.val.val.1) G.a
  let b₀:X→ℝ:=Sum.elim (fun p=>p.val.val.2) G.b
  let u₀:X→ℝ:=Sum.elim (fun _=>s) G.u
  let good₀:X→Bool:=Sum.elim (fun _=>false) (fun _=>true)
  have hb:∀i,0≤a₀ i∧a₀ i<b₀ i∧b₀ i≤1:=by
    intro i; cases i with
    | inl p=>exact excursion_interval_bounds p.val.prop
    | inr i=>exact G.bounds i
  have hu:∀i,u₀ i∈Icc s 2:=by intro i; cases i with
    | inl p=>exact ⟨le_rfl,hs2⟩
    | inr i=>exact G.slopes i
  have ha:∀i,good₀ i=true→branchAffine f (a₀ i) (b₀ i) (u₀ i) ε:=by
    intro i hi
    cases i with
    | inl p=>simp [good₀] at hi
    | inr i=>
      intro x hx
      exact (G.affine i x hx).trans (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr (G.bounds i).2.1.le))
  have hn:∀i,good₀ i=false→u₀ i=s∧branchNormal f (a₀ i) (b₀ i) s ε:=by
    intro i hi
    cases i with
    | inr i=>simp [good₀] at hi
    | inl p=>
      have h:=excursion_superlinear hg p.val.prop
      change u₀ (Sum.inl p)=s ∧ branchNormal f p.val.val.1 p.val.val.2 s ε
      have hpos:0≤ε*(p.val.val.2-p.val.val.1):=mul_nonneg hε.le (sub_nonneg.mpr p.val.prop.2.2.1.le)
      refine ⟨rfl,?_,?_⟩
      · intro x hx
        have hh:=h.2 x hx
        dsimp [g,branchExcess] at hh
        linarith
      · have hh:=h.1
        dsimp [g,branchExcess] at hh
        rw [show f p.val.val.2-f p.val.val.1-s*(p.val.val.2-p.val.val.1)=0 by linarith,abs_zero]
        exact hpos
  have hd:Pairwise (fun i j=>Disjoint (Ioo (a₀ i) (b₀ i)) (Ioo (a₀ j) (b₀ j))):=by
    intro i j hij
    cases i with
    | inl p=>
      cases j with
      | inl q=>
        exact excursion_family_pairwise p.val.prop q.val.prop
          (fun he=>hij (congrArg Sum.inl (Subtype.ext (Subtype.ext he))))
      | inr j=>
        have hsub:Icc p.val.val.1 p.val.val.2⊆E:=fun x hx=>Set.mem_iUnion₂.mpr ⟨p.val,p.prop,hx⟩
        exact (G.avoid j).symm.mono (Ioo_subset_Icc_self.trans hsub) Ioo_subset_Icc_self
    | inr i=>
      cases j with
      | inl q=>
        have hsub:Icc q.val.val.1 q.val.val.2⊆E:=fun x hx=>Set.mem_iUnion₂.mpr ⟨q.val,q.prop,hx⟩
        exact (G.avoid i).mono Ioo_subset_Icc_self (Ioo_subset_Icc_self.trans hsub)
      | inr j=>exact G.disjoint (fun he=>hij (congrArg Sum.inr he))
  have hSum:1-ε≤∑i:X,(b₀ i-a₀ i):=by
    have hG:=G.mass
    rw [contact_interior_measure hLip S] at hG
    have hEq: (volume (Icc (0:ℝ) 1 \ futureContact g)).toReal+
        (volume (futureContact g)).toReal=1:=by
      have hs':futureContact g⊆Icc (0:ℝ) 1:=fun x hx=>hx.1
      have hvol:volume (Icc (0:ℝ) 1)=1:=by simp [Real.volume_Icc]
      have h1:volume (futureContact g)≠⊤:=ne_top_of_le_ne_top (by simp [hvol]) (measure_mono hs')
      have h2:volume (Icc (0:ℝ) 1 \ futureContact g)≠⊤:=ne_top_of_le_ne_top (by simp [hvol]) (measure_mono sdiff_subset)
      have h:=measure_sdiff_add_inter (μ:=volume) (Icc (0:ℝ) 1) (futureContact_closed hg).measurableSet
      rw [inter_eq_right.mpr hs',hvol] at h
      rw [←ENNReal.toReal_add h2 h1,h]
      simp
    rw [Fintype.sum_sum_type]
    change 1-ε≤(∑p:↑S,(p.val.val.2-p.val.val.1))+(∑i:Fin G.size,(G.b i-G.a i))
    rw [Finset.sum_coe_sort S (fun p:excursionFamily g=>p.val.2-p.val.1)]
    linarith
  refine ⟨⟨k,a₀∘e.symm,b₀∘e.symm,u₀∘e.symm,good₀∘e.symm,
    fun i=>hb (e.symm i),fun i=>hu (e.symm i),fun i=>ha (e.symm i),fun i=>hn (e.symm i),
    fun i j hij=>hd (fun he=>hij (e.symm.injective he)),?_⟩⟩
  have h: (∑i:Fin k,((b₀∘e.symm) i-(a₀∘e.symm) i))=∑i:X,(b₀ i-a₀ i):=
    (Fintype.sum_equiv e (fun i=>b₀ i-a₀ i) (fun i=>b₀ (e.symm i)-a₀ (e.symm i)) (by intro i; simp)).symm
  rw [h]
  exact hSum

end
end R532.OS29
