module
public import R532.OS29.BranchDecomposition
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

@[expose] public section
namespace R532.OS29
open Set Filter Finset Metric
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem finite_prod_le_member {ι:Type*}(S:Finset ι)(p:ι→ℝ)
    (hp:∀i∈S,0≤p i)(hp1:∀i∈S,p i≤1){i:ι}(hi:i∈S):
    ∏j∈S,p j≤p i:=by
  rw [←Finset.prod_erase_mul _ _ hi]
  have h:∏j∈S.erase i,p j≤1:=Finset.prod_le_one₀
    (fun j hj=>hp j (Finset.mem_of_mem_erase hj)) (fun j hj=>hp1 j (Finset.mem_of_mem_erase hj))
  simpa using mul_le_mul_of_nonneg_right h (hp i hi)

def BranchDecomposition.width {f:ℝ→ℝ}{s ε:ℝ}(D:BranchDecomposition f s ε):ℝ:=
    ∏i,(D.b i-D.a i)

theorem BranchDecomposition.width_pos {f:ℝ→ℝ}{s ε:ℝ}(D:BranchDecomposition f s ε):0<D.width:=
    Finset.prod_pos fun i _=>sub_pos.mpr (D.bounds i).2.1

theorem BranchDecomposition.width_le_one {f:ℝ→ℝ}{s ε:ℝ}(D:BranchDecomposition f s ε):D.width≤1:=
    Finset.prod_le_one₀ (fun i _=>(sub_pos.mpr (D.bounds i).2.1).le) (fun i _=>by linarith [(D.bounds i).1,(D.bounds i).2.2])

theorem BranchDecomposition.width_le_length {f:ℝ→ℝ}{s ε:ℝ}(D:BranchDecomposition f s ε)(i:Fin D.size):
    D.width≤D.b i-D.a i:=
    finite_prod_le_member _ _ (fun j _=>(sub_pos.mpr (D.bounds j).2.1).le)
      (fun j _=>by linarith [(D.bounds j).1,(D.bounds j).2.2]) (Finset.mem_univ i)

def BranchDecomposition.transfer {f g:ℝ→ℝ}{s ε τ:ℝ}(hε:0<ε)
    (D:BranchDecomposition f s (ε/2))(hτ:∀i,τ≤D.b i-D.a i)
    (hClose:∀x∈Icc (0:ℝ) 1,|g x-f x|≤ε*τ/4):
    BranchDecomposition g s ε:=
  {size:=D.size,a:=D.a,b:=D.b,u:=D.u,good:=D.good,bounds:=D.bounds,slopes:=D.slopes,
    affine:=by
      intro i hi x hx
      have ha: D.a i∈Icc (0:ℝ) 1:=⟨(D.bounds i).1,(D.bounds i).2.1.le.trans (D.bounds i).2.2⟩
      have hx':x∈Icc (0:ℝ) 1:=⟨ha.1.trans hx.1,hx.2.trans (D.bounds i).2.2⟩
      have h1:=abs_le.mp (hClose x hx')
      have h2:=abs_le.mp (hClose (D.a i) ha)
      have h3:=abs_le.mp (D.affine i hi x hx)
      have h4:=mul_le_mul_of_nonneg_left (hτ i) hε.le
      exact abs_le.mpr ⟨by linarith,by linarith⟩,
    normal:=by
      intro i hi
      obtain ⟨hu,hN,hB⟩:=D.normal i hi
      have ha:D.a i∈Icc (0:ℝ) 1:=⟨(D.bounds i).1,(D.bounds i).2.1.le.trans (D.bounds i).2.2⟩
      have hb:D.b i∈Icc (0:ℝ) 1:=⟨ha.1.trans (D.bounds i).2.1.le,(D.bounds i).2.2⟩
      have h2:=abs_le.mp (hClose (D.a i) ha)
      have h4:=mul_le_mul_of_nonneg_left (hτ i) hε.le
      refine ⟨hu,?_,?_⟩
      · intro x hx
        have h1:=abs_le.mp (hClose x ⟨ha.1.trans hx.1,hx.2.trans hb.2⟩)
        have h3:=hN x hx
        linarith
      · have h1:=abs_le.mp (hClose (D.b i) hb)
        have h3:=abs_le.mp hB
        exact abs_le.mpr ⟨by linarith,by linarith⟩,
    disjoint:=D.disjoint,total:=by have h:=D.total; linarith}

abbrev BranchUnit:=Icc (0:ℝ) 1
abbrev BranchBCF:=BoundedContinuousFunction BranchUnit ℝ
def branchZero:BranchUnit:=⟨0,by norm_num⟩
def branchExtend (F:BranchBCF):ℝ→ℝ:=F∘Set.projIcc 0 1 (by norm_num)

theorem branchExtend_eq (F:BranchBCF){x:ℝ}(hx:x∈Icc (0:ℝ) 1):
    branchExtend F x=F ⟨x,hx⟩:=by simp [branchExtend,Set.projIcc_of_mem _ hx]

theorem branchExtend_lip {F:BranchBCF}(hF:LipschitzWith 2 F):LipschitzWith 2 (branchExtend F):=by
    simpa [branchExtend] using hF.comp (LipschitzWith.projIcc (by norm_num : (0:ℝ)≤1))

def branchCompactSet (s:ℝ):Set BranchBCF:=
    {F|LipschitzWith 2 F ∧ F branchZero=0 ∧ ∀x:BranchUnit,s*(x:ℝ)≤F x}

theorem branch_compactSet_isCompact {s:ℝ}(hs:0≤s):IsCompact (branchCompactSet s):=by
  haveI : CompactSpace BranchUnit:=isCompact_iff_compactSpace.mp isCompact_Icc
  apply BoundedContinuousFunction.arzela_ascoli₂ (Icc (0:ℝ) 2) isCompact_Icc _ ?_ ?_ ?_
  · have hE:branchCompactSet s={F:BranchBCF|LipschitzWith 2 F}∩
      {F:BranchBCF|F branchZero=0}∩⋂x:BranchUnit,{F:BranchBCF|s*(x:ℝ)≤F x}:=by
      ext F; simp [branchCompactSet, and_assoc]
    rw [hE]
    apply IsClosed.inter _ (isClosed_iInter fun x=>isClosed_le continuous_const (BoundedContinuousFunction.lipschitz_eval_const x).continuous)
    apply IsClosed.inter _ (isClosed_eq (BoundedContinuousFunction.lipschitz_eval_const branchZero).continuous continuous_const)
    have he:{F:BranchBCF|LipschitzWith 2 F}=⋂x:BranchUnit,⋂y:BranchUnit,{F:BranchBCF|dist (F x) (F y)≤2*dist x y}:=by
      ext F; simp only [Set.mem_setOf_eq,mem_iInter,lipschitzWith_iff_dist_le_mul,NNReal.coe_ofNat]
    rw [he]
    exact isClosed_iInter fun x=>isClosed_iInter fun y=>isClosed_le
      ((BoundedContinuousFunction.lipschitz_eval_const x).continuous.dist (BoundedContinuousFunction.lipschitz_eval_const y).continuous) continuous_const
  · intro F x hF
    change 0≤F x∧F x≤2
    have h:=hF.1.dist_le_mul x branchZero
    change dist (F x) (F branchZero)≤(2:ℝ)*dist (x:ℝ) (branchZero:ℝ) at h
    rw [hF.2.1,Real.dist_eq,Real.dist_eq,sub_zero] at h
    change |F x|≤2*|((x:ℝ)-0)| at h
    rw [sub_zero,abs_of_nonneg x.prop.1] at h
    exact ⟨(mul_nonneg hs x.prop.1).trans (hF.2.2 x),(le_abs_self _).trans (h.trans (by linarith [x.prop.2]))⟩
  · apply equicontinuous_of_continuity_modulus (fun z:ℝ=>2*z) (by simpa using (tendsto_const_nhds.mul tendsto_id : Tendsto (fun z:ℝ=>2*z) (𝓝 0) (𝓝 (2*0))))
    intro x y F
    exact F.prop.1.dist_le_mul x y

/-- Uniform positive minimum block length, by actual compactness of
the bounded Lipschitz family and stability of real interval witnesses. -/
theorem actual_branch_uniform {s ε:ℝ}(hs:0≤s)(hs2:s≤2)(hε:0<ε):
    ∃τ:ℝ,0<τ∧τ≤1∧∀f:ℝ→ℝ,LipschitzWith 2 f→f 0=0→
      (∀x∈Icc (0:ℝ) 1,s*x≤f x)→
      ∃D:BranchDecomposition f s ε,∀i,τ≤D.b i-D.a i:=by
  let T:=branchCompactSet s
  have hT:IsCompact T:=branch_compactSet_isCompact hs
  have hEach:∀F:T,Nonempty (BranchDecomposition (branchExtend F.val) s (ε/2)):=by
    intro F
    refine actual_branch_decomposition (branchExtend_lip F.prop.1) ?_ hs hs2 (by positivity) ?_
    · rw [branchExtend_eq _ (show (0:ℝ)∈Icc (0:ℝ) 1 by norm_num)]
      exact F.prop.2.1
    · intro x hx; rw [branchExtend_eq _ hx]; exact F.prop.2.2 ⟨x,hx⟩
  let D:=fun F:T=>Classical.choice (hEach F)
  let V:=fun F:T=>ball F.val (ε*(D F).width/4)
  have hV:∀F:T,IsOpen (V F):=fun _=>isOpen_ball
  have hCover:T⊆⋃F:T,V F:=by
    intro F hF
    refine mem_iUnion.mpr ⟨⟨F,hF⟩,?_⟩
    exact mem_ball_self (by positivity [(D ⟨F,hF⟩).width_pos])
  obtain ⟨S,hS⟩:=hT.elim_finite_subcover V hV hCover
  let τ:=∏F∈S,(D F).width
  have hτ:0<τ:=Finset.prod_pos fun F hF=>(D F).width_pos
  have hτ1:τ≤1:=Finset.prod_le_one₀ (fun F hF=>(D F).width_pos.le) (fun F hF=>(D F).width_le_one)
  refine ⟨τ,hτ,hτ1,?_⟩
  intro f hf hf0 hfLow
  haveI:CompactSpace BranchUnit:=isCompact_iff_compactSpace.mp isCompact_Icc
  let F:BranchBCF:=BoundedContinuousFunction.mkOfCompact ⟨fun x:BranchUnit=>f x,hf.continuous.comp continuous_subtype_val⟩
  have hF:F∈T:=⟨by change LipschitzWith 2 (f∘Subtype.val); simpa using hf.comp (LipschitzWith.subtypeVal (Icc (0:ℝ) 1)),hf0,fun x=>hfLow x x.prop⟩
  obtain ⟨G,hG,hd⟩:=mem_iUnion₂.mp (hS hF)
  have hτG:τ≤(D G).width:=finite_prod_le_member S _ (fun H hH=>(D H).width_pos.le) (fun H hH=>(D H).width_le_one) hG
  have hClose:∀x∈Icc (0:ℝ) 1,|f x-branchExtend G.val x|≤ε*(D G).width/4:=by
    intro x hx
    rw [branchExtend_eq _ hx]
    change dist (F ⟨x,hx⟩) (G.val ⟨x,hx⟩)≤_
    exact (BoundedContinuousFunction.dist_coe_le_dist ⟨x,hx⟩).trans (le_of_lt hd)
  refine ⟨(D G).transfer hε (D G).width_le_length hClose,?_⟩
  exact fun i=>hτG.trans ((D G).width_le_length i)

end
end R532.OS29
