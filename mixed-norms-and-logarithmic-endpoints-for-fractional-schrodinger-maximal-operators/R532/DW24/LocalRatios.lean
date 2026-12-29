module
public import R532.DW24.HighSuffix
public import R532.OS29.BranchMultiple

@[expose] public section
namespace R532.OS29
open Set Filter Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

def DWNiceLocal (s₀ ε a c:ℝ)(C₀ N₀:ℕ):Prop:=
    ∀n ≥ N₀,∀s t A C:ℝ,s₀  ≤  s  →  s  ≤  1  →  0  ≤  t  →  t  ≤  2  → 
      1  ≤  A  →  A  ≤  (delta n)^(-a)  →  C+2  ≤  C₀  → 
      ∀M:ℕ,0  <  M  →  ∀D:NiceConfig n s A C M,
      pointNC (delta n) t ((delta n)^(-a)) D.P  → 
      c*(delta n)^(-min t (min ((s+t)/2) 1)+ε)  ≤  (D.U.card:ℝ)/M

theorem dw_schedule_parent {ι:Type*}{a b:ι → ℕ}{G:Finset ι}{m:ℕ}
    (S:BranchSchedule a b G m)(T:ℕ)(P:Finset GridPoint){i:ι}(hi:i∈G)
    (hab:a i ≤ b i)(hb:b i ≤ m):
    rwMultiParent P (S.L.map (T*·)) (S.index i)=branchNodes T m P (a i):=by
  unfold rwMultiParent
  rw [branch_schedule_parent_suffix S T hi hab hb,branch_nodes_eq]

theorem dw_schedule_local {ι:Type*}{a b:ι → ℕ}{G:Finset ι}{m:ℕ}
    (S:BranchSchedule a b G m)(T:ℕ)(P:Finset GridPoint){i:ι}(hi:i∈G)(q:GridPoint):
    rwMultiLocal P (S.L.map (T*·)) (S.index i) q=branchLocal T m P (a i) (b i) q:=by
  unfold rwMultiLocal
  rw [branch_schedule_width S T hi,branch_schedule_suffix S T hi,branch_local_eq,branch_nodes_eq]

theorem dw_schedule_uniform {ι:Type*}{a b:ι → ℕ}{G:Finset ι}{m:ℕ}
    (S:BranchSchedule a b G m)(T:ℕ)(P:Finset GridPoint)(hU:∀k ≤ m,branchUniformAt P (T*k)):
    ∀j ≤ (S.L.map (T*·)).length,rwMultiUniform P (rwMultiSuffix (S.L.map (T*·)) j):=by
  intro j hj
  unfold rwMultiSuffix
  rw [list_weight_take]
  apply hU
  have h:=List.sum_take_add_sum_drop S.L j
  rw [S.total] at h
  omega

/-- Actual local ratios at all selected threshold bins, from one
common true recursive refinement. The local RW input is its actual
separately verified uniform incidence theorem. -/
theorem actual_dw_local_ratios {ι:Type*}{T m M l:ℕ}{s₀ s ε ε' a₀ c K C:ℝ}{C₀ N₀:ℕ}
    (hT:0 < T)(hs₀:0 < s₀)(hs:s₀ ≤ s)(hs1:s ≤ 1)(hK:4 ≤ K)(hM:0 < M)
    {P:Finset GridPoint}(hP:P.Nonempty)(hU:∀j ≤ m,branchUniformAt P (T*j))
    {G:Finset ι}{a b:ι → ℕ}(S:BranchSchedule a b G m)(hLen:S.L.length ≤ l)
    (hInt:∀i∈G,a i < b i ∧ b i ≤ m)(v:ι → ℝ)(hv:∀i∈G,0 ≤ v i ∧ v i ≤ 2)
    (hLower:∀i∈G,∀j,a i ≤ j → j ≤ b i → v i*((j:ℝ)-a i) ≤ dwProfile T m P j-dwProfile T m P (a i))
    (hc:0 < c)(hRW:DWNiceLocal s₀ ε a₀ c C₀ N₀)
    (hExp:∀i∈G,(s+v i)/2-ε' ≤ min (v i) (min ((s+v i)/2) 1)-ε)
    (hN:∀i∈G,N₀ ≤ T*(b i-a i))(hGeom:25*((2:ℝ)^T)^2 ≤ K)
    (hLoss:∀i∈G,K^(branchFixedLoss l) ≤ (delta (T*(b i-a i)))^(-a₀))
    (hC:C+4*l+2 ≤ C₀)
    (D:NiceConfig (rwMultiTotal (S.L.map (T*·))) s K C M)(hDP:D.P=P)
    (W:RWMultiResult (K:=K) (B:=1) (S.L.map (T*·)) D P):
    ∀i∈G,c*(delta (T*(b i-a i)))^(-(s+v i)/2+ε') ≤ W.ratio (S.index i):=by
  intro i hi
  let L:=S.L.map (T*·)
  let j:=S.index i
  let n:=T*(b i-a i)
  let Epow:=branchFixedLoss l
  have hK1:1 ≤ K:=by linarith
  have hK0:0 < K:=by linarith
  have hWsub:W.P ⊆ P:=Eq.mp (congrArg (fun Q=>W.P ⊆ Q) hDP) W.sub
  have hj:j < L.length:=by simpa [L,j] using S.index_lt i hi
  have hLlen:L.length ≤ l:=by simpa [L] using hLen
  have hnEq:rwMultiBlock L j=n:=branch_schedule_width S T hi
  obtain ⟨q,hq⟩:=W.pos.image (coarseLabel (rwMultiSuffix L (j+1)))
  have hq':q∈rwMultiParent W.P L j:=hq
  have hqP:q∈rwMultiParent P L j:=Finset.image_subset_image hWsub hq
  rw [dw_schedule_parent S T P hi (hInt i hi).1.le (hInt i hi).2] at hqP
  obtain ⟨hMass,M',hM',A',C',hA',hC',E,hEP,hRatio⟩:=W.local_data j hj q hq'
  let E₀:=E.castDepth hnEq
  have hEP₀:E₀.P=rwMultiLocal W.P L j q:=by rw [NiceConfig.castDepth_P,hEP]
  have hSub:E₀.P ⊆ branchLocal T m P (a i) (b i) q:=by
    rw [hEP₀,←dw_schedule_local S T P hi q]
    exact Finset.image_subset_image (Finset.filter_subset_filter _ (Finset.image_subset_image hWsub))
  have hRefMass:((branchLocal T m P (a i) (b i) q).card:ℝ) ≤ K^(10*(l+1)^2)*E₀.P.card:=by
    rw [←dw_schedule_local S T P hi q,hEP₀]
    exact hMass.trans (mul_le_mul_of_nonneg_right (branch_rw_loss_fixed hK hLlen) (by positivity))
  have hNC:=dwLocal_density hT (hInt i hi).1 (hInt i hi).2 hP hU hqP (hv i hi).1 (hv i hi).2 (hLower i hi)
  have hNC':pointNC (delta n) (v i) ((delta n)^(-a₀)) E₀.P:=by
    have hh:=pointNC_subset hSub (show 0 ≤ 25*((2:ℝ)^T)^2 by positivity)
      (fun r hr=>(delta_pos n).le.trans hr) hRefMass hNC
    apply pointNC_enlarge (delta_pos _) _ hh
    calc
      _  ≤  K*K^(10*(l+1)^2):=mul_le_mul_of_nonneg_right hGeom (by positivity)
      _ = K^(1+10*(l+1)^2):=by rw [pow_add,pow_one]
      _  ≤  K^Epow:=pow_le_pow_right₀ hK1 (by dsimp [Epow,branchFixedLoss];omega)
      _  ≤  _:=hLoss i hi
  have hAδ:A' ≤ (delta n)^(-a₀):=by
    calc
      _  ≤  K*K^(7*L.length):=hA'
      _ = K^(1+7*L.length):=by rw [pow_add,pow_one]
      _  ≤  K^Epow:=pow_le_pow_right₀ hK1 (by dsimp [Epow,branchFixedLoss];omega)
      _  ≤  _:=hLoss i hi
  have hCδ:C'+2 ≤ C₀:=by
    have hh:(L.length:ℝ) ≤ l:=by exact_mod_cast hLlen
    linarith only [hC,hC',hh]
  have hA1:1 ≤ (delta n)^(-a₀):=(one_le_pow₀ hK1 : 1 ≤ K^Epow).trans (hLoss i hi)
  let E₁:=E₀.enlarge hAδ
  have hR:=hRW n (hN i hi) s (v i) ((delta n)^(-a₀)) C' hs hs1 (hv i hi).1 (hv i hi).2 hA1 le_rfl hCδ M' hM' E₁ hNC'
  change _ ≤ (E₀.U.card:ℝ)/M' at hR
  rw [NiceConfig.castDepth_U] at hR
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (delta_pos _) (delta_le_one _) (by linarith only [hExp i hi]))
    hc.le).trans (hR.trans hRatio)

end
end R532.OS29
