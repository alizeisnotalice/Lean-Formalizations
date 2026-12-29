module
public import R532.ActualRWMultiScaleReference

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 3000000

/-- Reversed scale list: head is the finest block, so one step of
the actual two-scale theorem has exactly the index total L + m. -/
def rwMultiTotal : List ℕ→ℕ
  | []=>0
  | m::L=>rwMultiTotal L+m

def rwMultiSuffix (L:List ℕ)(j:ℕ):ℕ:=(L.take j).sum

def rwMultiBlock (L:List ℕ)(j:ℕ):ℕ:=L.getD j 0

def rwMultiParent (P:Finset GridPoint)(L:List ℕ)(j:ℕ):Finset GridPoint:=
    P.image (coarseLabel (rwMultiSuffix L (j+1)))

def rwMultiLocal (P:Finset GridPoint)(L:List ℕ)(j:ℕ)(q:GridPoint):Finset GridPoint:=
    (pointFiber (rwMultiBlock L j) (P.image (coarseLabel (rwMultiSuffix L j))) q).image (localLabel (rwMultiBlock L j))

theorem rwMultiTotal_eq_sum (L:List ℕ):rwMultiTotal L=L.sum:=by
  induction L with
  |nil=>rfl
  |cons m L ih=>simp [rwMultiTotal,ih,Nat.add_comm]

theorem rwMultiSuffix_cons (m:ℕ)(L:List ℕ)(j:ℕ):
    rwMultiSuffix (m::L) (j+1)=m+rwMultiSuffix L j:=by
  simp [rwMultiSuffix]

theorem rwMultiParent_head (P:Finset GridPoint)(m:ℕ)(L:List ℕ):
    rwMultiParent P (m::L) 0=P.image (coarseLabel m):=by
  simp [rwMultiParent,rwMultiSuffix]

theorem rwMultiLocal_head (P:Finset GridPoint)(m:ℕ)(L:List ℕ)(q:GridPoint):
    rwMultiLocal P (m::L) 0 q=(pointFiber m P q).image (localLabel m):=by
  have h:P.image (coarseLabel 0)=P:=by
    have he:coarseLabel 0=id:=funext rwMulti_coarse_zero
    simp [he]
  simp [rwMultiLocal,rwMultiSuffix,rwMultiBlock,h]

theorem rwMultiParent_tail (P:Finset GridPoint)(m:ℕ)(L:List ℕ)(j:ℕ):
    rwMultiParent P (m::L) (j+1)=rwMultiParent (P.image (coarseLabel m)) L j:=by
  unfold rwMultiParent
  rw [rwMultiSuffix_cons,rwMulti_coarse_image]

theorem rwMultiLocal_tail (P:Finset GridPoint)(m:ℕ)(L:List ℕ)(j:ℕ)(q:GridPoint):
    rwMultiLocal P (m::L) (j+1) q=rwMultiLocal (P.image (coarseLabel m)) L j q:=by
  simp only [rwMultiLocal,rwMultiSuffix_cons,rwMultiBlock,List.getD_cons_succ,rwMulti_coarse_image]

def rwMultiLoss (K:ℝ): ℕ→ℝ→ℝ
  | 0,L=>L
  | j+1,L=>rwMultiLoss K j (2*L*K^3)*(2*L*K^5)

theorem rwMultiLoss_ge_one {K L:ℝ}(hK:4≤K)(hL:1≤L)(j:ℕ):
    1≤rwMultiLoss K j L:=by
  induction j generalizing L with
  |zero=>exact hL
  |succ j ih=>
    rw [rwMultiLoss]
    have hK1:1≤K:=by linarith
    have h1:(1:ℝ)≤2*L*K^3:=one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hK1)
    have h2:(1:ℝ)≤2*L*K^5:=one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hK1)
    exact one_le_mul_of_one_le_of_one_le (ih h1) h2

theorem rwMultiLoss_tail_le {K L:ℝ}(hK:4≤K)(hL:1≤L)(j:ℕ):
    rwMultiLoss K j (2*L*K^3)≤rwMultiLoss K (j+1) L:=by
  rw [rwMultiLoss]
  have hK1:1≤K:=by linarith
  have h1:(1:ℝ)≤2*L*K^3:=one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hK1)
  have h2:(1:ℝ)≤2*L*K^5:=one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hK1)
  exact le_mul_of_one_le_right ((rwMultiLoss_ge_one hK h1 j).trans' zero_le_one) h2

theorem rwMultiLoss_head_le {K L:ℝ}(hK:4≤K)(hL:1≤L)(j:ℕ):
    2*L*K^5≤rwMultiLoss K (j+1) L:=by
  rw [rwMultiLoss]
  have hK1:1≤K:=by linarith
  have h1:(1:ℝ)≤2*L*K^3:=one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hK1)
  have h2:(1:ℝ)≤2*L*K^5:=one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hK1)
  exact le_mul_of_one_le_left (zero_le_one.trans h2) (rwMultiLoss_ge_one hK h1 j)

theorem rwMulti_nice_ratio_ge_one {n M:ℕ}{s A C:ℝ}(hM:0<M)
    (D:NiceConfig n s A C M):1≤(D.U.card:ℝ)/M:=by
  obtain ⟨p,hp⟩:=D.P_pos
  have h: M≤D.U.card:=by
    exact (D.row_card p hp).symm.le.trans (Finset.card_le_card (D.row_sub p hp))
  exact (le_div_iff₀ (by exact_mod_cast hM : 0<(M:ℝ))).2 (by simpa only [one_mul] using (Nat.cast_le.mpr h : (M:ℝ)≤D.U.card))

/-- Exact common retained point family, actual localized tube families
at every block, all parent choices, and their simultaneous product ratio.
The reference uniformity is only used to control real point loss. -/
structure RWMultiResult (L:List ℕ){M:ℕ}{s A C K B:ℝ}
    (D:NiceConfig (rwMultiTotal L) s A C M)(P₀:Finset GridPoint) where
  P : Finset GridPoint
  pos : P.Nonempty
  sub : P⊆D.P
  mass : (P₀.card:ℝ)≤rwMultiLoss K L.length B*P.card
  ratio : ℕ→ℝ
  ratio_one : ∀j<L.length,1≤ratio j
  local_data : ∀j<L.length,∀q∈rwMultiParent P L j,
    ((rwMultiLocal P₀ L j q).card:ℝ)≤rwMultiLoss K L.length B*(rwMultiLocal P L j q).card ∧
      ∃M':ℕ,0<M'∧∃A' C':ℝ,A'≤A*K^(7*L.length)∧C'≤C+4*L.length∧
      ∃E:NiceConfig (rwMultiBlock L j) s A' C' M',
        E.P=rwMultiLocal P L j q ∧ (E.U.card:ℝ)/M'≤ratio j
  product : ∏j∈Finset.range L.length,ratio j ≤ K^(7*L.length)*((D.U.card:ℝ)/M)

end
end R532.OS29
