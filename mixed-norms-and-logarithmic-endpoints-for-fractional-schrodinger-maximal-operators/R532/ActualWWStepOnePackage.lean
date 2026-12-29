module
public import R532.ActualWWBroadPreparation
public import R532.ActualWWCaseAReceiver
public import R532.ActualWWReferenceGamma

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

/-- Full same-selection Step One. This package does not assume a
near-parallel bound; the only such estimate is derived by the true
coarse incidence recurrence at scale delta(m*b). -/
theorem ww_actual_stepOne_package {m N M:ℕ}{s A C t K β Γc ρ β₀ B L₀ c e u A₀:ℝ}
    {D:NiceConfig (m*N) s A C M}(H:WWUniformGridShade D){b:ℕ}(hb:b ≤ N)
    (hm:3 ≤ m)(hC:0 ≤ C)(hβ:0 ≤ β)(hΓ:0 < Γc)(hβ₀:0 ≤ β₀)(hβ₀1:β₀ ≤ 1)(hB:0 ≤ B)(hL:0 < L₀)(hc:0 < c)
    (hu:0 ≤ u)(hu1:u ≤ 1)(hA:1 ≤ A₀)(hScale:C*delta (m*(N-b)) ≤ 1)
    (hMass:(M:ℝ)*D.P.card ≤ L₀*(wwLeafProduct H.g N:ℝ)*H.P.card)
    (hK':(wwLeafProduct H.g (N-b):ℝ)=(delta (m*(N-b)))^(-u))
    (hKT:wwPointKT (delta (m*N)) t K D.P)
    (hRow:∀p∈D.P,wwRowCoarse ρ (delta (m*N)) β₀ B (D.rows p))
    (hGamma:∀p∈H.P,∀a r:ℝ,delta (m*b) ≤ r → r ≤ 1 → 
      (((wwNodeSet (2^m) (H.S p) (N-b)).filter (fun i:ℕ=>|delta (m*b)*(i:ℝ)-a| ≤ r)).card:ℝ) ≤ Γc*(r/delta (m*b))^β)
    (hLoc:∀p∈H.P,∀q∈wwNodeSet (2^m) (H.S p) (N-b),
      let R:=(H.S p).filter (fun i=>i/(2^m)^(N-b)=q)
      (R.card:ℝ)=(delta (m*(N-b)))^(-u)∧
      ∀a r:ℝ,delta (m*N) ≤ r → r ≤ delta (m*b) → 
        ((R.filter (fun i:ℕ=>|delta (m*N)*(i:ℝ)-a| ≤ r)).card:ℝ) ≤ A₀*(r/delta (m*b))^u*R.card)
    (hRec:∀k:ℕ,0 < k → ∀E:NiceConfig (m*b) 0 1 (C+2) k,
      wwPointKT (delta (m*b)) t K E.P → 
      (∀p∈E.P,wwRowKT (delta (m*b)) β Γc (E.rows p)) → 
      (∀p∈E.P,wwRowCoarse (max ρ (delta (m*b))) (delta (m*b)) β₀ (2*B*L₀*wwStepOneLoss D) (E.rows p)) → 
      c*(delta (m*b))^e*wwIncidenceQuantity (delta (m*b)) t Γc k E.P.card ≤ (E.U.card:ℝ)):
    let n:=m*(N-b)
    let l:=m*b
    let K₀:ℝ:=wwLeafProduct H.g (N-b)
    let J:ℝ:=(2*(C+2)+1)*(2*C+9)
    let A':ℝ:=A₀*J*(2:ℝ)^m
    let Jmass:=L₀*(2*(C+2)+1)*wwStepOneLoss D*(2*C+9)*J*
      (2*((Nat.log 2 H.P.card:ℝ)+1)*(2*(2*m+1):ℝ)^(N-b+1))
    ∃k:ℕ,0 < k∧K₀ ≤ J*k∧(k:ℝ) ≤ K₀ ∧
    ∃Y:GridPoint → Finset TubeLabel,(∀p∈H.P,Y p⊆H.rows p)∧
    ∃G:WWGlobalCellFrame l n m (N-b+1) k H.P Y u A' C,
      (M:ℝ)*D.P.card ≤ Jmass*∑p∈H.P,((G.Z p).card:ℝ)∧
      (∀q:GridPoint,∀v:TubeLabel,
        ((H.P.filter (fun p=>coarseLabel l p=q∧∃T∈Y p,localTube n l q T=v)).card:ℝ) ≤ 
        wwStepOneColumnLoss D/(c*(delta l)^e)*Real.sqrt (Γc*wwStepOneLoss D/((H.coarseCard b:ℝ)*(delta l)^t)))∧
      (M:ℝ) ≤ L₀*K₀*(H.coarseCard b:ℝ):=by
  intro n l K₀ J A' Jmass
  have hP0:0 < (D.P.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr D.P_pos
  have hP:(H.P.card:ℝ) ≤ D.P.card:=by exact_mod_cast Finset.card_le_card H.P_sub
  have hKp:0 < K₀:=by dsimp[K₀];exact_mod_cast wwLeafProduct_pos H.g (N-b)
  have hLeaf0:0 ≤ (wwLeafProduct H.g N:ℝ):=Nat.cast_nonneg _
  have hMret:(M:ℝ) ≤ L₀*wwLeafProduct H.g N:=
    (mul_le_mul_iff_of_pos_right hP0).mp (hMass.trans (mul_le_mul_of_nonneg_left hP (mul_nonneg hL.le hLeaf0)))
  obtain ⟨Y,hY,hYm,hYb,hYmult⟩:=ww_actual_step_one_lift H hb hC hβ hΓ hβ₀ hβ₀1 hB hL.le hc hMret hKT hRow hGamma hRec
  obtain ⟨k,hk,hkLo,hkHi,Y',hY',G,hGmass⟩:=
    ww_actual_stepOne_frame H hb hm hC hu hu1 hA hKp (show 1 ≤ 2*(C+2)+1 by linarith) hScale rfl
      (by intro p hp q hq;have HH:=hLoc p hp q hq;rw[←hK'] at HH;exact HH)
      Y hY hYb
  have hMco:(M:ℝ) ≤ L₀*K₀*(H.coarseCard b:ℝ):=by
    have he:K₀*(H.coarseCard b:ℝ)=(wwLeafProduct H.g N:ℝ):=by
      dsimp[K₀]
      exact_mod_cast ((Nat.mul_comm _ _).trans (H.coarse_mass hb).symm)
    exact hMret.trans_eq (by rw[mul_assoc,he])
  refine ⟨k,hk,hkLo,hkHi,Y',fun p hp=>(hY' p hp).trans (hY p hp),G,?_,?_,hMco⟩
  · have hLpoly:0 ≤ 2*(C+2)+1:=by linarith
    have hStep:0 ≤ wwStepOneLoss D:=by unfold wwStepOneLoss;positivity
    calc
      _ ≤ L₀*(wwLeafProduct H.g N:ℝ)*H.P.card:=hMass
      _ ≤ L₀*((2*(C+2)+1)*wwStepOneLoss D*(∑p∈H.P,((Y p).card:ℝ))):=by simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hYm hL.le)
      _ = (L₀*(2*(C+2)+1)*wwStepOneLoss D)*(∑p∈H.P,((Y p).card:ℝ)) := by ring
      _ ≤ Jmass*∑p∈H.P,((G.Z p).card:ℝ):= (mul_le_mul_of_nonneg_left hGmass (mul_nonneg (mul_nonneg hL.le hLpoly) hStep)).trans_eq (by dsimp[Jmass,J];ring)
  · intro q v
    apply le_trans _ (hYmult q v)
    have hSub:(H.P.filter (fun p=>coarseLabel l p=q∧∃T∈Y' p,localTube n l q T=v))⊆
        H.P.filter (fun p=>coarseLabel l p=q∧∃T∈Y p,localTube n l q T=v):=by
      intro p hp
      obtain ⟨hp',hQ,T,hT,hTv⟩:=Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hp',hQ,T,hY' p hp' hT,hTv⟩
    exact_mod_cast Finset.card_le_card hSub

end
end R532.OS29
