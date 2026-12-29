module
public import R532.ActualWWCaseAScalar

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- Case A for the actual same globally selected physical frames,
the true original row mass and the actual near-parallel segment
count from the smaller-scale recurrence. -/
theorem ww_actual_caseA_receiver {l n w N k M:ℕ}{P:Finset GridPoint}{Y:GridPoint → Finset TubeLabel}{s A C η L ν c₀ t:ℝ}
    {G:WWGlobalCellFrame l n w N k P Y s A C}{B:Finset (wwPhysicalCells n P Y)}
    (H:WWGlobalTaggedFrame G B η L ν c₀ t)(I:Finset (WWBroadIndex G B))(hI:∀i∈I,(H.F i).tag=0)
    {D:NiceConfig (l+n) 0 1 C M}(hM:0 < M)(hP:P⊆D.P)(hY:∀p∈P,Y p⊆D.rows p)
    (hC:0 ≤ C)(hs:0 ≤ s)(ht:0 ≤ t)(ht2:t ≤ 2)(hL:0 ≤ L)
    {Γ Γc Mc K₀ L₀ L₁ Jc Jmass c e:ℝ}
    (hΓ:0 < Γ)(hΓc:0 ≤ Γc)(hMc:0 < Mc)(hc:0 < c)(hL₀:0 ≤ L₀)(hL₁:0 ≤ L₁)(hJc:0 ≤ Jc)(hJmass:0 ≤ Jmass)
    (hK:K₀=(delta n)^(-s))(hMret:(M:ℝ) ≤ L₀*K₀*Mc)
    (hMass: (M:ℝ)*D.P.card ≤ Jmass*∑i∈I,H.weight i)
    (hMult:∀q:GridPoint,∀v:TubeLabel,
      ((P.filter (fun p=>coarseLabel l p=q ∧ ∃T∈Y p,localTube n l q T=v)).card:ℝ)  ≤ 
      Jc/(c*(delta l)^e)*Real.sqrt (Γc*L₁/(Mc*(delta l)^t))):
    c*(delta l)^e*wwIncidenceQuantity (delta (l+n)) t Γ M D.P.card  ≤ 
      (Jmass*(49*(11+4*C))*Jc*L*(2:ℝ)^w*Real.sqrt ((Γc/Γ)*L₁*L₀))*(D.U.card:ℝ):=by
  let μ:=Jc/(c*(delta l)^e)*Real.sqrt (Γc*L₁/(Mc*(delta l)^t))
  have hμ:0 ≤ μ:=mul_nonneg (div_nonneg hJc (mul_pos hc (Real.rpow_pos_of_pos (delta_pos _) _)).le) (Real.sqrt_nonneg _)
  have hCm:0 ≤ 49*(11+4*C):=by positivity
  have hBound:=ww_actual_local_segment_multiplicity l n hC hμ P Y
    (fun p hp T hT=>by rw[Nat.add_comm];exact D.row_inc p (hP hp) T (hY p hp hT))
    (by intro q v;exact hMult q v)
  have hU:P.biUnion Y⊆D.U:=by
    intro T hT;obtain ⟨p,hp,hT⟩:=Finset.mem_biUnion.mp hT
    exact D.row_sub p (hP hp) (hY p hp hT)
  have hMass':(M:ℝ)*D.P.card ≤ Jmass*(49*(11+4*C)*μ)*L*(delta (n+w))^((s-t)/2)*(D.U.card:ℝ):=by
    have hA:=ww_actual_caseA_mass H hL (mul_nonneg hCm hμ) hBound I hI
    have H':=hMass.trans (mul_le_mul_of_nonneg_left hA hJmass)
    calc
      _ ≤ _:=H'
      _ ≤ _:=by
        rw[show Jmass*(49*(11+4*C)*μ*L*(delta (n+w))^((s-t)/2)*((P.biUnion Y).card:ℝ))=
            Jmass*(49*(11+4*C)*μ)*L*(delta (n+w))^((s-t)/2)*((P.biUnion Y).card:ℝ) by ring]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hU)
          (mul_nonneg (mul_nonneg (mul_nonneg hJmass (mul_nonneg hCm hμ)) hL) (Real.rpow_nonneg (delta_pos _).le _))
  have hMesh:delta (n+w)=delta n/(2:ℝ)^w:=ww_padded_delta n w
  rw[delta_add l n]
  apply ww_actual_caseA_scalar (delta_pos l) (delta_pos n) (delta_pos (n+w)) hs ht ht2 hΓ hΓc
    (by exact_mod_cast hM) (Nat.cast_nonneg _) hMc hL₀ hL₁ hJc hL hJmass hCm hc (Nat.cast_nonneg _)
    hK hMret w hMesh
  dsimp[μ] at hMass'
  exact hMass'.trans_eq (by ring)

end
end R532.OS29
