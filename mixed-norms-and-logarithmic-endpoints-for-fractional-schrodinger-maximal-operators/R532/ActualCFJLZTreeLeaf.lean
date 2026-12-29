module
public import R532.ActualCFJLZTreeExceptionalLeaf

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 2000000

theorem CFJLZTree.H_eq_nat (T:CFJLZTree):T.H=(T.branching^T.depth:ℕ):=by
  simp [CFJLZTree.H]

theorem grid_freq_leaf_card {ι:Type*}(D:CFJLZTreeData ι)(freq:ι→ℝ)(m:ι→ℤ)
    (hg:∀i∈D.S,freq i=(m i:ℝ)/D.T.H)
    (hi:∀i∈D.S,freq i∈D.T.interval 0 (D.leaf i))(k:ℕ):
    ((D.active 0 k).image freq).card≤4:=by
  let B:ℤ:= -(2:ℤ)*(D.T.branching^D.T.depth:ℕ)+4*(k:ℤ)
  let s:Finset ℤ:=Finset.Ico B (B+4)
  have hcard:s.card=4:=by simp [s]
  have hsub:(D.active 0 k).image freq⊆s.image (fun z:ℤ=>(z:ℝ)/D.T.H):=by
    intro ν hν
    obtain ⟨i,hact,rfl⟩:=Finset.mem_image.mp hν
    have hiS:i∈D.S:=(Finset.mem_filter.mp hact).1
    have hiB:D.leaf i∈D.T.block 0 k:=(Finset.mem_filter.mp hact).2
    change k*D.T.branching^0 ≤ D.leaf i ∧ D.leaf i < (k+1)*D.T.branching^0 at hiB
    simp only [pow_zero,mul_one] at hiB
    have hki:D.leaf i=k:=by omega
    have hz:=hi i hiS
    rw [hki,hg i hiS] at hz
    have hLo:(-(2:ℝ)*D.T.H+4*(k:ℝ))≤(m i:ℝ):=by
      have := hz.1
      change -2+4*(k:ℝ)/D.T.scale 0 ≤ (m i:ℝ)/D.T.H at this
      rw [D.T.scale_zero] at this
      have hh:=(le_div_iff₀ D.T.H_pos).1 this
      convert hh using 1 <;> field_simp [D.T.H_pos.ne'] <;> ring
    have hHi:(m i:ℝ) < -(2:ℝ)*D.T.H+4*(k:ℝ)+4:=by
      have := hz.2
      change (m i:ℝ)/D.T.H < -2+4*((k:ℝ)+1)/D.T.scale 0 at this
      rw [D.T.scale_zero] at this
      have hh:=(div_lt_iff₀ D.T.H_pos).1 this
      convert hh using 1 <;> field_simp [D.T.H_pos.ne'] <;> ring
    refine Finset.mem_image.mpr ⟨m i,?_,(hg i hiS).symm⟩
    rw [Finset.mem_Ico]
    constructor
    · exact_mod_cast (show (B:ℝ) ≤ (m i:ℝ) from by simpa [B,D.T.H_eq_nat] using hLo)
    · exact_mod_cast (show (m i:ℝ)<(B:ℝ)+4 from by simpa [B,D.T.H_eq_nat] using hHi)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq hcard)

theorem actual_CFJLZ_tree_leaf {κ Nbound M C R:ℝ}(hκ:0<κ)(hM:0≤M)(hNb:0≤Nbound)
    (hC:0≤C){N:ℕ}(hN:1<N):
    ∃H₀ D₀:ℝ,1<H₀ ∧ 0≤D₀ ∧
      ∀{ι:Type*}{D:CFJLZTreeData ι}{φ:ℝ→ℝ}{K:ℝ}(P:CFJLZPhysicalData D φ K M Nbound R N)
        (hκeq:D.κ=κ)(hH:H₀≤D.T.H)
        (m:ι→ℤ)(hg:∀i∈D.S,P.freq i=(m i:ℝ)/D.T.H)
        (hinj:∀i∈D.S,∀j∈D.S,P.freq i=P.freq j→P.intercept i=P.intercept j→i=j)
        (hF:∀i∈D.S,∀x,‖D.F i x‖≤C*Real.sqrt (P.W*D.p i)/D.T.H*leafTimeDecay K x*D.w i x)
        {k:ℕ}(hk:k<D.T.nodeCount 0),
      D.energy 0 k≤ENNReal.ofReal (D₀*(K/D.T.H)^10*∑i∈D.active 0 k,D.p i):=by
  obtain ⟨H₀,Db,hH₀,hDb,hcut⟩:=actual_massCutoff_weight (show 0≤1+2*Nbound by linarith) hκ hM (by omega : 0<N)
  let C':ℝ:=C^2*4*tubeRowBound N
  have hC':0≤C':=by dsimp [C']; positivity [tubeRowBound_nonneg N]
  let D₀:=Db^2*C'^3*(lineDecayMass N*lineDecayMass 6)
  refine ⟨H₀,D₀,hH₀,by dsimp [D₀]; positivity [lineDecayMass_nonneg N,lineDecayMass_nonneg 6],?_⟩
  intro ι D φ K P hκeq hH m hg hinj hF k hk
  by_cases hact:(D.active 0 k).Nonempty
  · let S:=D.active 0 k
    let F:Packet:=∑i∈S,D.F i
    have hmass:∀x,D.mass 0 k x=∑i∈S,D.p i*tubeWeight P.W (deriv φ (P.freq i)) ((P.intercept i:ℝ)*P.W) N x:=by
      intro x
      change ∑i∈S,D.p i*D.w i x=_
      apply Finset.sum_congr rfl
      intro i hi
      rw [P.hw i (Finset.mem_filter.mp hi).1,mul_comm P.W]
    have hpos:∀x,0<D.mass 0 k x:=fun x=>(P.node_mass_pos 0 k hact x).1
    have hwp:∀x,0<D.weight 0 k x:=fun x=>(P.node_mass_pos 0 k hact x).2
    have hh:∀x,‖F x‖^2≤C'*(P.W/D.T.H^2)*(leafTimeDecay K x)^2*(D.mass 0 k x):=by
      intro x
      rw [hmass]
      exact leaf_synthesis_bound S D.F D.p P.freq P.intercept (deriv φ) P.W_pos P.H_pos hC hN
        (fun i hi=>(P.hp i (Finset.mem_filter.mp hi).1).le) (grid_freq_leaf_card D P.freq m hg P.hfreq k)
        (fun i hi j hj=>hinj i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1)
        (fun i hi x=>by rw [←mul_comm P.W,←P.hw i (Finset.mem_filter.mp hi).1]; exact hF i (Finset.mem_filter.mp hi).1 x) x
    have hmassEq:D.mass 0 k = fun x=>∑i∈S,D.p i*tubeWeight P.W (deriv φ (P.freq i)) ((P.intercept i:ℝ)*P.W) N x:=funext hmass
    have hleaf:=weightedSix_leaf_mass S D.p (fun i=>deriv φ (P.freq i)) (fun i=>(P.intercept i:ℝ)*P.W) F
      P.W_pos P.H_pos P.K_pos hC' hN (fun i hi=>(P.hp i (Finset.mem_filter.mp hi).1).le)
      P.hW (fun x=>by rw [←hmass]; exact hpos x) (fun x=>by rw [←hmass]; exact hh x)
    have hcm:∀x,‖D.χ 0 k x‖^3*D.mass 0 k x≤Db*D.weight 0 k x:=by
      intro x
      rw [CFJLZTreeData.χ,hκeq,D.weight_eq_min]
      exact hcut (D.mass 0 k) (D.slope (D.T.center 0 k)) (D.T.scale 0) D.T.H (D.cap 0) (D.T.scale_pos 0)
        hH (D.T.scale_le_H 0) (P.hcap 0 (Nat.zero_le _)) (P.node_mass_measurable 0 k).1
        (fun z=>⟨(hpos z).le,(P.node_mass_bounds 0 k z).2.2⟩)
        (P.node_slope_comparable (Nat.zero_le _) hk (subset_refl _)).1 x
    have he:(D.Y 0 k:Plane→ℂ)=fun x=>D.χ 0 k x*F x:=by
      funext x; rw [CFJLZTreeData.Y,D.cut_apply]
    unfold CFJLZTreeData.energy
    rw [he]
    apply (weightedSix_cutoff_le _ _ _ _ (zero_le_one.trans hDb) hpos hwp hcm F.continuous.measurable
      (P.node_mass_measurable 0 k).1).trans
    rw [hmassEq]
    apply (mul_le_mul_right hleaf _).trans_eq
    rw [←ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    unfold D₀
    ring
  · rw [D.energy_inactive _ _ (Finset.not_nonempty_iff_eq_empty.mp hact)]
    exact zero_le

end
end R532.Decoupling
