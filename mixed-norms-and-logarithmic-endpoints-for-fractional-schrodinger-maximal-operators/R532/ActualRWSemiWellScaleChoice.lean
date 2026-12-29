module
public import R532.ActualRWSemiWellDensity

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

def rwSemiLevelSize (N d:ℕ)(P:Finset (ℤ×ℤ)):ℝ:=
  rwScale 2 d*(rwSemiParents N d P).card

theorem rwSemiLevelSize_step {N d e H:ℕ}(hde:d≤e)(he:e≤N)(hH:e≤d+H)(P:Finset (ℤ×ℤ)):
    rwSemiLevelSize N e P≤(2:ℝ)^H*rwSemiLevelSize N d P:=by
  have hC:=rwSemiParents_child_bound hde he P
  have hR: ((2:ℝ)^(e-d))*rwScale 2 e=rwScale 2 d:=by
    have H:=rwScale_two_coarse_factor hde
    exact_mod_cast H
  have hP:(2:ℝ)^(e-d)≤(2:ℝ)^H:=pow_le_pow_right₀ (by norm_num) (by omega)
  unfold rwSemiLevelSize
  calc
    _≤rwScale 2 e*((2:ℝ)^(2*(e-d))*(rwSemiParents N d P).card):=
      mul_le_mul_of_nonneg_left hC (rwScale_pos (by norm_num) e).le
    _=(2:ℝ)^(e-d)*rwScale 2 d*(rwSemiParents N d P).card:=by
      rw [two_mul,pow_add,←hR];ring
    _≤_ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP (rwScale_pos (by norm_num) d).le) (Nat.cast_nonneg _)).trans_eq (by ring)

theorem rwSemiLevelSize_first_bound {M H N:ℕ}{E:RWSemiWellSchedule M H}{A:ℝ}
    (D:RWSemiWellPoints M H N E A):
    rwSemiLevelSize N (E.d 1) D.P≤(2:ℝ)^H:=by
  have hD:E.d 1≤H:=by have h:=E.step 0 E.L_pos;simpa only [E.d_zero,zero_add] using h
  have hN:E.d 1≤N:=(E.level_le E.L_pos).trans D.fine
  have hC:=rwSemiParents_unit_bound hN D.P D.box
  have hR:(2:ℝ)^(E.d 1)*rwScale 2 (E.d 1)=1:=by
    have H:=rwScale_total_width (show 1≤(2:ℕ) by norm_num) (E.d 1)
    push_cast at H;rw [mul_comm];exact H
  unfold rwSemiLevelSize
  calc
    _≤rwScale 2 (E.d 1)*(2:ℝ)^(2*(E.d 1)):=mul_le_mul_of_nonneg_left hC (rwScale_pos (by norm_num) _).le
    _=(2:ℝ)^(E.d 1):=by rw [two_mul,pow_add,←mul_assoc,mul_comm (rwScale 2 (E.d 1)),hR,one_mul]
    _≤_:=pow_le_pow_right₀ (by norm_num) hD

theorem RWSemiWellPoints.choose_intermediate {M H N:ℕ}{E:RWSemiWellSchedule M H}{A:ℝ}
    (D:RWSemiWellPoints M H N E A){b:ℝ}(hb:0<b){t:ℤ×ℤ}(hT:D.goodTube t)
    {a:ℝ}(ha:126*(2:ℝ)^(2*H)<a)
    (hRich:a≤(rwFourRichParents D.P D.v (rwScale 2 N) (2^(N-M)) b t).card):
    ∃k:ℕ,1≤k∧k<E.L∧
      126*(2:ℝ)^H*rwSemiLevelSize N (E.d k) D.P<a ∧
      a≤126*(2:ℝ)^(2*H)*rwSemiLevelSize N (E.d k) D.P ∧
      ∀j≤E.L,k<j→ rwSemiLevelSize N (E.d k) D.P≤rwSemiLevelSize N (E.d j) D.P:=by
  let F:=(Finset.Icc 1 E.L).filter (fun k=>126*(2:ℝ)^H*rwSemiLevelSize N (E.d k) D.P<a)
  have hF:F.Nonempty:=by
    refine ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,E.L_pos⟩,?_⟩⟩
    have H:=mul_le_mul_of_nonneg_left (rwSemiLevelSize_first_bound D) (show 0≤126*(2:ℝ)^H by positivity)
    rw [two_mul,pow_add] at ha
    exact (H.trans_eq (by ring)).trans_lt ha
  let k:=F.max' hF
  have hk:k∈F:=Finset.max'_mem F hF
  obtain ⟨hkI,hka⟩:=Finset.mem_filter.mp hk
  obtain ⟨hk0,hkL⟩:=Finset.mem_Icc.mp hkI
  have hk':k<E.L:=by
    apply lt_of_le_of_ne hkL
    intro he
    have hLast:=D.rich_count_upper hb hT
    rw [he,E.d_last] at hka
    have hPos:0≤(2:ℝ)^H*rwSemiLevelSize N M D.P:=by unfold rwSemiLevelSize;have h:=rwScale_pos (show 0<2 by norm_num) M;positivity
    change a≤_ at hRich
    have hRC:=hRich.trans hLast
    change a≤(2:ℝ)^H*rwScale 2 M*((rwSemiParents N M D.P).card:ℝ) at hRC
    unfold rwSemiLevelSize at hka
    unfold rwSemiLevelSize at hPos
    nlinarith only [hka,hRC,hPos]
  have hAfter:∀j≤E.L,k<j→a≤126*(2:ℝ)^H*rwSemiLevelSize N (E.d j) D.P:=by
    intro j hj hkj
    apply le_of_not_gt
    intro h
    have H:F.max' hF ≥j:=Finset.le_max' F j (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega,hj⟩,h⟩)
    exact (not_le_of_gt hkj) H
  have hGap:=E.step k hk'
  have hNext:=E.monotone (show k≤k+1 by omega)
  have hC:=rwSemiLevelSize_step hNext ((E.level_le (show k+1≤E.L by omega)).trans D.fine) hGap D.P
  have hU:=hAfter (k+1) (by omega) (by omega)
  refine ⟨k,hk0,hk',hka,?_,?_⟩
  · have H:=mul_le_mul_of_nonneg_left hC (show 0≤126*(2:ℝ)^H by positivity)
    rw [two_mul,pow_add]
    nlinarith only [hU,H]
  · intro j hj hkj
    have h:=hAfter j hj hkj
    exact le_of_mul_le_mul_left (hka.le.trans h) (by positivity)

theorem RWSemiWellPoints.intermediate_density {M H N:ℕ}{E:RWSemiWellSchedule M H}{A:ℝ}
    (D:RWSemiWellPoints M H N E A)(hA:1≤A){k:ℕ}(hk:k<E.L)
    (hGrow:∀j≤E.L,k<j→ rwSemiLevelSize N (E.d k) D.P≤rwSemiLevelSize N (E.d j) D.P)
    {d:ℕ}(hd:E.d k≤d)(hdM:d≤M)(Q:ℤ×ℤ)(hQ:Q∈rwSemiParents N (E.d k) D.P)(r:ℤ×ℤ):
    rwSemiMass N d D.P D.v r≤A^2*(2:ℝ)^H*(rwScale 2 d/rwScale 2 (E.d k))*rwSemiMass N (E.d k) D.P D.v Q:=by
  let W:=rwWeightTotal D.P D.v
  let w:=rwScale 2 (E.d k)
  let n:=((rwSemiParents N (E.d k) D.P).card:ℝ)
  let mass:=rwSemiMass N (E.d k) D.P D.v Q
  have hW:0<W:=D.total_pos
  have hw:0<w:=rwScale_pos (by norm_num) _
  have hn:0<n:=by dsimp[n];exact_mod_cast Finset.card_pos.mpr (D.parents_nonempty (E.d k))
  have hA':0<A:=zero_lt_one.trans_le hA
  have hMass0:0≤ mass:=rwParentMass_nonnegative D.P D.v D.nonnegative _ Q
  have hMass: W/(A*n)≤ mass:=D.uniformLower k hk.le Q hQ
  have hMass':W≤ mass*(A*n):=(div_le_iff₀ (mul_pos hA' hn)).mp hMass
  -- Select a coarser schedule level at or after k that is within one step.
  obtain ⟨j,hj,hjd,hdr⟩:=E.level_cover hdM
  let l:=max j k
  have hl:l<E.L:=max_lt hj hk
  have hld:E.d l≤d:=by
    dsimp[l]
    rcases le_total j k with h|h
    · rw [max_eq_right h];exact hd
    · rw [max_eq_left h];exact hjd
  have hdl:d≤E.d (l+1):=hdr.trans (E.monotone (Nat.add_le_add_right (le_max_left _ _) _))
  have hScale:=rwScale_two_ratio hld (hdl.trans (E.step l hl))
  have hLk:k≤l:=le_max_right _ _
  have hGrow':rwSemiLevelSize N (E.d k) D.P≤rwSemiLevelSize N (E.d l) D.P:=by
    rcases eq_or_lt_of_le hLk with he|he
    · rw [he]
    · exact hGrow l hl.le he
  let u:=rwScale 2 (E.d l)
  let n':ℝ:=(rwSemiParents N (E.d l) D.P).card
  have hu:0<u:=rwScale_pos (by norm_num) _
  have hn':0<n':=by dsimp[n'];exact_mod_cast Finset.card_pos.mpr (D.parents_nonempty (E.d l))
  have hRatio: w*n≤u*n':=hGrow'
  have hU:A*W/n'≤A^2*(u/w)*mass:=by
    apply (div_le_iff₀ hn').2
    have h₁:=mul_le_mul_of_nonneg_left hMass' hA'.le
    have h₂:=mul_le_mul_of_nonneg_left hRatio (show 0≤A^2*mass/w by
      positivity)
    have hE₁:A^2*mass/w*(w*n)=A*(mass*(A*n)):=by field_simp [hw.ne'] <;> ring
    have hE₂:A^2*mass/w*(u*n')=(A^2*(u/w)*mass)*n':=by ring
    rw [hE₁,hE₂] at h₂
    exact h₁.trans h₂
  have hR:=rwSemiMass_refine hld (hdM.trans D.fine) D.P D.v D.nonnegative r
  have hUpper:=D.uniformUpper_all hA'.le hl.le (rwParent (2^(d-E.d l)) r)
  change _≤A^2*(2:ℝ)^H*(rwScale 2 d/w)*mass
  apply hR.trans (hUpper.trans (hU.trans _))

  have hK:=mul_le_mul_of_nonneg_left hScale (show 0≤A^2*mass/w by positivity)
  change A^2*mass/w*u≤_ at hK
  calc
    _=A^2*mass/w*u:=by ring
    _≤_:=hK
    _=_:=by ring

end
end R532
