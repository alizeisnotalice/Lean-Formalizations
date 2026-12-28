module

public import R543.ActualFiniteType
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

def normalJet {d:ℕ}(γ:ℝ→EVec d)(a b:ℝ)(θ:EVec d)(j:ℕ)(t:ℝ):ℝ :=
  ⟪θ,curveJet γ a b (j+1) t⟫

theorem normalJet_continuous {d k j:ℕ}(γ:ℝ→EVec d){a b:ℝ}(hγ:finiteTypeCurve γ a b k)
    (hj:j+1≤k)(θ:EVec d):ContinuousOn (normalJet γ a b θ j) (Icc a b) :=
  continuousOn_const.inner (curveJet_continuousOn γ hγ.1 hγ.2.1 hj)

theorem normalJet_hasDerivAt {d k j:ℕ}(γ:ℝ→EVec d){a b:ℝ}(hγ:finiteTypeCurve γ a b k)
    (hj:j+1<k)(θ:EVec d){x:ℝ}(hx:x∈Ioo a b):
    HasDerivAt (normalJet γ a b θ j) (normalJet γ a b θ (j+1) x) x :=by
  unfold normalJet
  simpa [Nat.add_assoc] using (hasDerivAt_const x θ).inner ℝ (curveJet_hasDerivAt γ hγ.1 hγ.2.1 hj hx)

theorem uniform_jet_modulus {d k:ℕ}(γ:ℝ→EVec d){a b:ℝ}(hγ:finiteTypeCurve γ a b k)
    {ε:ℝ}(hε:0<ε):
    ∃r>0,∀x∈Icc a b,∀y∈Icc a b,dist x y<r →∀i:Fin k,
      ‖curveJet γ a b (i.val+1) x-curveJet γ a b (i.val+1) y‖<ε :=by
  let f (x:ℝ)(i:Fin k):EVec d:=curveJet γ a b (i.val+1) x
  have hcont:ContinuousOn f (Icc a b):=continuousOn_pi.2 (fun i=>curveJet_continuousOn γ hγ.1 hγ.2.1 (by omega))
  have hUC:=isCompact_Icc.uniformContinuousOn_of_continuous hcont
  obtain ⟨r,hr,hR⟩:=Metric.uniformContinuousOn_iff.mp hUC ε hε
  refine ⟨r,hr,?_⟩
  intro x hx y hy hxy i
  exact (dist_le_pi_dist (f x) (f y) i).trans_lt (hR x hx y hy hxy)

theorem sublevel_uniform_radius_gap {N j:ℕ}(hN:0<N)(hj:j≤N){c v L:ℝ}
    (hc:0<c)(hv:0<v)(hv1:v≤1)(hvc:v<c/2)(hL:0<L)
    (hL1:2/L≤1)(hL2:2/L<c/2):
    (2/(L*v^(1/(N:ℝ))))^j*v<c :=by
  by_cases hj0:j=0
  · simp [hj0];linarith
  · have hn:0<(N:ℝ):=by exact_mod_cast hN
    have hjp:0<j:=Nat.pos_of_ne_zero hj0
    have hpow:0<v^(1/(N:ℝ)):=Real.rpow_pos_of_pos hv _
    have he:(2/(L*v^(1/(N:ℝ))))^j*v=(2/L)^j*v^(1-(j:ℝ)/(N:ℝ)) :=by
      rw [div_mul_eq_div_div,div_pow,←Real.rpow_natCast (v^(1/(N:ℝ))) j,←Real.rpow_mul hv.le,
        div_eq_mul_inv,←Real.rpow_neg hv.le]
      rw [mul_assoc]
      congr 1
      calc
        _ = v^(-(1/(N:ℝ)*(j:ℝ)))*v^(1:ℝ) :=by rw [Real.rpow_one]
        _ = _ :=by rw [←Real.rpow_add hv];congr 1;ring
    rw [he]
    have hβ:0≤1-(j:ℝ)/(N:ℝ):=sub_nonneg.mpr ((div_le_iff₀ hn).mpr (by simpa using (show (j:ℝ)≤(N:ℝ) by exact_mod_cast hj)))
    have hV:v^(1-(j:ℝ)/(N:ℝ))≤1:=Real.rpow_le_one hv.le hv1 hβ
    have hP:(2/L)^j≤2/L :=by
      obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hj0
      rw [pow_succ']
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hL1)
    exact ((mul_le_of_le_one_right (by positivity) hV).trans hP).trans_lt (hL2.trans (by linarith))

/-- Uniform finite cover of every small-tangent set of the actual
finite-type curve, with the original exponent 1/(k-1). -/
theorem actual_normal_sublevel_cover {d k:ℕ}(hd:0<d)(hk:2≤k)
    (γ:ℝ→EVec d){a b:ℝ}(hγ:finiteTypeCurve γ a b k):
    ∃N:ℕ,∃L>0,∃v₀>0,∀θ:EVec d,‖θ‖=1 →∀v:ℝ,0<v →v<v₀ →
      ∃F:Finset ℝ,F.card≤N ∧ (↑F:Set ℝ)⊆Icc a b ∧
        (Icc a b∩{x| |normalJet γ a b θ 0 x| ≤v})⊆⋃p∈F,ball p (L*v^(1/((k-1:ℕ):ℝ))) :=by
  obtain ⟨c,hc,hLower⟩:=uniform_normal_jet hd (by omega :0<k) γ hγ
  obtain ⟨e,he,hMod⟩:=uniform_jet_modulus γ hγ (show 0<c/2 by positivity)
  obtain ⟨T,hT,hTf,hCover⟩:=isCompact_Icc.finite_cover_balls (s:=Icc a b) (show 0<e/2 by positivity)
  let S:=hTf.toFinset
  let L:=max 2 (16/c)
  let v₀:=min 1 (c/4)
  have hL:0<L:=(by norm_num :0<(2:ℝ)).trans_le (le_max_left _ _)
  have hv₀:0<v₀:=lt_min zero_lt_one (by positivity)
  have hL1:2/L≤1:=(div_le_iff₀ hL).mpr (by simpa [L] using le_max_left (2:ℝ) (16/c))
  have hL2:2/L<c/4:=by
    apply (div_lt_iff₀ hL).mpr
    have hh:16/c≤L:=le_max_right _ _
    have hh':16≤L*c:=(div_le_iff₀ hc).mp hh
    nlinarith
  refine ⟨S.card*2^k,L,hL,v₀,hv₀,?_⟩
  intro θ hθ v hv hvlt
  let r:=L*v^(1/((k-1:ℕ):ℝ))
  have hr:0<r:=by unfold r;positivity
  let a' (p:S):ℝ:=max a (p.val-e/2)
  let b' (p:S):ℝ:=min b (p.val+e/2)
  have hSub (p:S):Icc (a' p) (b' p)⊆Icc a b:=Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hLocal (p:S):∃F:Finset ℝ,F.card≤2^k ∧ (↑F:Set ℝ)⊆Icc a b ∧
      Icc (a' p) (b' p)∩{x| |normalJet γ a b θ 0 x| ≤v}⊆⋃z∈F,ball z r :=by
    have hp:p.val∈Icc a b:=hT (hTf.mem_toFinset.mp p.property)
    obtain ⟨i,hi⟩:=hLower p.val hp θ hθ
    have hLow:∀x∈Icc (a' p) (b' p),c/2 ≤ |normalJet γ a b θ i.val x| :=by
      intro x hx
      have hD:dist x p.val<e :=by
        rw [Real.dist_eq,abs_lt]
        have h1:= (le_max_right a (p.val-e/2)).trans hx.1
        have h2:= hx.2.trans (min_le_right b (p.val+e/2))
        dsimp [a',b'] at hx h1 h2
        constructor <;> linarith
      have hM:=hMod x (hSub p hx) p.val hp hD i
      have hInner:=abs_real_inner_le_norm θ (curveJet γ a b (i.val+1) x-curveJet γ a b (i.val+1) p.val)
      rw [hθ,one_mul,inner_sub_right] at hInner
      have hTri:=abs_add_le (normalJet γ a b θ i.val x) (normalJet γ a b θ i.val p.val-normalJet γ a b θ i.val x)
      rw [show normalJet γ a b θ i.val x+(normalJet γ a b θ i.val p.val-normalJet γ a b θ i.val x)=normalJet γ a b θ i.val p.val by ring,abs_sub_comm] at hTri
      unfold normalJet at hTri ⊢
      linarith
    have hC:∀ j ≤ i.val,ContinuousOn (normalJet γ a b θ j) (Icc (a' p) (b' p)) :=
      fun j hj=>(normalJet_continuous γ hγ (by omega) θ).mono (hSub p)
    have hD:∀ j < i.val,∀x∈Ioo (a' p) (b' p),HasDerivAt (normalJet γ a b θ j) (normalJet γ a b θ (j+1) x) x :=by
      intro j hj x hx
      apply normalJet_hasDerivAt γ hγ (by omega) θ
      exact ⟨(le_max_left _ _).trans_lt hx.1,hx.2.trans_le (min_le_left _ _)⟩
    have hGap:(2/r)^i.val*v<c/2:=sublevel_uniform_radius_gap (by omega :0<k-1) (by omega :i.val ≤ k-1)
      (show 0<c/2 by positivity) hv (hvlt.trans_le (min_le_left _ _)).le
      (by have hh:v<c/4:=hvlt.trans_le (min_le_right _ _);linarith) hL hL1 (by linarith)
    obtain ⟨F,hF,hFs,hFc⟩:=actual_derivative_sublevel_cover hr hv.le (normalJet γ a b θ) i.val hC hD hLow hGap
    exact ⟨F,hF.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)),fun x hx=>hSub p (hFs hx).1,hFc⟩
  choose F hCard hCent hFc using hLocal
  let U:=S.attach.biUnion F
  have hU:U.card≤S.card*2^k :=by
    unfold U
    refine (Finset.card_biUnion_le).trans ?_
    calc
      _ ≤ ∑p∈S.attach,2^k:=Finset.sum_le_sum fun p _=>hCard p
      _ = _:=by simp
  refine ⟨U,hU,?_,?_⟩
  · intro z hz
    obtain ⟨p,hp,hz'⟩:=Finset.mem_biUnion.mp hz
    exact hCent p hz'
  · intro x hx
    obtain ⟨p,hpT,hpx'⟩:=Set.mem_iUnion₂.mp (hCover hx.1)
    let p':S:=⟨p,hTf.mem_toFinset.mpr hpT⟩
    have hdx:|x-p|<e/2:=by simpa [mem_ball,Real.dist_eq] using hpx'
    have hxi:x∈Icc (a' p') (b' p'):=by
      unfold a' b'
      simp only [mem_Icc,max_le_iff,le_min_iff]
      have h:=abs_lt.mp hdx
      exact ⟨⟨hx.1.1,by change p-e/2≤x;linarith [h.1]⟩,⟨hx.1.2,by change x≤p+e/2;linarith [h.2]⟩⟩
    obtain ⟨z,hz⟩:=mem_iUnion.mp (hFc p' ⟨hxi,hx.2⟩)
    obtain ⟨hzF,hzB⟩:=mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨Finset.mem_biUnion.mpr ⟨p',Finset.mem_attach _ _,hzF⟩,hzB⟩⟩

end
end R543.Actual
