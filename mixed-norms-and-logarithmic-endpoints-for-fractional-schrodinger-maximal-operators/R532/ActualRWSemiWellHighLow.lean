module
public import R532.ActualRWSemiWellWeak

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem rwScale_two_offset {d N:ℕ}(hd:d≤N):
    (2:ℝ)^d*rwScale 2 N=rwScale 2 (N-d):=by
  have H:=rwScale_two_coarse_factor (show N-d≤N by omega)
  rw [show N-(N-d)=d by omega] at H
  exact_mod_cast H

theorem rwScale_two_cancel_offset {d N:ℕ}(hd:d≤N):
    rwScale 2 (N-d)/(2:ℝ)^d=rwScale 2 N:=by
  rw [←rwScale_two_offset hd]
  field_simp

theorem rwSemiWell_intermediate_highlow:
    ∃L B:ℝ,0<L∧0<B∧∀M H N:ℕ,∀E:RWSemiWellSchedule M H,∀A≥1,
      ∀D:RWSemiWellPoints M H N E A,∀T:Finset (ℤ×ℤ),
      (∀t∈T,D.goodTube t)→∀k<E.L,1≤k→
      (∀j≤E.L,k<j→ rwSemiLevelSize N (E.d k) D.P≤rwSemiLevelSize N (E.d j) D.P)→
      ∀S:ℕ,0<S→∀b>0,
      let d:=E.d k
      let w:=rwScale 2 d
      let δ:=rwScale 2 N
      let n:=N-d
      let m:=M-d
      let U:ℕ:=2^d
      let W:ℕ:=2^n
      let V:ℕ:=2^(N-M)
      let Vw:ℝ:=((rwSemiParents N d D.P).card:ℝ)
      rwTubeletTotalIncidence δ w U W V D.P T D.v (b/63) 15 ≤
      L*Real.sqrt (((S:ℝ)/w)*T.card*(536000000*A^3*(2:ℝ)^H*(m+1)*(rwWeightTotal D.P D.v/(b/63))^2/Vw))+
      B/(S:ℝ)*rwTubeletTotalIncidence δ w U W V D.P T D.v (b/63) ((S:ℝ)+2):=by
  obtain ⟨L,B,hL,hB,HL⟩:=rwTubelet_highlow_actual
  refine ⟨L,B,hL,hB,?_⟩
  intro M H N E A hA D T hT k hk hk0 hGrow S hS b hb
  dsimp only
  let d:=E.d k
  let w:=rwScale 2 d
  let δ:=rwScale 2 N
  let n:=N-d
  let m:=M-d
  let U:ℕ:=2^d
  let W:ℕ:=2^n
  let V:ℕ:=2^(N-M)
  have hd:E.d k≤M:=E.level_le hk.le
  have hdN:d≤N:=hd.trans D.fine
  have hm:m≤n:=Nat.sub_le_sub_right D.fine _
  have hV:2^(n-m)=V:=by dsimp[n,m,V];congr 1;have H:=D.fine;omega
  have hUρ:(U:ℝ)*δ=rwScale 2 n:=by dsimp[U,δ,n];push_cast;exact rwScale_two_offset hdN
  have hUw:(U:ℝ)*w=1:=by rw [mul_comm];exact rwScale_total_width (by norm_num : 1≤(2:ℕ)) d
  have hMρ:rwScale 2 m/(U:ℝ)=rwScale 2 M:=by dsimp[m,U];push_cast;exact rwScale_two_cancel_offset hd
  have hSep:rwCoarseSeparated D.P (rwScale 2 m/(U:ℝ)) (2^(n-m)):=by rw [hV,hMρ];exact D.separated
  have hUniform:∀Q∈D.P.image (rwParent W),rwWeightedParentMass D.P D.v W Q≤
    A*rwWeightTotal D.P D.v/(D.P.image (rwParent W)).card:=D.uniformUpper k hk.le
  have hMass:∀Q∈D.P.image (rwParent W),∀j ≤ m,∀r,rwWeightedParentMass D.P D.v (2^(n-m)*2^j) r ≤
      (A^2*(2:ℝ)^H)*((2:ℝ)^j*rwScale 2 m)*rwWeightedParentMass D.P D.v W Q:=by
    intro Q hQ j hj r
    have hj':j≤M:=hj.trans (Nat.sub_le _ _)
    have hD:=D.intermediate_density hA hk hGrow (show d≤M-j by dsimp[m] at hj;omega) (show M-j≤M by omega) Q hQ r
    unfold rwSemiMass at hD
    have hE:2^(N-(M-j))=2^(n-m)*2^j:=by rw [hV,←pow_add];congr 1;have H:=D.fine;omega
    rw [hE] at hD
    have hScale:rwScale 2 (M-j)/rwScale 2 d=(2:ℝ)^j*rwScale 2 m:=by
      have hD:=rwScale_two_offset (show d≤M-j by dsimp[m] at hj;omega)
      have hW:(2:ℝ)^d*rwScale 2 d=1:=by simpa only [U,w,Nat.cast_pow,Nat.cast_ofNat] using hUw
      have hE:rwScale 2 (M-j)/rwScale 2 d=rwScale 2 ((M-j)-d):=by
        apply (div_eq_iff (rwScale_pos (by norm_num) d).ne').2
        rw [←hD]
        linear_combination -(rwScale 2 (M-j))*hW
      rw [hE,show (M-j)-d = m-j by dsimp[m];omega]
      have H:=rwScale_two_coarse_factor (show m-j ≤ m by omega)
      rw [show m-(m-j)=j by omega] at H
      exact_mod_cast H.symm
    change rwWeightedParentMass D.P D.v (2^(n-m)*2^j) r≤A^2*(2:ℝ)^H*(rwScale 2 (M-j)/rwScale 2 d)*rwWeightedParentMass D.P D.v W Q at hD
    rw [hScale] at hD
    exact hD
  have HD:=HL m n hm δ (rwScale_pos (by norm_num) N) w (rwScale_pos (by norm_num) d) U S
    (by dsimp[U];positivity) hS hUw hUρ D.P T D.v (b/63) (A^2*(2:ℝ)^H) A
    (by positivity) (by positivity) (zero_le_one.trans hA) D.nonnegative D.box (fun t ht=>(hT t ht).1) hSep hMass hUniform
  rw [hV] at HD
  change _≤L*Real.sqrt (((S:ℝ)/w)*T.card*(536000000*A^3*(2:ℝ)^H*(m+1)*(rwWeightTotal D.P D.v/(b/63))^2/(D.P.image (rwParent W)).card))+
      B/(S:ℝ)*_
  have he:536000000*(A^2*(2:ℝ)^H)*A*(m+1)*(rwWeightTotal D.P D.v/(b/63))^2/(D.P.image (rwParent W)).card=
      536000000*A^3*(2:ℝ)^H*(m+1)*(rwWeightTotal D.P D.v/(b/63))^2/(D.P.image (rwParent W)).card:=by ring
  rwa [he] at HD

end
end R532
