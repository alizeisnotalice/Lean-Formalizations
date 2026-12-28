module
public import R533.ActualMissingStrictCore

@[expose] public section
namespace R533.Actual
open Real Set Filter
open scoped Topology
noncomputable section

theorem cos_local_strong_curvature (a t c:ℝ)(hc:0<c)(ha:cos a=c)(ht:|t|≤c/2):
    cos (a+t)≤c-sin a*t-c*t^2/4:=by
  let I:=Icc (-c/2) (c/2)
  let S:=fun v:ℝ=>sin (a+v)-(c/2)*v
  have hS(v:ℝ):HasDerivAt S (cos (a+v)-c/2) v:=by
    unfold S
    convert (((Real.hasDerivAt_sin (a+v)).comp v ((hasDerivAt_id v).const_add a)).sub
      ((hasDerivAt_id v).const_mul (c/2))) using 1
    · funext x;simp[Function.comp_def,Pi.sub_apply]
    · simp
  have hSc:Continuous S:=continuous_iff_continuousAt.mpr fun v=>(hS v).continuousAt
  have hM:MonotoneOn S I:=monotoneOn_of_deriv_nonneg (convex_Icc _ _) hSc.continuousOn
    (fun v hv=>(hS v).differentiableAt.differentiableWithinAt)
    (fun v hv=>by
      rw[(hS v).deriv]
      have hv':v∈I:=interior_subset hv
      have HH:=abs_cos_sub_cos_le (a+v) a
      rw[show a+v-a=v by ring,ha] at HH
      have huv:|v|≤c/2:=abs_le.mpr (by simpa only[I,Set.mem_Icc,neg_div] using hv')
      linarith[(abs_le.mp HH).1])
  have h0:0∈I:=by dsimp[I];constructor <;> linarith
  let G:=fun v:ℝ=>cos (a+v)+sin a*v+c*v^2/4
  have hG(v:ℝ):HasDerivAt G (-sin (a+v)+sin a+c*v/2) v:=by
    unfold G
    convert (((Real.hasDerivAt_cos (a+v)).comp v ((hasDerivAt_id v).const_add a)).add
      ((hasDerivAt_id v).const_mul (sin a))).add
      ((((hasDerivAt_id v).pow 2).const_mul c).div_const 4) using 1
    · funext y;simp[Function.comp_def,Pi.add_apply,Pi.pow_apply] <;> ring
    · simp;ring
  have hGc:Continuous G:=continuous_iff_continuousAt.mpr fun v=>(hG v).continuousAt
  have htI:t∈I:=by simpa only[I,Set.mem_Icc,neg_div] using abs_le.mp ht
  have H:G t≤G 0:=by
    by_cases h:0≤t
    · have HG:AntitoneOn G (Icc 0 (c/2)):=antitoneOn_of_deriv_nonpos (convex_Icc _ _) hGc.continuousOn
        (fun v hv=>(hG v).differentiableAt.differentiableWithinAt)
        (fun v hv=>by
          rw[(hG v).deriv]
          obtain ⟨hv0,hv1⟩:=show v∈Icc 0 (c/2) from interior_subset hv
          have hvi:v∈I:=by dsimp[I];exact ⟨by linarith,hv1⟩
          have H:=hM h0 hvi hv0
          simp only[S,add_zero,mul_zero,sub_zero] at H
          linarith)
      exact HG (by constructor <;> linarith) ⟨h,(abs_le.mp ht).2⟩ h
    · have HG:MonotoneOn G (Icc (-c/2) 0):=monotoneOn_of_deriv_nonneg (convex_Icc _ _) hGc.continuousOn
        (fun v hv=>(hG v).differentiableAt.differentiableWithinAt)
        (fun v hv=>by
          rw[(hG v).deriv]
          obtain ⟨hv0,hv1⟩:=show v∈Icc (-c/2) 0 from interior_subset hv
          have hvi:v∈I:=by dsimp[I];exact ⟨hv0,by linarith⟩
          have H:=hM hvi h0 hv1
          simp only[S,add_zero,mul_zero,sub_zero] at H
          linarith)
      exact HG ⟨by linarith[(abs_le.mp ht).1],le_of_not_ge h⟩ (by constructor <;> linarith) (le_of_not_ge h)
  dsimp[G] at H
  simp[ha] at H
  linarith

end
end R533.Actual
