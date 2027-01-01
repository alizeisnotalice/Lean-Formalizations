module
public import R604.ActualGraphProjectionExistence

@[expose] public section
namespace R604
open Set Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_graph_projection_unique {n d:ℕ}{e:Fin d↪Fin n}
    {J:Matrix (Fin n) (Fin d) ℝ}{P Q:PlaneMatrix n}
    (hP:IsPlaneProjection d P)(hQ:IsPlaneProjection d Q)
    (hPJ:ActualPlaneGraphChart P e J)(hQJ:ActualPlaneGraphChart Q e J):P=Q:=by
  have hRange:planeRange P=planeRange Q:=by
    rw [←actualGraphLinear_range hP hPJ,←actualGraphLinear_range hQ hQJ]
  have hMul:∀A B:PlaneMatrix n, A*A=A→planeRange A⊆planeRange B→B*A=A:=by
    intro A B hA hSub
    ext i j
    let v:Ambient n:=WithLp.toLp 2 (fun k:Fin n=>A k j)
    have hv:v∈planeRange A:=by
      intro k
      change (A*A) k j=A k j
      rw [hA]
    have H:=hSub hv i
    change (B*A) i j=A i j at H
    exact H
  have hQP:=hMul P Q hP.2.1 hRange.le
  have hPQ:=hMul Q P hQ.2.1 hRange.ge
  have hT:=congrArg Matrix.transpose hQP
  rw [Matrix.transpose_mul,hP.1,hQ.1] at hT
  exact hT.symm.trans hPQ

end
end R604
