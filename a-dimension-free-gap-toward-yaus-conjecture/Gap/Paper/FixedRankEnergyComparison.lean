module
public import Gap.Paper.FixedRankSlotBound
public import Gap.Paper.FixedRankEnergySplit

@[expose] public noncomputable section
namespace YauGap.Geometry
open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
set_option maxHeartbeats 1800000
variable {n k:ℕ}

theorem fixedRankStabilizer_bound (hn:0<n){x:Amb n}(hx:‖x‖=Real.sqrt n)
    (b:OrthonormalBasis (Fin (n+1)) ℝ (roundTangent x))
    {V:Amb n→FixedRank n k}(hV:ContDiff ℝ ∞ V)(hT:TangentFixedRank V):
    (∑i,∑j,‖fixedRankLieDerivative (planeKilling (b i:Amb n) (b j:Amb n)) V x‖^2)≤
      (k:ℝ)^2*(2*(n:ℝ))*‖V x‖^2:=by
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let I:Type:=Fin (n+1)×Fin (n+1)
  let K(p:I):End n:=planeKilling (b p.1:Amb n) (b p.2:Amb n)
  let H:Type:=Fin k→Fin (n+2)
  let A(p:I)(a:H)(j:Fin k):ℝ:=
    fixedRankPair (V x) (Function.update (fun l=>e (a l)) j (K p (e (a j))))
  have ht(i:Fin (n+1)):⟪(b i:Amb n),x⟫_ℝ=0:=
    (real_inner_comm x (b i:Amb n)).trans
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).property)
  have hK(p:I):K p x=0:=by
    change planeKilling (b p.1:Amb n) (b p.2:Amb n) x=0
    rw [planeKilling_apply,ht,ht,zero_smul,zero_smul,sub_self]
  have hD(p:I)(a:H):(fixedRankLieDerivative (K p) V x).ofLp a=∑j,A p a j:=by
    rw [←fixedRankPair_basis (fixedRankLieDerivative (K p) V x) a]
    change fixedRankPair (fixedRankLieDerivative (planeKilling (b p.1:Amb n) (b p.2:Amb n)) V x)
      (fun l=>e (a l))=_
    rw [fixedRankLieDerivative_pair (b p.1:Amb n) (b p.2:Amb n) x hV]
    change fixedRankPair (fderiv ℝ V x (K p x)) (fun l=>e (a l))+∑j,A p a j=_
    rw [hK,map_zero]
    have hZ:fixedRankPair (0:FixedRank n k) (fun l=>e (a l))=0:=by
      simp [fixedRankPair,WithLp.ofLp_zero,Pi.zero_apply]
    rw [hZ,zero_add]
  have hS(j:Fin k):(∑p:I,∑a:H,(A p a j)^2)=(2*(n:ℝ))*‖V x‖^2:=
    fixedRankSlot_stabilizer_sum hn hx b (V x) (hT x hx) j
  have hPt(p:I)(a:H):(∑j,A p a j)^2≤(k:ℝ)*∑j,(A p a j)^2:=by
    simpa using sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun j=>A p a j)
  rw [←Fintype.sum_prod_type (f:=fun p:I=>‖fixedRankLieDerivative (K p) V x‖^2)]
  change (∑p:I,‖fixedRankLieDerivative (K p) V x‖^2)≤_
  simp_rw [EuclideanSpace.real_norm_sq_eq,hD]
  calc
    _ ≤ ∑p:I,∑a:H,(k:ℝ)*∑j,(A p a j)^2:=
      Finset.sum_le_sum fun p _=>Finset.sum_le_sum fun a _=>hPt p a
    _ = (k:ℝ)*(∑j,∑p:I,∑a:H,(A p a j)^2):=by
      simp_rw [←Finset.mul_sum]
      congr 1
      calc
        _ = ∑p:I,∑j,∑a:H,(A p a j)^2:=Finset.sum_congr rfl fun _ _=>Finset.sum_comm
        _ = _:=Finset.sum_comm
    _ = _:=by simp_rw [hS];simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,EuclideanSpace.real_norm_sq_eq];ring

theorem fixedRankLieEnergy_upper (hn:0<n){V:Amb n→FixedRank n k}
    (hV:ContDiff ℝ ∞ V)(hT:TangentFixedRank V){x:Amb n}(hx:‖x‖=Real.sqrt n):
    fixedRankLieEnergy V x≤fixedRankGradientSq V x+(k:ℝ)^2*‖V x‖^2:=by
  obtain ⟨b,hb⟩:=fixedRankLieEnergy_split hn hV hT hx
  rw [hb]
  have h:=fixedRankStabilizer_bound hn hx b hV hT
  have hnR:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
  have h₁:=mul_le_mul_of_nonneg_left h (by positivity:0≤1/(2*(n:ℝ)))
  have he:(1/(2*(n:ℝ)))*((k:ℝ)^2*(2*(n:ℝ))*‖V x‖^2)=(k:ℝ)^2*‖V x‖^2:=by
    field_simp
  rw [he] at h₁
  linarith only [h₁]

end YauGap.Geometry
