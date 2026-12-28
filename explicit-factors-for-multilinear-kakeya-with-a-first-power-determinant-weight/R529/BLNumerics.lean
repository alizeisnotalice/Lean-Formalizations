module
public import R529.ActualBLTest

@[expose] public section
namespace R529
open Set Finset
open scoped BigOperators ENNReal Topology
noncomputable section
set_option maxHeartbeats 500000

lemma ennreal_prod_rpow_sum {ι:Type*}[Fintype ι](a:ℝ≥0∞)(b:ι→ℝ)(hb:∀i,0≤b i):
    (∏i,a^(b i))=a^(∑i,b i):=by
  classical
  have H(s:Finset ι):(∏i∈s,a^(b i))=a^(∑i∈s,b i):=by
    induction s using Finset.induction_on with
    | empty=>simp
    | insert i s hi ih=>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,ENNReal.rpow_add_of_nonneg _ _ (hb i) (Finset.sum_nonneg fun j _=>hb j)]
  exact H _

lemma ennreal_product_power_bound {m:ℕ}(p:Fin m→ℝ)(hp:∀i,0≤p i)(D V:ℝ≥0∞)(J W:Fin m→ℝ≥0∞)(hW:∀i,W i≤V):
    (∏i,(D*J i*W i)^(p i))≤D^(∑i,p i)*(∏i,(J i)^(p i))*V^(∑i,p i):=by
  calc
    _≤∏i,(D*J i*V)^(p i):=Finset.prod_le_prod (fun i _=>ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (hW i)) (hp i))
    _=_:=by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (hp _),Finset.prod_mul_distrib,ennreal_prod_rpow_sum D p hp,ennreal_prod_rpow_sum V p hp]

lemma ennreal_weighted_J_bound {m:ℕ}(k:Fin m→ℕ)(p:Fin m→ℝ)(hp:∀i,0≤p i)(a:ℝ≥0∞)(J L:Fin m→ℝ≥0∞)
    (h:∀i,J i≤a^(k i)*L i):
    (∏i,J i^(p i))≤a^(∑i,p i*(k i:ℝ))*∏i,L i^(p i):=by
  calc
    _≤∏i,(a^(k i)*L i)^(p i):=Finset.prod_le_prod fun i _=>ENNReal.rpow_le_rpow (h i) (hp i)
    _=_:=by
      have H(i:Fin m): (a^(k i)*L i)^(p i)=a^(p i*(k i:ℝ))*L i^(p i):=by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (hp i),←ENNReal.rpow_natCast,←ENNReal.rpow_mul,mul_comm (k i:ℝ)]
      simp_rw [H,Finset.prod_mul_distrib]
      rw [ennreal_prod_rpow_sum _ _ (fun i=>mul_nonneg (hp i) (Nat.cast_nonneg _))]

lemma remove_det_from_ratio {D:ℝ≥0∞}(hD0:D≠0)(hDf:D≠∞){q:ℝ}(hq:1≤q)(V J W:ℝ≥0∞):
    D^q*J*W/(D*V)=D^(q-1)*J*W/V:=by
  have H:D^q=D*D^(q-1):=by
    calc
      D^q=D^(1+(q-1)):=by congr 1;ring
      _=_:=by rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one (sub_nonneg.mpr hq),ENNReal.rpow_one]
  rw [H,div_eq_mul_inv,div_eq_mul_inv,ENNReal.mul_inv (Or.inl hD0) (Or.inl hDf)]
  calc
    _=(D*D⁻¹)*(D^(q-1)*J*W*V⁻¹):=by ac_rfl
    _=_:=by rw [ENNReal.mul_inv_cancel hD0 hDf,one_mul]

lemma sum_dimension_balance {n m:ℕ}(k:Fin m→ℕ)(p:Fin m→ℝ)(hk:∀i,k i≤n)
    (h:∑i,p i*((n:ℝ)-(k i:ℝ))=n):
    ∑i,p i*(k i:ℝ)=(n:ℝ)*((∑i,p i)-1):=by
  simp_rw [mul_sub] at h
  rw [Finset.sum_sub_distrib,←Finset.sum_mul] at h
  nlinarith only [h]

/-- Algebraic consumer of the actual projected determinant lower and the
ellipsoid BL test. It uses exactly the scaling relation, without a uniform
transversality assumption. -/
theorem actual_bl_pointwise_numerical {n m:ℕ}(k:Fin m→ℕ)(p:Fin m→ℝ)(hp:∀i,0≤p i)
    (hq:1<∑i,p i)(hscale:∑i,p i*(k i:ℝ)=(n:ℝ)*((∑i,p i)-1))
    (F D d N C V Vn B:ℝ≥0∞)(J L:Fin m→ℝ≥0∞)
    (hD0:D≠0)(hDf:D≠∞)(hfd:F*D*d^n≤C)
    (hB:B≤D^((∑i,p i)-1)*(∏i,J i^(p i))*V^(∑i,p i)/Vn)
    (hJ:∀i,J i≤(N*d)^(k i)*L i):
    F^((∑i,p i)-1)*B≤(C^((∑i,p i)-1)*N^((n:ℝ)*((∑i,p i)-1))*V^(∑i,p i)/Vn)*∏i,L i^(p i):=by
  let r:ℝ:=(∑i,p i)-1
  have hr:0≤r:=(sub_pos.mpr hq).le
  have hJL:=ennreal_weighted_J_bound k p hp (N*d) J L hJ
  rw [hscale] at hJL
  calc
    _≤F^r*(D^r*(∏i,J i^(p i))*V^(∑i,p i)/Vn):=mul_le_mul' le_rfl hB
    _≤F^r*(D^r*((N*d)^((n:ℝ)*r)*(∏i,L i^(p i)))*V^(∑i,p i)/Vn):=by
      unfold r
      gcongr
    _=(F*D*d^n)^r*N^((n:ℝ)*r)*V^(∑i,p i)/Vn*(∏i,L i^(p i)):=by
      rw [ENNReal.rpow_natCast_mul,ENNReal.mul_rpow_of_nonneg _ _ hr,ENNReal.mul_rpow_of_nonneg _ _ hr,
        ENNReal.rpow_mul,ENNReal.rpow_natCast,mul_pow,ENNReal.mul_rpow_of_nonneg _ _ hr]
      simp_rw [div_eq_mul_inv]
      ac_rfl
    _≤_:=by gcongr

end
end R529
