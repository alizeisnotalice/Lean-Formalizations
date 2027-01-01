module
public import R604.ActualConflictMomentScaling

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section
universe u v

/-- The full second independent-sample conflict moment in the
original r^(2-b) scale, for actual indexed measurable ordered marks
and their original finite change budget, with atomless keys.
All constants precede the sample size and primitive mark data. -/
theorem actual_finite_mark_second_moment_power (b:ℝ)(hb:0<b):
    ∃C:ℝ≥0∞,C≠⊤∧∀{Ω:Type u}{κ:Type v}[MeasurableSpace Ω][MeasurableSpace κ][LinearOrder κ]
      {r B L P:ℕ}(D:FiniteMarkFamily Ω κ B)(μ:Measure Ω)[IsProbabilityMeasure μ]
      (hEx:∀j m,Measurable (fun z=>D.existsAt z j m))(hKey:∀j m,Measurable (fun z=>D.key z j m))
      (hLt:MeasurableSet {p:κ×κ|p.1<p.2})(hEq:MeasurableSet {p:κ×κ|p.1=p.2})
      (hAtom:∀j m k,μ {z|D.key z j m=k}=0)
      (hr:0<r)(hBudget:∀H:Finset (Fin r),∀x:H→Ω,D.ChangeBudget H x L P)
      (hBud:∀x:Fin r→Ω,∀y:Fin r→Ω,D.ChangeBudget (Finset.univ:Finset (Fin r⊕Fin r)) (fun i=>fullMarkSample x y i.val) L P),
      let ν:=Measure.pi (fun _:Fin r=>μ)
      let p:=fun (x:Fin r→Ω) (c:MarkSegmentName (Fin r) L B)=>μ (D.conflictSet (Finset.univ:Finset (Fin r)) (fun i=>x i.val) c)
      (∫⁻z:(Fin r→Ω)×(Fin r→Ω),∑c∈D.segmentFamily (L:=L) (Finset.univ:Finset (Fin r)) (fun i=>z.1 i.val),
        (D.newSegmentCount z.1 z.2 c:ℝ≥0∞)*p z.1 c^b ∂ν.prod ν)≤
        (conflictSegmentCountBound B (3*P) 1:ℝ≥0∞)*(conflictSegmentCountBound B P 1:ℝ≥0∞)*C*(r:ℝ≥0∞)^(2-b):=by
  obtain ⟨C₀,hC₀,H₀⟩:=actual_finite_mark_conflict_moment_power b hb
  obtain ⟨C₁,hC₁,H₁⟩:=actual_finite_mark_conflict_moment_power (b+1) (by linarith)
  obtain ⟨C₂,hC₂,H₂⟩:=actual_finite_mark_conflict_moment_power (b+2) (by linarith)
  let C:ℝ≥0∞:=C₀+3*C₁+C₂
  refine ⟨C,by dsimp [C];finiteness,?_⟩
  intro Ω κ _ _ _ r B L P D μ _ hEx hKey hLt hEq hAtom hr hBudget hBud
  dsimp only
  let Q:ℝ≥0∞:=conflictSegmentCountBound B P 1
  let A:ℝ≥0∞:=conflictSegmentCountBound B (3*P) 1
  let R:ℝ≥0∞:=r
  have hR: R≠0:=by dsimp [R];exact_mod_cast hr.ne'
  have hRT:R≠⊤:=by dsimp [R];finiteness
  let ν:=Measure.pi (fun _:Fin r=>μ)
  let M:=fun u:ℝ=>∫⁻x:Fin r→Ω,∑c∈D.segmentFamily (L:=L) (Finset.univ:Finset (Fin r)) (fun i=>x i.val),
    (μ (D.conflictSet (Finset.univ:Finset (Fin r)) (fun i=>x i.val) c))^u∂ν
  have hM₀:M b≤Q*C₀*R^(2-b):=by simpa [M,Q,R,ν] using H₀ D μ hEx hKey hLt hEq (by simpa) hBudget
  have hM₁:M (b+1)≤Q*C₁*R^(2-(b+1)):=by simpa [M,Q,R,ν] using H₁ D μ hEx hKey hLt hEq (by simpa) hBudget
  have hM₂:M (b+2)≤Q*C₂*R^(2-(b+2)):=by simpa [M,Q,R,ν] using H₂ D μ hEx hKey hLt hEq (by simpa) hBudget
  apply (D.secondMoment_transport μ hEx hKey hLt hEq hAtom hBud b hb).trans
  change A*(M b+3*R*M (b+1)+R^2*M (b+2))≤A*Q*C*R^(2-b)
  apply (mul_le_mul' le_rfl (add_le_add (add_le_add hM₀ (mul_le_mul' le_rfl hM₁)) (mul_le_mul' le_rfl hM₂))).trans_eq
  have H1:R*R^(2-(b+1))=R^(2-b):=by
    calc
      _=R^(1:ℝ)*R^(2-(b+1)):=by rw [ENNReal.rpow_one]
      _=_:=by rw [←ENNReal.rpow_add _ _ hR hRT];congr 1;ring
  have H2:R^2*R^(2-(b+2))=R^(2-b):=by
    rw [←ENNReal.rpow_natCast R 2,←ENNReal.rpow_add _ _ hR hRT]
    congr 1
    push_cast
    ring
  have HE1:3*R*(Q*C₁*R^(2-(b+1)))=Q*(3*C₁)*R^(2-b):=by
    calc
      _=Q*(3*C₁)*(R*R^(2-(b+1))):=by ac_rfl
      _=_:=by rw [H1]
  have HE2:R^2*(Q*C₂*R^(2-(b+2)))=Q*C₂*R^(2-b):=by
    calc
      _=Q*C₂*(R^2*R^(2-(b+2))):=by ac_rfl
      _=_:=by rw [H2]
  rw [HE1,HE2]
  unfold C
  simp only [mul_add,add_mul];ac_rfl

end
end R604
