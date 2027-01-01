module
public import R604.ActualRootLogCover

@[expose] public section
namespace R604
open Set MeasureTheory
open scoped ENNReal
noncomputable section

theorem finite_band_oscillation {ι:Type*} [Fintype ι] (q:ι→ℝ) {W:ℝ} (hW:0≤W)
    {f:ℝ→ℝ} {a b:ℝ} (hab:a≤b) (hf:ContinuousOn f (Icc a b))
    (hCover:∀t∈Icc a b,∃i,|f t-q i|≤W):
    |f b-f a|≤2*W*(Fintype.card ι:ℝ):=by
  let B:=fun i=>Icc (q i-W) (q i+W)
  have hSub:uIcc (f a) (f b)⊆⋃i,B i:=by
    have H:uIcc (f a) (f b)⊆f '' Icc a b:=by
      by_cases h:f a≤f b
      · rw [uIcc_of_le h]
        exact intermediate_value_Icc hab hf
      · rw [uIcc_comm,uIcc_of_le (le_of_not_ge h)]
        exact intermediate_value_Icc' hab hf
    intro x hx
    obtain ⟨t,ht,rfl⟩:=H hx
    obtain ⟨i,hi⟩:=hCover t ht
    exact mem_iUnion.mpr ⟨i,(by have H:=abs_le.mp hi;exact ⟨by linarith [H.1],by linarith [H.2]⟩: f t∈B i)⟩
  have h:= (measure_mono hSub : volume (uIcc (f a) (f b))≤volume (⋃i,B i)).trans (measure_iUnion_fintype_le volume B)
  rw [Real.volume_interval] at h
  have hB:∀i, volume (B i)=ENNReal.ofReal (2*W):=by
    intro i
    simp only [B,Real.volume_Icc]
    congr 1
    ring
  simp_rw [hB,Finset.sum_const,nsmul_eq_mul] at h
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)] at h
  have H:|f b-f a|≤(Fintype.card ι:ℝ)*(2*W):=(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  linarith

/-- The actual log of a continuous real root cannot jump between
separated candidate bands. Its full oscillation is bounded by the
total length, not by the locations, of the bands. -/
theorem actual_root_log_oscillation {m M:ℕ} (p:Fin m→Polynomial ℝ)
    (hDeg:∀i,(p i).natDegree≤M) {t d:ℝ} (hd:0<d)
    (hz:∀i,∀z∈((p i).map Complex.ofRealHom).roots,d≤|t-z.re|)
    (hne:∃i,p i≠0) (g:ℝ→ℝ)
    {a b:ℝ} (hab:a≤b) (hLocal:∀u∈Icc a b,|u-t|≤d/(10*((M:ℝ)+1)))
    (hgC:ContinuousOn g (Icc a b)) (hg0:∀u∈Icc a b,g u≠0)
    (hEq:∀u∈Icc a b,∑i,(p i).eval u*g u^i.val=0):
    |Real.log (abs (g b))-Real.log (abs (g a))|≤2*(Real.log m+2/5)*(m:ℝ)^2:=by
  let f:=fun u=>Real.log (abs (g u))
  have hf:ContinuousOn f (Icc a b):=(hgC.abs).log (fun u hu=>abs_ne_zero.mpr (hg0 u hu))
  obtain ⟨i,hi⟩:=hne
  have hm:1≤m:=Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
  have hW:0≤Real.log m+2/5:=by
    have H:=Real.log_nonneg (show 1≤(m:ℝ) by exact_mod_cast hm)
    linarith
  have H:=finite_band_oscillation (ι:=Fin m×Fin m)
    (fun ij=>rootLogCenter p t ij.1 ij.2) hW hab hf (by
      intro u hu
      obtain ⟨i,j,hij,hBound⟩:=root_log_band p hDeg hd hz (hLocal u hu) (hg0 u hu) ⟨i,hi⟩ (hEq u hu)
      exact ⟨(i,j),hBound⟩)
  simpa [f,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,pow_two] using H

end
end R604
