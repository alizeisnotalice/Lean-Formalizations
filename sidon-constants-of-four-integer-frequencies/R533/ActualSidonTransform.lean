module
public import R533.ActualTripleSidon
public import Mathlib.Data.Finset.Sort

@[expose] public section
namespace R533.Actual
open Real Set Finset
open scoped BigOperators
noncomputable section

theorem evalLaurent_shift {m:ℕ}(n:Fin m→ℤ)(a:Fin m→ℂ)(r:ℤ){z:ℂ}(hz:‖z‖=1):
    evalLaurent (fun i=>n i+r) a z=z^r*evalLaurent n a z:=by
  have hz0:z≠0:=by intro h; simp[h] at hz
  unfold evalLaurent
  rw[mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw[zpow_add₀ hz0]
  ring

theorem laurentBound_shift_iff {m:ℕ}(n:Fin m→ℤ)(a:Fin m→ℂ)(r:ℤ)(M:ℝ):
    laurentBound (fun i=>n i+r) a M↔laurentBound n a M:=by
  constructor <;> intro h z hz
  · have H:=h z hz
    rwa[evalLaurent_shift _ _ _ hz,norm_mul,norm_zpow,hz,one_zpow,one_mul] at H
  · rw[evalLaurent_shift _ _ _ hz,norm_mul,norm_zpow,hz,one_zpow,one_mul]
    exact h z hz

theorem unit_zpow_surjective (d:ℤ)(hd:d≠0){z:ℂ}(hz:‖z‖=1):
    ∃u:ℂ,‖u‖=1∧u^d=z:=by
  obtain ⟨t,ht⟩:=cis_represent hz
  have hD:(d:ℝ)≠0:=by exact_mod_cast hd
  refine ⟨cis (t/(d:ℝ)),cis_norm _,?_⟩
  rw[←cis_zpow,show (d:ℝ)*(t/(d:ℝ))=t by field_simp,ht]

theorem evalLaurent_scale {m:ℕ}(n:Fin m→ℤ)(a:Fin m→ℂ)(d:ℤ)(z:ℂ):
    evalLaurent (fun i=>d*n i) a z=evalLaurent n a (z^d):=by
  unfold evalLaurent
  simp only[zpow_mul]

theorem laurentBound_scale_iff {m:ℕ}(n:Fin m→ℤ)(a:Fin m→ℂ){d:ℤ}(hd:d≠0)(M:ℝ):
    laurentBound (fun i=>d*n i) a M↔laurentBound n a M:=by
  constructor
  · intro h z hz
    obtain ⟨u,hu,huz⟩:=unit_zpow_surjective d hd hz
    have H:=h u hu
    rwa[evalLaurent_scale,huz] at H
  · intro h z hz
    rw[evalLaurent_scale]
    exact h _ (by simp[norm_zpow,hz])

theorem signOperatorBound_shift_iff {m:ℕ}(n:Fin m→ℤ)(r:ℤ)(S:ℂ→Prop)(C:ℝ):
    signOperatorBound (fun i=>n i+r) S C↔signOperatorBound n S C:=by
  unfold signOperatorBound
  simp_rw[laurentBound_shift_iff]

theorem signOperatorBound_scale_iff {m:ℕ}(n:Fin m→ℤ){d:ℤ}(hd:d≠0)(S:ℂ→Prop)(C:ℝ):
    signOperatorBound (fun i=>d*n i) S C↔signOperatorBound n S C:=by
  unfold signOperatorBound
  simp_rw[laurentBound_scale_iff _ _ hd]

theorem signOperatorConstant_shift {m:ℕ}(n:Fin m→ℤ)(r:ℤ)(S:ℂ→Prop):
    signOperatorConstant (fun i=>n i+r) S=signOperatorConstant n S:=by
  unfold signOperatorConstant
  congr 1;ext C
  exact signOperatorBound_shift_iff n r S C

theorem signOperatorConstant_scale {m:ℕ}(n:Fin m→ℤ){d:ℤ}(hd:d≠0)(S:ℂ→Prop):
    signOperatorConstant (fun i=>d*n i) S=signOperatorConstant n S:=by
  unfold signOperatorConstant
  congr 1;ext C
  exact signOperatorBound_scale_iff n hd S C

theorem evalLaurent_reindex {m:ℕ}(n:Fin m→ℤ)(a:Fin m→ℂ)(e:Fin m≃Fin m)(z:ℂ):
    evalLaurent (n∘e) (a∘e) z=evalLaurent n a z:=
  Fintype.sum_equiv e _ _ fun _=>rfl

theorem laurentBound_reindex {m:ℕ}(n:Fin m→ℤ)(a:Fin m→ℂ)(e:Fin m≃Fin m)(M:ℝ):
    laurentBound (n∘e) (a∘e) M↔laurentBound n a M:=by
  unfold laurentBound
  simp_rw[evalLaurent_reindex]

theorem signOperatorBound_reindex_iff {m:ℕ}(n:Fin m→ℤ)(e:Fin m≃Fin m)(S:ℂ→Prop)(C:ℝ):
    signOperatorBound (n∘e) S C↔signOperatorBound n S C:=by
  constructor
  · intro h a M hM s hs
    have h' := h (a∘e) M ((laurentBound_reindex n a e M).2 hM) (s∘e) (fun i=>hs (e i))
    exact (laurentBound_reindex n (fun i=>s i*a i) e _).1 h'
  · intro h a M hM s hs
    have ha:(a∘e.symm)∘e=a:=by funext i; simp
    have hs':(s∘e.symm)∘e=s:=by funext i; simp
    have hp':laurentBound (n∘e) ((a∘e.symm)∘e) M:=by rw[ha];exact hM
    have hp:laurentBound n (a∘e.symm) M:=(laurentBound_reindex n _ e M).1 hp'
    have H:=h (a∘e.symm) M hp (s∘e.symm) (fun i=>hs (e.symm i))
    have H':=(laurentBound_reindex n (fun i=>(s∘e.symm) i*(a∘e.symm) i) e _).2 H
    simpa[Function.comp_def] using H'

theorem signOperatorConstant_reindex {m:ℕ}(n:Fin m→ℤ)(e:Fin m≃Fin m)(S:ℂ→Prop):
    signOperatorConstant (n∘e) S=signOperatorConstant n S:=by
  unfold signOperatorConstant
  congr 1;ext C
  exact signOperatorBound_reindex_iff n e S C

/-- A real increasing enumeration of every injectively indexed integer set. -/
theorem sorted_frequency_permutation {m:ℕ}(n:Fin m→ℤ)(hn:Function.Injective n):
    ∃e:Fin m≃Fin m,StrictMono (n∘e):=by
  classical
  let s:Finset ℤ:=Finset.univ.image n
  have hs:s.card=m:=by rw[Finset.card_image_of_injective _ hn];simp
  let f:Fin m→s:=fun i=>⟨n i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  have hf:Function.Bijective f:=by
    constructor
    · intro i j h
      exact hn (congrArg Subtype.val h)
    · intro x
      obtain ⟨i,hi,hx⟩:=mem_image.mp x.property
      exact ⟨i,Subtype.ext hx⟩
  let e0:=Equiv.ofBijective f hf
  let e:Fin m≃Fin m:=(s.orderIsoOfFin hs).toEquiv.trans e0.symm
  refine ⟨e,fun i j hij=>?_⟩
  have he (i:Fin m):n (e i)=((s.orderIsoOfFin hs i:s):ℤ):=by
    exact congrArg Subtype.val (e0.apply_symm_apply _)
  simpa[Function.comp_def,he] using (s.orderIsoOfFin hs).strictMono hij
end
end R533.Actual
