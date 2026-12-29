module
public import R532.ActualFractionalVaryingFull

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

/-- The finite large-scale uniformity follows from actual compact
sequential extraction. Bad scales are chosen strictly increasing and
their exact bad witnesses are extended (without changing them) to a
moving family on all real scales. -/
theorem actualUniformAlongCompactRays {P:Type*}[MetricSpace P]
    {K:Set P}(hK:IsCompact K)(f:ℝ→ℝ→P→ℂ)(g:P→ℂ)(hg:ContinuousOn g K)
    (h:∀p∈K,∀pL:ℝ→P,(∀L≥1,pL L∈K)→Tendsto pL atTop (𝓝 p)→
      ∀N:ℝ→ℝ,(∀L≥1,1≤N L)→Tendsto N atTop atTop→
      Tendsto (fun L=>f L (N L) (pL L)) atTop (𝓝 (g p))):
    ∀e>0,∃A:ℝ,1≤A∧∀L≥A,∀N≥L,∀p∈K,dist (f L N p) (g p)<e:=by
  intro e he
  by_contra! hBad
  have hb (A:ℝ):∃ L:ℝ, max 1 A≤L ∧ ∃ N:ℝ,L≤N∧∃p∈K,e≤dist (f L N p) (g p):=
    hBad (max 1 A) (le_max_left _ _)
  choose l hl n hn p hpK hpB using hb
  let L:ℕ→ℝ:=Nat.rec (l 1) (fun _ c=>l (c+1))
  let arg:ℕ→ℝ:=fun j=>Nat.rec 1 (fun k _=>L k+1) j
  have hLa(j:ℕ):L j=l (arg j):=by cases j <;> rfl
  let N:ℕ→ℝ:=fun j=>n (arg j)
  let q:ℕ→P:=fun j=>p (arg j)
  have hL1(j:ℕ):1≤L j:=(le_max_left _ _).trans (by rw [hLa];exact hl (arg j))
  have hLN(j:ℕ):L j≤N j:=by rw [hLa];exact hn (arg j)
  have hq(j:ℕ):q j∈K:=hpK (arg j)
  have hqB(j:ℕ):e≤dist (f (L j) (N j) (q j)) (g (q j)):=by
    rw [hLa];exact hpB (arg j)
  have hInc(j:ℕ):L j+1≤L (j+1):=(le_max_right _ _).trans (hl (L j+1))
  have hMono:StrictMono L:=strictMono_nat_of_lt_succ (fun j=>lt_of_lt_of_le (by linarith) (hInc j))
  have hLi:∀j:ℕ,(j:ℝ)+1≤L j:=by
    intro j;induction j with
    | zero=>simpa using hL1 0
    | succ j ih=>norm_num [Nat.cast_succ];linarith [hInc j]
  have hLtop:Tendsto L atTop atTop:=tendsto_atTop_mono (fun j=>(le_add_of_nonneg_right zero_le_one).trans (hLi j)) tendsto_natCast_atTop_atTop
  obtain ⟨q₀,hq₀,φ,hφ,hT⟩:=hK.tendsto_subseq hq
  let L' := L∘φ
  let N' := N∘φ
  let q' := q∘φ
  have hL'mono:StrictMono L':=hMono.comp hφ
  have hL'top:Tendsto L' atTop atTop:=hLtop.comp hφ.tendsto_atTop
  have hL'N(j:ℕ):L' j≤N' j:=hLN (φ j)
  have hq'(j:ℕ):q' j∈K:=hq (φ j)
  have hq'T:Tendsto q' atTop (𝓝 q₀):=hT
  let Nf:ℝ→ℝ:=fun x=>if H:∃j:ℕ,L' j=x then N' (Classical.choose H) else max 1 x
  let qf:ℝ→P:=fun x=>if H:∃j:ℕ,L' j=x then q' (Classical.choose H) else q₀
  have hNf(x:ℝ):x≤Nf x:=by
    unfold Nf
    split_ifs with H
    · exact (le_of_eq (Classical.choose_spec H).symm).trans (hL'N _)
    · exact le_max_right _ _
  have hqf(x:ℝ):qf x∈K:=by
    unfold qf
    split_ifs with H
    · exact hq' _
    · exact hq₀
  have hqfT:Tendsto qf atTop (𝓝 q₀):=by
    rw [Metric.tendsto_atTop] at hq'T ⊢
    intro η hη
    obtain ⟨j,hj⟩:=hq'T η hη
    refine ⟨L' j,fun x hx=>?_⟩
    unfold qf
    split_ifs with H
    · have hh:j≤Classical.choose H:=hL'mono.le_iff_le.mp (by rwa [Classical.choose_spec H])
      exact hj _ hh
    · simpa using hη
  have hNfT:Tendsto Nf atTop atTop:=tendsto_atTop_mono hNf tendsto_id
  have hTf:Tendsto (fun x:ℝ=>f x (Nf x) (qf x)) atTop (𝓝 (g q₀)):=
    h q₀ hq₀ qf (fun _ _=>hqf _) hqfT Nf (fun x hx=>hx.trans (hNf x)) hNfT
  have hgT:Tendsto (fun x:ℝ=>g (qf x)) atTop (𝓝 (g q₀)):=
    (hg q₀ hq₀).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hqfT,Eventually.of_forall hqf⟩)
  have hD:Tendsto (fun x:ℝ=>dist (f x (Nf x) (qf x)) (g (qf x))) atTop (𝓝 0):=by simpa using hTf.dist hgT
  have hNexact(j:ℕ):Nf (L' j)=N' j:=by
    unfold Nf
    have H:∃i:ℕ,L' i=L' j:=⟨j,rfl⟩
    rw [dif_pos H,hL'mono.injective (Classical.choose_spec H)]
  have hqexact(j:ℕ):qf (L' j)=q' j:=by
    unfold qf
    have H:∃i:ℕ,L' i=L' j:=⟨j,rfl⟩
    rw [dif_pos H,hL'mono.injective (Classical.choose_spec H)]
  have hD':Tendsto (fun j:ℕ=>dist (f (L' j) (N' j) (q' j)) (g (q' j))) atTop (𝓝 0):=by
    apply (hD.comp hL'top).congr'
    exact Eventually.of_forall (fun j=>by simp only [Function.comp_def,hNexact,hqexact])
  have hBad':∀j:ℕ,e≤dist (f (L' j) (N' j) (q' j)) (g (q' j)):=fun j=>hqB (φ j)
  have h0:e≤0:=ge_of_tendsto hD' (Eventually.of_forall hBad')
  exact not_le_of_gt he h0

end
end R532
