module
public import R532.OS29.BranchLocalDictionary

@[expose] public section
namespace R532.OS29
open Set Filter Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4500000

/-- Finite exact threshold minimizer of f(j)−t·j, ties chosen at the
earliest depth. No differentiability or artificial branching profile. -/
def dwContact (m:ℕ)(f:ℕ → ℝ)(t:ℝ):ℕ:=
  let S:=Finset.range (m+1)
  let V:=S.filter (fun j=>∀k∈S,f j-t*j ≤ f k-t*k)
  if h:V.Nonempty then V.min' h else 0

theorem dwContact_spec (m:ℕ)(f:ℕ → ℝ)(t:ℝ):
    dwContact m f t ≤ m ∧ 
    (∀j ≤ m,f (dwContact m f t)-t*dwContact m f t ≤ f j-t*j) ∧ 
    (∀j ≤ m,(∀k ≤ m,f j-t*j ≤ f k-t*k) → dwContact m f t ≤ j):=by
  let S:=Finset.range (m+1)
  let V:=S.filter (fun j=>∀k∈S,f j-t*j ≤ f k-t*k)
  have hS:S.Nonempty:=⟨0,by simp [S]⟩
  obtain ⟨j,hj,hMin⟩:=S.exists_min_image (fun j=>f j-t*j) hS
  have hV:V.Nonempty:=⟨j,Finset.mem_filter.mpr ⟨hj,hMin⟩⟩
  have hEq:dwContact m f t=V.min' hV:=by unfold dwContact;dsimp only;rw [dif_pos hV]
  have hMem:V.min' hV∈V:=Finset.min'_mem _ _
  obtain ⟨hMS,hM⟩:=Finset.mem_filter.mp hMem
  rw [hEq]
  refine ⟨by have h:=Finset.mem_range.mp hMS;omega,?_,?_⟩
  · intro k hk
    exact hM k (Finset.mem_range.mpr (by omega))
  · intro k hk hMin'
    exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      fun i hi=>hMin' i (by have h:=Finset.mem_range.mp hi;omega)⟩)

theorem dwContact_mono (m:ℕ)(f:ℕ → ℝ):Monotone (dwContact m f):=by
  intro t t' htt
  by_cases hEq:t=t'
  · rw [hEq]
  · have htt':t < t':=lt_of_le_of_ne htt hEq
    let a:=dwContact m f t
    let b:=dwContact m f t'
    have ha:=dwContact_spec m f t
    have hb:=dwContact_spec m f t'
    have h1:=ha.2.1 b hb.1
    have h2:=hb.2.1 a ha.1
    by_contra! hBad
    have hBadR:(b:ℝ) < a:=by exact_mod_cast hBad
    nlinarith only [h1,h2,mul_pos (sub_pos.mpr htt') (sub_pos.mpr hBadR)]

theorem dwContact_zero {m:ℕ}{f:ℕ → ℝ}(h:∀j ≤ m,f 0 ≤ f j):
    dwContact m f 0=0:=by
  have hh:dwContact m f 0 ≤ 0:=(dwContact_spec m f 0).2.2 0 (Nat.zero_le _)
    (fun j hj=>by simpa using h j hj)
  omega

theorem dwContact_upper_end {m:ℕ}{f:ℕ → ℝ}{t:ℝ}(ht:2 < t)
    (h:∀i ≤ m,∀j ≤ m,i ≤ j → f j-f i ≤ 2*((j:ℝ)-i)):
    dwContact m f t=m:=by
  let a:=dwContact m f t
  have ha:=dwContact_spec m f t
  have hh:=ha.2.1 m le_rfl
  by_contra! hne
  have hlt:a < m:=lt_of_le_of_ne ha.1 hne
  have hltR:(a:ℝ) < m:=by exact_mod_cast hlt
  have hBound:=h a ha.1 m le_rfl ha.1
  nlinarith only [hh,hBound,mul_pos (sub_pos.mpr ht) (sub_pos.mpr hltR)]

/-- Two consecutive thresholds determine a genuine supported block.
Every intermediate scale has the lower slope, and the endpoint has
the next threshold as an upper slope. -/
theorem dwContact_interval {m:ℕ}{f:ℕ → ℝ}{t t':ℝ}(htt:t ≤ t'):
    let a:=dwContact m f t
    let b:=dwContact m f t'
    a ≤ b ∧ b ≤ m ∧ 
    (∀j, a ≤ j → j ≤ b → t*((j:ℝ)-a) ≤ f j-f a) ∧ 
    f b-f a ≤ t'*((b:ℝ)-a):=by
  intro a b
  have ha:=dwContact_spec m f t
  have hb:=dwContact_spec m f t'
  have hab:a ≤ b:=dwContact_mono m f htt
  refine ⟨hab,hb.1,?_,?_⟩
  · intro j hj hjb
    have hh:=ha.2.1 j (hjb.trans hb.1)
    dsimp [a] at *;linarith
  · have hh:=hb.2.1 a ha.1
    dsimp [a,b] at *;linarith

end
end R532.OS29
