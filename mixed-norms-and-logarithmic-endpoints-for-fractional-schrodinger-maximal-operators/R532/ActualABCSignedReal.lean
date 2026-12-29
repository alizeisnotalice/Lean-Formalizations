module
public import R532.ActualABCSignedStrong
public import R532.OS29.QuantileNC
@[expose] public section
namespace R532.OS29
open Finset Set
open scoped Classical Pointwise
noncomputable section
set_option maxHeartbeats 1000000

theorem abcPhysical_spGrid {d:ℝ}(hd:0 < d)(X:Finset ℝ)
    (hGrid:∀x∈X,∃j:ℤ,x=d*(j:ℝ)):
    abcPhysical d (spGrid d X)=X:=by
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hj
    obtain ⟨i,hi⟩:=hGrid z hz
    rw[hi,abcFloor_grid hd]
    rwa[←hi]
  · intro hx
    obtain ⟨j,rfl⟩:=hGrid x hx
    exact Finset.mem_image.mpr ⟨j,by rw[←abcFloor_grid hd j];exact Finset.mem_image_of_mem _ hx,rfl⟩

theorem abcSlopeNC_spGrid {d:ℝ}(hd:0 < d)(X:Finset ℝ)
    (hGrid:∀x∈X,∃j:ℤ,x=d*(j:ℝ)){t H:ℝ}
    (hNC:lineNC d t H X):
    abcSlopeNC d t H (spGrid d X) (fun j:ℤ=>d*(j:ℝ)):=by
  have hEq:=abcPhysical_spGrid hd X hGrid
  have hCard:(spGrid d X).card=X.card:=(abcPhysical_card hd (spGrid d X)).symm.trans (congrArg Finset.card hEq)
  intro u r hr
  have H':abcPhysical d ((spGrid d X).filter (fun j:ℤ=>|d*(j:ℝ)-u| ≤ r))=X.filter (fun x:ℝ=>|x-u| ≤ r):=by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2⟩
    · intro hx
      have hx':x∈abcPhysical d (spGrid d X):=hEq.symm ▸ (Finset.mem_filter.mp hx).1
      obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hx'
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,(Finset.mem_filter.mp hx).2⟩,rfl⟩
  rw[←abcPhysical_card hd ((spGrid d X).filter (fun j:ℤ=>|d*(j:ℝ)-u| ≤ r)),H',hCard]
  exact hNC u r hr

/-- Literal finite-real-grid signed input in the notation used by the
OS23 geometric induction. -/
theorem abc_strong_signed_real {α β γ:ℝ}
    (hβ:0 < β)(hβα:β ≤ α)(hα:α < 1)(hγ:0 < γ)(hγ1:γ ≤ 1)(hSum:α < β+γ):
    ∃χ:ℝ,0 < χ ∧ χ ≤ 1/2 ∧ ∃n₀:ℕ,∀n≥n₀,
      ∀A:Finset ℝ,A.Nonempty→(A.card:ℝ) ≤ (delta n)^(-α)→
      (∀a∈A,∀b∈A,a≠b→delta n ≤ |a-b|)→
      ∀B C:Finset ℝ,B.Nonempty→C.Nonempty→
      (∀b∈B,b∈Icc (0:ℝ) 1)→(∀c∈C,|c| ≤ 1)→
      (∀b∈B,∃j:ℤ,b=delta n*(j:ℝ))→(∀c∈C,∃j:ℤ,c=delta n*(j:ℝ))→
      lineNC (delta n) β ((delta n)^(-χ)) B→lineNC (delta n) γ ((delta n)^(-χ)) C→
      ∃c∈C,∀G:Finset (ℝ×ℝ),G⊆A×ˢB→
        (delta n)^χ*(A.card:ℝ)*B.card ≤ G.card→
        (delta n)^(-χ)*A.card < spN (delta n) (G.image (fun p=>p.1+c*p.2)):=by
  obtain ⟨χ,hχ,hχ1,N,hTh⟩:=abc_strong_signed hβ hβα hα hγ hγ1 hSum
  refine ⟨χ,hχ,hχ1,N,?_⟩
  intro n hn A hA hAc hSep B C hB hC hBb hCb hBg hCg hBnc hCnc
  have hd:=delta_pos n
  have hBphys:=abcPhysical_spGrid hd B hBg
  have hCphys:=abcPhysical_spGrid hd C hCg
  have hBb':∀x∈spGrid (delta n) B,delta n*(x:ℝ)∈Icc (0:ℝ) 1:=by
    intro x hx
    exact hBb _ (hBphys ▸ Finset.mem_image_of_mem _ hx)
  have hCb':∀x∈spGrid (delta n) C,|delta n*(x:ℝ)| ≤ 1:=by
    intro x hx
    exact hCb _ (hCphys ▸ Finset.mem_image_of_mem _ hx)
  have H:=hTh n hn A hA hAc hSep (spGrid (delta n) B) (spGrid (delta n) C) (hB.image _) (hC.image _)
    hBb' hCb' (abcSlopeNC_spGrid hd B hBg hBnc) (abcSlopeNC_spGrid hd C hCg hCnc)
  rwa[hBphys,hCphys] at H
end
end R532.OS29
