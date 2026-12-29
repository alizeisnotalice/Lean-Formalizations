module
public import R532.ActualDiagonalEntropyVector
@[expose] public section
namespace R532
open Set Finset
open scoped Classical BigOperators
noncomputable section

theorem diagonal_entropy_telescoping (H:ℕ→ℝ)(B:ℝ)(hH:∀m,0≤H m∧H m≤B)
    (N k:ℕ)(hMon:Antitone H):
    (∑m∈Finset.range N,(H m-H (m+k)))≤(k:ℝ)*B:=by
  have hsum:∑m∈Finset.range N,(H m-H (m+k))=
    (∑m∈Finset.range k,H m)-(∑m∈Finset.range k,H (m+N)):=by
    have H1:=Finset.sum_range_add H k N
    have H2:=Finset.sum_range_add H N k
    rw[Nat.add_comm k N] at H1
    rw[Finset.sum_sub_distrib]
    simp_rw[Nat.add_comm _ k] 
    simp_rw[Nat.add_comm _ N]
    linarith
  rw[hsum]
  have hA:∑m∈Finset.range k,H m≤(k:ℝ)*B:=(Finset.sum_le_sum (fun m _=>(hH m).2)).trans_eq (by simp[nsmul_eq_mul])
  have hB:0≤∑m∈Finset.range k,H (m+N):=Finset.sum_nonneg fun m _=>(hH (m+N)).1
  linarith

theorem diagonal_entropy_exception_sum (H S:ℕ→ℝ)(B:ℝ)(hH:∀m,0≤H m∧H m≤B)
    (hMon:Antitone H)(N k:ℕ)(hS:∀m,diagonalEntropyC*S m≤H m-H (m+k)):
    (∑m∈Finset.range N,S m)≤(k:ℝ)*B/diagonalEntropyC:=by
  apply (le_div_iff₀ diagonalEntropyC_pos).mpr
  rw[mul_comm,Finset.mul_sum]
  exact (Finset.sum_le_sum (fun m _=>hS m)).trans (diagonal_entropy_telescoping H B hH N k hMon)
end
end R532
