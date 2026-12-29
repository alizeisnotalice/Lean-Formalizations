module
public import R532.CubicStoppingTableLocal

@[expose] public section
namespace R532
open Filter Set Finset
open scoped Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 8000000

/-- A single physical frequency table, independent of the terminal length.
The lower weight and mild subpower upper bound are subsequently checked for
the actual logarithmic weight. -/
theorem cubic_actual_frequency_table {α a B K Kt η Xmin:ℝ}
    (hα:0<α)(hα1:α<1)(ha:0<a)(hB:0<B)(hK:1≤K)(hKt:0<Kt)(hη:0<η)
    (D:ℕ)(hDα:96≤(D:ℝ)*α)(hD1:16≤(D:ℝ)*(1-α))(hD:16≤D)
    (w:ℝ→ℝ)(hw:∀ᶠ y:ℝ in atTop,1≤w y ∧ w y≤y^(α/24)):
    ∃N₀≥max 2 Xmin,∃S:CubicStopSchedule,
      S.a=a ∧ S.B=B ∧
      (∀j,let N:=cubicTableFreq N₀ D (j+1)
       S.r j=cubicTableR α a N ∧ S.v j=cubicTableV α N ∧
       S.ε j=cubicTableDelay α a Kt N ∧ S.c j=(w N)⁻¹^2 ∧ S.amp j=K/w N ∧
       S.dz j=K*N ∧ S.du j=K*N^2 ∧ S.lo j=N/(4*Real.pi) ∧ S.hi j=N/Real.pi) ∧
      (∀j,1≤w (cubicTableFreq N₀ D (j+1))) ∧
      (∀j,S.amp j≤K) ∧
      (∀n,∑j∈Finset.range n,S.loss j≤η/2) ∧
      (∀n,S.tailSum n≤1) ∧
      (∀j,S.wcell j=cubicTableWidth (cubicTableFreq N₀ D j)):=by
  have hK0:0<K:=zero_lt_one.trans_le hK
  have hD2:2≤D:=by omega
  have hLocal:=cubic_table_local_bound hα hα1 ha hB hK hKt hη D hDα hD1 hD w hw
  obtain ⟨N₀,hLocalN⟩:=eventually_atTop.mp (hLocal.and ((eventually_ge_atTop (max 2 Xmin)).and
    (cubicTable_eventual_small (C:=1) (p:= -3) (ε:=2*B) (by norm_num) (by positivity))))
  have hN:(2:ℝ)≤N₀:=(le_max_left _ _).trans (hLocalN N₀ le_rfl).2.1
  let N:=cubicTableFreq N₀ D
  have hNge:∀j,N₀≤N j:=cubicTableFreq_ge (by linarith) (by omega)
  have hNpos:∀j,0<N j:=fun j=>by linarith [hNge j]
  have hSucc:∀j,N (j+1)=(N j)^D:=cubicTableFreq_succ _ _
  have hF:∀j,let x:=N j;let y:=N (j+1);let r:=cubicTableR α a y;let v:=cubicTableV α y
      let ε:=cubicTableDelay α a Kt y;let c:ℝ:=(w y)⁻¹^2
      2≤x ∧ 1≤w y ∧ x*8≤y ∧ r≤19*a*v ∧ cubicTableWidth y≤r ∧
      cubicTableWidth x≤1/(4*K*x) ∧
      ε+cubicTableWidth y≤a/(8*x) ∧
      (2*K*x^2)*(ε+cubicTableWidth y)≤c/8 ∧
      (K*y^2)*(2*cubicTableWidth y)≤c/8 ∧
      (4*B/cubicTableWidth x)*(20*a*v+r)≤η/(4*x) ∧
      (K/w y)/(1+(1/(4*K*x))/r)≤1/x:=by
    intro j;dsimp only;rw [hSucc];exact (hLocalN (N j) (hNge j)).1
  have hWeight:∀j,1≤w (N (j+1)):=fun j=>(hF j).2.1
  have hWeightPos:∀j,0<w (N (j+1)):=fun j=>zero_lt_one.trans_le (hWeight j)
  have hInv:∀j,(N j)⁻¹≤N₀⁻¹*(1/2:ℝ)^j:=cubicTableFreq_inv_geom hN hD2
  have hInv':∀j,(N j)⁻¹≤(1/2:ℝ)^(j+1):=by
    intro j
    have H:N₀⁻¹≤(1/2:ℝ):=by
      have HH:0<N₀:=by linarith
      calc
        _≤(2:ℝ)⁻¹:=(inv_le_inv₀ HH (by norm_num)).mpr hN
        _=_:=by norm_num
    exact (hInv j).trans ((mul_le_mul_of_nonneg_right H (by positivity)).trans_eq (by rw [pow_succ];ring))
  have hTnext:∀j,
      a/4-a/8*(1/2:ℝ)^j+cubicTableDelay α a Kt (N (j+1))+cubicTableWidth (N (j+1))≤
        a/4-a/8*(1/2:ℝ)^(j+1):=by
    intro j
    have hDelay: cubicTableDelay α a Kt (N (j+1))+cubicTableWidth (N (j+1))≤a/(8*N j):=(hF j).2.2.2.2.2.2.1
    have HH:a/(8*N j)≤a/8*(1/2:ℝ)^(j+1):=by
      rw [show a/(8*N j)=a/8*(N j)⁻¹ by ring]
      exact mul_le_mul_of_nonneg_left (hInv' j) (by positivity)
    rw [pow_succ] at HH ⊢
    linarith
  let S:CubicStopSchedule:=
    { a:=a
      B:=B
      wcell:=fun j=>cubicTableWidth (N j)
      r:=fun j=>cubicTableR α a (N (j+1))
      v:=fun j=>cubicTableV α (N (j+1))
      ε:=fun j=>cubicTableDelay α a Kt (N (j+1))
      c:=fun j=>(w (N (j+1)))⁻¹^2
      amp:=fun j=>K/w (N (j+1))
      dz:=fun j=>K*N (j+1)
      du:=fun j=>K*(N (j+1))^2
      lo:=fun j=>N (j+1)/(4*Real.pi)
      hi:=fun j=>N (j+1)/Real.pi
      lz:=fun j=>2*K*N j
      lu:=fun j=>2*K*(N j)^2
      T:=fun j=>a/4-a/8*(1/2:ℝ)^j
      tail:=fun j=>(1/2:ℝ)^(j+1)
      a_pos:=ha
      B_pos:=hB
      width_pos:=fun j=>Real.rpow_pos_of_pos (hNpos j) _
      width_initial:=by simpa [N,cubicTableFreq,cubicTableWidth] using (hLocalN N₀ le_rfl).2.2
      r_pos:=fun j=>by unfold cubicTableR;exact mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos (hNpos _) _)
      v_pos:=fun j=>by unfold cubicTableV;exact mul_pos hα (Real.rpow_pos_of_pos (hNpos _) _)
      r_sep:=fun j=>(hF j).2.2.2.1
      width_le:=fun j=>(hF j).2.2.2.2.1
      delay_nonneg:=fun j=>by unfold cubicTableDelay;exact (mul_pos (mul_pos hKt (Real.rpow_pos_of_pos ha _)) (Real.rpow_pos_of_pos (hNpos _) _)).le
      coeff_pos:=fun j=>pow_pos (inv_pos.mpr (hWeightPos j)) _
      amp_nonneg:=fun j=>div_nonneg hK0.le (hWeightPos j).le
      dz_nonneg:=fun j=>mul_nonneg hK0.le (hNpos _).le
      du_nonneg:=fun j=>by positivity
      lz_pos:=fun j=>mul_pos (mul_pos (by norm_num) hK0) (hNpos _)
      lu_nonneg:=fun j=>by positivity
      time_initial:=by norm_num;linarith
      time_bound:=fun j=>by
        have H:0≤a/8*(1/2:ℝ)^j:=by positivity
        linarith
      time_next:=hTnext
      zlip_next:=fun j=>by
        have h:= (hF j).2.2.1
        have H:2*N j≤N (j+1):=by linarith [hNpos j]
        nlinarith only [mul_le_mul_of_nonneg_left H hK0.le]
      ulip_next:=fun j=>by
        have h:= (hF j).2.2.1
        have H:2*N j≤N (j+1):=by linarith [hNpos j]
        have HH:=pow_le_pow_left₀ (mul_nonneg (by norm_num) (hNpos j).le) H 2
        have H3:2*(N j)^2≤(N (j+1))^2:=by nlinarith
        nlinarith only [mul_le_mul_of_nonneg_left H3 hK0.le]
      prev_length:=fun j=>by
        convert (hF j).2.2.2.2.2.1 using 1 <;> ring
      prev_error:=fun j=>(hF j).2.2.2.2.2.2.2.1
      cell_error:=fun j=>(hF j).2.2.2.2.2.2.2.2.1
      band_pos:=fun j=>div_pos (hNpos _) (by positivity)
      band_nonempty:=fun j=>by
        apply div_le_div_of_nonneg_left (hNpos _).le Real.pi_pos
        linarith [Real.pi_pos]
      band_sep:=fun j=>by
        have h: N (j+1)*8≤N (j+2):=(hF (j+1)).2.2.1
        apply (le_div_iff₀ (by positivity:0 < 4*Real.pi)).mpr
        calc
          _=N (j+1)*8:=by field_simp [Real.pi_ne_zero] <;> ring
          _≤_:=h
      tail_nonneg:=fun j=>by positivity
      tail_bound:=fun j=>by
        have h: (K/w (N (j+1)))/(1+(1/(4*K*N j))/cubicTableR α a (N (j+1)))≤1/N j:=(hF j).2.2.2.2.2.2.2.2.2.2
        rw [show 2*(2*K*N j)=4*K*N j by ring]
        exact h.trans (by rw [one_div];exact hInv' j) }
  refine ⟨N₀,(hLocalN N₀ le_rfl).2.1,S,rfl,rfl,fun j=>⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,hWeight,
    fun j=>div_le_self hK0.le (hWeight j),?_,?_,fun _=>rfl⟩
  · intro n
    calc
      _ ≤ ∑j∈Finset.range n,η/(4*N j):=Finset.sum_le_sum (fun j hj=>(hF j).2.2.2.2.2.2.2.2.2.1)
      _ ≤ ∑j∈Finset.range n,(η/4)*(1/2:ℝ)^(j+1):=Finset.sum_le_sum (fun j hj=>by
        rw [show η/(4*N j)=η/4*(N j)⁻¹ by ring]
        exact mul_le_mul_of_nonneg_left (hInv' j) (by positivity))
      _ = (η/8)*(∑j∈Finset.range n,(1/2:ℝ)^j):=by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j hj;rw [pow_succ];ring
      _ ≤ η/8*2:=mul_le_mul_of_nonneg_left (sum_geometric_two_le n) (by positivity)
      _ ≤ _:=by linarith
  · intro n
    change (∑j∈Finset.range n,(1/2:ℝ)^(j+1))≤1
    calc
      _=(1/2:ℝ)*(∑j∈Finset.range n,(1/2:ℝ)^j):=by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j hj;rw [pow_succ];ring
      _≤(1/2:ℝ)*2:=mul_le_mul_of_nonneg_left (sum_geometric_two_le n) (by norm_num)
      _=1:=by norm_num

end
end R532
