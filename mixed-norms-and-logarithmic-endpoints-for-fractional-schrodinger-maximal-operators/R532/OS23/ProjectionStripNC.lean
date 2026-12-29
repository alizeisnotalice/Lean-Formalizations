module
public import R532.OS23.ProjectionStripRegular

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 3500000

/-- At the actual half-scale, the occupied squares near the reference
projection tube and within an along-tube horizontal range. -/
def coarseTubeRange (m:ℕ)(θ W R:ℝ)(P:Finset GridPoint)(p:GridPoint):Finset GridPoint:=
    (coarseTubeStrip m θ W P p).filter
      (fun q=>|gridX (delta m) q-gridX (delta (2*m)) p|≤R)

theorem abcChartB_ball_capture {m:ℕ}{θ W r z:ℝ}{a:ℤ}{F P:Finset GridPoint}
    (hF:F⊆P)(hBox:∀p∈P,inBox (2*m) p)(hW:0 ≤ W)(hθ:|θ|≤1)(hr:delta m ≤ r)
    (hB:((abcChartB m θ a (stripPoints (2*m) m θ a F)).filter (fun y=>|y-z|≤r)).Nonempty):
    ∃p∈stripPoints (2*m) m θ a F,
      ((abcChartB m θ a (stripPoints (2*m) m θ a F)).filter (fun y=>|y-z|≤r)).card≤
        (coarseTubeRange m θ (W+4) (3*r) P p).card:=by
  let Q:=stripPoints (2*m) m θ a F
  let B:= (abcChartB m θ a Q).filter (fun y=>|y-z|≤r)
  obtain ⟨y,hy⟩:=hB
  obtain ⟨hyB,hyDist⟩:=Finset.mem_filter.mp hy
  rw [abcChartB_image] at hyB
  obtain ⟨q,hq,hqy⟩:=Finset.mem_image.mp hyB
  obtain ⟨p,hp,hpq⟩:=Finset.mem_image.mp hq
  refine ⟨p,hp,?_⟩
  have hsub:B⊆(coarseTubeRange m θ (W+4) (3*r) P p).image (gridX (delta m)):=by
    intro x hx
    obtain ⟨hxB,hxDist⟩:=Finset.mem_filter.mp hx
    rw [abcChartB_image] at hxB
    obtain ⟨q',hq',rfl⟩:=Finset.mem_image.mp hxB
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hq'
    obtain ⟨hpF,hpa⟩:=Finset.mem_filter.mp hp
    obtain ⟨huF,hua⟩:=Finset.mem_filter.mp hu
    have hpP:=hF hpF
    have huP:=hF huF
    refine Finset.mem_image.mpr ⟨coarseLabel m u,Finset.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
    · exact coarseTubeStrip_capture hW hθ (by simpa using (delta_pos m).le) (hBox p hpP) (hBox u huP)
        (hpa.trans hua.symm) (show u∈projectionNear (2*m) θ W P u by
          exact Finset.mem_filter.mpr ⟨huP,by simp;positivity [delta_pos (2*m)]⟩)
    · have hOff:=offsets_general m m p
      rw [show m+m=2*m by omega,hpq,hqy] at hOff
      have hpy:|y-gridX (delta (2*m)) p|≤delta m:=by rw [abs_sub_comm,abs_of_nonneg hOff.1];exact hOff.2.1.le
      have hh:=abs_sub_le (gridX (delta m) (coarseLabel m u)) z y
      rw [abs_sub_comm z y] at hh
      have hh':=abs_sub_le (gridX (delta m) (coarseLabel m u)) y (gridX (delta (2*m)) p)
      linarith only [hh,hh',hxDist,hyDist,hpy,hr]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

theorem abcChartB_absolute_NC {m:ℕ}{θ W σ A:ℝ}{a:ℤ}{F P:Finset GridPoint}
    (hF:F⊆P)(hBox:∀p∈P,inBox (2*m) p)(hW:0 ≤ W)(hθ:|θ|≤1)(hA:0 ≤ A)
    (hRange:∀p∈stripPoints (2*m) m θ a F,∀r ≥ delta m,
      ((coarseTubeRange m θ (W+4) (3*r) P p).card:ℝ) ≤ A*(r/delta m)^σ):
    ∀r ≥ delta m,∀z:ℝ,
      (((abcChartB m θ a (stripPoints (2*m) m θ a F)).filter (fun y=>|y-z|≤r)).card:ℝ) ≤ A*(r/delta m)^σ:=by
  intro r hr z
  by_cases hB:((abcChartB m θ a (stripPoints (2*m) m θ a F)).filter (fun y=>|y-z|≤r)).Nonempty
  · obtain ⟨p,hp,hCount⟩:=abcChartB_ball_capture hF hBox hW hθ hr hB
    exact (by exact_mod_cast hCount : (((abcChartB m θ a (stripPoints (2*m) m θ a F)).filter (fun y=>|y-z|≤r)).card:ℝ)≤
      (coarseTubeRange m θ (W+4) (3*r) P p).card).trans (hRange p hp r hr)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg hA (Real.rpow_nonneg (div_nonneg ((delta_pos m).le.trans hr) (delta_pos m).le) _)

theorem abcChartB_relative_NC {m:ℕ}{θ W σ A L:ℝ}{a:ℤ}{F P:Finset GridPoint}
    (hF:F⊆P)(hBox:∀p∈P,inBox (2*m) p)(hW:0 ≤ W)(hθ:|θ|≤1)(hA:0 ≤ A)(hL:0 < L)
    (hMass:(delta m)^(-σ)/L ≤ (abcChartB m θ a (stripPoints (2*m) m θ a F)).card)
    (hRange:∀p∈stripPoints (2*m) m θ a F,∀r ≥ delta m,
      ((coarseTubeRange m θ (W+4) (3*r) P p).card:ℝ) ≤ A*(r/delta m)^σ):
    lineNC (delta m) σ (A*L) (abcChartB m θ a (stripPoints (2*m) m θ a F)):=by
  intro z r hr
  have h:=abcChartB_absolute_NC hF hBox hW hθ hA hRange r hr z
  have hp:0 < r:=(delta_pos m).trans_le hr
  rw [Real.div_rpow hp.le (delta_pos m).le,div_eq_mul_inv,←Real.rpow_neg (delta_pos m).le] at h
  have hMass':(delta m)^(-σ) ≤ (abcChartB m θ a (stripPoints (2*m) m θ a F)).card*L:=(div_le_iff₀ hL).mp hMass
  calc
    _ ≤ A*(r^σ*(delta m)^(-σ)):=by
      have he:∀(y:ℝ),|z-y|=|y-z|:=fun y=>abs_sub_comm _ _
      simpa only [he] using h
    _ ≤ A*(r^σ*((abcChartB m θ a (stripPoints (2*m) m θ a F)).card*L)):=by gcongr
    _ = _:=by ring

end
end R532.OS23
