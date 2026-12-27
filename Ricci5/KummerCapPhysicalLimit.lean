import Ricci5.KummerCapPhysicalWeight

variable [flatShapeData : Ricci5.Kummer.FlatShape]

/-! Obtain both the overlap law and the decay estimate on the complete
metric from an original bound measured with the varying metric. -/
noncomputable section
open Set Filter Topology Matrix
namespace Ricci5.Kummer.Concentration
open CanonicalForm CapMetric FibreWeight EHMaximum.RealChart
open Ricci5.LocalMetric Ricci5.LocalMetric.ShiftedSlice
open ChartCompactness
open DiagonalChart
namespace CapBlowup
variable {P : ℕ → BackgroundScale} {u : ℕ → OneForm} {b : ℕ → Tip} {ν r M : ℝ}
  {m : ℕ → Bool → R → Mat} {e : ℕ → ℝ}


variable {v : Bool → R → R}

theorem overlap_limit
    (h : CapRoughConvergence P (-ν) u b r (fun n i => rescale (P n) (m n i)) v)
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0)) : Overlap v := by
  let w := fun i p => readReal (v i (coord p))
  have hw (i p) : Tendsto (fun n => capNormal (P n).a (-ν) (u n) (b n) i p)
      atTop (𝓝 (w i p)) := by
    have hv : Tendsto (fun n => realCap (P n) (-ν) (u n) (b n) i (coord p))
        atTop (𝓝 (v i (coord p))) := tendsto_pi_nhds.mpr fun j =>
      ((h.covector i (fun _ => coord p) (coord p) tendsto_const_nhds).entries j).value
    simpa only [Function.comp_def,realCap,asReal,ContinuousLinearEquiv.symm_apply_apply,
      read_coeff,w] using read_real_cont.continuousAt.tendsto.comp hv
  have eq : (fun i => asReal (w i)) = v := by
    funext i x
    simp only [asReal,w,ContinuousLinearEquiv.apply_symm_apply,coeff_read]
  rw [← eq]
  exact asReal_overlap (cap_limit_agrees (b:=b) ha hw)

theorem physical_zero (hν : 0<ν) (hr : 0<r)
    (ha : Tendsto (fun n => (P n).a) atTop (𝓝 0))
    (h : CapRoughConvergence P (-ν) u b r (fun n i => rescale (P n) (m n i)) v)
    (hb : ∀ᶠ n in atTop, PointBound (P n) ν (u n) (b n) (m n) M) :
    ∀ i x, v i x=0 := by
  refine scaled_rough_zero one_pos hr hν h.smooth (overlap_limit h ha) ?_ ⟨M^2,0,?_⟩
  · intro i x
    exact (h.covector i (fun _ => x) x tendsto_const_nhds).harmonic
      (h.metric i (fun _ => x) x tendsto_const_nhds) (scaledCap_pos hr x) (h.residual i x)
  · intro i p _
    have J := h.metric i (fun _ => coord p) (coord p) tendsto_const_nhds
    have U := h.covector i (fun _ => coord p) (coord p) tendsto_const_nhds
    have t := U.length J (scaledCap_pos hr _).det_pos.ne'
    refine pair_decay (H:=scaledCap r) (v:=v i) (p:=p) (ν:=ν) (M:=M) ?_
    apply le_of_tendsto (t.const_mul _)
    filter_upwards [hb,cap_eventually_in_domain ha p] with n hn hf
    let f : affineDomain := ⟨_,hf⟩
    exact (weighted_eq (P n) ν (u n) (b n) i (m n i) f p rfl).ge.trans (hn i f)

end CapBlowup

end Ricci5.Kummer.Concentration
