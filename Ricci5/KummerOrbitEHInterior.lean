import Ricci5.KummerOrbitEHChart

variable [flatShapeData : Ricci5.Kummer.FlatShape]
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Quaternion Manifold
namespace Ricci5.Kummer.Forms.IndependentMarking
open CanonicalForm CapMetric PeriodFrame Gram CapVolume RealGeometry RadialHodge RealCoordinates
local notation "∞" => (⊤ : ℕ∞)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open DifferentialGeometry

open FourierTransform LineDeriv
open scoped SchwartzMap

open PeriodChart Matrix

open FibreWeight
open RealGeometry.GaugeWeight (radiusAt radius_lower radius_pow)


set_option synthInstance.maxSize 8192
open Metric

set_option synthInstance.maxHeartbeats 500000
local instance instEHInteriorTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {c C ε : ℝ} {a : ModeConstants c C} {ι : Type}

theorem EHChart.omega_grid (q : ι → EHChart a ε) :
    ∀ n, GridJets (fun _ : ι => a.ball)
      (fun j u => ((q j).amount • (q j).omega u) ∘ modeContraction) n := by
  apply grid_mode_interior (B:=fun j => (q j).g.frame)
    (V:=fun j u => (q j).amount • (q j).omega u) (G:=a.Q 0)
  · exact fun j _ hu _ hx => (q j).frame_full_region hu hx
  · exact fun j u hu x hx => ((q j).g.frame_regular hu hx).comp
      (f:=fun y : C2 => (u,y)) x (contDiffAt_const.prodMk contDiffAt_id)
  · exact ((GluingChart.frame_jets a ε).reindex (fun j => (q j).g)).frame_grid
      isOpen_ball (convex_ball _ _)
  · exact fun j _ hu => ((q j).scaled_system hu).1
  · exact fun j _ hu => ((q j).scaled_system hu).2
  intro n
  refine ⟨a.W n,a.wp n,?_⟩
  intro i l u len grid
  rw [← len]
  exact (q i).omega_mass grid

theorem GluingEstimate.reverse_scaled (e : GluingEstimate a ε) :
    FamilyJets a.ball (fun _ => 1)
      (fun i : GluingChart a ε => fun v => i.square⁻¹ • (i.frame - i.raw) v) := by
  have n := (e.triple.grow (η:=GluingChart.square) (fun i => i.wt_pos.le) (fun i => i.wt_le)).smul
    isOpen_ball (fun _ => -1)
  simp only [abs_neg,abs_one,mul_one] at n
  have w : FamilyJets a.ball GluingChart.square
      (fun i : GluingChart a ε => i.frame - i.raw) := by
    apply n.congr isOpen_ball
    intro i u _ x _
    simp
  exact w.normalize isOpen_ball (fun i => i.square_pos)

theorem GluingEstimate.error_grid (e : GluingEstimate a ε) (hc : 0 < c) (q : ι → EHChart a ε) :
    ∀ n, GridJets (fun _ : ι => a.ball)
      (fun j u => (q j).error u ∘ modeContraction) n := by
  obtain ⟨G,reg⟩ := EHChart.raw_region a ε hc
  apply grid_forced_interior (B:=fun j => (q j).g.raw)
    (V:=fun j => (q j).error) (G:=G)
  · exact fun j => reg (q j)
  · exact fun j u hu x _ => ((q j).g.raw_regular hu x).comp
      (f:=fun y : C2 => (u,y)) x (contDiffAt_const.prodMk contDiffAt_id)
  · exact ((GluingChart.raw_jets e.triple).reindex (fun j => (q j).g)).frame_grid
      isOpen_ball (convex_ball _ _)
  · exact fun j _ hu => (q j).error_closed hu
  · apply grid_forcing ((e.reverse_scaled.reindex (fun j => (q j).g)).frame_grid
      isOpen_ball (convex_ball _ _)) (EHChart.omega_grid q)
    intro j u hu x hx
    let i := q j
    have h := modeContraction_self hx
    exact core_equation i.g.square_pos (i.alpha_system hu _ h).2.2 ((i.omega_system hu).2 _ h)
  intro n
  refine ⟨2 / (1/64:ℝ)^4 * (a.O n + a.N n)^2,by positivity,?_⟩
  intro i l u len grid
  rw [← len]
  exact (q i).error_mass grid

theorem GluingEstimate.error_jets (e : GluingEstimate a ε) (hc : 0 < c) :
    FamilyJets a.ball (fun _ => 1)
      (fun i : EHChart a ε => fun u => i.error u ∘ modeContraction) := by
  apply family_of_grids isOpen_ball
  · exact fun i _ hu _ hx => i.error_regular hu hx
  exact fun n => e.error_grid hc GridSample.idx n

theorem EHChart.scaled_omega (a : ModeConstants c C) (ε : ℝ) :
    FamilyJets a.ball (fun _ => 1)
      (fun i : EHChart a ε => fun u => (i.amount • i.omega u) ∘ modeContraction) := by
  apply family_of_grids isOpen_ball
  · exact fun i u hu x hx => ((i.g.mode i.b).omega_regular u hu x hx).const_smul i.amount
  exact fun n => EHChart.omega_grid GridSample.idx n

end Ricci5.Kummer.Forms.IndependentMarking
