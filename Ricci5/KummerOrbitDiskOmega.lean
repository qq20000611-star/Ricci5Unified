import Ricci5.KummerOrbitDiskOrders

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
local instance instDiskOmegaTriple : AddCommGroup ChartTriple := (inferInstance : NormedAddCommGroup ChartTriple).toAddCommGroup

variable {P : BackgroundScale} {R d a : ℝ}
    {s : Labels → ModeSlice P R} {b : ModeSite}

def ModeSite.omega (b : ModeSite) (s : Labels → ModeSlice P R) (i : Tip)
    (u : Labels) := b.read (s u).M ((s u).negative i)

def ModeSite.familyFrame (b : ModeSite) (s : Labels → ModeSlice P R) (u : Labels) :=
  b.triple (s u).M (s u).A (s u).seq

theorem ModeSite.jointTriple.normal (h : b.jointTriple s (ball 0 d))
    (act : ∀ u ∈ ball (0:Labels) d, b.active (s u).M) (i : Tip)
    (u : Labels) (hu : u ∈ ball (0:Labels) d) :
    FlatSystem 0 modeBall (b.omega s i u) ∧
      ∀ x ∈ modeBall, capSymbol (b.familyFrame s u x) (b.omega s i u x) = 0 := by
  have reg : ContDiffOn ℝ ∞ (b.familyFrame s u) modeBall :=
    fun x hx => ((h u hu x hx).comp (f:=fun y : C2 => (u,y)) x
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  obtain ⟨c,k⟩ := (s u).data.normal_regular (s u).sol (s u).realises (s u).det (act u hu) reg i
  exact ⟨fun x hx => ⟨c.contDiffAt (isOpen_ball.mem_nhds hx),(k x hx).1,fderiv_const_apply _⟩,
    fun x hx => (capSymbol_zero_iff _ _).mpr (k x hx).2⟩

theorem ModeSite.jointTriple.symbol (h : b.jointTriple s (ball 0 d))
    (act : ∀ u ∈ ball (0:Labels) d, b.active (s u).M)
    (ha : a < d) :
    DiskSymbol (ball 0 a) (1/4) (fun u x => capSymbol (b.familyFrame s u x)) := by
  apply disk_symbol isOpen_ball (isCompact_closedBall _ a) ball_subset_closedBall
  · intro u hu x hx
    exact capSymbol_regular.contDiffAt.comp _ (h u (closedBall_subset_ball ha hu) x (modeDisk_sub hx))
  · intro u hu x hx
    exact capSymbol_negative (unitWedge_of_gram b.i ((s u).sol.local_gram b.i b.o b.hr b.ht
      (act u (closedBall_subset_ball ha hu) (modeDisk_sub hx))))

/-- Arbitrarily many spatial differentiations of the actual anti-self-dual
representative preserve smooth L² parameter dependence on smaller disks. -/
theorem ModeSite.jointTriple.omega_orders (h : b.jointTriple s (ball 0 d))
    (act : ∀ u ∈ ball (0:Labels) d, b.active (s u).M)
    {K N : ℝ} (reg : ModeWindowRegular s (ball 0 d) b K N)
    (ha : a < d) (i : Tip) (n : ℕ) :
    DiskOrder (ball 0 a) (1/4) n (b.omega s i) := by
  have inc : ball (0:Labels) a ⊆ ball 0 d := ball_subset_ball ha.le
  have sub : ball (0:C2) (1/4) ⊆ modeBall := ball_subset_closedBall.trans modeDisk_sub
  have f := h.normal act i
  apply (h.symbol act ha).homogeneous _ _ _ n
  · intro u hu x hx
    exact (f u (inc hu)).1 x (sub hx)
  · intro r hr
    obtain ⟨X,Y,_,cy,e⟩ := reg i
    apply ModeSite.disk_smooth (b:=b) isOpen_ball hr.2 _ (cy.mono inc)
    · exact fun u hu => (e u (inc hu)).2.1
    · intro u hu x hx
      exact ((f u (inc hu)).1 x (sub (closedBall_subset_ball hr.2 hx))).1.continuousAt.continuousWithinAt
  · exact fun u hu x hx => (f u (inc hu)).2 x (sub hx)

end Ricci5.Kummer.Forms.IndependentMarking
