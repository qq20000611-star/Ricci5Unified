import Ricci5.KummerSafetySmall
import Ricci5.KummerOpticsUniform
import Ricci5.KummerPortalTest

/-! # Families of admissible nonlinear states on shrinking final slabs -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Parcel

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix Upgrade Cylinder
open Kummer.Residual (Jet Frame Form Space)
open ALE (Spin)
open Canvas (Room)
open Safety (budget)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open Outside (ρ component)
variable [FlatShape] {L : Setup} {a : Stage L} {b : Bool} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}

structure Run (L : Setup) (c : ℝ) (p : Ultrafilter ℕ) where
  nn : 0 ≤ c
  heavy : (L.p.m : ℝ)+1/2 ≤ c+1
  index : ℕ → Stage L
  state : ℕ → Tensor
  approach : Tendsto (fun i => (index i).size) p (𝓝 0)
  mem : ∀ i, state i ∈ Pond.states L c (index i).l (budget (index i).l)

theorem bounded (e : 0 ≤ c+1) (m : Convey.Expanded c a U M) :
    (CapLens.scope e a).bound U M := by
  intro k j
  have h : (CapLens.scope e a).read k = Optics.chart c (CapLens.choose a k) := rfl
  rw [h]
  exact ((m _ j).restrict (fun z d => ⟨Weighted.sub _ d,Optics.within d⟩)).bound

namespace Run
variable (w : Run L c p)

def error (i : ℕ) := Safety.budget (w.index i).l
def unit (i : ℕ) := (w.error i)⁻¹ • w.state i
def force (i : ℕ) :=
  Rhythm.source L (w.index i).l (w.index i).H (w.state i)

theorem pos (i : ℕ) : 0 < w.error i := Safety.pos (w.index i).small
include w in
theorem exponent : 0 ≤ c+1 := add_nonneg w.nn one_pos.le

theorem expanded (i : ℕ) : Convey.Expanded c (w.index i) (w.unit i) 1 := by
  have h : Convey.Expanded c (w.index i) (w.state i) (w.error i) :=
    Pond.expanded (w.mem i) rfl
  have g := h.scale (inv_pos.mpr (w.pos i))
  rw [inv_mul_cancel₀ (w.pos i).ne'] at g
  exact g

def archive : Optics.GroupData (L:=L) w.exponent p 0 where
  index := w.index
  U := w.unit
  F := 0
  coeff := 0
  error := 0
  approach := w.approach
  decay := tendsto_const_nhds
  nn _ := le_rfl
  regular i := Ward.regular (w.expanded i)
  rates _ := (Stage.Scope.trivial _).2
  cost _ := by simp
  estimate i := bounded _ (w.expanded i)

theorem small : Tendsto (fun i => (w.index i).l) p (𝓝[>] 0) :=
  w.archive.small

theorem active : ∀ᶠ i in p, Portal.Active (w.index i) (w.state i) (w.force i) := by
  filter_upwards [w.small.eventually (Pond.prepared L),w.small.eventually
    (Safety.safe w.heavy w.nn)] with i m n using Portal.active m n (w.mem i)

end Run

end Ricci5.Parcel
