import Ricci5.KummerFluxTest

/-! # Frozen time labels in the three spatial models -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Flux

open Kummer Kummer.Main Kummer.CanonicalForm Kummer.CapMetric Kummer.AxisHeat
open ProductAtlas AtlasHeat Parametrix Upgrade Cylinder
open Kummer.Residual (Jet Frame Form Space Sharp)
open ALE (Spin)
open Canvas (Room)
open Safety (budget)
open Panel (Stage)
open Reading (Probe)
open CapLens (Core RingAt)
open Outside (ρ component)
open Nonlinear (order)
open Parcel (Run amp)
variable [FlatShape] {L : Setup} {a : Stage L} {b : Bool} {U V : Tensor}
    {t r s c M l : ℝ} {z : Y} {x : E} {j : J} {p : Ultrafilter ℕ}
    {B : ℕ → Stage L} {i : ℕ}
    {w : Run L order p} {A : ∀ i, RingAt (w.index i)}
    {Q : ∀ i, Probe (w.index i)} {R : ∀ i, Core (w.index i)}

open Pencil (Stroke Sheet)

omit [FlatShape] in
theorem no_speed (S : Sheet C2) (u : Stroke) (r : ℝ) (p : C2) :
    Dormant (S.input ((silent u).dilate r) p) := by
  rw [silent_dilate]
  exact quiet _ _ _

def core_model {x : Reduction.Core} (h : Mark.Band x.1.value) (d : Bool) :
    Prepared (Reduction.cap d) x where
  cut p := (silent p.1,p.2)
  continuous := (silent_smooth.continuous.comp continuous_fst).prodMk continuous_snd
  ready := Reduction.cap_ready (x:=(silent x.1,x.2)) h d
  dormant p t := no_speed (Meridian.patch d) p.1 t p.2
  price _ _ := rfl
  same _ _ _ := replace rfl rfl _

def cut (p : Shelter.Point) : Shelter.Point := (p.1,silent p.2.1,p.2.2)

omit [FlatShape] in
theorem cut_continuous : Continuous cut :=
  continuous_fst.prodMk ((silent_smooth.continuous.comp continuous_snd.fst).prodMk
    continuous_snd.snd)

def ring_model {x : Shelter.Label} (h : Shelter.Allowed x.1) :
    Prepared Reduction.annulus x where
  cut p := (cut p.1,p.2)
  continuous := (cut_continuous.comp continuous_fst).prodMk continuous_snd
  ready := Reduction.ring_ready (x:=(cut x.1,x.2)) h
  dormant p t := no_speed (Shelter.cell p) p.1.2.1 t p.1.2.2
  price _ _ := rfl
  same _ _ _ := replace rfl rfl _

def outer_model {x : Bearing.Point} (h : 0 < flatNorm x.2.2) :
    Prepared Reduction.outer x where
  cut := cut
  continuous := cut_continuous
  ready := Reduction.outer_ready (x:=cut x) h
  dormant p t := quiet (Bearing.cell (p,t)) p.2.1 p.2.2
  price _ _ := rfl
  same _ _ _ := replace rfl rfl _

end Ricci5.Flux
