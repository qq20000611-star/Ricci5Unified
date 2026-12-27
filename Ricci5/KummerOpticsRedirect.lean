import Ricci5.KummerOpticsRelocate

/-! # Pull a unit window back by a smooth spatial family and the true parabolic clock -/
set_option maxHeartbeats 900000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace Ricci5.Optics

open Kummer.AxisHeat Parametrix AtlasHeat
open Metric Cylinder Upgrade Weighted
variable {I : Type*} {l : Filter I} {α M t T r R : ℝ} {x : E} {z y : Y}
  {f g : I → Field} {F : Field} {b : Bool}

open Reading (Admits early start center)
open Microscope (atTime)
variable {S s v u : ℝ} {p : Ultrafilter I} {σ δ τ R₀ D : I → ℝ}

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {a : I → P} {q : P}
  {φ : P → E → E}

def redirect (D σ δ τ R₀ : I → ℝ) (φ : P → E → E) (a : I → P) :=
  Lens.move (fun i => offset (D i) (R₀ i) (τ i) (σ i)) (fun i => (δ i/R₀ i)^2) φ a

theorem Timed.center (k : Timed l T D σ δ z) :
    ∀ᶠ i in l, atTime (σ i) (δ i) z ∈ Icc 0 (D i) := by
  obtain ⟨A,m,B,d,f⟩ := Filter.mem_prod_iff.mp k.maps
  filter_upwards [m] with i h using @f (i,z) ⟨h,mem_of_mem_nhdsWithin k.member d⟩

theorem Target.redirects (h : Target l D σ δ τ R₀ z r) (k : Timed l T D σ δ z)
    (e : Fraction α) (g : Tendsto (fun n => center (D n) (R₀ n) (τ n)) l (𝓝 t))
    (d : Tendsto a l (𝓝 q)) (m : ContDiffAt ℝ ∞ (Function.uncurry φ) (q,z.2))
    (u : φ q z.2 = 0) :
    Lens.Strong l T 1 α (redirect D σ δ τ R₀ φ a) z (t,0) := by
  have v := Lens.moving e d (h.start_limit g) (h.ratio.pow 2) m (h.lands k)
  rw [sub_add_cancel,u] at v
  exact v

theorem location (h : Target p D σ δ τ R₀ z r) :
    ∃ t b, Tendsto (fun i => center (D i) (R₀ i) (τ i)) p (𝓝 t) ∧
      (∀ᶠ i in p, early (R₀ i) (τ i) = b) ∧ region b ∈ 𝓝[slab 1] (t,(0:E)) := by
  obtain ⟨b,d⟩ : ∃ b, ∀ᶠ i in p, early (R₀ i) (τ i) = b := by
    by_cases u : ∀ᶠ i in p, early (R₀ i) (τ i) = true
    · exact ⟨true,u⟩
    exact ⟨false,(Ultrafilter.eventually_not.mpr u).mono fun _ v => by simpa using v⟩
  obtain ⟨t,_,e⟩ := ultra_compact (p:=p) (u:=fun i => center (D i) (R₀ i) (τ i))
    (isCompact_Icc (a:=Weighted.start b) (b:=1)) (by
      filter_upwards [h.valid,d] with i v j
      rw [←j]
      exact v.marked)
  exact ⟨t,b,e,d,center_nhds h.valid d e⟩

end Ricci5.Optics
