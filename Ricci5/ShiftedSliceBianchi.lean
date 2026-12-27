import Ricci5.ShiftedSliceMarkedDefect

/-! Coordinate covariant derivative, divergence and Bianchi operator on a
fibre. All three use the Levi-Civita connection of the supplied metric. -/
noncomputable section
open Matrix Filter Topology
namespace Ricci5.LocalMetric.ShiftedSlice
local notation "D" => partialDeriv
local notation "Γ" => christoffel
variable {d : ℕ}
variable {g G T U : CoordinateSpace d → CoordinateMatrix d} {q : CoordinateSpace d}

def nablaTensor (g T : CoordinateSpace d → CoordinateMatrix d)
    (q : CoordinateSpace d) (i j k : Fin d) :=
  D (fun y => T y j k) i q - (∑ l, Γ g q l i j * T q l k) -
    ∑ l, Γ g q l i k * T q j l

def fibreDiv (g T : CoordinateSpace d → CoordinateMatrix d)
    (q : CoordinateSpace d) (j : Fin d) :=
  ∑ i, ∑ k, (g q)⁻¹ i k * nablaTensor g T q i j k

def fibreTrace (g T : CoordinateSpace d → CoordinateMatrix d)
    (q : CoordinateSpace d) := trace ((g q)⁻¹*T q)

def bianchi (g T : CoordinateSpace d → CoordinateMatrix d)
    (q : CoordinateSpace d) (j : Fin d) :=
  fibreDiv g T q j - D (fibreTrace g T) j q / 2

theorem entry_germ (e : g =ᶠ[𝓝 q] G) (i j : Fin d) :
    (fun y => g y i j) =ᶠ[𝓝 q] (fun y => G y i j) :=
  e.mono fun _ h => congrArg (fun m => m i j) h

theorem gamma_germ (e : g =ᶠ[𝓝 q] G) (i j k : Fin d) :
    Γ g q i j k=Γ G q i j k := by
  have a (u v w) := partial_germ_eq (entry_germ e v w) u
  simp only [christoffel,a,e.self_of_nhds]

theorem riemann_germ (e : g =ᶠ[𝓝 q] G) (i j k l : Fin d) :
    riemann g q i j k l=riemann G q i j k l := by
  have a (b c r) : (fun y => Γ g y b c r) =ᶠ[𝓝 q] (fun y => Γ G y b c r) :=
    (eventually_eventually_nhds.mpr e).mono fun _ h => gamma_germ h b c r
  simp only [riemann,partial_germ_eq (a _ _ _),gamma_germ e]

theorem fibreRicci_germ (e : g =ᶠ[𝓝 q] G) (i j : Fin d) :
    OrthogonalSlice.fibreRicci g q i j=OrthogonalSlice.fibreRicci G q i j :=
  Finset.sum_congr rfl fun k _ => riemann_germ e k i k j

theorem div_germ (e : g =ᶠ[𝓝 q] G) (b : T =ᶠ[𝓝 q] U) (j : Fin d) :
    fibreDiv g T q j = fibreDiv G U q j := by
  simp only [fibreDiv,nablaTensor,partial_germ_eq (entry_germ b _ _),gamma_germ e,
    e.self_of_nhds,b.self_of_nhds]

theorem div_zero_of_gauge (t : ∀ᶠ y in 𝓝 q, fibreTrace g T y=0)
    (j : Fin d) (b : bianchi g T q j=0) : fibreDiv g T q j=0 := by
  rw [bianchi,partial_germ_eq (h:=fun _ => 0) t,partialDeriv_const,zero_div,sub_zero] at b
  exact b

end Ricci5.LocalMetric.ShiftedSlice
