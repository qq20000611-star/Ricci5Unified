import Ricci5.CapHalfLine
import Ricci5.CapHeatPrimitives

/-! Odd reflection around every axial point. The difference with its
reflection solves the heat equation on the same transverse domain. -/
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace Ricci5.Kummer.CapHeat
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {L : FibreOperator H} {c T t s : ℝ}

namespace HeatField

def odd (w : HeatField L c T) (x : ℝ) : HeatField L c T where
  value t z := w.value t (x+z)-w.value t (x-z)
  time t z := w.time t (x+z)-w.time t (x-z)
  axial t z := w.axial t (x+z)+w.axial t (x-z)
  axial₂ t z := w.axial₂ t (x+z)-w.axial₂ t (x-z)
  continuous := by
    have l := w.continuous.comp (f:=fun p : ℝ × ℝ => (p.1,x+p.2))
      (s:=Iic T ×ˢ (univ : Set ℝ)) (by fun_prop) (fun _ m => ⟨m.1,mem_univ _⟩)
    have r := w.continuous.comp (f:=fun p : ℝ × ℝ => (p.1,x-p.2))
      (s:=Iic T ×ˢ (univ : Set ℝ)) (by fun_prop) (fun _ m => ⟨m.1,mem_univ _⟩)
    exact l.sub r
  dt t ht z := (w.dt t ht _).sub (w.dt t ht _)
  dz t ht z := by
    have f := (w.dz t ht _).scomp z ((hasDerivAt_id' z).const_add x)
    have g := (w.dz t ht _).scomp z ((hasDerivAt_id' z).const_sub x)
    simpa [Function.comp_def] using! f.sub g
  dzz t ht z := by
    have f := (w.dzz t ht _).scomp z ((hasDerivAt_id' z).const_add x)
    have g := (w.dzz t ht _).scomp z ((hasDerivAt_id' z).const_sub x)
    simpa [Function.comp_def,sub_eq_add_neg] using! f.add g
  inDomain t ht z := L.domain.sub_mem (w.inDomain t ht _) (w.inDomain t ht _)
  equation t ht z := by
    rw [w.equation t ht (x+z),w.equation t ht (x-z),smul_sub,
      show (⟨w.value t (x+z)-w.value t (x-z),_⟩ : L.domain)=
        ⟨w.value t (x+z),w.inDomain t ht _⟩-⟨w.value t (x-z),w.inDomain t ht _⟩ from rfl,
      map_sub]
    abel

theorem odd_vanish (w : HeatField L c T) (hc : 0<c)
    {B : ℝ} (b : ∀ t≤T, ∀ z, w.energy t z≤B)
    (x : ℝ) {z : ℝ} (hz : 0≤z) : w.value T (x+z)=w.value T (x-z) := by
  let v := w.odd x
  have h (t) (ht : t≤T) (z) : v.energy t z≤4*|B|+1 := by
    have f : ‖w.value t (x+z)‖^2≤B := b t ht _
    have g : ‖w.value t (x-z)‖^2≤B := b t ht _
    change ‖w.value t (x+z)-w.value t (x-z)‖^2≤_
    have q := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (w.value t (x+z)) (w.value t (x-z))) 2
    nlinarith only [q,f,g,le_abs_self B,sq_nonneg (‖w.value t (x+z)‖-‖w.value t (x-z)‖)]
  have n := FlatHeat.half_line hc (by positivity : 0<4*|B|+1) v.energy_continuous h
    (fun t _ => by simp [v,energy,odd]) (fun _ ht => v.energy_dt ht)
    (fun _ ht => v.energy_dz ht) (fun _ ht => v.energy_dzz ht)
    (fun _ ht y => (v.energy_heat ht y).trans (sub_le_self _ (by positivity))) hz
  have e : ‖v.value T z‖^2=0 := le_antisymm n (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (show ‖v.value T z‖=0 from by nlinarith only [e]))

theorem axial_equal (w : HeatField L c T) (hc : 0<c)
    {B : ℝ} (b : ∀ t≤T, ∀ z, w.energy t z≤B)
    (ht : t≤T) (x y : ℝ) : w.value t x=w.value t y := by
  have e (u v : ℝ) (l : v≤u) : w.value t u=w.value t v := by
    have h : w.value t ((u+v)/2+(u-v)/2)=w.value t ((u+v)/2-(u-v)/2) :=
      (w.earlier t ht).odd_vanish hc (B:=B) (fun _ h => b _ (h.trans ht))
        _ (div_nonneg (sub_nonneg.mpr l) (by norm_num))
    rwa [show (u+v)/2+(u-v)/2=u by ring,show (u+v)/2-(u-v)/2=v by ring] at h
  exact (le_total y x).elim (e x y) (fun h => (e y x h).symm)

end HeatField

end Ricci5.Kummer.CapHeat
