import Ricci5.KummerMainCompact

/-! # Equivalence of the mirror windows with the periodic weight on a short slab -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Ricci5.Kummer.Main

open Ricci5.Kummer Ricci5.Kummer.Terminal
open Ricci5.Kummer.Terminal.Mirror Ricci5.Kummer.PeriodFrame
open scoped ContDiff Quaternion

namespace Setup
variable {s : Setup} {u v : Point} {l : ℝ}

def loss (s : Setup) := s.d.factor / s.R

theorem loss_ge (s : Setup) : 1 ≤ s.loss :=
  (le_div_iff₀ s.radius.1).mpr (by rw [one_mul]; exact s.radius.2.trans s.d.factor_ge)

theorem factor_le (s : Setup) : s.d.factor ≤ s.loss :=
  le_div_self (zero_le_one.trans s.d.factor_ge) s.radius.1 s.radius.2

theorem reweight_k {D : Set Point} {V : Jet} {M r t : ℝ}
    (f : Full D V s.p.α s.p.k t M)
    (m : 0 ≤ M) (d : 0 < r) (j : 0 ≤ t) (x : t ≤ s.loss*r) :
    Full D V s.p.α s.p.k r (s.loss^s.p.k*M) := by
  have y := s.loss_ge
  have z := zero_le_one.trans y
  have v : (5:ℝ) ≤ s.p.k := by exact_mod_cast s.p.k_ge
  have w (a : ℝ) (b : 0 ≤ a) (e : a ≤ s.p.k) :
      M*t^a ≤ s.loss^s.p.k*M*r^a := by
    have k := Real.rpow_le_rpow j x b
    rw [Real.mul_rpow z d.le] at k
    apply (mul_le_mul_of_nonneg_left k m).trans
    rw [←mul_assoc,mul_comm M,←Real.rpow_natCast]
    gcongr
  have k := w (s.p.k-2-s.p.α) (by linarith [s.p.holder.lt]) (by linarith [s.p.holder.pos])
  exact ⟨fun i => (f.sup i).mono (w _ (by linarith [deg_le i]) (by linarith [deg_nn i])),
    f.hess.mono k,f.rate.mono k,f.tick.mono k⟩

theorem convert_boxes {V : Jet} {M : ℝ} (m : 0 ≤ M)
    (cl : Terminal.Classical s.slab V) (per : periodic s.slab (V .v))
    (g : GlobalU s.slab V M) (loc : BothU s.slab s.pattern V s.p.k M)
    (h : u ∈ s.domain) :
    Full (cyl s.slab u (s.p.κ*s.ρ u)) V s.p.α s.p.k (s.ρ u) (s.loss^s.p.k*M) := by
  rcases u with ⟨t,x⟩
  obtain ⟨y,f,n,rfl⟩ := circle_repr x
  have a : (t,y) ∈ s.domain := h
  have i := s.in_strip (mem a)
  have j := s.safe t h
  have e : s.ρ (t,y+n • (2*Real.pi)) = s.ρ (t,y) := (σ_circ s.p s.z t).zsmul n y
  rw [e]
  apply Full.translate _ (fun k v l => ((cl.period per k) v l).zsmul n)
  suffices 1 ≤ s.loss * s.ρ (t,y) ∨
      ∃ c, s.pattern.atEvent c ∧ Centre s.slab c (t,y) ∧ s.slab.ρ c (t,y) ≤ s.loss * s.ρ (t,y) by
    rcases this with r|⟨c,b,w,r⟩
    · exact (reweight_k (g.weight s.p.k) m (pos a) zero_le_one r).restrict (fun _ k => k.1)
    exact (reweight_k (loc _ b w) m (pos a) w.pos.le r).restrict
      (cyl_inc _ _ (mul_pos s.p.aperture.1 (pos a)).le
        (mul_le_mul_of_nonneg_left (σ_le s.p b _) s.p.aperture.1.le))
  have l := mul_le_mul_of_nonneg_right s.factor_le (pos a).le
  rcases dichotomy s.hz s.d.r f with ⟨c,b,k⟩|k
  · have t₁ := s.d.near_gauge b i (j.fit k)
    by_cases w : s.slab.ρ c (t,y) < s.R
    · exact Or.inr ⟨c,b,⟨mem a,(j.centre k).pos,w⟩,t₁.trans l⟩
    left
    rw [loss,div_mul_eq_mul_div,le_div_iff₀ s.radius.1,one_mul]
    exact (le_of_not_gt w).trans t₁
  exact Or.inl ((s.d.far_gauge i k).trans l)

end Setup

end Ricci5.Kummer.Main
