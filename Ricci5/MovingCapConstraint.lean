import Ricci5.PeriodicMomentUniqueness

/-! Propagation of all three moments on every finite material truncation.
The proof starts with the tensor equation and the explicit multipliers. -/
noncomputable section
open scoped InnerProductSpace
open Set
namespace Ricci5.PeriodMoments

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem zero_moving_moments
    {q qt qz qzz adj m : ℝ → ℝ → Fin 3 → H} {w wt wz wzz ℒw f : ℝ → ℝ → H}
    {v : ℝ → ℝ → Coeff} {c : ℝ → ℝ} {L t₀ T : ℝ} (hL : 0<L)
    (cq : ∀ i, Continuous (fun x : ℝ×ℝ => q x.1 x.2 i))
    (cqt : ∀ i, Continuous (fun x : ℝ×ℝ => qt x.1 x.2 i))
    (cw : Continuous w.uncurry) (cwt : Continuous wt.uncurry)
    (cqzz : ∀ t∈Ioo t₀ T, ∀ i, Continuous (fun z => qzz t z i))
    (cwzz : ∀ t∈Ioo t₀ T, Continuous (wzz t))
    (hzq : ∀ t∈Ioo t₀ T, ∀ i z, HasDerivAt (fun x => q t x i) (qz t z i) z)
    (hzzq : ∀ t∈Ioo t₀ T, ∀ i z, HasDerivAt (fun x => qz t x i) (qzz t z i) z)
    (htq : ∀ t∈Ioo t₀ T, ∀ i z, HasDerivAt (fun s => q s z i) (qt t z i) t)
    (hzw : ∀ t∈Ioo t₀ T, ∀ z, HasDerivAt (w t) (wz t z) z)
    (hzzw : ∀ t∈Ioo t₀ T, ∀ z, HasDerivAt (wz t) (wzz t z) z)
    (htw : ∀ t∈Ioo t₀ T, ∀ z, HasDerivAt (fun s => w s z) (wt t z) t)
    (hpq : ∀ t∈Ioo t₀ T, ∀ i, Function.Periodic (fun z => q t z i) L)
    (hpw : ∀ t∈Ioo t₀ T, Function.Periodic (w t) L)
    (hc : ∀ t∈Ioo t₀ T, 0≤c t) (initial : ∀ z, w t₀ z=0)
    (hslice : ∀ t∈Ioo t₀ T, ∀ z i, ⟪q t z i,ℒw t z⟫_ℝ=⟪adj t z i,w t z⟫_ℝ)
    (hdet : ∀ t∈Ioo t₀ T, ∀ z, (pairingMatrix (q t z) (m t z)).det≠0)
    (heq : ∀ t∈Ioo t₀ T, ∀ z, wt t z-c t • wzz t z=ℒw t z+f t z+synthesize (m t z) (v t z))
    (hmult : ∀ t∈Ioo t₀ T, ∀ z, v t z=multipliers (pairingMatrix (q t z) (m t z))
      (testMap (q t z) (f t z)+movingRemainder (c t) (qt t z) (qzz t z) (qz t z) (adj t z)
        (w t z) (wz t z))) :
    ∀ t∈Icc t₀ T, ∀ z, testMap (q t z) (w t z)=0 := by
  intro t ht z
  funext i
  let u := fun t z => ⟪q t z i,w t z⟫_ℝ
  let ut := fun t z => ⟪q t z i,wt t z⟫_ℝ+⟪qt t z i,w t z⟫_ℝ
  let uz := fun t z => ⟪q t z i,wz t z⟫_ℝ+⟪qz t z i,w t z⟫_ℝ
  let uzz := fun t z => (⟪q t z i,wzz t z⟫_ℝ+⟪qz t z i,wz t z⟫_ℝ)+
    (⟪qz t z i,wz t z⟫_ℝ+⟪qzz t z i,w t z⟫_ℝ)
  have ht' (s) (hs : s∈Ioo t₀ T) (x) : HasDerivAt (fun τ => u τ x) (ut s x) s :=
    (htq s hs i x).inner ℝ (htw s hs x)
  have hz' (s) (hs : s∈Ioo t₀ T) (x) : HasDerivAt (u s) (uz s x) x :=
    (hzq s hs i x).inner ℝ (hzw s hs x)
  have hzz' (s) (hs : s∈Ioo t₀ T) (x) : HasDerivAt (uz s) (uzz s x) x :=
    (((hzq s hs i x).inner ℝ (hzzw s hs x)).add ((hzzq s hs i x).inner ℝ (hzw s hs x)))
  apply periodic_heat_zero (u:=u) (ut:=ut) (uz:=uz) (uzz:=uzz) (c:=c) hL ((cq i).inner cw)
    (((cq i).inner cwt).add ((cqt i).inner cw)) hz' hzz' _ ht' _ hc _ _ t ht z
  · intro s hs
    have cq₀ := continuous_iff_continuousAt.mpr (fun x => (hzq s hs i x).continuousAt)
    have cq₁ := continuous_iff_continuousAt.mpr (fun x => (hzzq s hs i x).continuousAt)
    have cw₀ := continuous_iff_continuousAt.mpr (fun x => (hzw s hs x).continuousAt)
    have cw₁ := continuous_iff_continuousAt.mpr (fun x => (hzzw s hs x).continuousAt)
    exact ((cq₀.inner (cwzz s hs)).add (cq₁.inner cw₁)).add ((cq₁.inner cw₁).add ((cqzz s hs i).inner cw₀))
  · intro s hs x
    simp only [u,hpq s hs i x,hpw s hs x]
  · intro s hs x
    have hh := (moving_multiplier_iff (fun j => htq s hs j x) (htw s hs x) (hzq s hs)
      (hzw s hs) (fun j => hzzq s hs j x) (hzzw s hs x) (hslice s hs x)
      (heq s hs x) (hdet s hs x)).2 (hmult s hs x) i
    change deriv (fun τ => u τ x) s-c s*deriv (deriv (u s)) x=0 at hh
    have du : deriv (u s)=uz s := funext fun y => (hz' s hs y).deriv
    rwa [(ht' s hs x).deriv,du,(hzz' s hs x).deriv,sub_eq_zero] at hh
  · intro x
    simp [u,initial]

end Ricci5.PeriodMoments
