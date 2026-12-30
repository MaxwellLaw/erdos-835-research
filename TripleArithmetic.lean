/-
Copyright (c) 2026 MaxwellLaw. Released under the Apache 2.0 license.
-/
import Margins

/-! Integer cancellation in the three-way intersection formula.
The table congruence input is derived in TRIPLES.md. -/
namespace Johnson

/-- Remove a factor of two using oddness of p. -/
theorem odd_square_cancel {p w : ℤ} (odd : Odd p)
    (h : p^2 ∣ 2*w) : p^2 ∣ w := by
  obtain ⟨v, hv⟩ := odd
  obtain ⟨m, hm⟩ := h
  refine ⟨w - 2*v*(v+1)*m, ?_⟩
  calc
    w = p^2*w - 2*v*(v+1)*(2*w) := by rw [hv]; ring
    _ = _ := by rw [hm]; ring

/-- T is the table size, L is the hyperdeterminant coefficient times N,
S the sum of pair terms, and q = N/p. -/
theorem table_square {p q T L S : ℤ} (odd : Odd p)
    (hq : p ∣ q+1) (ht : p ∣ T-L) (hs : p^2 ∣ S-3*T)
    (hc : p^3 ∣ q*(T-L)+(S-3*L)) : p^2 ∣ T-L := by
  obtain ⟨u, hu⟩ := hq
  obtain ⟨a, ha⟩ := ht
  obtain ⟨b, hb⟩ := hs
  obtain ⟨m, hm⟩ := hc
  apply odd_square_cancel odd
  refine ⟨p*m-u*a-b, ?_⟩
  calc
    2*(T-L) = q*(T-L)+(S-3*L) - (q+1)*(T-L) - (S-3*T) := by ring
    _ = _ := by rw [hm, hu, ha, hb]; ring

/-- All colour patterns for a specified pair term R. The other two
two-equal patterns follow by taking the other pair terms. -/
theorem triple_divisibility {p q T L S R : ℤ} (odd : Odd p)
    (hq : p ∣ q+1) (hT : p ∣ T) (hL : p ∣ L)
    (hs : p^2 ∣ S-3*T) (hr : p^2 ∣ R-T)
    (hc : p^3 ∣ q*(T-L)+(S-3*L)) :
    p^3 ∣ T-S+2*L ∧ p^3 ∣ T+p*R-S-(p-2)*L ∧
    p^3 ∣ T+(p-1)*S+(p-1)*(p-2)*L := by
  have sq := table_square odd hq (dvd_sub hT hL) hs hc
  obtain ⟨u, hu⟩ := hq
  obtain ⟨a, ha⟩ := sq
  obtain ⟨m, hm⟩ := hc
  have diff : T-S+2*L = p^3*(u*a-m) := by
    calc
      T-S+2*L = (q+1)*(T-L) - (q*(T-L)+(S-3*L)) := by ring
      _ = _ := by rw [hm, hu, ha]; ring
  obtain ⟨b, hb⟩ := hr
  obtain ⟨c, hc⟩ := hs
  obtain ⟨d, hd⟩ := hL
  refine ⟨⟨_, diff⟩, ⟨u*a-m+b+a, ?_⟩, ⟨u*a-m+c+3*a+d, ?_⟩⟩
  · calc
      _ = (T-S+2*L) + p*((R-T)+(T-L)) := by ring
      _ = _ := by rw [diff, hb, ha]; ring
  · calc
      _ = (T-S+2*L) + p*((S-3*T)+3*(T-L)) + p^2*L := by ring
      _ = _ := by rw [diff, hc, ha, hd]; ring

end Johnson
