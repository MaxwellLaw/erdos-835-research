/-
Copyright (c) 2026 MaxwellLaw. Released under the Apache 2.0 license.
-/
import Reduction
namespace Johnson
open Finset
variable {α : Type*} [DecidableEq α] {k : ℕ} {x y : α}

/-- Repeated colours in the middle layers leave one possible colour for the
unmarked k-set. This reconstruction uses no complement lemma. -/
def Permitted (k : ℕ) (x y : α) (b : Finset α → Fin (k+1))
    (s : Site k x y) (a : Fin (k+1)) : Prop :=
  ∀ t : Finset α, t.card = k → x ∈ t → y ∈ t → Near (insert x s.val) t → a ≠ b t

theorem permitted_iff {c : Finset α → Fin (k+1)} (hc : Rainbow k c)
    (hne : x ≠ y) (s : Site k x y) (a : Fin (k+1)) :
    Permitted k x y c s a ↔ a = c (insert x s.val) ∨ a = c (insert y s.val) := by
  have hx := s.property.2.1
  have hy := s.property.2.2
  constructor
  · intro ha
    let A := insert y (insert x s.val)
    have hy' : y ∉ insert x s.val := by simp [hne.symm, hy]
    have sz : A.card = k+1 := by unfold A; rw [card_insert_of_notMem hy',site_size s hx]
    have mem : a ∈ A.image (fun z => c (A.erase z)) := by rw [hc A sz]; exact mem_univ a
    obtain ⟨z,hz,eq⟩ := mem_image.mp mem
    change c (A.erase z) = a at eq
    by_cases zy : z = y
    · left; subst z; simpa only [A,erase_insert hy'] using eq.symm
    by_cases zx : z = x
    · right; subst z
      simpa only [A,insert_comm y x,erase_insert (show x ∉ insert y s.val by simp [hne,hx])] using eq.symm
    have ym : y ∈ A.erase z := mem_erase.mpr ⟨Ne.symm zy, mem_insert_self ..⟩
    have xm : x ∈ A.erase z := mem_erase.mpr ⟨Ne.symm zx, mem_insert_of_mem (mem_insert_self ..)⟩
    have sub : insert x s.val ⊆ A := subset_insert ..
    have le := card_le_card (union_subset sub (erase_subset z A))
    exact (ha _ (by rw [card_erase_of_mem hz,sz]; omega) xm ym
      ⟨fun e => hy' (e.symm ▸ ym), by rw [site_size s hx]; exact le.trans sz.le⟩ eq.symm).elim
  · intro h t ht hx' hy'
    exact (forced hc hne s a).mpr h t ht ⟨fun _ => hy', fun _ => hx'⟩

def Survivor (k : ℕ) (x y : α) (b : Finset α → Fin (k+1)) (t : Finset α)
    (a : Fin (k+1)) : Prop := ∀ s : Site k x y, s.val ⊆ t → ¬ Permitted k x y b s a

theorem survivor_iff {c : Finset α → Fin (k+1)} (hc : Rainbow k c)
    (hne : x ≠ y) {t : Finset α} (ht : t.card = k) (hx : x ∉ t) (hy : y ∉ t)
    (a : Fin (k+1)) : Survivor k x y c t a ↔ a = c t := by
  constructor
  · intro h
    let A := insert x t
    have sz : A.card = k+1 := by unfold A; rw [card_insert_of_notMem hx,ht]
    have mem : a ∈ A.image (fun z => c (A.erase z)) := by rw [hc A sz]; exact mem_univ a
    obtain ⟨z,hz,eq⟩ := mem_image.mp mem
    change c (A.erase z) = a at eq
    by_cases zx : z = x
    · subst z; simpa only [A,erase_insert hx] using eq.symm
    have zt := (mem_insert.mp hz).resolve_left zx
    have ps := card_pos.mpr ⟨z,zt⟩
    let s : Site k x y := ⟨t.erase z, by rw [card_erase_of_mem zt]; omega,
      fun e => hx (mem_erase.mp e).2, fun e => hy (mem_erase.mp e).2⟩
    apply (h s (erase_subset z t) _).elim
    apply (permitted_iff hc hne s a).mpr
    left
    change a = c (insert x (t.erase z))
    simpa only [A,erase_insert_of_ne (Ne.symm zx)] using eq.symm
  · rintro rfl s hsub hp
    have bad := (forced hc hne s (c t)).mpr ((permitted_iff hc hne s _).mp hp)
    have e : Near (insert x s.val) t := by
      refine ⟨fun e => hx (e ▸ mem_insert_self ..), ?_⟩
      rw [insert_union, union_eq_right.mpr hsub, card_insert_of_notMem hx, ht,
        site_size s s.property.2.1]
    exact bad t ht (by unfold Outside; simp [hx,hy]) e rfl

theorem outside_unique {c d : Finset α → Fin (k+1)} (hc : Rainbow k c) (hd : Rainbow k d)
    (hne : x ≠ y) (same : ∀ t, t.card = k → x ∈ t → y ∈ t → c t = d t)
    {t : Finset α} (ht : t.card = k) (ho : Outside x y t) : c t = d t := by
  by_cases hx : x ∈ t
  · exact same t ht hx (ho.mp hx)
  have hy : y ∉ t := fun e => hx (ho.mpr e)
  apply (survivor_iff hd hne ht hx hy _).mp
  intro s hsub hp
  apply (survivor_iff hc hne ht hx hy (c t)).mpr rfl s hsub
  intro u hu xu yu near
  rw [same _ hu xu yu]
  exact hp _ hu xu yu near
end Johnson
