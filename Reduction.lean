/-
Copyright (c) 2026 MaxwellLaw. Released under the Apache 2.0 license.
-/
import Johnson

namespace Johnson
open Finset
variable {α : Type*} [DecidableEq α] {k : ℕ}

/-- An assignment on the actual k-sets. Every (k+1)-set contains each colour. -/
def Full (k : ℕ) (α : Type*) [DecidableEq α] : Prop :=
  ∃ f : {s : Finset α // s.card = k} → Fin (k+1),
    ∀ A : Finset α, A.card = k+1 → ∀ a, ∃ s, s.val ⊂ A ∧ f s = a

theorem full_iff_rainbow :
    Full k α ↔ ∃ c : Finset α → Fin (k+1), Rainbow k c := by
  constructor
  · rintro ⟨f,h⟩
    let c : Finset α → Fin (k+1) := fun t => if e : t.card = k then f ⟨t,e⟩ else 0
    refine ⟨c,fun A ha => eq_univ_iff_forall.mpr ?_⟩
    intro a
    obtain ⟨s,hs,he⟩ := h A ha a
    obtain ⟨i,hi,ei⟩ := delete_one (s := s.val) (A := A) (Finset.ssubset_iff_subset_ne.mp hs).1 (by rw [s.property,ha])
    apply mem_image.mpr
    refine ⟨i,hi,?_⟩
    rw [ei]
    simpa only [c,dif_pos s.property] using he
  · rintro ⟨c,h⟩
    refine ⟨fun s => c s.val,fun A ha a => ?_⟩
    have mem : a ∈ A.image (fun i => c (A.erase i)) := by rw [h _ ha]; exact mem_univ _
    obtain ⟨i,hi,e⟩ := mem_image.mp mem
    exact ⟨⟨A.erase i,by rw [card_erase_of_mem hi,ha]; omega⟩,erase_ssubset hi,e⟩

/-- The outside layers supply the only colours that need to be guessed. -/
theorem full_iff_test (x y : α) (hne : x ≠ y) :
    Full k α ↔ ∃ b : Finset α → Fin (k+1),
      OuterProper k x y b ∧ Two (Available k x y b) ∧
        TwoColourable (Conflict SiteEdge (Available k x y b)) := by
  rw [full_iff_rainbow]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c,(completion_iff hne c).mp ⟨c,hc,fun _ _ => rfl⟩⟩
  · rintro ⟨b,hb⟩
    obtain ⟨c,hc,_⟩ := (completion_iff hne b).mpr hb
    exact ⟨c,hc⟩

theorem problem_835_iff :
    (∃ k > 2, Full k (Fin (2*k))) ↔
      ∃ k > 2, ∃ x y : Fin (2*k), x ≠ y ∧ ∃ b : Finset (Fin (2*k)) → Fin (k+1),
        OuterProper k x y b ∧ Two (Available k x y b) ∧
          TwoColourable (Conflict SiteEdge (Available k x y b)) := by
  constructor
  · rintro ⟨k,hk,h⟩
    let x : Fin (2*k) := ⟨0,by omega⟩
    let y : Fin (2*k) := ⟨1,by omega⟩
    have ne : x ≠ y := by intro e; have := congrArg Fin.val e; simp [x,y] at this
    exact ⟨k,hk,x,y,ne,(full_iff_test x y ne).mp h⟩
  · rintro ⟨k,hk,x,y,ne,h⟩
    exact ⟨k,hk,(full_iff_test x y ne).mpr h⟩

/-- Finite paths retain their length, so an odd return gives a certificate. -/
inductive Chain {X : Type*} (edge : X → X → Prop) (a : X) : ℕ → X → Prop
  | refl : Chain edge a 0 a
  | step {n : ℕ} {b c : X} : Chain edge a n b → edge b c → Chain edge a (n+1) c

theorem parity {X : Type*} {E : X → X → Prop} {s : X → Bool}
    (hs : ∀ x y, E x y → s x ≠ s y) {a b : X} {n : ℕ} (p : Chain E a n b) :
    s b = if n % 2 = 0 then s a else !(s a) := by
  induction p with
  | refl => simp
  | @step n b c path e ih =>
    have ne := hs b c e
    by_cases hn : n % 2 = 0
    · rw [if_pos hn] at ih
      rw [if_neg (by omega : (n+1)%2 ≠ 0)]
      rw [ih] at ne
      cases h : s a <;> cases g : s c <;> simp_all
    · rw [if_neg hn] at ih
      rw [if_pos (by omega : (n+1)%2 = 0)]
      rw [ih] at ne
      cases h : s a <;> cases g : s c <;> simp_all

theorem odd_obstruction {x y : α} (hne : x ≠ y) (b : Finset α → Fin (k+1))
    {v : Site k x y × Fin (k+1)} {n : ℕ}
    (p : Chain (Conflict SiteEdge (Available k x y b)) v n v) (hn : n % 2 = 1) :
    ¬ ∃ c, Rainbow k c ∧ ∀ t, Outside x y t → c t = b t := by
  intro h
  obtain ⟨s,hs⟩ := ((completion_iff hne b).mp h).2.2
  have eq := parity hs p
  simp [hn] at eq
end Johnson
