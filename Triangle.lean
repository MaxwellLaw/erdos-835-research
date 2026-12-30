/-
Copyright (c) 2026 MaxwellLaw. Released under the Apache 2.0 license.
-/
import Reconstruction
namespace Johnson
variable {V C : Type*} {E : V → V → Prop} {G : V → C → Prop}

theorem join_paths {a b c : V} {m n : ℕ} (p : Chain E a m b) (q : Chain E b n c) :
    Chain E a (m+n) c := by
  induction q with
  | refl => exact p
  | step _ e ih => exact ih.step e

/-- Edges in one colour layer. -/
def Layer (E : V → V → Prop) (G : V → C → Prop) (a : C) (v w : V) : Prop :=
  G v a ∧ G w a ∧ E v w

theorem layer_path {s t : V} {a : C} {n : ℕ} (p : Chain (Layer E G a) s n t) :
    Chain (Conflict E G) (s,a) n (t,a) := by
  induction p with
  | refl => exact .refl
  | step _ e ih => exact ih.step ⟨e.1,e.2.1,.inr ⟨e.2.2,rfl⟩⟩

/-- For an oriented triangle of colours, the total length in the three
single-colour layers has to be odd, even if each layer is bipartite. -/
theorem triangle_parity (h : TwoColourable (Conflict E G))
    {s t u : V} {a b c : C} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (sa : G s a) (sb : G s b) (tb : G t b) (tc : G t c) (uc : G u c) (ua : G u a)
    {i j l : ℕ} (p : Chain (Layer E G b) s i t) (q : Chain (Layer E G c) t j u)
    (r : Chain (Layer E G a) u l s) : (i+j+l) % 2 = 1 := by
  have init : Chain (Conflict E G) (s,a) 1 (s,b) :=
    Chain.refl.step ⟨sa,sb,.inl ⟨rfl,hab⟩⟩
  have one : Chain (Conflict E G) (s,a) (1+i+1) (t,c) :=
    (join_paths init (layer_path p)).step ⟨tb,tc,.inl ⟨rfl,hbc⟩⟩
  have two : Chain (Conflict E G) (s,a) (1+i+1+j+1) (u,a) :=
    (join_paths one (layer_path q)).step ⟨uc,ua,.inl ⟨rfl,hca⟩⟩
  obtain ⟨f,hf⟩ := h
  have eq := parity hf (join_paths two (layer_path r))
  by_contra he
  rw [if_neg (show (1+i+1+j+1+l)%2 ≠ 0 by omega)] at eq
  simp at eq

/-- A mixed obstruction from two one-step paths and a two-step path. -/
theorem seven_obstruction {s t u w : V} {a b c : C}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (sa : G s a) (sb : G s b) (tb : G t b) (tc : G t c) (uc : G u c) (ua : G u a)
    (wa : G w a) (st : E s t) (tu : E t u) (uw : E u w) (ws : E w s) :
    ¬ TwoColourable (Conflict E G) := by
  intro h
  have ob := triangle_parity h hab hbc hca sa sb tb tc uc ua
    (Chain.refl.step ⟨sb,tb,st⟩) (Chain.refl.step ⟨tc,uc,tu⟩)
    ((Chain.refl.step ⟨ua,wa,uw⟩).step ⟨wa,sa,ws⟩)
  exact absurd ob (by decide)
end Johnson
