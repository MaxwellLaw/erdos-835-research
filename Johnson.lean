/-
Copyright (c) 2026 MaxwellLaw. Released under the Apache 2.0 license.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card

/-!
A two-layer extension test for the Johnson colouring problem.
The two missing colours at a site must choose opposite sides.
Two adjacent sites with the same missing colour must also choose opposite sides.
-/
namespace Johnson

variable {V C : Type*}

/-- Each site has exactly two available colours. -/
def Two (gap : V → C → Prop) : Prop :=
  ∀ v, ∃ a b, a ≠ b ∧ ∀ c, gap v c ↔ c = a ∨ c = b

/-- A pair of proper colourings using the two available values at each site. -/
def Lift (adj : V → V → Prop) (gap : V → C → Prop) : Prop :=
  ∃ f g : V → C, (∀ v, f v ≠ g v) ∧
    (∀ v c, gap v c ↔ c = f v ∨ c = g v) ∧
    ∀ v w, adj v w → f v ≠ f w ∧ g v ≠ g w

/-- The vertices used by this relation are incidences (v,c) with gap v c.
Other pairs are isolated and can receive either bit. -/
def Conflict (adj : V → V → Prop) (gap : V → C → Prop) (x y : V × C) : Prop :=
  gap x.1 x.2 ∧ gap y.1 y.2 ∧
    ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (adj x.1 y.1 ∧ x.2 = y.2))

def TwoColourable {X : Type*} (edge : X → X → Prop) : Prop :=
  ∃ side : X → Bool, ∀ x y, edge x y → side x ≠ side y

theorem lift_iff (adj : V → V → Prop) (gap : V → C → Prop) :
    Lift adj gap ↔ Two gap ∧ TwoColourable (Conflict adj gap) := by
  classical
  constructor
  · rintro ⟨f, g, hfg, hg, hproper⟩
    refine ⟨fun v => ⟨f v, g v, hfg v, hg v⟩, fun x => decide (x.2 = f x.1), ?_⟩
    rintro ⟨v, a⟩ ⟨w, b⟩ ⟨ha, hb, e⟩
    change decide (a = f v) ≠ decide (b = f w)
    change gap v a at ha
    change gap w b at hb
    change (v = w ∧ a ≠ b) ∨ (adj v w ∧ a = b) at e
    rw [hg] at ha hb
    rcases e with ⟨rfl, hn⟩ | ⟨he, rfl⟩
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp_all [Ne, (hfg _).symm]
    · obtain ⟨hf, hh⟩ := hproper v w he
      by_cases hv : a = f v
      · have hw : a ≠ f w := hv ▸ hf
        simp [hv, hf]
      · have hw : a = f w := hb.resolve_right (fun h => hh ((ha.resolve_left hv).symm.trans h))
        simp [hw, hf.symm]
  · rintro ⟨two, side, hs⟩
    have ordered (v : V) : ∃ a b, a ≠ b ∧ (∀ c, gap v c ↔ c = a ∨ c = b) ∧
        side (v,a) = true ∧ side (v,b) = false := by
      obtain ⟨a, b, hn, h⟩ := two v
      have e := hs (v,a) (v,b)
        ⟨(h a).mpr (.inl rfl), (h b).mpr (.inr rfl), .inl ⟨rfl, hn⟩⟩
      cases h₁ : side (v,a) <;> cases h₂ : side (v,b)
      · exact (e (h₁.trans h₂.symm)).elim
      · exact ⟨b, a, hn.symm, fun c => (h c).trans or_comm, h₂, h₁⟩
      · exact ⟨a, b, hn, h, h₁, h₂⟩
      · exact (e (h₁.trans h₂.symm)).elim
    choose f g hn h h₁ h₂ using ordered
    refine ⟨f, g, hn, h, fun v w e => ⟨fun eq => ?_, fun eq => ?_⟩⟩
    · exact hs (v,f v) (w,f w)
        ⟨(h v _).mpr (.inl rfl), (h w _).mpr (.inl rfl), .inr ⟨e,eq⟩⟩
        ((h₁ v).trans (h₁ w).symm)
    · exact hs (v,g v) (w,g w)
        ⟨(h v _).mpr (.inr rfl), (h w _).mpr (.inr rfl), .inr ⟨e,eq⟩⟩
        ((h₂ v).trans (h₂ w).symm)

open Finset
variable {α : Type*} [DecidableEq α] {k : ℕ}

/-- Rainbow on deletions is exactly the original condition: the k-subsets
of a (k+1)-set are obtained by deleting one element. -/
def Rainbow (k : ℕ) (c : Finset α → Fin (k+1)) : Prop :=
  ∀ A : Finset α, A.card = k+1 → A.image (fun i => c (A.erase i)) = univ

def Near (s t : Finset α) : Prop := s ≠ t ∧ (s ∪ t).card ≤ s.card + 1

def Proper (k : ℕ) (c : Finset α → C) : Prop :=
  ∀ s t, s.card = k → t.card = k → Near s t → c s ≠ c t

theorem near_symm {s t : Finset α} (hs : s.card = k) (ht : t.card = k)
    (a : Near s t) : Near t s := by
  exact ⟨a.1.symm, by rw [union_comm, ht, ← hs]; exact a.2⟩

theorem near_card {s t : Finset α} (hs : s.card = k) (ht : t.card = k)
    (a : Near s t) : (s ∪ t).card = k+1 := by
  have le := a.2
  by_contra ne
  have e : s = s ∪ t := eq_of_subset_of_card_le subset_union_left (by omega)
  have f : t = s ∪ t := eq_of_subset_of_card_le subset_union_right (by omega)
  exact a.1 (e.trans f.symm)

theorem delete_one {s A : Finset α} (h : s ⊆ A) (hcard : A.card = s.card+1) :
    ∃ i ∈ A, A.erase i = s := by
  obtain ⟨i, hi, hn⟩ := exists_mem_notMem_of_card_lt_card (show s.card < A.card by omega)
  refine ⟨i, hi, (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro j hj
    exact mem_erase.mpr ⟨fun e => hn (e ▸ hj), h hj⟩
  · rw [card_erase_of_mem hi]; omega

theorem rainbow_iff (c : Finset α → Fin (k+1)) : Rainbow k c ↔ Proper k c := by
  constructor
  · intro h s t hs ht a eq
    have sz := near_card hs ht a
    obtain ⟨i, hi, ei⟩ := delete_one (s := s) (A := s ∪ t) subset_union_left (by omega)
    obtain ⟨j, hj, ej⟩ := delete_one (s := t) (A := s ∪ t) subset_union_right (by omega)
    have inj : Set.InjOn (fun i => c ((s ∪ t).erase i)) ↑(s ∪ t) :=
      card_image_iff.mp (by rw [h _ sz, card_univ, Fintype.card_fin, sz])
    have same : i = j := inj hi hj (by simpa only [ei, ej] using eq)
    subst j
    exact a.1 (ei.symm.trans ej)
  · intro h A ha
    apply eq_univ_of_card
    rw [Fintype.card_fin]
    refine Eq.trans ?_ ha
    rw [card_image_iff]
    intro i hi j hj eq
    change i ∈ A at hi
    change j ∈ A at hj
    have si := card_erase_of_mem hi
    have sj := card_erase_of_mem hj
    by_contra ne
    apply h (A.erase i) (A.erase j) (by omega) (by omega) _ eq
    refine ⟨?_, ?_⟩
    · intro e
      have hj' := mem_erase.mpr ⟨Ne.symm ne, hj⟩
      rw [e] at hj'
      exact (mem_erase.mp hj').1 rfl
    · have g := card_le_card (union_subset (erase_subset i A) (erase_subset j A))
      omega

def Outside (x y : α) (s : Finset α) : Prop := x ∈ s ↔ y ∈ s

abbrev Site (k : ℕ) (x y : α) :=
  {s : Finset α // s.card+1 = k ∧ x ∉ s ∧ y ∉ s}

variable {x y : α}

def OuterProper (k : ℕ) (x y : α) (b : Finset α → C) : Prop :=
  ∀ s t, s.card = k → t.card = k → Outside x y s → Outside x y t → Near s t → b s ≠ b t

def Available (k : ℕ) (x y : α) (b : Finset α → C) (s : Site k x y) (a : C) : Prop :=
  ∀ t, t.card = k → Outside x y t → Near (insert x s.val) t → a ≠ b t

def SiteEdge (s t : Site k x y) : Prop := Near s.val t.val

theorem same_outside (s : Site k x y) {t : Finset α} (ho : Outside x y t) (hne : x ≠ y) :
    Near (insert x s.val) t ↔ Near (insert y s.val) t := by
  have ax : insert x s.val ≠ t := by
    rintro rfl
    exact s.property.2.2 ((mem_insert.mp (ho.mp (mem_insert_self ..))).resolve_left hne.symm)
  have ay : insert y s.val ≠ t := by
    rintro rfl
    exact s.property.2.1 ((mem_insert.mp (ho.mpr (mem_insert_self ..))).resolve_left hne)
  simp only [Near, ax, ay, ne_eq, not_false_eq_true, true_and, insert_union,
    card_insert_of_notMem s.property.2.1, card_insert_of_notMem s.property.2.2]
  by_cases h : x ∈ t
  · rw [insert_eq_of_mem (mem_union_right _ h), insert_eq_of_mem (mem_union_right _ (ho.mp h))]
  · rw [card_insert_of_notMem (show x ∉ s.val ∪ t by simp [s.property.2.1,h]),
      card_insert_of_notMem (show y ∉ s.val ∪ t by simp [s.property.2.2, show y ∉ t from fun e => h (ho.mpr e)])]

theorem site_size (s : Site k x y) {z : α} (hz : z ∉ s.val) :
    (insert z s.val).card = k := by
  rw [card_insert_of_notMem hz, s.property.1]

theorem same_side (s t : Site k x y) {z : α} (hs : z ∉ s.val) (ht : z ∉ t.val) :
    Near (insert z s.val) (insert z t.val) ↔ SiteEdge s t := by
  have e : insert z s.val = insert z t.val ↔ s.val = t.val := by
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    simpa only [erase_insert hs, erase_insert ht] using congrArg (fun a : Finset α => a.erase z) h
  have u : insert z s.val ∪ insert z t.val = insert z (s.val ∪ t.val) := by
    ext; simp
  unfold SiteEdge Near
  rw [u, card_insert_of_notMem (show z ∉ s.val ∪ t.val by simp [hs,ht]),
    card_insert_of_notMem hs, Nat.add_le_add_iff_right]
  simp only [ne_eq,e]

theorem cross (s t : Site k x y) (hne : x ≠ y) :
    Near (insert x s.val) (insert y t.val) ↔ s = t := by
  have u : insert x s.val ∪ insert y t.val = insert x (insert y (s.val ∪ t.val)) := by
    ext; simp; tauto
  have a := s.property
  have b := t.property
  unfold Near
  rw [u, card_insert_of_notMem (show x ∉ insert y (s.val ∪ t.val) by simp [hne,a.2.1,b.2.1]),
    card_insert_of_notMem (show y ∉ s.val ∪ t.val by simp [a.2.2,b.2.2]), card_insert_of_notMem a.2.1]
  constructor
  · rintro ⟨_, h⟩
    have h₁ : s.val = s.val ∪ t.val := eq_of_subset_of_card_le subset_union_left (by omega)
    have h₂ : t.val = s.val ∪ t.val := eq_of_subset_of_card_le subset_union_right (by omega)
    exact Subtype.ext (h₁.trans h₂.symm)
  · rintro rfl
    refine ⟨fun eq => ?_, by rw [union_idempotent]⟩
    have : x ∈ insert y s.val := eq ▸ mem_insert_self x s.val
    exact a.2.1 ((mem_insert.mp this).resolve_left hne)

theorem forced {c : Finset α → Fin (k+1)} (hc : Rainbow k c)
    (hne : x ≠ y) (s : Site k x y) (a : Fin (k+1)) :
    Available k x y c s a ↔ a = c (insert x s.val) ∨ a = c (insert y s.val) := by
  have hx := s.property.2.1
  have hy := s.property.2.2
  have h := (rainbow_iff c).mp hc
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
    exact (ha _ (by rw [card_erase_of_mem hz,sz]; omega)
      ⟨fun _ => ym,fun _ => xm⟩ ⟨fun e => hy' (e.symm ▸ ym), by rw [site_size s hx]; exact le.trans sz.le⟩ eq.symm).elim
  · rintro (rfl|rfl) t ht ho e
    · exact h _ _ (site_size s hx) ht e
    · exact h _ _ (site_size s hy) ht ((same_outside s ho hne).mp e)

/-- Combine an exterior colouring and two chosen layers. -/
def assemble (b : Finset α → C) (f g : Site k x y → C) (t : Finset α) : C :=
  if h : t.card = k ∧ x ∈ t ∧ y ∉ t then
    f ⟨t.erase x, by rw [card_erase_of_mem h.2.1]; have := h.1; have := card_pos.mpr ⟨x,h.2.1⟩; omega,
       notMem_erase _ _,fun z => h.2.2 (mem_erase.mp z).2⟩
  else if h' : t.card = k ∧ y ∈ t ∧ x ∉ t then
    g ⟨t.erase y, by rw [card_erase_of_mem h'.2.1]; have := h'.1; have := card_pos.mpr ⟨y,h'.2.1⟩; omega,
       fun z => h'.2.2 (mem_erase.mp z).2,notMem_erase _ _⟩
  else b t

theorem assemble_outer (b : Finset α → C) (f g : Site k x y → C) {t : Finset α}
    (ho : Outside x y t) : assemble b f g t = b t := by
  unfold assemble
  rw [dif_neg (fun h => h.2.2 (ho.mp h.2.1)), dif_neg (fun h => h.2.2 (ho.mpr h.2.1))]

theorem assemble_first (b : Finset α → C) (f g : Site k x y → C) (hne : x ≠ y)
    (s : Site k x y) : assemble b f g (insert x s.val) = f s := by
  unfold assemble
  rw [dif_pos (show _ ∧ _ ∧ _ from ⟨site_size s s.property.2.1, mem_insert_self ..,
    by simp [hne.symm,s.property.2.2]⟩)]
  exact congrArg f (Subtype.ext (erase_insert s.property.2.1))

theorem assemble_second (b : Finset α → C) (f g : Site k x y → C) (hne : x ≠ y)
    (s : Site k x y) : assemble b f g (insert y s.val) = g s := by
  unfold assemble
  rw [dif_neg (fun h => h.2.2 (mem_insert_self ..))]
  rw [dif_pos (show _ ∧ _ ∧ _ from ⟨site_size s s.property.2.2, mem_insert_self ..,
    by simp [hne,s.property.2.1]⟩)]
  exact congrArg g (Subtype.ext (erase_insert s.property.2.2))

theorem split_set (x y : α) {t : Finset α} (ht : t.card = k) :
    Outside x y t ∨ (∃ s : Site k x y, t = insert x s.val) ∨
      (∃ s : Site k x y, t = insert y s.val) := by
  by_cases hx : x ∈ t <;> by_cases hy : y ∈ t
  · exact .inl ⟨fun _ => hy,fun _ => hx⟩
  · have pos := card_pos.mpr ⟨x,hx⟩
    exact .inr (.inl ⟨⟨t.erase x,by rw [card_erase_of_mem hx]; omega,
      notMem_erase _ _,fun z => hy (mem_erase.mp z).2⟩,(insert_erase hx).symm⟩)
  · have pos := card_pos.mpr ⟨y,hy⟩
    exact .inr (.inr ⟨⟨t.erase y,by rw [card_erase_of_mem hy]; omega,
      fun z => hx (mem_erase.mp z).2,notMem_erase _ _⟩,(insert_erase hy).symm⟩)
  · exact .inl (by unfold Outside; simp [hx,hy])

theorem extend (hne : x ≠ y) (b : Finset α → C) (hb : OuterProper k x y b)
    (hl : Lift SiteEdge (Available k x y b)) :
    ∃ c : Finset α → C, Proper k c ∧ ∀ t, Outside x y t → c t = b t := by
  obtain ⟨f,g,hn,hgap,ha⟩ := hl
  refine ⟨assemble b f g, ?_, fun _ => assemble_outer b f g⟩
  intro s t hs ht e
  rcases split_set x y hs with os|⟨i,rfl⟩|⟨i,rfl⟩ <;>
    rcases split_set x y ht with ot|⟨j,rfl⟩|⟨j,rfl⟩
  · rw [assemble_outer _ _ _ os, assemble_outer _ _ _ ot]
    exact hb s t hs ht os ot e
  · rw [assemble_outer _ _ _ os, assemble_first _ _ _ hne]
    exact Ne.symm ((hgap j _).mpr (.inl rfl) _ hs os (near_symm hs ht e))
  · rw [assemble_outer _ _ _ os, assemble_second _ _ _ hne]
    exact Ne.symm ((hgap j _).mpr (.inr rfl) _ hs os ((same_outside j os hne).mpr
      (near_symm hs ht e)))
  · rw [assemble_first _ _ _ hne,assemble_outer _ _ _ ot]
    exact (hgap i _).mpr (.inl rfl) _ ht ot e
  · rw [assemble_first _ _ _ hne,assemble_first _ _ _ hne]
    exact (ha i j ((same_side i j i.property.2.1 j.property.2.1).mp e)).1
  · rw [assemble_first _ _ _ hne,assemble_second _ _ _ hne, (cross i j hne).mp e]
    exact hn j
  · rw [assemble_second _ _ _ hne,assemble_outer _ _ _ ot]
    exact (hgap i _).mpr (.inr rfl) _ ht ot ((same_outside i ot hne).mpr e)
  · rw [assemble_second _ _ _ hne,assemble_first _ _ _ hne,
      (cross j i hne).mp (near_symm hs ht e)]
    exact (hn i).symm
  · rw [assemble_second _ _ _ hne,assemble_second _ _ _ hne]
    exact (ha i j ((same_side i j i.property.2.2 j.property.2.2).mp e)).2

/-- Exact completion test for any two distinguished elements. -/
theorem completion_iff (hne : x ≠ y) (b : Finset α → Fin (k+1)) :
    (∃ c, Rainbow k c ∧ ∀ t, Outside x y t → c t = b t) ↔
      OuterProper k x y b ∧ Two (Available k x y b) ∧
      TwoColourable (Conflict SiteEdge (Available k x y b)) := by
  rw [← lift_iff]
  constructor
  · rintro ⟨c,hc,he⟩
    have hp := (rainbow_iff c).mp hc
    refine ⟨fun s t hs ht os ot e => ?_, fun i => c (insert x i.val),
      fun i => c (insert y i.val), fun i => ?_, ?_, ?_⟩
    · rw [← he s os,← he t ot]
      exact hp s t hs ht e
    · exact hp _ _ (site_size i i.property.2.1) (site_size i i.property.2.2)
        ((cross i i hne).mpr rfl)
    · intro i a
      rw [← forced hc hne i a]
      constructor <;> intro h t ht ho e
      · rw [he t ho]; exact h t ht ho e
      · rw [← he t ho]; exact h t ht ho e
    · intro i j e
      exact ⟨hp _ _ (site_size i i.property.2.1) (site_size j j.property.2.1)
        ((same_side i j i.property.2.1 j.property.2.1).mpr e),
        hp _ _ (site_size i i.property.2.2) (site_size j j.property.2.2)
        ((same_side i j i.property.2.2 j.property.2.2).mpr e)⟩
  · rintro ⟨hb,hl⟩
    obtain ⟨c,hc,he⟩ := extend hne b hb hl
    exact ⟨c,(rainbow_iff c).mpr hc,he⟩

end Johnson
