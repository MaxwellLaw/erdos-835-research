/-
Copyright (c) 2026 MaxwellLaw. Released under the Apache 2.0 license.
-/
import Triangle
namespace Johnson
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
variable {c : Finset α → Fin (k+1)}

/-- Equal numbers of neighbours and colours force surjectivity on stars. -/
theorem star (hc : Rainbow k c) (size : Fintype.card α = 2*k)
    {s : Finset α} (hs : s.card + 1 = k) :
    Set.BijOn (fun i => c (insert i s)) (↑(sᶜ) : Set α) (Set.univ : Set (Fin (k+1))) := by
  have hsz : (sᶜ).card = k+1 := by rw [card_compl,size]; omega
  have inj : Set.InjOn (fun i => c (insert i s)) (↑(sᶜ) : Set α) := by
    intro i hi j hj e
    have pi := mem_compl.mp hi
    have pj := mem_compl.mp hj
    by_contra ne
    apply (rainbow_iff c).mp hc _ _ (by rw [card_insert_of_notMem pi,hs])
      (by rw [card_insert_of_notMem pj,hs]) _ e
    have u : insert i s ∪ insert j s = insert i (insert j s) := by
      ext; simp; tauto
    refine ⟨fun h => ne ((insert_inj pi).mp h),?_⟩
    rw [u,card_insert_of_notMem (show i ∉ insert j s by simp [ne,pi]),
      card_insert_of_notMem pj,card_insert_of_notMem pi]
  have full : (sᶜ).image (fun i => c (insert i s)) = univ :=
    eq_univ_of_card _ ((card_image_iff.mpr inj).trans (hsz.trans (Fintype.card_fin _).symm))
  refine ⟨fun _ _ => Set.mem_univ _, inj, ?_⟩
  intro a _
  exact mem_image.mp (show a ∈ (sᶜ).image (fun i => c (insert i s)) by rw [full]; exact mem_univ _)

/-- Fix k−2 points. Among the k+2 remaining points, each colour gives a
perfect matching. Fixing one more free point selects exactly one partner. -/
theorem unique_partner (hc : Rainbow k c) (size : Fintype.card α = 2*k)
    {s : Finset α} (hs : s.card + 2 = k) {z : α} (hz : z ∉ s) (a : Fin (k+1)) :
    ∃! j : α, j ∉ s ∧ j ≠ z ∧ c (insert j (insert z s)) = a := by
  have e := star hc size (s := insert z s) (by rw [card_insert_of_notMem hz]; omega)
  obtain ⟨i,hi,eq⟩ := e.2.2 (Set.mem_univ a)
  have hn := mem_compl.mp hi
  refine ⟨i,⟨fun h => hn (mem_insert_of_mem h),fun h => hn (mem_insert.mpr (.inl h)),eq⟩,?_⟩
  rintro j ⟨hj,ne,ej⟩
  exact e.2.1 (mem_compl.mpr (by simp [hj,ne])) hi (ej.trans eq.symm)

omit [Fintype α] in
/-- Remove one element from a (k−1)-set with two extra points.
Each colour other than the two single insertions occurs exactly once. -/
theorem missing_row (hc : Rainbow k c) {s : Finset α} (hs : s.card + 1 = k)
    {u v : α} (hu : u ∉ s) (hv : v ∉ s) (hne : u ≠ v)
    (a : Fin (k+1)) (ha : a ≠ c (insert u s)) (hb : a ≠ c (insert v s)) :
    ∃! z : α, z ∈ s ∧ c (insert u (insert v (s.erase z))) = a := by
  let t := insert u (insert v s)
  have pu : u ∉ insert v s := by simp [hne,hu]
  have pt : t.card = k+1 := by
    unfold t; rw [card_insert_of_notMem pu,card_insert_of_notMem hv,hs]
  have inj : Set.InjOn (fun i => c (t.erase i)) ↑t :=
    card_image_iff.mp (by rw [hc t pt,card_univ,Fintype.card_fin,pt])
  obtain ⟨z,hz,eq⟩ := mem_image.mp
    (show a ∈ t.image (fun i => c (t.erase i)) by rw [hc t pt]; exact mem_univ _)
  change c (t.erase z) = a at eq
  have zu : z ≠ u := by
    rintro rfl
    exact hb (by simpa only [t,erase_insert pu] using eq.symm)
  have zv : z ≠ v := by
    rintro rfl
    exact ha (by simpa only [t,erase_insert_of_ne hne,erase_insert hv] using eq.symm)
  have zs := (mem_insert.mp ((mem_insert.mp hz).resolve_left zu)).resolve_left zv
  refine ⟨z, ⟨zs, ?_⟩, ?_⟩
  · simpa only [t,erase_insert_of_ne zu.symm,erase_insert_of_ne zv.symm] using eq
  · rintro w ⟨hw,ew⟩
    have uw : u ≠ w := fun e => hu (e.symm ▸ hw)
    have vw : v ≠ w := fun e => hv (e.symm ▸ hw)
    apply inj (mem_insert_of_mem (mem_insert_of_mem hw)) hz
    simpa only [t,erase_insert_of_ne uw,erase_insert_of_ne vw] using ew.trans eq.symm
/-- For a fixed (k−2)-set s with z in it, and a colour a, every pair
outside s not in the a-matching extends to exactly one triple of colour
a in the row z. Pairs in the matching cannot extend in this row. -/
theorem row_pair (hc : Rainbow k c) (size : Fintype.card α = 2*k)
    {s : Finset α} (hs : s.card + 2 = k) {z u v : α} (hz : z ∈ s)
    (hu : u ∉ s) (hv : v ∉ s) (hne : u ≠ v) (a : Fin (k+1)) :
    (∃! w : α, w ∉ s ∧ w ≠ u ∧ w ≠ v ∧
      c (insert w (insert u (insert v (s.erase z)))) = a) ↔
      c (insert u (insert v s)) ≠ a := by
  let T := insert u (insert v (s.erase z))
  have uz : u ≠ z := fun e => hu (e.symm ▸ hz)
  have vz : v ≠ z := fun e => hv (e.symm ▸ hz)
  have zm : z ∉ T := by simp [T,uz.symm,vz.symm]
  have ze : insert z T = insert u (insert v s) := by
    unfold T; rw [insert_comm z u,insert_comm z v,insert_erase hz]
  have sz : T.card + 1 = k := by
    unfold T
    rw [card_insert_of_notMem (show u ∉ insert v (s.erase z) by simp [hne,hu]),
      card_insert_of_notMem (show v ∉ s.erase z by simp [hv]), card_erase_of_mem hz]
    have pos := card_pos.mpr ⟨z,hz⟩
    omega
  have bij := star hc size sz
  have not_in (w : α) (h : w ∉ s) (wu : w ≠ u) (wv : w ≠ v) : w ∈ Tᶜ :=
    mem_compl.mpr (by simp [T,h,wu,wv])
  rw [← ze]
  constructor
  · rintro ⟨w,⟨nw,wu,wv,eq⟩,_⟩ ez
    have same : w = z := bij.2.1 (not_in w nw wu wv) (mem_compl.mpr zm) (eq.trans ez.symm)
    exact nw (same.symm ▸ hz)
  · intro e
    obtain ⟨w,hw,eq⟩ := bij.2.2 (Set.mem_univ a)
    have hn := mem_compl.mp hw
    have wz : w ≠ z := by rintro rfl; exact e eq
    have nw : w ∉ s := fun h => hn (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨wz,h⟩)))
    refine ⟨w,⟨nw,fun p => hn (mem_insert.mpr (.inl p)),
      fun p => hn (mem_insert_of_mem (mem_insert.mpr (.inl p))),eq⟩,?_⟩
    rintro j ⟨nj,ju,jv,ej⟩
    exact bij.2.1 (not_in j nj ju jv) hw (ej.trans eq.symm)

omit [Fintype α] in
/-- For each triple, the rows account exactly once for the colours left
over after the three matching colours. -/
theorem triple_rows (hc : Rainbow k c)
    {s : Finset α} (hs : s.card + 2 = k) {u v w : α}
    (hu : u ∉ s) (hv : v ∉ s) (hw : w ∉ s)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (a : Fin (k+1))
    (au : a ≠ c (insert u (insert w s))) (av : a ≠ c (insert v (insert w s)))
    (aw : a ≠ c (insert u (insert v s))) :
    ∃! z : α, z ∈ s ∧ c (insert u (insert v (insert w (s.erase z)))) = a := by
  have sz : (insert w s).card + 1 = k := by rw [card_insert_of_notMem hw]; omega
  obtain ⟨z,⟨hz,eq⟩,uniq⟩ := missing_row hc sz (by simp [uw,hu]) (by simp [vw,hv]) uv a au av
  have zw : z ≠ w := by
    rintro rfl
    exact aw (by simpa only [erase_insert hw] using eq.symm)
  refine ⟨z,⟨(mem_insert.mp hz).resolve_left zw,?_⟩,?_⟩
  · simpa only [erase_insert_of_ne zw.symm] using eq
  · rintro t ⟨ht,et⟩
    have wt : w ≠ t := fun e => hw (e.symm ▸ ht)
    exact uniq t ⟨mem_insert_of_mem ht, by simpa only [erase_insert_of_ne wt] using et⟩
end Johnson
