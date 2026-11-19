import IpRustKeep6

/-! # The storage the completed reassemblies hold (`released_charge`)

`keep6` with completed reassemblies on the way checks its room with their
storage counted as freed (`fits_after(added, replaced + released_charge)`),
and only then frees them (`free_released`).

* `freedAt_items`: freeing a held row leaves every other row of the slot
  table as it was.
* `released_charge_spec`: `released_charge` is the storage `free_released`
  frees, and `free_released` leaves every row it does not free as it was.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

section Released6Charge

variable {B : Type} (bytes : B → List U8)

/-- Freeing a held row (`free_slot`) changes no other row of the slot
table. -/
theorem freedAt_items {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    {s s1 : engine.Ip B Q S F H} {m : IpSpec.Machine} {row : Usize} {k : IpSpec.Key}
    (rel : Rel bytes s m) (rk : RowKey s row k) (fa : FreedAt inst s row s1) :
    ∀ j, j ≠ row.val → s1.slots.items.val[j]? = s.slots.items.val[j]? := by
  obtain ⟨c, l, ch, f, v, hc, le, run, rfl, -⟩ := fa
  obtain ⟨mem, r, item, -⟩ := rk
  obtain ⟨okS, xs, holdS, -, -, -⟩ := rel.slots
  have rS : row.val < S.val := by
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp item
    have := s.slots.items.property
    omega
  have rowsLen : (rowsOf s.slots s.slot_chain).length = xs.length := by
    simp [rowsOf, chainRows_length, holdS.length]
  have pos : 0 < s.slot_chain.len.val := by
    rw [holdS.length, ← rowsLen]
    exact List.length_pos_of_mem mem
  have llen : 0 < s.slots.len.val := by have := okS.count; simp at this; omega
  obtain ⟨l', c', hrem, rem, -, -, -⟩ := remove_spec s.slots s.slot_chain row r rS item pos llen
  unfold reassembly.Ip.free_slot at run
  rw [hc, bind_ok, hrem, bind_ok] at run
  obtain ⟨l1, -, hrest⟩ := ok_of_bind_ok _ _ _ run
  obtain ⟨v', hrel, -⟩ := release_storage_spec inst
    { s with slots := l', slot_chain := c', fragments := l1 } c le
  rw [hrel] at hrest
  simp only [ok.injEq] at hrest
  have e : l = l' := by
    have := congrArg engine.Ip.slots hrest
    simpa using this.symm
  intro j ne
  subst e
  rw [rem.items j]
  simp [ne]

/-- Freeing a held row (`free_slot`) leaves the fragment chain of every
other held row as it was: the same rows, holding the same fragments. -/
theorem freedAt_fragments {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    {s s1 : engine.Ip B Q S F H} {m : IpSpec.Machine} {row : Usize} {k : IpSpec.Key}
    (rel : Rel bytes s m) (rk : RowKey s row k) (fa : FreedAt inst s row s1) (j : Nat)
    (ne : j ≠ row.val) (r' : engine.Reassembly B)
    (item' : s.slots.items.val[j]? = some (some r')) :
    rowsOf s1.fragments r'.fragments = rowsOf s.fragments r'.fragments ∧
      ∀ ys, ChainHolds s.fragments r'.fragments ys → ChainHolds s1.fragments r'.fragments ys := by
  obtain ⟨c, l, ch, f, v, hc, le, run, rfl, -⟩ := fa
  obtain ⟨mem, r, item, -⟩ := rk
  obtain ⟨okS, xs, holdS, okF, inSlots, -⟩ := rel.slots
  have rowsLen : (rowsOf s.slots s.slot_chain).length = xs.length := by
    simp [rowsOf, chainRows_length, holdS.length]
  have len := inSlots.length_eq
  obtain ⟨p, hpr⟩ := List.mem_iff_getElem?.mp mem
  have hpx : p < xs.length := by
    rw [← rowsLen]; exact (List.getElem?_eq_some_iff.mp hpr).1
  have hpm : p < m.slots.length := by omega
  have rx : r = xs[p] := by
    obtain ⟨r0, hr0, item0⟩ := holdS.items p hpx
    rw [hpr] at hr0; cases hr0
    rw [item] at item0; simpa using item0
  subst rx
  have rS : row.val < S.val := by
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp item
    have := s.slots.items.property
    omega
  have jS : j < S.val := by
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp item'
    have := s.slots.items.property
    omega
  have rows1 : [s.slot_chain].flatMap (rowsOf s.slots) = rowsOf s.slots s.slot_chain := by simp
  have memJ : j ∈ rowsOf s.slots s.slot_chain := by
    rw [← rows1]; exact (okS.held j jS).mp ⟨r', item'⟩
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp memJ
  have hqx : q < xs.length := by
    rw [← rowsLen]; exact (List.getElem?_eq_some_iff.mp hq).1
  have rq : r' = xs[q] := by
    obtain ⟨r0, hr0, item0⟩ := holdS.items q hqx
    rw [hq] at hr0; cases hr0
    rw [item'] at item0; simpa using item0
  subst rq
  have qp : q ≠ p := by
    intro e; subst e; rw [hpr] at hq; exact ne (Option.some.inj hq).symm
  have pos : 0 < s.slot_chain.len.val := by
    rw [holdS.length, ← rowsLen]
    exact List.length_pos_of_mem mem
  have llen : 0 < s.slots.len.val := by have := okS.count; simp at this; omega
  obtain ⟨l', c', hrem, -, -, -, -⟩ := remove_spec s.slots s.slot_chain row xs[p] rS item pos llen
  obtain ⟨fs, holdF, -, -⟩ := inSlots.get hpx hpm
  have splitF := map_split (fun r : engine.Reassembly B => r.fragments) xs p hpx
  rw [splitF] at okF
  obtain ⟨f', hf', -, others⟩ := free_chain_spec _ _ fs s.fragments xs[p].fragments okF holdF
  unfold reassembly.Ip.free_slot at run
  rw [hc, bind_ok, hrem, bind_ok] at run
  obtain ⟨l1, hl1, hrest⟩ := ok_of_bind_ok _ _ _ run
  rw [hf'] at hl1
  simp only [ok.injEq] at hl1
  rw [← hl1] at hrest
  obtain ⟨v', hrel, -⟩ := release_storage_spec inst
    { s with slots := l', slot_chain := c', fragments := f' } c le
  rw [hrel] at hrest
  simp only [ok.injEq] at hrest
  have e : f = f' := by
    have := congrArg engine.Ip.fragments hrest
    simpa using this.symm
  subst e
  exact others _ (other_mem (fun r : engine.Reassembly B => r.fragments) xs p q hqx qp)

/-- The row `j` of `t'` is the row `j` of `t`, and if it holds a
reassembly, its fragment chain has the same rows holding the same
fragments. -/
def RowKept {Q S F H : Usize} (t t' : engine.Ip B Q S F H) (j : Nat) : Prop :=
  t'.slots.items.val[j]? = t.slots.items.val[j]? ∧
    ∀ r, t.slots.items.val[j]? = some (some r) →
      rowsOf t'.fragments r.fragments = rowsOf t.fragments r.fragments ∧
      ∀ ys, ChainHolds t.fragments r.fragments ys → ChainHolds t'.fragments r.fragments ys

theorem RowKept.refl {Q S F H : Usize} (t : engine.Ip B Q S F H) (j : Nat) : RowKept t t j :=
  ⟨rfl, fun _ _ => ⟨rfl, fun _ h => h⟩⟩

theorem RowKept.trans {Q S F H : Usize} {t t1 t2 : engine.Ip B Q S F H} {j : Nat}
    (a : RowKept t t1 j) (b : RowKept t1 t2 j) : RowKept t t2 j := by
  refine ⟨b.1.trans a.1, fun r h => ?_⟩
  have h1 : t1.slots.items.val[j]? = some (some r) := a.1.trans h
  obtain ⟨ra, ca⟩ := a.2 r h
  obtain ⟨rb, cb⟩ := b.2 r h1
  exact ⟨rb.trans ra, fun ys hy => cb ys (ca ys hy)⟩

/-- Freeing a held row keeps every other row (`RowKept`). -/
theorem freedAt_kept {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    {s s1 : engine.Ip B Q S F H} {m : IpSpec.Machine} {row : Usize} {k : IpSpec.Key}
    (rel : Rel bytes s m) (rk : RowKey s row k) (fa : FreedAt inst s row s1) (j : Nat)
    (ne : j ≠ row.val) : RowKept s s1 j :=
  ⟨freedAt_items bytes rel rk fa j ne,
    fun r' item' => freedAt_fragments bytes rel rk fa j ne r' item'⟩

/-- `released_charge`'s loop and `free_released`'s loop from the `i`-th
released row, side by side: the charges `released_charge` adds up, read
in `s`, are the storage the frees release, and the frees change no row
they do not free. -/
theorem released_charge_loop_spec {Draft : Type} {Q S F H : Usize}
    (inst : buffer.Buffer B Draft) (s : engine.Ip B Q S F H) (released : receive6.Released S)
    (cnt : released.count.val ≤ S.val) (nd : (releasedRows released).Nodup) :
    ∀ (n : Nat) (i : Usize) (t : engine.Ip B Q S F H) (mt : IpSpec.Machine)
      (ks : List IpSpec.Key) (charge : U64),
      i.val + n = released.count.val → Rel bytes t mt →
      List.Forall₂ (RowKey t) ((releasedRows released).drop i.val) ks →
      (∀ row ∈ (releasedRows released).drop i.val,
        t.slots.items.val[row.val]? = s.slots.items.val[row.val]?) →
      charge.val + t.storage.val = s.storage.val →
      ∃ c t', receive6.Ip.released_charge_loop inst s released i charge = ok c ∧
        receive6.Ip.free_released_loop inst t released i = ok t' ∧
        c.val + t'.storage.val = s.storage.val ∧
        ∀ j, j ∉ ((releasedRows released).drop i.val).map (·.val) → RowKept t t' j
  | 0, i, t, mt, ks, charge, hk, rel, rows, same, sum => by
    have ni : ¬ i < released.count := by
      intro h; have := (UScalar.lt_equiv _ _).mp h; omega
    refine ⟨charge, t, ?_, ?_, sum, fun j _ => RowKept.refl t j⟩
    · rw [receive6.Ip.released_charge_loop]; simp [ni]
    · rw [receive6.Ip.free_released_loop]; simp [ni]
  | n + 1, i, t, mt, ks, charge, hk, rel, rows, same, sum => by
    have ilt : i < released.count := (UScalar.lt_equiv _ _).mpr (by omega)
    have iS : i < S := (UScalar.lt_equiv _ _).mpr (by omega)
    have len : released.rows.val.length = S.val := released.rows.property
    have inside : i.val < released.rows.length := by
      simp only [Array.length]; omega
    obtain ⟨row0, hrow, hrowv⟩ := ok_of_spec (Array.index_usize_spec released.rows i inside)
    have e : (releasedRows released).drop i.val =
        row0 :: (releasedRows released).drop (i.val + 1) := by
      unfold releasedRows
      rw [take_count_drop_cons _ _ _ (by omega) (by omega), hrowv]
    have ndi : ((releasedRows released).drop i.val).Nodup := nd.sublist (List.drop_sublist _ _)
    rw [e] at rows same ndi
    cases rows with
    | cons rk0 rest =>
      rename_i k0 ks'
      obtain ⟨fr, keep⟩ := free_one bytes inst t mt rel row0 k0 rk0
      obtain ⟨s1, freed, rel1⟩ := frees_rel bytes inst t mt rel row0 _ fr
      obtain ⟨c0, l, ch, f, v, hc0, le0, run1, eqs1, hv⟩ := freed
      have freed : FreedAt inst t row0 s1 := ⟨c0, l, ch, f, v, hc0, le0, run1, eqs1, hv⟩
      -- The row's charge, read in `s`, is its charge in `t`.
      have charge0 : engine.Ip.slot_charge inst s row0 = ok c0 := by
        obtain ⟨-, r0, item0, -⟩ := rk0
        have itemS : s.slots.items.val[row0.val]? = some (some r0) := by
          rw [← same row0 List.mem_cons_self]; exact item0
        have rS : row0.val < S.val := by
          obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp item0
          have := t.slots.items.property
          omega
        have ht := hc0
        unfold engine.Ip.slot_charge at ht ⊢
        rw [links_get_some t.slots row0 rS r0 item0] at ht
        rw [links_get_some s.slots row0 rS r0 itemS]
        exact ht
      obtain ⟨charge1, hcharge1, charge1v⟩ := ok_of_spec
        (U64.add_spec (x := charge) (y := c0) (by
          have : charge.val + c0.val ≤ s.storage.val := by omega
          scalar_tac))
      obtain ⟨i1, hi1, hi1v⟩ :=
        ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have i1v : i1.val = i.val + 1 := by simpa using hi1v
      have nd' := List.nodup_cons.mp ndi
      have frame := freedAt_items bytes rel rk0 freed
      have s1v : s1.storage.val = t.storage.val - c0.val := by rw [eqs1]; exact hv
      obtain ⟨c, t', loop, frees, total, kept⟩ := released_charge_loop_spec inst s released cnt nd
        n i1 s1 (mt.put k0 none) ks' charge1 (by omega) rel1
        (by
          rw [i1v]
          exact forall₂_imp_mem rest (fun x hx y r => keep s1 freed x y
            (by rintro rfl; exact nd'.1 hx) r))
        (by
          rw [i1v]
          intro row hr
          rw [frame row.val (fun h => nd'.1 (by
            have : row = row0 := UScalar.eq_of_val_eq h
            exact this ▸ hr))]
          exact same row (List.mem_cons_of_mem _ hr))
        (by rw [charge1v]; omega)
      refine ⟨c, t', ?_, ?_, total, ?_⟩
      · rw [receive6.Ip.released_charge_loop]
        simp only [ilt, iS, ↓reduceIte, hrow, bind_ok, charge0, hcharge1, hi1]
        exact loop
      · rw [receive6.Ip.free_released_loop]
        simp only [ilt, iS, ↓reduceIte, hrow, bind_ok, run1, hi1]
        exact frees
      · intro j nj
        rw [e, List.map_cons, List.mem_cons, not_or] at nj
        exact (freedAt_kept bytes rel rk0 freed j nj.1).trans (kept j (by rw [i1v]; exact nj.2))

/-- `released_charge` is the storage `free_released` frees: the charges of
the released rows, each read before any of them is freed; and freeing them
leaves every other row as it was (`RowKept`). -/
theorem released_charge_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (released : receive6.Released S) (rs : Released6 s m released m1) :
    ∃ (c : U64) (s1 : engine.Ip B Q S F H),
      receive6.Ip.released_charge inst s released = ok c ∧
      receive6.Ip.free_released inst s released = ok s1 ∧
      c.val ≤ s.storage.val ∧ s1.storage.val = s.storage.val - c.val ∧
      Rel bytes s1 m1 ∧ Freed s s1 ∧
      ∀ j, j ∉ (releasedRows released).map (·.val) → RowKept s s1 j := by
  obtain ⟨s1, run, rel1, fd⟩ :=
    free_released_spec bytes inst s m rel released rs.1 m1 (rs.frees bytes inst rel)
  obtain ⟨cnt, nd, ks, rows, -⟩ := rs
  obtain ⟨c, t', loop, frees, total, kept⟩ := released_charge_loop_spec bytes inst s released
    cnt nd released.count.val 0#usize s m ks 0#u64 (by simp) rel (by simpa using rows)
    (fun _ _ => rfl) (by simp)
  unfold receive6.Ip.free_released at run
  rw [frees] at run
  simp only [ok.injEq] at run
  subst run
  refine ⟨c, t', loop, by unfold receive6.Ip.free_released; exact frees, by omega, by omega,
    rel1, fd, fun j nj => kept j (by simpa using nj)⟩

/-! ## What a kept fragment adds to the spec state -/

/-- What an offset-zero record holds. -/
def zeroCharge : Option IpSpec.Zero → Nat
  | none => 0
  | some z => z.header.length + z.invoking.length

/-- A reassembly the machine holds sits at some position of its slots. -/
theorem slot_at {m : IpSpec.Machine} {kk : IpSpec.Key} {r : IpSpec.Reassembly}
    (look : m.lookup kk = some r) :
    ∃ p, ∃ hp : p < m.slots.length, m.slots[p].1 = kk ∧ m.slots[p].2 = r := by
  obtain ⟨e, he, ek, er⟩ := IpSpec.lookup_mem look
  obtain ⟨p, hp, hpe⟩ := List.getElem_of_mem he
  exact ⟨p, hp, by rw [hpe]; exact ek, by rw [hpe]; exact er⟩

/-- With no reassembly of the key, `put` adds one at the end. -/
theorem kept_slots_absent (m : IpSpec.Machine) (k : engine.Key) (piece : engine.Fragment B)
    (z : Option (engine.Zero B)) (look : m.lookup (key k) = none) :
    (kept bytes m k piece z).slots = m.slots ++
      [(key k, IpSpec.accumulate m.now none (fragment bytes piece) (z.map (IpRust.zero bytes)))] := by
  have noKeys : ∀ e ∈ m.slots, e.1 ≠ key k := by
    simpa only [IpSpec.Machine.lookup, Option.map_eq_none_iff, List.find?_eq_none,
      beq_iff_eq] using look
  have filter : m.slots.filter (fun e => e.1 != key k) = m.slots := by
    apply List.filter_eq_self.mpr
    intro e he
    simpa using noKeys e he
  unfold kept
  rw [IpSpec.Machine.put_eq]
  simp only [look, filter]

/-- With the reassembly of the key at position `p`, `put` moves it, with
the fragment added, to the end. -/
theorem kept_slots_present (m : IpSpec.Machine) (nd : IpSpec.SlotsDistinct m) (k : engine.Key)
    (piece : engine.Fragment B) (z : Option (engine.Zero B)) (r : IpSpec.Reassembly)
    (look : m.lookup (key k) = some r) (p : Nat) (hp : p < m.slots.length)
    (pk : m.slots[p].1 = key k) :
    (kept bytes m k piece z).slots = m.slots.eraseIdx p ++
      [(key k, IpSpec.accumulate m.now (some r) (fragment bytes piece)
        (z.map (IpRust.zero bytes)))] := by
  have filter : m.slots.filter (fun e => e.1 != key k) = m.slots.eraseIdx p := by
    rw [← pk]; exact filter_key_eraseIdx m.slots p hp nd
  unfold kept
  rw [IpSpec.Machine.put_eq]
  simp only [look, filter]

/-- A kept fragment adds one fragment row. -/
theorem kept_frags (m : IpSpec.Machine) (nd : IpSpec.SlotsDistinct m) (k : engine.Key)
    (piece : engine.Fragment B) (z : Option (engine.Zero B)) :
    ((kept bytes m k piece z).slots.map (fun e => e.2.fragments.length)).sum =
      (m.slots.map (fun e => e.2.fragments.length)).sum + 1 := by
  cases look : m.lookup (key k) with
  | none =>
    rw [kept_slots_absent bytes m k piece z look]
    simp [IpSpec.accumulate]
  | some r =>
    obtain ⟨p, hp, pk, pr⟩ := slot_at look
    rw [kept_slots_present bytes m nd k piece z r look p hp pk]
    have permSum := ((perm_eraseIdx_back m.slots p hp).map
      (fun e => e.2.fragments.length)).sum_eq
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      at permSum
    rw [pr] at permSum
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      IpSpec.accumulate, List.length_append, List.length_singleton]
    omega

/-- The storage of the spec state with a fragment kept, when the key has no
reassembly: a new one, its key and the fragment (with its offset-zero
record). -/
theorem kept_storage_absent (m : IpSpec.Machine) (k : engine.Key) (piece : engine.Fragment B)
    (z : Option (engine.Zero B)) (look : m.lookup (key k) = none) :
    (kept bytes m k piece z).storage = m.storage + (1 + (key k).storage) +
      (1 + (fragment bytes piece).bytes.length) + zeroCharge (z.map (IpRust.zero bytes)) := by
  have bal := kept_storage_balance bytes m k piece z
  rw [kept_slots_absent bytes m k piece z look] at bal
  simp only [IpSpec.storageList, Admission.charge_append, Admission.charge_singleton] at bal
  cases z <;>
    simp [IpSpec.accumulate, IpSpec.Reassembly.storage, IpSpec.storageList, zeroCharge] at bal ⊢ <;>
    omega

/-- The storage of the spec state with a fragment kept into the held
reassembly `r`: the fragment, and an offset-zero record replacing the
held one. -/
theorem kept_storage_present (m : IpSpec.Machine) (nd : IpSpec.SlotsDistinct m) (k : engine.Key)
    (piece : engine.Fragment B) (z : Option (engine.Zero B)) (r : IpSpec.Reassembly)
    (look : m.lookup (key k) = some r) :
    (kept bytes m k piece z).storage + (if z.isSome then zeroCharge r.zero else 0) =
      m.storage + (1 + (fragment bytes piece).bytes.length) +
        zeroCharge (z.map (IpRust.zero bytes)) := by
  obtain ⟨p, hp, pk, pr⟩ := slot_at look
  have bal := kept_storage_balance bytes m k piece z
  rw [kept_slots_present bytes m nd k piece z r look p hp pk] at bal
  have old := storageList_eraseIdx (fun e : IpSpec.Key × IpSpec.Reassembly =>
    e.1.storage + e.2.storage) m.slots p hp
  rw [pk, pr] at old
  simp only [IpSpec.storageList, Admission.charge_append, Admission.charge_singleton] at bal old
  cases z <;> cases hz : r.zero <;>
    simp [IpSpec.accumulate, IpSpec.Reassembly.storage, IpSpec.storageList, zeroCharge, hz,
      Admission.charge_append] at bal old ⊢ <;>
    omega

end Released6Charge

end IpRust

#print axioms IpRust.freedAt_items
#print axioms IpRust.freedAt_fragments
#print axioms IpRust.RowKept.trans
#print axioms IpRust.freedAt_kept
#print axioms IpRust.released_charge_loop_spec
#print axioms IpRust.released_charge_spec
#print axioms IpRust.kept_frags
#print axioms IpRust.kept_storage_absent
#print axioms IpRust.kept_storage_present
