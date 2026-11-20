import IpRustKeep6

/-! # A fragment that joins its reassembly (`keep6`)

`keep6` with no completed reassembly on the way is `keep`. With completed
reassemblies on the way it checks its room with their storage counted as
freed (`fits_after(added, replaced + released_charge)`), and only then
frees them (`free_released`) and keeps the fragment.

* `freedAt_items`: freeing a held row leaves every other row of the slot
  table as it was.
* `released_charge_spec`: `released_charge` is the storage `free_released`
  frees, and `free_released` leaves every row it does not free as it was.
* `kept_frags`, `kept_storage_absent`, `kept_storage_present`: what a kept
  fragment adds to the spec state.
* `fragment6_keep`: `Receive6.keep`, in both paths.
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

/-- A held reassembly's offset-zero record is part of the storage. -/
theorem zeroCharge_le_storage {m : IpSpec.Machine} {kk : IpSpec.Key} {r : IpSpec.Reassembly}
    (look : m.lookup kk = some r) : zeroCharge r.zero ≤ m.storage := by
  obtain ⟨e, he, -, er⟩ := IpSpec.lookup_mem look
  have h1 := Admission.le_charge_of_mem
    (w := fun x : IpSpec.Key × IpSpec.Reassembly =>
      1 + (fun e : IpSpec.Key × IpSpec.Reassembly => e.1.storage + e.2.storage) x) he
  have h2 : Admission.charge (fun x : IpSpec.Key × IpSpec.Reassembly =>
      1 + (fun e : IpSpec.Key × IpSpec.Reassembly => e.1.storage + e.2.storage) x) m.slots ≤
      m.storage := by
    unfold IpSpec.Machine.storage IpSpec.storageList
    omega
  have h0 : zeroCharge r.zero ≤ r.storage := by
    unfold IpSpec.Reassembly.storage
    cases r.zero <;> simp only [zeroCharge] <;> omega
  subst er
  simp only at h1 h2
  omega

/-! ## A fragment that joins its reassembly -/

/-- RFC 8200 4.5 (`Receive6.keep`): a fragment that passes the checks, meets
no held fragment, agrees with the known end, mixes no CE with Not-ECT and
completes nothing joins its reassembly, from the spec state the walk stands
in (the completed reassemblies on the way removed). The engine checks the
room with their storage counted as freed (`keep6`); when it fits, it frees
them and keeps the fragment, and otherwise it is left as it was while no
result fits (`Admitted.congested`). `fewer`: each completed reassembly on
the way held a fragment, so the walk's spec state holds at least that many
fewer fragment rows than `m`. -/
theorem fragment6_keep {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    {s : engine.Ip B Q S F H} {m m1 : IpSpec.Machine} {p0 : List UInt8} {lm : Bool} {packet : B}
    {at_ : receive6.Walking} {fp field : Usize} {released : receive6.Released S}
    (call : Fragment6Call bytes inst s m m1 p0 lm packet at_ fp field released)
    (kept : IpSpec.Kept (conf s.config Q S F H) m)
    (fewer : (m1.slots.map (fun e => e.2.fragments.length)).sum + released.count.val ≤
      (m.slots.map (fun e => e.2.fragments.length)).sum)
    (queueable : IpSpec.Queueable (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val
      fp.val)
    (fits : IpSpec.Fits6 (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val fp.val)
    (room : IpSpec.Available (conf s.config Q S F H) m1
      (IpSpec.key6 (octets (bytes packet)) fp.val))
    (clean : ∀ r, m1.lookup (IpSpec.key6 (octets (bytes packet)) fp.val) = some r →
      r.abandoned = false ∧
      (∀ old ∈ r.fragments,
        ¬ IpSpec.Overlap old (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val) ∧
        ¬ IpSpec.SameFragment old (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val)) ∧
      IpSpec.EndFits r.fragments r.last (IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val))
    (compatible : ∃ code, IpSpec.ReassemblyEcn (accumulated6 (conf s.config Q S F H) m1
      (octets (bytes packet)) at_.limit.val fp.val field.val at_.group).fragments code)
    (incomplete : ∀ n z, ¬ IpSpec.Finished (accumulated6 (conf s.config Q S F H) m1
      (octets (bytes packet)) at_.limit.val fp.val field.val at_.group) n z) :
    Fragment6Done bytes inst s m p0 lm packet at_ fp field released := by
  obtain ⟨room', inside, small, f40⟩ := call.sizes
  -- An offset-zero record is the headers before the Fragment header and the
  -- packet: at most 65,575 octets each.
  have zeroFits : fp.val + at_.limit.val ≤ 262144 := by omega
  have rel := call.rel
  -- The completed reassemblies on the way: their storage, and the engine
  -- with them freed, related to the walk's spec state.
  obtain ⟨c, s1, hc, hs1, cle, s1v, rel1, fd, rowKept⟩ :=
    released_charge_spec bytes inst s m m1 rel released call.released
  have c1 : s1.config = s.config := fd.config
  have accF := accumulated6_fragments (conf s.config Q S F H) m1 (octets (bytes packet))
    at_.limit.val fp.val field.val at_.group
  have unmixed : ¬ (0 ∈ (heldFrags6 m1 (IpSpec.key6 (octets (bytes packet)) fp.val) ++
        [IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val]).map IpSpec.Fragment.ecn ∧
      3 ∈ (heldFrags6 m1 (IpSpec.key6 (octets (bytes packet)) fp.val) ++
        [IpSpec.piece6 (octets (bytes packet)) at_.limit.val fp.val]).map IpSpec.Fragment.ecn) := by
    obtain ⟨code, okc⟩ := compatible
    rw [accF] at okc
    exact not_mixed okc
  obtain ⟨sl, a, b, i, found, hd, fs, start, eight, finish, word, i13, sc, t, nh, hv, htv, nhv,
    eightv, hk, hfound, hhold, hscan, startV, finishV, moreV, codeV, holdF, perm, lastV, zeroV,
    foundV, reachV, -, eq⟩ := queue6_rest bytes laws call kept room clean unmixed
  set p := octets (bytes packet) with hp
  set cfg := conf s.config Q S F H with hcfg
  set acc := accumulated6 cfg m1 p at_.limit.val fp.val field.val at_.group with hacc
  -- The end the engine passes is the spec's.
  set L : Option U32 := if decide (word &&& 1#u16 = 1#u16) then hd.last else some finish with hL
  have lastAcc : L.map (·.val) = acc.last := by
    rw [hacc, accumulated6_last]
    unfold IpSpec.FinalEnd
    rw [← moreV]
    cases mf : decide (word &&& 1#u16 = 1#u16)
    · simp only [hL, mf, Bool.false_eq_true, ↓reduceIte, Option.map_some]
      rw [finishV]
    · simp only [hL, mf, ↓reduceIte]
      exact lastV
  have zIf : IpSpec.zeroIf6 cfg p at_.limit.val fp.val field.val at_.group
      (IpSpec.piece6 p at_.limit.val fp.val) =
      if start = 0#u32 then some (IpSpec.zero6of cfg p at_.limit.val fp.val field.val at_.group)
      else none := by
    unfold IpSpec.zeroIf6
    by_cases z0 : start = 0#u32
    · have : (IpSpec.piece6 p at_.limit.val fp.val).start = 0 := by rw [← startV, z0]; rfl
      simp [this, z0]
    · have : (IpSpec.piece6 p at_.limit.val fp.val).start ≠ 0 := fun h =>
        z0 (UScalar.eq_of_val_eq (by rw [startV, h]; rfl))
      simp [this, z0]
  have bnds := call.walked.bounds call.walk.before
  set zero : Option (engine.Zero B) := if start = 0#u32 then
      some (newZero6 t fp at_.limit (UScalar.cast .U32 field) nh
        (IpSpec.mayReport6 cfg p at_.limit.val at_.group false) at_.group)
    else none with hzero
  have zeroMap : zero.map (IpRust.zero bytes) = IpSpec.zeroIf6 cfg p at_.limit.val fp.val
      field.val at_.group (IpSpec.piece6 p at_.limit.val fp.val) := by
    rw [zIf, hzero]
    by_cases z0 : start = 0#u32
    · simp only [z0, ↓reduceIte, Option.map_some]
      rw [newZero6_view bytes s packet t htv fp at_.limit field nh at_.group nhv
        (by omega) (by omega)]
    · simp [z0]
  -- The engine keeps the fragment: it completes nothing.
  have notDone : ∀ nn : U32, L = some nn →
      ¬ (nn.val ≤ sc.reach.val ∧ (decide (start = 0#u32) || hd.has_zero) = true) := by
    rintro nn hn ⟨reached, hasZ⟩
    have lastN : acc.last = some nn.val := by rw [← lastAcc, hn]; rfl
    have zeroSome : ∃ z, acc.zero = some z := by
      rw [hacc, accumulated6_zero, zIf]
      by_cases z0 : start = 0#u32
      · simp [z0]
      · simp only [z0, ↓reduceIte]
        simp only [z0, decide_false, Bool.false_or] at hasZ
        rw [zeroV] at hasZ
        exact Option.isSome_iff_exists.mp hasZ
    obtain ⟨z, hz⟩ := zeroSome
    refine incomplete nn.val z ⟨lastN, ⟨nn.val, lastN, ?_⟩, hz⟩
    rw [hacc, accF]
    exact (reachV nn.val).mp reached
  set piece := newPiece6 packet eight at_.limit start (decide (word &&& 1#u16 = 1#u16))
    (i13 &&& 3#u8) (UScalar.cast .U32 hd.chain.len) with hpiece
  have toKeep : queue6Rest inst s found (.V6 a b i) piece zero L
      (decide (start = 0#u32) || hd.has_zero) sc released =
      (do
        let s1 ← reassembly6.Ip.keep6 inst s found (.V6 a b i) piece zero L sc.after released
        ok (receive6.Next6.Done, s1)) := by
    cases hl : L with
    | none => rfl
    | some nn =>
      simp only [queue6Rest]
      rw [ite_eq_right (notDone nn hl)]
  -- `keep`'s premises.
  have keyV : key (.V6 a b i) = IpSpec.key6 p fp.val := hk
  have code4 : (i13 &&& 3#u8).val < 4 := by
    rw [UScalar.val_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have pieceV : fragment bytes piece = IpSpec.piece6 p at_.limit.val fp.val := by
    rw [hpiece, moreV]
    exact newPiece6_view bytes packet eight at_.limit fp.val start (i13 &&& 3#u8) _ eightv startV
      codeV code4
  have keptV : IpRust.kept bytes m1 (.V6 a b i) piece zero =
      m1.put (IpSpec.key6 p fp.val) (some acc) := by
    unfold IpRust.kept
    rw [keyV, pieceV, zeroMap]
    rfl
  -- The walk's spec state holds fewer fragment rows than the budget.
  have fragsM : (m.slots.map (fun e => e.2.fragments.length)).sum ≤ F.val :=
    rel.fits.2.2.2.2.2.1
  have heldLen : (heldFrags6 m1 (IpSpec.key6 p fp.val)).length = fs.length := by
    rw [← perm.length_eq, List.length_map]
  have chainLt : hd.chain.len.val < 2 ^ 32 := by
    rw [holdF.length, ← heldLen]
    have sz := rel.sizes.2.2
    have le : (heldFrags6 m1 (IpSpec.key6 p fp.val)).length ≤
        (m1.slots.map (fun e => e.2.fragments.length)).sum := by
      cases look : m1.lookup (IpSpec.key6 p fp.val) with
      | none => simp [heldFrags6, look]
      | some r =>
        obtain ⟨e, he, -, rfl⟩ := IpSpec.lookup_mem look
        simp only [heldFrags6, look, Option.map_some, Option.getD_some]
        exact List.le_sum_of_mem (List.mem_map_of_mem he)
    simp only [endRow] at sz
    omega
  have arrivalV : piece.arrival.val = (((m1.lookup (key (.V6 a b i))).map
      (·.fragments)).getD []).length := by
    rw [keyV]
    show (UScalar.cast .U32 hd.chain.len).val = (heldFrags6 m1 (IpSpec.key6 p fp.val)).length
    rw [UScalar.cast_val_eq, heldLen, ← holdF.length]
    simp only [UScalarTy.numBits]
    exact Nat.mod_eq_of_lt chainLt
  have lastK : L.map (·.val) = IpSpec.FinalEnd ((m1.lookup (key (.V6 a b i))).bind (·.last))
      (fragment bytes piece) := by
    rw [lastAcc, keyV, pieceV, hacc, accumulated6_last]
  -- Where the row is, in the engine and with the completed ones freed.
  obtain ⟨row', hrow', where_⟩ :=
    live_slot_spec bytes inst s m m1 rel released call.released (.V6 a b i)
  rw [hfound] at hrow'
  have e0 : row' = found := by simp only [ok.injEq] at hrow'; exact hrow'.symm
  subst row'
  have notReleased : found.val < S.val → found.val ∉ (releasedRows released).map (·.val) := by
    intro lt mem
    rcases where_ with ⟨big, -⟩ | ⟨-, notRel, -⟩
    · omega
    · obtain ⟨x, hx, hxv⟩ := List.mem_map.mp mem
      exact notRel (UScalar.eq_of_val_eq hxv ▸ hx)
  have atK : (S.val ≤ found.val ∧ m1.lookup (key (.V6 a b i)) = none) ∨
      ∃ q : Nat, (rowsOf s1.slots s1.slot_chain)[q]? = some found.val ∧
        (m1.slots[q]?).map Prod.fst = some (key (.V6 a b i)) := by
    rcases where_ with ⟨big, none_⟩ | ⟨rowS, -, r', e, item, hkey, -, -⟩
    · exact .inl ⟨big, none_⟩
    · have item1 : s1.slots.items.val[found.val]? = some (some r') := by
        rw [(rowKept found.val (notReleased rowS)).1]; exact item
      obtain ⟨okS1, -, -, -, -, -⟩ := rel1.slots
      have rowMem : found.val ∈ rowsOf s1.slots s1.slot_chain := by
        have := (okS1.held found.val rowS).mp ⟨r', item1⟩
        simpa using this
      obtain ⟨q, hq, hrow, hkq⟩ := rowKey_pos bytes rel1 (k := key (.V6 a b i))
        ⟨rowMem, r', item1, by rw [hkey]⟩
      refine .inr ⟨q, hrow, ?_⟩
      rw [List.getElem?_eq_getElem hq]
      simp [hkq]
  -- The held fragments, inside their buffers, and what `scan` says of where
  -- the new one goes.
  obtain ⟨found', hd', fs', hfound', hhold', -, holdF', fin', sorted', ends', -, -, -, -, -, -⟩ :=
    queue6_held bytes inst s m m1 rel released call.released kept.ecn kept.fragmentEnd (.V6 a b i)
  rw [hfound] at hfound'
  simp only [ok.injEq] at hfound'
  subst hfound'
  rw [hhold] at hhold'
  simp only [ok.injEq] at hhold'
  subst hhold'
  obtain rfl := chainHolds_unique holdF holdF'
  obtain ⟨sc', hscan', -, -, -, -, afterZ, afterP⟩ := scan_spec bytes
    inst.coreconvertAsRefSelfSliceU8Inst s.fragments hd.chain fs holdF fin'
    (fun f hf => Nat.lt_of_le_of_lt (ends' f hf) (by decide))
    (UScalar.cast .U64 start) (UScalar.cast .U64 finish) (i13 &&& 3#u8)
  rw [hscan] at hscan'
  simp only [ok.injEq] at hscan'
  subst hscan'
  have c64 : (UScalar.cast .U64 start).val = start.val := by
    rw [UScalar.cast_val_eq]; have := start.hBounds; simp at this ⊢; omega
  rw [c64] at afterZ afterP
  have owned : ∀ r, found.val < S.val → s.slots.items.val[found.val]? = some (some r) →
      r.fragments = hd.chain := by
    intro r lt item
    have get : types.Links.get s.slots found = ok (some r) := links_get_some s.slots found lt r item
    have h2 : reassembly.Ip.hold inst s found =
        ok (reassembly.Hold.mk r.fragments r.last r.zero.isSome) := by
      simp [reassembly.Ip.hold, get, reassembly.hold_of, core.option.Option.is_some]
    rw [hhold] at h2
    simp only [ok.injEq] at h2
    rw [h2]
  have placeK : ∀ r fs', found.val < S.val → s1.slots.items.val[found.val]? = some (some r) →
      ChainHolds s1.fragments r.fragments fs' →
      ((fs'.takeWhile (fun f => decide (f.start.val ≤ piece.start.val))).length = 0 ∧
          F.val ≤ sc.after.val) ∨
        (0 < (fs'.takeWhile (fun f => decide (f.start.val ≤ piece.start.val))).length ∧
          (rowsOf s1.fragments r.fragments)[
            (fs'.takeWhile (fun f => decide (f.start.val ≤ piece.start.val))).length - 1]? =
            some sc.after.val) := by
    intro r fs'' lt item1 hold1
    have rk := rowKept found.val (notReleased lt)
    have item : s.slots.items.val[found.val]? = some (some r) := by rw [← rk.1]; exact item1
    obtain ⟨rowsEq, holdsTo⟩ := rk.2 r item
    have same := owned r lt item
    rw [rowsEq]
    rw [same] at hold1 holdsTo ⊢
    obtain rfl := chainHolds_unique (holdsTo fs holdF) hold1
    show ((before start.val fs).length = 0 ∧ F.val ≤ sc.after.val) ∨
      (0 < (before start.val fs).length ∧
        (rowsOf s.fragments hd.chain)[(before start.val fs).length - 1]? = some sc.after.val)
    by_cases z : (before start.val fs).length = 0
    · refine .inl ⟨z, ?_⟩
      rw [afterZ z, end_val]
      exact rel.sizes.2.2
    · exact .inr ⟨Nat.pos_of_ne_zero z, afterP (Nat.pos_of_ne_zero z)⟩
  have pieceIn : FragmentIn bytes piece := by
    show HeldIn bytes { buf := packet, span := { start := eight, «end» := at_.limit } }
    refine ⟨?_, ?_⟩ <;> simp only <;> omega
  have pieceSmall : (held bytes piece.data).length ≤ 65535 := by
    show (held bytes { buf := packet, span := { start := eight, «end» := at_.limit } }).length ≤ 65535
    rw [held_range]
    simp only [List.length_take, List.length_drop]
    omega
  have zeroIn : ∀ zr, zero = some zr → HeldIn bytes zr.header ∧ HeldIn bytes zr.invoking := by
    intro zr hz
    by_cases z0 : start = 0#u32
    · simp only [hzero, z0, ↓reduceIte, Option.some.injEq] at hz
      subst hz
      refine ⟨⟨by simp [newZero6], ?_⟩, ⟨by simp [newZero6], ?_⟩⟩ <;>
        simp only [newZero6, htv] <;> omega
    · simp [hzero, z0] at hz
  have zeroSize : ∀ zr, zero = some zr →
      0 < (held bytes zr.header).length + (held bytes zr.invoking).length ∧
      (held bytes zr.header).length + (held bytes zr.invoking).length ≤ 262144 := by
    intro zr hz
    by_cases z0 : start = 0#u32
    · simp only [hzero, z0, ↓reduceIte, Option.some.injEq] at hz
      subst hz
      simp only [newZero6, held_range, htv, List.length_take, List.length_drop, octets_length,
        show (0#usize).val = 0 from rfl, Nat.sub_zero]
      constructor <;> omega
    · simp [hzero, z0] at hz
  -- The spec's step to the kept state.
  have here : ReceiveAt cfg m1 p at_ (m1.put (IpSpec.key6 p fp.val) (some acc)) :=
    .keep _ _ _ _ _ _ _ _ _ fp.val field.val call.walked queueable fits room
      (fun r h => ⟨(clean r h).1, fun old ho => ((clean r h).2.1 old ho).1, (clean r h).2.2⟩)
      incomplete
  have ctrl : (m1.put (IpSpec.key6 p fp.val) (some acc)).controls = [] := rel1.controls
  have errs : (m1.put (IpSpec.key6 p fp.val) (some acc)).errors = [] := rel1.errors
  have tr : IpSpec.Transition cfg m (.packet6 p0 lm) (m1.put (IpSpec.key6 p fp.val) (some acc)) :=
    .packet6 m _ _ p0 lm call.walk.wf call.walk.addressed (call.walk.into _ here)
      (.done _ ctrl errs)
  have fresh' : IpSpec.Fresh (conf s1.config Q S F H) (IpRust.kept bytes m1 (.V6 a b i) piece zero) := by
    rw [keptV, c1]; exact IpSpec.transition_fresh rel.valid tr rel.freshSlots
  have headers' : ∀ e ∈ (IpRust.kept bytes m1 (.V6 a b i) piece zero).slots,
      IpSpec.ZeroHasHeader e := by
    rw [keptV]
    refine IpSpec.put_zeroHeaders m1 _ _ rel1.zeroHeaders ?_
    rintro r ⟨⟩ z hz
    simp only at hz
    rw [hacc, accumulated6_zero, zIf] at hz
    by_cases z0 : start = 0#u32
    · simp only [z0, ↓reduceIte, Option.some.injEq] at hz
      subst hz
      simp only [IpSpec.key6, IpSpec.headerOf, IpSpec.zero6of, List.length_take]
      rw [hp, octets_length]
      omega
    · simp only [z0, ↓reduceIte] at hz
      cases look : m1.lookup (IpSpec.key6 p fp.val) with
      | none => rw [look] at hz; cases hz
      | some r0 =>
        rw [look] at hz
        obtain ⟨e, he, ek, er⟩ := IpSpec.lookup_mem look
        have := rel1.zeroHeaders e he z (by rw [er]; exact hz)
        rw [ek] at this
        exact this
  obtain ⟨s', hkeep, cfg', handles, out⟩ := keep_spec bytes inst s1 m1 rel1 found (.V6 a b i)
    piece zero L sc.after (by rw [c1, keyV]; exact room) atK pieceIn pieceSmall zeroIn zeroSize
    arrivalV lastK placeK fresh' headers'
  rw [keptV, c1] at out
  rw [c1] at cfg'
  have drainDone : ∀ y, IpSpec.IcmpDrain cfg (m1.put (IpSpec.key6 p fp.val) (some acc)) y →
      y = m1.put (IpSpec.key6 p fp.val) (some acc) := by
    intro y d
    cases d with
    | done => rfl
    | control _ _ _ _ _ head => rw [ctrl] at head; cases head
    | error _ _ _ _ _ head => rw [errs] at head; cases head
  have stays : reassembly6.Ip.fragment6 inst s packet at_ fp field released =
      ok (receive6.Next6.Done, s) →
      ¬ (m1.put (IpSpec.key6 p fp.val) (some acc)).Fits cfg →
      Fragment6Done bytes inst s m p0 lm packet at_ fp field released := by
    intro run full
    refine ⟨_, run, walk6_reported bytes rel call.walk here
      (fun mid' h => receive6_keep_inv h call.walked queueable fits room clean compatible
        incomplete) rfl (HandlesStep.refl _) (r := false) (.inr ⟨rfl, rfl, ⟨_, .done _ ctrl errs⟩, ?_⟩)⟩
    rintro ⟨after, d, fit⟩
    exact full (drainDone after d ▸ fit)
  by_cases alone : released.count.val = 0
  · -- Nothing completed on the way: `keep` on the engine itself.
    have count0 : released.count = 0#usize := UScalar.eq_of_val_eq (by simpa using alone)
    have same : s1 = s := by
      unfold receive6.Ip.free_released at hs1
      rw [receive6.Ip.free_released_loop] at hs1
      have : ¬ (0#usize < released.count) := by rw [count0]; decide
      simp only [this, ↓reduceIte, ok.injEq] at hs1
      exact hs1.symm
    subst same
    have run : reassembly6.Ip.fragment6 inst s1 packet at_ fp field released =
        ok (receive6.Next6.Done, s') := by
      rw [fragment6_queues bytes laws call queueable fits, eq, toKeep]
      unfold reassembly6.Ip.keep6
      simp [count0, hkeep]
    rcases out with rel' | ⟨rfl, full⟩
    · exact ⟨s', run, cfg', handles, _, .accept tr (by rw [← cfg']; exact rel'.fits), rel'⟩
    · exact stays run full
  · -- `keep6`'s second path: the room counted with the completed
    -- reassemblies freed.
    have countNe : ¬ released.count = 0#usize := fun h => alone (by rw [h]; rfl)
    obtain ⟨zc, hz, zcv, zbound, znone⟩ :=
      zero_charge_spec bytes inst.coreconvertAsRefSelfSliceU8Inst zero zeroIn zeroSize
    have zcN : zc.val = zeroCharge (zero.map (IpRust.zero bytes)) := by
      rw [zcv]; cases zero <;> rfl
    obtain ⟨len, hlen, lenv⟩ :=
      held_len bytes inst.coreconvertAsRefSelfSliceU8Inst piece.data pieceIn
    obtain ⟨i1, hi1, i1v⟩ := add_ok 1#u64 len (by simp; omega)
    obtain ⟨i2, hi2, i2v⟩ := add_ok i1 zc (by simp at i1v; omega)
    have pieceLen : (fragment bytes piece).bytes.length = (held bytes piece.data).length := rfl
    have st1 : m1.storage = s1.storage.val := rel1.storage
    -- What `keep` adds and replaces, and the storage of the kept state.
    obtain ⟨fresh, replaced, hfresh, hrep, freshLe, repLe, balance⟩ :
        ∃ fresh replaced : U64,
          (if found < S then ok 0#u64 else do
            let i ← engine.Key.storage (.V6 a b i)
            1#u64 + i) = ok fresh ∧
          (if zc > 0#u64 then reassembly.Ip.zero_storage inst s found else ok 0#u64) =
            ok replaced ∧
          fresh.val ≤ 33 ∧ replaced.val ≤ s1.storage.val ∧
          (IpRust.kept bytes m1 (.V6 a b i) piece zero).storage + replaced.val =
            s1.storage.val + (1 + (held bytes piece.data).length + zc.val + fresh.val) := by
      rcases where_ with ⟨big, look⟩ | ⟨rowS, -, r', e, item, hkey, look, fs0, -, arr, -, rin, -⟩
      · have noFound : ¬ found < S := fun h => by
          have := (UScalar.lt_equiv _ _).mp h
          omega
        obtain ⟨kc, hkc, kcv⟩ := key_storage_spec (.V6 a b i)
        have k32 : (key (.V6 a b i)).storage ≤ 32 := by
          simp [key, IpSpec.Key.storage, length_a16]
        obtain ⟨fc, hfc, fcv⟩ := add_ok 1#u64 kc (by simp; omega)
        have get := links_get_end s.slots found ((UScalar.le_equiv _ _).mpr big)
        refine ⟨fc, 0#u64, by simp [noFound, hkc, hfc], ?_, by simp at fcv; omega,
          by simp, ?_⟩
        · simp only [reassembly.Ip.zero_storage, get, bind_ok]
          split <;> rfl
        · rw [kept_storage_absent bytes m1 (.V6 a b i) piece zero look, pieceLen, ← zcN, st1]
          simp at fcv
          simp only [show (0#u64).val = 0 from rfl]
          omega
      · have foundLt : found < S := (UScalar.lt_equiv _ _).mpr rowS
        obtain ⟨-, gs, -, -, -, he⟩ := arr
        have ez : e.zero = r'.zero.map (IpRust.zero bytes) := by
          have := congrArg (fun x => x.2.zero) he
          simpa [slot] using this
        have zle := zeroCharge_le_storage look
        have small' : (match r'.zero.map (IpRust.zero bytes) with
            | none => 0 | some zr => zr.header.length + zr.invoking.length) < 2 ^ 64 := by
          have b64 : s1.storage.val < 2 ^ 64 := s1.storage.hBounds
          rw [← ez]
          cases hz0 : e.zero <;> simp only [zeroCharge, hz0] at zle ⊢ <;> omega
        obtain ⟨oldZ, oldRun, oldV⟩ := zero_storage_at bytes inst s found r' rowS item rin small'
        have oldN : oldZ.val = zeroCharge e.zero := by
          rw [oldV, ez]; cases r'.zero <;> rfl
        have present := kept_storage_present bytes m1 rel1.distinct (.V6 a b i) piece zero e look
        by_cases zpos : zc > 0#u64
        · have zs : zero.isSome = true := by
            cases hz0 : zero with
            | none => have := znone.mpr hz0; scalar_tac
            | some _ => rfl
          refine ⟨0#u64, oldZ, by simp [foundLt], by simp [zpos, oldRun], by simp,
            by rw [oldN, ← st1]; exact zle, ?_⟩
          rw [zs] at present
          simp only [↓reduceIte] at present
          rw [oldN, pieceLen, ← zcN, st1] at *
          simp only [show (0#u64).val = 0 from rfl]
          omega
        · have zn : zero = none := znone.mp (Nat.eq_zero_of_not_pos fun h => zpos (by scalar_tac))
          refine ⟨0#u64, 0#u64, by simp [foundLt], by simp [zpos], by simp, by simp, ?_⟩
          rw [zn] at present zcN
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at present
          rw [pieceLen, st1] at present
          simp only [zcN, zeroCharge, Option.map_none, show (0#u64).val = 0 from rfl] at *
          rw [zn]
          omega
    have hfreshN : (if found.val < S.val then ok 0#u64 else do
        let i ← engine.Key.storage (.V6 a b i)
        1#u64 + i) = ok fresh := by simpa using hfresh
    have hrepN : (if 0 < zc.val then reassembly.Ip.zero_storage inst s found else ok 0#u64) =
        ok replaced := by simpa using hrep
    obtain ⟨added, hadded, addedV⟩ := add_ok i2 fresh (by simp at i1v; omega)
    have sv : s.storage.val = s1.storage.val + c.val := by omega
    obtain ⟨i3, hi3, i3v⟩ := add_ok replaced c (by
      have b64 : s.storage.val < 2 ^ 64 := s.storage.hBounds
      omega)
    have budget0 : s.storage.val ≤ s.config.state_budget.val := by
      have := rel.fits.1; rw [rel.storage] at this; exact this
    have fitsEq := fits_after_spec inst s added i3 (by omega) budget0
    have keptStorage : (m1.put (IpSpec.key6 p fp.val) (some acc)).storage =
        s.storage.val - i3.val + added.val := by
      rw [← keptV]; simp at i1v; omega
    by_cases bfit : s.storage.val - i3.val + added.val ≤ s.config.state_budget.val
    · -- It fits: the engine frees the completed reassemblies and keeps it.
      have keptFits : (m1.put (IpSpec.key6 p fp.val) (some acc)).Fits cfg := by
        have kf := kept_frags bytes m1 rel1.distinct (.V6 a b i) piece zero
        rw [keptV] at kf
        refine ⟨by rw [keptStorage]; exact bfit, rel1.fits.2.1, rel1.fits.2.2.1,
          rel1.fits.2.2.2.1, rel1.fits.2.2.2.2.1, ?_, rel1.fits.2.2.2.2.2.2⟩
        rw [kf]
        show _ ≤ F.val
        omega
      have rel' : Rel bytes s' (m1.put (IpSpec.key6 p fp.val) (some acc)) := by
        rcases out with rel' | ⟨-, full⟩
        · exact rel'
        · exact absurd keptFits full
      have run : reassembly6.Ip.fragment6 inst s packet at_ fp field released =
          ok (receive6.Next6.Done, s') := by
        rw [fragment6_queues bytes laws call queueable fits, eq, toKeep]
        unfold reassembly6.Ip.keep6
        simp only [countNe, ↓reduceIte]
        cases hz0 : zero <;> simp only [hz0] at hz hkeep hrepN ⊢ <;> rw [hz, bind_ok] <;>
          simp [hlen, hi1, hi2, hfreshN, hadded, hrepN, hc, hi3, fitsEq, bfit, hs1, hkeep]
      have handlesS : HandlesStep s s' := by
        obtain ⟨l, ch, f, v, e⟩ := fd
        subst e
        exact handles
      exact ⟨s', run, cfg', handlesS, _, .accept tr (by rw [← cfg']; exact rel'.fits), rel'⟩
    · -- It does not fit: the engine is left as it was.
      have run : reassembly6.Ip.fragment6 inst s packet at_ fp field released =
          ok (receive6.Next6.Done, s) := by
        rw [fragment6_queues bytes laws call queueable fits, eq, toKeep]
        unfold reassembly6.Ip.keep6
        simp only [countNe, ↓reduceIte]
        cases hz0 : zero <;> simp only [hz0] at hz hrepN ⊢ <;> rw [hz, bind_ok] <;>
          simp [hlen, hi1, hi2, hfreshN, hadded, hrepN, hc, hi3, fitsEq, bfit]
      exact stays run fun fit => bfit (by rw [← keptStorage]; exact fit.1)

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
#print axioms IpRust.zeroCharge_le_storage
#print axioms IpRust.fragment6_keep
