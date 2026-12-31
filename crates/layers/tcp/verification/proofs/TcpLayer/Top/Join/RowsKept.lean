import StorageLaws
import TcpLayer.Effect.Output.TickWaiter
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.OrphansShut

/-! # The frame of the host's rows

`RowsKept mem before after`: every place holds a row after the step exactly when it held
one before, and the row is held as it was (`SameHolder`): in the same generation, released
or not as before, with its IPv6 resolution marker unless the step ended its incarnation, its send side over
if it was over (`TcpEffect.SendShut`), CLOSED if it was, with nothing unread if it had
nothing unread, with nothing to send in LISTEN (`TcpEffect.ListenEmpty`), and with the start of its receive ring
no further up. Every step of the host is such a step but a RECEIVE, an OPEN, a RELEASE, a settlement, the marking of
a wait, the failure of a lookup and the refusal of a segment. A RECEIVE moves the start up by no more than it takes and
keeps the rest (`RowsTaken`). The last three keep all but the marker (`RunsKept`).

Its lemmas extend a frame `kept : RowsKept mem origin before` by one more write, so a step
of many writes is a chain of them. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

/-- Whoever held `old` holds `row`, whatever the two wait for. -/
structure HeldAs {B E : Type} (old row : conn.Conn B E) : Prop where
  generation : row.generation = old.generation
  orphaned : row.orphaned = old.orphaned
  /-- A send side that was over stays over. -/
  shut : TcpEffect.SendShut old → TcpEffect.SendShut row
  closed : old.incarnation.state = .Closed → row.incarnation.state = .Closed
  /-- No text comes to a CLOSED row. -/
  drained : old.incarnation.state = .Closed → old.recv_buffer.len = 0#usize → row.recv_buffer.len = 0#usize
  /-- A row in LISTEN has nothing to send. -/
  listening : TcpEffect.ListenEmpty old → TcpEffect.ListenEmpty row
  /-- Past the handshake RCV.NXT and the right edge of the receive window do not move back. -/
  forward : TcpEffect.Synchronized old.incarnation.state → row.incarnation.state = .Closed ∨
    TcpEffect.Synchronized row.incarnation.state ∧ TcpEffect.received old ≤ TcpEffect.received row
  dial : TcpEffect.DialStays (TcpEffect.dialOf row) (TcpEffect.dialOf old)

/-- `HeldAs`, `row` waits as `old` did, and its connection is that of `old`, but for one that the step opens for a pair of
`opens`. -/
structure HeldStill {B E : Type} (old row : conn.Conn B E) (opens : conn.Ends → Prop := fun _ => False) : Prop
    extends HeldAs old row where
  /-- A connection between two sockets was one between them before, and a reset that it comes to owe as it
  closes is its own. -/
  pair : TcpEffect.PairKept opens (TcpEffect.pairOf row) (TcpEffect.pairOf old)
  /-- The mark survives or is cleared when the incarnation ends. -/
  marker : row.incarnation.wait_v6 = 0#u128 ∨ row.incarnation.wait_v6 = old.incarnation.wait_v6
  active_waits : TcpEffect.Synchronized old.incarnation.state → row.incarnation.state ≠ .Closed →
    row.incarnation.wait_v6 = old.incarnation.wait_v6

/-- `HeldAs`, and the start of the receive ring stayed or the ring was cleared. -/
structure HeldFront {B E : Type} (old row : conn.Conn B E) : Prop extends HeldAs old row where
  front : row.recv_buffer.start.val ≤ old.recv_buffer.start.val

/-- The row `row` is held as `old` was, but for a connection that the step opens for a pair of `opens`. -/
structure SameHolder {B E : Type} (old row : conn.Conn B E) (opens : conn.Ends → Prop := fun _ => False) : Prop
    extends HeldStill old row opens, HeldFront old row

section

variable {B E : Type} {a b c : conn.Conn B E} {opens : conn.Ends → Prop}

/-- A row with the same holder, state and buffers, whatever it waits for. -/
theorem HeldAs.of_eq (same : (b.generation, b.orphaned, (TcpEffect.holder b).2) =
    (a.generation, a.orphaned, (TcpEffect.holder a).2)) : HeldAs a b := by
  simp only [TcpEffect.holder, Prod.mk.injEq] at same
  obtain ⟨generation, orphaned, state, fin, unread, unsent, received, -, -, numbered⟩ := same
  exact ⟨generation, orphaned, by unfold TcpEffect.SendShut; rw [state, fin]; exact id, state.trans,
    fun _ => unread.trans, fun empty now => unsent.trans (empty (state.symm.trans now)),
    fun past => .inr ⟨state ▸ past, received.ge⟩, .of_same state
       (by simpa only [TcpEffect.numbering, Prod.mk.injEq] using numbered)⟩

theorem HeldAs.refl (row : conn.Conn B E) : HeldAs row row := .of_eq rfl

theorem HeldAs.trans (first : HeldAs a b) (second : HeldAs b c) : HeldAs a c where
  generation := second.generation.trans first.generation
  orphaned := second.orphaned.trans first.orphaned
  shut := fun over => second.shut (first.shut over)
  closed := fun gone => second.closed (first.closed gone)
  drained := fun gone empty => second.drained (first.closed gone) (first.drained gone empty)
  listening := fun empty => second.listening (first.listening empty)
  forward := fun past => (first.forward past).elim (.inl ∘ second.closed) fun ⟨mid, early⟩ =>
    (second.forward mid).imp_right (.imp_right early.trans)
  dial := second.dial.trans first.dial

theorem HeldStill.refl (row : conn.Conn B E) : HeldStill row row opens := ⟨.refl row, .refl _, .inr rfl, fun _ _ => rfl⟩

theorem HeldFront.refl (row : conn.Conn B E) : HeldFront row row := ⟨.refl row, le_rfl⟩

theorem HeldFront.trans (first : HeldFront a b) (second : HeldFront b c) : HeldFront a c :=
  ⟨first.toHeldAs.trans second.toHeldAs, second.front.trans first.front⟩

theorem SameHolder.refl (row : conn.Conn B E) : SameHolder row row opens := ⟨.refl row, le_rfl⟩

theorem HeldStill.trans (first : HeldStill a b opens) (second : HeldStill b c opens) : HeldStill a c opens where
  toHeldAs := first.toHeldAs.trans second.toHeldAs
  pair := second.pair.trans first.pair second.closed
  marker := second.marker.elim Or.inl fun same => first.marker.imp (same.trans ·) (same.trans ·)
  active_waits active live :=
    have midLive : b.incarnation.state ≠ .Closed := fun gone => live (second.closed gone)
    have midActive := ((first.forward active).resolve_left midLive).1
    (second.active_waits midActive live).trans (first.active_waits active midLive)

theorem SameHolder.trans (first : SameHolder a b opens) (second : SameHolder b c opens) : SameHolder a c opens :=
  ⟨first.toHeldStill.trans second.toHeldStill, second.front.trans first.front⟩

theorem SameHolder.mono {more : conn.Ends → Prop} (same : SameHolder a b opens) (sub : ∀ ends, opens ends → more ends) :
    SameHolder a b more :=
  { same with pair := same.pair.mono sub }

theorem SameHolder.of_waiter (same : TcpEffect.Keeps b a opens) : SameHolder a b opens where
  generation := UScalar.eq_of_val_eq same.generation
  orphaned := same.orphaned
  marker := same.marker
  active_waits := same.active_waits
  shut := same.shut
  closed := same.closed
  drained := same.drained
  listening := same.listening
  forward := same.forward
  dial := same.dial
  front := same.front
  pair := same.pair

/-- A row that still waits after the step waited for the same address before it. -/
theorem HeldStill.same_wait (same : HeldStill a b opens) (waiting : b.incarnation.wait_v6 ≠ 0#u128) :
    b.incarnation.wait_v6 = a.incarnation.wait_v6 :=
  same.marker.resolve_left waiting

theorem HeldAs.id_eq (same : HeldAs a b) (i : Usize) : slotRecordId i b = slotRecordId i a := by
  unfold slotRecordId
  rw [same.generation]

end

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem SlotSome.unique {s : Tcp M Bf Rn Rw Ow} {i : Usize} {a b : conn.Conn Bf Rn}
    (first : SlotSome mem s i a) (second : SlotSome mem s i b) : a = b := by
  obtain ⟨_, _, _, one⟩ := first
  obtain ⟨_, _, _, two⟩ := second
  exact Option.some.inj (Library.ok_inj (one.symm.trans two))

/-- A place read with a row holds it: no row lies past the count. -/
theorem slotSome_of_read (laws : TcpStorageLaws mem) {s : Tcp M Bf Rn Rw Ow} {i : Usize}
    {row : conn.Conn Bf Rn}
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row)) :
    SlotSome mem s i row := by
  obtain ⟨n, count⟩ := counted
  refine ⟨n, count, ?_, read⟩
  by_contra outside
  have none_ := laws.rows.2.2.1 s.rows n i count (by omega)
  rw [read] at none_
  cases Library.ok_inj none_

/-- Every place holds a row after the step exactly when it held one before, and `R` says of each
place how the row after the step is held. -/
structure RowsRel (mem : memory.Memory M Bf Rn Rw Ow) (R : Usize → conn.Conn Bf Rn → conn.Conn Bf Rn → Prop)
    (before after : Tcp M Bf Rn Rw Ow) : Prop where
  back : ∀ i row, SlotSome mem after i row → ∃ old, SlotSome mem before i old ∧ R i old row
  forth : ∀ i old, SlotSome mem before i old → ∃ row, SlotSome mem after i row ∧ R i old row
  /-- The table has as many places as before. -/
  count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count after.rows =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows

section rel

variable {R S T : Usize → conn.Conn Bf Rn → conn.Conn Bf Rn → Prop}

theorem RowsRel.mono {before after : Tcp M Bf Rn Rw Ow} (step : RowsRel mem R before after)
    (weaker : ∀ i old row, R i old row → S i old row) : RowsRel mem S before after where
  back i row slot := (step.back i row slot).imp fun old => .imp_right (weaker i old row)
  forth i old slot := (step.forth i old slot).imp fun row => .imp_right (weaker i old row)
  count := step.count

/-- One step after another. -/
theorem RowsRel.comp {a b c : Tcp M Bf Rn Rw Ow} (first : RowsRel mem R a b) (second : RowsRel mem S b c)
    (both : ∀ i old mid row, R i old mid → S i mid row → T i old row) : RowsRel mem T a c where
  back i row slot := by
    obtain ⟨mid, midSlot, late⟩ := second.back i row slot
    obtain ⟨old, oldSlot, early⟩ := first.back i mid midSlot
    exact ⟨old, oldSlot, both i old mid row early late⟩
  forth i old slot := by
    obtain ⟨mid, midSlot, early⟩ := first.forth i old slot
    obtain ⟨row, newSlot, late⟩ := second.forth i mid midSlot
    exact ⟨row, newSlot, both i old mid row early late⟩
  count := second.count.trans first.count

/-- A step that leaves the rows. -/
theorem RowsRel.of_rows {before after : Tcp M Bf Rn Rw Ow} (all : ∀ i row, R i row row)
    (same : after.rows = before.rows) : RowsRel mem R before after := by
  have slots : ∀ i row, SlotSome mem after i row ↔ SlotSome mem before i row := fun _ _ => by
    simp only [SlotSome, same]
  exact ⟨fun i row slot => ⟨row, (slots i row).mp slot, all i row⟩,
    fun i row slot => ⟨row, (slots i row).mpr slot, all i row⟩, congrArg _ same⟩

/-- A step that keeps the count, and each place's row as it was or as `R` says. -/
theorem RowsRel.of_reads {before after : Tcp M Bf Rn Rw Ow} (all : ∀ i row, R i row row)
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count after.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows)
    (reads : ∀ i, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows i =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows i ∨
      ∃ old row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows i = ok (some old) ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows i = ok (some row) ∧
        R i old row) : RowsRel mem R before after where
  back i row slot := by
    obtain ⟨n, counted, inside, read⟩ := slot
    rcases reads i with same | ⟨old, next, prior, late, holder⟩
    · exact ⟨row, ⟨n, count.symm.trans counted, inside, same.symm.trans read⟩, all i row⟩
    · obtain rfl := Option.some.inj (Library.ok_inj (late.symm.trans read))
      exact ⟨old, ⟨n, count.symm.trans counted, inside, prior⟩, holder⟩
  forth i old slot := by
    obtain ⟨n, counted, inside, read⟩ := slot
    rcases reads i with same | ⟨prior, next, early, late, holder⟩
    · exact ⟨old, ⟨n, count.trans counted, inside, same.trans read⟩, all i old⟩
    · obtain rfl := Option.some.inj (Library.ok_inj (early.symm.trans read))
      exact ⟨next, ⟨n, count.trans counted, inside, late⟩, holder⟩
  count := count

end rel

/-- Every row is held as it was, but for connections that the step opens for pairs of `opens`. -/
abbrev RowsKept (mem : memory.Memory M Bf Rn Rw Ow) (before after : Tcp M Bf Rn Rw Ow)
    (opens : conn.Ends → Prop := fun _ => False) : Prop :=
  RowsRel mem (fun _ old row => SameHolder old row opens) before after

/-- `RowsKept` of a step that may take octets: the start of the receive ring at the place `i` moves up by no more
than `taken i`. -/
abbrev RowsTaken (mem : memory.Memory M Bf Rn Rw Ow) (taken : Usize → Nat) :
    Tcp M Bf Rn Rw Ow → Tcp M Bf Rn Rw Ow → Prop :=
  RowsRel mem fun i old row => HeldStill old row ∧ row.recv_buffer.start.val ≤ old.recv_buffer.start.val + taken i

/-- Whoever held each row holds it, whatever it waits for, and no start of a receive ring moved up. -/
abbrev RunsKept (mem : memory.Memory M Bf Rn Rw Ow) : Tcp M Bf Rn Rw Ow → Tcp M Bf Rn Rw Ow → Prop :=
  RowsRel mem fun _ => HeldFront

theorem RowsKept.taken {before after : Tcp M Bf Rn Rw Ow} (kept : RowsKept mem before after) {taken : Usize → Nat} :
    RowsTaken mem taken before after :=
  kept.mono fun _ _ _ same => ⟨same.toHeldStill, same.front.trans (Nat.le_add_right _ _)⟩

theorem RowsKept.then_taken {a b c : Tcp M Bf Rn Rw Ow} {taken : Usize → Nat} (first : RowsKept mem a b)
    (second : RowsTaken mem taken b c) : RowsTaken mem taken a c :=
  first.comp second fun _ _ _ _ early late =>
    ⟨early.toHeldStill.trans late.1, late.2.trans (Nat.add_le_add_right early.front _)⟩

theorem RowsKept.fronts {opens : conn.Ends → Prop} {before after : Tcp M Bf Rn Rw Ow}
    (kept : RowsKept mem before after opens) : RunsKept mem before after :=
  kept.mono fun _ _ _ => SameHolder.toHeldFront

theorem RunsKept.trans {a b c : Tcp M Bf Rn Rw Ow} (first : RunsKept mem a b)
    (second : RunsKept mem b c) : RunsKept mem a c :=
  first.comp second fun _ _ _ _ => .trans

theorem RowsKept.refl {opens : conn.Ends → Prop} (s : Tcp M Bf Rn Rw Ow) : RowsKept mem s s opens :=
  ⟨fun _ row slot => ⟨row, slot, .refl row⟩, fun _ row slot => ⟨row, slot, .refl row⟩, rfl⟩

theorem RowsKept.trans {opens : conn.Ends → Prop} {a b c : Tcp M Bf Rn Rw Ow} (first : RowsKept mem a b opens)
    (second : RowsKept mem b c opens) : RowsKept mem a c opens :=
  first.comp second fun _ _ _ _ => .trans

theorem RowsKept.of_rows {before after : Tcp M Bf Rn Rw Ow} (same : after.rows = before.rows) :
    RowsKept mem before after :=
  RowsRel.of_rows (fun _ => .refl) same

theorem RowsKept.of_reads {before after : Tcp M Bf Rn Rw Ow}
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count after.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows)
    (reads : ∀ i, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows i =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows i ∨
      ∃ old row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows i = ok (some old) ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows i = ok (some row) ∧
        SameHolder old row) : RowsKept mem before after :=
  RowsRel.of_reads (fun _ => .refl) count reads

/-- `row_mut`'s write-back of nothing where it read nothing. -/
theorem RowsKept.of_vacant (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {back : Option (conn.Conn Bf Rn) → Rw}
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ =
      ok (none, back))
    (written : after.rows = back none) : RowsKept mem before after :=
  .of_rows (written.trans (laws.rows.2.2.2 _ _ _ select))

/-- The slots after `row_mut`'s write-back of a row where it read one. -/
theorem slot_write (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {old row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ =
      ok (some old, back))
    (written : after.rows = back (some row)) :
    (∀ i found, i ≠ at_ → (SlotSome mem after i found ↔ SlotSome mem before i found)) ∧
      (∀ found, SlotSome mem after at_ found → found = row ∧ SlotSome mem before at_ old) ∧
      ∀ found, SlotSome mem before at_ found → found = old ∧ SlotSome mem after at_ row := by
  obtain ⟨sameCount, readBack⟩ := laws.rows.2.1 before.rows at_ old back select row
  obtain ⟨entry, _, seen, readMut⟩ := laws.rows.1 before.rows at_
  obtain rfl : entry = some old := congrArg Prod.fst (Library.ok_inj (readMut.symm.trans select))
  refine ⟨fun i found other => ?_, fun found slot => ?_, fun found slot => ?_⟩
  · simp only [SlotSome, written, sameCount, readBack, other, ↓reduceIte]
  · obtain ⟨count, counted, inside, read⟩ := slot
    rw [written, readBack, ite_eq_left rfl] at read
    exact ⟨(Option.some.inj (Library.ok_inj read)).symm,
      count, sameCount.symm.trans (written ▸ counted), inside, seen⟩
  · obtain ⟨count, counted, inside, read⟩ := slot
    refine ⟨Option.some.inj (Library.ok_inj (read.symm.trans seen)), count, ?_, inside, ?_⟩
    · rw [written]; exact sameCount.trans counted
    · rw [written, readBack, ite_eq_left rfl]

/-- `row_mut`'s write-back of a row where it read one. -/
theorem RowsRel.of_write {R : Usize → conn.Conn Bf Rn → conn.Conn Bf Rn → Prop} (laws : TcpStorageLaws mem)
    {before after : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {old row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ =
      ok (some old, back))
    (written : after.rows = back (some row)) (others : ∀ i row, R i row row) (one : R at_ old row) :
    RowsRel mem R before after := by
  obtain ⟨elsewhere, fromAt, toAt⟩ := slot_write laws select written
  refine ⟨fun i found slot => ?_, fun i found slot => ?_, written ▸ (laws.rows.2.1 _ _ _ _ select row).1⟩
  · by_cases chosen : i = at_
    · subst chosen
      obtain ⟨rfl, prior⟩ := fromAt found slot
      exact ⟨old, prior, one⟩
    · exact ⟨found, (elsewhere i found chosen).mp slot, others i found⟩
  · by_cases chosen : i = at_
    · subst chosen
      obtain ⟨rfl, next⟩ := toAt found slot
      exact ⟨row, next, one⟩
    · exact ⟨found, (elsewhere i found chosen).mpr slot, others i found⟩

/-- `row_mut`'s write-back of the row it read after `count` octets were taken from it. -/
theorem RowsTaken.of_write (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {old row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw} {count : Nat}
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ =
      ok (some old, back))
    (written : after.rows = back (some row))
    (one : HeldStill old row ∧ row.recv_buffer.start.val ≤ old.recv_buffer.start.val + count) :
    RowsTaken mem (fun i => if i = at_ then count else 0) before after :=
  RowsRel.of_write laws select written (fun _ row => ⟨.refl row, Nat.le_add_right _ _⟩) (by simpa using one)

/-- `row_mut`'s write-back of a row held as the row it read. -/
theorem RowsKept.of_write (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {old row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ =
      ok (some old, back))
    (written : after.rows = back (some row)) (same : SameHolder old row) :
    RowsKept mem before after :=
  RowsRel.of_write laws select written (fun _ => .refl) same

/-- `row_mut`'s write-back of what it read. -/
theorem RowsKept.of_same_back (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {o : Option (conn.Conn Bf Rn)} {back : Option (conn.Conn Bf Rn) → Rw}
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ =
      ok (o, back))
    (written : after.rows = back o) : RowsKept mem before after := by
  cases o with
  | none => exact .of_vacant laws select written
  | some old => exact .of_write laws select written (.refl old)

/-! ## A step that changes one row -/

/-- Every place but `at_` holds a row after the step exactly when it held one before, held
as it was. -/
structure RowsKeptBut (mem : memory.Memory M Bf Rn Rw Ow) (at_ : Usize)
    (before after : Tcp M Bf Rn Rw Ow) : Prop where
  back : ∀ i row, i ≠ at_ → SlotSome mem after i row → ∃ old, SlotSome mem before i old ∧ SameHolder old row
  forth : ∀ i old, i ≠ at_ → SlotSome mem before i old → ∃ row, SlotSome mem after i row ∧ SameHolder old row
  /-- The table has as many places as before. -/
  count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count after.rows =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count before.rows

theorem RowsKept.but {before after : Tcp M Bf Rn Rw Ow} (kept : RowsKept mem before after) (at_ : Usize) :
    RowsKeptBut mem at_ before after :=
  ⟨fun i row _ => kept.back i row, fun i row _ => kept.forth i row, kept.count⟩

theorem RowsKeptBut.trans {at_ : Usize} {a b c : Tcp M Bf Rn Rw Ow} (first : RowsKeptBut mem at_ a b)
    (second : RowsKeptBut mem at_ b c) : RowsKeptBut mem at_ a c where
  back i row other slot := by
    obtain ⟨mid, midSlot, late⟩ := second.back i row other slot
    obtain ⟨old, oldSlot, early⟩ := first.back i mid other midSlot
    exact ⟨old, oldSlot, early.trans late⟩
  forth i old other slot := by
    obtain ⟨mid, midSlot, early⟩ := first.forth i old other slot
    obtain ⟨row, newSlot, late⟩ := second.forth i mid other midSlot
    exact ⟨row, newSlot, early.trans late⟩
  count := second.count.trans first.count

/-- `row_mut`'s write-back of any row where it read one. -/
theorem RowsKeptBut.of_write (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {old row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ =
      ok (some old, back))
    (written : after.rows = back (some row)) : RowsKeptBut mem at_ before after := by
  obtain ⟨others, _⟩ := slot_write laws select written
  exact ⟨fun i found other slot => ⟨found, (others i found other).mp slot, .refl found⟩,
    fun i found other slot => ⟨found, (others i found other).mpr slot, .refl found⟩,
    written ▸ (laws.rows.2.1 _ _ _ _ select row).1⟩

section chain

variable {origin before after : Tcp M Bf Rn Rw Ow}

theorem RowsKept.of_same_rows (kept : RowsKept mem origin before) (same : after.rows = before.rows) :
    RowsKept mem origin after :=
  kept.trans (.of_rows same)

/-- One more row write, of a row held as the row read. -/
theorem RowsKept.of_row_write (laws : TcpStorageLaws mem)
    {at_ : Usize} {old row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (kept : RowsKept mem origin before)
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ =
      ok (some old, back))
    (written : after.rows = back (some row)) (same : SameHolder old row) :
    RowsKept mem origin after :=
  kept.trans (.of_write laws select written same)

end chain

#print axioms RowsKept.of_write

end TcpLayerTopJoin
