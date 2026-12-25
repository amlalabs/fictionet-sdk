import RfcFormTcpSettled
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Top.Join.NamesCounted
import TcpLayer.Top.Join.RowNamed
import TcpLayer.Top.Join.RowsKept

/-! # Each name the host gave is held by its row, or was given up

`NamesOk` is what the host's state adds to the rule on a refused RECEIVE
(`HostReceiveRefusedOk`): the rule on the log so far; for each name that it was given up
in the log, that its row settled or left the host, or that its row holds it still; and for
each row with a generation that an OPEN in the log gave it; that an OPEN gave each name
in the log, unless its record was given up (`Opened`), and numbered it at most by the count
of the names given (`Counted`); that a row its application released takes no SEND
(`released`); and what the log says of the name each row holds (`rows`).
A step that keeps the rows (`RowsKept`), names no connection, gives none up and refuses no
RECEIVE keeps it (`NamesOk.of_holders`); the calls that do one of these have their own lemmas. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- A row of the host holds the name `nm` for its application. -/
def RowHolds (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (nm : Nat) : Prop :=
  ∃ i row, SlotSome mem s i row ∧ slotRecordId i row = nm ∧ row.orphaned = false

/-- The rule on a refused RECEIVE on the log `l`, and what became of each name. -/
structure NamesOk (mem : memory.Memory M Bf Rn Rw Ow) (settled : Nat → Nat → Prop)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) : Prop where
  refused : HostReceiveRefusedOk l settled
  names : ∀ nm, NameGone l nm ∨ settled l.length nm ∨ RowHolds mem s nm
  numbered : ∀ i row, SlotSome mem s i row → row.generation ≠ 0#u64 → NameGiven l (slotRecordId i row)
  opened : Opened l
  counted : Counted l
  /-- A released row is CLOSED or its FIN is queued or sent: RELEASE closes the send side, and
  only an OPEN, which takes a row nobody released, opens it again. -/
  released : ∀ i row, SlotSome mem s i row → row.orphaned = true → TcpEffect.SendShut row
  rows : ∀ i row, SlotSome mem s i row → RowNamed l i row

/-- A row with a generation has its name in the log. -/
theorem NamesOk.named {settled : Nat → Nat → Prop} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    (ok : NamesOk mem settled s l) {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row)
    (given : row.generation ≠ 0#u64) : slotRecordId i row ∈ HostForm.names (toHostLog l) :=
  mem_names_of_nameGiven (ok.numbered i row slot given)

/-- Whoever held each row holds it, whatever it waits for. -/
abbrev HoldersKept (mem : memory.Memory M Bf Rn Rw Ow) : Tcp M Bf Rn Rw Ow → Tcp M Bf Rn Rw Ow → Prop :=
  RowsRel mem fun _ => HeldAs

theorem RowsKept.holders {before after : Tcp M Bf Rn Rw Ow} (kept : RowsKept mem before after) :
    HoldersKept mem before after :=
  kept.mono fun _ _ _ same => same.toHeldAs

theorem RowsTaken.holders {before after : Tcp M Bf Rn Rw Ow} {taken : Usize → Nat}
    (kept : RowsTaken mem taken before after) : HoldersKept mem before after :=
  kept.mono fun _ _ _ same => same.1.toHeldAs

theorem RunsKept.holders {before after : Tcp M Bf Rn Rw Ow} (kept : RunsKept mem before after) :
    HoldersKept mem before after :=
  kept.mono fun _ _ _ => HeldFront.toHeldAs

theorem HoldersKept.trans {a b c : Tcp M Bf Rn Rw Ow} (first : HoldersKept mem a b)
    (second : HoldersKept mem b c) : HoldersKept mem a c :=
  first.comp second fun _ _ _ _ => .trans

theorem RowHolds.of_kept {before after : Tcp M Bf Rn Rw Ow} {nm : Nat}
    (held : RowHolds mem before nm) (kept : HoldersKept mem before after) : RowHolds mem after nm := by
  obtain ⟨i, row, slot, named, owned⟩ := held
  obtain ⟨next, late, generation, orphaned, _⟩ := kept.forth i row slot
  refine ⟨i, next, late, ?_, orphaned.trans owned⟩
  rw [← named]; unfold slotRecordId; rw [generation]

variable {settled : Nat → Nat → Prop}

/-- The host before its first call: it gave no name, and no row has a generation. -/
theorem NamesOk.start {s : Tcp M Bf Rn Rw Ow}
    (clear : ∀ i row, SlotSome mem s i row → row.generation = 0#u64 ∧ row.orphaned = false) :
    NamesOk mem settled s [] :=
  ⟨hostReceiveRefusedOk_nil, fun _ => .inl fun given => (not_nameGiven_nil given).elim,
    fun i row slot given => (given (clear i row slot).1).elim, .nil, .nil,
    fun i row slot gone => (nomatch gone.symm.trans (clear i row slot).2),
    fun i row slot => .of_fresh (clear i row slot).1 (clear i row slot).2 fun ⟨_, none_, _⟩ => nomatch none_⟩

/-- A step that gives no name, gives none up and refuses no RECEIVE by itself, with each name held before
held after or given up. -/
theorem NamesOk.step {before after : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)}
    (ok : NamesOk mem settled before l) (lasting : Lasting settled)
    (quiet : ∀ e ∈ es, e.receiveQuiet = true) (unnamed : ∀ nm, ¬ NameGiven es nm)
    (none_ : ∀ nm, nm ≠ 0 → NoneGiveUp es nm) (unreleased : ∀ nm, ¬ NameReleased es nm)
    (held : ∀ nm, RowHolds mem before nm → NameGone (l ++ es) nm ∨ RowHolds mem after nm)
    (back : ∀ i row, SlotSome mem after i row → ∃ old, SlotSome mem before i old ∧
      row.generation = old.generation ∧ row.orphaned = old.orphaned ∧
      (old.incarnation.state = .Closed → row.incarnation.state = .Closed) ∧
      (old.incarnation.state = .Closed → old.recv_buffer.len = 0#usize → row.recv_buffer.len = 0#usize))
    (released : ∀ i row, SlotSome mem after i row → row.orphaned = true → TcpEffect.SendShut row)
    (opened : Opened (l ++ es)) : NamesOk mem settled after (l ++ es) where
  opened
  counted := ok.counted.step opened (fun nm numbered _ => none_ nm fun zero => numbered (by simp [zero]))
    fun nm given => (unnamed nm given).elim
  released
  rows i row slot := by
    obtain ⟨old, prior, same, owned, closed, drained⟩ := back i row slot
    exact (ok.rows i old prior).of_same same owned closed drained (fun later _ => unnamed later)
      (unreleased _) fun given _ => none_ _ given
  refused := hostReceiveRefusedOk_append ok.refused quiet
  names nm := by
    rcases ok.names nm with gone | gone | holds
    · exact .inl (nameGone_append gone (unnamed nm))
    · exact .inr (.inl (lasting _ _ _ (by simp) gone))
    · exact (held nm holds).imp id .inr
  numbered i row slot given := by
    obtain ⟨old, prior, same, -⟩ := back i row slot
    have id_eq : slotRecordId i row = slotRecordId i old := by unfold slotRecordId; rw [same]
    rw [id_eq]
    exact nameGiven_append.mpr (.inl (ok.numbered i old prior (same ▸ given)))

/-- The frame: a step that keeps the rows, gives no name and refuses no RECEIVE. -/
theorem NamesOk.of_holders {before after : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)}
    (ok : NamesOk mem settled before l) (lasting : Lasting settled)
    (quiet : ∀ e ∈ es, e.receiveQuiet = true) (unnamed : ∀ nm, ¬ NameGiven es nm)
    (none_ : ∀ nm, nm ≠ 0 → NoneGiveUp es nm) (unreleased : ∀ nm, ¬ NameReleased es nm)
    (kept : HoldersKept mem before after) (opened : Opened (l ++ es)) :
    NamesOk mem settled after (l ++ es) :=
  ok.step lasting quiet unnamed none_ unreleased (fun _ holds => .inr (holds.of_kept kept))
    (fun i row slot => (kept.back i row slot).imp fun _ found =>
      ⟨found.1, found.2.generation, found.2.orphaned, found.2.closed, found.2.drained⟩)
    (fun i row slot gone => by
      obtain ⟨old, prior, _, owned, over, _⟩ := kept.back i row slot
      exact over (ok.released i old prior (owned.symm.trans gone))) opened

/-- What stays given up when other settled names are read. -/
theorem NamesOk.mono {settled' : Nat → Nat → Prop} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    (ok : NamesOk mem settled s l) (more : ∀ i nm, settled i nm → settled' i nm) :
    NamesOk mem settled' s l where
  refused i t nm why found := (ok.refused i t nm why found).imp id (.imp (more i nm) id)
  names nm := (ok.names nm).imp id (.imp (more _ nm) id)
  numbered := ok.numbered
  opened := ok.opened
  counted := ok.counted
  released := ok.released
  rows := ok.rows

theorem slotRecordId_row {Bf Rn : Type} (i : Usize) (row : conn.Conn Bf Rn) :
    nameRow (slotRecordId i row) = i.val := by
  have small : row.generation.val < 2 ^ 64 := row.generation.hBounds
  unfold nameRow slotRecordId tcpNameId
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt small, Nat.zero_add]

theorem tcpNameId_row (given : fictionet_interface_streams.tcp.TcpName) :
    nameRow (tcpNameId given) = given.row.val := by
  have small : given.generation.val < 2 ^ 64 := given.generation.hBounds
  unfold nameRow tcpNameId
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 64), Nat.div_eq_of_lt small, Nat.zero_add]

/-- A RECEIVE is the host's to refuse on a name that no row holds, or that no OPEN gave. -/
theorem NamesOk.refuse {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {nm : Nat}
    (ok : NamesOk mem settled s l) (free : RowHolds mem s nm → nm ∉ HostForm.names (toHostLog l)) :
    settled l.length nm ∨ NameGivenUp l nm := by
  rcases ok.names nm with gone | gone | holds
  · exact .inr (gone.givenUp ok.opened)
  · exact .inl gone
  · exact .inr fun named => (free holds named).elim

/-! ## Over the answers the host gives -/

section answers

variable {xs : List LayerEv} {es : List (CallsEv Msg)}

private theorem told_of_up {us : List Up}
    {ts : List (Told Ab HostA Nr)} (read : List.Forall₂ tcpReading.up ts us) {u : Up}
    (member : u ∈ us) : ∃ t ∈ ts, tcpReading.up t u := by
  induction read with
  | nil => cases member
  | cons head _ ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨_, List.mem_cons_self .., head⟩
    · obtain ⟨t, inside, reads⟩ := ih tail
      exact ⟨t, List.mem_cons_of_mem _ inside, reads⟩

/-- A name given is one the host answered with. -/
theorem answered_of_nameGiven {nm : Nat}
    (read : List.Forall₂ tcpReading.up (ups xs) (es.flatMap CallsEv.up)) (given : NameGiven es nm) :
    ∃ given out, Told.answer (.Named given, out) ∈ ups xs ∧ nm = tcpNameId given := by
  obtain ⟨told, member, reads⟩ := told_of_up read (named_of_nameGiven given)
  cases told with
  | record r =>
    cases r with
    | Report _ => cases reads
    | Refused _ => obtain ⟨_, _, _, same⟩ := reads; cases same
    | Readable _ => cases reads
  | never _ => cases reads
  | answer a =>
    obtain ⟨answer, out⟩ := a
    cases answer with
    | Named given =>
      injection reads with same
      exact ⟨given, out, member, same⟩
    | Taken | Received _ | Status _ => obtain ⟨_, same⟩ := reads; cases same
    | Refused _ =>
      rcases reads with ⟨_, _, same⟩ | ⟨_, _, _, same⟩ <;> cases same

end answers

#print axioms NamesOk.step

end TcpLayerTopJoin
