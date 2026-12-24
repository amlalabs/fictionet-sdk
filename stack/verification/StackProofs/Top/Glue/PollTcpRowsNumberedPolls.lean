import StackProofs.Effect.Sockets.TcpGiveUp
import StackProofs.Top.Glue.PollTcpNamedNumbered

/-! # The rows of the entries keep their generations through a poll

The phases of a poll number no row. The sweep that ends it settles the rows of leaving entries alone, and
leaves generation 0 in the row of an entry it frees. A removed or released socket's entry is left and settled
the same way. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open TcpLayerTopInv (SlotSome TcpStorageLaws)
open TcpLayerTopJoin (HoldersKept RowsNumberedBut settle_numbered)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {one two three : sockets.tcp.TcpSockets TM TE B G C O}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- An entry in use after the step was in use before it, and its row has the generation it had and is released
if it was. -/
def TcpNamedRowsKept (tcp : sockets.TcpMemory TM TE B G C O) (one two : TcpSocks) : Prop :=
  ∀ es', tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref two.entries = ok es' →
    ∃ es, tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref one.entries = ok es ∧
      ∀ (i : Usize) e', es'[i]? = some e' → e'.state = .Named → (∃ e, es[i]? = some e ∧ e.state = .Named) ∧
        ∀ row, SlotSome tcp.fictionet_layer_tcpmemoryMemoryInst two.host i row →
          ∃ old, SlotSome tcp.fictionet_layer_tcpmemoryMemoryInst one.host i old ∧
            row.generation = old.generation ∧ row.orphaned = old.orphaned

theorem TcpNamedRowsKept.trans (first : TcpNamedRowsKept tcp one two) (second : TcpNamedRowsKept tcp two three) :
    TcpNamedRowsKept tcp one three := by
  intro es' read'
  obtain ⟨mid, readMid, back⟩ := second es' read'
  obtain ⟨es, read, start⟩ := first mid readMid
  refine ⟨es, read, fun i e' here' inUse => ?_⟩
  obtain ⟨⟨e, here, was⟩, late⟩ := back i e' here' inUse
  obtain ⟨before, early⟩ := start i e here was
  refine ⟨before, fun row slot => ?_⟩
  obtain ⟨old, held, same⟩ := late row slot
  obtain ⟨older, there, equal⟩ := early old held
  exact ⟨older, there, same.1.trans equal.1, same.2.trans equal.2⟩

/-- A step that keeps the entries and numbers no row. -/
theorem TcpNamedRowsKept.of_entries (numbers : RowsNumberedBut Mem (fun _ => False) one.host two.host)
    (entries : two.entries = one.entries) : TcpNamedRowsKept tcp one two :=
  fun es read => ⟨es, entries ▸ read, fun i e here inUse => ⟨⟨e, here, inUse⟩, fun row slot => numbers i row slot id⟩⟩

theorem TcpNamedRowsKept.same (host : two.host = one.host) (entries : two.entries = one.entries) :
    TcpNamedRowsKept tcp one two :=
  .of_entries (by rw [host]; exact (HoldersKept.refl _).heldBut.numbered) entries

/-- The two halves of a step: what became of the rows, and what the entries keep. -/
theorem TcpNamedNumbered.rows_kept (named : TcpNamedNumbered tcp one) (rows : TcpNamedRowsKept tcp one two)
    (entries : TcpOpenedKept tcp (fun _ => False) one two) : TcpNamedNumbered tcp two := by
  intro es' read' i e' row here' inUse slot
  obtain ⟨es, read, back⟩ := entries es' read'
  obtain ⟨e, here, was, same⟩ := back i e' id here' inUse
  obtain ⟨_, _, held⟩ := rows es' read'
  obtain ⟨old, prior, number⟩ := (held i e' here' inUse).2 row slot
  rw [same]
  exact (named es read i e old here was prior).kept number

section

variable (tcpEntries : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
    tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
include tcpEntries

theorem TcpNamedRowsKept.of_meta (numbers : HoldersKept Mem one.host two.host) (entries : TcpEntriesMetaEq tcp one two) :
    TcpNamedRowsKept tcp one two := by
  intro es' read'
  obtain ⟨es, _, read, _⟩ := tcpEntries one.entries
  obtain ⟨es'', read'', length, same⟩ := entries es read
  obtain rfl := Library.ok_inj (read''.symm.trans read')
  refine ⟨es, read, fun i e' here' inUse => ⟨?_, fun row slot => numbers.heldBut.numbered i row slot id⟩⟩
  have lt : i.val < es.val.length := by
    have : i.val < es''.val.length := (List.getElem?_eq_some_iff.mp here').1
    have : es''.val.length = es.val.length := length
    omega
  have here : es[i]? = some (es.val[i.val]'lt) := by
    rw [slice_getElem?_eq_val]; exact List.getElem?_eq_getElem lt
  exact ⟨_, here, (same i _ e' here here').1.symm.trans inUse⟩

variable (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst)
include laws

theorem TcpNamedRowsKept.pull_reports {now : U64} {pulled : Bool}
    (run : sockets.tcp.TcpSockets.pull_reports tcp one now = ok (pulled, two)) : TcpNamedRowsKept tcp one two :=
  .of_meta tcpEntries (tcp_pull_reports_numbered laws run) (tcpSockets_pull_reports_metaEq tcpEntries run).2.2

omit laws in
/-- One entry written that is not in use after it. The step numbers no row but that entry's. -/
private theorem TcpNamedRowsKept.write {at_ : Usize} {but : Usize → Prop} {es : Slice sockets.TcpEntry}
    {back : Slice sockets.TcpEntry → TE} {f : sockets.TcpEntry → sockets.TcpEntry}
    (numbers : RowsNumberedBut Mem but one.host two.host) (only : ∀ i, but i → i = at_)
    (lent : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut one.entries = ok (es, back))
    (wrote : two.entries = back (es.set_opt at_ (es[at_]?.map f))) (left : ∀ old, (f old).state ≠ .Named) :
    TcpNamedRowsKept tcp one two := by
  intro es' read'
  obtain ⟨esRef, back0, read, lent0, view⟩ := tcpEntries one.entries
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (lent0.symm.trans lent))
  have again := view (esRef.set_opt at_ (esRef[at_]?.map f)) (by simp [Slice.length])
  rw [← wrote] at again
  obtain rfl := Library.ok_inj (again.symm.trans read')
  refine ⟨esRef, read, fun i e' here' inUse => ?_⟩
  have found : esRef[i]? = some e' ∧ i ≠ at_ := by
    cases there : esRef[at_]? with
    | none =>
      rw [there, Option.map_none, slice_set_opt_none_getElem?] at here'
      exact ⟨here', fun eq => by rw [eq, there] at here'; cases here'⟩
    | some old =>
      rw [there, Option.map_some] at here'
      by_cases eq : i = at_
      · subst eq
        rw [slice_set_opt_some_getElem?_self esRef i _ (List.getElem?_eq_some_iff.mp there).1] at here'
        cases Option.some.inj here'
        exact (left old inUse).elim
      · rw [slice_set_opt_some_getElem?_ne esRef at_ i _ (Ne.symm eq)] at here'
        exact ⟨here', eq⟩
  exact ⟨⟨e', found.1, inUse⟩, fun row slot => numbers i row slot fun asked => found.2 (only i asked)⟩

/-- An entry made free after its row was let go. -/
private theorem TcpNamedRowsKept.settled {at_ : Usize} {host} {es : Slice sockets.TcpEntry}
    {back : Slice sockets.TcpEntry → TE}
    (settle : fictionet_layer_tcp.Tcp.settle tcp.fictionet_layer_tcpmemoryMemoryInst one.host at_ = ok (true, host))
    (lent : tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst.as_mut one.entries = ok (es, back))
    (hosts : two.host = host)
    (wrote : two.entries = back (es.set_opt at_ (es[at_]?.map fun e => { e with state := .Free }))) :
    TcpNamedRowsKept tcp one two :=
  .write tcpEntries (hosts ▸ (settle_numbered laws settle).1) (fun _ asked => asked.2) lent wrote nofun

omit tcpEntries in
private theorem TcpNamedRowsKept.unsettled {at_ : Usize} {host}
    (settle : fictionet_layer_tcp.Tcp.settle tcp.fictionet_layer_tcpmemoryMemoryInst one.host at_ = ok (false, host)) :
    TcpNamedRowsKept tcp one { one with host } :=
  .of_entries (fun i row slot _ => (settle_numbered laws settle).1 i row slot nofun) rfl

omit laws in
/-- An entry left after a host call that changes who holds no row but that entry's. -/
theorem TcpNamedRowsKept.leave {slot : Usize} (entries : two.entries = one.entries)
    (numbers : RowsNumberedBut Mem (· = slot) one.host two.host)
    (run : sockets.tcp.TcpSockets.leave tcp two slot = ok three) : TcpNamedRowsKept tcp one three := by
  obtain ⟨_, _, lent, rfl⟩ := StackEffect.tcpSockets_leave_iff.mp run
  exact .write tcpEntries numbers (fun _ here => here) (entries ▸ lent) rfl nofun

theorem TcpNamedRowsKept.free_if_settled {slot : Usize}
    (run : sockets.tcp.TcpSockets.free_if_settled tcp one slot = ok two) : TcpNamedRowsKept tcp one two := by
  obtain ⟨_, _, _, _, pull, settle, last⟩ := StackEffect.tcpSockets_free_if_settled_iff.mp run
  have pulled := TcpNamedRowsKept.pull_reports tcpEntries laws pull
  rcases last with ⟨rfl, rfl⟩ | ⟨rfl, _, _, lent, rfl⟩
  · exact pulled.trans (.unsettled laws settle)
  · exact pulled.trans (.settled tcpEntries laws settle lent rfl rfl)

private theorem TcpNamedRowsKept.walk {rows i : Usize} (walk : StackEffect.Swept tcp rows i one two) :
    TcpNamedRowsKept tcp one two := by
  induction walk with
  | over => exact .same rfl rfl
  | stays _ _ _ _ ih => exact ih
  | owes _ _ _ settle _ ih => exact (TcpNamedRowsKept.unsettled laws settle).trans ih
  | frees _ _ _ settle lent _ ih => exact (TcpNamedRowsKept.settled tcpEntries laws settle lent rfl rfl).trans ih

private theorem TcpNamedRowsKept.settle_pending {reported : Bool}
    (run : sockets.tcp.TcpSockets.settle_pending tcp one = ok (reported, two)) : TcpNamedRowsKept tcp one two := by
  obtain ⟨mid, _, sweep, _, last⟩ := StackEffect.tcpSockets_settle_pending_iff.mp run
  obtain ⟨pulled, _, pull, _, walk⟩ := StackEffect.tcpSockets_sweep_leaving_iff.mp sweep
  have kept := (TcpNamedRowsKept.pull_reports tcpEntries laws pull).trans (TcpNamedRowsKept.walk tcpEntries laws walk)
  rcases last with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact kept.trans (.same rfl rfl)

/-- What a poll does to the rows of the entries in use. -/
theorem TcpTablePolled.named_rows {after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {reads : U64} (moved : TcpTablePolled tcp udp reads one after) : TcpNamedRowsKept tcp one after.tcp := by
  have phases {two} (kept : TcpSocketsPolled tcp reads one two) : TcpNamedRowsKept tcp one two :=
    .of_meta tcpEntries (kept.numbers laws) kept.entries
  cases moved with
  | polled kept => exact phases kept
  | swept kept sweep =>
    refine (phases kept).trans ?_
    rcases finish_egress_poll_tcp sweep with ⟨host, entries⟩ | ⟨from_, host, entries, _, settle⟩
    · exact .same host entries
    · exact (TcpNamedRowsKept.same host entries).trans (TcpNamedRowsKept.settle_pending tcpEntries laws settle)

/-- A poll keeps the rows of the entries. -/
theorem TcpTablePolled.rows_numbered {after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {reads : U64} (moved : TcpTablePolled tcp udp reads one after) (numbered : TcpRowsNumbered tcp one)
    (entries : TcpOpenedKept tcp (fun _ => False) one after.tcp) : TcpRowsNumbered tcp after.tcp :=
  ⟨moved.free_unnamed laws tcpEntries numbered.free, numbered.named.rows_kept (moved.named_rows tcpEntries laws) entries,
    moved.seated tcpEntries laws numbered.seated⟩

end

end StackGlue.Poll
