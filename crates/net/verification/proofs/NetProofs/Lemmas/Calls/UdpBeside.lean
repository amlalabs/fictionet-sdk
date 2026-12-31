import NetProofs.Lemmas.Calls.UdpRow
import StackProofs.Top.Glue.PollPublicUdpBindTable
import StackProofs.Top.Glue.PollPublicUdpLifecycleConstruction
import UdpLayer.Top.CheckSourcesSent

/-! # The other UDP sockets in an open

An open takes one row. A socket on another row, and one that is closed with datagrams that wait to be sent, stay
(`UdpSocketStays`): only the sources of their datagrams are looked up again. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect StackGlue StackGlue.Poll UdpLayerTop

set_option autoImplicit false

namespace NetCalls

variable {p : PublicProfile}

/-- The UDP table of a reached state is well formed. -/
theorem udp_table_of {state : p.State} {m : PublicModel p} (reached : PublicReached p state m) :
    UdpSocketOccupiedTable p.udp state.sockets.udp m.udpRows := reached.udp.carrier.table

/-- A handle names the row at `i`, or its socket is closed and has a datagram to send. -/
def UdpSocketAt (table : p.UdpTable) (i : Usize) : Prop :=
  ∃ entries e old, p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref table.entries = ok entries ∧
    entries[i]? = some e ∧ (udpRowsOf p.udp).row table.udp.rows i = ok (some old) ∧
    (e.state = .Named ∨ e.state = .Leaving ∧ old.tx.len ≠ 0#usize)

/-- The row at `i` has its entry and its socket, whose sources were checked again. -/
structure UdpSocketStays (before after : p.UdpTable) (i : Usize) : Prop where
  entry : ∀ {entries e}, p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok entries →
    entries[i]? = some e → ∃ entries', p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.entries = ok entries' ∧
      entries'[i]? = some e
  row : ∀ {old}, (udpRowsOf p.udp).row before.udp.rows i = ok (some old) →
    ∃ new, (udpRowsOf p.udp).row after.udp.rows i = ok (some new) ∧ SourcesChecked (udpMemOf p.udp) old new

theorem UdpSocketStays.refl (table : p.UdpTable) (i : Usize) : UdpSocketStays table table i :=
  ⟨fun read here => ⟨_, read, here⟩, fun read => ⟨_, read, .refl _⟩⟩

theorem UdpSocketStays.trans {a b c : p.UdpTable} {i : Usize} (first : UdpSocketStays a b i) (second : UdpSocketStays b c i) :
    UdpSocketStays a c i where
  entry read here := have ⟨_, read, here⟩ := first.entry read here; second.entry read here
  row read :=
    have ⟨_, read, one⟩ := first.row read
    have ⟨_, read, two⟩ := second.row read
    ⟨_, read, one.trans two⟩

/-- The table a bind works on has each. -/
theorem UdpSocketStays.copied {state : p.State} {read : p.Iface} {copied : p.UdpTable}
    (table : UdpBindTable state read copied) (i : Usize) : UdpSocketStays state.sockets.udp copied i where
  entry read here := ⟨_, table.entries ▸ read, here⟩
  row := by
    obtain ⟨_, _, _, checks, rfl⟩ := copy_to_udp_iff.1 table.2
    exact (check_sources_sent (.of_chain p.storage.udpLayer.metas) (rows_ok p.storage.udpLayer.rows) checks).some_ i _

/-- `add_udp` leaves each socket, and gives none of their rows. -/
theorem udp_add_beside {ss next : p.Sockets} {buffers answer} {capacity i : Usize}
    (table : UdpSocketOccupiedTable p.udp ss.udp capacity)
    (added : sockets.SocketSet.add_udp p.tcp p.udp ss buffers = ok (answer, next)) (at_ : UdpSocketAt ss.udp i) :
    UdpSocketStays ss.udp next.udp i ∧ ∀ h, answer = .Ok h → i ≠ UScalar.cast .Usize h.row := by
  obtain ⟨did, ⟨_, occupied⟩, -⟩ :=
    socketSet_add_udp_native_exact p.storage.udpLayer p.storage.udpEntries p.storage.udpMemory table added
  obtain ⟨entries, e, old, read, here, row, used⟩ := at_
  have row_ {mid} (reused : UdpTableReused p.udp ss.udp mid) : (udpRowsOf p.udp).row mid.udp.rows i = ok (some old) := by
    rcases used with named | ⟨-, busy⟩
    · exact (reused.named _ read i e here named).trans row
    · obtain ⟨_, now, one⟩ := reused.some_ i old row
      cases one with
      | same => exact now
      | settled idle => exact absurd idle busy
      | refit _ _ refit => exact absurd refit.idle busy
  -- Its entry is the same one: a free one has nothing to send.
  have stays {after new larger} (occupied : UdpSocketOccupiedTable p.udp after larger)
      (now : p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.entries = ok new)
      (freed : UdpEntryFreed entries[i]? new[i]?) (still : (udpRowsOf p.udp).row after.udp.rows i = ok (some old)) :
      UdpSocketStays ss.udp after i := by
    refine ⟨fun again there => ⟨new, now, ?_⟩, fun there => ⟨old, still, ?_⟩⟩
    · cases Library.ok_inj (read.symm.trans again)
      cases Option.some.inj (here.symm.trans there)
      rw [here] at freed
      generalize seen : new[i]? = e' at freed
      cases freed with
      | same => rfl
      | left leaving =>
        obtain ⟨_, again, length, _, facts⟩ := occupied.backing
        cases Library.ok_inj (now.symm.trans again)
        have idle := (facts i _ (length ▸ (List.getElem?_eq_some_iff.mp seen).1) seen).2 old still
        exact absurd idle (used.resolve_left (by simp [leaving])).2
    · cases Library.ok_inj (row.symm.trans there)
      exact .refl _
  generalize next.udp = after at did occupied ⊢
  cases did with
  | misfit => exact ⟨.refl _ _, nofun⟩
  | full _ _ _ _ _ _ reused =>
    obtain ⟨_, now, each⟩ := reused.entries _ read
    exact ⟨stays occupied now (each i.val) (row_ reused), nofun⟩
  | @named _ _ at_ mid _ _ _ _ _ _ _ free reused readMid named =>
    obtain ⟨_, now, each⟩ := reused.entries _ read
    cases Library.ok_inj (readMid.symm.trans now)
    have still := row_ reused
    have other : i ≠ at_ := by
      rintro rfl
      obtain ⟨_, there, -, idle⟩ := free.row
      cases Library.ok_inj (still.symm.trans there)
      obtain ⟨_, e', again, mine, state, -⟩ := free.entry
      cases Library.ok_inj (readMid.symm.trans again)
      have freed := each i.val
      rw [show entries.val[i.val]? = some e from here, ← slice_getElem?_eq_val, mine] at freed
      rcases used with named | ⟨-, busy⟩
      · cases freed with
        | same => cases named.symm.trans state
        | left leaving => cases named.symm.trans leaving
      · exact busy idle
    cases named with
    | named placed _ _ _ _ left =>
      refine ⟨stays occupied left ?_ still, fun _ is => by cases is; exact placed ▸ other⟩
      rw [slice_set_opt_some_getElem?_ne _ _ _ _ (Ne.symm other)]
      exact each i.val

end NetCalls
