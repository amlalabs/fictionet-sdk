import StackProofs.Top.Accept.ProgramOfUdpFrame
import StackProofs.Top.Glue.PollPublicSocketObservationsUdpLookup
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationNative

/-! # `ProgramOf` over one UDP entry written with its options or its error changed

A call that writes the entry of one handle back with other options and another error, and nothing else
of the socket set, keeps `ProgramOf` for a ledger that has them on that handle and is the same of
every other socket.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {r : Records}

/-- The row the lookup selects is the handle's, and its entry has the handle's tag. -/
theorem udp_selected {table : p.UdpTable} {handle : sockets.UdpHandle} {slot : Usize}
    (selected : sockets.udp.UdpSockets.row_of p.udp table handle = ok (.Ok slot)) :
    slot.val = handle.row.val ∧ ∃ es e, p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref table.entries = ok es ∧
      es.val[slot.val]? = some e ∧ e.tag = handle.tag := by
  obtain ⟨entries, read, found⟩ := udpSockets_lookup p.storage.udpEntries table handle
  rcases found with ⟨refused, -⟩ | ⟨slot', entry, selected', place, here, tag⟩
  · cases Library.ok_inj (refused.symm.trans selected)
  · cases Library.ok_inj (selected'.symm.trans selected)
    exact ⟨place, entries, entry, read, here, tag⟩

/-- One entry written with its tag, state and generation kept leaves every row with them. -/
theorem sameUdpRows_of_written {next : p.UdpTable} {slot : Usize} {entry entry' : sockets.UdpEntry}
    (written : UdpEntryWritten p.udp before.sockets.udp.entries next.entries slot entry entry')
    (tag : entry'.tag = entry.tag) (state_ : entry'.state = entry.state)
    (generation : entry'.generation = entry.generation) :
    SameUdpRows before.sockets (before.withUdp next).sockets := by
  obtain ⟨old, new, ro, rn, at', value⟩ := written
  constructor
  · rintro row e' ⟨es, read, here⟩
    have read' : p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref next.entries = ok es := read
    obtain rfl := Library.ok_inj (rn.symm.trans read')
    rw [value, List.getElem?_set] at here
    by_cases same : slot.val = row.val
    · rw [ite_eq_left same] at here
      split at here
      · cases here
        exact ⟨entry, ⟨old, ro, same ▸ at'⟩, tag, state_, generation⟩
      · cases here
    · rw [ite_eq_right same] at here
      exact ⟨e', ⟨old, ro, here⟩, rfl, rfl, rfl⟩
  · rintro row e ⟨es, read, here⟩
    obtain rfl := Library.ok_inj (ro.symm.trans read)
    by_cases same : slot.val = row.val
    · rw [← same] at here
      cases Option.some.inj (at'.symm.trans here)
      refine ⟨entry', ⟨new, rn, ?_⟩, tag, state_, generation⟩
      rw [value, List.getElem?_set, ite_eq_left same, ite_eq_left (List.getElem?_eq_some_iff.mp at').1]
    · refine ⟨e, ⟨new, rn, ?_⟩, rfl, rfl, rfl⟩
      rw [value, List.getElem?_set, ite_eq_right same]
      exact here

/-- The entry of `handle` is written back as `entry'`, with other options and another error at most:
a ledger with those on `handle`, and the same of every other socket, is true of the new table. -/
theorem ProgramOf.udp_written {g' : Program} (program : ProgramOf o s before g r) {handle : sockets.UdpHandle}
    (minted : handle.tag ≠ 0#u64) {slot : Usize} {entry entry' : sockets.UdpEntry} {next : p.UdpTable}
    (selected : sockets.udp.UdpSockets.row_of p.udp before.sockets.udp handle = ok (.Ok slot))
    (written : UdpEntryWritten p.udp before.sockets.udp.entries next.entries slot entry entry')
    (tag : entry'.tag = entry.tag) (state_ : entry'.state = entry.state)
    (generation : entry'.generation = entry.generation) (pending : entry'.pending = entry.pending)
    (same : Program.SameButUdpSockets g g') (draft : g'.draft = g.draft)
    (options : g'.udpOptions handle = ⟨entry'.hop_limit, entry'.df_mode⟩) (error : g'.udpError handle = entry'.error)
    (others : ∀ h, h ≠ handle → g'.udpOptions h = g.udpOptions h ∧ g'.udpError h = g.udpError h)
    (limit : g'.limit = before.ifaceState.stack.link.receive_limit)
    (anyIp : g'.anyIp = before.ifaceState.stack.ip.host.config.any_ip)
    (now : ∃ clock, iface.InterfaceOf.impl.now before.ifaceState = ok clock ∧ g'.now = clock.micros.val)
    (addrs : ∃ addressing, iface.InterfaceOf.addressing before.ifaceState = ok addressing ∧
      g'.addrs = heldBy addressing)
    (given : GivenOf before.ifaceState g')
    (tcpNow : g'.tcpNow = before.sockets.tcp.now.val)
    (settled : g'.settledAt = none) :
    ProgramOf o s (before.withUdp next) g' r := by
  refine program.frame_udp rfl (sameUdpRows_of_written written tag state_ generation) same ?_ limit anyIp now addrs
    given tcpNow (by intro polled last; rw [settled] at last; cases last)
  obtain ⟨place, es₀, e₀, read₀, here₀, tag₀⟩ := udp_selected selected
  obtain ⟨old, new, ro, rn, at', value⟩ := written
  have sameSlice : old = es₀ := Library.ok_inj (ro.symm.trans read₀)
  subst sameSlice
  have sameEntry : entry = e₀ := Option.some.inj (at'.symm.trans here₀)
  subst sameEntry
  rintro h e' ⟨minted', ⟨es, read, here⟩, tag'⟩
  have read' : p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref next.entries = ok es := read
  obtain rfl := Library.ok_inj (rn.symm.trans read')
  rw [value, List.getElem?_set] at here
  by_cases row : slot.val = h.row.val
  · rw [ite_eq_left row] at here
    split at here
    · cases here
      have is : h = handle := by
        have t : h.tag = handle.tag := tag'.symm.trans (tag.trans tag₀)
        have w : h.row = handle.row := UScalar.eq_of_val_eq (row.symm.trans place)
        cases h; cases handle; simp_all
      subst is
      have was := program.udp h entry ⟨minted, ⟨old, ro, by rw [← place]; exact at'⟩, tag₀⟩
      exact
        { named := state_.trans was.named
          options := options
          error := error
          slot := by rw [same.port]; exact was.slot
          placed := by rw [draft, pending]; exact was.placed
          draft := by rw [draft, pending]; exact was.draft }
    · cases here
  · rw [ite_eq_right row] at here
    have ne : h ≠ handle := by rintro rfl; exact row place
    have was := program.udp h e' ⟨minted', ⟨old, ro, here⟩, tag'⟩
    exact
      { named := was.named
        options := by rw [(others h ne).1]; exact was.options
        error := by rw [(others h ne).2]; exact was.error
        slot := by rw [same.port]; exact was.slot
        placed := by rw [draft]; exact was.placed
        draft := by rw [draft]; exact was.draft }

#print axioms ProgramOf.udp_written

end StackAccept
