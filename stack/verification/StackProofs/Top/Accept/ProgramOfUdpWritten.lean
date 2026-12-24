import StackProofs.Top.Accept.ProgramOfUdpFrame
import StackProofs.Top.Accept.UdpNamedLookup
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationNative

/-! # `ProgramOf` over one UDP entry written

A call that writes one selected UDP entry back with its tag, its state, its generation and its placed
datagram kept, and nothing else of the socket set, keeps `ProgramOf` for a ledger that has the entry's
new options and error on the entry's handle and is as before elsewhere.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {g : Program} {r : Records}

/-- The entry a write found in the place the lookup selected is the one the handle names. -/
theorem udp_written_named {handle : sockets.UdpHandle} (minted : handle.tag ≠ 0#u64) {slot : Usize}
    {entry entry' : sockets.UdpEntry} {next : p.UdpTable}
    (selected : sockets.udp.UdpSockets.row_of p.udp before.sockets.udp handle = ok (.Ok slot))
    (written : UdpEntryWritten p.udp before.sockets.udp.entries next.entries slot entry entry') :
    slot.val = handle.row.val ∧ UdpNamed before.sockets handle entry := by
  obtain ⟨entries, e, read, here, place, named⟩ := udp_selected_named minted selected
  obtain ⟨old, new, ro, -, at', -⟩ := written
  cases Library.ok_inj (read.symm.trans ro)
  obtain rfl : e = entry := Option.some.inj (here.symm.trans at')
  exact ⟨place, named⟩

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

/-- The entry of `handle` is written back as `entry'`, which keeps the tag, the state, the generation
and the placed datagram: a ledger `told` that has the options and the error of `entry'` on `handle`, and
is as `g` elsewhere, is true of the new table. -/
theorem ProgramOf.udp_written {told g'' : Program} (program : ProgramOf o s before g r)
    {handle : sockets.UdpHandle} (minted : handle.tag ≠ 0#u64) {slot : Usize} {entry entry' : sockets.UdpEntry}
    {next : p.UdpTable}
    (selected : sockets.udp.UdpSockets.row_of p.udp before.sockets.udp handle = ok (.Ok slot))
    (written : UdpEntryWritten p.udp before.sockets.udp.entries next.entries slot entry entry')
    (tag : entry'.tag = entry.tag) (state_ : entry'.state = entry.state)
    (generation : entry'.generation = entry.generation) (pending : entry'.pending = entry.pending)
    (kept : Program.SameButUdpSockets g told) (draft : told.draft = g.draft)
    (options : told.udpOptions handle = ⟨entry'.hop_limit, entry'.df_mode⟩)
    (optionsElse : ∀ h, h ≠ handle → told.udpOptions h = g.udpOptions h)
    (error : told.udpError handle = entry'.error)
    (errorElse : ∀ h, h ≠ handle → told.udpError h = g.udpError h)
    (same : Program.SameSockets told g'')
    (limit : g''.limit = before.ifaceState.stack.link.receive_limit)
    (anyIp : g''.anyIp = before.ifaceState.stack.ip.host.config.any_ip)
    (now : ∃ clock, iface.InterfaceOf.impl.now before.ifaceState = ok clock ∧ g''.now = clock.micros.val)
    (addrs : ∃ addressing, iface.InterfaceOf.addressing before.ifaceState = ok addressing ∧
      g''.addrs = heldBy addressing)
    (given : GivenOf before.ifaceState g'')
    (tcpNow : g''.tcpNow = before.sockets.tcp.now.val)
    (settled : g''.settledAt = none) :
    ProgramOf o s (before.withUdp next) g'' r := by
  obtain ⟨place, named⟩ := udp_written_named minted selected written
  refine program.frame_udp rfl (sameUdpRows_of_written written tag state_ generation)
    ⟨same.tcps.trans kept.tcps, same.nm.trans kept.nm, same.listens.trans kept.listens,
      same.room.trans kept.room, same.shown.trans kept.shown, same.options.trans kept.options,
      same.udps.trans kept.udps, same.port.trans kept.port, same.bound.trans kept.bound,
      same.drafted.trans kept.drafted, same.next.trans kept.next, same.leaving.trans kept.leaving,
      same.tcpRows.trans kept.tcpRows, same.udpRows.trans kept.udpRows, same.over.trans kept.over,
      same.icmp.trans kept.icmp, same.abandoned.trans kept.abandoned, same.permitted.trans kept.permitted⟩
    ?_ limit anyIp now addrs given tcpNow (by intro polled last; rw [settled] at last; cases last)
  rintro h e' ⟨minted', ⟨es, read, here⟩, tag'⟩
  obtain ⟨old, new, ro, rn, at', value⟩ := written
  have read' : p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref next.entries = ok es := read
  obtain rfl := Library.ok_inj (rn.symm.trans read')
  rw [value, List.getElem?_set] at here
  by_cases row : slot.val = h.row.val
  · rw [ite_eq_left row] at here
    split at here
    · cases here
      have t : h.tag = handle.tag := tag'.symm.trans (tag.trans named.2.2)
      have w : h.row = handle.row := UScalar.eq_of_val_eq (row.symm.trans place)
      have is : h = handle := by
        clear * - t w
        cases h; cases handle; simp_all
      rw [is]
      have was := program.udp handle entry named
      exact
        { named := state_.trans was.named
          options := by rw [same.udpOptions]; exact options
          error := by rw [same.udpError]; exact error
          slot := by rw [same.port, kept.port]; exact was.slot
          placed := by rw [same.draft, draft, pending]; exact was.placed
          draft := by rw [same.draft, draft, pending]; exact was.draft }
    · cases here
  · rw [ite_eq_right row] at here
    have ne : h ≠ handle := by rintro rfl; exact row place
    have was := program.udp h e' ⟨minted', ⟨old, ro, here⟩, tag'⟩
    exact
      { named := was.named
        options := by rw [same.udpOptions, optionsElse h ne]; exact was.options
        error := by rw [same.udpError, errorElse h ne]; exact was.error
        slot := by rw [same.port, kept.port]; exact was.slot
        placed := by rw [same.draft, draft]; exact was.placed
        draft := by rw [same.draft, draft]; exact was.draft }

#print axioms ProgramOf.udp_written

end StackAccept
