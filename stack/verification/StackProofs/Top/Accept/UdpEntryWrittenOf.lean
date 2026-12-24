import StackProofs.Top.Accept.ProgramOfUdpFrame
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationNative

/-! # The UDP table after a call on one handle that keeps the rows

A call that writes the entry of one handle back with other options, another error or another reservation, and takes
no datagram, keeps `UdpTableOf` for a ledger that has them on that handle and is the same of every other socket. So
does a call for a handle that names no socket.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {set set' : p.Sockets} {g g' : Program} {r : Records} {handle : sockets.UdpHandle}

/-- One entry written with its tag, state and generation kept leaves every row with them. -/
theorem sameUdpRows_of_written {slot : Usize} {entry entry' : sockets.UdpEntry}
    (written : UdpEntryWritten p.udp set.udp.entries set'.udp.entries slot entry entry')
    (tag : entry'.tag = entry.tag) (state_ : entry'.state = entry.state)
    (generation : entry'.generation = entry.generation)
    (queues : ∀ slot row, (udpRowsOf p.udp).row set.udp.udp.rows slot = ok (some row) →
      ∃ row', (udpRowsOf p.udp).row set'.udp.udp.rows slot = ok (some row') ∧
        UdpRxGrown (udpMemOf p.udp) row.rx row'.rx) : SameUdpRows set set' := by
  obtain ⟨old, new, ro, rn, at', value⟩ := written
  refine ⟨?_, ?_, queues⟩
  · rintro row e' ⟨es, read, here⟩
    obtain rfl := Library.ok_inj (rn.symm.trans read)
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

/-- What the second ledger says of a socket is what the first says. -/
structure Program.SameUdpSocket (g g' : Program) (h : sockets.UdpHandle) : Prop where
  options : g'.udpOptions h = g.udpOptions h
  error : g'.udpError h = g.udpError h
  draft : g'.draft h = g.draft h

theorem UdpSocketOf.same {h : sockets.UdpHandle} {e : sockets.UdpEntry} (is : UdpSocketOf g h e)
    (same : Program.SameUdpSocket g g' h) (port : g'.port = g.port) : UdpSocketOf g' h e where
  named := is.named
  options := by rw [same.options]; exact is.options
  error := by rw [same.error]; exact is.error
  slot := by rw [port]; exact is.slot
  placed := by rw [same.draft]; exact is.placed
  draft := by rw [same.draft]; exact is.draft

/-- The entry of `handle` was written back as `entry'`, of which the new ledger is true. -/
theorem UdpTableOf.written (table : UdpTableOf set g r) {slot : Usize} {entry entry' : sockets.UdpEntry}
    (selected : sockets.udp.UdpSockets.row_of p.udp set.udp handle = ok (.Ok slot))
    (written : UdpEntryWritten p.udp set.udp.entries set'.udp.entries slot entry entry')
    (tag : entry'.tag = entry.tag) (rows : SameUdpRows set set') (same : Program.SameButUdpSockets g g')
    (is : UdpNamed set handle entry → UdpSocketOf g' handle entry')
    (others : ∀ h, h ≠ handle → Program.SameUdpSocket g g' h) (drafted : ∀ h, g'.drafted h ≤ r.ended.length) :
    UdpTableOf set' g' r := by
  refine table.same_rows rows same ?_ drafted
  obtain ⟨place, es₀, e₀, read₀, here₀, tag₀⟩ := udp_selected selected
  obtain ⟨old, new, ro, rn, at', value⟩ := written
  cases Library.ok_inj (ro.symm.trans read₀)
  cases Option.some.inj (at'.symm.trans here₀)
  rintro h e' ⟨minted, ⟨es, read, here⟩, tag'⟩
  cases Library.ok_inj (rn.symm.trans read)
  rw [value, List.getElem?_set] at here
  by_cases row : slot.val = h.row.val
  · rw [ite_eq_left row] at here
    split at here
    · cases here
      obtain rfl : h = handle := by
        have t : h.tag = handle.tag := tag'.symm.trans (tag.trans tag₀)
        have w : h.row = handle.row := UScalar.eq_of_val_eq (row.symm.trans place)
        cases h; cases handle; simp_all
      exact is ⟨minted, ⟨es₀, ro, by rw [← place]; exact at'⟩, tag₀⟩
    · cases here
  · rw [ite_eq_right row] at here
    have ne : h ≠ handle := by rintro rfl; exact row place
    exact (table.udp h e' ⟨minted, ⟨es₀, ro, here⟩, tag'⟩).same (others h ne) same.port

#print axioms UdpTableOf.written

end StackAccept
