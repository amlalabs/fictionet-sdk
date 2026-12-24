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

/-- After one entry was written its row holds what was written. -/
theorem udpEntryAt_written {slot : Usize} {row : U32} {entry entry' e : sockets.UdpEntry} (place : slot.val = row.val)
    (written : UdpEntryWritten p.udp set.udp.entries set'.udp.entries slot entry entry') :
    UdpEntryAt set' row e ↔ e = entry' := by
  obtain ⟨old, new, -, now, was, value⟩ := written
  have here : new.val[row.val]? = some entry' := by
    rw [value, ← place, List.getElem?_set_self (List.getElem?_eq_some_iff.mp was).1]
  constructor
  · rintro ⟨es, read, at_⟩
    cases Library.ok_inj (now.symm.trans read)
    exact Option.some.inj (at_.symm.trans here)
  · rintro rfl
    exact ⟨new, now, here⟩

/-- After one entry was written every other row holds what it held. -/
theorem udpEntryAt_other {slot : Usize} {row : U32} {entry entry' e : sockets.UdpEntry} (ne : slot.val ≠ row.val)
    (written : UdpEntryWritten p.udp set.udp.entries set'.udp.entries slot entry entry') :
    UdpEntryAt set' row e ↔ UdpEntryAt set row e := by
  obtain ⟨old, new, before, now, -, value⟩ := written
  have same : new.val[row.val]? = old.val[row.val]? := by rw [value, List.getElem?_set_ne ne]
  constructor
  · rintro ⟨es, read, at_⟩
    cases Library.ok_inj (now.symm.trans read)
    exact ⟨old, before, same ▸ at_⟩
  · rintro ⟨es, read, at_⟩
    cases Library.ok_inj (before.symm.trans read)
    exact ⟨new, now, same ▸ at_⟩

/-- The row of a written entry held the entry the write names. -/
theorem udpEntryAt_was {slot : Usize} {row : U32} {entry entry' : sockets.UdpEntry} (place : slot.val = row.val)
    (written : UdpEntryWritten p.udp set.udp.entries set'.udp.entries slot entry entry') : UdpEntryAt set row entry :=
  let ⟨old, _, before, _, was, _⟩ := written
  ⟨old, before, place ▸ was⟩

/-- One entry written with its tag, state and generation kept leaves every row with them. -/
theorem sameUdpRows_of_written {slot : Usize} {entry entry' : sockets.UdpEntry}
    (written : UdpEntryWritten p.udp set.udp.entries set'.udp.entries slot entry entry')
    (tag : entry'.tag = entry.tag) (state_ : entry'.state = entry.state)
    (generation : entry'.generation = entry.generation)
    (queues : ∀ slot row, (udpRowsOf p.udp).row set.udp.udp.rows slot = ok (some row) →
      ∃ row', (udpRowsOf p.udp).row set'.udp.udp.rows slot = ok (some row') ∧
        UdpRxGrown (udpMemOf p.udp) row.rx row'.rx) : SameUdpRows set set' := by
  refine ⟨fun row e at_ => ?_, fun row e at_ => ?_, queues⟩ <;> by_cases place : slot.val = row.val
  · cases (udpEntryAt_written place written).mp at_
    exact ⟨entry, udpEntryAt_was place written, tag, state_, generation⟩
  · exact ⟨e, (udpEntryAt_other place written).mp at_, rfl, rfl, rfl⟩
  · obtain ⟨es, read, here⟩ := at_
    obtain ⟨es', read', here'⟩ := udpEntryAt_was place written
    cases Library.ok_inj (read.symm.trans read')
    cases Option.some.inj (here.symm.trans here')
    exact ⟨entry', (udpEntryAt_written place written).mpr rfl, tag, state_, generation⟩
  · exact ⟨e, (udpEntryAt_other place written).mpr at_, rfl, rfl, rfl⟩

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
  obtain ⟨place, es, e₀, read, here, tag₀⟩ := udp_selected selected
  have was := udpEntryAt_was place written
  obtain rfl : e₀ = entry := by
    obtain ⟨es', read', here'⟩ := was
    cases Library.ok_inj (read.symm.trans read')
    exact Option.some.inj (here.symm.trans (place ▸ here'))
  rintro h e' ⟨minted, at_, tag'⟩
  by_cases row : slot.val = h.row.val
  · cases (udpEntryAt_written row written).mp at_
    obtain rfl : h = handle := by
      have t : h.tag = handle.tag := tag'.symm.trans (tag.trans tag₀)
      have w : h.row = handle.row := UScalar.eq_of_val_eq (row.symm.trans place)
      cases h; cases handle; simp_all
    exact is ⟨minted, was, tag₀⟩
  · have ne : h ≠ handle := by rintro rfl; exact row place
    exact (table.udp h e' ⟨minted, (udpEntryAt_other row written).mp at_, tag'⟩).same (others h ne) same.port

#print axioms UdpTableOf.written

end StackAccept
