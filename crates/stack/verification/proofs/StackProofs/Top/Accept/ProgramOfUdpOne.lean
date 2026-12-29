import StackProofs.Top.Accept.ProgramOfUdpTable

/-! # The UDP table after a call on one handle

A call that writes the entry and the row of one held handle keeps what the ledger says of every other socket. So
`UdpTableOf` after it needs no more than what the ledger says of that handle (`UdpHandleOf`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {set set' : p.Sockets} {g g' : Program} {r r' : Records} {handle : sockets.UdpHandle}

/-- What `UdpTableOf` says of one handle. -/
structure UdpHandleOf (set : p.Sockets) (g : Program) (r : Records) (h : sockets.UdpHandle) : Prop where
  held : h ∈ g.udps ↔ ∃ e, UdpNamed set h e
  socket : ∀ e, UdpNamed set h e → UdpSocketOf g h e
  bound : h ∈ g.udps → ∀ slot : Usize, slot.val = h.row.val →
    boundAt slot (udpCalls (ordinaryIn r.udpLog)) = (g.port h).map fun at_ => (g.bound h, at_.2)
  unbound : g.port h = none → g.bound h = none ∧ g.permitted h = false
  permitted : h ∈ g.udps → ∀ slot : Usize, slot.val = h.row.val →
    g.permitted h = permittedAt slot (ordinaryIn r.udpLog) false
  next : g.next h ≠ {} → h ∈ g.udps ∧ UdpShownIs set.udp h (g.next h)
  drafted : g.drafted h ≤ r.ended.length

theorem UdpTableOf.at_ (table : UdpTableOf set g r) (h : sockets.UdpHandle) : UdpHandleOf set g r h where
  held := table.udps h
  socket := table.udp h
  bound := table.bound h
  unbound := table.unbound h
  permitted := table.permitted h
  next := table.next h
  drafted := table.drafted h

/-- The two ledgers say the same of the UDP socket `h`. -/
structure Program.SameUdpHandle (g g' : Program) (h : sockets.UdpHandle) : Prop where
  held : h ∈ g'.udps ↔ h ∈ g.udps
  options : g'.udpOptions h = g.udpOptions h
  error : g'.udpError h = g.udpError h
  draft : g'.draft h = g.draft h
  drafted : g'.drafted h = g.drafted h
  port : g'.port h = g.port h
  bound : g'.bound h = g.bound h
  permitted : g'.permitted h = g.permitted h
  next : g'.next h = g.next h

/-- The row of a handle holds one entry. -/
theorem UdpNamed.entry_at {entry e : sockets.UdpEntry} (named : UdpNamed set handle entry)
    (at_ : UdpEntryAt set handle.row e) : e = entry := by
  obtain ⟨-, ⟨es, read, here⟩, -⟩ := named
  obtain ⟨es', read', here'⟩ := at_
  cases Library.ok_inj (read.symm.trans read')
  exact Option.some.inj (here'.symm.trans here)

/-- Two sockets of the program have two rows. -/
theorem UdpTableOf.apart (table : UdpTableOf set g r) (held : handle ∈ g.udps) :
    ∀ h ∈ g.udps, h ≠ handle → h.row ≠ handle.row := by
  intro h mem ne row
  obtain ⟨entry, named⟩ := (table.udps handle).mp held
  obtain ⟨e, -, at_, tag⟩ := (table.udps h).mp mem
  obtain rfl := named.entry_at (row ▸ at_)
  have tag := tag.symm.trans named.2.2
  cases h; cases handle; simp_all

/-- The frame of a call on one handle, whose row is no other socket's. The new entry has the handle's tag, or none. -/
theorem UdpTableOf.at_one (table : UdpTableOf set g r) (apart : ∀ h ∈ g.udps, h ≠ handle → h.row ≠ handle.row)
    (elsewhere : ∀ row e, row ≠ handle.row → (UdpEntryAt set' row e ↔ UdpEntryAt set row e))
    (there : ∃ e, UdpEntryAt set' handle.row e)
    (here : ∀ e, UdpEntryAt set' handle.row e →
      e.generation.val = g'.udpRows.count handle.row ∧ (e.tag = handle.tag ∨ e.tag = 0#u64))
    (queues : ∀ slot row, slot.val ≠ handle.row.val → (udpRowsOf p.udp).row set.udp.udp.rows slot = ok (some row) →
      ∃ row', (udpRowsOf p.udp).row set'.udp.udp.rows slot = ok (some row') ∧
        UdpRxGrown (udpMemOf p.udp) row.rx row'.rx)
    (same : ∀ h, h ≠ handle → Program.SameUdpHandle g g' h)
    (udpRows : ∀ row, row ≠ handle.row → g'.udpRows.count row = g.udpRows.count row) (once : g'.udps.Nodup)
    (records : ∀ slot : Usize, slot.val ≠ handle.row.val →
      boundAt slot (udpCalls (ordinaryIn r'.udpLog)) = boundAt slot (udpCalls (ordinaryIn r.udpLog)) ∧
        permittedAt slot (ordinaryIn r'.udpLog) false = permittedAt slot (ordinaryIn r.udpLog) false)
    (ended : r.ended.length ≤ r'.ended.length) (own : UdpHandleOf set' g' r' handle)
    (vacant : handle ∉ g'.udps → ∀ slot : Usize, slot.val = handle.row.val →
      boundAt slot (udpCalls (ordinaryIn r'.udpLog)) = none ∧ permittedAt slot (ordinaryIn r'.udpLog) false = false) :
    UdpTableOf set' g' r' := by
  have names : ∀ {h}, h ≠ handle → ∀ e, UdpNamed set' h e ↔ UdpNamed set h e := by
    refine fun {h} ne e => ⟨fun ⟨minted, at_, tag⟩ => ?_, fun is => ?_⟩
    · have row : h.row ≠ handle.row := fun row => by
        rw [row] at at_
        rcases (here e at_).2 with is | is
        · have tag := tag.symm.trans is
          cases h; cases handle; simp_all
        · exact minted (tag.symm.trans is)
      exact ⟨minted, (elsewhere _ e row).mp at_, tag⟩
    · exact ⟨is.1, (elsewhere _ e (apart h ((table.udps h).mpr ⟨e, is⟩) ne)).mpr is.2.1, is.2.2⟩
  have all : ∀ h, UdpHandleOf set' g' r' h := fun h => by
    by_cases is : h = handle
    · exact is ▸ own
    have one := same h is
    have was := table.at_ h
    have apart : h ∈ g.udps → ∀ slot : Usize, slot.val = h.row.val → slot.val ≠ handle.row.val :=
      fun held slot place row => apart h held is (UScalar.eq_of_val_eq (place.symm.trans row))
    exact {
      held := by rw [one.held, was.held]; exact exists_congr fun e => (names is e).symm
      socket := fun e now =>
        let old := was.socket e ((names is e).mp now)
        { named := old.named
          options := by rw [one.options]; exact old.options
          error := by rw [one.error]; exact old.error
          slot := by rw [one.port]; exact old.slot
          placed := by rw [one.draft]; exact old.placed
          draft := by rw [one.draft]; exact old.draft }
      bound := fun held slot place => by
        have held := one.held.mp held
        rw [(records slot (apart held slot place)).1, one.port, one.bound]; exact was.bound held slot place
      unbound := by rw [one.port, one.bound, one.permitted]; exact was.unbound
      permitted := fun held slot place => by
        have held := one.held.mp held
        rw [(records slot (apart held slot place)).2, one.permitted]; exact was.permitted held slot place
      next := fun is_ => by
        rw [one.next] at is_ ⊢
        obtain ⟨held, d, options, head, of_⟩ := was.next is_
        obtain ⟨e, old⟩ := was.held.mp held
        obtain ⟨-, ⟨es, read, at_⟩, tag⟩ := (names is e).mpr old
        exact ⟨one.held.mpr held, d, options, head.grown ⟨es, e, read, at_, tag⟩ fun slot row place =>
          queues slot row (apart held slot place), of_⟩
      drafted := by rw [one.drafted]; exact was.drafted.trans ended }
  exact {
    udps := fun h => (all h).held
    udpOnce := once
    udp := fun h => (all h).socket
    udpRows := fun row e at_ => by
      by_cases is : row = handle.row
      · subst is; exact (here e at_).1
      · rw [udpRows row is]; exact table.udpRows row e ((elsewhere row e is).mp at_)
    udpGiven := fun row mem => by
      by_cases is : row = handle.row
      · exact is ▸ there
      · have mem : row ∈ g.udpRows := List.count_pos_iff.mp (udpRows row is ▸ List.count_pos_iff.mpr mem)
        exact (table.udpGiven row mem).imp fun e => (elsewhere row e is).mpr
    bound := fun h => (all h).bound
    unbound := fun h => (all h).unbound
    permitted := fun h => (all h).permitted
    vacant := fun slot free => by
      by_cases is : slot.val = handle.row.val
      · exact vacant (fun held => free handle held is) slot is
      · rw [(records slot is).1, (records slot is).2]
        exact table.vacant slot fun h held at_ =>
          free h ((same h fun eq => is (eq ▸ at_)).held.mpr held) at_
    next := fun h => (all h).next
    drafted := fun h => (all h).drafted }

/-- The same where the table stays, and the ledger and the records say something new of one held handle. -/
theorem UdpTableOf.at_handle (table : UdpTableOf set g r) (held : handle ∈ g.udps)
    (same : ∀ h, h ≠ handle → Program.SameUdpHandle g g' h) (udpRows : g'.udpRows = g.udpRows)
    (once : g'.udps.Nodup)
    (records : ∀ slot : Usize, slot.val ≠ handle.row.val →
      boundAt slot (udpCalls (ordinaryIn r'.udpLog)) = boundAt slot (udpCalls (ordinaryIn r.udpLog)) ∧
        permittedAt slot (ordinaryIn r'.udpLog) false = permittedAt slot (ordinaryIn r.udpLog) false)
    (ended : r.ended.length ≤ r'.ended.length) (own : UdpHandleOf set g' r' handle) : UdpTableOf set g' r' :=
  let named := (table.udps handle).mp held
  table.at_one (table.apart held) (fun _ _ _ => .rfl) (named.imp fun _ is => is.2.1)
    (fun e at_ => ⟨by rw [udpRows]; exact table.udpRows _ e at_,
      let ⟨_, is⟩ := named; .inl (is.entry_at at_ ▸ is.2.2)⟩)
    (fun _ row _ read => ⟨row, read, .refl _⟩) same (fun _ _ => by rw [udpRows]) once records ended own
    fun out => (out (own.held.mpr named)).elim

#print axioms UdpTableOf.at_one

end StackAccept
