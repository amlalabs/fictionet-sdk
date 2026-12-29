import StackProofs.Top.Accept.ProgramOfUdpFrame
import StackProofs.Top.Accept.ProgramOfUdpOne
import StackProofs.Top.Accept.UdpEntryWrittenOf
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsSockets
import StackProofs.Top.Glue.PollPublicUdpAddFreed
import StackProofs.Top.Glue.PollPublicUdpLifecycleReuse
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeAdd

/-! # The UDP table after `add_udp`

`add_udp` answering `Ok h` named a free entry, with the defaults. The ledger with `h` added (the text's
`.udpAdd (.Ok h)`) is true of the new table. The settled entries it freed on the way were no socket's.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {set set' : p.Sockets} {g : Program} {r : Records} {capacity : Usize}

/-- Freeing a settled entry changes nothing of the ledger, nor does a new free entry: no handle names it. -/
theorem UdpTableOf.freed (table : UdpTableOf set g r) (freed : UdpEntriesFreed p.udp set.udp set'.udp)
    (queues : UdpQueuesGrown set set') : UdpTableOf set' g r := by
  obtain ⟨old, _, read, _, _⟩ := p.storage.udpEntries set.udp.entries
  obtain ⟨new, now, each⟩ := freed old read
  have back : ∀ row e', UdpEntryAt set' row e' → (∃ e, UdpEntryAt set row e ∧
      (e' = e ∨ e.state = .Leaving ∧ e' = { e with state := .Free })) ∨
        e' = sockets.UdpEntry.EMPTY ∧ ∀ e, ¬ UdpEntryAt set row e := by
    rintro row e' ⟨_, read', at'⟩
    cases Library.ok_inj (now.symm.trans read')
    rcases each row with same | ⟨e, was, leaving, is⟩ | ⟨none_, is⟩
    · exact .inl ⟨e', ⟨old, read, same ▸ at'⟩, .inl rfl⟩
    · exact .inl ⟨e, ⟨old, read, was⟩, .inr ⟨leaving, Option.some.inj (at'.symm.trans is)⟩⟩
    · refine .inr ⟨Option.some.inj (at'.symm.trans is), ?_⟩
      rintro e ⟨_, read', at_⟩
      cases Library.ok_inj (read.symm.trans read')
      cases none_.symm.trans at_
  refine table.same_rows ⟨fun row e' at' => ?_, fun row e at_ => ?_, queues⟩ (.set g _ _ _ _)
    (fun h e' named => ?_) table.drafted
  · exact (back row e' at').imp_left fun ⟨e, at_, is⟩ => ⟨e, at_, by rcases is with rfl | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl⟩⟩
  · obtain ⟨_, read', at_⟩ := at_
    cases Library.ok_inj (read.symm.trans read')
    rcases each row with same | ⟨_, was, _, is⟩ | ⟨none_, -⟩
    · exact ⟨e, ⟨new, now, same ▸ at_⟩, rfl, rfl⟩
    · cases Option.some.inj (at_.symm.trans was)
      exact ⟨_, ⟨new, now, is⟩, rfl, rfl⟩
    · cases none_.symm.trans at_
  · obtain ⟨minted, at', tag⟩ := named
    rcases back _ _ at' with ⟨e, at_, rfl | ⟨leaving, rfl⟩⟩ | ⟨rfl, -⟩
    · exact table.udp h _ ⟨minted, at_, tag⟩
    · cases leaving.symm.trans (table.udp h e ⟨minted, at_, tag⟩).named
    · simp only [sockets.UdpEntry.EMPTY] at tag
      exact (minted tag.symm).elim

private theorem add_queues {next : p.Sockets} {more : Bool} (added : UdpTableAdded p.udp more set.udp next.udp) :
    UdpQueuesGrown set next := fun slot row read => by
  obtain ⟨_, now, one⟩ := added.some_ slot row read
  obtain ⟨_, rfl⟩ := one.waiting
  exact ⟨_, now, .refl _⟩

/-- `add_udp` that found no place. -/
theorem UdpTableOf.not_added (table : UdpTableOf set g r)
    (occupied : UdpSocketOccupiedTable p.udp set.udp capacity) {e : sockets.Full}
    (ran : sockets.SocketSet.add_udp p.tcp p.udp set = ok (.Err e, set')) :
    set'.tcp = set.tcp ∧ UdpTableOf set' g r := by
  have ⟨rows, entriesLaw⟩ := And.intro p.storage.udpLayer.rows p.storage.udpEntries
  obtain ⟨_, add, -, rest⟩ := socketSet_add_udp_native_exact rows entriesLaw p.storage.udpGrow occupied ran
  obtain ⟨_, added⟩ := add.added rows entriesLaw
  cases add.entries rows entriesLaw with
  | full freed => exact ⟨by rw [rest], table.freed freed (add_queues added)⟩

/-- The handle is new, its row is no held socket's, and the ledger with the handle added is true of the new table. -/
theorem UdpTableOf.added (table : UdpTableOf set g r)
    (occupied : UdpSocketOccupiedTable p.udp set.udp capacity) {h : sockets.UdpHandle}
    (ran : sockets.SocketSet.add_udp p.tcp p.udp set = ok (.Ok h, set')) :
    set'.tcp = set.tcp ∧ h ∉ g.udps ∧ (∀ k ∈ g.udps, k.row ≠ h.row) ∧
      UdpTableOf set' { g.withoutUdp h with udps := h :: g.udps, udpRows := h.row :: g.udpRows } r := by
  have ⟨rows, entriesLaw⟩ := And.intro p.storage.udpLayer.rows p.storage.udpEntries
  obtain ⟨_, add, -, rest⟩ := socketSet_add_udp_native_exact rows entriesLaw p.storage.udpGrow occupied ran
  obtain ⟨_, added⟩ := add.added rows entriesLaw
  cases add.entries rows entriesLaw with
  | @named mid _ slot generation _ freed width mint =>
  have layer : set'.udp.udp = mid.udp := congrArg (·.udp) mint.fields
  have table := table.freed (set' := { set with udp := mid }) freed fun slot row read => by
    have queue := add_queues added slot row read
    rwa [layer] at queue
  obtain ⟨_, entry, read, at_, free, -, advanced, now⟩ := mint.slots
  have place : slot.val = h.row.val := by rw [row_u32_cast_back width]; exact u32_cast_usize_val _
  have written : UdpEntryWritten p.udp mid.entries set'.udp.entries slot entry (udpMintedEntry generation h.tag) :=
    ⟨_, _, read, now, at_, by rw [Slice.set_opt_val_eq, list_set_opt_some]⟩
  have was : UdpEntryAt { set with udp := mid } h.row entry := udpEntryAt_was (set' := set') place written
  have minted : h.tag ≠ 0#u64 := tag_of_ne_zero mint.created fun zero => by rw [zero] at advanced; cases advanced
  have apart : ∀ k ∈ g.udps, k.row ≠ h.row := by
    intro k held row
    obtain ⟨e, named⟩ := (table.udps k).mp held
    cases named.entry_at (row ▸ was)
    cases free.symm.trans (table.udp k _ named).named
  have fresh : h ∉ g.udps := fun held => apart h held rfl
  refine ⟨by rw [rest], fresh, apart, table.at_one (fun k held _ => apart k held)
    (fun row e ne => udpEntryAt_other (fun is => ne (UScalar.eq_of_val_eq (is.symm.trans place))) written)
    ⟨_, (udpEntryAt_written (set := { set with udp := mid }) place written).mpr rfl⟩ (fun e here => ?_) (fun j row _ found => ⟨row, by rw [layer]; exact found, .refl _⟩)
    (fun k ne => by constructor <;> simp [Program.withoutUdp, put, ne])
    (fun row ne => List.count_cons_of_ne ne.symm) (List.nodup_cons.mpr ⟨fresh, table.udpOnce⟩)
    (fun _ _ => ⟨rfl, rfl⟩) (le_refl _) ?_ fun out => (out List.mem_cons_self).elim⟩
  · cases (udpEntryAt_written (set := { set with udp := mid }) place written).mp here
    refine ⟨?_, .inl rfl⟩
    rw [List.count_cons_self, ← table.udpRows _ _ was]
    exact advanced
  · have vacant := fun j (at_ : j.val = h.row.val) =>
      table.vacant j fun k held is => apart k held (UScalar.eq_of_val_eq (is.symm.trans at_))
    exact {
      held := ⟨fun _ => ⟨_, minted, (udpEntryAt_written (set := { set with udp := mid }) place written).mpr rfl, rfl⟩,
        fun _ => List.mem_cons_self⟩
      socket := by
        rintro e ⟨_, here, _⟩
        cases (udpEntryAt_written (set := { set with udp := mid }) place written).mp here
        constructor <;> simp [Program.withoutUdp, put, udpMintedEntry, newUdpOptions, sockets.UdpEntry.EMPTY,
          sockets.udp.Pending.NONE]
      bound := fun _ j at_ => (vacant j at_).1.trans (by simp [Program.withoutUdp, put])
      unbound := by simp [Program.withoutUdp, put]
      permitted := fun _ j at_ => Eq.trans (by simp [Program.withoutUdp, put]) (vacant j at_).2.symm
      next := by simp [Program.withoutUdp, put]
      drafted := table.drafted h }

#print axioms UdpTableOf.not_added
#print axioms UdpTableOf.added

end StackAccept
