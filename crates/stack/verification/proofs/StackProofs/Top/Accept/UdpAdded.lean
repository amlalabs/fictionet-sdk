import StackProofs.Top.Accept.ProgramOfUdpFrame
import StackProofs.Top.Accept.ProgramOfUdpOne
import StackProofs.Top.Accept.UdpEntryWrittenOf
import StackProofs.Top.Accept.UdpTableOfReused
import StackProofs.Top.Glue.PollPublicTcpSplitSendInterleavingsSockets
import StackProofs.Top.Glue.PollPublicUdpLifecycleConstruction

/-! # The UDP table after `add_udp`

`add_udp` answering `Ok h` named a free entry, with the defaults. The ledger with `h` added (the text's
`.udpAdd (.Ok h)`) is true of the new table. The rows it left or made on the way were no socket's.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackEffect

variable {p : PublicProfile} {set set' : p.Sockets} {g : Program} {r : Records} {capacity : Usize}

/-- `add_udp` that found no place. -/
theorem UdpTableOf.not_added (table : UdpTableOf set g r)
    (occupied : UdpSocketOccupiedTable p.udp set.udp capacity) {buffers : sockets.layout.UdpBuffers} {e : sockets.Full}
    (ran : sockets.SocketSet.add_udp p.tcp p.udp set buffers = ok (.Err e, set')) :
    set'.tcp = set.tcp ∧ UdpTableOf set' g r := by
  obtain ⟨add, -, rest⟩ :=
    socketSet_add_udp_native_exact p.storage.udpLayer p.storage.udpEntries p.storage.udpMemory occupied ran
  refine ⟨by rw [rest], ?_⟩
  generalize given : set'.udp = last at add
  cases add with
  | misfit => rw [rest, given]; exact table
  | full _ _ _ _ _ _ reused => exact table.reused (given ▸ reused)

/-- The handle is new, its row is no held socket's, and the ledger with the handle added is true of the new table. -/
theorem UdpTableOf.added (table : UdpTableOf set g r)
    (occupied : UdpSocketOccupiedTable p.udp set.udp capacity) {h : sockets.UdpHandle}
    {buffers : sockets.layout.UdpBuffers} {sizes : fictionet_layer_udp.memory.QueueSizes}
    (ran : sockets.SocketSet.add_udp p.tcp p.udp set buffers = ok (.Ok h, set')) :
    set'.tcp = set.tcp ∧ h ∉ g.udps ∧ (∀ k ∈ g.udps, k.row ≠ h.row) ∧
      UdpTableOf set' { g.withoutUdp h with
        udps := h :: g.udps, udpRows := h.row :: g.udpRows, udpQueues := put g.udpQueues h sizes } r := by
  obtain ⟨add, -, rest⟩ :=
    socketSet_add_udp_native_exact p.storage.udpLayer p.storage.udpEntries p.storage.udpMemory occupied ran
  cases add with
  | @named _ _ slot mid entries _ _ _ _ _ _ free reused read named =>
  have table := table.reused (set' := { set with udp := mid }) reused
  obtain ⟨_, entry, read', at_, free, -⟩ := free.entry
  cases Library.ok_inj (read.symm.trans read')
  generalize given : set'.udp = last at named
  cases named with
  | @named _ _ generation _ _ width minted _ at' advanced now =>
  cases Option.some.inj (at_.symm.trans at')
  have layer : set'.udp.udp = mid.udp := by rw [given]
  have place : slot.val = h.row.val := by rw [width]; exact u32_cast_usize_val _
  have written : UdpEntryWritten p.udp mid.entries set'.udp.entries slot entry (newUdpEntry generation h.tag) :=
    ⟨_, _, read, by rw [given]; exact now, at_, by rw [Slice.set_opt_val_eq, list_set_opt_some]⟩
  have was : UdpEntryAt { set with udp := mid } h.row entry := udpEntryAt_was (set' := set') place written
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
        constructor <;> simp [Program.withoutUdp, put, newUdpEntry, newUdpOptions, sockets.UdpEntry.EMPTY,
          sockets.udp.Pending.NONE]
      bound := fun _ j at_ => (vacant j at_).1.trans (by simp [Program.withoutUdp, put])
      unbound := by simp [Program.withoutUdp, put]
      permitted := fun _ j at_ => Eq.trans (by simp [Program.withoutUdp, put]) (vacant j at_).2.symm
      next := by simp [Program.withoutUdp, put]
      drafted := table.drafted h }

#print axioms UdpTableOf.not_added
#print axioms UdpTableOf.added

end StackAccept
