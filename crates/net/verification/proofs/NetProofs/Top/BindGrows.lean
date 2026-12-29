import NetProofs.Acceptance.BindGrows
import NetProofs.Top.Calls.BindUdp
import StackProofs.Top.Accept.NamedLookup
import StackProofs.Top.Glue.PollNetTraceUdpRowWidth
import StackProofs.Top.Glue.PollPublicUdpAddRefused

/-! # The table of the UDP sockets grows until the heap refuses -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls SameVec

set_option autoImplicit false

namespace NetAccept

theorem bind_udp_grows : BindGrows nativeOpens := by
  intro A G D T acquire R MB driver later grows refusals into n left at_ options counts ⟨dev, _, ⟨start⟩, ⟨calls⟩⟩ ran
  obtain ⟨m, reached, -⟩ := public_net_udp_rows_fit start calls
  have table : UdpSocketOccupiedTable _ n.sockets.udp m.udpRows := reached.udp.carrier.table
  have lawful := owned_udp_lawful acquire later
  obtain ⟨_, _, calls, made⟩ := bind_udp_with (dev := dev) ran
  generalize after : stateOf left dev = last at calls made
  have same : left.sockets = last.sockets := by rw [← after]; rfl
  generalize full : (core.result.Result.Err fictionet_net.error.BindError.Full : core.result.Result _ _) = answer at made
  cases made with
  | full next added =>
    obtain ⟨_, add, -, -⟩ :=
      socketSet_add_udp_native_exact lawful.rows (table_lawful _ _) (owned_udp_grows grows acquire) table added
    obtain ⟨_, read, length, -⟩ := table.backing
    cases Library.ok_inj ((table_as_ref n.sockets.udp.entries).symm.trans read)
    have length : n.sockets.udp.entries.written.len.val = m.udpRows.val := length
    rcases add.refused_by (part := (·.heap)) lawful.rows (table_lawful _ _)
      (fun _ _ _ _ row' => on_heap_write_heap row') with unnamed | long | long | ⟨asked, entries, cfg, _, heap, count, seen, size, refused⟩
    · unfold sockets.row_u32 at unnamed
      simp only [lift, Std.bind_ok] at unnamed
      split at unnamed
      next wide =>
        have most : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = U32.max :=
          (U32.cast_Usize_val_eq _).trans StackAccept.u32_max_val
        exact .inr (.inl (by rw [length, ← most]; exact Nat.le_of_lt wide))
      next => cases Library.ok_inj unnamed
    · exact .inr (.inr (.inl long))
    · exact .inr (.inr (.inr long))
    · obtain ⟨_, _, _, run, -, -, why⟩ := grow_udp_run (refusals := refusals) grows asked entries cfg
      cases Library.ok_inj (run.symm.trans refused)
      cases Library.ok_inj ((table_as_ref entries).symm.trans seen)
      have rows : (udpRowsOf (ownedUdp acquire later)).count asked = ok asked.table.written.len :=
        thenOk (on_heap_as_ref asked) rfl
      have count := congrArg (·.val) (Library.ok_inj (rows.symm.trans count))
      have most : U32.max ≤ Usize.max := by scalar_tac
      rcases why counts rfl with many | many | more
      · exact .inr (.inl (most.trans (many.trans (count.trans length.symm).le)))
      · exact .inr (.inl (most.trans (many.trans (size.trans length.symm).le)))
      · exact .inl (by rw [same, ← heap]; exact more)
  | taken | refusedOptions | noPort => cases full
  | refused _ _ _ _ _ _ _ _ e => cases e <;> cases full

#print axioms bind_udp_grows

end NetAccept
