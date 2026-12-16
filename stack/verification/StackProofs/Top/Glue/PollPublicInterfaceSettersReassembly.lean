import FictionetStack
import Library
import CallTime
import StackProofs.Effect.Tx.Memory
import StackProofs.Lemmas.StackMemory
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.ResCap.Helpers

/-! The public reassembly timeout: whole milliseconds of the given duration, rounded down, stored
for IPv4 alone. Datagrams already gathering, the reassembly wake and the IPv4 identification
reservations keep their deadlines. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- `i` with the IPv4 reassembly timeout `ms` and everything else kept. -/
abbrev withReassemblyTimeout (i : iface.InterfaceOf R MB) (ms : U64) : iface.InterfaceOf R MB :=
  { i with stack := { i.stack with ip := { i.stack.ip with host := { i.stack.ip.host with
      config := { i.stack.ip.host.config with reassembly_timeout_ms := ms } } } } }

/-- The public call stores the duration's whole milliseconds, for every duration. -/
theorem interface_set_reassembly_timeout (i : iface.InterfaceOf R MB) (timeout : time.Duration) :
    ∃ ms : U64, ms.val = timeout.micros.val / 1000 ∧
      (do let ms ← time.Duration.total_millis timeout
          let (stack, back) ← iface.InterfaceOf.stack_mut i
          let stack' ← Stack.set_reassembly_timeout_ms stack ms
          ok (back stack')) = ok (withReassemblyTimeout i ms) := by
  obtain ⟨ms, divided, value⟩ := Library.ok_of_spec
    (U64.div_spec (x := timeout.micros) (y := 1000#u64) (by decide))
  refine ⟨ms, by simpa using value, ?_⟩
  simp only [time.Duration.total_millis, divided, iface.InterfaceOf.stack_mut,
    Stack.set_reassembly_timeout_ms, bind_ok, Std.uncurry_apply_pair]

/-- The public observer answers the stored milliseconds as a duration, so a timeout set by the
public call is read back with its part below a millisecond gone. -/
theorem interface_reassembly_timeout (i : iface.InterfaceOf R MB) (timeout : time.Duration)
    {ms : U64} (stored : ms.val = timeout.micros.val / 1000) :
    ∃ read : time.Duration, read.micros.val = timeout.micros.val / 1000 * 1000 ∧
      (do let stack ← iface.InterfaceOf.impl.stack (withReassemblyTimeout i ms)
          let ms ← Stack.reassembly_timeout_ms stack
          time.Duration.from_millis ms) = ok read := by
  obtain ⟨micros, product, value⟩ := Library.ok_of_spec
    (U64.mul_spec (x := ms) (y := 1000#u64) (by scalar_tac))
  refine ⟨{ micros }, by simpa [stored] using value, ?_⟩
  simp only [iface.InterfaceOf.impl.stack, Stack.reassembly_timeout_ms, bind_ok,
    time.Duration.from_millis, product]

private theorem wake_deferred_keeps (ip : StackEffect.StackIp R MB) (ms : U64)
    (retry : Option layer.Retry) :
    Ip.wake_deferred (ipMem R MB) { ip with host := { ip.host with
        config := { ip.host.config with reassembly_timeout_ms := ms } } } retry =
      Ip.wake_deferred (ipMem R MB) ip retry := by
  cases retry with
  | none =>
    simp only [Ip.wake_deferred, Host.identification_wake, lift, bind_ok, Machines.call_time_eq,
      Std.uncurry_apply_pair]
  | some retry =>
    simp only [Ip.wake_deferred, Host.identification_wake]
    cases retry <;> simp only [bind_ok, Std.uncurry_apply_pair]

theorem reassembly_timeout_keeps_wake (i : iface.InterfaceOf R MB) (ms : U64) :
    Stack.lower_wake (withReassemblyTimeout i ms).stack = Stack.lower_wake i.stack := by
  unfold Stack.lower_wake
  congr 1
  funext link
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake
  simp only [wake_deferred_keeps, Host.identification_wake]

/-- The IPv4 identification hold is the timeout or 120 seconds, whichever is longer. -/
theorem reassembly_timeout_identification (i : iface.InterfaceOf R MB) (ms : U64) :
    ∃ hold : U64, hold.val = max ms.val 120000 ∧
      Host.identification_lifetime (ipMem R MB) (withReassemblyTimeout i ms).stack.ip.host =
        ok hold := by
  unfold Host.identification_lifetime
  by_cases longer : ms > 120000#u64
  · refine ⟨ms, ?_, by simp only [longer, ↓reduceIte]⟩
    have : 120000 < ms.val := longer
    omega
  · refine ⟨120000#u64, ?_, by simp only [longer, ↓reduceIte]⟩
    have : ¬ 120000 < ms.val := longer
    change 120000 = _
    omega

/-- The stack's reassembly table. -/
abbrev StackReasm (R MB : Usize) :=
  reasm.Reassembly (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
    (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
    (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
    (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize)

/-- The deadline a newly gathered datagram gets, from the timeout its caller passes. IPv4 passes
the stored timeout, IPv6 the constant `v6.REASSEMBLY_MS`. -/
theorem reassembly_open_deadline {r after : StackReasm R MB}
    {key : reasm.Key} {now ms : U64} {idx : Usize}
    (ran : reasm.Reassembly.open (ipMem R MB) r key now ms = ok (idx, after))
    (opened : idx ≠ after.count) :
    ∃ slot, after.slots.val[idx.val]? = some slot ∧ slot.key = key ∧ slot.first = now ∧
      slot.deadline.val = min (now.val + ms.val) U64.max := by
  unfold reasm.Reassembly.open at ran
  simp only [lift, bind_ok] at ran
  split at ran
  · cases Library.ok_inj ran; exact absurd rfl opened
  · obtain ⟨free, _, ran⟩ := Library.bind_ok_inv ran
    split at ran
    · cases Library.ok_inj ran; exact absurd rfl opened
    · obtain ⟨⟨rows, back⟩, borrowed, ran⟩ := Library.bind_ok_inv ran
      rw [LinkLayerState.array_as_mut_eq] at borrowed
      cases Library.ok_inj borrowed
      obtain ⟨⟨old, put⟩, index, ran⟩ := Library.bind_ok_inv ran
      obtain ⟨inside, _, written⟩ := LinkLayerResCap.slice_index_mut_ok_bounds r.slots free old put index
      obtain ⟨wake, _, ran⟩ := Library.bind_ok_inv ran
      have deadline : (core.num.U64.saturating_add now ms).val = min (now.val + ms.val) U64.max := by
        rw [Library.u64_saturating_add_val, Nat.min_comm]
      split at ran <;>
      · cases Library.ok_inj ran
        exact ⟨_, (congrArg (·[idx.val]?) (written _)).trans (List.getElem?_set_self inside),
          rfl, rfl, deadline⟩

theorem reassembly_v6_constant : v6.REASSEMBLY_MS = 60000#u64 := by
  unfold v6.REASSEMBLY_MS; rfl

end StackGlue.Poll
