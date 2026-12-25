import FictionetStack
import Library
import CallTime
import StackProofs.Effect.Tx.Memory
import StackProofs.Top.Glue.PollNativeIpCompletes
import StackProofs.Lemmas.StackMemory
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.ResCap.Helpers

/-! The IPv4 reassembly timeout an interface holds. Datagrams already gathering, the reassembly
wake and the IPv4 identification reservations keep their deadlines when it changes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- `i` with the IPv4 reassembly timeout `ms` and everything else kept. -/
abbrev withReassemblyTimeout (i : iface.InterfaceOf R MB) (ms : U64) : iface.InterfaceOf R MB :=
  { i with stack := { i.stack with ip := { i.stack.ip with host := { i.stack.ip.host with
      config := { i.stack.ip.host.config with reassembly_timeout_ms := ms } } } } }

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
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake Ip.wake_timers
  simp only [wake_deferred_keeps, Host.identification_wake, Host.route_end]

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
