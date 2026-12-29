import StackProofs.Top.Glue.PollEgressFrameLower
import StackProofs.Top.Glue.PollReceivePrepPull

/-! # A pull phase keeps the two clocks and Link's due time -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

private theorem poll_maintenance_keeps_due {st st' : stackOn! lm im} {before after : Socks} {changed : Bool}
    (run : Stack.poll_maintenance_now lm.mem im.mem (socketUpper tcp udp) st before = ok (changed, st', after)) :
    st'.last_now = st.last_now ∧ (StackDueOk st → StackDueOk st') := by
  rw [poll_maintenance_now_eq] at run
  obtain ⟨⟨lower, _⟩, drain, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, synced⟩, sync, run⟩ := Library.bind_ok_inv run
  obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj run)
  have low : lower.last_now = st.last_now ∧ (StackDueOk st → StackDueOk lower) := by
    split at drain
    · unfold Stack.drain_link_up at drain
      obtain ⟨_, -, drain⟩ := Library.bind_ok_inv drain
      obtain ⟨_, due, drain⟩ := Library.bind_ok_inv drain
      obtain ⟨rfl, -⟩ := Library.ok_pair_inj drain
      exact ⟨(sync_link_due_preserves due).1, fun _ => (sync_link_due_preserves due).2⟩
    · obtain ⟨rfl, -⟩ := Library.ok_pair_inj drain
      exact ⟨rfl, id⟩
  unfold Stack.sync6 at sync
  obtain ⟨_, -, sync⟩ := Library.bind_ok_inv sync
  split at sync
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj sync
    exact low
  · obtain ⟨_, copy, sync⟩ := Library.bind_ok_inv sync
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj sync
    obtain ⟨link, _, _, clock, due, _⟩ := copied_preserves_layers copy
    exact ⟨clock.trans low.1, fun ok => by rw [StackDueOk, due, link]; exact low.2 ok⟩

theorem pull_phase_keeps_due {s s' : ifaceOn! lm im} {before after : Socks} {quiet : Bool}
    (run : iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp s before = ok (quiet, s', after)) :
    s'.now = s.now ∧ s'.stack.last_now = s.stack.last_now ∧ (StackDueOk s.stack → StackDueOk s'.stack) := by
  unfold iface.InterfaceOf.pull_phase at run
  obtain ⟨⟨changed, _, _⟩, maintain, run⟩ := Library.bind_ok_inv run
  have kept := poll_maintenance_keeps_due maintain
  simp only [Std.uncurry_apply_pair] at run
  cases changed with
  | false =>
    obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj run)
    exact ⟨rfl, kept⟩
  | true =>
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨needs, -, run⟩ := Library.bind_ok_inv run
    cases needs with
    | false =>
      obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj run)
      exact ⟨rfl, kept⟩
    | true =>
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨-, rfl, -⟩ := Prod.mk.inj (Library.ok_inj run)
      exact ⟨rfl, kept⟩

end StackGlue.Poll
