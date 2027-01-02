import LinkLayer.Top.BareArrive
import LinkLayer.Top.BareQuiet
import StackProofs.Top.Glue.PollNetTraceIpPartsRan
import StackProofs.Top.Glue.PollPublicPollJoinPullPhaseNative
import StackProofs.Top.Glue.PollRankLowerIp
import StackProofs.Top.Glue.PollReceiveLoopFrame

/-! # A Link on bare IP that has no notice for IP

A received frame leaves such a Link as it was, and a pull phase does not reach IP. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open LinkLayerForm

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

theorem deliver_frame_bare_link {U : Type} (upper : Upper U) {st st' : stackOn! lm im} {u u' : U} {frame : Slice U8}
    (bare : st.link.medium = .Ip) (ran : Stack.deliver_frame lm.mem im.mem upper st u frame = ok (st', u')) : st'.link = st.link := by
  unfold Stack.deliver_frame at ran
  obtain ⟨⟨a, _⟩, arrived, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj (arrived.symm.trans (LinkLayerTop.bare_arrive_eq _ bare _ _))
  obtain ⟨⟨_, _⟩, taken, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, synced, ran⟩ := Library.bind_ok_inv ran
  cases Library.ok_inj ran
  rw [(StackEffect.sync_link_due_frame synced).1]
  cases a with
  | Done =>
    unfold Stack.link_took at taken
    obtain ⟨_, -, taken⟩ := Library.bind_ok_inv taken
    obtain ⟨_, -, taken⟩ := Library.bind_ok_inv taken
    cases Library.ok_inj taken; rfl
  | Up =>
    obtain ⟨⟨refused, _, _⟩, -, taken⟩ := Library.bind_ok_inv taken
    cases refused with
    | none => cases Library.ok_inj taken; rfl
    | some =>
      unfold Stack.ip_refused at taken
      simp only [uncurry_apply_pair] at taken
      rw [LinkEffect.refused_eq, Std.bind_ok] at taken
      obtain ⟨_, -, taken⟩ := Library.bind_ok_inv taken
      cases Library.ok_inj taken; rfl
  | Held => obtain ⟨_, -, taken⟩ := Library.bind_ok_inv taken; cases Library.ok_inj taken; rfl
  | Refused => cases Library.ok_inj taken; rfl

theorem pull_phase_silent {TM UM TE UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
    {udp : sockets.UdpMemory UM UE U P Rows Addr} {start final : ifaceOn! lm im}
    {before after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {idle : Bool} (quiet : BareQuiet start.stack.link)
    (none_ : start.stack.link.owed_up_len = 0#usize)
    (ran : iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp start before = ok (idle, final, after)) :
    final.stack.ip = start.stack.ip ∧ final.stack.last_now = start.stack.last_now ∧
      BareQuiet final.stack.link ∧ final.stack.link.owed_up_len = 0#usize ∧
      final.stack.link.device_mtu = start.stack.link.device_mtu ∧ final.stack.own_last = start.stack.own_last := by
  obtain ⟨drained, copied, _, _, _, calls⟩ := pull_phase_calls ran
  have first : drained.ip = start.stack.ip ∧ drained.last_now = start.stack.last_now ∧
      BareQuiet drained.link ∧ drained.link.owed_up_len = 0#usize ∧
      drained.link.device_mtu = start.stack.link.device_mtu ∧ drained.own_last = start.stack.own_last := by
    cases calls.notices with
    | idle => exact ⟨rfl, rfl, quiet, none_, rfl, rfl⟩
    | drained _ loop synced =>
      rw [StackEffect.sync_link_due_run] at synced
      cases Library.ok_inj synced
      cases loop with
      | stop pull => have ⟨quiet, none_, mtu⟩ := (quiet.pull none_ pull).2; exact ⟨rfl, rfl, quiet, none_, mtu, rfl⟩
      | up pull => cases (quiet.pull none_ pull).1
      | taken pull => cases (quiet.pull none_ pull).1
  have copy := calls.copy
  rw [StackGlue.sync6_readback_eq] at copy
  obtain ⟨_, _, copy⟩ := Library.bind_ok_inv copy
  rw [calls.returned]
  split at copy
  · rw [← (Library.ok_pair_inj copy).2]; exact first
  · obtain ⟨_, copied, copy⟩ := Library.bind_ok_inv copy
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj copy
    obtain ⟨link, ip, -, now, -, -, own, -⟩ := copied_preserves_layers copied
    obtain ⟨ip', now', quiet, none_, mtu, own'⟩ := first
    exact ⟨ip.trans ip', now.trans now', link ▸ quiet, link ▸ none_, link ▸ mtu, own.trans own'⟩

#print axioms deliver_frame_bare_link
#print axioms pull_phase_silent

end StackGlue.Poll
