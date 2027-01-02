import StackProofs.Effect.Sockets.UdpPullAll
import StackProofs.Top.Glue.PollEntrySocketSyncReplay
import StackProofs.Top.Glue.PollReceiveUpperEffects
import StackProofs.Top.Glue.PollPublicPollJoinPullPhaseNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressGuardedPullAllTransports
import StackProofs.Top.Glue.SocketUdpNotes
import UdpLayer.Top.Pull
import UdpLayer.Top.SendErrorKept

/-! # A pull leaves no UDP refusal behind

The pulls of `pull_all` end with one that hands nothing up, so no SEND error is noted after them.
The same holds after `pull_transports` and after a poll's maintenance. A socket sync pulls nothing and
notes no error. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

theorem pull_all_told {us us' : sockets.udp.UdpSockets UM UE U P Rows Addr} {tick : U64} {handed : Bool}
    (run : sockets.udp.UdpSockets.pull_all udp us tick = ok (handed, us')) : us'.udp.send_error = none := by
  obtain ⟨_, _, taken⟩ := StackEffect.udpSockets_pull_all_taken run
  obtain ⟨_, last⟩ := taken.ends
  obtain ⟨p, pull, silent, _⟩ := pull_once_inv last
  cases p with
  | Nothing => exact (UdpLayerTop.udp_pull_nothing_no_error _ pull).2
  | Taken | Up _ => cases silent

theorem pull_transports_told {before after : Socks} {tick : U64}
    (run : sockets.upper.SocketSet.pull_transports tcp udp before tick = ok after) : after.udp.udp.send_error = none := by
  obtain ⟨_, _, _, _, calls⟩ := socket_pull_transports_calls run
  generalize after.udp_quiet = quiet at calls
  cases calls with
  | quiet idle _ => exact idle
  | drained pulled _ => exact pull_all_told pulled

theorem sync_sockets_slow_keeps_send_error {s : ifaceOn! lm im} {before after : Socks}
    (run : iface.InterfaceOf.sync_sockets_slow lm.mem im.mem tcp udp s before = ok after) :
    after.udp.udp.send_error = before.udp.udp.send_error := by
  obtain ⟨_, uChecked, tMtu, steps⟩ := sync_sockets_slow_factor run
  have pair := steps.unblocked .First .First .First
  change (do
    let t ← (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unblocked tMtu
    let u ← (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unblocked uChecked
    ok (⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, .First, .First, .First⟩ :
      TransportPair TM UM B G C O U P Rows Addr)) = _ at pair
  obtain ⟨_, _, pair⟩ := Library.bind_ok_inv pair
  obtain ⟨last, unblocked, pair⟩ := Library.bind_ok_inv pair
  obtain rfl : last = after.udp.udp :=
    congrArg (fun p : TransportPair TM UM B G C O U P Rows Addr => p.second) (Library.ok_inj pair)
  have checked := UdpLayerTop.check_sources_keeps_send_error _ steps.checkSources
  exact (UdpLayerTop.unblocked_keeps_send_error _ unblocked).trans checked

theorem udp_unblock_told {us us' : sockets.udp.UdpSockets UM UE U P Rows Addr}
    (run : sockets.udp.UdpSockets.unblock udp us = ok us') : us'.udp.send_error = us.udp.send_error := by
  unfold sockets.udp.UdpSockets.unblock sockets.udp.UdpSockets.unblock_cold at run
  split at run
  · obtain ⟨_, told, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact UdpLayerTop.unblocked_keeps_send_error _ told
  · cases Library.ok_inj run; rfl

/-- What the sockets hear of a packet notes no refusal of a send. -/
theorem heard_told {before after : Socks} {tick : U64} (run : ReceiveUpperRun (socketUpper tcp udp) tick before after) :
    after.udp.udp.send_error = before.udp.udp.send_error := by
  induction run with
  | same => rfl
  | trans _ _ first next => exact next.trans first
  | unblock run =>
    obtain ⟨_, _, -, unblocks, rfl⟩ := StackEffect.socket_unblocked_ran run
    exact udp_unblock_told unblocks
  | learn run =>
    change sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken tcp udp _ = _ at run
    unfold sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken
      fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLearnsTooBig.learned at run
    obtain ⟨⟨first, _⟩, _, run⟩ := Library.bind_ok_inv run
    cases first with
    | some => cases Library.ok_inj run; rfl
    | none =>
      obtain ⟨⟨_, _⟩, taken, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj taken; cases Library.ok_inj run; rfl
  | @arrive ss _ above _ run =>
    have cold : ∀ {u1 : Socks} {tick up answer}, sockets.upper.SocketSet.arrive_udp_cold tcp udp ss tick up = ok (answer, u1) →
        u1.udp.udp.send_error = ss.udp.udp.send_error := by
      intro u1 tick up answer run
      unfold sockets.upper.SocketSet.arrive_udp_cold at run
      obtain ⟨⟨took, _⟩, arrives, run⟩ := Library.bind_ok_inv run
      have kept := UdpLayerTop.arrive_keeps_send_error _ arrives
      cases took with
      | Done | Held | Refused => cases (Library.ok_pair_inj run).2; exact kept
      | Up report =>
        cases report <;> try (cases (Library.ok_pair_inj run).2; exact kept)
        obtain ⟨_, noted, run⟩ := Library.bind_ok_inv run
        cases (Library.ok_pair_inj run).2
        rw [← kept]
        exact congrArg (·.udp.send_error) (note_error_fields noted)
    change sockets.SocketSet.Insts.Fictionet_stackUpper.arrive tcp udp ss _ _ = _ at run
    unfold sockets.SocketSet.Insts.Fictionet_stackUpper.arrive at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨took, _⟩, _, run⟩ := Library.bind_ok_inv run
      cases took <;> (cases (Library.ok_pair_inj run).2; rfl)
    · split at run
      · cases above with
        | ProbeDue => exact cold run
        | Upward above =>
        cases above with
        | Error => exact cold run
        | Transport =>
          unfold sockets.upper.SocketSet.arrive_udp at run
          obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
          simp only [Std.uncurry_apply_pair] at run
          split at run
          · exact cold run
          · obtain ⟨⟨took, _⟩, takes, run⟩ := Library.bind_ok_inv run
            have kept := UdpLayerTop.take_keeps_send_error _ (UdpEffect.take_to_run takes)
            cases took <;> (cases (Library.ok_pair_inj run).2; exact kept)
      · cases (Library.ok_pair_inj run).2; rfl

theorem pull_phase_told {s final : ifaceOn! lm im} {before after : Socks} {quiet : Bool}
    (run : iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp s before = ok (quiet, final, after)) : after.udp.udp.send_error = none := by
  obtain ⟨_, _, _, _, _, calls⟩ := pull_phase_calls run
  have sync := calls.sync
  cases sync with
  | same | current _ => exact pull_transports_told calls.reports
  | synced _ sync => exact (sync_sockets_slow_keeps_send_error sync).trans (pull_transports_told calls.reports)

#print axioms pull_phase_told

end StackGlue.Poll
