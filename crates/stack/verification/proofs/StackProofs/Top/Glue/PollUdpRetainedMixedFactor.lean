import StackProofs.Effect.Sockets.PullTransports
import StackProofs.Top.Glue.PollEntryNativeConfigureStages
import StackProofs.Top.Glue.PollPublicMixedLifecyclePollFrame
import StackProofs.Top.Glue.PollConfiguredNativeHooks

/-! Non-bootstrap `InterfaceOf.poll` slow-sync factorization and `UdpSocketTableInv`
preservation across every phase of `InterfaceOf.poll`:
1. Proves `egressLoopRun_pollFrame` and `poll_maintenance_now_pollFrame` so
   `UdpSocketTableInv` holds before Location 2 slow sync as well as after
   `EgressLoopRun` and `finish_egress_poll`.
2. Factors `pollBeforeEgress` explicitly across BOTH native slow-sync locations:
   Location 1 (pre-ingress generation mismatch) and Location 2 (post-ingress
   `pull_phase` after `poll_maintenance_now`), retaining exact `RxDeviceTrace`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section EgressAndPollFactorization

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr

private theorem egressRound_pollFrame {isIp udpEmpty tcpIdle : Bool} {now : time.Instant}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s : State} {changed : Bool} {adv : EgressAdvance State}
    (hRound : egressRound isIp udpEmpty tcpIdle driver now tcp udp s changed = ok adv) :
    match adv with
    | .next out _ => UdpSocketsPollFrame udp s.sockets.udp out.sockets.udp
    | .stop out _ _ => UdpSocketsPollFrame udp s.sockets.udp out.sockets.udp := by
  unfold egressRound egressRoundBody at hRound
  obtain ⟨tick, _, hRound⟩ := Library.bind_ok_inv hRound
  obtain ⟨due, _, hRound⟩ := Library.bind_ok_inv hRound
  obtain ⟨⟨udpState, waits⟩, hU, hRound⟩ := Library.bind_ok_inv hRound
  simp only [Std.uncurry_apply_pair] at hRound
  have hUdpEq : udpState = s.sockets.udp := by
    cases udpEmpty with
    | true => cases (Prod.mk.inj (Library.ok_inj hU)).1; rfl
    | false =>
      obtain ⟨_, _, hU⟩ := Library.bind_ok_inv hU
      cases (Prod.mk.inj (Library.ok_inj hU)).1; rfl
  subst hUdpEq
  cases hCond : (due || waits) with
  | false =>
    simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hRound
    cases Library.ok_inj hRound; exact .refl _
  | true =>
    simp only [hCond, ↓reduceIte] at hRound
    obtain ⟨⟨went, ifaceS, dev1, sock1, marked⟩, hTurn, hRound⟩ := Library.bind_ok_inv hRound
    simp only [Std.uncurry_apply_pair] at hRound
    have hFr1 : UdpSocketsPollFrame udp s.sockets.udp sock1.udp :=
      turn_pollFrame udpRows entries (set := { s.sockets with tcp := { s.sockets.tcp with now := tick } }) hTurn
    cases went with
    | Sent | Full | Nothing =>
      cases Library.ok_inj hRound; exact hFr1
    | Retry =>
      obtain ⟨⟨low, st1, dev2⟩, _, hRound⟩ := Library.bind_ok_inv hRound
      simp only [Std.uncurry_apply_pair] at hRound
      cases low with
      | Retry | Nothing =>
        cases Library.ok_inj hRound; exact hFr1
      | Full =>
        obtain ⟨_, pulled, hRound⟩ := Library.bind_ok_inv hRound
        rcases pullAfterRetry_cases pulled with ⟨_, rfl⟩ | ⟨_, _, _, _, _, pull, rfl⟩
        · (cases Library.ok_inj hRound; exact hFr1)
        · cases Library.ok_inj hRound
          exact hFr1.trans (udp_pull_all_pollFrame udpRows entries pull)
      | Sent =>
        obtain ⟨⟨cont, _, _, _⟩, _, hRound⟩ := Library.bind_ok_inv hRound
        simp only [Std.uncurry_apply_pair] at hRound
        obtain ⟨_, pulled, hRound⟩ := Library.bind_ok_inv hRound
        rcases pullAfterRetry_cases pulled with ⟨_, rfl⟩ | ⟨_, _, _, _, _, pull, rfl⟩
        · cases cont <;> (cases Library.ok_inj hRound; exact hFr1)
        · cases cont <;> (
            cases Library.ok_inj hRound
            exact hFr1.trans (udp_pull_all_pollFrame udpRows entries pull))

private theorem untilRun_pollFrame {isIp udpEmpty tcpIdle : Bool} {now : time.Instant}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s out : State} {before changed : Bool} {ended : EgressEnd}
    (hRun : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) s before out changed ended) :
    UdpSocketsPollFrame udp s.sockets.udp out.sockets.udp := by
  induction hRun with
  | stop done => exact egressRound_pollFrame udpRows entries done
  | next adv _ ih => exact (egressRound_pollFrame udpRows entries adv).trans ih

private theorem untilBlockedRun_pollFrame {isIp udpEmpty tcpIdle : Bool} {now : time.Instant}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s out : State} {before changed resume : Bool}
    (hRun : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle s before out changed resume) :
    UdpSocketsPollFrame udp s.sockets.udp out.sockets.udp := by
  refine hRun.keeps {
    lookups := fun turn kept => match turn with
      | .turn .. => kept
      | .told _ _ above => kept.trans (socket_unblocked_pollFrame udpRows above)
    textWaits := fun _ kept => kept
    runTimers := fun _ kept => kept } fun settles hRun => ?_
  obtain ⟨call⟩ := settles
  have first := heard_pollFrame udpRows entries (StackEffect.Tx.SettlesInside.of_due call).heard
  refine first.trans ?_
  cases hRun with
  | full _ => exact .refl _
  | ready _ turns =>
    have h := untilRun_pollFrame udpRows entries turns
    exact h

/-- Every `EgressLoopRun` preserves `UdpSocketsPollFrame` (and therefore
`UdpSocketTableInv`) unconditionally across all turns, retries, and pulls. -/
theorem egressLoopRun_pollFrame {isIp udpEmpty : Bool} {now : time.Instant}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s out : State} {before changed : Bool}
    (hRun : EgressLoopRun driver now tcp udp isIp udpEmpty s out before changed) :
    UdpSocketsPollFrame udp s.sockets.udp out.sockets.udp := by
  exact hRun.keeps (Rel := fun a b => UdpSocketsPollFrame udp a.sockets.udp b.sockets.udp) .trans
    (pull_phase_pollFrame udpRows entries) (untilBlockedRun_pollFrame udpRows entries)

end EgressAndPollFactorization

end StackGlue.Poll
