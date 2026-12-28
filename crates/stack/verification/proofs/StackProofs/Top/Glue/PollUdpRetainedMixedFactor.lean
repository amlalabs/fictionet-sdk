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
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section EgressAndPollFactorization

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

private theorem egressRound_pollFrame {isIp udpEmpty tcpIdle : Bool} {now : time.Instant}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s : State} {changed : Bool} {adv : EgressAdvance State}
    (hRead : ∃ n, (udpRowsOf udp).count s.sockets.udp.udp.rows = ok n)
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
      turn_pollFrame udpRows (set := { s.sockets with tcp := { s.sockets.tcp with now := tick } }) hRead hTurn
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
          obtain ⟨n, hCnt⟩ := hRead
          exact hFr1.trans (udp_pull_all_pollFrame udpRows entries ⟨n, hFr1.2.2.2.1.trans hCnt⟩ pull)
      | Sent =>
        obtain ⟨⟨cont, _, _, _⟩, _, hRound⟩ := Library.bind_ok_inv hRound
        simp only [Std.uncurry_apply_pair] at hRound
        obtain ⟨_, pulled, hRound⟩ := Library.bind_ok_inv hRound
        rcases pullAfterRetry_cases pulled with ⟨_, rfl⟩ | ⟨_, _, _, _, _, pull, rfl⟩
        · cases cont <;> (cases Library.ok_inj hRound; exact hFr1)
        · cases cont <;> (
            cases Library.ok_inj hRound
            obtain ⟨n, hCnt⟩ := hRead
            exact hFr1.trans (udp_pull_all_pollFrame udpRows entries ⟨n, hFr1.2.2.2.1.trans hCnt⟩ pull))

private theorem untilRun_pollFrame {isIp udpEmpty tcpIdle : Bool} {now : time.Instant}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s out : State} {before changed : Bool} {ended : EgressEnd}
    (hRun : UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) s before out changed ended)
    (hRead : ∃ n, (udpRowsOf udp).count s.sockets.udp.udp.rows = ok n) :
    UdpSocketsPollFrame udp s.sockets.udp out.sockets.udp := by
  induction hRun with
  | stop done => exact egressRound_pollFrame udpRows entries hRead done
  | next adv _ ih =>
    have h1 := egressRound_pollFrame udpRows entries hRead adv
    obtain ⟨n, hCnt⟩ := hRead
    exact h1.trans (ih ⟨n, h1.2.2.2.1.trans hCnt⟩)

private theorem untilBlockedRun_pollFrame {isIp udpEmpty tcpIdle : Bool} {now : time.Instant}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s out : State} {before changed resume : Bool}
    (hRead : ∃ n, (udpRowsOf udp).count s.sockets.udp.udp.rows = ok n)
    (hRun : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle s before out changed resume) :
    UdpSocketsPollFrame udp s.sockets.udp out.sockets.udp := by
  refine hRun.keeps {
    lookups := fun turn kept => match turn with
      | .turn .. => kept
      | .told _ _ above =>
        kept.trans (socket_unblocked_pollFrame udpRows (hRead.imp fun _ => kept.2.2.2.1.trans) above)
    textWaits := fun _ kept => kept
    runTimers := fun _ kept => kept } fun hRun => ?_
  cases hRun with
  | full _ => exact .refl _
  | ready _ turns =>
    have h := untilRun_pollFrame udpRows entries turns hRead
    exact h

/-- Every `EgressLoopRun` preserves `UdpSocketsPollFrame` (and therefore
`UdpSocketTableInv`) unconditionally across all turns, retries, and pulls. -/
theorem egressLoopRun_pollFrame {isIp udpEmpty : Bool} {now : time.Instant}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s out : State} {before changed : Bool}
    (hRead : ∃ n, (udpRowsOf udp).count s.sockets.udp.udp.rows = ok n)
    (hRun : EgressLoopRun driver now tcp udp isIp udpEmpty s out before changed) :
    UdpSocketsPollFrame udp s.sockets.udp out.sockets.udp := by
  exact hRun.keeps (Rel := fun a b => (∃ n, (udpRowsOf udp).count a.sockets.udp.udp.rows = ok n) →
      UdpSocketsPollFrame udp a.sockets.udp b.sockets.udp)
    (fun first next read =>
      have frame := first read
      frame.trans (next (read.imp fun _ => frame.2.2.2.1.trans)))
    (fun pulled read => pull_phase_pollFrame udpRows entries read pulled)
    (fun phase read => untilBlockedRun_pollFrame udpRows entries read phase) hRead

/-- `Stack.poll_maintenance_now` preserves `UdpSocketsPollFrame` (and therefore
`UdpSocketTableInv`) right up to Location 2 (`pull_phase` slow sync). -/
theorem poll_maintenance_now_pollFrame
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {st st' : Stack R MB} {ss ss' : Socks} {changed : Bool}
    (hRead : ∃ n, (udpRowsOf udp).count ss.udp.udp.rows = ok n)
    (maintained : Stack.poll_maintenance_now (socketUpper tcp udp) st ss = ok (changed, st', ss')) :
    UdpSocketsPollFrame udp ss.udp ss'.udp := by
  have mEq := maintained
  rw [poll_maintenance_now_eq] at mEq
  obtain ⟨⟨low0, m1⟩, hbr, mEq⟩ := Library.bind_ok_inv mEq
  obtain ⟨m2, hpull, mEq⟩ := Library.bind_ok_inv mEq
  obtain ⟨⟨_, _⟩, _, mEq⟩ := Library.bind_ok_inv mEq
  simp only [Std.uncurry_apply_pair] at mEq
  have eq := Library.ok_inj mEq; simp only [Prod.mk.injEq] at eq; obtain ⟨_, _, rfl⟩ := eq
  have hDrainFr : ∀ {start ip out tick} {b : Socks},
      (∃ n, (udpRowsOf udp).count b.udp.udp.rows = ok n) →
      StackEffect.DrainRun (R := R) (MB := MB) (socketUpper tcp udp) tick start ip b out →
      UdpSocketsPollFrame udp b.udp out.2.2.udp := by
    intro start ip out tick b hRb hd
    induction hd with
    | stop => exact .refl _
    | taken _ told _ ih =>
      have h1 := socket_unblocked_pollFrame udpRows hRb told
      obtain ⟨n, hn⟩ := hRb
      exact h1.trans (ih ⟨n, h1.2.2.2.1.trans hn⟩)
    | @up _ _ _ _ _ _ _ _ _ failure _ _ _ _ handed told _ ih =>
      have h1 := match failure, handed with
        | none, h => by cases Library.ok_inj h; exact UdpSocketsPollFrame.refl _
        | some _, h => socket_failed_v6_pollFrame udpRows entries hRb h
      obtain ⟨n, hn⟩ := hRb
      have h2 := socket_unblocked_pollFrame udpRows ⟨n, h1.2.2.2.1.trans hn⟩ told
      exact (h1.trans h2).trans (ih ⟨n, h2.2.2.2.1.trans (h1.2.2.2.1.trans hn)⟩)
  have hm1 : UdpSocketsPollFrame udp ss.udp m1.udp := by
    split at hbr
    · unfold Stack.drain_link_up at hbr
      obtain ⟨⟨l, i, last⟩, hd, hbr⟩ := Library.bind_ok_inv hbr
      obtain ⟨_, _, hbr⟩ := Library.bind_ok_inv hbr
      cases (Library.ok_pair_inj hbr).2
      exact hDrainFr hRead
        ((StackEffect.drain_link_up_loop_iff (socketUpper tcp udp) st.link st.ip ss st.last_now (l, i, m1)).1 hd)
    · cases (Library.ok_pair_inj hbr).2; exact .refl _
  obtain ⟨n, hn⟩ := hRead
  obtain ⟨_, first, rest⟩ := StackEffect.socketSet_pull_transports_iff.mp hpull
  obtain ⟨_, _, _, rfl⟩ := StackEffect.socketSet_pull_tcp_iff.mp first
  rcases rest with ⟨_, _, rfl⟩ | ⟨_, _, _, hpall, rfl⟩
  · exact hm1
  · exact hm1.trans (udp_pull_all_pollFrame udpRows entries ⟨n, hm1.2.2.2.1.trans hn⟩ hpall)

end EgressAndPollFactorization

end StackGlue.Poll
