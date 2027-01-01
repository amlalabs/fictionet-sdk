import StackProofs.Effect.Sockets.PullTransports
import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeTurns
import StackProofs.Top.Glue.PollEgressPhase
import StackProofs.Top.Glue.PollReceiveUpperEffects

/-! # The pull phase and the egress loop keep every UDP reservation -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open UdpLayerSim UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local macro "pop" h:ident : tactic => `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState lm im D TM UM TE UE B G C O U P Rows Addr

theorem udpPullPhase_aged (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {s s' : ifaceOn! lm im} {before after : Socks} {quiet : Bool}
    (run : iface.InterfaceOf.pull_phase lm.mem im.mem tcp udp s before = ok (quiet, s', after)) :
    UdpTableAged udp before.udp after.udp := by
  have drain : ∀ {start ip out tick} {b : Socks},
      StackEffect.DrainRun (lm := lm) (im := im) (socketUpper tcp udp) tick start ip b out →
      UdpTableAged udp b.udp out.2.2.udp := by
    intro start ip out tick b run
    induction run with
    | stop => exact .refl _
    | taken _ told _ ih => exact (udpSocketUnblocked_aged storage told).trans ih
    | @up _ _ _ _ _ _ _ _ _ failure _ _ _ _ handed told _ ih =>
      have first := match failure, handed with
        | none, h => by cases Library.ok_inj h; exact UdpTableAged.refl _
        | some _, h => udpSocketFailedV6_aged storage entriesLaw h
      exact (first.trans (udpSocketUnblocked_aged storage told)).trans ih
  have maintain : ∀ {changed} {st : stackOn! lm im} {mid : Socks},
      Stack.poll_maintenance_now lm.mem im.mem (socketUpper tcp udp) s.stack before = ok (changed, st, mid) →
      UdpTableAged udp before.udp mid.udp := by
    intro changed st mid run
    rw [poll_maintenance_now_eq] at run
    obtain ⟨⟨_, m1⟩, drained, run⟩ := Library.bind_ok_inv run
    obtain ⟨m2, pulled, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have same_ := Library.ok_inj run
    simp only [Prod.mk.injEq] at same_
    obtain ⟨_, _, rfl⟩ := same_
    have first : UdpTableAged udp before.udp m1.udp := by
      split at drained
      · unfold Stack.drain_link_up at drained
        obtain ⟨⟨l, i, last⟩, ran, drained⟩ := Library.bind_ok_inv drained
        pop drained; cases (Library.ok_pair_inj drained).2
        exact drain
          ((StackEffect.drain_link_up_loop_iff (socketUpper tcp udp) s.stack.link s.stack.ip before s.stack.last_now (l, i, m1)).1 ran)
      · cases (Library.ok_pair_inj drained).2; exact .refl _
    obtain ⟨_, reports, rest⟩ := StackEffect.socketSet_pull_transports_iff.mp pulled
    obtain ⟨_, _, _, rfl⟩ := StackEffect.socketSet_pull_tcp_iff.mp reports
    rcases rest with ⟨_, _, rfl⟩ | ⟨_, _, _, all, rfl⟩
    · exact first
    · exact first.trans (udpPullAll_aged storage entriesLaw all)
  have native := run
  unfold iface.InterfaceOf.pull_phase at native
  obtain ⟨⟨changed, stack, mid⟩, maintained, _⟩ := Library.bind_ok_inv native
  have first := maintain maintained
  rw [pull_phase_eq tcp udp s before maintained] at run
  cases changed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
    obtain ⟨_, _, rfl⟩ := run; exact first
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨needs, -, run⟩ := Library.bind_ok_inv run
    cases needs with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
      obtain ⟨_, _, rfl⟩ := run; exact first
    | true =>
      simp only [↓reduceIte] at run
      obtain ⟨_, synced, run⟩ := Library.bind_ok_inv run
      simp only [ok.injEq, Prod.mk.injEq] at run
      obtain ⟨_, _, rfl⟩ := run
      exact first.trans (udpSyncSlow_aged storage synced)

variable {driver : device.Device D} {now : fictionet_core.Time}

/-- What the scheduler's next action left. -/
def egressAdvanceState : EgressAdvance State → State
  | .next out _ => out
  | .stop out _ _ => out

private theorem egress_round_aged {isIp udpEmpty tcpIdle : Bool} (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {s : State} {changed : Bool} {adv : EgressAdvance State}
    (ran : egressRound isIp udpEmpty tcpIdle driver now tcp udp s changed = ok adv) :
    UdpTableAged udp s.sockets.udp (egressAdvanceState adv).sockets.udp := by
  unfold egressRound egressRoundBody at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨due, _, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨udpState, waits⟩, kept, ran⟩ := Library.bind_ok_inv ran
  simp only [Std.uncurry_apply_pair] at ran
  obtain rfl : udpState = s.sockets.udp := by
    split at kept
    · exact (Library.ok_pair_inj kept).1.symm
    · pop kept; exact (Library.ok_pair_inj kept).1.symm
  by_cases act : (due || waits) = true
  · rw [ite_eq_left act] at ran
    obtain ⟨⟨went, iface1, dev1, ss1, marked1⟩, turned, ran⟩ := Library.bind_ok_inv ran
    simp only [Std.uncurry_apply_pair] at ran
    have first := udpTurn_aged storage entriesLaw turned
    cases went with
    | Sent | Full | Nothing => cases Library.ok_inj ran; exact first
    | Retry =>
      obtain ⟨⟨lower, st2, dev2⟩, _, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      cases lower with
      | Retry | Nothing => cases Library.ok_inj ran; exact first
      | Full =>
        obtain ⟨_, pulled, ran⟩ := Library.bind_ok_inv ran
        rcases pullAfterRetry_cases pulled with ⟨_, rfl⟩ | ⟨_, _, _, _, _, pull, rfl⟩
        · (cases Library.ok_inj ran; exact first)
        · (cases Library.ok_inj ran; exact first.trans (udpPullAll_aged storage entriesLaw pull))
      | Sent =>
        obtain ⟨⟨continues, iface3, dev3, marked3⟩, _, ran⟩ := Library.bind_ok_inv ran
        simp only [Std.uncurry_apply_pair] at ran
        obtain ⟨_, pulled, ran⟩ := Library.bind_ok_inv ran
        rcases pullAfterRetry_cases pulled with ⟨_, rfl⟩ | ⟨_, _, _, _, _, pull, rfl⟩
        · cases continues <;> (cases Library.ok_inj ran; exact first)
        · cases continues <;> (cases Library.ok_inj ran; exact first.trans (udpPullAll_aged storage entriesLaw pull))
  · rw [ite_eq_right act] at ran
    cases Library.ok_inj ran; exact .refl _

private theorem until_blocked_aged {isIp udpEmpty tcpIdle : Bool} (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {start out : State} {before changed resume : Bool}
    (run : PhaseRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume) :
    UdpTableAged udp start.sockets.udp out.sockets.udp := by
  refine run.keeps ⟨fun turn kept => ?_, fun _ kept => kept, fun _ kept => kept⟩ fun settles run => ?_
  · cases turn with
    | turn _ => exact kept
    | told _ _ above => exact kept.trans (udpSocketUnblocked_aged storage above)
  obtain ⟨call⟩ := settles
  refine .trans (udpReceiveUpper_aged storage entriesLaw (StackEffect.Tx.SettlesInside.of_due call).heard) ?_
  cases run with
  | full => exact .refl _
  | ready _ turns =>
    have rounds : ∀ {a b : State} {m c : Bool} {r : EgressEnd},
        UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) a m b c r →
        UdpTableAged udp a.sockets.udp b.sockets.udp := by
      intro a b m c r run
      induction run with
      | stop ran => exact egress_round_aged storage entriesLaw ran
      | next ran _ ih => exact (egress_round_aged storage entriesLaw ran).trans ih
    have whole := rounds turns
    exact whole

/-- The whole egress loop, resumed as often as it asks. -/
theorem udpEgressLoop_aged {isIp udpEmpty : Bool} (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {start out : State}
    {before changed : Bool} (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed) :
    UdpTableAged udp start.sockets.udp out.sockets.udp :=
  run.keeps (Rel := fun a b => UdpTableAged udp a.sockets.udp b.sockets.udp) .trans
    (udpPullPhase_aged storage entriesLaw)
    (until_blocked_aged storage entriesLaw)

end StackGlue.Poll
