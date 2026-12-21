import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeTurns
import StackProofs.Top.Glue.PollEgressPhase
import StackProofs.Top.Glue.PollReceiveUpperEffects

/-! # The pull phase and the egress loop keep every UDP reservation -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic => `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "EntriesLaw" udp => SliceLawful (sockets.UdpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst udp) (sockets.UdpMemory.coreconvertAsMutSelf_EntriesSliceUdpEntryInst udp)
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr

theorem udpPullPhase_aged (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {s s' : iface.InterfaceOf R MB} {before after : Socks} {quiet : Bool}
    (run : iface.InterfaceOf.pull_phase tcp udp s before = ok (quiet, s', after)) :
    UdpTableAged udp before.udp after.udp := by
  have drain : ∀ {start ip out tick} {b : Socks},
      StackEffect.DrainRun (R := R) (MB := MB) (socketUpper tcp udp) tick start ip b out →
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
  have maintain : ∀ {changed} {st : Stack R MB} {mid : Socks},
      Stack.poll_maintenance_now (socketUpper tcp udp) s.stack before = ok (changed, st, mid) →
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
    unfold sockets.upper.SocketSet.pull_transports at pulled
    pop pulled; pop pulled; obtain ⟨q, -, pulled⟩ := Library.bind_ok_inv pulled
    cases q with
    | true => cases Library.ok_inj pulled; exact first
    | false =>
      obtain ⟨_, all, pulled⟩ := Library.bind_ok_inv pulled
      cases Library.ok_inj pulled
      exact first.trans (udpPullAll_aged storage entriesLaw all)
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
      exact first.trans (udpSyncSlow_aged storage entriesLaw synced)

variable {driver : device.Device D} {now : time.Instant}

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
    have first := udpTurn_aged storage turned
    cases went with
    | Sent | Nothing | Full => cases Library.ok_inj ran; exact first
    | Retry =>
      obtain ⟨⟨lower, st2, dev2⟩, _, ran⟩ := Library.bind_ok_inv ran
      simp only [Std.uncurry_apply_pair] at ran
      cases lower with
      | Retry | Nothing | Full => cases Library.ok_inj ran; exact first
      | Sent =>
        obtain ⟨⟨continues, iface3, dev3, marked3⟩, _, ran⟩ := Library.bind_ok_inv ran
        simp only [Std.uncurry_apply_pair] at ran
        cases continues with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at ran
          cases Library.ok_inj ran; exact first
        | true =>
          simp only [↓reduceIte] at ran
          obtain ⟨tcpFirst, _, ran⟩ := Library.bind_ok_inv ran
          cases tcpFirst with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at ran
            cases Library.ok_inj ran; exact first
          | true =>
            simp only [↓reduceIte] at ran
            obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
            obtain ⟨_, all, ran⟩ := Library.bind_ok_inv ran
            cases Library.ok_inj ran
            exact first.trans (udpPullAll_aged storage entriesLaw all)
  · rw [ite_eq_right act] at ran
    cases Library.ok_inj ran; exact .refl _

private theorem until_blocked_aged {isIp udpEmpty tcpIdle : Bool} (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp)
    {start out : State} {before changed resume : Bool}
    (run : UntilBlockedRun driver now tcp udp isIp udpEmpty tcpIdle start before out changed resume) :
    UdpTableAged udp start.sockets.udp out.sockets.udp := by
  cases run with
  | full => exact .refl _
  | ready _ turns =>
    have rounds : ∀ {a b : State} {m c r : Bool},
        UntilRun (egressRound isIp udpEmpty tcpIdle driver now tcp udp) a m b c r →
        UdpTableAged udp a.sockets.udp b.sockets.udp := by
      intro a b m c r run
      induction run with
      | stop ran => exact egress_round_aged storage entriesLaw ran
      | next ran _ ih => exact (egress_round_aged storage entriesLaw ran).trans ih
    have whole := rounds turns
    exact whole

private theorem pull_after_retry_aged (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {s : State} {ready : Socks}
    (run : pullAfterRetry udp s = ok ready) : UdpTableAged udp s.sockets.udp ready.udp := by
  unfold pullAfterRetry at run
  obtain ⟨tcpFirst, _, run⟩ := Library.bind_ok_inv run
  cases tcpFirst with
  | false => cases Library.ok_inj run; exact .refl _
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, all, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact udpPullAll_aged storage entriesLaw all

/-- The whole egress loop, resumed as often as it asks. -/
theorem udpEgressLoop_aged {isIp udpEmpty : Bool} (storage : UdpStorageLaws (memOf udp)) (entriesLaw : EntriesLaw udp) {start out : State}
    {before changed : Bool} (run : EgressLoopRun driver now tcp udp isIp udpEmpty start out before changed) :
    UdpTableAged udp start.sockets.udp out.sockets.udp := by
  obtain ⟨tcpIdle, mid, resume, _, blocking, tail⟩ := run
  have first := until_blocked_aged storage entriesLaw blocking
  have resumed : ∀ {a b : State}, ResumeRun driver now tcp udp isIp udpEmpty tcpIdle a b →
      UdpTableAged udp a.sockets.udp b.sockets.udp := by
    intro a b run
    induction run with
    | @stop st _ ready _ pulled phase =>
      exact (pull_after_retry_aged storage entriesLaw pulled).trans
        (until_blocked_aged storage entriesLaw (egress_phase_to_run (start := { st with sockets := ready }) phase))
    | @again st _ _ ready _ pulled phase _ ih =>
      exact ((pull_after_retry_aged storage entriesLaw pulled).trans
        (until_blocked_aged storage entriesLaw (egress_phase_to_run (start := { st with sockets := ready }) phase))).trans ih
  cases resume with
  | false => cases tail; exact first
  | true => exact first.trans (resumed tail)

end StackGlue.Poll
