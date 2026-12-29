import StackProofs.Acceptance.OnMemory
import LinkLayer.Top.HeaderNever
import StackProofs.Top.Glue.PathWaits6
import StackProofs.Top.Glue.PathsWaitSockets
import StackProofs.Top.Glue.PollEndWakeRound
import StackProofs.Top.Glue.PollEntryIpAdmittedClockSpec
import StackProofs.Top.Glue.PollRankTcp
import StackProofs.Top.Glue.PollTcpEgressSpecCore
import StackProofs.Top.Glue.PollTcpFullOperations
import StackProofs.Top.Glue.PollTcpRetryOperations
import StackProofs.Top.Glue.PollTcpStepCalls
import StackProofs.Top.Glue.ResetWaits
import StackProofs.Top.Glue.TransportProtocolNumbers

/-! # The paths of the segments TCP put off still wait

`PathsMayWait`: every segment that TCP put off, and that it has not offered again since the clock of the stack moved, is on
a path that waits for the next hop it has then, or has none. `PathsWait` says also that TCP put off nothing at an earlier
time that it has not seen pass: so it is once TCP was asked for its reports at the clock of the stack.

`PathsWait.tcp_step` is TCP's step: a segment that the layers below do not take is put off, and its path waits from then on. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_tcp (Owed)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- A segment between the addresses `network` waits for the hop it had at `t`: the reset `who`, or a connection's, which has to
be for an address that IP carries to. -/
def SegmentWaits {R MB : Usize} (a : stackOn! lm R MB) (t : U64) (who : Option Owed) (network : fictionet_proto_tcp.segment.Network)
    (tos : U8) : Prop :=
  match network with
  | .V4 source destination => (who = none → Away4 destination) → PathWaits4 a t source destination tos
  | .V6 source destination => (who = none → Away6 destination) → PathWaits6 a t source destination

/-- `Q` holds of all that TCP put off up to the clock of the stack, at the time it was put off. -/
def PutOffUpToNow (p : PublicProfile)
    (Q : stackOn! p.link p.R p.MB → U64 → Option Owed → fictionet_proto_tcp.segment.Network → U8 → Prop) (a : stackOn! p.link p.R p.MB) (ss : p.Sockets) : Prop :=
  ∀ t : U64, t.val ≤ a.last_now.val → SegmentsPutOff p t.val (Q a t) ss

/-- A segment put off at the clock of the stack waits, and a reset is still put off by the layers below. -/
def MayWait {p : PublicProfile} (a : stackOn! p.link p.R p.MB) (t : U64) (who : Option Owed) (network : fictionet_proto_tcp.segment.Network)
    (tos : U8) : Prop := t = a.last_now → SegmentWaits a t who network tos ∧ ∀ owed ∈ who, ResetWaits a owed

/-- And none was put off before. -/
def WaitsNow {p : PublicProfile} (a : stackOn! p.link p.R p.MB) (t : U64) (who : Option Owed) (network : fictionet_proto_tcp.segment.Network)
    (tos : U8) : Prop := Machines.callTime a.last_now ≤ t.val ∧ MayWait a t who network tos

abbrev PathsMayWait (p : PublicProfile) := PutOffUpToNow p MayWait
abbrev PathsWait (p : PublicProfile) := PutOffUpToNow p WaitsNow

variable {p : PublicProfile} {a b : stackOn! p.link p.R p.MB} {ss : p.Sockets}

local notation "tcpMem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

theorem SegmentWaits.untold {t : U64} {who network tos} (waits : SegmentWaits a t who network tos)
    (untold : Untold a b) : SegmentWaits b t who network tos := by
  cases network <;> exact fun away => (waits away).untold untold

theorem MayWait.untold {t : U64} {who network tos} (waits : MayWait a t who network tos)
    (untold : Untold a b) : MayWait b t who network tos := fun now_ =>
  (waits (now_.trans untold.clock)).imp (·.untold untold) fun waits owed is => (waits owed is).untold untold

theorem WaitsNow.untold {t : U64} {who network tos} (waits : WaitsNow a t who network tos)
    (untold : Untold a b) : WaitsNow b t who network tos := ⟨untold.clock ▸ waits.1, waits.2.untold untold⟩

theorem PathsWait.untold (waits : PathsWait p a ss) (untold : Untold a b) : PathsWait p b ss :=
  fun t past => (waits t (untold.clock ▸ past)).weaker fun _ _ _ waits => waits.untold untold

private theorem asks4 {source destination : U32} {tos : U8} {who request} (asks : TcpTop.AsksFor who (.V4 source destination) tos request) :
    AsksPath4 source destination tos request :=
  ⟨(asks.four rfl).1, (asks.four rfl).2, asks.tos, asks.lives⟩

private theorem asks6 {source destination : U128} {tos : U8} {who request} (asks : TcpTop.AsksFor who (.V6 source destination) tos request) :
    AsksPath6 source destination request :=
  ⟨(asks.six rfl).1, (asks.six rfl).2, asks.protocol.trans tcp_protocol_number⟩

/-- IP does not carry the segment, and not because it is too large: its path has no hop. -/
private theorem SegmentWaits.no_hop {m : PublicModel p} {i : p.Iface} (at_ : LowerAt m (unlimitedStack i.stack))
    (routes : IpRoutesNow i.stack) {who network tos request} (asks : TcpTop.AsksFor who network tos request) {answer ip}
    (ran : (ipTakes p.R p.MB).LayerInst.header i.stack.ip request = ok (answer, ip))
    (carried : answer ≠ .Never .Arguments ∨ who = none) (no : ∀ header, answer ≠ .Now header)
    (small : ∀ most, answer ≠ .Never (.TooLarge most)) : SegmentWaits i.stack i.stack.last_now who network tos := by
  cases network with
  | V4 => exact fun away => .no_hop at_ routes (asks4 asks) ran (carried.imp_right away) no small
  | V6 => exact fun away => .no_hop at_ routes (asks6 asks) ran (carried.imp_right away) no small

/-- **One step of TCP**, where Link and IP have nothing more to send. -/
theorem PathsWait.tcp_step {s after : p.State} {isIp : Bool} {now : time.Instant} {went : iface.Went}
    (here : PublicTurnState p isIp s) (none_ : LinkLayerForm.NoneDue s.ifaceState.stack.link s.ifaceState.stack.last_now)
    (routes : IpRoutesNow s.ifaceState.stack) (waits : PathsWait p s.ifaceState.stack s.sockets)
    (ran : iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (went, after.toTuple)) : PathsWait p after.ifaceState.stack after.sockets := by
  intro t past
  obtain ⟨m, there, turn⟩ := here
  have live : TcpLive tcpMem p.storage.tcpLayer _ _ _ _ s.sockets.tcp.host :=
    have ⟨_, _, top, _⟩ := (there.tcpLive turn.synced).1
    ⟨_, _, top⟩
  have laws := p.storage.tcpLayer
  have untold : Untold s.ifaceState.stack after.ifaceState.stack := .tcp_step there.lower.ready ran
  have later := waits.untold untold t past
  have fresh (at_ : Machines.callTime s.ifaceState.stack.last_now ≤ t.val) {who network tos}
      (waits : SegmentWaits after.ifaceState.stack s.ifaceState.stack.last_now who network tos)
      (below : ∀ owed ∈ who, ResetWaits after.ifaceState.stack owed) : WaitsNow after.ifaceState.stack t who network tos :=
    have now_ : t = s.ifaceState.stack.last_now :=
      UScalar.eq_of_val_eq (Nat.le_antisymm (untold.clock ▸ past) (callTime_eq_val_of_lt_max routes.1 ▸ at_))
    ⟨untold.clock ▸ at_, fun _ => ⟨now_ ▸ waits, below⟩⟩
  have prepared {offer host} (prepare : (tcpLayer tcpMem).prepare s.sockets.tcp.host s.ifaceState.stack.last_now =
      ok (offer, host)) : TcpTop.PutOffOnly tcpMem t.val (WaitsNow after.ifaceState.stack t) host :=
    TcpTop.PutOffOnly.prepare laws later prepare
  -- What TCP offered, and what it asked IP for.
  have offered {header host} (prepare : (tcpLayer tcpMem).prepare s.sockets.tcp.host s.ifaceState.stack.last_now =
      ok (some header, host)) : ∃ who network tos, TcpTop.Offers tcpMem s.ifaceState.stack.last_now who network tos host ∧
        TcpTop.AsksFor who network tos header.requested := by
    obtain ⟨⟨_, _, before⟩, _, _, next⟩ := And.intro live (tcp_prepare_some_egressWork_le live prepare).2
    exact TcpTop.prepare_offers before.toRel next.toRel (prepared prepare).plain prepare
  -- A reset that the layers below put off now.
  have reset {request} (waits : ReplyWaitsBelow s.ifaceState.stack request) {owed} (asks : TcpTop.OwedRequest owed request) :
      ResetWaits after.ifaceState.stack owed :=
    .untold ((Nat.eq_zero_or_pos _).symm.imp_right fun told =>
      ⟨_, ⟨⟨m, turn.ready.lowerAt⟩, routes, request, asks, waits⟩, .start there.lower none_ told⟩) untold
  -- IP does not carry it.
  have ip_refused {header host why last ip}
      (prepare : (tcpLayer tcpMem).prepare s.sockets.tcp.host s.ifaceState.stack.last_now = ok (some header, host))
      (never : (ipTakes p.R p.MB).LayerInst.header s.ifaceState.stack.ip header.requested = ok (.Never why, ip))
      (unsent : (tcpLayer tcpMem).unsent host s.ifaceState.stack.last_now why = ok last) :
      TcpTop.PutOffOnly tcpMem t.val (WaitsNow after.ifaceState.stack t) last := by
    obtain ⟨_, _, _, offers, asks⟩ := offered prepare
    refine TcpTop.PutOffOnly.unsent laws (prepared prepare) offers (fun why at_ row => ?_) unsent
    subst row
    exact fresh at_ ((SegmentWaits.no_hop turn.ready.lowerAt routes asks never (.inr rfl) nofun
      (fun _ is => by rcases why with rfl | rfl <;> cases is)).untold untold) nofun
  have unsent {header host why last}
      (prepare : (tcpLayer tcpMem).prepare s.sockets.tcp.host s.ifaceState.stack.last_now = ok (some header, host))
      (other : why = .LocalNetwork ∨ ∃ most, why = .TooLarge most)
      (unsent : (tcpLayer tcpMem).unsent host s.ifaceState.stack.last_now why = ok last) :
      TcpTop.PutOffOnly tcpMem t.val (WaitsNow after.ifaceState.stack t) last := by
    obtain ⟨_, _, _, offers, -⟩ := offered prepare
    exact TcpTop.PutOffOnly.unsent laws (prepared prepare) offers
      (fun why => by rcases other with rfl | ⟨_, rfl⟩ <;> rcases why with is | is <;> cases is) unsent
  -- The segment has to wait for a lookup.
  have put_off {header host token marked last}
      (prepare : (tcpLayer tcpMem).prepare s.sockets.tcp.host s.ifaceState.stack.last_now = ok (some header, host))
      (told : (match (generalizing := false) token with
        | none => ok host
        | some hop => (tcpLayer tcpMem).waiting_for_v6 host hop) = ok marked)
      (deferred : (tcpLayer tcpMem).deferred marked s.ifaceState.stack.last_now = ok last)
      (same : after.sockets = { s.sockets with tcp := { s.sockets.tcp with host := last } })
      (below : ReplyWaitsBelow s.ifaceState.stack header.requested)
      (waits : ∀ {who network tos}, TcpTop.AsksFor who network tos header.requested →
        SegmentWaits after.ifaceState.stack s.ifaceState.stack.last_now who network tos) :
      SegmentsPutOff p t.val (WaitsNow after.ifaceState.stack t) after.sockets := by
    obtain ⟨_, _, _, offers, asks⟩ := offered prepare
    have waits (at_ : Machines.callTime s.ifaceState.stack.last_now ≤ t.val) :=
      fresh at_ (waits asks) fun owed is => reset below (asks.reset owed is)
    unfold SegmentsPutOff
    rw [same]
    cases token with
    | none =>
      cases Library.ok_inj told
      exact TcpTop.PutOffOnly.deferred laws (prepared prepare) offers waits deferred
    | some =>
      exact TcpTop.PutOffOnly.deferred laws (TcpTop.PutOffOnly.waiting_for_v6 laws (prepared prepare) told)
        (offers.waiting laws told) waits deferred
  unfold SegmentsPutOff
  cases went with
  | Sent =>
    have sent {header host} (prepare : (tcpLayer tcpMem).prepare s.sockets.tcp.host s.ifaceState.stack.last_now =
        ok (some header, host)) (wrote : after.sockets.tcp.host = host ∨ ∃ now room out,
          (tcpLayer tcpMem).emit host now room = ok (after.sockets.tcp.host, out)) :
        SegmentsPutOff p t.val (WaitsNow after.ifaceState.stack t) after.sockets := by
      rcases wrote with same | ⟨_, _, _, wrote⟩
      · unfold SegmentsPutOff; rw [same]; exact prepared prepare
      · obtain ⟨_, _, _, offers, -⟩ := offered prepare
        exact TcpTop.PutOffOnly.emit laws (prepared prepare) offers wrote
    cases isIp with
    | true =>
      obtain ⟨_, _, _, _, _, _, _, prepare, -, -, -, emit, -⟩ := tcp_ip_step_sent_operations p.driver p.tcp p.udp ran
      exact sent prepare (emit_tcp_ip_host emit)
    | false =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, prepare, -, -, -, -, -, emit, -⟩ :=
        tcp_eth_step_sent_operations p.driver p.tcp p.udp ran
      exact sent prepare (emit_tcp_eth_host emit)
  | Nothing =>
    obtain ⟨-, -, _, prepare, same⟩ := tcp_step_nothing_inv ran
    rw [same]; exact prepared prepare
  | Full =>
    cases tcp_step_full_operations isIp p.driver p.tcp p.udp ran with
    | bareIp _ _ _ _ _ _ _ _ prepare | ethernet _ _ _ _ _ _ _ _ _ _ _ _ _ prepare =>
      rename_i same
      rw [same]; exact prepared prepare
  | Retry =>
    cases tcp_step_retry_operations ran with
    | ipWait prepare later _ deferred _ _ _ same =>
      obtain ⟨_, _, _, offers, asks⟩ := offered prepare
      rw [same]
      refine TcpTop.PutOffOnly.deferred laws (prepared prepare) offers (fun at_ => ?_) deferred
      exact fresh at_ ((SegmentWaits.no_hop turn.ready.lowerAt routes asks later (.inl nofun) nofun nofun).untold untold)
        fun owed is => reset (.inl later) (asks.reset owed is)
    | ipRefused prepare never refused _ _ _ same => rw [same]; exact ip_refused prepare never refused
    | familyDisabled prepare _ _ _ _ _ refused _ _ _ same => rw [same]; exact unsent prepare (.inl rfl) refused
    | ethLinkRefused prepare _ _ _ _ never said refused _ _ _ same =>
      rw [same]
      refine unsent prepare ?_ refused
      unfold tx.transport_refusal at said
      obtain rfl | ⟨_, rfl⟩ := LinkLayerTop.header_never never
      · exact .inl (Library.ok_inj said).symm
      · obtain ⟨_, -, said⟩ := Library.bind_ok_inv said
        obtain ⟨_, -, said⟩ := Library.bind_ok_inv said
        exact .inr ⟨_, (Library.ok_inj said).symm⟩
    | ethLinkWait prepare carried ready _ _ hop asked resolving told deferred stack _ _ same =>
      refine put_off prepare told deferred same (.inr ⟨_, _, ready, carried, hop⟩) fun {_ network _} asks => ?_
      rw [stack]
      obtain ⟨_, want, rfl⟩ | rfl := StackEffect.Tx.ask_ran asked
      · cases network with
        | V4 =>
          exact fun _ => .refused there.lower turn.ready.lowerAt none_ routes (asks4 asks) ready hop want resolving ⟨rfl, rfl⟩
        | V6 =>
          exact fun _ => .refused there.lower turn.ready.lowerAt none_ routes (asks6 asks) ready hop (.inl want) resolving
            ⟨rfl, rfl, rfl⟩
      · cases network with
        | V4 => exact fun _ _ _ _ _ _ => .inr rfl
        | V6 =>
          exact fun _ => .refused there.lower turn.ready.lowerAt none_ routes (asks6 asks) ready hop (.inr ⟨rfl, rfl⟩) resolving
            ⟨rfl, rfl, rfl⟩

#print axioms PathsWait.tcp_step

end StackGlue.Poll
