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
import TcpLayer.Top.Wake.PutOffSince

/-! # The paths of the segments TCP put off still wait

`PathsWait`: every IPv4 or bare IPv6 segment TCP put off is on a path that waits for the next hop it had then, or had none.
`PathsWait.tcp_step` is TCP's step: a segment that the layers below do not take is put off, and its path waits from then on.

Between two public calls more holds (`PathsRest`): the path waits at every later time too, until Link's ARP timer goes or
a route ends. A poll that sends leaves nothing put off before its own time, so it ends with that (`PathsWait.rests`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackDriven.Prepare (linkTakes ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

/-- A segment between the addresses `network` waits for the hop it had at `t`: a reset, or a connection's, which has to
be for an address that IP carries to. -/
def SegmentWaits {R MB : Usize} (a : Stack R MB) (t : U64) (reset : Bool) (network : fictionet_proto_tcp.segment.Network)
    (tos : U8) : Prop :=
  match network with
  | .V4 source destination => (reset = false → Away4 destination) → PathWaits4 a t source destination tos
  | .V6 source destination => a.link.medium = .Ip → (reset = false → Away6 destination) → PathWaits6 a t source destination

/-- It waits from `t` on, until something below changes by itself. -/
def SegmentRests {R MB : Usize} (a : Stack R MB) (t : U64) (reset : Bool) (network : fictionet_proto_tcp.segment.Network)
    (tos : U8) : Prop :=
  ∀ u : U64, t.val ≤ u.val → u = t ∨ LowerRests a u → SegmentWaits a u reset network tos

/-- `Q` holds of all that TCP put off up to the clock of the stack, at the time it was put off. -/
def PutOffUpToNow (p : PublicProfile)
    (Q : Stack p.R p.MB → U64 → Bool → fictionet_proto_tcp.segment.Network → U8 → Prop) (a : Stack p.R p.MB) (ss : p.Sockets) : Prop :=
  ∀ t : U64, t.val ≤ a.last_now.val → SegmentsPutOff p t.val (Q a t) ss

abbrev PathsWait (p : PublicProfile) := PutOffUpToNow p SegmentWaits
abbrev PathsRest (p : PublicProfile) := PutOffUpToNow p SegmentRests

variable {p : PublicProfile} {a b : Stack p.R p.MB} {ss : p.Sockets}

local notation "tcpMem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

theorem SegmentWaits.untold {t : U64} {reset network tos} (waits : SegmentWaits a t reset network tos)
    (untold : Untold a b) : SegmentWaits b t reset network tos := by
  cases network with
  | V4 => exact fun away => (waits away).untold untold
  | V6 => exact fun bare away => (waits (untold.link.medium.symm.trans bare) away).untold untold

theorem SegmentRests.unmoved {t : U64} {reset network tos} (waits : SegmentRests a t reset network tos)
    (unmoved : Unmoved a b) : SegmentRests b t reset network tos :=
  fun u upTo early => (waits u upTo (early.imp_right unmoved.rests)).untold unmoved.toUntold

theorem PathsWait.untold (waits : PathsWait p a ss) (untold : Untold a b) : PathsWait p b ss :=
  fun t past => (waits t (untold.clock ▸ past)).weaker fun _ _ _ waits => waits.untold untold

theorem PathsRest.waits (rests : PathsRest p a ss) : PathsWait p a ss :=
  fun t past => (rests t past).weaker fun _ _ _ rests => rests t le_rfl (.inl rfl)

/-- **The end of a poll that sends.** -/
theorem PathsWait.rests (waits : PathsWait p a ss) (ready : LowerStackReady a)
    (since : TcpTop.PutOffSince tcpMem a.last_now.val ss.tcp.host) : PathsRest p a ss := by
  intro t past
  rcases past.eq_or_lt with now_ | early
  · refine (waits t past).weaker fun _ network _ waits u upTo rests => ?_
    rcases rests with rfl | ⟨timer, routes⟩
    · exact waits
    cases network with
    | V4 =>
      intro away view hop reads held route
      rw [routes.next_hop4 reads (now_ ▸ ready.ipClock) upTo] at route
      exact (waits away view hop reads held route).imp_left (·.later (now_ ▸ ready.linkClock) timer)
    | V6 =>
      intro bare away _ view hop reads held route
      rw [routes.next_hop6 reads (now_ ▸ ready.ipClock) upTo] at route
      exact waits bare away now_.ge view hop reads held route
  · exact (waits t past).before since early

private theorem asks4 {source destination : U32} {tos : U8} {request} (asks : TcpTop.AsksFor (.V4 source destination) tos request) :
    AsksPath4 source destination tos request :=
  ⟨(asks.four rfl).1, (asks.four rfl).2, asks.tos, asks.lives⟩

private theorem asks6 {source destination : U128} {tos : U8} {request} (asks : TcpTop.AsksFor (.V6 source destination) tos request) :
    AsksPath6 source destination request :=
  ⟨(asks.six rfl).1, (asks.six rfl).2, asks.protocol.trans fictionet_layer_tcp.PROTOCOL_eq⟩

/-- IP does not carry the segment, and not because it is too large: its path has no hop. -/
private theorem SegmentWaits.no_hop {m : PublicModel p} {i : p.Iface} (at_ : LowerAt m (unlimitedStack i.stack))
    (routes : IpRoutesNow i.stack) {reset network tos request} (asks : TcpTop.AsksFor network tos request) {answer ip}
    (ran : (ipTakes p.R p.MB).LayerInst.header i.stack.ip request = ok (answer, ip))
    (carried : answer ≠ .Never .Arguments ∨ reset = false) (no : ∀ header, answer ≠ .Now header)
    (small : ∀ most, answer ≠ .Never (.TooLarge most)) : SegmentWaits i.stack i.stack.last_now reset network tos := by
  cases network with
  | V4 => exact fun away => .no_hop at_ routes (asks4 asks) ran (carried.imp_right away) no small
  | V6 => exact fun _ away => .no_hop at_ routes (asks6 asks) ran (carried.imp_right away) no small

/-- **One step of TCP**, where Link and IP have nothing more to send. -/
theorem PathsWait.tcp_step {s after : p.State} {isIp : Bool} {now : time.Instant} {went : iface.Went}
    (here : PublicTurnState p isIp s) (none_ : LinkLayerForm.NoneDue s.ifaceState.stack.link s.ifaceState.stack.last_now)
    (routes : IpRoutesNow s.ifaceState.stack) (waits : PathsWait p s.ifaceState.stack s.sockets)
    (ran : iface.egress.InterfaceOf.tcp_step isIp p.driver p.tcp p.udp s.ifaceState now s.dev s.sockets =
      ok (went, after.toTuple)) : PathsWait p after.ifaceState.stack after.sockets := by
  intro t past
  obtain ⟨m, there, turn⟩ := here
  have live : TcpLive tcpMem p.storage.tcpLayer _ _ _ _ s.sockets.tcp.host :=
    have ⟨_, _, top, _⟩ := (there.tcpLive turn.synced).1
    ⟨_, _, top⟩
  have laws := p.storage.tcpLayer
  have untold : Untold s.ifaceState.stack after.ifaceState.stack := .tcp_step there.lower.ready ran
  have later := waits.untold untold t past
  have now_ (at_ : Machines.callTime s.ifaceState.stack.last_now ≤ t.val) : t = s.ifaceState.stack.last_now :=
    UScalar.eq_of_val_eq (Nat.le_antisymm (untold.clock ▸ past) (callTime_eq_val_of_lt_max routes.1 ▸ at_))
  have prepared {offer host} (prepare : (tcpLayer tcpMem).prepare s.sockets.tcp.host s.ifaceState.stack.last_now =
      ok (offer, host)) : TcpTop.PutOffOnly tcpMem t.val (SegmentWaits after.ifaceState.stack t) host :=
    TcpTop.PutOffOnly.prepare laws later prepare
  -- What TCP offered, and what it asked IP for.
  have offered {header host} (prepare : (tcpLayer tcpMem).prepare s.sockets.tcp.host s.ifaceState.stack.last_now =
      ok (some header, host)) : ∃ network tos, TcpTop.Offers tcpMem s.ifaceState.stack.last_now network tos host ∧
        TcpTop.AsksFor network tos header.requested := by
    obtain ⟨⟨_, _, before⟩, _, _, next⟩ := And.intro live (tcp_prepare_some_egressWork_le live prepare).2
    exact TcpTop.prepare_offers before.toRel next.toRel (prepared prepare).plain prepare
  -- IP does not carry it.
  have ip_refused {header host why last ip}
      (prepare : (tcpLayer tcpMem).prepare s.sockets.tcp.host s.ifaceState.stack.last_now = ok (some header, host))
      (never : (ipTakes p.R p.MB).LayerInst.header s.ifaceState.stack.ip header.requested = ok (.Never why, ip))
      (unsent : (tcpLayer tcpMem).unsent host s.ifaceState.stack.last_now why = ok last) :
      TcpTop.PutOffOnly tcpMem t.val (SegmentWaits after.ifaceState.stack t) last := by
    obtain ⟨_, _, offers, asks⟩ := offered prepare
    refine TcpTop.PutOffOnly.unsent laws (prepared prepare) offers (fun why at_ => ?_) unsent
    rw [now_ at_]
    exact (SegmentWaits.no_hop turn.ready.lowerAt routes asks never (.inr rfl) nofun
      (fun _ is => by rcases why with rfl | rfl <;> cases is)).untold untold
  have unsent {header host why last}
      (prepare : (tcpLayer tcpMem).prepare s.sockets.tcp.host s.ifaceState.stack.last_now = ok (some header, host))
      (other : why = .LocalNetwork ∨ ∃ most, why = .TooLarge most)
      (unsent : (tcpLayer tcpMem).unsent host s.ifaceState.stack.last_now why = ok last) :
      TcpTop.PutOffOnly tcpMem t.val (SegmentWaits after.ifaceState.stack t) last := by
    obtain ⟨_, _, offers, -⟩ := offered prepare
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
      (waits : ∀ {network tos}, TcpTop.AsksFor network tos header.requested →
        ∀ reset, SegmentWaits after.ifaceState.stack s.ifaceState.stack.last_now reset network tos) :
      SegmentsPutOff p t.val (SegmentWaits after.ifaceState.stack t) after.sockets := by
    obtain ⟨_, _, offers, asks⟩ := offered prepare
    have waits (at_ : Machines.callTime s.ifaceState.stack.last_now ≤ t.val) := now_ at_ ▸ waits asks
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
    have sent {plan host} (prepare : (tcpLayer tcpMem).prepare s.sockets.tcp.host s.ifaceState.stack.last_now =
        ok (plan, host)) (wrote : after.sockets.tcp.host = host ∨ ∃ now room out,
          (tcpLayer tcpMem).emit host now room = ok (after.sockets.tcp.host, out)) :
        SegmentsPutOff p t.val (SegmentWaits after.ifaceState.stack t) after.sockets := by
      rcases wrote with same | ⟨_, _, _, wrote⟩
      · unfold SegmentsPutOff; rw [same]; exact prepared prepare
      · exact TcpTop.PutOffOnly.emit laws (prepared prepare) wrote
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
      obtain ⟨_, _, offers, asks⟩ := offered prepare
      rw [same]
      refine TcpTop.PutOffOnly.deferred laws (prepared prepare) offers (fun at_ _ => ?_) deferred
      rw [now_ at_]
      exact (SegmentWaits.no_hop turn.ready.lowerAt routes asks later (.inl nofun) nofun nofun).untold untold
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
    | ethLinkWait prepare _ ready _ _ hop asked resolving told deferred stack _ _ same =>
      refine put_off prepare told deferred same fun {network _} asks _ => ?_
      rw [stack]
      obtain ⟨_, want, rfl⟩ | rfl := StackEffect.Tx.ask_ran asked
      · cases network with
        | V4 =>
          exact fun _ => .refused there.lower turn.ready.lowerAt none_ routes (asks4 asks) ready hop want resolving ⟨rfl, rfl⟩
        | V6 =>
          exact fun _ _ => .refused there.lower turn.ready.lowerAt none_ routes (asks6 asks) ready hop want resolving
            ⟨rfl, rfl, rfl⟩
      · cases network with
        | V4 => exact fun _ _ _ _ _ _ => .inr rfl
        | V6 => exact fun _ _ _ _ _ _ _ _ => .inr rfl

#print axioms PathsWait.rests
#print axioms PathsWait.tcp_step

end StackGlue.Poll
