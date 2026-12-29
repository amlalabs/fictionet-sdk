import StackProofs.Top.Glue.AfterQuiet
import StackProofs.Top.Glue.QuietReplyClock

/-! # A first reply that still waits below the transports stays first -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_tcp (Owed send_of_owed)
open TcpLayerNoHangs (FirstOwed)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {mid : stackOn! p.link p.R p.MB} {model : PublicModel p}
local notation "Mem" => p.tcp.fictionet_layer_tcpmemoryMemoryInst

private def CarriesReply (p : PublicProfile) (mid : stackOn! p.link p.R p.MB) (head : Owed)
    (stack : stackOn! p.link p.R p.MB) (set : p.Sockets) : Prop :=
  Settles mid stack ∧ ReplyHeadAt p head mid.last_now.val set.tcp.host

variable {head : Owed} {len : Usize} {request : fictionet_interface_datagrams.IpSend U32 Unit}
  (before : LowerAt model (unlimitedStack mid)) (routes : IpRoutesNow mid)
  (wire : head.wire_len = ok len) (asks : send_of_owed head len = ok request)
  (short : request.payload.val ≤ 32)
  (source : match request.destination with
    | .V4 _ => ∃ src, request.source = .V4 src ∧ core.num.U32.from_be_bytes src ≠ 0#u32
    | .V6 _ => ∃ src, request.source = .V6 src ∧ core.num.U128.from_be_bytes src ≠ 0#u128)
  (waits : ReplyWaitsBelow mid request) (early : mid.last_now.val < U64.max - 1)
  (ethernet : mid.link.medium = .Ethernet)

private theorem at_clock {s : stackOn! p.link p.R p.MB} (held : Settles mid s) : Machines.callTime s.last_now ≤ mid.last_now.val :=
  by rw [held.clock]; exact Nat.min_le_left _ _

include before routes wire asks short source waits early ethernet
private theorem reply_phase : PhaseKept p .Ethernet LowerRest (CarriesReply p mid head) where
  rest := lower_rest_kept
  tcp {s after isIp _ went} here rest kept ran := by
    obtain ⟨m, at_, turn⟩ := here
    have medium : m.base.medium = .Ethernet := by
      have same := turn.ready.lowerAt.medium
      -- The actual transport branch uses the medium of the reached stack.
      have stable : s.ifaceState.stack.link.medium = mid.link.medium := congrArg (fun parts => parts.2.1) kept.1.link.host.held
      exact same.symm.trans (stable.trans ethernet)
    have eth : isIp = false := by rw [turn.medium, medium]; rfl
    subst isIp
    have earlyStep : max s.sockets.tcp.host.clock.val s.ifaceState.stack.last_now.val < U64.max - 1 := by
      rw [kept.1.clock]
      exact (max_le kept.2.clock le_rfl).trans_lt early
    have first := kept.1.tcp_step_keeps_waiting_reply before turn.ready.lowerAt routes rest.2
      kept.2.first wire asks short source waits (at_.tcp_rel turn.synced) earlyStep ran
    obtain ⟨_, calls⟩ := (tcp_step_calls false p.driver p.tcp p.udp ran).1
    exact ⟨(Settles.phase .Ethernet).tcp (after := after) ⟨m, at_, turn⟩ rest kept.1 ran,
      ReplyHeadAt.mk first (calls.clock_le kept.2.clock (at_clock kept.1))⟩
  udp {s after isIp now went} here rest kept ran := by
    have same := udp_step_keeps_tcp isIp p.driver p.tcp p.udp ran
    exact ⟨(Settles.phase .Ethernet).udp (s := s) (after := after) here rest kept.1 ran, same ▸ kept.2⟩
  table kept same := ⟨kept.1, same ▸ kept.2⟩
  lower {_ _ ss _ _ _ _ _} medium reached kept ran := ⟨(Settles.phase .Ethernet).lower (ss := ss) medium reached kept.1 ran, kept.2⟩
  expire {_ ss _} kept ran := ⟨(Settles.phase .Ethernet).expire (ss := ss) kept.1 ran, kept.2⟩
  pulled kept ran := by
    obtain ⟨_, _, _, _, _, rfl⟩ := udpPulled_ran ran
    exact kept

private theorem reply_carries {isIp : Bool} {now : time.Instant} (kind : isIp = isIpMediumBool .Ethernet) :
    LoopCarries p isIp now (fun _ s => CarriesReply p mid head s.ifaceState.stack s.sockets)
      (fun _ s => CarriesReply p mid head s.ifaceState.stack s.sockets ∧ LowerRest s.ifaceState.stack) where
  phase _ _ := (reply_phase before routes wire asks short source waits early ethernet).loop kind
  ended here kept ran := by
    refine ⟨(Settles.carries (now := now) kind).ended (tcpIdle := false) here kept.1 ran, ?_⟩
    have keep : SettleKeeps p.tcp p.udp (fun (s : p.State) =>
        s.ifaceState.stack.last_now = mid.last_now ∧ ReplyHeadAt p head mid.last_now.val s.sockets.tcp.host) :=
      { lookups := fun turn held => by
          cases turn with
          | turn => exact held
          | told _ _ told => exact ⟨held.1, held.2.unblocked told⟩
        textWaits := fun ran held => ⟨held.1, held.2.held_text (Nat.min_le_left _ _) (held.1 ▸ ran)⟩
        runTimers := fun ran held => ⟨held.1, held.2.timers (Nat.min_le_left _ _)
          ((max_le held.2.clock le_rfl).trans_lt early) (held.1 ▸ ran)⟩ }
    exact (EgressEnd.settle_keeps keep ran ⟨kept.1.clock, kept.2⟩).2
  again here kept ran := ⟨(Settles.carries (now := now) kind).again here kept.1 ran, kept.2.pull_phase (at_clock kept.1) ran⟩

/-- A reply that waits at the quiet point remains the first native reply after the resumed loop and sweep. -/
theorem LoopAfter.keeps_waiting_reply {midState out : p.State} {isIp : Bool} {now : time.Instant}
    (run : LoopAfter p isIp now midState out) (same : midState.ifaceState.stack = mid)
    (here : PublicLoopState p isIp midState) (kind : isIp = false) (start : Settles mid mid)
    (first : FirstOwed Mem midState.sockets.tcp.host head)
    (clock : midState.sockets.tcp.host.clock.val ≤ mid.last_now.val)
    {set : p.Sockets} {swept : Bool}
    (sweep : sockets.upper.SocketSet.end_egress_poll p.tcp p.udp out.sockets out.ifaceState.stack.last_now = ok (swept, set)) :
    FirstOwed Mem set.tcp.host head := by
  have keep := reply_carries before routes wire asks short source waits early ethernet (now := now) kind
  have began : CarriesReply p mid head midState.ifaceState.stack midState.sockets :=
    ⟨same.symm ▸ start, ReplyHeadAt.mk first clock⟩
  have finished := (run.keeps (public_poll_step_laws p) keep (tcpIdle := false) here began).2
  exact sweep_keeps_reply_head sweep finished.2.first

end StackGlue.Poll
