import StackProofs.Acceptance.OnMemory
import IpLayer.Top.RoutesClock
import StackProofs.Lemmas.Driven.IpMemory
import StackProofs.Top.Glue.PollEndWakeIp

/-! # The transports send while IP reads its routes at the clock of the stack

A step below the transports that has nothing to send asked IP for a packet at that clock, and what a transport sends after
it keeps the clock. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {p : PublicProfile} {now : time.Instant} {isIp : Bool}

/-- `IpLayerTop.RoutesAt` at the clock of the stack, which is not the last one. -/
def IpRoutesNow {R MB : Usize} (s : stackOn! lm R MB) : Prop :=
  s.last_now.val < U64.max ∧ IpLayerTop.RoutesAt (ipMem R MB) s.ip s.last_now

theorem IpRoutesNow.same {R MB : Usize} {s s' : stackOn! lm R MB} (at_ : IpRoutesNow s) (clock : s'.last_now = s.last_now)
    (ip : s'.ip = s.ip) : IpRoutesNow s' := by
  unfold IpRoutesNow at *
  rwa [clock, ip]

theorem IpRoutesNow.wrap {R MB : Usize} {s s' : stackOn! lm R MB} {request : fictionet_interface_datagrams.IpSend U32 Unit}
    {out out' : Slice U8} (at_ : IpRoutesNow s) (clock : s'.last_now = s.last_now)
    (run : (StackDriven.Prepare.ipLayer R MB).wrap s.ip s.last_now request out = ok (s'.ip, out')) : IpRoutesNow s' := by
  unfold IpRoutesNow
  rw [clock]
  exact ⟨at_.1, at_.2.wrap StackDriven.ipMem_laws at_.1 run⟩

theorem ip_routes_now_kept : RestKept p isIp now IpRoutesNow where
  lookups := fun at_ => at_
  lower := fun {s _ _ _ stack} here run => by
    obtain ⟨_, at_, _⟩ := id here
    obtain ⟨⟨_, _, prepared⟩, same⟩ := coldWildcardLowerPrepared_of_run at_.lower.ready (lower_step_nothing_prepared run)
    have early := at_.clock_early
    unfold IpRoutesNow
    rw [show stack.last_now = s.stack.last_now by rw [same]]
    refine ⟨early.trans_le (Nat.div_le_self _ _), ?_⟩
    have asked {o ip} (ran : (StackDriven.Prepare.ipTakes p.R p.MB).LayerInst.prepare s.stack.ip s.stack.last_now = ok (o, ip)) :=
      IpLayerTop.RoutesAt.prepare StackDriven.ipMem_laws at_.lower.ready.ipClock (by omega) ran
    generalize planned : (none : Option tx.LowerStep) = plan at prepared
    cases prepared with
    | idle _ ran => exact asked ran
    | @refused _ _ _ _ why _ _ ran _ dropped _ =>
      exact (asked ran).unsent (now := s.stack.last_now) (why := why) StackDriven.ipMem_laws dropped
    | deferred _ ran _ _ _ kept _ _ => exact (asked ran).deferred_for StackDriven.ipMem_laws kept
    | link | ip => cases planned
  tcp := fun at_ on step => by
    obtain rfl | rfl := on
    case inr => obtain ⟨clock, ip, _⟩ := tcp_step_full_link step; exact at_.same clock ip
    obtain ⟨clock, ip | ⟨_, _, _, wrapped⟩⟩ := tcp_step_sent_ip_step step
    · exact at_.same clock ip
    · exact at_.wrap clock wrapped
  udp := fun at_ on step => by
    obtain rfl | rfl := on
    case inr => obtain ⟨clock, ip, _⟩ := udp_step_full_link step; exact at_.same clock ip
    obtain ⟨⟨_, ops⟩, _, clock, _⟩ := udp_step_sent_lower_ops isIp p.driver p.tcp p.udp step
    cases ops <;> first | exact at_.same clock ‹_› | exact at_.wrap clock ‹_›

#print axioms ip_routes_now_kept

end StackGlue.Poll
