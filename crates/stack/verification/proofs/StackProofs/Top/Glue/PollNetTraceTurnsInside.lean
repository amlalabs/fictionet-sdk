import StackProofs.Top.Glue.PollDeviceGrantLengths
import StackProofs.Top.Glue.PollInterfaceApart
import StackProofs.Top.Glue.PollNetTraceInsideSent
import StackProofs.Top.Glue.PollNetTraceWriteProducerCross
import StackProofs.Top.Glue.PollNetTraceWriteProducerMedium
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressTcpLowerLength

/-! # The packets that stayed inside the host, counted along the listed steps

The interface counts them for its limit. That count is no more than the listed steps have packets that crossed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.Iface
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {isIp : Bool} {now : fictionet_core.Time}

local notation "Steps" => List (IpStepMade p.ip p.TransportTurn)

/-- A transport's step whose packet stayed inside the host, with the unit it gave IP. -/
def IpStepMade.Crossed (step : IpStepMade p.ip p.TransportTurn) : Prop :=
  step.kind.turn ≠ none ∧ ∃ call ∈ step.calls, ∃ rq room written octets, call.op = .crosses rq room written ∧ ipCallUnit call = some
      (rq, octets)

open Classical in
/-- How many of the steps are such. -/
noncomputable def turnsInside (steps : Steps) : Nat := steps.countP fun step => step.Crossed

/-- Beside the steps the interface went from `s` to `s'`: its medium is the same, and it counted no packet inside the host that the
steps do not have. -/
structure Walked (isIp : Bool) (steps : Steps) (s s' : p.Iface) : Prop where
  medium : isIp = isIpMediumBool s'.stack.link.medium
  turns : s'.local_turns.val ≤ s.local_turns.val + turnsInside steps

theorem Walked.still {s : p.Iface} (medium : isIp = isIpMediumBool s.stack.link.medium) : Walked isIp [] s s :=
    ⟨medium, Nat.le_add_right ..⟩

theorem Walked.then {a b : Steps} {s mid s' : p.Iface} (one : Walked isIp a s mid) (two : Walked isIp b mid s') :
    Walked isIp (a ++ b) s s' :=
  ⟨two.medium, by have := one.turns; have := two.turns; unfold turnsInside at *; rw [List.countP_append]; omega⟩

/-- Then steps that change only the stack. -/
theorem Walked.lower {a : Steps} {s mid : p.Iface} (one : Walked isIp a s mid) {stack : stackOn! p.link p.ip}
    (medium : stack.link.medium = mid.stack.link.medium) (b : Steps) : Walked isIp (a ++ b) s { mid with stack } :=
  one.then ⟨medium ▸ one.medium, Nat.le_add_right ..⟩

/-- Such steps first. -/
theorem Walked.after {b : Steps} {s mid s' : p.Iface} (two : Walked isIp b mid s') (turns : mid.local_turns = s.local_turns)
    (a : Steps) :
    Walked isIp (a ++ b) s s' :=
  ⟨two.medium, by have := two.turns; rw [turns] at this; unfold turnsInside at *; rw [List.countP_append]; omega⟩

/-- The packet of a step that stayed inside is among the calls listed for it. -/
private theorem CrossedTurn.listed {V Host : Type} {above : Upper V} {s s' : p.Iface} {set' : V} {prepared emit}
    {mid : Host → V} {calls : List (IpCallAt p.ip)} (sent : CrossedTurn above s prepared emit mid calls s' set')
    (same : ∀ {host left lent body}, emit host lent = ok (left, body) → body.length = lent.length) :
    ∃ call ∈ calls, ∃ rq room written octets, call.op = .crosses rq room written ∧ ipCallUnit call = some (rq, octets) := by
  cases sent with
  | mk _ header _ _ wrote stood _ _ _ _ one =>
    exact ⟨_, (List.mem_filter.mp (one ▸ List.mem_singleton_self _)).1, _, _, _, _, rfl, crossed_unit header stood (same wrote)⟩

private theorem Walked.one {step : IpStepMade p.ip p.TransportTurn} {s s' : p.Iface}
    (medium : isIp = isIpMediumBool s'.stack.link.medium)
    (counts : s'.local_turns = s.local_turns ∨ step.Crossed ∧ s'.local_turns.val = s.local_turns.val + 1) : Walked isIp [step] s
        s' :=
  ⟨medium, counts.elim (fun same => same ▸ Nat.le_add_right ..) fun ⟨crossed, one⟩ => by simp [turnsInside, crossed, one]⟩

variable {s s' : p.Iface} {dev dev' : p.D} {set set' : p.Sockets} {went : iface.Went} {calls : List (IpCallAt p.ip)}

theorem Walked.tcp (medium : isIp = isIpMediumBool s.stack.link.medium)
    (ran : iface.egress.InterfaceOf.tcp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s now dev set = ok
        (went, s', dev', set'))
    (made : tcpStepCalls p.driver p.tcp p.udp isIp now s dev set = ok calls) :
    Walked isIp [⟨.tcp ⟨s, set, s', set'⟩, calls⟩] s s' := by
  refine .one (by rw [tcp_step_keeps_medium ran]; exact medium) ?_
  obtain ⟨_, _, rfl, counts⟩ := tcp_step_beside ran
  exact counts.imp_right fun ⟨_, turned, one⟩ => ⟨⟨nofun, (turned.sent made).listed tcp_emit_length⟩, one⟩

theorem Walked.udp (medium : isIp = isIpMediumBool s.stack.link.medium)
    (ran : iface.egress.InterfaceOf.udp_step isIp p.link.mem p.ip.mem p.driver p.tcp p.udp s now dev set = ok
        (went, s', dev', set'))
    (made : udpStepCalls p.driver p.tcp p.udp isIp now s dev set = ok calls) :
    Walked isIp [⟨.udp ⟨s, set, s', set'⟩, calls⟩] s s' := by
  refine .one (by rw [udp_step_keeps_medium ran]; exact medium) ?_
  obtain ⟨_, _, rfl, counts⟩ := udp_step_beside ran
  exact counts.imp_right fun ⟨_, turned, one⟩ =>
    ⟨⟨nofun, (turned.sent made).listed (UdpLayerTop.udp_emit_length (now := s.stack.last_now))⟩, one⟩

end StackGlue.Poll
