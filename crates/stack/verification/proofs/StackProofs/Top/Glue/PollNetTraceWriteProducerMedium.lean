import StackProofs.Top.Glue.LowerDrain
import StackProofs.Top.Glue.PollPublicReachedSettingsLinkSend

/-! # Each step of the egress loop keeps Link's medium -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type} {driver : device.Device D} {now : fictionet_core.Time}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

theorem prepare_link_keeps_medium {s mid : stackOn! lm im} {plan : Option tx.LinkPlan}
    (ran : tx.Stack.prepare_link lm.mem im.mem s = ok (plan, mid)) : mid.link.medium = s.link.medium :=
  prepare_link_keeps_link (medium_keeps _).toLinkDrains ran rfl

theorem prepare_lower_keeps_medium {s mid : stackOn! lm im} {step : Option tx.LowerStep}
    (ran : tx.Stack.prepare_lower lm.mem im.mem s = ok (step, mid)) : mid.link.medium = s.link.medium :=
  prepare_lower_keeps_link (medium_keeps _).toLinkDrains ran rfl

theorem lower_step_keeps_medium {s next : stackOn! lm im} {dev nextDev : D} {went : iface.Went}
    (step : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s now dev = ok (went, next, nextDev)) :
    next.link.medium = s.link.medium :=
  lower_step_keeps_link (medium_keeps _).toLinkDrains step rfl

theorem lower_drain_keeps_medium {s out : stackOn! lm im} {dev outDev : D} {before continues marked : Bool}
    (run : LowerDrain driver now s dev before out outDev continues marked) : out.link.medium = s.link.medium := by
  induction run with
  | idle step | blocked step | retry step => exact lower_step_keeps_medium step
  | sent step _ ih | dropped step _ _ ih => exact ih.trans (lower_step_keeps_medium step)

theorem tcp_step_keeps_medium {isIp : Bool} {s s' : ifaceOn! lm im} {dev dev' : D} {set set' : Socks}
    {went : iface.Went}
    (step : iface.egress.InterfaceOf.tcp_step isIp lm.mem im.mem driver tcp udp s now dev set = ok (went, s', dev', set')) :
    s'.stack.link.medium = s.stack.link.medium :=
  tcp_step_keeps_link (medium_keeps _).toLinkSendKeeps step rfl

theorem udp_step_keeps_medium {isIp : Bool} {s s' : ifaceOn! lm im} {dev dev' : D} {set set' : Socks}
    {went : iface.Went}
    (step : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s now dev set = ok (went, s', dev', set')) :
    s'.stack.link.medium = s.stack.link.medium :=
  udp_step_keeps_link (medium_keeps _).toLinkSendKeeps step rfl

end StackGlue.Poll
