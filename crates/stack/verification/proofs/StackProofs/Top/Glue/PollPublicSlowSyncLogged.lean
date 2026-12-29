import StackProofs.Top.Glue.PollNetTraceCrossing
import StackProofs.Top.Glue.PollNetTraceModel
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupState

/-! # What `sync_sockets_slow` logs

UDP alone logs settings, in three events. Each is a fixed function of the stack, of the sizes UDP
held before and of the number of its rows. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open UdpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- What UDP logs in one slow sync with `stack`, from the sizes `z4` and `z6`: the new sources and
addresses at the old sizes, the same at the stack's sizes, then the sources the check leaves. -/
def SlowSyncRun {im : IpMemory} (stack : stackOn! lm im) (z4 z6 : Usize) (run : List RetainedUdpEvent) : Prop :=
  ∃ slots, run = [.refresh (udpSyncTold stack z4 z6 slots),
    .configured (.configure (udpSyncTold stack stack.sizes.1 stack.sizes.2 slots)), .refresh (udpSyncLive stack slots)]

variable {p : PublicProfile}

/-- Link and IP logged nothing from `m` to `next`. TCP logged `steps` and passed `items`, and UDP logged `run` in its
ordinary run and `log` in the public one. -/
structure PublicTransportsLogged (m next : PublicModel p) (steps : List TcpLayerTopJoin.TcpSettleEv)
    (items : List TcpLayerTopJoin.LayerEvSettle) (run : List RetainedUdpEvent) (log : PublicUdpLog) : Prop where
  link : next.linkLog = m.linkLog
  ip : next.ipLog = m.ipLog
  tcpLog : next.tcpLog = m.tcpLog ++ steps
  tcp : next.tcpEvents = m.tcpEvents ++ items
  udp : next.udp.ordinary = m.udp.ordinary ++ run
  udpLog : next.udp.log = m.udp.log ++ log

theorem PublicTransportsLogged.trans {x y z : PublicModel p} {s t : List TcpLayerTopJoin.TcpSettleEv}
    {i j : List TcpLayerTopJoin.LayerEvSettle} {first next : List RetainedUdpEvent}
    {log more : PublicUdpLog} (a : PublicTransportsLogged x y s i first log)
    (b : PublicTransportsLogged y z t j next more) :
    PublicTransportsLogged x z (s ++ t) (i ++ j) (first ++ next) (log ++ more) :=
  ⟨b.link.trans a.link, b.ip.trans a.ip, by rw [b.tcpLog, a.tcpLog, List.append_assoc],
    by rw [b.tcp, a.tcp, List.append_assoc], by rw [b.udp, a.udp, List.append_assoc],
    by rw [b.udpLog, a.udpLog, List.append_assoc]⟩

/-- UDP took no datagram, and nothing passed its sides. -/
structure UdpSilentLog (log : PublicUdpLog) : Prop where
  sends : log.sends = []
  model : log.model = []
  crossed : ∀ old, PublicUdpCrossing old log []

/-- What the slow sync from `before` logged. -/
def PublicSlowSyncLogged (before : p.State) (m next : PublicModel p) : Prop :=
  ∃ run log, PublicTransportsLogged m next [] [] run log ∧
    SlowSyncRun before.ifaceState.stack before.sockets.udp.udp.size4_max before.sockets.udp.udp.size6_max run ∧
    UdpSilentLog log

#print axioms PublicTransportsLogged.trans

end StackGlue.Poll
