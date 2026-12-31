import StackProofs.Lemmas.TookMem
import StackProofs.Top.Glue.PollPublicPollJoinRun
import StackProofs.Top.Glue.PollPublicPollJoinUdpKept
import StackProofs.Top.Glue.PollWentInside

/-! # The model once a transport has given IP a unit

A packet that a transport sends to the host itself comes back up in the same step. The step is read in two parts: the transport
gives IP the unit, and then the four layers go on from the model that has it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls
open IpLayerTop (IpNativeRoutedEv)
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open IpLayerTop (IpNativeRoutedEv)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- `m` once IP was given `unit` and logged `log` for it. TCP logged `tcpLog` and passed `tcp`, and UDP has the history `udp`, the
datagrams `accepted`, and the new ends `ends`. -/
abbrev PublicModel.gave (m : PublicModel p) (unit : PublicTransportUnit) (log : List IpNativeRoutedEv)
    (tcpLog : List TcpLayerTopJoin.TcpSettleEv) (tcp : List TcpLayerTopJoin.LayerEvSettle)
    (udp : PublicSourceHistory) (accepted : List PublicUdpOrdinalEntry) (ends : List (Nat × UdpOutcome)) : PublicModel p :=
  { m with ipLog := m.ipLog ++ log, ipEvents := m.ipEvents ++ [.above (.unit unit.1 unit.2)]
           tcpLog := m.tcpLog ++ tcpLog, tcpEvents := m.tcpEvents ++ tcp, udp, accepted, ended := m.ended ++ ends }

/-- IP sent the host itself `packet` for `unit` since `m`, at the time `T`: it logged `log` for it, and no message owed left. -/
structure PublicIpGave (m : PublicModel p) (T : U64) (unit : PublicTransportUnit) (packet : List U8) (log : List IpNativeRoutedEv) :
    Prop where
  inside : WentInside log T unit.1 unit.2 packet
  quiet : ∀ e ∈ log, IpEvQuiet True e
  silent : ipOffTurn (m.ipLog ++ log) = ipOffTurn m.ipLog
  stamped : PublicIpAt m T (m.ipLog ++ log)

/-- One transport of `mid` gave IP `unit` since `m`: TCP logged `tcpLog` and passed `tcp` and UDP `items`, the unit and nothing
else. -/
structure PublicGave (m : PublicModel p) (host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O) (T : U64) (mid : p.Sockets)
    (unit : PublicTransportUnit) (tcpLog : List TcpLayerTopJoin.TcpSettleEv) (tcp : List TcpLayerTopJoin.LayerEvSettle)
        (items : List PublicUdpHistoryItem)
    (udp : PublicSourceHistory) (log : PublicUdpLog) (accepted : List PublicUdpOrdinalEntry) (ends : List (Nat × UdpOutcome)) :
    Prop where
  merged : Merge (Bl := PollIpUp) ipUpRouted fictionet_layer_tcp.PROTOCOL fictionet_layer_udp.PROTOCOL
    [.down (.unit unit.1 unit.2)] tcp items
  tcpSide : TcpSinceRel p.tcp.fictionet_layer_tcpmemoryMemoryInst p.storage.tcpLayer m.base.tcpCfg m.base.tcpKey m.base.cookieKey
    m.base.mtu host m.tcpLog mid.tcp.host (m.tcpLog ++ tcpLog) (m.tcpEvents ++ tcp)
  tcpStamped : Stamped m.tcpRules m.tcpLog T (m.tcpLog ++ tcpLog)
  tcpCalls : NoCallAbove tcp
  udpSide : ∃ owing q tagged, PublicUdpAt m mid.udp.udp items udp log accepted ends owing q tagged
  udpCalls : NoCallAbove items

variable {ipLog : List IpNativeRoutedEv}

/-- UDP goes on from where it was when the unit was given. -/
theorem PublicUdpAt.then {m : PublicModel p} {unit : PublicTransportUnit} {tcpLog : List TcpLayerTopJoin.TcpSettleEv}
    {tcp : List TcpLayerTopJoin.LayerEvSettle}
    {u next : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr} {items items' : List PublicUdpHistoryItem}
    {udp udp' : PublicSourceHistory} {log log' : PublicUdpLog} {accepted accepted' : List PublicUdpOrdinalEntry}
    {ends ends' : List (Nat × UdpOutcome)} {owing owing' : Option Nat} {q q' : RunWithConfig}
    {tagged tagged' : List (Usize × Udp.Host.PendingSend)}
    (first : PublicUdpAt m u items udp log accepted ends owing q tagged)
    (then_ : PublicUdpAt (m.gave unit ipLog tcpLog tcp udp accepted ends) next items' udp' log' accepted' ends' owing' q' tagged') :
    PublicUdpAt m next (items ++ items') udp' (log ++ log') accepted' (ends ++ ends') owing' q' tagged' where
  run := by
    obtain ⟨_, ran⟩ := then_.run
    exact first.run.more ran
  logged := by rw [then_.logged, first.logged, List.append_assoc]
  quiet := by rw [PublicUdpLog.sends_append, first.quiet, then_.quiet]; rfl
  crossing := first.crossing.append (by rw [← PublicUdpLog.sends_append, ← first.logged]; exact then_.crossing)
  ledger := by rw [← List.append_assoc]; exact then_.ledger
  owing := then_.owing
  told := by rw [← List.append_assoc]; exact then_.told
  read := (first.read.kept (more := log'.sends) (by
    rw [then_.aligned.sends, first.aligned.sends, then_.logged, PublicUdpLog.sends_append])).append then_.read
  lookups := then_.lookups
  state := then_.state
  aligned := then_.aligned
  ledgerKept := first.ledgerKept.trans then_.ledgerKept
  noUdpCall item here := by
    rw [PublicUdpLog.model_append] at here
    exact (List.mem_append.mp here).elim (first.noUdpCall item) (then_.noUdpCall item)

namespace PublicGave

variable {m : PublicModel p} {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {T : U64} {mid : p.Sockets}
  {unit : PublicTransportUnit} {tcpLog : List TcpLayerTopJoin.TcpSettleEv} {tcp : List TcpLayerTopJoin.LayerEvSettle}
      {items : List PublicUdpHistoryItem}
  {udp : PublicSourceHistory} {log : PublicUdpLog} {accepted : List PublicUdpOrdinalEntry} {ends : List (Nat × UdpOutcome)}
  (gave : PublicGave m host T mid unit tcpLog tcp items udp log accepted ends)
include gave

/-- Nothing has passed at TCP since. -/
theorem tcpSince : PublicTcpSince (m.gave unit ipLog tcpLog tcp udp accepted ends) mid.tcp.host T mid.tcp.host [] :=
  ⟨.start ⟨gave.tcpSide.1, .refl, .refl gave.tcpSide.1.1.1⟩, .nil⟩

/-- Nothing has passed at UDP since. -/
theorem udpSince : PublicUdpSince (m.gave unit ipLog tcpLog tcp udp accepted ends) mid.udp.udp [] := by
  obtain ⟨owing, q, tagged, at_⟩ := gave.udpSide
  exact ⟨⟨udp, [], accepted, [], owing, q, tagged, ⟨[], by simp⟩, by simp, rfl, .nil, by simpa using at_.ledger,
    by simpa using at_.told, at_.owing, .nil, at_.lookups, at_.state, at_.aligned, .refl _, fun _ h => nomatch h⟩, .nil⟩

end PublicGave

/-- What the step did, the unit first. -/
def PublicStepDone.after (done : PublicStepDone p) (unit : PublicTransportUnit) (ipLog : List IpNativeRoutedEv)
    (tcpLog : List TcpLayerTopJoin.TcpSettleEv) (tcp : List TcpLayerTopJoin.LayerEvSettle)
    (items : List PublicUdpHistoryItem) (ordinary : List RetainedUdpEvent) (log : PublicUdpLog) (ends : List (Nat × UdpOutcome)) :
    PublicStepDone p := { done with
  ipLog := ipLog ++ done.ipLog, ip := .above (.unit unit.1 unit.2) :: done.ip
  tcpLog := tcpLog ++ done.tcpLog, tcp := tcp ++ done.tcp, ordinary :=
      ordinary ++ done.ordinary, log := log ++ done.log
  ends := ends ++ done.ends, items := items ++ done.items, pair := .down (.unit unit.1 unit.2) :: done.pair }

namespace PublicStepDone.Stands

variable {m : PublicModel p} {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {T : U64} {done : PublicStepDone p}
  {after : p.State} (stands : done.Stands m host T after) (unasked : NoUnitAbove done.ip)
include stands unasked

/-- Where IP was asked to send nothing, the transports handed nothing down. -/
theorem none_asked : ∀ i ∈ downs done.pair, asksSend i = false := fun i here => by
  have there : i.asked ∈ aboves (unlesson ipLessonCall ipLessonAnswer done.ip) :=
    stands.upper.down ▸ List.mem_map.mpr ⟨_, here, rfl⟩
  rw [aboves_unlesson] at there
  have there := mem_aboves.mp (List.mem_of_mem_filter there)
  cases i with
  | refusal => rfl
  | unit rq octets => exact (unasked.1 rq octets there).elim
  | request rq => exact (unasked.2 rq there).elim

/-- Nor did TCP. -/
theorem tcp_none_down : NoneDown done.tcp := fun item here => by
  have quiet := stands.none_asked unasked _ (stands.merged.downs_first.subset
    (List.mem_map_of_mem (List.mem_filterMap.mpr ⟨_, here, rfl⟩)))
  cases item with
  | refusal why => exact ⟨why, rfl⟩
  | _ => cases quiet

end PublicStepDone.Stands

/-- **A unit given to IP, and what the four layers did after it, is one step.** No transport gave IP another. -/
theorem PublicGave.stands {m : PublicModel p} {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {T : U64} {mid : p.Sockets}
    {unit : PublicTransportUnit} {tcpLog : List TcpLayerTopJoin.TcpSettleEv} {tcp : List TcpLayerTopJoin.LayerEvSettle}
        {items : List PublicUdpHistoryItem}
    {udp : PublicSourceHistory} {log : PublicUdpLog} {accepted : List PublicUdpOrdinalEntry} {ends : List (Nat × UdpOutcome)}
    {packet : List U8} (sent : PublicIpGave m T unit packet ipLog)
    (gave : PublicGave m host T mid unit tcpLog tcp items udp log accepted ends) {done : PublicStepDone p} {after : p.State}
    (stands : done.Stands (m.gave unit ipLog tcpLog tcp udp accepted ends) mid.tcp.host T after) (unasked : NoUnitAbove done.ip) :
    ∃ ordinary, (done.after unit ipLog tcpLog tcp items ordinary log ends).Stands m host T after := by
  obtain ⟨owing, q, tagged, at_⟩ := gave.udpSide
  obtain ⟨ordinary, ran⟩ := id at_.run
  obtain ⟨_, _, _, then_⟩ := stands.udp
  have noDown := stands.none_asked unasked
  have link := stands.link
  refine ⟨ordinary, {
    link := ⟨link.related, link.lower, link.normal, link.left, link.arp, link.stamped⟩
    ip := by
      obtain ⟨⟨rel, tail⟩, silent⟩ := stands.ip
      change PublicIpStayed m _ (m.ipLog ++ (ipLog ++ done.ipLog)) (m.ipEvents ++ _ :: done.ip)
      rw [← List.append_assoc, List.append_cons]
      exact ⟨⟨rel, (EventTailFrom.refl.append fun e inside => (sent.quiet e inside).1).append tail.extract⟩, silent.trans
          sent.silent⟩
    ipStamped := by
      change PublicIpAt m T (m.ipLog ++ (ipLog ++ done.ipLog))
      rw [← List.append_assoc]
      exact PublicIpAt.trans (mid := m.gave unit ipLog tcpLog tcp udp accepted ends) sent.stamped rfl stands.ipStamped
    tcp := by
      change TcpSinceRel _ _ _ _ _ _ _ _ _ (m.tcpLog ++ (tcpLog ++ done.tcpLog)) (m.tcpEvents ++ (tcp ++ done.tcp))
      rw [← List.append_assoc, ← List.append_assoc]; exact gave.tcpSide.trans stands.tcp
    tcpStamped := by
      change Stamped _ _ _ (m.tcpLog ++ (tcpLog ++ done.tcpLog))
      rw [← List.append_assoc]; exact gave.tcpStamped.trans stands.tcpStamped
    tcpCalls := gave.tcpCalls.append stands.tcpCalls
    udp := ⟨_, _, _, at_.then then_⟩
    ordinary := by
      change done.udp.ordinary = m.udp.ordinary ++ (ordinary ++ done.ordinary)
      rw [← List.append_assoc, ← ran]; exact stands.ordinary
    udpAnswered := gave.udpCalls.2.append stands.udpAnswered
    merged := Merge.append gave.merged stands.merged
    lower := LinkedRecords.append (a := []) (b := [.above (.unit unit.1 unit.2)]) ⟨rfl, rfl⟩ stands.lower
    upper := LinkedRecords.append (a := [.above (.unit unit.1 unit.2)]) (b := [.down (.unit unit.1 unit.2)]) ⟨rfl, rfl⟩ stands.upper
    answered := StackAccept.Answered.append (a := [.down (.unit unit.1 unit.2)]) trivial stands.answered
    one := .inr ⟨?_, fun most here => ?_⟩ }⟩
  · change List.countP asksSend (.unit unit.1 unit.2 :: downs done.pair) ≤ 1
    rw [List.countP_cons, List.countP_eq_zero.mpr fun i here => by simp [noDown i here]]
    exact Nat.le_refl 1
  · obtain ⟨rq, there⟩ := stands.answered.asked _ ((List.mem_cons.mp here).resolve_left nofun)
    cases noDown (.request rq) (List.mem_filterMap.mpr ⟨_, there, rfl⟩)

/-- What a SYN passed when the unit was given, it passed in the whole step. -/
theorem PublicGave.syns_pass {m : PublicModel p} {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {T : U64} {mid : p.Sockets}
    {unit : PublicTransportUnit} {tcpLog : List TcpLayerTopJoin.TcpSettleEv} {tcp : List TcpLayerTopJoin.LayerEvSettle}
    {items : List PublicUdpHistoryItem} {udp : PublicSourceHistory} {log : PublicUdpLog} {accepted : List PublicUdpOrdinalEntry}
    {ends : List (Nat × UdpOutcome)} (gave : PublicGave m host T mid unit tcpLog tcp items udp log accepted ends)
    {done : PublicStepDone p} {after : p.State}
    (stands : done.Stands (m.gave unit ipLog tcpLog tcp udp accepted ends) mid.tcp.host T after) (unasked : NoUnitAbove done.ip)
    (syns : TcpTop.SynsPass p.tcp.fictionet_layer_tcpmemoryMemoryInst host m.tcpLog tcpLog) :
    TcpTop.SynsPass p.tcp.fictionet_layer_tcpmemoryMemoryInst host m.tcpLog (tcpLog ++ done.tcpLog) :=
  syns.quiet gave.tcpSide.1.1 stands.tcp.1.1 (stands.tcp_none_down unasked)

#print axioms PublicGave.stands

end StackGlue.Poll
