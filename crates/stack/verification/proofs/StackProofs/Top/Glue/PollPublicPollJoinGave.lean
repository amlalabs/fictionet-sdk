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

/-- `m` once IP was given `unit` and logged `log` for it. TCP passed `tcp`, and UDP has the history `udp`, the datagrams `accepted`,
and the new ends `ends`. -/
abbrev PublicModel.gave (m : PublicModel p) (unit : PublicTransportUnit) (log : List IpNativeRoutedEv)
    (tcp : List TcpLayerTopJoin.LayerEvSettle)
    (udp : PublicSourceHistory) (accepted : List PublicUdpOrdinalEntry) (ends : List (Nat × UdpOutcome)) : PublicModel p :=
  { m with ipLog := m.ipLog ++ log, ipEvents := m.ipEvents ++ [.above (.unit unit.1 unit.2)], tcpEvents := m.tcpEvents ++ tcp, udp, accepted, ended := m.ended ++ ends }

/-- IP sent the host itself `packet` for `unit` since `m`, at the time `T`: it logged `log` for it, and no message owed left. -/
structure PublicIpGave (m : PublicModel p) (T : U64) (unit : PublicTransportUnit) (packet : List U8) (log : List IpNativeRoutedEv) :
    Prop where
  inside : WentInside log T unit.1 unit.2 packet
  quiet : ∀ e ∈ log, IpEvQuiet True e
  silent : ipOffTurn (m.ipLog ++ log) = ipOffTurn m.ipLog
  stamped : PublicIpAt m T (m.ipLog ++ log)

/-- One transport of `mid` gave IP `unit` since `m`: TCP passed `tcp` and UDP `items`, the unit and nothing else. -/
structure PublicGave (m : PublicModel p) (host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O) (T : U64) (mid : p.Sockets)
    (unit : PublicTransportUnit) (tcp : List TcpLayerTopJoin.LayerEvSettle) (items : List PublicUdpHistoryItem)
    (udp : PublicSourceHistory) (log : PublicUdpLog) (accepted : List PublicUdpOrdinalEntry) (ends : List (Nat × UdpOutcome)) :
    Prop where
  merged : Merge (Bl := PollIpUp) ipUpRouted fictionet_layer_tcp.PROTOCOL fictionet_layer_udp.PROTOCOL
    [.down (.unit unit.1 unit.2)] tcp items
  tcpSide : PublicTcpSince m host T mid.tcp.host tcp
  udpSide : ∃ owing q tagged, PublicUdpAt m mid.udp.udp items udp log accepted ends owing q tagged
  udpCalls : NoCallAbove items

variable {ipLog : List IpNativeRoutedEv}

/-- UDP goes on from where it was when the unit was given. -/
theorem PublicUdpAt.then {m : PublicModel p} {unit : PublicTransportUnit} {tcp : List TcpLayerTopJoin.LayerEvSettle}
    {u next : fictionet_layer_udp.Udp p.UM p.U p.P p.Rows p.Addr} {items items' : List PublicUdpHistoryItem}
    {udp udp' : PublicSourceHistory} {log log' : PublicUdpLog} {accepted accepted' : List PublicUdpOrdinalEntry}
    {ends ends' : List (Nat × UdpOutcome)} {owing owing' : Option Nat} {q q' : RunWithConfig}
    {tagged tagged' : List (Usize × Udp.Host.PendingSend)}
    (first : PublicUdpAt m u items udp log accepted ends owing q tagged)
    (then_ : PublicUdpAt (m.gave unit ipLog tcp udp accepted ends) next items' udp' log' accepted' ends' owing' q' tagged') :
    PublicUdpAt m next (items ++ items') udp' (log ++ log') accepted' (ends ++ ends') owing' q' tagged' where
  run := by
    obtain ⟨more, ran, written⟩ := then_.run
    exact first.run.more ran written
  logged := by rw [then_.logged, first.logged, List.append_assoc]
  quiet := by rw [PublicUdpLog.sends_append, first.quiet, then_.quiet]; rfl
  crossing := first.crossing.append (by rw [← PublicUdpLog.sends_append, ← first.logged]; exact then_.crossing)
  ledger := by rw [← List.append_assoc]; exact then_.ledger
  owing := then_.owing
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
  {unit : PublicTransportUnit} {tcp : List TcpLayerTopJoin.LayerEvSettle} {items : List PublicUdpHistoryItem}
  {udp : PublicSourceHistory} {log : PublicUdpLog} {accepted : List PublicUdpOrdinalEntry} {ends : List (Nat × UdpOutcome)}
  (gave : PublicGave m host T mid unit tcp items udp log accepted ends)
include gave

/-- Nothing has passed at TCP since. -/
theorem tcpSince : PublicTcpSince (m.gave unit ipLog tcp udp accepted ends) host T mid.tcp.host [] := by
  obtain ⟨⟨es, rel, stamped⟩, -⟩ := gave.tcpSide
  exact ⟨⟨es, by rw [List.append_nil]; exact rel, stamped⟩, .nil⟩

/-- Nothing has passed at UDP since. -/
theorem udpSince : PublicUdpSince (m.gave unit ipLog tcp udp accepted ends) mid.udp.udp [] := by
  obtain ⟨owing, q, tagged, at_⟩ := gave.udpSide
  exact ⟨⟨udp, [], accepted, [], owing, q, tagged, ⟨[], by simp, .none rfl⟩, by simp, rfl, .nil, by simpa using at_.ledger,
      at_.owing, .nil,
    at_.lookups, at_.state, at_.aligned, .refl _, fun _ h => nomatch h⟩, .nil⟩

end PublicGave

/-- What the step did, the unit first. -/
def PublicStepDone.after (done : PublicStepDone p) (unit : PublicTransportUnit) (ipLog : List IpNativeRoutedEv)
    (tcp : List TcpLayerTopJoin.LayerEvSettle)
    (items : List PublicUdpHistoryItem) (ordinary : List RetainedUdpEvent) (log : PublicUdpLog) (ends : List (Nat × UdpOutcome)) :
    PublicStepDone p := { done with
  ipLog := ipLog ++ done.ipLog, ip := .above (.unit unit.1 unit.2) :: done.ip, tcp := tcp ++ done.tcp, ordinary :=
      ordinary ++ done.ordinary, log := log ++ done.log
  ends := ends ++ done.ends, items := items ++ done.items, pair := .down (.unit unit.1 unit.2) :: done.pair }

/-- **A unit given to IP, and what the four layers did after it, is one step.** No transport gave IP another. -/
theorem PublicGave.stands {m : PublicModel p} {host : fictionet_layer_tcp.Tcp p.TM p.B p.G p.C p.O} {T : U64} {mid : p.Sockets}
    {unit : PublicTransportUnit} {tcp : List TcpLayerTopJoin.LayerEvSettle} {items : List PublicUdpHistoryItem}
    {udp : PublicSourceHistory} {log : PublicUdpLog} {accepted : List PublicUdpOrdinalEntry} {ends : List (Nat × UdpOutcome)}
    {packet : List U8} (sent : PublicIpGave m T unit packet ipLog)
    (gave : PublicGave m host T mid unit tcp items udp log accepted ends) {done : PublicStepDone p} {after : p.State}
    (stands : done.Stands (m.gave unit ipLog tcp udp accepted ends) host T after) (unasked : NoUnitAbove done.ip) :
    ∃ ordinary, (done.after unit ipLog tcp items ordinary log ends).Stands m host T after := by
  obtain ⟨owing, q, tagged, at_⟩ := gave.udpSide
  obtain ⟨ordinary, ran, _⟩ := id at_.run
  obtain ⟨_, _, _, then_⟩ := stands.udp
  have noDown : ∀ i ∈ downs done.pair, asksSend i = false := fun i here => by
    have there : i.asked ∈ aboves (unlesson ipLessonCall ipLessonAnswer done.ip) :=
      stands.upper.down ▸ List.mem_map.mpr ⟨_, here, rfl⟩
    rw [aboves_unlesson] at there
    have there := mem_aboves.mp (List.mem_of_mem_filter there)
    cases i with
    | refusal => rfl
    | unit rq octets => exact (unasked.1 rq octets there).elim
    | request rq => exact (unasked.2 rq there).elim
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
      exact PublicIpAt.trans (mid := m.gave unit ipLog tcp udp accepted ends) sent.stamped rfl stands.ipStamped
    tcp := by
      change TcpSinceRel _ _ _ _ _ _ _ _ _ _ (m.tcpEvents ++ (tcp ++ done.tcp))
      rw [← List.append_assoc]; exact stands.tcp
    tcpStamped := stands.tcpStamped
    tcpCalls := gave.tcpSide.2.append stands.tcpCalls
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

#print axioms PublicGave.stands

end StackGlue.Poll
