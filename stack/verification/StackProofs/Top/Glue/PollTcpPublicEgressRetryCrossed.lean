import StackProofs.Top.Glue.PollTcpPublicEgressRetry
import StackProofs.Top.Glue.PollNativeUnifiedIpHeader4
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLowerState
import StackProofs.Top.Glue.PollLinkDeviceFramesReceive

/-! # The request in Link's and IP's histories

The same returned states also have histories that record the request: an IP
refusal, a Link refusal that IP passes up, or the resolution Link named to
TCP. No entry is a frame. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend SendRefusal)
open fictionet_interface_packets (Frame)
open Machines Machines.Calls IpLayerTop
open FictionetSpec.Ip.Host
open StackDriven.Prepare (ipLayer linkTakes)
open StackGlue (tcpLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr E : Type}
variable {linkBase : StackDriven.LinkState} {mtu : U32}
variable {cfg : fictionet_layer_ip.Config} {e4 : List fictionet_layer_ip.Cidr4}
variable {g4 : List U32} {g6 : List U128} {six : StartSix} {ctor : Whole.State → Prop}

/-- What a TCP `.Retry` for `rq` from `s` to `s'` records at Link and at IP,
and the refusal TCP was told, if any. -/
inductive TcpRetryCrossed (s s' : Stack R MB) (rq : IpSend U32 Unit) :
    List PollLinkEv → List IpEv → Option SendRefusal → Prop where
  | ipWait (later : (ipLayer R MB).header s.ip rq = ok (.Later, s.ip)) (link : s'.link = s.link) :
      TcpRetryCrossed s s' rq [] [] none
  | ipRefused {why : SendRefusal} (never : (ipLayer R MB).header s.ip rq = ok (.Never why, s.ip))
      (link : s'.link = s.link) (ip : s'.ip = s.ip) :
      TcpRetryCrossed s s' rq [] [.above (.request rq), .up (.never why)] (some why)
  /-- The Stack answers for Link, which does not carry the family. -/
  | familyDisabled {hop : layer.Header (Frame U32)}
      (ready : (ipLayer R MB).header s.ip rq = ok (.Now hop, s.ip))
      (link : s'.link = s.link) (ip : s'.ip = s.ip) :
      TcpRetryCrossed s s' rq []
        [.above (.request rq), .down (.request hop.requested), .unsent .LocalNetwork, .up (.never .LocalNetwork)]
        (some .LocalNetwork)
  /-- `token` names the IPv6 resolution under way. -/
  | linkWait {hop : layer.Header (Frame U32)} {token : Option U64}
      (ready : (ipLayer R MB).header s.ip rq = ok (.Now hop, s.ip))
      (later : linkTakes.LayerInst.header s.link hop.requested = ok (.Later, s.link))
      (wanted : linkTakes.LayerInst.want s.link s.last_now hop.requested = ok s'.link)
      (resolving : linkTakes.LayerInst.resolving_v6 s'.link hop.requested = ok (token, s'.link))
      (ip : s'.ip = s.ip) :
      TcpRetryCrossed s s' rq (token.toList.map fun t => .resolving t.val) [] none
  | linkRefused {hop : layer.Header (Frame U32)} {why told : SendRefusal}
      (ready : (ipLayer R MB).header s.ip rq = ok (.Now hop, s.ip))
      (never : linkTakes.LayerInst.header s.link hop.requested = ok (.Never why, s.link))
      (passed : tx.transport_refusal why hop.len = ok told)
      (link : s'.link = s.link) (ip : s'.ip = s.ip) :
      TcpRetryCrossed s s' rq [.above (.request hop.requested), .up (.never why)]
        [.above (.request rq), .down (.request hop.requested), .unsent why, .up (.never told)] (some told)

private theorem ip_header_read {ip : StackDriven.IpState R MB} {rq : IpSend U32 Unit}
    {answer : layer.Sending (Frame U32) SendRefusal} (run : (ipLayer R MB).header ip rq = ok (answer, ip)) :
    fictionet_layer_ip.Host.header_for (StackEffect.Tx.ipMem R MB) ip.host rq = ok answer := by
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
    _ ip rq = _ at run
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header at run
  obtain ⟨_, read, rest⟩ := Library.bind_ok_inv run
  rw [read, (Library.ok_pair_inj rest).1]

private theorem quiet_on_time {E B U W D : Type} {r : Rfc E B U W D} (l : List E) (a : Nat) :
    r.At a [] ∧ OnTime r l [] a a :=
  ⟨(fun _ member => by cases member), (fun recoverable => by simpa using recoverable)⟩

/-- The returned stack with these histories. Every event is at the poll clock. -/
theorem tcp_step_retry_crossed_of_run {isIp : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {now : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    {pack : LinkBundlePack linkBase mtu E}
    {ll : List E} {lh : List PollLinkEv} {il : List IpNativeRoutedEv} {ih : List IpEv}
    (step : iface.egress.InterfaceOf.tcp_step isIp driver tcp udp s now dev set = ok (.Retry, s', dev', set'))
    (lower : ColdWildcardIngressLower pack cfg e4 g4 g6 six ctor s.stack ll lh il ih)
    (ready : LowerStackReady s.stack) :
    ∃ unit offered told le lhe ie ihe,
      (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare set.tcp.host s.stack.last_now =
        ok (some unit, offered) ∧
      (∀ why, told = some why → (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unsent offered
        s.stack.last_now why = ok set'.tcp.host) ∧
      TcpRetryCrossed s.stack s'.stack unit.requested lhe ihe told ∧
      ColdWildcardLowerReturn pack cfg e4 g4 g6 six ctor { s.stack with turn := .Second } s'.stack
        ll lh il ih le lhe ie ihe ∧
      linkDeviceFrames lhe = [] := by
  have ipTime := lower.ip.clock lower.clock
  have clause (rq : IpSend U32 Unit) := lower.ip.header rq
  have readyOut := (tcp_step_retry_ready isIp driver tcp udp step ready).1
  have linkQuiet := quiet_on_time (r := pack.r₁) ll (pack.r₁.clock ll s.stack.last_now)
  have ipQuiet := quiet_on_time (r := ipNativeRoutedRfc cfg e4 g4 g6 six) il (callTime s.stack.last_now)
  cases tcp_step_retry_operations step with
  | ipWait prepared later wanted _ iface _ _ _ _ =>
    subst iface
    exact ⟨_, _, none, [], [], [], [], prepared, (fun _ no => by cases no), .ipWait later rfl,
      { lower := by simp only [List.append_nil]; exact ⟨lower.link, lower.ip.want_keeps wanted,
          by dsimp only; rw [ip_want_keeps_now wanted]; exact lower.clock⟩
        linkAt := linkQuiet.1, linkOnTime := linkQuiet.2, ipAt := ipQuiet.1, ipOnTime := ipQuiet.2
        stack := rfl, ready := readyOut }, rfl⟩
  | @ipRefused _ _ _ _ _ _ _ _ unit _ _ why prepared never unsent iface _ _ sockets _ =>
    subst iface
    obtain ⟨_, read, _, _, refused⟩ := clause unit.requested
    cases Library.ok_inj (read.symm.trans (ip_header_read never))
    obtain ⟨ie, ip, ipAt, ipOnTime⟩ := refused why rfl s.stack.last_now
    rw [ipTime] at ipAt ipOnTime
    exact ⟨_, _, some why, [], [], ie, _, prepared, (fun _ told => by cases told; rw [sockets]; exact unsent),
      .ipRefused never rfl rfl,
      { lower := by simp only [List.append_nil]; exact ⟨lower.link, ip, lower.clock⟩
        linkAt := linkQuiet.1, linkOnTime := linkQuiet.2, ipAt,
        ipOnTime := ipOnTime _ le_rfl, stack := rfl, ready := readyOut }, rfl⟩
  | @familyDisabled _ _ _ _ _ _ _ _ unit _ _ hop prepared _ _ _ headed _ unsent iface _ _ sockets _ =>
    subst iface
    obtain ⟨_, read, now_, _, _⟩ := clause unit.requested
    cases Library.ok_inj (read.symm.trans (ip_header_read headed))
    obtain ⟨_, passed, events⟩ := (now_ hop rfl).2 .LocalNetwork true
    cases Library.ok_inj passed
    obtain ⟨ie, ip, ipAt, ipOnTime⟩ := events s.stack.last_now
    rw [ipTime] at ipAt ipOnTime
    exact ⟨_, _, some .LocalNetwork, [], [], ie, _, prepared,
      (fun _ told => by cases told; rw [sockets]; exact unsent), .familyDisabled headed rfl rfl,
      { lower := by simp only [List.append_nil]; exact ⟨lower.link, ip, lower.clock⟩
        linkAt := linkQuiet.1, linkOnTime := linkQuiet.2, ipAt,
        ipOnTime := ipOnTime _ le_rfl, stack := rfl, ready := readyOut }, rfl⟩
  | @ethLinkWait _ _ _ _ _ _ _ _ _ _ _ hop waiting token prepared _ headed _ _ later wanted resolving _ _ iface
      _ _ _ _ =>
    subst iface
    obtain ⟨_, le, ran, reached, linkAt, linkOnTime⟩ := pack.m₁.want s.stack.last_now hop.requested lower.link
    cases Library.ok_inj (ran.symm.trans wanted)
    obtain ⟨_, named, reached⟩ := pack.resolving hop.requested reached
    cases (Library.ok_pair_inj (named.symm.trans resolving)).1
    refine ⟨_, _, none, le, _, [], [], prepared, (fun _ no => by cases no),
      .linkWait headed later wanted resolving rfl,
      { lower := by simp only [List.append_nil]; exact ⟨reached, lower.ip, lower.clock⟩
        linkAt, linkOnTime, ipAt := ipQuiet.1, ipOnTime := ipQuiet.2, stack := rfl, ready := readyOut }, ?_⟩
    cases token <;> rfl
  | @ethLinkRefused _ _ _ _ _ _ _ unit _ _ hop why told prepared _ headed _ _ never passed unsent iface
      _ _ sockets _ =>
    subst iface
    obtain ⟨_, read, now_, _, _⟩ := clause unit.requested
    cases Library.ok_inj (read.symm.trans (ip_header_read headed))
    obtain ⟨_, translated, events⟩ := (now_ hop rfl).2 why true
    have small : hop.len.val ≤ U32.max := by
      have := (IpLayerPads.header_shape (StackEffect.Tx.ipMem R MB) s.stack.ip _ _ (ip_header_read headed)).1
      scalar_tac
    have same : tx.transport_refusal why hop.len = ok _ :=
      (StackGlue.ip_prepared_refusal_eq s.stack.ip why hop.len small).symm.trans translated
    cases Library.ok_inj (same.symm.trans passed)
    obtain ⟨ie, ip, ipAt, ipOnTime⟩ := events s.stack.last_now
    rw [ipTime] at ipAt ipOnTime
    obtain ⟨_, _, ran, _, _, _, _, refused⟩ := pack.m₁.header hop.requested lower.link
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans never)
    obtain ⟨le, link, linkAt, linkOnTime⟩ := refused why rfl s.stack.last_now
    exact ⟨_, _, some told, le, _, ie, _, prepared, (fun _ eq => by cases eq; rw [sockets]; exact unsent),
      .linkRefused headed never passed rfl rfl,
      { lower := ⟨link, ip, lower.clock⟩
        linkAt, linkOnTime, ipAt,
        ipOnTime := ipOnTime _ le_rfl, stack := rfl, ready := readyOut }, rfl⟩

#print axioms tcp_step_retry_crossed_of_run

end StackGlue.Poll
