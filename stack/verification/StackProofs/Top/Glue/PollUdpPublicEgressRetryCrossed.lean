import StackProofs.Top.Glue.PollUdpRetryOperations
import StackProofs.Top.Glue.PollLinkDeviceFramesSend

/-! # What IP and Link did with a SEND that a transport step could not send

Both transports ask IP and Link the same way, so `TransportRetryCrossed` names
no transport. It has one case for each native path to `.Retry`, the stack each
one wrote back, and what crossed IP and Link in order. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend SendRefusal)
open fictionet_interface_packets (Frame)
open Machines Machines.Calls IpLayerTop
open StackDriven.Prepare (ipLayer linkTakes)
open StackEffect.Tx (linkMem)
open StackGlue (udpLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- The answer a transport got for the SEND it offered, when nothing was sent. -/
inductive TransportRetryAnswer where
  /-- Try again later. `token` is the IPv6 lookup Link named, if it named one. -/
  | later (token : Option U128)
  /-- It can never be sent, for the reason `why`. -/
  | never (why : SendRefusal)

/-- The SEND error the transport owes its caller after this answer. -/
def TransportRetryAnswer.owes : TransportRetryAnswer → Option SendRefusal
  | .later _ => none
  | .never why => some why

/-- The native answer to the SEND `rq` from the stack `s`, the stack `s'` it left,
and what crossed Link and IP, in order. Only the fields named in `stack` differ. -/
inductive TransportRetryCrossed (isIp : Bool) (s s' : Stack R MB) (rq : IpSend U32 Unit) :
    TransportRetryAnswer → List PollLinkEv → List IpEv → Prop
  /-- IP has to wait. It recorded its wake. -/
  | ipWait
      (header : (ipLayer R MB).header s.ip rq = ok (.Later, s.ip))
      (want : (ipLayer R MB).want s.ip s.last_now rq = ok s'.ip)
      (stack : s' = { s with ip := s'.ip, turn := s'.turn }) :
      TransportRetryCrossed isIp s s' rq (.later none) [] []
  /-- IP refused the SEND. -/
  | ipRefused {why : SendRefusal}
      (header : (ipLayer R MB).header s.ip rq = ok (.Never why, s.ip))
      (stack : s' = { s with turn := s'.turn }) :
      TransportRetryCrossed isIp s s' rq (.never why) [] [.above (.request rq), .up (.never why)]
  /-- On bare IP, IP has a next hop but the interface does not carry IPv6. Link
  is asked only about the family, so its history stays. -/
  | bareDisabled {hd : layer.Header (Frame U32)} (bare : isIp = true)
      (header : (ipLayer R MB).header s.ip rq = ok (.Now hd, s.ip))
      (family : fictionet_layer_link.Link.supports_family linkMem s.link rq.destination = ok false)
      (stack : s' = { s with turn := s'.turn }) :
      TransportRetryCrossed isIp s s' rq (.never .LocalNetwork) []
        [.above (.request rq), .down (.request hd.requested), .unsent .LocalNetwork,
          .up (.never .LocalNetwork)]
  /-- Link has no address for the next hop IP chose. It recorded that it wants
  one, and named the IPv6 lookup if there is one. -/
  | linkWait {hd : layer.Header (Frame U32)} {token : Option U128} (ethernet : isIp = false)
      (header : (ipLayer R MB).header s.ip rq = ok (.Now hd, s.ip))
      (linkHeader : linkTakes.LayerInst.header s.link hd.requested = ok (.Later, s.link))
      (want : linkTakes.LayerInst.want s.link s.last_now hd.requested = ok s'.link)
      (resolving : linkTakes.LayerInst.resolving_v6 s'.link hd.requested = ok (token, s'.link))
      (stack : s' = { s with
        link := s'.link, turn := s'.turn,
        link_due := if s'.link.due < s'.link.arp_due then s'.link.due else s'.link.arp_due }) :
      TransportRetryCrossed isIp s s' rq (.later token) (token.toList.map fun t => .resolving t.val) []
  /-- Link has no address for the next hop IP chose, and the stack put the
  lookup off so other output goes first. Link and IP stayed in place; `token`
  names an already-running IPv6 lookup if there is one. -/
  | linkPutOff {hd : layer.Header (Frame U32)} {token : Option U128} (ethernet : isIp = false)
      (header : (ipLayer R MB).header s.ip rq = ok (.Now hd, s.ip))
      (linkHeader : linkTakes.LayerInst.header s.link hd.requested = ok (.Later, s.link))
      (resolving : linkTakes.LayerInst.resolving_v6 s.link hd.requested = ok (token, s.link))
      (stack : s' = { s with
        turn := s'.turn, lookups := .PutOff,
        link_due := if s.link.due < s.link.arp_due then s.link.due else s.link.arp_due })
      (nextPass : tx.Stack.lookups_next s' = ok (true, { s' with lookups := .Now })) :
      TransportRetryCrossed isIp s s' rq (.later token) (token.toList.map fun t => .resolving t.val) []
  /-- Link refused the frame to the next hop IP chose. `why` is Link's reason and
  `told` is what the transport hears. -/
  | linkRefused {hd : layer.Header (Frame U32)} {why told : SendRefusal} (ethernet : isIp = false)
      (header : (ipLayer R MB).header s.ip rq = ok (.Now hd, s.ip))
      (linkHeader : linkTakes.LayerInst.header s.link hd.requested = ok (.Never why, s.link))
      (translated : tx.transport_refusal why hd.len = ok told)
      (stack : s' = { s with turn := s'.turn }) :
      TransportRetryCrossed isIp s s' rq (.never told)
        [.above (.request hd.requested), .up (.never why)]
        [.above (.request rq), .down (.request hd.requested), .unsent why, .up (.never told)]

/-- The UDP calls of a step at `now` from `u` to `u'` that answered `.Retry`:
`prepare` offered `unit` and left `ready`, and `answer` was written back. -/
inductive UdpRetryCalls (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr) (now : U64)
    (u ready u' : fictionet_layer_udp.Udp UM U P Rows Addr) (unit : layer.Header (IpSend U32 Unit)) :
    TransportRetryAnswer → Prop
  | later {marked : fictionet_layer_udp.Udp UM U P Rows Addr} {token : Option U128}
      (prepare : (udpLayer mem).prepare u now = ok (some unit, ready))
      (recorded : (match (generalizing := false) token with
        | none => ok ready
        | some hop => (udpLayer mem).waiting_for_v6 ready hop) = ok marked)
      (deferred : (udpLayer mem).deferred marked now = ok u') :
      UdpRetryCalls mem now u ready u' unit (.later token)
  | never {why : SendRefusal}
      (prepare : (udpLayer mem).prepare u now = ok (some unit, ready))
      (unsent : (udpLayer mem).unsent ready now why = ok u') :
      UdpRetryCalls mem now u ready u' unit (.never why)

theorem UdpRetryCalls.prepared {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr} {now : U64}
    {u ready u' : fictionet_layer_udp.Udp UM U P Rows Addr} {unit : layer.Header (IpSend U32 Unit)}
    {answer : TransportRetryAnswer} (calls : UdpRetryCalls mem now u ready u' unit answer) :
    (udpLayer mem).prepare u now = ok (some unit, ready) := by
  cases calls <;> assumption

/-- No Link history item of a step that sent nothing is a device frame. -/
theorem TransportRetryCrossed.no_device_frames {isIp : Bool} {s s' : Stack R MB} {rq : IpSend U32 Unit}
    {answer : TransportRetryAnswer} {linkCrossed : List PollLinkEv} {ipCrossed : List IpEv}
    (crossed : TransportRetryCrossed isIp s s' rq answer linkCrossed ipCrossed) :
    linkDeviceFrames linkCrossed = [] := by
  cases crossed with
  | ipWait _ _ _ | ipRefused _ _ | bareDisabled _ _ _ _ | linkRefused _ _ _ _ _ => rfl
  | @linkWait _ token _ _ _ _ _ _ | @linkPutOff _ token _ _ _ _ _ _ => cases token <;> rfl

/-- The lookup the transport waits for is the one in Link's IPv6 neighbour table
for the next hop IP chose for this SEND. -/
theorem TransportRetryCrossed.token_names_next_hop {isIp : Bool} {s s' : Stack R MB} {rq : IpSend U32 Unit}
    {hop : U128} {linkCrossed : List PollLinkEv} {ipCrossed : List IpEv}
    (crossed : TransportRetryCrossed isIp s s' rq (.later (some hop)) linkCrossed ipCrossed) :
    isIp = false ∧ linkCrossed = [.resolving hop.val] ∧ ipCrossed = [] ∧
    ∃ (hd : layer.Header (Frame U32)) (address : Std.Array U8 16#usize) (index : Usize)
      (row : fictionet_layer_link.nd.Neighbour6),
      (ipLayer R MB).header s.ip rq = ok (.Now hd, s.ip) ∧ hd.requested.next_hop = .V6 address ∧
      index.val < 8 ∧ s'.link.nd.cache.val[index.val]? = some row ∧
      row.address = core.num.U128.from_be_bytes address ∧ row.failed = false ∧
      row.entry.reach = .Incomplete ∧ core.num.U128.from_be_bytes address = hop ∧ hop ≠ 0#u128 := by
  cases crossed with
  | linkWait ethernet header _ _ resolving _ =>
    obtain ⟨_, read, found⟩ := LinkEffect.resolving_v6_read s'.link _
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj (read.symm.trans resolving))
    obtain ⟨address, index, row, next, _, inside, there, named, live, waits, same, nonzero⟩ := found hop rfl
    exact ⟨ethernet, rfl, rfl, _, address, index, row, header, next, inside, there, named, live, waits, same, nonzero⟩
  | linkPutOff ethernet header _ resolving stack _ =>
    have linkEq : s'.link = s.link := by rw [stack]
    obtain ⟨_, read, found⟩ := LinkEffect.resolving_v6_read s.link _
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj (read.symm.trans resolving))
    obtain ⟨address, index, row, next, _, inside, there, named, live, waits, same, nonzero⟩ := found hop rfl
    rw [← linkEq] at there
    exact ⟨ethernet, rfl, rfl, _, address, index, row, header, next, inside, there, named, live, waits, same, nonzero⟩

/-- Every native path of `udp_step` to `.Retry`, on both media. -/
theorem udp_step_retry_crossed_of_run {isIp : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (step : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev set =
      ok (.Retry, s', dev', set')) :
    ∃ unit ready answer linkCrossed ipCrossed,
      UdpRetryCalls udp.fictionet_layer_udpmemoryMemoryInst s.stack.last_now set.udp.udp ready
        set'.udp.udp unit answer ∧
      TransportRetryCrossed isIp s.stack s'.stack unit.requested answer linkCrossed ipCrossed := by
  cases udp_step_retry_operations isIp driver tcp udp step with
  | ipWait unit ready _ _ taken header want deferred _ _ _ state socks =>
    subst state socks
    exact ⟨unit, ready, _, _, _, .later (token := none) taken rfl deferred, .ipWait header want rfl⟩
  | ipRefused unit ready _ _ taken header unsent _ _ _ state socks =>
    subst state socks
    exact ⟨unit, ready, _, _, _, .never taken unsent, .ipRefused header rfl⟩
  | bareDisabled bare unit ready _ _ taken header family _ _ _ unsent _ _ _ state socks =>
    subst state socks
    exact ⟨unit, ready, _, _, _, .never taken unsent, .bareDisabled bare header family rfl⟩
  | ethLinkWait ethernet unit ready _ _ _ _ _ taken header _ _ linkHeader want resolving wait deferred
      _ _ _ state socks =>
    subst state socks
    exact ⟨unit, ready, _, _, _, .later taken wait deferred,
      .linkWait ethernet header linkHeader want resolving rfl⟩
  | ethLookupPutOff ethernet unit ready _ _ _ _ taken header _ _ linkHeader resolving wait deferred
      _ _ _ state nextPass socks =>
    subst state socks
    exact ⟨unit, ready, _, _, _, .later taken wait deferred,
      .linkPutOff ethernet header linkHeader resolving rfl nextPass⟩
  | ethLinkRefused ethernet unit ready _ _ _ _ taken header _ _ linkHeader translated unsent _ _ _ state
      socks =>
    subst state socks
    exact ⟨unit, ready, _, _, _, .never taken unsent, .linkRefused ethernet header linkHeader translated rfl⟩

end StackGlue.Poll
