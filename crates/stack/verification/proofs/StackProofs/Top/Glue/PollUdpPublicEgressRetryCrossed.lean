import StackProofs.Top.Glue.PollUdpRetryOperations
import StackProofs.Top.Glue.PollLinkDeviceFramesSend

/-! # What IP and Link did with a SEND that a transport step could not send

Both transports ask IP and Link the same way, so `TransportRetryCrossed` names
no transport. It has one case for each native path to `.Retry`, the stack each
one wrote back, and what crossed IP and Link in order. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams (IpSend SendRefusal)
open fictionet_interface_packets (Frame)
open Machines Machines.Calls IpLayerTop
open StackDriven.Prepare (ipLayer)
open StackGlue (udpLayer)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}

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
inductive TransportRetryCrossed (isIp : Bool) (s s' : stackOn! lm im) (rq : IpSend U32 Unit) :
    TransportRetryAnswer → List PollLinkEv → List IpEv → Prop
  /-- IP has to wait. It recorded its wake. -/
  | ipWait
      (header : (ipLayer im).header s.ip rq = ok (.Later, s.ip))
      (want : (ipLayer im).want s.ip s.last_now rq = ok s'.ip)
      (stack : s' = { s with ip := s'.ip, turn := s'.turn }) :
      TransportRetryCrossed isIp s s' rq (.later none) [] []
  /-- IP refused the SEND. -/
  | ipRefused {why : SendRefusal}
      (header : (ipLayer im).header s.ip rq = ok (.Never why, s.ip))
      (stack : s' = { s with turn := s'.turn }) :
      TransportRetryCrossed isIp s s' rq (.never why) [] [.above (.request rq), .up (.never why)]
  /-- On bare IP, IP has a next hop but the interface does not carry IPv6. Link
  is asked only about the family, so its history stays. -/
  | bareDisabled {hd : layer.Header (Frame U32)} (bare : isIp = true)
      (header : (ipLayer im).header s.ip rq = ok (.Now hd, s.ip))
      (family : fictionet_layer_link.Link.supports_family lm.mem s.link rq.destination = ok false)
      (stack : s' = { s with turn := s'.turn }) :
      TransportRetryCrossed isIp s s' rq (.never .LocalNetwork) []
        [.above (.request rq), .down (.request hd.requested), .unsent .LocalNetwork,
          .up (.never .LocalNetwork)]
  /-- Link has no address for the next hop IP chose. It recorded that it wants
  one, and named the IPv6 lookup if there is one. -/
  | linkWait {hd : layer.Header (Frame U32)} {token : Option U128} (ethernet : isIp = false)
      (header : (ipLayer im).header s.ip rq = ok (.Now hd, s.ip))
      (linkHeader : lm.takes.LayerInst.header s.link hd.requested = ok (.Later, s.link))
      (want : lm.takes.LayerInst.want s.link s.last_now hd.requested = ok s'.link)
      (resolving : lm.takes.LayerInst.resolving_v6 s'.link hd.requested = ok (token, s'.link))
      (stack : s' = { s with
        link := s'.link, turn := s'.turn,
        link_due := if s'.link.due < s'.link.arp_due then s'.link.due else s'.link.arp_due }) :
      TransportRetryCrossed isIp s s' rq (.later token) (token.toList.map fun t => .resolving t.val) []
  /-- Link has no address for the next hop IP chose, and the stack put the
  lookup off so other output goes first. Link and IP stayed in place; `token`
  names an already-running IPv6 lookup if there is one. -/
  | linkPutOff {hd : layer.Header (Frame U32)} {token : Option U128} (ethernet : isIp = false)
      (header : (ipLayer im).header s.ip rq = ok (.Now hd, s.ip))
      (linkHeader : lm.takes.LayerInst.header s.link hd.requested = ok (.Later, s.link))
      (resolving : lm.takes.LayerInst.resolving_v6 s.link hd.requested = ok (token, s.link))
      (stack : s' = { s with
        turn := s'.turn, lookups := .PutOff,
        link_due := if s.link.due < s.link.arp_due then s.link.due else s.link.arp_due })
      (nextPass : tx.Stack.lookups_next lm.mem im.mem s' = ok (true, { s' with lookups := .Now })) :
      TransportRetryCrossed isIp s s' rq (.later token) (token.toList.map fun t => .resolving t.val) []
  /-- Link refused the frame to the next hop IP chose. `why` is Link's reason and
  `told` is what the transport hears. -/
  | linkRefused {hd : layer.Header (Frame U32)} {why told : SendRefusal} (ethernet : isIp = false)
      (header : (ipLayer im).header s.ip rq = ok (.Now hd, s.ip))
      (linkHeader : lm.takes.LayerInst.header s.link hd.requested = ok (.Never why, s.link))
      (translated : tx.transport_refusal why hd.len = ok told)
      (stack : s' = { s with turn := s'.turn }) :
      TransportRetryCrossed isIp s s' rq (.never told)
        [.above (.request hd.requested), .up (.never why)]
        [.above (.request rq), .down (.request hd.requested), .unsent why, .up (.never told)]

/-- No Link history item of a step that sent nothing is a device frame. -/
theorem TransportRetryCrossed.no_device_frames {isIp : Bool} {s s' : stackOn! lm im} {rq : IpSend U32 Unit}
    {answer : TransportRetryAnswer} {linkCrossed : List PollLinkEv} {ipCrossed : List IpEv}
    (crossed : TransportRetryCrossed isIp s s' rq answer linkCrossed ipCrossed) :
    linkDeviceFrames linkCrossed = [] := by
  cases crossed with
  | ipWait _ _ _ | ipRefused _ _ | bareDisabled _ _ _ _ | linkRefused _ _ _ _ _ => rfl
  | @linkWait _ token _ _ _ _ _ _ | @linkPutOff _ token _ _ _ _ _ _ => cases token <;> rfl

/-- The lookup the transport waits for is the one in Link's IPv6 neighbour table
for the next hop IP chose for this SEND. -/
theorem TransportRetryCrossed.token_names_next_hop {isIp : Bool} {s s' : stackOn! lm im} {rq : IpSend U32 Unit}
    {hop : U128} {linkCrossed : List PollLinkEv} {ipCrossed : List IpEv}
    (crossed : TransportRetryCrossed isIp s s' rq (.later (some hop)) linkCrossed ipCrossed) :
    isIp = false ∧ linkCrossed = [.resolving hop.val] ∧ ipCrossed = [] ∧
    ∃ (hd : layer.Header (Frame U32)) (address : Std.Array U8 16#usize) (index : Usize)
      (row : fictionet_layer_link.nd.Neighbour6),
      (ipLayer im).header s.ip rq = ok (.Now hd, s.ip) ∧ hd.requested.next_hop = .V6 address ∧
      index.val < s'.link.nd.cache.val.length ∧ s'.link.nd.cache.val[index.val]? = some row ∧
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
    rw [← linkEq] at inside there
    exact ⟨ethernet, rfl, rfl, _, address, index, row, header, next, inside, there, named, live, waits, same, nonzero⟩

end StackGlue.Poll
