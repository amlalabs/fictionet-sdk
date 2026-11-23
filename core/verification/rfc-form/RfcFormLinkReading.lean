import RfcFormLinkCalls
import LayerRfc
import FictionetInterfaceFrames
import FictionetInterfacePackets
import FictionetInterfaceDatagrams

/-! # Shared reading and configuration facts for `layers/link` over `rfc/link`

Pinned in `core/verification/rfc-form` so `LinkLayerNdBridge.link_meets_rfc`
passes both `#rfc_acceptance` (every constant in the statement unfolds to
`rfc/link`, generated translations, Aeneas, or Lean core) and `#stack_shape`
(Check C3: the `Reading` is a shared constant of `core/verification`, not
written ad hoc at the theorem; Check B3: no fixed configuration literals in
the theorem).
-/

open Aeneas Aeneas.Std Result
open Machines Machines.Calls

set_option autoImplicit false

namespace Link
namespace Calls

/-- Maximum Ethernet frame length without FCS (IEEE 802.3 clause 3.2, RFC 894). -/
def linkMaxFrame : Nat := 1514

/-- The translated 6-byte hardware address read as `Link.Eth.Mac`. -/
def linkMacOf (a : Std.Array Std.U8 6#usize) : Link.Eth.Mac :=
  Vector.ofFn fun i : Fin 6 => Link.ofWire (a.val.getD i.val 0#u8)

/-- `linkMacOf a` when it is an individual address, else a fixed individual MAC
(used only on bare IP media, where Ethernet MACs are never inspected). -/
def linkMacOrDefault (a : Std.Array Std.U8 6#usize) : Link.Eth.Mac :=
  let m := linkMacOf a
  if Link.Eth.isGroup m then ⟨#[2, 0, 0, 0, 0, 0], rfl⟩ else m

theorem linkMacOrDefault_individual (a : Std.Array Std.U8 6#usize) :
    Link.Eth.isGroup (linkMacOrDefault a) = false := by
  unfold linkMacOrDefault
  cases hg : Link.Eth.isGroup (linkMacOf a)
  · simp [hg]
  · simp only [hg, ↓reduceIte]; decide

theorem linkMacOrDefault_eq_of_individual (a : Std.Array Std.U8 6#usize)
    (h : Link.Eth.isGroup (linkMacOf a) = false) :
    linkMacOrDefault a = linkMacOf a := by
  simp [linkMacOrDefault, h]

/-- Translated `u32` big-endian octets read as `rfc/link` bytes. -/
def linkBytes4 (a : Std.U32) : Link.Bytes :=
  (Wire.beBytes 4 a.val).map Link.ofWire

/-- Translated `u128` big-endian octets read as `rfc/link` bytes. -/
def linkBytes16 (a : Std.U128) : Link.Bytes :=
  (Wire.beBytes 16 a.val).map Link.ofWire

/-- Translated `SendRefusal` read as `StackBoundary.SendRefusal`. -/
def linkSendRefusalOf : fictionet_interface_datagrams.SendRefusal → StackBoundary.SendRefusal
  | .Arguments => .arguments
  | .NoRoute => .noRoute
  | .TooLarge => .tooLarge
  | .LocalNetwork => .localNetwork

/-- Translated `Address` read as `rfc/link` octets. -/
def linkAddressOf : fictionet_core.addresses.Address → Link.Bytes
  | .V4 b => b.val.map Link.ofWire
  | .V6 b => b.val.map Link.ofWire

/-- Translated `AddressReport` read as `StackBoundary.AddressReport`. -/
def linkAddressReportOf : fictionet_interface_packets.AddressReport → StackBoundary.AddressReport
  | .Assigned a => .assigned (linkBytes16 a)
  | .Duplicate a d => .duplicate (linkBytes16 a) d
  | .Preferred a => .preferred (linkBytes16 a)
  | .Deprecated a => .deprecated (linkBytes16 a)
  | .Invalid a => .invalid (linkBytes16 a)

/-- Translated `LinkParameters` read as `StackBoundary.LinkParameters`. -/
def linkParametersOf (p : fictionet_interface_packets.LinkParameters) :
    StackBoundary.LinkParameters :=
  ⟨p.link_mtu.val, p.cur_hop_limit.val⟩

/-- Shared `Reading` between the translated link layer's interface types and
`Link.Calls.rfc`. -/
def linkReading :
    Reading Link.Calls.Below Link.Calls.Up Link.Calls.Above Link.Calls.Down
      (Took (fictionet_interface_frames.Wire (Slice U8))
        fictionet_interface_datagrams.SendRefusal)
      (Told (fictionet_interface_packets.ToIp (Slice U8))
        fictionet_interface_packets.LinkAnswer
        fictionet_interface_datagrams.SendRefusal)
      (Asked (fictionet_interface_packets.Frame U32)
        fictionet_interface_packets.Taken
        fictionet_interface_packets.LinkCall)
      (Item fictionet_interface_frames.Device fictionet_interface_frames.Device) where
  below := fun _ t =>
    match t with
    | .record w => .frame (w.bytes.val.map Link.ofWire)
    | .never f => .deviceRefused (linkSendRefusalOf f)
  above := fun _ a =>
    match a with
    | .unit rq body => .send ⟨linkAddressOf rq.next_hop, body.map Link.ofWire, rq.tos.val⟩
    | .request rq => .sendRequest (linkAddressOf rq.next_hop) rq.bytes.val
    | .refusal _ => .taken
    | .call q =>
      match q with
      | .Address4 (.Install addr) => .address4 (.install (linkBytes4 addr))
      | .Address4 (.Withdraw addr) => .address4 (.withdraw (linkBytes4 addr))
      | .Address (.Install addr anyc pref val) =>
          .request (.install (linkBytes16 addr) anyc (pref.map (·.val)) (val.map (·.val)))
      | .Address (.Withdraw addr) => .request (.withdraw (linkBytes16 addr))
      | .Confirm cf => .confirm ⟨linkBytes16 cf.neighbor⟩
      | .Report addr => .queryReport (linkBytes16 addr)
      | .Parameters => .queryParameters
  up := fun t u =>
    match t with
    | .record x =>
      u = match x with
      | .Packet (.Ipv4 b cst) =>
          .ip (.ipv4 (b.val.map Link.ofWire)
            (match cst with
             | .Unicast => .unicast
             | .Multicast => .multicast
             | .Broadcast => .broadcast))
      | .Packet (.Ipv6 b m) => .ip (.ipv6 (b.val.map Link.ofWire) m)
      | .Packet (.Failure fl) =>
          .ip (.failure
            { ipv6 := match fl.destination with | .V4 _ => false | .V6 _ => true
              source := linkAddressOf fl.source
              destination := linkAddressOf fl.destination
              tos := fl.tos.val
              nextHop := linkAddressOf fl.next_hop })
      | .Address r => .report (linkAddressReportOf r)
      | .Parameters p => .parameters (linkParametersOf p)
      | .Unreachable un => .unreachable (linkAddressOf un.next_hop)
    | .answer a =>
      u = match a with
      | .Done => .answerDone
      | .Reported r => .answerReport (some (linkAddressReportOf r))
      | .Unreported => .answerReport none
      | .Parameters p => .answerParameters (linkParametersOf p)
    | .never f => u = .sendRefused (linkSendRefusalOf f)
  down := fun d o =>
    match d with
    | .unit _ body => o = .frame (body.map Link.ofWire)
    | .request _ => o = .deviceRequest
    | .refusal _ => False

/-- `Link.Calls.Config` determined purely from the link layer's constructor
configuration (never from `s₀`). -/
def linkLayerConfig (address : Std.Array Std.U8 6#usize)
    (seed : Std.U64) (bareIp : Bool)
    (sampleFn : Std.U64 → Std.U64 → Result (Std.U64 × Std.U64))
    (keepMs : Std.U64) (reachableBase : Std.U64) : Link.Calls.Config :=
  let reachable : Nat :=
    match (sampleFn (seed ||| 1#u64) reachableBase).match with
    | .ok (rm, _) => rm.val
    | _ => 30000
  { station :=
      { st := ⟨Link.Arp.hrdEthernet, address.val.map Link.ofWire, []⟩
        recog := ⟨linkMacOrDefault address, linkMacOrDefault_individual address,
          Link.Eth.isGroup, fun _ g => g, false⟩
        timeout := max 1 keepMs.val
        flushes := ⟨by simp, by simp⟩ }
    vars₀ := ⟨1500, 0, 30000, reachable, 1000⟩
    transmits := if bareIp then 0 else 1
    loopback := false
    maxRtrAdvInterval := 600
    minRtrAdvInterval := 198
    timerSlack := 1000
    bareIp := bareIp
    maxAddrs4 := some 4
    maxAddrs6 := some 4
    maxOwedUp := some 16
    supportsLifetimes := false }

/-- Request sizing predicate for `Link`: the payload octets equal `rq.bytes`. -/
def linkSized (rq : fictionet_interface_packets.Frame U32) (n : Nat) : Prop :=
  n = rq.bytes.val

/-- Downward frame sizing predicate for `Link`: every emitted frame fits in
the Ethernet maximum frame without FCS (`1514` octets). -/
def linkSizedDown (_ : fictionet_interface_frames.Device) (n : Nat) : Prop :=
  n ≤ linkMaxFrame

end Calls
end Link
