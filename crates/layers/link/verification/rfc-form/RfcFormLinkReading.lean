import RfcFormLinkCalls
import RfcTags
import LayerRfc
import FictionetInterfaceFrames
import FictionetInterfacePackets
import FictionetInterfaceDatagrams
import FictionetCore

/-! # Shared reading and configuration facts for `crates/layers/link` over `rfc/link`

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

/-- Maximum emitted Ethernet frame length without FCS on a device carrying
IP datagrams up to `deviceMtu` octets (RFC 894 minimum 60 octets, else
14-octet Ethernet header plus `deviceMtu`). -/
def linkMaxFrameFor (deviceMtu : Std.U32) : Nat :=
  max 60 (14 + deviceMtu.val)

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
  | .TooLarge _ => .tooLarge
  | .LocalNetwork => .localNetwork
  | .AddressUnreachable6 => .addressUnreachable6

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

/-- Translated `LinkParameters` read as `StackBoundary.LinkParameters`: the
router zero is none. -/
def linkParametersOf (p : fictionet_interface_packets.LinkParameters) :
    StackBoundary.LinkParameters :=
  ⟨p.link_mtu.val, p.cur_hop_limit.val,
    if p.router = 0#u128 then none else some (linkBytes16 p.router)⟩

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
      | .Unreachable un =>
          .unreachable (linkAddressOf un.next_hop) (match un.reason with | .NoAnswer => true | _ => false)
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
  deferred := fun _ => some .later

/-
How each field of `linkLayerConfig` is chosen, as the tags after the
definition record: `rfc_optional` where the RFC makes the branch optional
(the field's docstring quotes it), `rfc_from_config` where the value is the
one the Rust constructor builds from its configuration.
* `vars₀`: from the configuration (`ReachableTime` is drawn from the
  stream of the constructor's `NdSource`); the other variables are RFC 4861 section 10's
  defaults and RFC 2464 section 2's MTU.
* `transmits`: optional. 1 on Ethernet (the default); 0 on a bare IP medium,
  which carries no Neighbor Discovery: RFC 4862 sections 5.1 and 5.4 below.
* `loopback`: from the configuration (false: the host uses enhanced
  Duplicate Address Detection nonces rather than a multicast loopback flag).
* `enhancedDad`: from the configuration (true: enhanced Duplicate Address
  Detection with a six-octet Nonce option per test, as documented in
  `rfc/link/DEVIATIONS.md`).
* `timerSlack`: from the configuration (the reading's scheduling slack past
  an RFC deadline; not an RFC value).
* `maxAddrs4`, `maxAddrs6`: from the configuration (`ADDRESSES = 4`).
* `maxRouters`: from the router arena's size, at least two (`ROUTERS6 = 2`;
  RFC 4861 section 6.3.4).
* `maxOwedUp`: from the configuration (`Config::upward_notices`).
* `maxResolutionOwedUp`: the physical capacity including reserved failure reports, the size of the notice arena
  (`Link::new` takes none with less than a place for each neighbour that can fail beside the ordinary ones).
* `supportsLifetimes`: from the configuration (false: no finite lifetime is
  handed to the link while stateless autoconfiguration is outside the
  claim).
* `station.recog.active := isGroup`: optional, RFC 1112 section 7.3 below.
-/
/-
RFC 4862, verbatim:

5.1.  Node Configuration Variables

   DupAddrDetectTransmits  The number of consecutive Neighbor
      Solicitation messages sent while performing Duplicate Address
      Detection on a tentative address.  A value of zero indicates that
      Duplicate Address Detection is not performed on tentative
      addresses.
-/
/-
RFC 4862, verbatim:

5.4.  Duplicate Address Detection

   -  An interface whose DupAddrDetectTransmits variable is set to zero
      does not perform Duplicate Address Detection.
-/
/-
RFC 1112, verbatim:

7.3. Extensions to the Local Network Service Interface

   Any local network module is
   free to ignore LeaveLocalGroup requests, and may deliver up packets
   destined to more addresses than just those specified in
   JoinLocalGroup requests, if it is unable to filter incoming packets
   adequately.
-/
/-- The places of a storage read through `AsRef`, in order. -/
def placesOf {X T : Type} (asRef : core.convert.AsRef X (Slice T)) (storage : X) : List T :=
  match (asRef.as_ref storage).match with
  | .ok s => s.val
  | _ => []

/-- Number of places in the router arena read through `AsRef`, at least two
(RFC 4861 section 6.3.4). -/
def linkRouterPlaces {R T : Type}
    (asRef : core.convert.AsRef R (Slice T)) (routers : R) : Nat :=
  match (asRef.as_ref routers).match with
  | .ok s => max 2 s.val.length
  | _ => 2

/-- `Link.Calls.Config` determined purely from the link layer's constructor
configuration (never from `s₀`). -/
def linkLayerConfig (address : Std.Array Std.U8 6#usize)
    (source : fictionet_core.entropy.NdSource) (bareIp : Bool)
    (sampleFn : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20 → Std.U64 →
      Result (Std.U64 × fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20))
    (keepMs : Std.U64) (unreachableMs : Std.U64) (upwardNotices : Std.Usize)
    (reachableBase : Std.U64) (routerPlaces noticePlaces : Nat) (deviceMtu : Std.U32) : Link.Calls.Config :=
  let reachable : Nat :=
    match (do let random ← source.into_stream; sampleFn random reachableBase).match with
    | .ok (rm, _) => rm.val
    | _ => 30000
  { station :=
      { st := ⟨Link.Arp.hrdEthernet, address.val.map Link.ofWire, []⟩
        recog := ⟨linkMacOrDefault address, linkMacOrDefault_individual address,
          Link.Eth.isGroup, fun _ g => g, false⟩
        timeout := max 1 keepMs.val
        flushes := ⟨by simp, by simp⟩
        deviceMtu := deviceMtu.val }
    vars₀ := ⟨deviceMtu.val, 0, 30000, reachable, 1000⟩
    transmits := if bareIp then 0 else 1
    loopback := false
    maxRtrAdvInterval := 600
    minRtrAdvInterval := 198
    timerSlack := 1000
    bareIp := bareIp
    maxAddrs4 := some 4
    maxAddrs6 := some 4
    maxRouters := some (max 2 routerPlaces)
    maxOwedUp := some upwardNotices.val
    maxResolutionOwedUp := some noticePlaces
    supportsLifetimes := false
    unreachableMs := unreachableMs.val
    answerOnlyKnownNs := true
    allowClaimEviction := true
    deviceMtu := deviceMtu.val
    configuredMtuBound := true
    enhancedDad := true }

attribute [rfc_from_config] Link.Calls.Config.station Link.Calls.Config.vars₀
  Link.Calls.Config.loopback Link.Calls.Config.timerSlack Link.Calls.Config.bareIp
  Link.Calls.Config.maxAddrs4 Link.Calls.Config.maxAddrs6 Link.Calls.Config.maxRouters
  Link.Calls.Config.maxOwedUp Link.Calls.Config.maxResolutionOwedUp
  Link.Calls.Config.supportsLifetimes Link.Calls.Config.unreachableMs
  Link.Calls.Config.answerOnlyKnownNs Link.Calls.Config.allowClaimEviction
  Link.Calls.Config.deviceMtu Link.Calls.Config.configuredMtuBound Link.Calls.Config.enhancedDad

/-- The reading tests each tentative address with one solicitation on
Ethernet and runs no test on a bare IP medium, which carries no Neighbor
Discovery. -/
@[rfc_optional Link.Calls.Config.transmits]
theorem linkLayerConfig_transmits (address : Std.Array Std.U8 6#usize)
    (source : fictionet_core.entropy.NdSource) (bareIp : Bool)
    (sampleFn : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20 → Std.U64 →
      Result (Std.U64 × fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20))
    (keepMs unreachableMs : Std.U64) (upwardNotices : Std.Usize) (reachableBase : Std.U64)
    (routerPlaces noticePlaces : Nat) (deviceMtu : Std.U32) :
    (linkLayerConfig address source bareIp sampleFn keepMs unreachableMs upwardNotices reachableBase
      routerPlaces noticePlaces deviceMtu).transmits =
      if bareIp then 0 else 1 := rfl

/-- The reading's MAC accepts every group address, as the Rust hands up every
frame to a group address. -/
@[rfc_optional Link.Eth.Recognition.active]
theorem linkLayerConfig_active (address : Std.Array Std.U8 6#usize)
    (source : fictionet_core.entropy.NdSource) (bareIp : Bool)
    (sampleFn : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20 → Std.U64 →
      Result (Std.U64 × fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20))
    (keepMs unreachableMs : Std.U64) (upwardNotices : Std.Usize) (reachableBase : Std.U64)
    (routerPlaces noticePlaces : Nat) (deviceMtu : Std.U32) :
    (linkLayerConfig address source bareIp sampleFn keepMs unreachableMs upwardNotices reachableBase
      routerPlaces noticePlaces deviceMtu).station.recog.active =
      Link.Eth.isGroup := rfl

/-- Request sizing predicate for `Link`: the payload octets equal `rq.bytes`. -/
def linkSized (rq : fictionet_interface_packets.Frame U32) (n : Nat) : Prop :=
  n = rq.bytes.val

/-- Downward frame sizing predicate for `Link`: every emitted frame fits in
the Ethernet maximum frame without FCS (`1514` octets). -/
def linkSizedDown (_ : fictionet_interface_frames.Device) (n : Nat) : Prop :=
  n ≤ linkMaxFrame

/-- Downward frame sizing predicate for `Link` on a device carrying datagrams
up to `deviceMtu` octets: every emitted frame fits in `linkMaxFrameFor deviceMtu`. -/
def linkSizedDownFor (deviceMtu : Std.U32) (_ : fictionet_interface_frames.Device)
    (n : Nat) : Prop :=
  n ≤ linkMaxFrameFor deviceMtu

end Calls
end Link
