import IpLayer.Top.Form.ExceptIds4
import RfcFormTcpRowRuns
import StackProofs.Acceptance.Answered
import StackProofs.Acceptance.ProgramCall
import StackProofs.Acceptance.LinkRules
import StackProofs.Acceptance.Datagrams
import StackProofs.Acceptance.Inside

/-! # The rules of the four layers, with the settings a program gave

`Settings` is what a network was made with, `Records` the history of each layer, and
`linkRules`, `ipRules`, `tcpRules` and `udpRules` judge the history by `rfc/`.

`Offsets` are what the RFCs leave to a host: the keyed part of an initial
sequence number (RFC 6528 3) and of a timestamp clock (RFC 7323 7.1), the tag of a SYN cookie
(RFC 4987 3.6), and the draw of an ephemeral port (RFC 6056 3.3.1), each a function of the
secret and of the connection's addresses and ports; and which value counts when a SYN has an
option more than once. The statement asks that there are such
functions, the same in every run; it does not say which. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerHost IpLayerTop UdpLayerTop UdpLayerSim Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

abbrev Secret := Std.Array U8 32#usize

structure Offsets where
  /-- `F(localip, localport, remoteip, remoteport, secretkey)` of RFC 6528 3. -/
  isn : Secret → Network → UInt16 → UInt16 → Nat
  timestamp : Secret → Network → UInt16 → UInt16 → Nat
  cookie : Secret → Cookie.Tag
  udpPort : Secret → Nat → Udp.Ephemeral.Draw
  /-- Which value counts when a SYN has an option more than once. "The RFCs give no rule for duplicates, so a receiver may
  use any one of them" (`rfc/tcp`, TcpWireSpec): the host has one way for all its connections. -/
  option : List Nat → Nat
  option_mem : ∀ v vs, option (v :: vs) ∈ v :: vs

structure Settings where
  /-- The largest IP packet of the device. -/
  mtu : U32
  medium : fictionet_layer_link.Medium
  link : _root_.Link.Calls.Config
  /-- The places Link has for IPv4 neighbours. -/
  neighbours : Nat
  /-- The places Link has for IPv6 neighbours. -/
  neighbours6 : Nat
  ip : fictionet_layer_ip.Config
  /-- TCP's configuration, and the places each row has for runs of reported text. -/
  tcp : TcpHostConfig
  /-- The rows of TCP's table: as many sockets as it has places for. -/
  tcpPlaces : Nat
  tcpKey : Secret
  /-- With a key the host answers SYNs with cookies once its table is full. -/
  cookieKey : Option Secret
  udp : fictionet_layer_udp.memory.Config
  udpPlaces : Nat
  /-- What UDP starts with: no address, the sizes, the buffer and the key it was given. -/
  udpStart : UdpLayerSim.Cfg
  udpFacts : Udp.Host.Facts
  /-- The longest frame it takes from the device, till a call sets another. -/
  receiveLimit : Usize
  /-- The clock it was made at, in microseconds. -/
  started : Int

/-- What passed at Link's sides, and at IP's. -/
abbrev LinkEv := Ev (fictionet_interface_frames.Wire (Slice U8)) (fictionet_interface_packets.ToIp (Slice U8))
  (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken fictionet_interface_frames.Device
  fictionet_interface_frames.Device fictionet_interface_packets.LinkCall fictionet_interface_packets.LinkAnswer
  fictionet_interface_datagrams.SendRefusal

structure Records where
  linkLog : List LinkEvent := []
  linkEvents : List LinkEv := []
  ipLog : List IpNativeRoutedEv := []
  ipEvents : List IpLayerTop.IpEv := []
  tcpLog : List TcpLayerTopJoin.TcpSettleEv := []
  tcpEvents : List TcpLayerTopJoin.LayerEvSettle := []
  udpRun : List RetainedUdpEvent := []
  /-- What passed at UDP's sides, with the datagrams it accepted. -/
  udpLog : List UdpItem := []
  /-- The accepted datagrams that ended, each with its number in the order of acceptance. -/
  ended : List (Nat × Outcome) := []

/-- The records `r` and then what `more` has. -/
def Records.and (r more : Records) : Records where
  linkLog := r.linkLog ++ more.linkLog
  linkEvents := r.linkEvents ++ more.linkEvents
  ipLog := r.ipLog ++ more.ipLog
  ipEvents := r.ipEvents ++ more.ipEvents
  tcpLog := r.tcpLog ++ more.tcpLog
  tcpEvents := r.tcpEvents ++ more.tcpEvents
  udpRun := r.udpRun ++ more.udpRun
  udpLog := r.udpLog ++ more.udpLog
  ended := r.ended ++ more.ended

noncomputable section

/-! ## The rules -/

/-- What Link starts with on a device whose packets have `mtu` octets at most, at the hardware address
`address`: the times of RFC 4861 10 and the sizes of its tables. Everything is fixed but the
reachable time, which Link draws, and the places for notices, which the program gives. -/
def linkSettings (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize) (mtu reachable notices : Nat) :
    _root_.Link.Calls.Config where
  station := {
    st := ⟨_root_.Link.Arp.hrdEthernet, address.val.map _root_.Link.ofWire, []⟩
    recog := ⟨_root_.Link.Calls.linkMacOrDefault address, _root_.Link.Calls.linkMacOrDefault_individual address,
      _root_.Link.Eth.isGroup, fun _ g => g, false⟩
    timeout := 60000
    flushes := ⟨by simp, by simp⟩
    deviceMtu := mtu }
  vars₀ := ⟨mtu, 0, 30000, reachable, 1000⟩
  transmits := match medium with | .Ethernet => 1 | .Ip => 0
  loopback := false
  maxRtrAdvInterval := 600
  minRtrAdvInterval := 198
  timerSlack := 1000
  bareIp := match medium with | .Ethernet => false | .Ip => true
  maxAddrs4 := some 4
  maxAddrs6 := some 4
  maxRouters := some 2
  maxOwedUp := some 16
  maxResolutionOwedUp := some notices
  supportsLifetimes := false
  unreachableMs := 3000
  answerOnlyKnownNs := true
  allowClaimEviction := true
  deviceMtu := mtu
  configuredMtuBound := true
  enhancedDad := true

/-- These are the settings the Link layer is proved to start with. -/
theorem linkSettings_eq (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize) (mtu : U32)
    (source : entropy.NdSource) (sample : entropy.Stream entropy.ChaCha20 → U64 → Result (U64 × entropy.Stream entropy.ChaCha20))
    (notices : Nat) : ∃ reachable, _root_.Link.Calls.linkLayerConfig address source (match medium with | .Ethernet => false | .Ip => true)
      sample 60000#u64 3000#u64 16#usize 30000#u64 2 notices mtu = linkSettings medium address mtu.val reachable notices :=
  ⟨_, by cases medium <;> rfl⟩

/-- Link's rules. The settings it changes later are events of its record. -/
abbrev linkRules (s : Settings) := linkForm s.link

/-- No IPv6 address and no router, and places for four addresses and for four datagrams in reassembly. -/
def noSix : StartSix := { table := RfcFormIpReading.ipSixOf 0#u128 [], places := 4, slots := 4 }

/-- IP's rules, from a host with no address, no route and no group. They are the host rules of
`rfc/ip`, with one of them replaced. Both rules are named here (`rfc/ip/DEVIATIONS.md`, "IPv4 Identification repeats once a
counter wraps"):

* the rule the stack breaks, `Ipv4IdentificationUniqueEach`: "Sources emitting non-atomic datagrams MUST NOT repeat IPv4 ID
  values within one MDL for a given source address/destination address/protocol tuple" (RFC 6864 4.3);
* what it keeps of it, `Ipv4IdentificationCounted`: an Identification repeats only after 65,536 draws from one of 64
  counters. The key the network was given picks the counter by source, destination and protocol. -/
noncomputable abbrev ipRules (s : Settings) :=
  ipRoutedExceptIds4 FictionetSpec.Ip.Ipv4IdentificationUniqueEach
    (FictionetSpec.Ip.Ipv4IdentificationCounted
      (EndpointsProofs.ipv4IdCounter (EndpointsProofs.foldKey s.ip.ipv4_id_key) 64))
    s.ip [] [] [] noSix

abbrev ipStart (s : Settings) : IpEvolvedState → Prop :=
  ipEvolvedStart s.ip [] [] [] noSix fun _ => True

/-- What `rfc/tcp` asks to know of a host: its sizes, its clocks, and the choices RFC 9293 and
the later RFCs leave open. Every clock counts milliseconds, but for the one of initial sequence
numbers: it reads microseconds, and goes up every four (RFC 9293 3.4.1). -/
def tcpHost (o : Offsets) (s : Settings) (secret : Secret) : LocalConfig where
  initialPathLimit := tcpDeviceMms .v4 s.mtu.val
  initialIpv6PathLimit := some (tcpDeviceMms .v6 s.mtu.val)
  mmsR := tcpDeviceMms .v4 s.mtu.val
  rcvBuff := s.tcp.receive_bytes.val
  rcvShiftWanted := tcpShiftFor s.tcp.receive_bytes.val
  clock := { ticks := id, offset := 0 }
  tsOffset := o.timestamp secret
  isnClock := fun t => t / 4
  isnOffset := o.isn secret
  rfc5961Rst := true
  rfc5961Syn := true
  rfc5961Ack := true
  maxSndWndCap := none
  boundAckByAcknowledged := true
  checkSynSentTsEcho := true
  ackThrottle := true
  rfc6191 := true
  dropListenSynFin := true
  keepAliveAbortRst := true
  acceptWindowOverlap := true
  acceptRightEdgeEmpty := true
  invalidAckPaceMs := some 500
  delayedPathMtuRetry := true

/-- The rules of one TCP host. `settled i nm`: the program had given the connection `nm` up, and its
row was cleared, before entry `i`. -/
def tcpBase (o : Offsets) (s : Settings) (settled : Nat → Nat → Prop := fun _ _ => False) :=
  formWithResolution fictionet_interface_datagrams.IcmpMessage (tcpHost o s) s.tcpKey 0 tcpEndpointConfig s.tcp.rowRuns (s.cookieKey.map o.cookie) settled

open TcpLayerTopJoin in
/-- TCP's rules, with the two calls that carry nothing of the protocol: a row is cleared, and a
report is asked for. -/
def tcpRules (o : Offsets) (s : Settings) : Rfc TcpSettleEv (CallsBelow Msg) TcpSettleUp TcpSettleAbove HostForm.Down where
  Allowed l := (tcpBase o s (SettledBefore l)).Allowed (project l) ∧ SettleFlushTimeOk l
  Finished l := (tcpBase o s (SettledBefore l)).Finished (project l) ∧ SettleFlushTimeOk l
  below
    | .base e => (tcpBase o s).below e
    | _ => []
  above
    | .base e => ((tcpBase o s).above e).map TcpSettleAbove.base
    | .settleNoop row | .settleClean row | .settleFlush row _ _ => [.settle row]
    | .pullReport _ => [.pullReport]
  up
    | .base e => ((tcpBase o s).up e).map TcpSettleUp.base
    | .settleNoop _ => [.settled false]
    | .settleClean _ | .settleFlush _ _ _ => [.settled true]
    | .pullReport empty => empty.toList.map TcpSettleUp.emptyReport
  down
    | .base e => (tcpBase o s).down e
    | _ => []
  time
    | .base e => (tcpBase o s).time e
    | _ => none
  Due l t := (tcpBase o s).Due (project l) t
  controlOnly l b := (tcpBase o s).controlOnly (project l) b
  Defers
    | .base e => (tcpBase o s).Defers e
    | _ => False
  Waits
    | .base d, .base e => (tcpBase o s).Waits d e
    | _, _ => False

abbrev udpRules (s : Settings) := retainedUdpForm s.udpFacts s.udpStart

/-- What `rfc/udp` asks to know of the host, read off its settings. -/
structure UdpFactsOf (o : Offsets) (c : UdpLayerSim.Cfg) (facts : Udp.Host.Facts) : Prop where
  settings : facts.settings = { receiveBuffer := some c.cap }
  sendBuffer : facts.sendBuffer = some c.cap
  noOptions : facts.maxSendOptions = some 0
  ports : facts.maxPorts = some c.slotCount
  addresses : facts.hostAddresses = hostAddressesOf c
  noTunnels : facts.sendTunnelPorts = Udp.noTunnelPorts
  noFragments : facts.localFragmentation = false
  sends : facts.sendFacts = sendFactsOf c
  host : facts.host = hostViewOf c
  range : facts.ephemeral = { range := Udp.Ephemeral.Range.whole, algorithm := .simple }
  draw : facts.ephemeralDraw = fun k _ _ => o.udpPort c.ephemeralKey k

/-- The rules of TCP are the ones the TCP layer is proved to meet, once the offsets are its own. -/
theorem tcpRules_eq (o : Offsets) (s : Settings) (isn : o.isn = tcpIsnOffset) (ts : o.timestamp = tcpTsOffset)
    (cookie : s.cookieKey.map o.cookie = tcpCookieTags s.cookieKey) :
    tcpRules o s = TcpLayerTopJoin.openResolutionFormWithSettle s.tcp s.mtu s.tcpKey s.cookieKey := by
  have host : tcpHost o s = tcpLocalConfigOf s.tcp.receive_bytes s.mtu := by
    funext key; unfold tcpHost tcpLocalConfigOf; rw [isn, ts]
  have base : ∀ settled, tcpBase o s settled =
      TcpLayerTopJoin.openResolutionForm s.tcp s.mtu s.tcpKey s.cookieKey settled := by
    intro settled; unfold tcpBase TcpLayerTopJoin.openResolutionForm; rw [host, cookie]
  unfold tcpRules TcpLayerTopJoin.openResolutionFormWithSettle
  simp only [base]
  rfl

/-! ## What crossed between the layers -/

/-- The protocol a datagram from IP is for. -/
def protocolOf : Bl → U8
  | .Upward (.Transport n _) | .Upward (.Error n _) | .ProbeDue n _ => n

/-- IP hands a datagram up by the number it gives for it. -/
def byProtocol : layer.Routed Bl where
  protocol up := ok (protocolOf up)

/-- A lesson IP was told, or a setting: no other layer sees it. -/
def isLesson : RfcFormIpReading.IpCall → Bool
  | .maxSizes _ => false
  | _ => true

def isLessonAnswer : RfcFormIpReading.IpAnswer → Bool
  | .sizes _ => false
  | _ => true

/-- Each layer's record is allowed by its rules, and what one layer handed the next is what the
next one took: TCP the datagrams of protocol 6 and UDP those of 17. A datagram that the host sends to itself passes neither side of
Link. A unit that IP refused is refused on
the record of the transport that handed it down, and one that went is not. -/
structure Crossed (o : Offsets) (s : Settings) (r : Records) : Prop where
  lower : Joined (linkRules s) _root_.Link.Calls.linkReading (ipRules s) RfcFormIpReading.ipReading
    r.linkLog r.linkEvents r.ipLog r.ipEvents
  /-- What the host sends to itself arrives there at once, octet for octet (`TurnedBack`), and that is every datagram to an address
  of its own and no other (`StaysInside`). -/
  inside : TurnedBack s.ip r.ipLog ∧ StaysInside s.ip (ipStart s) (s.medium = .Ip) r.ipLog
  tcp : Kept (tcpRules o s) TcpLayerTopJoin.tcpReadingWithSettle r.tcpLog r.tcpEvents
  udp : Kept (udpRules s) udpReading r.udpRun (ordinaryIn r.udpLog)
  datagrams : DatagramsRead r.udpLog r.ended
  upper : ∃ H, LinkedRecords (unlesson isLesson isLessonAnswer r.ipEvents) H ∧
    Merge (Bl := Bl) byProtocol 6#u8 17#u8 H r.tcpEvents (passedIn r.udpLog) ∧ Answered H
  answered : Answered r.tcpEvents ∧ Answered (passedIn r.udpLog) ∧ Answered (ordinaryIn r.udpLog) ∧
    Answered (apartIn r.udpLog)
  /-- TCP's log has a segment as refused exactly when it is that segment that IP refused. -/
  segments : (downs r.tcpEvents).map isRequest = r.tcpLog.flatMap fun e =>
    ((tcpRules o s).down e).map fun _ => ((tcpRules o s).below e).any isRefusal

end

end StackAccept
