import LinkEngineSpec

set_option autoImplicit false

/-! # The link obligations can all hold at once

A plain Lean model of a link stack that meets the protocol's codec
obligations (`Link.Interface.CodecObligations`) and every field of the
engine's `LinkEngineSpec.Interface.Obligations` together, for every IPv6
provider `layer`. It imports no translation.

* The engine's state is the spec's `State`, its view is the identity, and
  its constructor and step are the spec's `initial` and `step`. The
  obligations ask for exactly these results from every reachable state, so
  any implementation computes them; this model shows that the start, the
  step and the adapter obligations do not contradict one another.
* The adapter receives a frame that every decoder accepts, that is
  addressed to the station and that carries an ARP packet as that packet,
  and otherwise any ND message the protocol lets the host accept from the
  frame. It transmits any frame `OutputFrame` allows for an output.
* The codec decodes with the protocol's own `Eth.decode` and `Arp.decode`,
  encodes ARP as exactly its fields, and otherwise returns a result the
  relation allows whenever one exists.

`Obligations` has no capacity, progress or closing field of its own: the
retention limits (`Config.Valid`, `onLinkPrefix`, `autonomousPrefix`,
`receiveRa`) and the timers live in `step`, which `refines` requires
exactly. `Capacity.lean` shows that the pending output list has no uniform
bound when the caller never drains; no obligation asks for one, so it does
not conflict with this example.

`satisfiable` states the result. The checks after it run the model, so no
obligation holds only because its premise never does: the example
configuration is valid; an ARP request frame is received as that request,
answered, drained and transmitted as a frame; an IPv4 packet waits for
resolution, then is drained and transmitted; a Router Advertisement frame
is received as exactly that advertisement and installs the router; the
Duplicate Address Detection solicitation is sent, drained and transmitted;
and the codec reads and writes the same frames and messages. -/

namespace LinkSatisfiable

open LinkEngineSpec LinkEngineSpec.Interface
open Link.Nd (Ipv6Layer Cause)

/-! ## The codec -/

open Classical in
/-- A codec for the protocol's calls. -/
noncomputable def codec : Link.Interface.Codec where
  ethDecode := Link.Eth.decode
  ethEncode r := if h : ∃ b, Link.Eth.Encodes r b then some (Classical.choose h) else none
  arpDecode := Link.Arp.decode
  arpEncode p := if Link.Arp.WellFormed p then some (Link.Arp.bytes p) else none
  ndReceive rx ip icmp :=
    if h : ∃ out, Link.Nd.Receives rx ip icmp out then Classical.choose h else .discard
  ndEncode s cause body opts ip :=
    if h : ∃ icmp, Link.Nd.Encodes s cause body opts ip icmp then some (Classical.choose h)
    else none

/-- The codec meets every codec obligation. -/
theorem codec_obligations : Link.Interface.CodecObligations codec where
  ethDecode b := ⟨.envelope, true, rfl⟩
  ethEncodeSound r b h := by
    simp only [codec] at h
    split at h
    · cases h
      exact Classical.choose_spec ‹∃ b, Link.Eth.Encodes r b›
    · cases h
  ethEncodeComplete r h := by
    simp only [codec, dite_eq_left h]
    exact ⟨_, rfl⟩
  arpDecode _ := rfl
  arpEncodeSound p b h := by
    simp only [codec] at h
    split at h
    · cases h
      exact ⟨‹_›, rfl⟩
    · cases h
  arpEncodeComplete p h := by
    simp only [codec, ite_eq_left h]
    exact ⟨_, rfl⟩
  ndReceive rx ip icmp hrx := by
    have h := Link.Interface.nd_receives_total hrx ip icmp
    simp only [codec, dite_eq_left h]
    exact Classical.choose_spec h
  ndEncodeSound s cause body opts ip icmp h := by
    simp only [codec] at h
    split at h
    · cases h
      exact Classical.choose_spec ‹∃ icmp, Link.Nd.Encodes s cause body opts ip icmp›
    · cases h
  ndEncodeComplete s cause body opts ip h := by
    simp only [codec, dite_eq_left h]
    exact ⟨_, rfl⟩

#print axioms codec_obligations

/-! ## The engine -/

/-- An ARP frame the adapter must deliver: every decoder accepts it, it is
addressed to the station and it carries `p`. -/
def ArpDelivery (s : State) (wire : Bytes) (p : ArpPacket) : Prop :=
  ∃ f, Accepted wire f ∧ Addressed s f ∧ Link.Arp.ofFrame f = some (.ok p)

open Classical in
/-- The adapter's receive. -/
noncomputable def receive (layer : Ipv6Layer) (s : State) (wire : Bytes) : Option Action :=
  if h : ∃ p, ArpDelivery s wire p then some (.arp (Classical.choose h))
  else if h : ∃ x : IpFields × NdMessage × Bool,
      NdDelivers (receiverOf s) layer wire x.1 x.2.1 x.2.2 then
    some (.nd (Classical.choose h).1 (Classical.choose h).2.1 (Classical.choose h).2.2)
  else none

open Classical in
/-- The adapter's transmit. -/
noncomputable def transmit (layer : Ipv6Layer) (s : State) (cause : Cause) (o : Output) :
    Option Bytes :=
  if h : ∃ wire, OutputFrame s layer cause o wire then some (Classical.choose h) else none

/-- The engine: the spec's start and step over the spec's state. -/
noncomputable def engine (layer : Ipv6Layer) : Engine State where
  start := initial
  step := step
  view s := s
  receive := receive layer
  transmit := transmit layer

/-- Every decoder reads an accepted frame the same way. -/
theorem accepted_unique {wire : Bytes} {f g : Link.Eth.Frame}
    (hf : Accepted wire f) (hg : Accepted wire g) : f = g := by
  have h := (hf .envelope true).symm.trans (hg .envelope true)
  cases h
  rfl

/-- A frame of type 0x86DD carries no ARP packet. -/
theorem ofFrame_ipv6 {f : Link.Eth.Frame} {data : Bytes}
    (h : f.payload = .typed Link.Eth.etherTypeIPv6 data) : Link.Arp.ofFrame f = none := by
  simp [Link.Arp.ofFrame, Link.Eth.Frame.client, h, Link.Eth.etherTypeIPv6,
    Link.Eth.etherTypeArp]

open Classical in
/-- A frame that every decoder accepts, whose IPv6 packet binds an ND
message valid for the receiver, delivers that message with the options the
host acts on. -/
theorem ndDelivers_of_valid {rx : Link.Nd.Receiver} (hhost : rx.role = .host)
    {layer : Ipv6Layer} {wire data : Bytes} {f : Link.Eth.Frame} {ip : IpFields}
    {icmp : Bytes} {m : NdMessage} (hf : Accepted wire f)
    (hp : f.payload = .typed Link.Eth.etherTypeIPv6 data)
    (hb : Link.Nd.Ipv6PacketMatches layer false ip icmp (data.take (40 + Link.be16At data 4)))
    (hv : Link.Nd.Valid rx ip icmp m) :
    ∃ x : IpFields × NdMessage × Bool, NdDelivers rx layer wire x.1 x.2.1 x.2.2 := by
  obtain ⟨h, payload, route, hpk, hl, hver, hlen, hhop, hsrc, hdst, chain, hsize, hcd⟩ := hb
  refine ⟨(ip, ⟨m.body, (Link.Nd.usedOptions m).filter fun o =>
      !Link.Nd.unusableOnEthernet o && !Link.Nd.mustIgnore rx o && !false⟩,
    decide (Opened chain)), f, data, icmp, h, payload, route, ⟨.envelope, true, hf _ _⟩, hp,
    hpk, hl, hver, hlen, hhop, hsrc, hdst, chain, hsize, by simpa using hcd, ?_, by simp⟩
  refine ⟨hv.1, ?_⟩
  have hnot : ¬ (rx.role = .router ∧ Link.byteAt icmp 0 = Link.Nd.Kind.redirect.type) := by
    simp [hhost]
  rw [ite_eq_right hnot]
  exact Or.inr ⟨m, hv, Or.inl ⟨fun _ => false, ⟨fun _ h => Bool.noConfusion h, rfl⟩⟩⟩

/-- The engine starts in the spec's initial state. -/
theorem start_initial (layer : Ipv6Layer) : ∀ config c, config.Valid →
    config.IdentifierDerived →
    (engine layer).view ((engine layer).start config c) = initial config c := by
  intro config c _ _
  simp only [engine]

/-- Each engine step is the spec's step, from every state. -/
theorem step_refines (layer : Ipv6Layer) : ∀ (config : Config) (st : State) a c, config.Valid →
    (engine layer).Reachable config st →
    (((engine layer).step st a c).1, (engine layer).view ((engine layer).step st a c).2)
      = LinkEngineSpec.step ((engine layer).view st) a c :=
  fun _ st a c _ _ => Prod.mk.eta (p := step st a c)

/-- The engine meets every engine obligation, for every IPv6 provider. -/
theorem engine_obligations (layer : Ipv6Layer) : Obligations layer (engine layer) where
  start := start_initial layer
  refines := step_refines layer
  receiveSound config st wire a _ h := by
    simp only [engine, receive] at h
    split at h
    · rename_i hd
      cases h
      obtain ⟨f, hf, _, hp⟩ := Classical.choose_spec hd
      exact Or.inl ⟨f, _, rfl, ⟨.envelope, true, hf _ _⟩, hp⟩
    · split at h
      · rename_i hn
        cases h
        exact Or.inr ⟨_, _, _, rfl, Classical.choose_spec hn⟩
      · cases h
  receiveArp config st wire f p _ hf haddr hp := by
    have hd : ∃ p, ArpDelivery st wire p := ⟨p, f, hf, haddr, hp⟩
    simp only [engine, receive, dite_eq_left hd]
    obtain ⟨g, hg, _, hgp⟩ := Classical.choose_spec hd
    rw [accepted_unique hg hf, hp] at hgp
    cases hgp
    rfl
  receiveNd config st wire f data ip icmp m _ hf _ hp hb hv _ := by
    have hno : ¬ ∃ p, ArpDelivery st wire p := by
      rintro ⟨p, g, hg, _, hgp⟩
      rw [accepted_unique hg hf, ofFrame_ipv6 hp] at hgp
      cases hgp
    have hn : ∃ x : IpFields × NdMessage × Bool,
        NdDelivers (receiverOf st) layer wire x.1 x.2.1 x.2.2 :=
      ndDelivers_of_valid rfl hf hp hb hv
    simp only [engine, receive, dite_eq_right hno, dite_eq_left hn]
    exact ⟨_, _, _, rfl⟩
  transmitSound config st cause o wire _ h := by
    simp only [engine, transmit] at h
    split at h
    · cases h
      exact Classical.choose_spec ‹∃ wire, OutputFrame st layer cause o wire›
    · cases h
  transmitComplete config st cause o _ h := by
    have h : ∃ wire, OutputFrame st layer cause o wire := h
    simp only [engine, transmit, dite_eq_left h]
    exact ⟨_, rfl⟩

#print axioms engine_obligations

/-- The protocol's codec obligations and every engine obligation hold
together, for every IPv6 provider. -/
theorem satisfiable :
    ∃ (c : Link.Interface.Codec) (σ : Type) (impl : Ipv6Layer → Engine σ),
      Link.Interface.CodecObligations c ∧ ∀ layer, Obligations layer (impl layer) :=
  ⟨codec, State, engine, codec_obligations, engine_obligations⟩

#print axioms satisfiable

/-! ## The obligations are not vacuous

Each check below runs the model on concrete inputs, for every IPv6
provider where the result depends on one. -/

section Runs

open Link.Examples (xMac yMac xIp yIp)

/-- The example host's configuration is valid, so `start` and `refines`
constrain real runs. -/
theorem config_valid : Examples.config.Valid := by
  simp [Config.Valid, Examples.config, xMac, xIp]

theorem start_reachable (layer : Ipv6Layer) :
    (engine layer).Reachable Examples.config Examples.start :=
  .start Examples.choices

/-! ### ARP: a request is received, answered, drained and transmitted -/

/-- Y asks for X's hardware address (RFC 826, An Example). -/
def arpIn : ArpPacket := ⟨1, 0x0800, 1, yMac.toList, yIp, List.replicate 6 0, xIp⟩

/-- X's answer. -/
def arpOut : ArpPacket := ⟨1, 0x0800, 2, xMac.toList, xIp, yMac.toList, yIp⟩

/-- Y's request, broadcast in a minimum-size frame. -/
def arpRequestFrame : Link.Eth.Request :=
  ⟨Link.Eth.broadcast, yMac, none, .typed Link.Eth.etherTypeArp (Link.Arp.bytes arpIn)⟩

def arpWire : Bytes :=
  Link.Eth.header arpRequestFrame ++ Link.Arp.bytes arpIn ++ List.replicate 18 0

def arpFrame : Link.Eth.Frame :=
  ⟨Link.Eth.broadcast, yMac, none,
    .typed Link.Eth.etherTypeArp (Link.Arp.bytes arpIn ++ List.replicate 18 0)⟩

set_option maxRecDepth 8192 in
theorem arpWire_accepted : Accepted arpWire arpFrame := by
  intro limit enforce
  cases limit <;> cases enforce <;> rfl

/-- The adapter receives Y's broadcast request as that request. -/
theorem arp_received (layer : Ipv6Layer) :
    (engine layer).receive Examples.start arpWire = some (.arp arpIn) :=
  (engine_obligations layer).receiveArp Examples.config Examples.start arpWire arpFrame arpIn
    (start_reachable layer) arpWire_accepted (Or.inr (Or.inl rfl)) rfl

/-- A run uses only the step, which is the same for every provider. -/
theorem run_provider (layer : Ipv6Layer) (s : State) (acts : List (Action × Choices)) :
    (engine layer).run s acts = (engine {}).run s acts := by
  induction acts generalizing s with
  | nil => rfl
  | cons ac rest ih =>
    simp only [Engine.run]
    rw [ih]
    rfl

/-- Receive Y's request, then drain four times. -/
def arpActions : List (Action × Choices) :=
  [(.arp arpIn, Examples.choices), (.drain, Examples.choices), (.drain, Examples.choices),
   (.drain, Examples.choices), (.drain, Examples.choices)]

/-- The start's three outputs, then the reply. -/
def arpObserved : List (Option Output) :=
  [none, some (.listen Link.Nd.allNodes), some (.join Link.Nd.allNodes),
   some (.listen (Link.Nd.solicitedNode Examples.localAddress)), some (.arp yMac.toList arpOut)]

theorem arp_answered_any : ((engine ({} : Ipv6Layer)).run Examples.start arpActions).1 =
    arpObserved := by
  decide +kernel

/-- The step answers it: the reply is queued after the start's outputs,
and four drains hand out every queued output, the reply last. -/
theorem arp_answered (layer : Ipv6Layer) :
    ((engine layer).run Examples.start arpActions).1 = arpObserved := by
  rw [run_provider]
  exact arp_answered_any

/-- The state after the request. -/
def answered : State := (step Examples.start (.arp arpIn) Examples.choices).2

/-- The reply frame. -/
def replyFrame : Link.Eth.Request :=
  ⟨yMac, xMac, none, .typed Link.Eth.etherTypeArp (Link.Arp.bytes arpOut)⟩

def replyWire : Bytes := Link.Eth.header replyFrame ++ Link.Arp.bytes arpOut ++ List.replicate 18 0

theorem arpOut_wellFormed : Link.Arp.WellFormed arpOut := by
  unfold Link.Arp.WellFormed; decide

theorem replyWire_encodes : Link.Eth.Encodes replyFrame replyWire := by
  refine ⟨by decide, by decide, by simp [replyFrame], ?_, ?_, by simp [replyFrame],
    List.replicate 18 0, by unfold Link.Eth.padLengthOk; decide, rfl⟩
  · intro et d h
    simp only [replyFrame, Link.Eth.Client.typed.injEq] at h
    obtain ⟨rfl, -⟩ := h
    decide
  · simp [replyFrame, Link.Eth.etherTypeArp, Link.Eth.tpidCTag]

theorem replyWire_frames (layer : Ipv6Layer) (cause : Cause) :
    OutputFrame answered layer cause (.arp yMac.toList arpOut) replyWire :=
  ⟨replyFrame, rfl, arpOut_wellFormed, ⟨by decide, rfl, rfl⟩, replyWire_encodes⟩

/-- The adapter transmits the reply, as a frame `OutputFrame` allows. -/
theorem reply_transmitted (layer : Ipv6Layer) (cause : Cause) :
    ∃ wire, (engine layer).transmit answered cause (.arp yMac.toList arpOut) = some wire
      ∧ OutputFrame answered layer cause (.arp yMac.toList arpOut) wire := by
  have hr : (engine layer).Reachable Examples.config answered :=
    .step (.arp arpIn) Examples.choices (start_reachable layer)
  obtain ⟨wire, hw⟩ := (engine_obligations layer).transmitComplete Examples.config answered
    cause _ hr ⟨replyWire, replyWire_frames layer cause⟩
  exact ⟨wire, hw, (engine_obligations layer).transmitSound Examples.config answered cause _
    wire hr hw⟩

/-! ### IPv4: a packet waits for resolution, then is drained and transmitted -/

/-- Send `Examples.data4` to Y, receive Y's reply, then drain five times. -/
def ipv4Actions : List (Action × Choices) :=
  [(.send4 Examples.data4, Examples.choices), (.arp Examples.reply, Examples.choices),
   (.drain, Examples.choices), (.drain, Examples.choices), (.drain, Examples.choices),
   (.drain, Examples.choices), (.drain, Examples.choices)]

/-- The start's three outputs, the broadcast request, then the packet. -/
def ipv4Observed : List (Option Output) :=
  [none, none, some (.listen Link.Nd.allNodes), some (.join Link.Nd.allNodes),
   some (.listen (Link.Nd.solicitedNode Examples.localAddress)),
   some (.arp (List.replicate 6 255) Examples.request),
   some (.ipv4 yMac.toList Examples.data4)]

theorem ipv4_delivered_any :
    ((engine ({} : Ipv6Layer)).run Examples.start ipv4Actions).1 = ipv4Observed := by
  decide +kernel

/-- The request goes out first, and the packet once Y has answered. -/
theorem ipv4_delivered (layer : Ipv6Layer) :
    ((engine layer).run Examples.start ipv4Actions).1 = ipv4Observed := by
  rw [run_provider]
  exact ipv4_delivered_any

theorem resolved_reachable (layer : Ipv6Layer) :
    (engine layer).Reachable Examples.config Examples.resolved := by
  have h : Examples.resolved = (step (step Examples.start (.send4 Examples.data4)
      Examples.choices).2 (.arp Examples.reply) Examples.choices).2 := by
    decide +kernel
  rw [h]
  exact .step _ _ (.step _ _ (start_reachable layer))

def ipv4Frame : Link.Eth.Request :=
  ⟨yMac, xMac, none, .typed Link.Eth.etherTypeIPv4 Examples.data4.bytes⟩

def ipv4Wire : Bytes := Link.Eth.header ipv4Frame ++ Examples.data4.bytes ++ List.replicate 42 0

theorem ipv4Wire_frames (layer : Ipv6Layer) (cause : Cause) :
    OutputFrame Examples.resolved layer cause (.ipv4 yMac.toList Examples.data4) ipv4Wire := by
  refine ⟨ipv4Frame, rfl, rfl, rfl, rfl, by decide, by decide, by simp [ipv4Frame], ?_, ?_,
    by simp [ipv4Frame], List.replicate 42 0, by unfold Link.Eth.padLengthOk; decide, rfl⟩
  · intro et d h
    simp only [ipv4Frame, Link.Eth.Client.typed.injEq] at h
    obtain ⟨rfl, -⟩ := h
    decide
  · simp [ipv4Frame, Link.Eth.etherTypeIPv4, Link.Eth.tpidCTag]

/-- The adapter transmits the packet, as a frame `OutputFrame` allows. -/
theorem ipv4_transmitted (layer : Ipv6Layer) (cause : Cause) :
    ∃ wire, (engine layer).transmit Examples.resolved cause (.ipv4 yMac.toList Examples.data4)
        = some wire
      ∧ OutputFrame Examples.resolved layer cause (.ipv4 yMac.toList Examples.data4) wire := by
  have hr := resolved_reachable layer
  obtain ⟨wire, hw⟩ := (engine_obligations layer).transmitComplete Examples.config
    Examples.resolved cause _ hr ⟨ipv4Wire, ipv4Wire_frames layer cause⟩
  exact ⟨wire, hw, (engine_obligations layer).transmitSound Examples.config Examples.resolved
    cause _ wire hr hw⟩

/-! ### Neighbor Discovery: a Router Advertisement is received and processed

A router at `Examples.peer` advertises itself to all nodes with a Router
Lifetime of 1800 seconds and a Cur Hop Limit of 64 (RFC 4861 section 4.2),
in an untagged frame to the mapped all-nodes address (RFC 2464 section 7). -/

def raIp : IpFields := ⟨Examples.peer, Link.Nd.allNodes, 255, [], 0, none⟩

/-- The ICMPv6 message, checksum 0x3526 included. -/
def raIcmp : Bytes := [134, 0, 0x35, 0x26, 64, 0, 0x07, 0x08, 0, 0, 0, 0, 0, 0, 0, 0]

def raMessage : NdMessage := ⟨.ra (some 64) false false 1800 none none, []⟩

/-- Version 6, Payload Length 16, Next Header 58, Hop Limit 255. -/
def raHeader : Bytes :=
  [0x60, 0, 0, 0, 0, 16, 58, 255] ++ Examples.peer.toList ++ Link.Nd.allNodes.toList

def raPacket : Bytes := raHeader ++ raIcmp

def raRequest : Link.Eth.Request :=
  ⟨Link.Nd.multicastMac Link.Nd.allNodes, yMac, none, .typed Link.Eth.etherTypeIPv6 raPacket⟩

def raWire : Bytes := Link.Eth.header raRequest ++ raPacket

def raFrame : Link.Eth.Frame :=
  ⟨Link.Nd.multicastMac Link.Nd.allNodes, yMac, none, .typed Link.Eth.etherTypeIPv6 raPacket⟩

set_option maxRecDepth 8192 in
theorem raWire_accepted : Accepted raWire raFrame := by
  intro limit enforce
  cases limit <;> cases enforce <;> rfl

theorem ra_checksum : Link.Nd.checksumFor raIp raIcmp = 0x3526 := by decide +kernel

/-- A state whose addresses are all tentative has none assigned. -/
theorem none_assigned {s : State} (h : ∀ x ∈ s.addresses, x.status = .tentative) (a : Ip6) :
    assigned s a = false := by
  rw [assigned, List.any_eq_false]
  intro x hx
  simp [h x hx]

/-- In a state with one address, only that address can be tentative. -/
theorem tentative_single {s : State} {b a : Ip6} (h : s.addresses.map (·.address) = [b])
    (ha : tentative s a = true) : a = b := by
  rw [tentative, List.any_eq_true] at ha
  obtain ⟨x, hx, hxa⟩ := ha
  have hmem : x.address ∈ s.addresses.map (·.address) := List.mem_map_of_mem hx
  rw [h, List.mem_singleton] at hmem
  simp only [Bool.and_eq_true, beq_iff_eq] at hxa
  rw [← hxa.1.1, hmem]

/-- At the start, the only address is the tentative link-local one. -/
theorem start_addresses : Examples.start.addresses.map (·.address) = [Examples.localAddress]
    ∧ ∀ x ∈ Examples.start.addresses, x.status = .tentative := by
  decide

theorem start_receiver : (receiverOf Examples.start).WellFormed := by
  refine ⟨fun a h => ?_, fun a _ => none_assigned start_addresses.2 a⟩
  simp only [receiverOf, none_assigned start_addresses.2, Bool.false_or, Bool.or_false] at h
  rw [tentative_single start_addresses.1 h]
  decide

theorem ra_valid : Link.Nd.Valid (receiverOf Examples.start) raIp raIcmp raMessage :=
  ⟨start_receiver, .routerAdvertisement, rfl, by decide +kernel, by simp, by decide +kernel⟩

theorem ra_matches (layer : Ipv6Layer) :
    Link.Nd.Ipv6PacketMatches layer false raIp raIcmp
      (raPacket.take (40 + Link.be16At raPacket 4)) :=
  ⟨raHeader, raIcmp, none, rfl, rfl, rfl, rfl, rfl, by decide, by decide, .upper true, rfl, rfl⟩

/-- A Next Header chain that starts at ICMPv6 has no extension. -/
theorem chain_upper {layer : Ipv6Layer} {packet icmp : Bytes} {sending first : Bool}
    {wire headers : Bytes} {extra : Nat} {route : Option Ip6}
    (c : Link.Nd.ExtensionChain layer packet icmp sending first 58 wire headers extra route) :
    wire = icmp ∧ headers = [] ∧ extra = 0 ∧ route = none := by
  cases c with
  | upper => exact ⟨rfl, rfl, rfl, rfl⟩
  | options _ _ _ _ _ _ _ kindOk => simp at kindOk

/-- The only outcome the protocol allows for the advertisement at the
start is accepting it. -/
theorem ra_outcome {out : Link.Nd.Outcome}
    (h : Link.Nd.Receives (receiverOf Examples.start) raIp raIcmp out) :
    out = .accept raMessage.body raMessage.options := by
  obtain ⟨-, hr⟩ := h
  rw [ite_eq_right (by simp [receiverOf])] at hr
  rcases hr with ⟨hnone, -⟩ | ⟨m0, ⟨-, k, hk, -, -, hdec⟩, hout⟩
  · exact absurd ⟨raMessage, ra_valid⟩ hnone
  · have hk' : Link.Nd.kindOf (Link.byteAt raIcmp 0) = some .routerAdvertisement := rfl
    rw [hk'] at hk
    cases hk
    have hdec' : Link.Nd.decodeFields .routerAdvertisement raIcmp = some raMessage := by
      decide +kernel
    rw [hdec'] at hdec
    cases hdec
    rcases hout with ⟨ign, -, hacc⟩ | ⟨hbad, -⟩
    · exact hacc
    · exact absurd hbad (by decide)

/-- Whatever the adapter delivers from the frame is this advertisement,
unauthenticated. -/
theorem ra_delivers_exactly {layer : Ipv6Layer} {ip : IpFields} {m : NdMessage}
    {authenticated : Bool}
    (h : NdDelivers (receiverOf Examples.start) layer raWire ip m authenticated) :
    ip = raIp ∧ m = raMessage ∧ authenticated = false := by
  obtain ⟨f, data, icmp, hd, payload, route, ⟨limit, enforce, he⟩, hp, hb, hl, -, -, hhop, hsrc,
    hdst, chain, hsize, hcd, hr, hauth⟩ := h
  rw [raWire_accepted limit enforce] at he
  cases he
  simp only [raFrame, Link.Eth.Payload.typed.injEq, true_and] at hp
  subst hp
  have hsplit := List.append_inj (show raHeader ++ raIcmp = hd ++ payload from hb)
    (by rw [hl]; rfl)
  obtain ⟨rfl, rfl⟩ := hsplit
  obtain ⟨rfl, hext, hsec, rfl⟩ := chain_upper
    (chain : Link.Nd.ExtensionChain layer _ icmp false true 58 raIcmp
      ip.extensionHeaders ip.securityOverhead route)
  have hip : ip = raIp := by
    obtain ⟨src, dst, hop, ext, sec, cd⟩ := ip
    simp only at hhop hsrc hdst hext hsec hcd
    subst hext hsec
    subst hcd
    rw [← hsrc, ← hdst, ← hhop]
    decide
  subst hip
  refine ⟨rfl, ?_, ?_⟩
  · obtain ⟨body, options⟩ := m
    have hacc := ra_outcome hr
    simp only [raMessage, Link.Nd.Outcome.accept.injEq] at hacc
    obtain ⟨rfl, rfl⟩ := hacc
    rfl
  · cases authenticated
    · rfl
    · exact absurd (hauth.mp rfl) fun opened => opened.next_ne_upper rfl

/-- The adapter receives the advertisement, exactly. -/
theorem ra_received (layer : Ipv6Layer) :
    (engine layer).receive Examples.start raWire = some (.nd raIp raMessage false) := by
  have hreach := start_reachable layer
  obtain ⟨ip, m, authenticated, hrecv⟩ := (engine_obligations layer).receiveNd Examples.config
    Examples.start raWire raFrame raPacket raIp raIcmp raMessage hreach raWire_accepted
    (Or.inr (Or.inr ⟨Link.Nd.allNodes,
      (by decide : listening Examples.start Link.Nd.allNodes = true), rfl⟩))
    rfl (ra_matches layer) ra_valid rfl
  rcases (engine_obligations layer).receiveSound Examples.config Examples.start raWire _ hreach
    hrecv with ⟨_, _, hbad, _⟩ | ⟨ip', m', authenticated', heq, hdel⟩
  · cases hbad
  · obtain ⟨rfl, rfl, rfl⟩ := ra_delivers_exactly hdel
    rw [hrecv, heq]

/-- The step installs the router with its lifetime and adopts its hop
limit (RFC 4861 section 6.3.4). -/
theorem ra_processed :
    let s := (step Examples.start (.nd raIp raMessage false) Examples.choices).2
    s.routers = [⟨Examples.peer, 1800000⟩] ∧ s.curHopLimit = 64 := by
  decide +kernel

/-! ### Neighbor Discovery: a Duplicate Address Detection solicitation is sent

On the first tick the host joins its link-local address's solicited-node
group and sends the Duplicate Address Detection solicitation for that
address, from the unspecified address (RFC 4862 section 5.4.2). -/

/-- The state after one tick. -/
def dadState : State := (step Examples.start .tick Examples.choices).2

/-- The solicitation output. -/
def dadOutput : Output :=
  .ipv6 (Link.Nd.multicastMac (Link.Nd.solicitedNode Examples.localAddress))
    (dadPacket Examples.localAddress)

/-- Tick, then drain five times: the start's outputs, the join, then the
solicitation. -/
def dadActions : List (Action × Choices) :=
  [(.tick, Examples.choices), (.drain, Examples.choices), (.drain, Examples.choices),
   (.drain, Examples.choices), (.drain, Examples.choices), (.drain, Examples.choices)]

def dadObserved : List (Option Output) :=
  [none, some (.listen Link.Nd.allNodes), some (.join Link.Nd.allNodes),
   some (.listen (Link.Nd.solicitedNode Examples.localAddress)),
   some (.join (Link.Nd.solicitedNode Examples.localAddress)), some dadOutput]

theorem dad_sent_any :
    ((engine ({} : Ipv6Layer)).run Examples.start dadActions).1 = dadObserved := by
  decide +kernel

theorem dad_sent (layer : Ipv6Layer) :
    ((engine layer).run Examples.start dadActions).1 = dadObserved := by
  rw [run_provider]
  exact dad_sent_any

def dadIp : IpFields :=
  ⟨unspecified, Link.Nd.solicitedNode Examples.localAddress, 255, [], 0, none⟩

/-- The solicitation's ICMPv6 octets, checksum 0x53DF included. -/
def dadIcmp : Bytes := [135, 0, 0x53, 0xDF, 0, 0, 0, 0] ++ Examples.localAddress.toList

/-- Version 6, Payload Length 24, Next Header 58, Hop Limit 255. -/
def dadHeader : Bytes :=
  [0x60, 0, 0, 0, 0, 24, 58, 255] ++ unspecified.toList
    ++ (Link.Nd.solicitedNode Examples.localAddress).toList

def dadIpv6 : Bytes := dadHeader ++ dadIcmp

def dadRequest : Link.Eth.Request :=
  ⟨Link.Nd.multicastMac (Link.Nd.solicitedNode Examples.localAddress), xMac, none,
    .typed Link.Eth.etherTypeIPv6 dadIpv6⟩

def dadWire : Bytes := Link.Eth.header dadRequest ++ dadIpv6

theorem dadState_addresses : dadState.addresses.map (·.address) = [Examples.localAddress]
    ∧ (∀ x ∈ dadState.addresses, x.status = .tentative) ∧ dadState.linkMtu = 1500
    ∧ dadState.config.mac = xMac ∧ tentative dadState Examples.localAddress = true := by
  decide +kernel

theorem dad_sender : (senderOf dadState).WellFormed := by
  refine ⟨by simp [senderOf, dadState_addresses.2.2.1, Link.Nd.minLinkMtu],
    by simp [senderOf, dadState_addresses.2.2.1, Link.Nd.maxEthernetMtu],
    by simp only [senderOf, dadState_addresses.2.2.2.1]; decide, fun a h => ?_, fun a _ => ?_⟩
  · simp only [senderOf, none_assigned dadState_addresses.2.1] at h
    rcases h with h | h | h
    · cases h
    · exact absurd h id
    · rw [tentative_single dadState_addresses.1 h]
      decide
  · simp [senderOf, none_assigned dadState_addresses.2.1]

/-- The solicitation's octets are ones the protocol lets this host send. -/
theorem dadIcmp_encodes :
    Link.Nd.Encodes (senderOf dadState) .none (.ns Examples.localAddress) [] dadIp dadIcmp := by
  refine ⟨dad_sender, by decide, by decide, by decide, by decide, by decide, ?_,
    by decide +kernel, by simp, rfl, by decide, ?_⟩
  · intro i h4 h8
    obtain rfl | rfl | rfl | rfl : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    all_goals rfl
  · refine ⟨Or.inr ⟨by decide, ?_⟩, Or.inl rfl, by decide, by decide, by decide⟩
    simpa [senderOf] using dadState_addresses.2.2.2.2

theorem dadWire_frames (layer : Ipv6Layer) :
    OutputFrame dadState layer .none dadOutput dadWire := by
  refine ⟨[], dadIp, dadIcmp, dadRequest, rfl, rfl, rfl, rfl, rfl, dadIcmp_encodes,
    by simp [dadRequest, senderOf, dadState_addresses.2.2.2.1],
    ⟨⟨_, rfl⟩, fun _ => rfl⟩, ?_, dadIpv6, rfl, ?_, Or.inl rfl⟩
  · refine ⟨by decide, by decide, by simp [dadRequest], ?_, ?_, by simp [dadRequest],
      [], by unfold Link.Eth.padLengthOk; decide,
      by simp [dadWire, dadRequest, Link.Eth.Client.data]⟩
    · intro et d h
      simp only [dadRequest, Link.Eth.Client.typed.injEq] at h
      obtain ⟨rfl, -⟩ := h
      decide
    · simp [dadRequest, Link.Eth.etherTypeIPv6, Link.Eth.tpidCTag]
  · exact ⟨dadHeader, dadIcmp, none, rfl, rfl, rfl, rfl, rfl, by decide, by decide, .upper true,
      rfl, rfl⟩

/-- The adapter transmits the solicitation, as a frame `OutputFrame` allows. -/
theorem dad_transmitted (layer : Ipv6Layer) :
    ∃ wire, (engine layer).transmit dadState .none dadOutput = some wire
      ∧ OutputFrame dadState layer .none dadOutput wire := by
  have hr : (engine layer).Reachable Examples.config dadState :=
    .step .tick Examples.choices (start_reachable layer)
  obtain ⟨wire, hw⟩ := (engine_obligations layer).transmitComplete Examples.config dadState
    .none _ hr ⟨dadWire, dadWire_frames layer⟩
  exact ⟨wire, hw, (engine_obligations layer).transmitSound Examples.config dadState .none _
    wire hr hw⟩

/-! ### Neighbor Discovery: the Router Solicitation's destination

While its only address is tentative, the host solicits from the unspecified
address, without a source link-layer address option (RFC 4861 sections
4.1 and 6.3.7). `serviceRs_allRouters` shows every solicitation goes to
all-routers; these are the octets the protocol lets the host send there,
and no solicitation to all-nodes is allowed. -/

def rsIp : IpFields := ⟨unspecified, Link.Nd.allRouters, 255, [], 0, none⟩

/-- The solicitation's ICMPv6 octets, checksum 0x7BB8 included. -/
def rsIcmp : Bytes := [133, 0, 0x7B, 0xB8, 0, 0, 0, 0]

theorem rsIcmp_encodes : Link.Nd.Encodes (senderOf dadState) .none .rs [] rsIp rsIcmp := by
  refine ⟨dad_sender, by decide, by decide, by decide, by decide, by decide, ?_,
    by decide +kernel, by simp, rfl, by decide, ?_⟩
  · intro i h4 h8
    obtain rfl | rfl | rfl | rfl : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    all_goals rfl
  · refine ⟨Or.inr ⟨by decide, ?_⟩, fun _ => rfl, rfl⟩
    simp [senderOf, none_assigned dadState_addresses.2.1]

theorem rs_allNodes_refused (opts : List Link.Nd.RawOption) (icmp : Bytes) :
    ¬ Link.Nd.Encodes (senderOf dadState) .none .rs opts { rsIp with dst := Link.Nd.allNodes } icmp :=
  Link.Examples.rs_not_allNodes _ _ _ _ _ rfl

/-! ### The codec on the same frames -/

set_option maxRecDepth 8192 in
/-- The codec reads Y's request frame and the request in it. -/
theorem codec_reads_arp : codec.ethDecode arpWire = .ok arpFrame
    ∧ codec.arpDecode (Link.Arp.bytes arpIn ++ List.replicate 18 0) = .ok arpIn :=
  ⟨arpWire_accepted .envelope true, rfl⟩

/-- The codec writes X's reply and a frame for it. -/
theorem codec_writes_reply : codec.arpEncode arpOut = some (Link.Arp.bytes arpOut)
    ∧ ∃ b, codec.ethEncode replyFrame = some b ∧ Link.Eth.Encodes replyFrame b := by
  refine ⟨?_, ?_⟩
  · obtain ⟨b, hb⟩ := codec_obligations.arpEncodeComplete arpOut arpOut_wellFormed
    rw [hb, (codec_obligations.arpEncodeSound arpOut b hb).2]
  · obtain ⟨b, hb⟩ := codec_obligations.ethEncodeComplete replyFrame ⟨replyWire, replyWire_encodes⟩
    exact ⟨b, hb, codec_obligations.ethEncodeSound replyFrame b hb⟩

/-- The codec accepts the advertisement for the host at the start. -/
theorem codec_receives_ra : codec.ndReceive (receiverOf Examples.start) raIp raIcmp
    = .accept raMessage.body raMessage.options :=
  ra_outcome (codec_obligations.ndReceive _ _ _ start_receiver)

/-- The codec writes the solicitation. -/
theorem codec_writes_dad : ∃ icmp, codec.ndEncode (senderOf dadState) .none
      (.ns Examples.localAddress) [] dadIp = some icmp
    ∧ Link.Nd.Encodes (senderOf dadState) .none (.ns Examples.localAddress) [] dadIp icmp := by
  obtain ⟨icmp, h⟩ := codec_obligations.ndEncodeComplete _ _ _ _ _ ⟨dadIcmp, dadIcmp_encodes⟩
  exact ⟨icmp, h, codec_obligations.ndEncodeSound _ _ _ _ _ icmp h⟩

#print axioms codec_reads_arp
#print axioms codec_writes_reply
#print axioms codec_receives_ra
#print axioms codec_writes_dad
#print axioms config_valid
#print axioms arp_received
#print axioms arp_answered
#print axioms reply_transmitted
#print axioms ipv4_delivered
#print axioms ipv4_transmitted
#print axioms ra_received
#print axioms ra_processed
#print axioms dad_sent
#print axioms dad_transmitted

end Runs

end LinkSatisfiable
