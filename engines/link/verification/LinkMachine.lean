import LinkEngineSpec
import Machine

/-!
# The link host as a two-way machine

One Ethernet interface's host (`LinkEngineSpec`) as core's two-way machine
(`Machines.Spec`), so that it can stand under IP in a stack. Nothing in
`LinkEngineSpec` changes: every protocol decision is its `Transition`, and
the frames are its `Interface` relations.

* From below the machine takes received frames, as octets. A frame
  addressed to the station (`Interface.Addressed`) that carries an ARP
  packet is RFC 826 Packet Reception (`Action.arp`); one that carries a
  Neighbor Discovery message the protocol lets this host accept is
  `Action.nd` (`Interface.NdDelivers`, RFC 4861 sections 6.1 and 7.1). Any
  other addressed IPv4 or IPv6 frame goes up to IP unchanged, with its link
  class (`ethernetInput`; RFC 894, RFC 2464 section 3, RFC 1812 section 3.2).
  A frame that every permitted decoder accepts, that is addressed to the
  station and that carries ARP or IP is never dropped.
* From above it takes IP's frames for a next hop (`StackBoundary.Frame`,
  as `Action.send4` or `Action.send6` by the IP version; RFC 1122 section
  2.3.2.2, RFC 4861 section 5.2) and the host's trusted requests.
* It gives up what IP takes (received packets), the outputs that are not
  for the wire (address events, membership requests, Address Unreachable,
  and so on), and the requests it could not take (`refused`).
* It gives down Ethernet frames: one per wire output, as the interface's
  `OutputFrame` allows (RFC 826, RFC 894, RFC 2464 sections 3 and 7, RFC
  4861 section 4 through `Link.Nd.EncodesInEthernet`). A wire output that
  no frame carries is not sent, as `Interface.Engine.transmit` may decline
  it.

The clock is the spec's: one `Action.tick` is one millisecond, and every
due timer runs at every tick (RFC 4861 sections 6.3, 7.2 and 7.3; RFC 4862
section 5.4). A step brings the clock to its caller's time a tick at a time,
then takes its inputs, the first with the room read before the clock moved
and each later one with room after the one before. The machine has work
at every next millisecond. A tick that the spec refuses (its outputs would
not fit) stops the clock until a neighbor pulls.

`Applies` keeps the spec's admission: an input the spec refuses changes
nothing in the spec state. A refused received frame is dropped (RFC 826
Packet Reception and RFC 4861 section 7.2.2 let a receiver drop what it
cannot store); a refused request goes back up.

`spec_laws` and `spec_progress` are the machine's own facts. What an
implementation proves (`Refines`, `Starts`) is in `LinkContracts.lean`.
-/

namespace LinkMachine

open LinkEngineSpec LinkEngineSpec.Interface Machines Aeneas.Std

/-! ## Items -/

/-- What the link takes from above: IP's datagram for a next hop, and the
trusted requests of `LinkEngineSpec.Action` (address configuration under
RFC 4862 section 5.4, positive advice under RFC 4861 section 7.3.1, link
failure under section 7.3.3, cache collection under section 5.3, ARP
failure under RFC 1122 section 2.3.2.1, reinitialization under RFC 4861
section 6.3.7, and a new link address under section 7.2.6). -/
inductive Command where
  | send (frame : StackBoundary.Frame)
  | install (address : LocalAddress)
  | withdraw (address : Ip6)
  | progress (nextHop : Ip6)
  | linkFailure (neighbor : Ip6)
  | collectNeighbor (neighbor : Ip6)
  | collectDestination (destination : Ip6)
  | arpFailure (destination : Bytes)
  | reinitialize
  | linkAddressChanged (mac : Mac)
  deriving DecidableEq, Repr

/-- What the link gives up. -/
inductive Up where
  /-- A received IPv4 or IPv6 packet for IP, with its link class. -/
  | received (input : StackBoundary.IpInput Bytes)
  /-- An output of the spec that is not for the wire (`Output.onWire`). -/
  | output (o : Output)
  /-- A request the link did not take. -/
  | refused (c : Command)

/-- The IP version of a datagram: the high four bits of its first octet
(RFC 791 section 3.1, RFC 8200 section 3). -/
def version (bytes : Bytes) : Nat := Link.byteAt bytes 0 / 16

/-- An IP datagram for a next hop as the spec's send. IPv4 resolves the
next hop with ARP and keeps the remote destination in the octets (RFC 1122
section 2.3.2.2); IPv6 names its source and destination from the fixed
header (RFC 8200 section 3) and resolves the next hop IP chose (RFC 4861
section 5.2). Neither version is not a datagram this link sends. -/
def sendAction (frame : StackBoundary.Frame) : Option Action :=
  if version frame.bytes = 4 then
    some (.send4 ⟨(frame.bytes.drop 12).take 4, frame.nextHop, frame.bytes⟩)
  else if version frame.bytes = 6 then
    some (.send6 { source := Link.Nd.ip6At frame.bytes 8
                   destination := Link.Nd.ip6At frame.bytes 24
                   content := .data frame.bytes
                   nextHop := some (Link.Nd.ip6At frame.nextHop 0) })
  else none

/-- The spec action of a request. -/
def Command.action : Command → Option Action
  | .send frame => sendAction frame
  | .install address => some (.install address)
  | .withdraw address => some (.withdraw address)
  | .progress nextHop => some (.progress nextHop)
  | .linkFailure neighbor => some (.linkFailure neighbor)
  | .collectNeighbor neighbor => some (.collectNeighbor neighbor)
  | .collectDestination destination => some (.collectDestination destination)
  | .arpFailure destination => some (.arpFailure destination)
  | .reinitialize => some .reinitialize
  | .linkAddressChanged mac => some (.linkAddressChanged mac)

/-- The Ethernet destination class (RFC 1812 section 3.2): the broadcast
address (IEEE 802.3 clause 3.2.3: all ones), another group address, or an
individual address. -/
def ethernetCast (dst : Mac) : StackBoundary.LinkCast :=
  if dst = Link.Eth.broadcast then .broadcast
  else if Link.Eth.isGroup dst then .multicast
  else .unicast

/-- A typed frame's IPv4 or IPv6 octets for IP, whole, with the link
class: the destination class for IPv4 and the group indication for IPv6
(RFC 4443 section 2.4 (e.4), (e.5)). Ethernet padding stays with IP, whose
length fields delimit the datagram (RFC 894; RFC 2464 section 3). -/
def ethernetInput (frame : Link.Eth.Frame) : Option (StackBoundary.IpInput Bytes) :=
  match frame.payload with
  | .typed kind bytes =>
    if kind = Link.Eth.etherTypeIPv4 then some (.ipv4 bytes (ethernetCast frame.dst))
    else if kind = Link.Eth.etherTypeIPv6 then some (.ipv6 bytes (Link.Eth.isGroup frame.dst))
    else none
  | .llc _ => none

/-! ## Taking a frame -/

/-- What a received frame is to this host. -/
inductive Received where
  | action (a : Action)
  | ip (input : StackBoundary.IpInput Bytes)
  | drop

/-- A frame the station must take: every permitted decoder accepts it,
it is addressed to the station, and it carries a well-formed ARP packet
or IPv4 or IPv6. -/
def Owed (s : State) (wire : Bytes) : Prop :=
  ∃ f, Accepted wire f ∧ Addressed s f ∧
    ((∃ p, Link.Arp.ofFrame f = some (.ok p)) ∨ (ethernetInput f).isSome)

/-- How the station reads a received frame in state `s`, with the IPv6
providers `layer`. A Neighbor Discovery message the protocol accepts goes
to the spec; an IPv6 frame that does not carry one goes to IP, as any other
IPv4 or IPv6 frame does. -/
inductive Ingress (layer : Link.Nd.Ipv6Layer) (s : State) (wire : Bytes) : Received → Prop
  | arp {f : Link.Eth.Frame} {p : ArpPacket} : Link.Eth.Receives wire (.ok f) → Addressed s f →
      Link.Arp.ofFrame f = some (.ok p) → Ingress layer s wire (.action (.arp p))
  | nd {f : Link.Eth.Frame} {ip : IpFields} {m : NdMessage} {authenticated : Bool} :
      Link.Eth.Receives wire (.ok f) → Addressed s f →
      NdDelivers (receiverOf s) layer wire ip m authenticated →
      Ingress layer s wire (.action (.nd ip m authenticated))
  | ip {f : Link.Eth.Frame} {input : StackBoundary.IpInput Bytes} :
      Link.Eth.Receives wire (.ok f) → Addressed s f → ethernetInput f = some input →
      (¬ ∃ ip m authenticated, NdDelivers (receiverOf s) layer wire ip m authenticated) →
      Ingress layer s wire (.ip input)
  | drop : ¬ Owed s wire → Ingress layer s wire .drop

/-! ## The machine's state -/

/-- The spec state of the host, what waits to go up that the spec does not
hold, and what the machine took and gave. -/
structure Host where
  link : State
  pending : List Up
  trace : Trace Bytes Up Command Bytes

/-- One received frame: the spec's transition on what it carries, or a
packet for IP, or nothing. -/
inductive TakeFrame (layer : Link.Nd.Ipv6Layer) : Host → Bytes → Host → Prop
  | link {h : Host} {wire : Bytes} {a : Action} {o : Option Output} {link : State} :
      Ingress layer h.link wire (.action a) → Transition h.link a o link →
      TakeFrame layer h wire
        { h with link, trace := { h.trace with below := h.trace.below ++ [wire] } }
  | ip {h : Host} {wire : Bytes} {input : StackBoundary.IpInput Bytes} :
      Ingress layer h.link wire (.ip input) →
      TakeFrame layer h wire
        { h with pending := h.pending ++ [.received input]
                 trace := { h.trace with below := h.trace.below ++ [wire] } }
  | drop {h : Host} {wire : Bytes} :
      Ingress layer h.link wire .drop →
      TakeFrame layer h wire { h with trace := { h.trace with below := h.trace.below ++ [wire] } }

/-- One request from above: the spec's transition on it, or, when the spec
refuses it or it is not a datagram this link sends, the request back up. -/
inductive TakeCommand : Host → Command → Host → Prop
  | taken {h : Host} {c : Command} {a : Action} {link : State} :
      c.action = some a → Transition h.link a none link →
      TakeCommand h c { h with link, trace := { h.trace with above := h.trace.above ++ [c] } }
  | refused {h : Host} {c : Command} {a : Action} {o : Output} {link : State} :
      c.action = some a → Transition h.link a (some o) link →
      TakeCommand h c
        { h with link, pending := h.pending ++ [.refused c]
                 trace := { h.trace with above := h.trace.above ++ [c] } }
  | unsent {h : Host} {c : Command} :
      c.action = none →
      TakeCommand h c
        { h with pending := h.pending ++ [.refused c]
                 trace := { h.trace with above := h.trace.above ++ [c] } }

/-! ## The clock -/

/-- Spec ticks, one millisecond each, from `s` until the clock reads `now`,
or until the spec refuses a tick. -/
inductive Ticks : State → Nat → State → Prop
  | done {s : State} {now : Nat} : now ≤ s.now → Ticks s now s
  | stall {s s' : State} {now : Nat} {o : Output} :
      s.now < now → Transition s .tick (some o) s' → Ticks s now s'
  | tick {s s₁ s₂ : State} {now : Nat} :
      s.now < now → Transition s .tick none s₁ → Ticks s₁ now s₂ → Ticks s now s₂

/-- The clock of a step at `now`. -/
def Clock (h : Host) (now : U64) (h' : Host) : Prop :=
  Ticks h.link now.val h'.link ∧ h'.pending = h.pending ∧ h'.trace = h.trace

/-- The next millisecond, while the clock has one. -/
def wake (h : Host) : Option U64 :=
  if h.link.now + 1 < 2 ^ 64 then some ⟨BitVec.ofNat 64 (h.link.now + 1)⟩ else none

/-- The clock is at its last value. -/
def spent (h : Host) : Prop := 2 ^ 64 ≤ h.link.now + 1

/-! ## Room -/

/-- The outputs one input can add: the work budget, the RFC 4861 section
4.6 and RFC 8200 section 3 option burst of one ND message (four address
events per option), a neighbor's packet queue, and initialization's five
events. `Config.Valid` makes the output capacity at least this. -/
def reserve (c : Config) : Nat := c.workCapacity + 4 * 8191 + c.queueCapacity + 5

/-- Room for one more input: what waits to go up and the spec's outputs,
with the reserve, fit the output capacity. -/
def room (h : Host) : Prop :=
  h.pending.length + h.link.out.length + reserve h.link.config ≤ h.link.config.outputCapacity

/-- Inputs taken in order, each with room before it. -/
inductive Takes {X : Type} (apply : Host → X → Host → Prop) : Host → List X → Host → Prop
  | nil (h : Host) : Takes apply h [] h
  | cons {h h₁ h₂ : Host} {x : X} {xs : List X} :
      room h → apply h x h₁ → Takes apply h₁ xs h₂ → Takes apply h (x :: xs) h₂

/-- A step at `now`: bring the clock to `now`, then take `xs`, the first
with the room read before the clock moved. It did something when a tick
was due or it took an input. -/
def Step {X : Type} (apply : Host → X → Host → Prop) (h : Host) (now : U64) (xs : List X)
    (did : Bool) (h' : Host) : Prop :=
  did = (decide (h.link.now < now.val) || !xs.isEmpty) ∧
  match xs with
  | [] => Clock h now h'
  | x :: rest => room h ∧ ∃ h₁ h₂, Clock h now h₁ ∧ apply h₁ x h₂ ∧ Takes apply h₂ rest h'

/-! ## Outlets -/

/-- What can go up: a pending item, or an output not for the wire. -/
def holdsUp (h : Host) : Prop := h.pending ≠ [] ∨ ∃ o ∈ h.link.out, Interface.Output.onWire o = false

/-- A pull from above. Pending items go first, then the spec's outputs not
for the wire, in the order the spec queued them. -/
inductive GiveUp : Host → Option Up → Host → Prop
  | pending {h : Host} {u : Up} {rest : List Up} : h.pending = u :: rest →
      GiveUp h (some u) { h with pending := rest, trace := { h.trace with up := h.trace.up ++ [u] } }
  | output {h : Host} {pre post : List Output} {o : Output} : h.pending = [] →
      h.link.out = pre ++ o :: post → (∀ x ∈ pre, Interface.Output.onWire x = true) → Interface.Output.onWire o = false →
      GiveUp h (some (.output o))
        { h with link := { h.link with out := pre ++ post }
                 trace := { h.trace with up := h.trace.up ++ [.output o] } }
  | none {h : Host} : ¬ holdsUp h → GiveUp h none h

/-- A frame carries this output from state `s` for some causing event. -/
def Sendable (layer : Link.Nd.Ipv6Layer) (s : State) (o : Output) : Prop :=
  ∃ cause wire, OutputFrame s layer cause o wire

/-- What can go down: a wire output some frame carries. -/
def holdsDown (layer : Link.Nd.Ipv6Layer) (h : Host) : Prop :=
  ∃ o ∈ h.link.out, Sendable layer h.link o

/-- A pull from below: the frame for the first wire output that a frame
carries. Wire outputs before it that no frame carries are not sent. -/
inductive GiveDown (layer : Link.Nd.Ipv6Layer) : Host → Option Bytes → Host → Prop
  | frame {h : Host} {pre post : List Output} {o : Output} {cause : Link.Nd.Cause} {wire : Bytes} :
      h.link.out = pre ++ o :: post → (∀ x ∈ pre, ¬ Sendable layer h.link x) →
      OutputFrame h.link layer cause o wire →
      GiveDown layer h (some wire)
        { h with link := { h.link with out := pre.filter (fun x => !Interface.Output.onWire x) ++ post }
                 trace := { h.trace with down := h.trace.down ++ [wire] } }
  | none {h : Host} : ¬ holdsDown layer h → GiveDown layer h none h

def natRank : Rank Nat := ⟨(· < ·), Nat.lt_wfRel.wf, Nat.lt_trans⟩

/-- What the machine holds: pending items and the spec's outputs. -/
def held (h : Host) : Nat := h.pending.length + h.link.out.length

def upOutlet : Outlet Host Up where
  K := Nat
  rank := natRank
  measure := held
  give := GiveUp
  holds := holdsUp
  some_lt := by
    intro b b' x g
    cases g with
    | pending e => simp only [held, natRank, e, List.length_cons]; omega
    | output _ e => simp only [held, natRank, e, List.length_append, List.length_cons]; omega
  some_holds := by
    intro b b' x g
    cases g with
    | pending e => exact Or.inl (by simp [e])
    | @output pre post o _ e _ wire => exact Or.inr ⟨o, by simp [e], wire⟩
  none_same := by
    intro b b' g
    cases g with
    | none h => exact ⟨h, rfl⟩

def downOutlet (layer : Link.Nd.Ipv6Layer) : Outlet Host Bytes where
  K := Nat
  rank := natRank
  measure := held
  give := GiveDown layer
  holds := holdsDown layer
  some_lt := by
    intro b b' x g
    cases g with
    | @frame pre post o cause wire e _ _ =>
      have := List.length_filter_le (fun x : Output => !Interface.Output.onWire x) pre
      simp only [held, natRank, e, List.length_append, List.length_cons]
      omega
  some_holds := by
    intro b b' x g
    cases g with
    | @frame pre post o cause _ e _ f => exact ⟨o, by simp [e], cause, _, f⟩
  none_same := by
    intro b b' g
    cases g with
    | none h => exact ⟨h, rfl⟩

/-! ## The machine -/

/-- The host's start: the spec's initial state for `config`, nothing
pending, nothing taken or given. -/
def Init (config : Config) (h : Host) : Prop :=
  (∃ c, h.link = initial config c) ∧ h.pending = [] ∧ h.trace = ⟨[], [], [], []⟩

/-- Every frame is one a sender may emit for some Ethernet request (IEEE
802.3 clause 3; IEEE 802.1Q clause 9): addresses, Length/Type, client data
and permitted pad, within the frame capacity. -/
def Framed (frames : List Bytes) : Prop := ∀ w ∈ frames, ∃ r, Link.Eth.Encodes r w

/-- A frame `OutputFrame` allows is an Ethernet frame. -/
theorem outputFrame_framed {s : State} {layer : Link.Nd.Ipv6Layer} {cause : Link.Nd.Cause}
    {o : Output} {wire : Bytes} (h : OutputFrame s layer cause o wire) :
    ∃ r, Link.Eth.Encodes r wire := by
  unfold OutputFrame at h
  split at h
  · obtain ⟨r, -, -, -, e⟩ := h
    exact ⟨r, e⟩
  · obtain ⟨r, -, -, -, -, e⟩ := h
    exact ⟨r, e⟩
  · split at h
    · obtain ⟨r, -, -, -, -, -, e⟩ := h
      exact ⟨r, e⟩
    · obtain ⟨_, _, _, r, _, _, _, _, _, e⟩ := h
      exact ⟨r, e.2.2.2.1⟩
  · exact h.elim

/-- The link host as a two-way machine, for the IPv6 providers `layer` and
the configuration `config`. -/
def spec (layer : Link.Nd.Ipv6Layer) (config : Config) : Spec Host Bytes Up Command Bytes where
  init := Init config
  Inv h := Framed h.trace.down
  takeBelow := Step (TakeFrame layer)
  takeAbove := Step TakeCommand
  roomBelow := room
  roomAbove := room
  wake := wake
  spent := spent
  up := upOutlet
  down := downOutlet layer
  trace := Host.trace
  AssumesBelow _ := True
  AssumesAbove _ := True
  GuaranteesUp _ := True
  GuaranteesDown := Framed

/-! ## Laws -/

theorem clock_trace {h h' : Host} {now : U64} (c : Clock h now h') : h'.trace = h.trace := c.2.2

theorem takeFrame_trace {layer : Link.Nd.Ipv6Layer} {h h' : Host} {wire : Bytes}
    (t : TakeFrame layer h wire h') :
    h'.trace = { h.trace with below := h.trace.below ++ [wire] } := by
  cases t <;> rfl

theorem takeCommand_trace {h h' : Host} {c : Command} (t : TakeCommand h c h') :
    h'.trace = { h.trace with above := h.trace.above ++ [c] } := by
  cases t <;> rfl

theorem takes_below {layer : Link.Nd.Ipv6Layer} {h h' : Host} {xs : List Bytes}
    (t : Takes (TakeFrame layer) h xs h') :
    h'.trace = { h.trace with below := h.trace.below ++ xs } := by
  induction t with
  | nil => simp
  | cons _ a _ ih => rw [ih, takeFrame_trace a]; simp

theorem takes_above {h h' : Host} {xs : List Command} (t : Takes TakeCommand h xs h') :
    h'.trace = { h.trace with above := h.trace.above ++ xs } := by
  induction t with
  | nil => simp
  | cons _ a _ ih => rw [ih, takeCommand_trace a]; simp

theorem step_below {layer : Link.Nd.Ipv6Layer} {h h' : Host} {now : U64} {xs : List Bytes}
    {did : Bool} (s : Step (TakeFrame layer) h now xs did h') :
    h'.trace = { h.trace with below := h.trace.below ++ xs } := by
  obtain ⟨-, s⟩ := s
  cases xs with
  | nil => rw [clock_trace s]; simp
  | cons x rest =>
    obtain ⟨-, h₁, h₂, c, a, t⟩ := s
    rw [takes_below t, takeFrame_trace a, clock_trace c]
    simp

theorem step_above {h h' : Host} {now : U64} {xs : List Command} {did : Bool}
    (s : Step TakeCommand h now xs did h') :
    h'.trace = { h.trace with above := h.trace.above ++ xs } := by
  obtain ⟨-, s⟩ := s
  cases xs with
  | nil => rw [clock_trace s]; simp
  | cons x rest =>
    obtain ⟨-, h₁, h₂, c, a, t⟩ := s
    rw [takes_above t, takeCommand_trace a, clock_trace c]
    simp

theorem spec_laws (layer : Link.Nd.Ipv6Layer) (config : Config) : (spec layer config).Laws where
  init_trace := fun i => i.2.2
  takeBelow := step_below
  takeAbove := step_above
  giveUp := by
    intro a o a' g
    cases g with
    | pending => rfl
    | output => rfl
    | none => simp
  giveDown := by
    intro a o a' g
    cases g with
    | frame => rfl
    | none => simp
  inv_init := fun i => by
    show Framed _
    rw [i.2.2]
    intro w m
    cases m
  inv_takeBelow := fun inv s => by
    show Framed _
    rw [step_below s]
    exact inv
  inv_takeAbove := fun inv s => by
    show Framed _
    rw [step_above s]
    exact inv
  inv_giveUp := fun inv g => by
    cases g with
    | pending => exact inv
    | output => exact inv
    | none => exact inv
  inv_giveDown := fun inv g => by
    cases g with
    | frame _ _ f =>
      intro w m
      rcases List.mem_append.mp m with old | new
      · exact inv w old
      · rw [List.mem_singleton.mp new]
        exact outputFrame_framed f
    | none => exact inv
  guarantees := fun inv => ⟨trivial, inv⟩

#print axioms spec_laws

/-! ## Progress -/

theorem ticks_idle {s s' : State} {now : Nat} (t : Ticks s now s') (early : now ≤ s.now) :
    s' = s := by
  cases t with
  | done => rfl
  | stall late => omega
  | tick late => omega

theorem wake_some {h : Host} (fresh : ¬ spent h) :
    wake h = some ⟨BitVec.ofNat 64 (h.link.now + 1)⟩ := by
  have small : h.link.now + 1 < 2 ^ 64 := Nat.lt_of_not_le fresh
  unfold wake
  split
  · rfl
  · contradiction

theorem two_64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num

/-- The wake has come exactly when the clock is behind the caller's time. -/
theorem due_iff {h : Host} {now : U64} : Due (wake h) now ↔ h.link.now < now.val := by
  unfold wake
  split
  · rename_i small
    show (⟨BitVec.ofNat 64 (h.link.now + 1)⟩ : U64) ≤ now ↔ _
    rw [UScalar.le_equiv]
    have e : (⟨BitVec.ofNat 64 (h.link.now + 1)⟩ : U64).val = h.link.now + 1 := by
      show (BitVec.ofNat 64 (h.link.now + 1)).toNat = _
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt small
    rw [e]
    omega
  · rename_i large
    rw [two_64] at large
    have bound : now.val ≤ 18446744073709551615 := by scalar_tac
    show False ↔ _
    exact ⟨False.elim, fun lt => by omega⟩

/-- A step that did nothing took nothing and changed nothing. -/
theorem step_quiet {X : Type} {apply : Host → X → Host → Prop} {h h' : Host} {now : U64}
    {xs : List X} (s : Step apply h now xs false h') : xs = [] ∧ h' = h := by
  obtain ⟨did, s⟩ := s
  cases xs with
  | cons x rest => simp at did
  | nil =>
    refine ⟨rfl, ?_⟩
    have notDue : now.val ≤ h.link.now := by
      simp only [List.isEmpty_nil, Bool.not_true, Bool.or_false] at did
      exact Nat.le_of_not_lt (of_decide_eq_false did.symm)
    obtain ⟨t, p, tr⟩ := s
    have e := ticks_idle t notDue
    cases h'
    cases h
    simp_all

theorem step_works {X : Type} {apply : Host → X → Host → Prop} {h h' : Host} {now : U64}
    {xs : List X} {did : Bool} (due : Due (wake h) now) (s : Step apply h now xs did h') :
    did = true := by
  rw [s.1, decide_eq_true (due_iff.mp due), Bool.true_or]

theorem step_idle {X : Type} {apply : Host → X → Host → Prop} {h h' : Host} {now : U64}
    (s : Step apply h now ([] : List X) true h') : Due (wake h) now := by
  have e := s.1
  simp only [List.isEmpty_nil, Bool.not_true, Bool.or_false] at e
  exact due_iff.mpr (of_decide_eq_true e.symm)

/-- The host starts at time zero. -/
theorem initial_now (config : Config) (c : Choices) : (initial config c).now = 0 := by
  simp only [initial, installAddress]
  split_ifs <;> simp [reportAssigned, emit]

theorem spec_progress (layer : Link.Nd.Ipv6Layer) (config : Config) :
    (spec layer config).Progress where
  quietBelow := fun s => by
    obtain ⟨e, rfl⟩ := step_quiet s
    exact ⟨e, Spec.Same.refl _ _⟩
  quietAbove := fun s => by
    obtain ⟨e, rfl⟩ := step_quiet s
    exact ⟨e, Spec.Same.refl _ _⟩
  worksBelow := fun _ due s => step_works due s
  worksAbove := fun _ due s => step_works due s
  idleBelow := fun _ s => step_idle (apply := TakeFrame layer) s
  idleAbove := fun _ s => step_idle (apply := TakeCommand) s
  blocked := by
    intro a _ _
    by_cases sp : spent a
    · exact Or.inr (Or.inr (Or.inr sp))
    · exact Or.inr (Or.inr (Or.inl (by
        show wake a ≠ none
        rw [wake_some sp]
        simp)))
  live := by
    intro a i
    obtain ⟨⟨c, e⟩, -, -⟩ := i
    show ¬ (2 ^ 64 ≤ a.link.now + 1)
    rw [e, initial_now, two_64]
    omega

#print axioms spec_progress

end LinkMachine
