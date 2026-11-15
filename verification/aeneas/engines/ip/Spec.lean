import Std

namespace IpSpec

structure Key where
  ipv6 : Bool
  source : Nat
  destination : Nat
  identification : Nat
  protocol : Nat
  deriving DecidableEq

structure Fragment where
  start : Nat
  bytes : List UInt8
  more : Bool

def Fragment.finish (f : Fragment) : Nat := f.start + f.bytes.length

def Fragment.byteAt (f : Fragment) (position : Nat) : Option UInt8 :=
  if f.start ≤ position then f.bytes[position - f.start]? else none

-- Internet Protocol section three and IPv6 section four define offsets in
-- eight octet units and require nonfinal fragments to have aligned lengths.
def Valid (maximum : Nat) (f : Fragment) : Prop :=
  f.start % 8 = 0 ∧ f.bytes ≠ [] ∧ f.finish ≤ maximum ∧
  (f.more = true → f.bytes.length % 8 = 0)

def Overlap (a b : Fragment) : Prop :=
  a.start < b.finish ∧ b.start < a.finish

def Disjoint (fragments : List Fragment) (f : Fragment) : Prop :=
  ∀ old ∈ fragments, ¬ Overlap old f

def EndFits (fragments : List Fragment) (last : Option Nat) (f : Fragment) : Prop :=
  (∀ n, last = some n → f.finish ≤ n ∧
    (f.more = false → f.finish = n) ∧ (f.more = true → f.finish < n)) ∧
  (f.more = false → ∀ old ∈ fragments, old.finish ≤ f.finish)

def FinalEnd (last : Option Nat) (f : Fragment) : Option Nat :=
  if f.more then last else some f.finish

-- Completion is coverage of every position, independently of arrival order.
def Complete (fragments : List Fragment) (last : Option Nat) : Prop :=
  ∃ n, last = some n ∧ ∀ position, position < n →
    ∃ f ∈ fragments, f.start ≤ position ∧ position < f.finish

structure Arp where
  hardware : Nat
  protocol : Nat
  hardwareLength : Nat
  protocolLength : Nat
  operation : Nat
  senderMac : List UInt8
  senderIp : List UInt8
  targetMac : List UInt8
  targetIp : List UInt8

def ValidArp (p : Arp) : Prop :=
  p.hardware = 1 ∧ p.protocol = 2048 ∧ p.hardwareLength = 6 ∧ p.protocolLength = 4 ∧
  (p.operation = 1 ∨ p.operation = 2) ∧ p.senderMac.length = 6 ∧
  p.targetMac.length = 6 ∧ p.senderIp.length = 4 ∧ p.targetIp.length = 4

structure Control where
  ipv6 : Bool
  source : List UInt8
  destination : List UInt8
  hopLimit : Nat
  fragmentHeader : Bool
  bytes : List UInt8

def octet (bytes : List UInt8) (position : Nat) : Nat :=
  match bytes[position]? with
  | some byte => byte.toNat
  | none => 0

def words : List UInt8 → Nat
  | [] => 0
  | [high] => high.toNat * 256
  | high :: low :: rest => high.toNat * 256 + low.toNat + words rest

def lengthOctets (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n / 16777216), UInt8.ofNat (n / 65536),
   UInt8.ofNat (n / 256), UInt8.ofNat n]

-- Internet Control Message Protocol for IPv6 includes the pseudo header.
def Control.checksumBytes (c : Control) : List UInt8 :=
  if c.ipv6 then c.source ++ c.destination ++ lengthOctets c.bytes.length ++
    [0, 0, 0, 58] ++ c.bytes else c.bytes

def ValidChecksum (c : Control) : Prop :=
  0 < words c.checksumBytes ∧ words c.checksumBytes % 65535 = 0

def ValidIcmp (c : Control) : Prop :=
  ValidChecksum c ∧
  let kind := octet c.bytes 0
  let code := octet c.bytes 1
  8 ≤ c.bytes.length ∧
  if c.ipv6 then
    (kind = 1 ∧ code ≤ 6) ∨ kind = 2 ∨ (kind = 3 ∧ code ≤ 1) ∨
    (kind = 4 ∧ code ≤ 2) ∨ ((kind = 128 ∨ kind = 129) ∧ code = 0)
  else
    (kind = 3 ∧ code ≤ 5) ∨ (kind = 5 ∧ code ≤ 3) ∨ (kind = 11 ∧ code ≤ 1) ∨
    ((kind = 0 ∨ kind = 4 ∨ kind = 8 ∨ kind = 12 ∨ kind = 15 ∨ kind = 16) ∧ code = 0) ∨
    ((kind = 13 ∨ kind = 14) ∧ code = 0 ∧ 20 ≤ c.bytes.length)

def linkLocal (address : List UInt8) : Prop :=
  address.length = 16 ∧ octet address 0 = 254 ∧ octet address 1 / 64 = 2

def ndOptions : Nat → List UInt8 → Bool → Prop
  | _, [], _ => True
  | 0, _ :: _, _ => False
  | _ + 1, [_], _ => False
  | fuel + 1, kind :: length :: data, allowSource =>
      let n := length.toNat
      0 < n ∧ n * 8 - 2 ≤ data.length ∧
      (kind.toNat = 1 → allowSource = true) ∧
      ((kind.toNat = 1 ∨ kind.toNat = 2 ∨ kind.toNat = 5) → n = 1) ∧
      (kind.toNat = 3 → n = 4) ∧ ndOptions fuel (data.drop (n * 8 - 2)) allowSource

-- Neighbor Discovery checks are applied before an event is exposed. A
-- fragment header is forbidden even when its offset and more flag are zero.
def ValidNeighbor (c : Control) : Prop :=
  c.ipv6 = true ∧ c.source.length = 16 ∧ c.destination.length = 16 ∧
  c.hopLimit = 255 ∧ c.fragmentHeader = false ∧ ValidChecksum c ∧
  octet c.bytes 1 = 0 ∧
  let kind := octet c.bytes 0
  let target := (c.bytes.drop 8).take 16
  let destination := (c.bytes.drop 24).take 16
  let unspecified := c.source.all (· == 0)
  let fixed := if kind = 133 then 8 else if kind = 134 then 16 else if kind = 137 then 40 else 24
  133 ≤ kind ∧ kind ≤ 137 ∧ fixed ≤ c.bytes.length ∧
  ndOptions c.bytes.length (c.bytes.drop fixed) (!unspecified || (kind != 133 && kind != 135)) ∧
  (kind = 134 → linkLocal c.source) ∧
  (kind = 135 → octet target 0 ≠ 255 ∧
    (unspecified = true → c.destination = [255, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 255] ++ target.drop 13)) ∧
  (kind = 136 → octet target 0 ≠ 255 ∧
    (octet c.bytes 4 / 64 % 2 = 1 → octet c.destination 0 ≠ 255)) ∧
  (kind = 137 → linkLocal c.source ∧ octet destination 0 ≠ 255 ∧
    (linkLocal target ∨ target = destination))

inductive State where
  | empty
  | collecting (key : Key) (deadline : Nat) (fragments : List Fragment) (last : Option Nat)
  | discarding (key : Key) (deadline : Nat)

inductive Output where
  | datagram (fragments : List Fragment)
  | arp (packet : Arp)
  | icmp (packet : Control)
  | neighbor (packet : Control)
  | overlap
  | invalid
  | capacity
  | expired

-- IPv6 section four requires a deadline measured from the first arrival.
-- Handling Overlapping IPv6 Fragments requires discarding the entire
-- datagram, including subsequent fragments with the same identity.
inductive Step (maximum capacity timeout now : Nat) :
    State → Key → Fragment → State → Option Output → Prop where
  | begin (key f)
      (valid : Valid maximum f) (room : 0 < capacity)
      (incomplete : ¬ Complete [f] (FinalEnd none f)) :
      Step maximum capacity timeout now .empty key f
        (.collecting key (now + timeout) [f] (FinalEnd none f)) none
  | collect (key deadline fs last f)
      (live : now < deadline) (valid : Valid maximum f)
      (room : fs.length < capacity) (disjoint : Disjoint fs f)
      (fits : EndFits fs last f)
      (incomplete : ¬ Complete (fs ++ [f]) (FinalEnd last f)) :
      Step maximum capacity timeout now (.collecting key deadline fs last) key f
        (.collecting key deadline (fs ++ [f]) (FinalEnd last f)) none
  | finish (key deadline fs last f)
      (live : now < deadline) (valid : Valid maximum f)
      (room : fs.length < capacity) (disjoint : Disjoint fs f)
      (fits : EndFits fs last f)
      (complete : Complete (fs ++ [f]) (FinalEnd last f)) :
      Step maximum capacity timeout now (.collecting key deadline fs last) key f
        .empty (some (.datagram (fs ++ [f])))
  | overlap (key deadline fs last f)
      (live : now < deadline) (collision : ∃ old ∈ fs, Overlap old f) :
      Step maximum capacity timeout now (.collecting key deadline fs last) key f
        (.discarding key deadline) (some .overlap)
  | invalid (key deadline fs last f)
      (live : now < deadline) (bad : ¬ Valid maximum f ∨ ¬ EndFits fs last f) :
      Step maximum capacity timeout now (.collecting key deadline fs last) key f
        (.discarding key deadline) (some .invalid)
  | capacity (key deadline fs last f)
      (live : now < deadline) (full : capacity ≤ fs.length) :
      Step maximum capacity timeout now (.collecting key deadline fs last) key f
        (.discarding key deadline) (some .capacity)
  | discarded (key deadline f) (live : now < deadline) :
      Step maximum capacity timeout now (.discarding key deadline) key f
        (.discarding key deadline) (some .overlap)
  | invalidBegin (key f) (bad : ¬ Valid maximum f) :
      Step maximum capacity timeout now .empty key f
        (.discarding key (now + timeout)) (some .invalid)

inductive Expire (now : Nat) : State → State → Prop where
  | collecting (key deadline fs last) (due : deadline ≤ now) :
      Expire now (.collecting key deadline fs last) .empty
  | discarding (key deadline) (due : deadline ≤ now) :
      Expire now (.discarding key deadline) .empty

structure Machine where
  slots : Nat → State
  received : Option Output
  transmitted : Bool
  hopLimit : UInt8

inductive Message where
  | fragment (slot : Nat) (key : Key) (fragment : Fragment)
  | whole (fragment : Fragment)
  | arp (packet : Arp)
  | icmp (packet : Control)
  | neighbor (packet : Control)
  | deadline (slot : Nat)
  | setHopLimit (value : UInt8)
  | takeReceived
  | transmit
  | takeTransmitted

-- Each slot follows the reassembly relation. Occupied receive and transmit
-- outputs block only their respective inputs; commands remain independent.
inductive Transition (maximum capacity timeout now : Nat) :
    Machine → Message → Machine → Prop where
  | fragment (s : Machine) (slot key fragment next output)
      (room : s.received = none)
      (step : Step maximum capacity timeout now (s.slots slot) key fragment next output) :
      Transition maximum capacity timeout now s (.fragment slot key fragment)
        { s with slots := fun i => if i = slot then next else s.slots i, received := output }
  | whole (s : Machine) (f : Fragment) (room : s.received = none)
      (unfragmented : f.start = 0 ∧ f.more = false) :
      Transition maximum capacity timeout now s (.whole f)
        { s with received := some (.datagram [f]) }
  | arp (s : Machine) (p : Arp) (room : s.received = none) (valid : ValidArp p) :
      Transition maximum capacity timeout now s (.arp p) { s with received := some (.arp p) }
  | icmp (s : Machine) (p : Control) (room : s.received = none) (valid : ValidIcmp p) :
      Transition maximum capacity timeout now s (.icmp p) { s with received := some (.icmp p) }
  | neighbor (s : Machine) (p : Control) (room : s.received = none) (valid : ValidNeighbor p) :
      Transition maximum capacity timeout now s (.neighbor p) { s with received := some (.neighbor p) }
  | deadline (s : Machine) (slot) (room : s.received = none)
      (due : Expire now (s.slots slot) .empty) :
      Transition maximum capacity timeout now s (.deadline slot)
        { s with slots := fun i => if i = slot then .empty else s.slots i,
                 received := some .expired }
  | command (s : Machine) (value) :
      Transition maximum capacity timeout now s (.setHopLimit value) { s with hopLimit := value }
  | receive (s : Machine) :
      Transition maximum capacity timeout now s .takeReceived { s with received := none }
  | transmit (s : Machine) (room : s.transmitted = false) :
      Transition maximum capacity timeout now s .transmit { s with transmitted := true }
  | transmitted (s : Machine) :
      Transition maximum capacity timeout now s .takeTransmitted { s with transmitted := false }

def Agrees (original : List UInt8) (f : Fragment) : Prop :=
  ∀ position byte, f.byteAt position = some byte → original[position]? = some byte

def Covers (original : List UInt8) (fragments : List Fragment) : Prop :=
  ∀ position byte, original[position]? = some byte →
    ∃ f ∈ fragments, f.byteAt position = some byte

def Reassembles (fragments : List Fragment) (output : List UInt8) : Prop :=
  ∀ position byte, output[position]? = some byte ↔
    ∃ f ∈ fragments, f.byteAt position = some byte

-- These are proof obligations, with no claim that the Rust transition has
-- been connected to this relation. The full translation must supply rustStep
-- and the interpretation of every reachable Rust state and message.
def RequiredRefinement {RustState : Type}
    (rustStep : RustState → Message → Option RustState)
    (interpret : RustState → Machine) (reachable : RustState → Prop)
    (maximum capacity timeout now : Nat) : Prop :=
  ∀ s message after, reachable s → rustStep s message = some after →
    Transition maximum capacity timeout now (interpret s) message (interpret after)

def RequiredReassembly {RustState : Type}
    (run : RustState → List Fragment → Option (List UInt8))
    (initial : RustState) : Prop :=
  ∀ original fragments output,
    (∀ f ∈ fragments, Agrees original f) → Covers original fragments →
    run initial fragments = some output → output = original

end IpSpec
