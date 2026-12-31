import RouterAcceptance.Calls
import Router.Spec
import WirePrelude

/-! # Packets, addresses and what changes on the way

An address is its octets: four or sixteen. `HopLess` says what a router makes of a packet it passes on, and `Piece`
what goes out of it at once: all of it, or the next fragment. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace RouterAccept

/-! ## Addresses -/

def octetsOf : fictionet_core.addresses.Address → Octets
  | .V4 a => a.val
  | .V6 a => a.val

def byte (b : Octets) (i : Nat) : Nat := (b.getD i 0#u8).val

/-- Two octets as a number, the high one first. -/
def pair (b : Octets) (i : Nat) : Nat := byte b i * 256 + byte b (i + 1)

def part (b : Octets) (i n : Nat) : Octets := (b.drop i).take n

/-- Basic Match of RFC 1812 section 5.2.4.3: the first `n` bits of `net` and `a` are the same. -/
def Covers (net : Octets) (n : Nat) (a : Octets) : Prop :=
  net.length = a.length ∧
    (FictionetSpec.Router.Route.mk (BitVec.ofNat (8 * a.length) (Wire.beNat net)) n 0).covers
      (BitVec.ofNat (8 * a.length) (Wire.beNat a)) = true

/-- Good on one link only (RFC 3927 section 2.7, RFC 4291 section 2.5.6). -/
def LinkLocal (a : Octets) : Prop :=
  (a.length = 4 ∧ pair a 0 = 0xa9fe) ∨ (a.length = 16 ∧ pair a 0 / 64 = 0x3fa)

/-- The address of many machines: a group, or IPv4's limited broadcast address. -/
def Group (a : Octets) : Prop :=
  (a.length = 4 ∧ (byte a 0 / 16 = 14 ∨ Wire.beNat a = 0xffffffff)) ∨ (a.length = 16 ∧ byte a 0 = 0xff)

/-- A group that ends at its link (RFC 5771 section 4, RFC 4291 section 2.7). -/
def GroupOfLink (a : Octets) : Prop :=
  (a.length = 4 ∧ (byte a 0 = 255 ∨ Wire.beNat a / 256 = 0xe00000)) ∨ (a.length = 16 ∧ byte a 1 % 16 ≤ 2)

/-- A broadcast address of the IPv4 network of `n` bits with `own` in it, in its present form or the older one of all
zeros (RFC 1812 section 5.3.5). -/
def BroadcastOf (own : Octets) (n : Nat) (a : Octets) : Prop :=
  a.length = 4 ∧ n < 31 ∧ Covers own n a ∧
    (Wire.beNat a % 2 ^ (32 - n) = 2 ^ (32 - n) - 1 ∨ Wire.beNat a % 2 ^ (32 - n) = 0)

/-- The Subnet-Router anycast address of the IPv6 network of `n` bits with `own` in it (RFC 4291 section 2.6.1). -/
def AnycastOf (own : Octets) (n : Nat) (a : Octets) : Prop :=
  a.length = 16 ∧ n < 127 ∧ Covers own n a ∧ Wire.beNat a % 2 ^ (128 - n) = 0

/-- A group that every router is in: all nodes of the link, or all routers of the link or the site (RFC 4291 section
2.8). -/
def GroupOfRouters (a : Octets) : Prop :=
  a.length = 16 ∧ Wire.beNat a ∈ [0xff02 * 2 ^ 112 + 1, 0xff02 * 2 ^ 112 + 2, 0xff05 * 2 ^ 112 + 2]

/-! ## Packets -/

/-- The octets as `rfc/` has them. -/
def spec (p : Octets) : List UInt8 := p.map fun b => ⟨b.bv⟩

def IsV4 (p : Octets) : Prop := byte p 0 / 16 = 4

instance (p : Octets) : Decidable (IsV4 p) := inferInstanceAs (Decidable (_ = _))

def source (p : Octets) : Octets := if IsV4 p then part p 12 4 else part p 8 16

def destination (p : Octets) : Octets := if IsV4 p then part p 16 4 else part p 24 16

def headerLength (p : Octets) : Nat := if IsV4 p then byte p 0 % 16 * 4 else 40

/-- The octets after the header. -/
def body (p : Octets) : Octets := p.drop (headerLength p)

/-- The packet is as long as it says, after a header that is there. -/
def Whole (p : Octets) : Prop :=
  if IsV4 p then 20 ≤ headerLength p ∧ headerLength p ≤ p.length ∧ pair p 2 = p.length
  else byte p 0 / 16 = 6 ∧ 40 ≤ p.length ∧ 40 + pair p 4 = p.length

/-- The Internet checksum in `b` holds (RFC 1071). -/
def Holds (b : Octets) : Prop := Wire.onesSum b = 65535

instance (b : Octets) : Decidable (Holds b) := inferInstanceAs (Decidable (_ = _))

/-- The IP packet at the front of `b`, cut to its length field: `none` when its header is broken or cut off, or for an
IPv6 jumbogram (RFC 1812 section 5.2.2, RFC 8200 section 3, RFC 2675 section 3). -/
def packetOf (b : Octets) : Option Octets :=
  if IsV4 b then
    let hl := headerLength b
    let len := pair b 2
    if 20 ≤ hl ∧ hl ≤ len ∧ len ≤ b.length ∧ Holds (b.take hl) then some (b.take len) else none
  else if byte b 0 / 16 = 6 then
    let len := 40 + pair b 4
    if len ≤ b.length ∧ ¬ (pair b 4 = 0 ∧ byte b 6 = 0) then some (b.take len) else none
  else none

/-! ## The options of a packet on its way (RFC 791 section 3.1, RFC 1812 section 5.3.13) -/

/-- What a router writes with: which addresses are its own for the packet, which it may write, and the time. -/
structure Writer where
  mine : Octets → Prop
  me : Octets → Prop
  clock : Octets

/-- `o` with `new` in the slot its pointer names, and the pointer moved past it. -/
def writeSlot (o new : Octets) : Octets :=
  o.take 2 ++ [Wire.byte (byte o 2 + new.length)] ++ part o 3 (byte o 2 - 4) ++ new ++
    o.drop (byte o 2 - 1 + new.length)

/-- The slot of `n` octets the pointer of `o` names. -/
def slot (o : Octets) (n : Nat) : Octets := part o (byte o 2 - 1) n

/-- That slot is inside the option. -/
def HasSlot (o : Octets) (n : Nat) : Prop := 4 ≤ byte o 2 ∧ byte o 2 - 1 + n ≤ o.length

/-- One option as the router writes it: Record Route takes its address, Timestamp its time, with its address
before it or at its own name, or one more overflow; every other option stays. -/
inductive Wrote : Option Writer → Octets → Octets → Prop where
  | stays (w : Option Writer) (o : Octets) : Wrote w o o
  | recorded {w : Writer} {o me : Octets} (type : byte o 0 = 7) (free : HasSlot o 4) (own : w.me me) :
      Wrote (some w) o (writeSlot o me)
  | timed {w : Writer} {o : Octets} (type : byte o 0 = 68) (flag : byte o 3 % 16 = 0) (free : HasSlot o 4) :
      Wrote (some w) o (writeSlot o w.clock)
  | registered {w : Writer} {o me : Octets} (type : byte o 0 = 68) (flag : byte o 3 % 16 = 1)
      (free : HasSlot o 8) (own : w.me me) : Wrote (some w) o (writeSlot o (me ++ w.clock))
  | named {w : Writer} {o : Octets} (type : byte o 0 = 68) (free : HasSlot o 8) (own : w.mine (slot o 4)) :
      Wrote (some w) o (writeSlot o (slot o 4 ++ w.clock))
  | overflowed {w : Writer} {o : Octets} (type : byte o 0 = 68) (full : o.length < byte o 2)
      (room : byte o 3 / 16 < 15) : Wrote (some w) o (o.set 3 (Wire.byte (byte o 3 + 16)))

/-- A source route `o` followed from the destination `dest`: while that is the router's and the route goes on,
its next address becomes the destination, and the router's address takes the slot. -/
inductive Follows : Option Writer → Octets → Octets → Octets → Octets → Prop where
  | ends {w : Option Writer} {dest o : Octets} (done : ∀ w' ∈ w, w'.mine dest → o.length < byte o 2) :
      Follows w dest o dest o
  | step {w : Writer} {dest o me last o' : Octets} (here : w.mine dest) (free : HasSlot o 4) (own : w.me me)
      (rest : Follows (some w) (slot o 4) (writeSlot o me) last o') : Follows (some w) dest o last o'

/-- The options of the header, as `rfc/ip` reads them. -/
def framing (p : Octets) : FictionetSpec.Ip.OptionFraming :=
  FictionetSpec.Ip.frameIpv4Options 20 (spec (part p 20 (headerLength p - 20)))

/-- The packet has a source route of the type `kind`: 131 for a loose one, 137 for a strict one. -/
def HasRoute (p : Octets) (kind : Nat) : Prop := ∃ at_ size data, (at_, .tlv kind size data) ∈ (framing p).items

/-- The options of `p` break a rule, and the octet `i` is where (RFC 792, Parameter Problem). For an option whose
length can't be, it is the option's type, as in Linux, or its length. -/
def WrongAt (p : Octets) (i : Nat) : Prop :=
  ∃ e, FictionetSpec.Ip.Ipv4OptionsError (spec (part p 20 (headerLength p - 20))) e ∧
    (e.report = .parameterProblem 0 i ∨ ((framing p).error = some e ∧ e = .optionBadLength (i + 1)))

/-- The option is a source route, loose or strict. -/
def IsRoute (o : Octets) : Prop := byte o 0 = 131 ∨ byte o 0 = 137

/-- An option of its kind, its length and its data. -/
def IsOption (o : Octets) : Prop := 2 ≤ o.length ∧ byte o 1 = o.length ∧ 2 ≤ byte o 0

/-- The options of a packet for `dest` as they leave: `Options w later dest before last after`, for `last`. In a
fragment that is not the first (`later`) the options that are not copied are blank (RFC 791 section 3.1). -/
inductive Options (w : Option Writer) (later : Bool) : Octets → Octets → Octets → Octets → Prop where
  | none (dest : Octets) : Options w later dest [] dest []
  | ended (dest rest : Octets) : Options w later dest (0#u8 :: rest) dest (0#u8 :: rest)
  | blank {dest last rest rest' : Octets} (more : Options w later dest rest last rest') :
      Options w later dest (1#u8 :: rest) last (1#u8 :: rest')
  | dropped {dest last o rest rest' : Octets} (option : IsOption o) (notCopied : later = true ∧ byte o 0 < 128)
      (more : Options w later dest rest last rest') :
      Options w later dest (o ++ rest) last (List.replicate o.length 1#u8 ++ rest')
  | wrote {dest last o o' rest rest' : Octets} (option : IsOption o) (other : ¬ IsRoute o)
      (copied : later = true → 128 ≤ byte o 0) (written : Wrote w o o')
      (more : Options w later dest rest last rest') : Options w later dest (o ++ rest) last (o' ++ rest')
  /-- A source route. A second one is followed only when the first ended at the router. -/
  | route {dest next last o o' rest rest' : Octets} (option : IsOption o) (route : IsRoute o)
      (followed : Follows w dest o next o') (more : Options w later next rest last rest') :
      Options w later dest (o ++ rest) last (o' ++ rest')

/-! ## What leaves -/

/-- The packet `p` on its way, as the router lets it go: it has a hop left and goes on with one less, its IPv4
options written, for `last`, where a source route leads. -/
inductive HopLess (w : Writer) (p last : Octets) : Octets → Prop where
  | v6 (six : ¬ IsV4 p) (hops : 2 ≤ byte p 7) (dest : last = destination p) :
      HopLess w p last (p.set 7 (Wire.byte (byte p 7 - 1)))
  | v4 {header : Octets} (four : IsV4 p) (hops : 2 ≤ byte p 8) (length : header.length = headerLength p)
      (same : ∀ i < 16, i ≠ 8 → i ≠ 10 → i ≠ 11 → byte header i = byte p i)
      (one : byte header 8 = byte p 8 - 1) (checksum : Holds header) (dest : part header 16 4 = last)
      (options : Options (some w) false (destination p) (part p 20 (headerLength p - 20)) last (header.drop 20)) :
      HopLess w p last (header ++ body p)

/-- The header of a fragment of the IPv4 packet `p`, with `size` data octets after the first `gone`: `more` when
others follow. -/
structure Fragment (p : Octets) (gone size : Nat) (more : Bool) (header : Octets) : Prop where
  length : header.length = headerLength p
  same : ∀ i < 20, i ∉ [2, 3, 6, 7, 10, 11] → byte header i = byte p i
  total : pair header 2 = headerLength p + size
  /-- The reserved flag is not copied. -/
  place : pair header 6 = pair p 6 % 0x8000 + gone / 8 + if more ∧ pair p 6 / 0x2000 % 2 = 0 then 0x2000 else 0
  checksum : Holds header
  options : Options none (decide (0 < gone)) (destination p) (part p 20 (headerLength p - 20)) (destination p)
    (header.drop 20)

/-- `out` is what goes out next of the packet `p`, `gone` data octets of which went, on a link that takes `mtu`
octets: `left` is the count of the data octets gone after it, `none` when it was the last. -/
inductive Piece (p : Octets) (gone mtu : Nat) : Octets → Option Nat → Prop where
  | whole (first : gone = 0) (fits : p.length ≤ mtu) : Piece p gone mtu p none
  | last {header data : Octets} (four : IsV4 p) (later : 0 < gone) (piece : data = (body p).drop gone)
      (fits : headerLength p + data.length ≤ mtu) (written : Fragment p gone data.length false header) :
      Piece p gone mtu (header ++ data) none
  | cut {header data : Octets} (four : IsV4 p) (mayCut : pair p 6 / 0x4000 % 2 = 0)
      (big : mtu < headerLength p + (body p).length - gone) (piece : data <+: (body p).drop gone)
      (cuts : data ≠ [] ∧ data.length % 8 = 0 ∧ gone + data.length < (body p).length)
      (fits : headerLength p + data.length ≤ mtu) (written : Fragment p gone data.length true header) :
      Piece p gone mtu (header ++ data) (some (gone + data.length))

end RouterAccept
