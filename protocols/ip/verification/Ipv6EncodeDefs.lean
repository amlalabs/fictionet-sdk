import Ipv6Walk

/-! # What `ipv6::encode` writes, as the spec reads it

`ipv6::encode` takes the fixed header's fields, a list of extension headers
(`ip::Extension`, each with the Next Header it holds and a span of the
caller's octets for its options area or Routing data), and the octets after
the header chain. This file names, for a list of headers paired with the
octets of their spans:

* `headerOctets`, `chainOctets`: the octets the encoder writes for them;
* `Linked`: each header is the one the Next Header before it names
  (`ipv6::linked`);
* `Shaped`: the header has a layout (`ipv6::shape`);
* `entries`, `softs`: what `rfc/ip`'s `walkChain` records over those octets,
  the extension headers and the soft errors, when it walks through them.

These are reading aids for the proofs; the theorems about the encoder are
stated against `rfc/ip` alone. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

set_option autoImplicit false

namespace Ipv6EncodeDefs

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-- The octets of `l` a span picks (`Span::of` when it lies inside `l`). -/
def spanOf (s : fictionet_codec.parse.Span) (l : Bytes) : Bytes :=
  (l.take s.end.val).drop s.start.val

/-- The Next Header value that names a header (`ipv6::kind`). -/
def kindOf : ip.Extension → Nat
  | .HopByHop .. => 0
  | .DestinationOptions .. => 60
  | .Routing .. => 43
  | .Fragment .. => 44
  | .Authentication .. => 51

/-- The Next Header field a header holds (`ipv6::names`). -/
def namesOf : ip.Extension → Nat
  | .HopByHop nh _ => nh.val
  | .DestinationOptions nh _ => nh.val
  | .Routing nh _ _ _ => nh.val
  | .Fragment nh _ _ _ => nh.val
  | .Authentication nh _ _ _ => nh.val

/-- The span of the caller's octets a header carries; none for a Fragment
header. -/
def spanOfHeader : ip.Extension → fictionet_codec.parse.Span
  | .HopByHop _ s => s
  | .DestinationOptions _ s => s
  | .Routing _ _ _ s => s
  | .Fragment .. => ⟨0#usize, 0#usize⟩
  | .Authentication _ _ _ s => s

/-- The octets of fields a header starts with, before its data. -/
def fixedOf : ip.Extension → Nat
  | .HopByHop .. => 2
  | .DestinationOptions .. => 2
  | .Routing .. => 4
  | .Fragment .. => 8
  | .Authentication .. => 0

/-- A header with data `d` has a layout (`ipv6::shape` gives one): a length
that is a multiple of eight, at most 2048, a Fragment Offset of thirteen
bits, and no Authentication Header. -/
def Shaped (h : ip.Extension) (d : Bytes) : Prop :=
  match h with
  | .HopByHop .. | .DestinationOptions .. => (2 + d.length) % 8 = 0 ∧ 2 + d.length ≤ 2048
  | .Routing .. => (4 + d.length) % 8 = 0 ∧ 4 + d.length ≤ 2048
  | .Fragment _ o _ _ => o.val < 8192 ∧ d = []
  | .Authentication .. => False

/-- The octets `ipv6::encode` writes for the header `h` with data `d`. -/
def headerOctets (h : ip.Extension) (d : Bytes) : Bytes :=
  match h with
  | .HopByHop nh _ | .DestinationOptions nh _ =>
    [UInt8.ofNat nh.val, UInt8.ofNat ((2 + d.length) / 8 - 1)] ++ d
  | .Routing nh rt sl _ =>
    [UInt8.ofNat nh.val, UInt8.ofNat ((4 + d.length) / 8 - 1), UInt8.ofNat rt.val,
      UInt8.ofNat sl.val] ++ d
  | .Fragment nh o m i =>
    [UInt8.ofNat nh.val, 0] ++ natBytes 2 (8 * o.val + if m then 1 else 0) ++ natBytes 4 i.val
  | .Authentication .. => []

/-- The octets of a chain of headers, each with its data. -/
def chainOctets : List (ip.Extension × Bytes) → Bytes
  | [] => []
  | (h, d) :: rest => headerOctets h d ++ chainOctets rest

/-- Each header is the one the Next Header field before it names, the first
named by `nh` (`ipv6::linked`). -/
def Linked : Nat → List (ip.Extension × Bytes) → Prop
  | _, [] => True
  | nh, (h, _) :: rest => kindOf h = nh ∧ Linked (namesOf h) rest

/-- The Next Header field after a chain whose first header `nh` names. -/
def after : Nat → List (ip.Extension × Bytes) → Nat
  | nh, [] => nh
  | _, (h, _) :: rest => after (namesOf h) rest

/-- What `walkChain` records for the header `h` with data `d` at `pos`, for a
node `cfg`, in a packet whose Payload Length field is `base`. -/
def entryOf (cfg : Ipv6Config) (base pos : Nat) (h : ip.Extension) (d : Bytes) : Ipv6ExtEntry :=
  match h with
  | .HopByHop nh _ =>
    ⟨pos, .hopByHop (walkOptions cfg true pos base (pos + 2) d).options, nh.val⟩
  | .DestinationOptions nh _ =>
    ⟨pos, .destination (walkOptions cfg false pos base (pos + 2) d).options, nh.val⟩
  | .Routing nh rt sl _ => ⟨pos, .routing rt.val sl.val d, nh.val⟩
  | .Fragment nh o m i => ⟨pos, .fragment o.val m (BitVec.ofNat 32 i.val), nh.val⟩
  | .Authentication nh _ _ _ => ⟨pos, .routing 0 0 [], nh.val⟩

/-- What `walkChain` records for a chain from `pos`. -/
def entries (cfg : Ipv6Config) (base : Nat) : Nat → List (ip.Extension × Bytes) → List Ipv6ExtEntry
  | _, [] => []
  | pos, (h, d) :: rest =>
    entryOf cfg base pos h d :: entries cfg base (pos + (headerOctets h d).length) rest

/-- The soft errors `walkChain` records for the header `h` with data `d` at
`pos`, the last of the chain when `last`, `body` after the chain. -/
def softOf (cfg : Ipv6Config) (base pos : Nat) (h : ip.Extension) (d : Bytes) (last : Bool)
    (body : Bytes) : List Ipv6Error :=
  match h with
  | .HopByHop .. => (walkOptions cfg true pos base (pos + 2) d).soft
  | .DestinationOptions .. => (walkOptions cfg false pos base (pos + 2) d).soft
  | .Fragment nh o m _ =>
    if last = true ∧ o.val = 0 ∧ m = true ∧ chainComplete cfg nh.val body = false then
      [.firstFragmentIncomplete]
    else []
  | _ => []

/-- The soft errors `walkChain` records for a chain from `pos`. -/
def softs (cfg : Ipv6Config) (base : Nat) (body : Bytes) :
    Nat → List (ip.Extension × Bytes) → List Ipv6Error
  | _, [] => []
  | pos, (h, d) :: rest =>
    softOf cfg base pos h d rest.isEmpty body ++
      softs cfg base body (pos + (headerOctets h d).length) rest

/-- Each header of a list with the octets of `backing` its span picks. -/
def pairs (headers : List ip.Extension) (backing : Bytes) : List (ip.Extension × Bytes) :=
  headers.map fun h => (h, spanOf (spanOfHeader h) backing)

/-- The header `h` has a layout over the caller's octets `backing`: its span
lies inside them, and it is `Shaped` with the octets the span picks. -/
def HeaderFits (h : ip.Extension) (backing : Bytes) : Prop :=
  (spanOfHeader h).start.val ≤ (spanOfHeader h).end.val ∧
  (spanOfHeader h).end.val ≤ backing.length ∧
  Shaped h (spanOf (spanOfHeader h) backing)

/-- The translated recognition `inst` is the node `cfg`'s (`rfc/ip`'s
`Ipv6Config`): the same option types and upper-layer protocols, and its
header lengths capped at 2^64 - 1 (a length that large never fits a
packet, whose payload is at most 2^32 - 1 octets). Every `cfg` has such an
`inst`. -/
def Represents {R : Type} (inst : ipv6.Recognizes R) (cfg : Ipv6Config) : Prop :=
  (∀ t : U8, inst.option t = ok (cfg.recognizesOption t.val)) ∧
  (∀ n : U8, inst.upper n = ok (cfg.recognizesUpper n.val)) ∧
  (∀ n : U8, ∃ v : U64, inst.upper_length n = ok v ∧ v.val = min (cfg.upperHeaderLen n.val) (2 ^ 64 - 1))

/-- The options of an options header may be sent, in a packet whose payload
is `payload` octets, after headers whose options `seen` holds (what
`ipv6::option_valid` asks beyond the walk's stops and soft errors): one
Router Alert (RFC 2711 2.1), one Jumbo Payload option carrying the payload's
length (RFC 2675 2), and no option of type 5 outside Hop-by-Hop Options,
where the walk reads Router Alert (RFC 2711 2.1). -/
def OptsSendable (payload : Nat) : ipv6.Seen → List Ipv6Option → Prop
  | _, [] => True
  | s, .routerAlert v :: rest =>
    s.alert = false ∧ OptsSendable payload { s with alert := true, rsvp := decide (v.toNat = 1) } rest
  | s, .jumboPayload l :: rest =>
    s.jumbo = false ∧ l.toNat = payload ∧ OptsSendable payload { s with jumbo := true } rest
  | s, .other t _ :: rest => t ≠ 5 ∧ OptsSendable payload s rest
  | s, _ :: rest => OptsSendable payload s rest

/-- What `seen` becomes after an options area with these options. -/
def seenAfter : ipv6.Seen → List Ipv6Option → ipv6.Seen
  | s, [] => s
  | s, .routerAlert v :: rest => seenAfter { s with alert := true, rsvp := decide (v.toNat = 1) } rest
  | s, .jumboPayload _ :: rest => seenAfter { s with jumbo := true } rest
  | s, _ :: rest => seenAfter s rest

end Ipv6EncodeDefs
