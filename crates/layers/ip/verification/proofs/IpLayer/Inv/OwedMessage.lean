import IpLayer.Top.HostMessage
import IpLayer.Lemmas.Wire
import RfcFormIpHost.State
import FictionetLayerIp.Groups.icmp_Message

/-! # An ICMP message owed, and the frames it leaves in

The queue `icmp::Icmp` has one place for each message. A message that fits its
path is one frame. A longer one leaves in fragments, one frame each (RFC 791
section 3.2, RFC 8200 section 4.5), and keeps its place until the last of them
has left. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip
open Host.Whole (endsMessage)

set_option autoImplicit false

namespace IpLayerQueue

/-- The header of the fragment of the IPv4 datagram `b` with `length` octets of its data from `offset` on. -/
def fragmentHeader4 (b : List UInt8) (offset length checksum : Nat) : List UInt8 :=
  natBytes 1 69 ++ natBytes 1 (v4Tos b) ++ natBytes 2 (20 + length) ++ natBytes 2 (v4Identification b) ++
    natBytes 2 ((if 20 + offset + length < b.length then 8192 else 0) + offset / 8) ++
    natBytes 1 (v4Ttl b) ++ natBytes 1 (v4Protocol b) ++ natBytes 2 checksum ++
    natBytes 4 (v4Src b) ++ natBytes 4 (v4Dst b)

/-- That fragment, for a datagram whose header is 20 octets long. -/
def fragment4 (b : List UInt8) (offset length : Nat) : List UInt8 :=
  fragmentHeader4 b offset length (Wire.internetChecksum (toWire (fragmentHeader4 b offset length 0))) ++
    slice b (20 + offset) length

/-- The fragment of the IPv6 packet `b`, which has no extension header, with `length` octets of its data from
`offset` on. -/
def fragment6 (b : List UInt8) (identification offset length : Nat) : List UInt8 :=
  natBytes 4 (6 * 2 ^ 28) ++ natBytes 2 (8 + length) ++ natBytes 1 44 ++ natBytes 1 (v6HopLimit b) ++
    natBytes 16 (v6Src b) ++ natBytes 16 (v6Dst b) ++
    natBytes 1 (v6NextHeader b) ++ natBytes 1 0 ++
    natBytes 2 (offset / 8 * 8 + if 40 + offset + length < b.length then 1 else 0) ++
    natBytes 4 identification ++ slice b (40 + offset) length

/-- A message in a place of the queue: the message itself as a frame, and how it leaves. -/
structure OwedMessage extends StackBoundary.Frame where
  /-- The data octets of each fragment but the last, or zero when it goes whole. -/
  piece : Nat
  /-- The data octets that left in fragments. -/
  gone : Nat
  /-- The Identification of its fragments, if it is an IPv6 packet. -/
  identification : Nat

namespace OwedMessage

/-- The octets of its IP header. -/
def header (m : OwedMessage) : Nat := if m.nextHop.length = 4 then 20 else 40

/-- The octets of the longest datagram of its version: Total Length counts the header (RFC 791 section 3.1), Payload
Length does not (RFC 8200 section 3). -/
def longest (m : OwedMessage) : Nat := if m.nextHop.length = 4 then 65535 else 65575

/-- The data octets that have not left. -/
def left (m : OwedMessage) : Nat := m.bytes.length - m.header - m.gone

/-- The frame with its next fragment. -/
def fragment (m : OwedMessage) : StackBoundary.Frame :=
  { nextHop := m.nextHop
    bytes := if m.nextHop.length = 4 then fragment4 m.bytes m.gone (min m.left m.piece)
      else fragment6 m.bytes m.identification m.gone (min m.left m.piece)
    tos := 0 }

/-- The message once its next fragment left. -/
def rest (m : OwedMessage) : OwedMessage := { m with gone := m.gone + m.piece }

theorem rest_left (m : OwedMessage) : m.rest.left = m.left - m.piece := by
  show m.bytes.length - m.header - (m.gone + m.piece) = m.bytes.length - m.header - m.gone - m.piece
  omega

/-- The frames it still leaves in, in order. -/
def frames (m : OwedMessage) : List StackBoundary.Frame :=
  if m.piece = 0 then [m.toFrame]
  else m.fragment :: if m.left ≤ m.piece then [] else m.rest.frames
termination_by m.left
decreasing_by rw [rest_left]; omega

/-- The frame that goes next. -/
def first (m : OwedMessage) : StackBoundary.Frame := if m.piece = 0 then m.toFrame else m.fragment

/-- What is left of the message once that frame went: nothing, or the message with its next fragment gone. -/
def after (m : OwedMessage) : List OwedMessage := if m.piece = 0 ∨ m.left ≤ m.piece then [] else [m.rest]

/-- What holds of a message on its way out in fragments: there are at least two, one of them is left, all but the last carry
whole blocks of eight octets, and with the Fragment header no more than Payload Length can say, and its octets are a datagram
whose version is that of the next hop. Each IPv4 fragment but the last has at least the 48 data octets that every link carries
behind a header (RFC 791), and no ICMPv6 Destination Unreachable, type 1, leaves so: it is no longer than the least IPv6 MTU (RFC
4443 2.4 (c)). -/
structure Fragmented (m : OwedMessage) : Prop where
  piece8 : m.piece % 8 = 0
  small : 8 + m.piece ≤ 65535
  gone8 : m.gone % 8 = 0
  waiting : m.header + m.gone < m.bytes.length
  two : m.header + m.piece < m.bytes.length
  large : m.nextHop.length = 4 → 48 ≤ m.piece
  undelivered : m.nextHop.length = 16 → byteAt m.bytes 40 ≠ 1
  numbered : m.identification < 2 ^ 32
  most : m.bytes.length ≤ m.longest
  datagram : m.nextHop.length = 4 ∧ Host.WellFormed4 m.bytes ∧ Host.Clean4 m.bytes ∧ v4HeaderLen m.bytes = 20 ∨
    m.nextHop.length = 16 ∧ v6Version m.bytes = 6 ∧ v6TrafficClass m.bytes = 0

theorem longest_le (m : OwedMessage) : m.longest ≤ 65575 := by
  unfold longest
  split <;> omega

theorem Fragmented.most4 {m : OwedMessage} (cut : m.Fragmented) (four : m.nextHop.length = 4) : m.bytes.length ≤ 65535 := by
  simpa only [longest, four, ↓reduceIte] using cut.most

/-- What holds of every message in the queue. One that goes whole is no fragment and has not begun to leave. -/
structure Sound (m : OwedMessage) : Prop where
  way : if m.piece = 0 then endsMessage m.toFrame = true ∧ m.gone = 0 else m.Fragmented
  service : m.tos = 0
  own : IpLayerTop.HostMessage m.bytes

end OwedMessage

end IpLayerQueue
