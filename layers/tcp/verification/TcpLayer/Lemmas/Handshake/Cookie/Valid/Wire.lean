import TcpLayer.Lemmas.Handshake.Cookie.Compose.Choice

/-!
# The octets of the rebuilt <SYN> and <SYN,ACK>

RFC 4987 §3.6: the record of a LISTEN row that a cookie <ACK> confirms logs
the <SYN> and the <SYN,ACK> the cookie stood for, rebuilt from the <ACK>
(`Cookie.rebuiltSyn`, `Cookie.rebuiltSynAck`) with only an MSS option and no
text. Their octets (`synRx`, `synAckTx`) are the segments framed over the
pair's IP layer (`WireRoundTrip.encode`), so:

* `received_synRx`: the rebuilt <SYN>'s octets are received as it
  (RFC 9293 §3.1: they decode to it and carry its checksum);
* `encodes_synAckTx`: the rebuilt <SYN,ACK>'s octets are a correct encoding
  of it (MUST-2);
* `synAckTx_length`: 24 octets (a 20-octet header and a 4-octet MSS option);
* `sendMss_synRx`: the <SYN> carries the cookie's MSS (MUST-15);
* `ports_synRx`, `ports_synAckTx`: the rebuilt pair is on the <ACK>'s ports.
-/

open Aeneas Aeneas.Std
open TcpProtoSpec
open TcpLayerCookieCompose

set_option autoImplicit false

namespace TcpLayerCookieValid

/-- An MSS option has an encoding, in a 4-octet option area. -/
theorem optionsEncodable_mss (m : UInt16) : WireRoundTrip.OptionsEncodable [.mss m] := by
  refine ⟨fun o ho => ?_, ?_⟩
  · rw [List.mem_singleton] at ho
    subst ho
    trivial
  · simp [WireRoundTrip.optionAreaOf, WireRoundTrip.optionBytes, WireRoundTrip.encodeOption]

theorem optionAreaOf_mss_length (m : UInt16) : (WireRoundTrip.optionAreaOf [.mss m]).length = 4 := by
  simp [WireRoundTrip.optionAreaOf, WireRoundTrip.optionBytes, WireRoundTrip.encodeOption]

/-- A segment with only an MSS option and no text is 24 octets on the wire. -/
theorem encode_mss_length (net : Network) (seg : Segment) (m : UInt16)
    (hopt : seg.options = [.mss m]) (hdata : seg.data = []) :
    (WireRoundTrip.encode net seg).length = 24 := by
  rw [WireRoundTrip.encode_length, hopt, optionAreaOf_mss_length, hdata]
  rfl

theorem maxSegmentLen_ge (net : Network) : 24 ≤ maxSegmentLen net := by
  cases net <;> simp [maxSegmentLen]

/-- A segment with only an MSS option and no text: its octets are a correct
encoding of it as sent. -/
theorem encodes_mss (net : Network) (seg : Segment) (m : UInt16)
    (hopt : seg.options = [.mss m]) (hdata : seg.data = []) :
    Encodes net (WireRoundTrip.sent net seg) (WireRoundTrip.encode net seg) := by
  apply WireRoundTrip.encode_encodes
  · rw [hopt]; exact optionsEncodable_mss m
  · rw [hopt, optionAreaOf_mss_length, hdata]
    exact maxSegmentLen_ge net

/-- **The rebuilt <SYN>'s octets are received as it.** -/
theorem received_synRx (t : Nat) (net : Network) (si : SegmentIn) (x : Segment) (isn : UInt32) (peerMss : Nat) :
    Received net (synRx t net si x isn peerMss).bytes (.accept (synRx t net si x isn peerMss).seg) :=
  (Wire.received_accept_iff_decode net _ _ _
    (encodes_mss net (synPre x isn peerMss) _ rfl rfl).1).2 rfl

/-- **The rebuilt <SYN,ACK>'s octets are a correct encoding of it.** -/
theorem encodes_synAckTx (t : Nat) (net : Network) (x : Segment) (isn : UInt32) (localMss : Nat) :
    Encodes net (synAckTx t net x isn localMss).seg (synAckTx t net x isn localMss).bytes :=
  encodes_mss net (synAckPre x isn localMss) _ rfl rfl

theorem synAckTx_length (t : Nat) (net : Network) (x : Segment) (isn : UInt32) (localMss : Nat) :
    (synAckTx t net x isn localMss).bytes.length = 24 :=
  encode_mss_length net (synAckPre x isn localMss) _ rfl rfl

/-- The rebuilt <SYN> carries the cookie's MSS, which sets SendMSS at least
`minSendMss` (RFC 9293 §3.7.1, MUST-15; `flooredMss`). -/
theorem sendMss_synRx (v : IpVersion) (t : Nat) (net : Network) (si : SegmentIn) (x : Segment) (isn : UInt32)
    (peerMss : Nat) (hlt : peerMss < 65536) :
    SendMss v (synRx t net si x isn peerMss).seg (flooredMss peerMss) := by
  refine ⟨rfl, ?_⟩
  show flooredMss peerMss ∈ [(UInt16.ofNat peerMss).toNat].map flooredMss
  rw [UInt16.toNat_ofNat_of_lt' hlt]
  exact List.mem_singleton_self _

/-- The rebuilt <SYN> is no SYN a host discards (RFC 9293 §3.9.2.3, MUST-57 and
MUST-63): it arrives as the <ACK> did, and IP's record of the <ACK> says it
was not addressed to a broadcast or multicast address and its source is
valid and specified. -/
theorem discardsSyn_synRx (t : Nat) (net : Network) (si : SegmentIn) (x : Segment) (isn : UInt32) (peerMss : Nat)
    (hb : si.facts.broadcastDestination = false) (hv : si.facts.sourceValid = true)
    (hu : si.facts.sourceUnspecified = false) :
    discardsSyn (synRx t net si x isn peerMss).arrival = false := by
  simp [discardsSyn, synRx, ackArrival, hb, hv, hu]

theorem ports_synRx (t : Nat) (net : Network) (si : SegmentIn) (x : Segment) (isn : UInt32) (peerMss : Nat) :
    (synRx t net si x isn peerMss).seg.header.dstPort = x.header.dstPort ∧
      (synRx t net si x isn peerMss).seg.header.srcPort = x.header.srcPort := ⟨rfl, rfl⟩

theorem ports_synAckTx (t : Nat) (net : Network) (x : Segment) (isn : UInt32) (localMss : Nat) :
    (synAckTx t net x isn localMss).seg.header.srcPort = x.header.dstPort ∧
      (synAckTx t net x isn localMss).seg.header.dstPort = x.header.srcPort := ⟨rfl, rfl⟩

/-- The rebuilt <SYN,ACK> acknowledges the rebuilt <SYN>: SEG.ACK = SEG.SEQ+1 of it. -/
theorem synAckTx_ack (t : Nat) (net : Network) (si : SegmentIn) (x : Segment) (isn : UInt32) (peerMss localMss : Nat) :
    (synAckTx t net x isn localMss).seg.header.ack = (synRx t net si x isn peerMss).seg.header.seq + 1 := rfl

theorem synAckTx_mssValues (t : Nat) (net : Network) (x : Segment) (isn : UInt32) (localMss : Nat) :
    (synAckTx t net x isn localMss).seg.mssValues = [(UInt16.ofNat localMss).toNat] := rfl

end TcpLayerCookieValid
