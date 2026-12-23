import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Quoted
import TcpLayer.Effect.Tcp.TransportNetwork

/-! # Phase 1 (`Handshake`): Complete `ArriveObl` for ICMP errors (`.Upward (.Error p e)`)

Proves the matched branches of `Tcp.report` and `icmp.Conn.icmp_error` for
`ArriveObl mem laws config key s l h now (.Upward (.Error p e))`:
* Matched row that keeps the error without a report: Source Quench, a quoted
  sequence outside SND.UNA..SND.NXT, or an in-flight hard or soft error with
  `settings.reports = .Off` (`arrive_icmp_matched_quiet`), via the selected
  record's own `[.host (.conn nm ⟨some inc.pair, none, .entry (.icmp t ie)⟩)]`,
* Matched row with `settings.reports = .On` (soft or non-opening hard, in-flight) via
  `[.host (.conn nm ⟨some inc.pair, none, .entry (.icmp t ie)⟩), .queueReport nm t r]`
  (`arrive_icmp_report_on`),
* Matched `TooBig` lowering `congestion.mss` on an established row while the RFC
  path limit stays (`arrive_icmp_path_mtu_cong`, given the matched record's RFC
  path feedback and SMSS cap as `hpath`), via
  `[.host (.conn nm .icmp), .host (.conn nm .congestion)]`.
Unmatched errors are `arrive_icmp_unmatched_with`; the opening close and the dispatcher
are in `TcpLayerTopHandshakeArriveIcmpEnd`.
-/

/-! The parts, each its own module:

- `TcpLayerTopHandshakeArriveIcmpQuoted`: Tcp.report's quoted four-tuple and sequence number as icmpQuotedPair and quotedSeq
- `TcpLayerTopHandshakeArriveIcmpHelpers`: entry times, caSum, IncReopens and HostCalls helpers for two appended entries
- `TcpLayerTopHandshakeArriveIcmpObservers`: trace observers after a lone matched .icmp entry
- `TcpLayerTopHandshakeArriveIcmpQuietTrace`: EndpointTraceUntimed and no pending obligations after a quiet ICMP entry
- `TcpLayerTopHandshakeArriveIcmpHostReads`: the host's readings after an ICMP entry on an existing connection
- `TcpLayerTopHandshakeArriveIcmpNote`: the row records over a matched ICMP note
- `TcpLayerTopHandshakeArriveIcmpMatchedQuiet`: case 1/3: a matched ICMP error the row keeps without a report
- `TcpLayerTopHandshakeArriveIcmpReportOn`: case 4: a matched ICMP error with reports on
- `TcpLayerTopHandshakeArriveIcmpPathMtu`: case 2b: a matched TooBig lowering congestion.mss on an established row
-/

/-! # TcpLayerTopHandshakeArriveIcmp: Tcp.report's quoted four-tuple and sequence number as icmpQuotedPair and quotedSeq -/

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open Machines Machines.Calls

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

open TcpLayerTopInv TcpLayerTopAssembly

open TcpLayerTopHandshakeSpecs

open TcpLayerTopHandshakeRowSpecs

open TcpLayerTopHandshakeConnSpecs

open TcpLayerTopHandshakeHostSpecs


open TcpLayerTopHandshakeHostLog


open TcpLayerTopHandshakeArriveDispatch




open TcpLayerTopHandshakeIcmpSpecs


set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeArriveIcmp

open TcpLayerScoreboard (ok_inj)

/-! ## Bridge: `Tcp.report` quoted 4-tuple & sequence number -> `icmpQuotedPair` / `quotedSeq` -/

theorem icmp_quoted_pair_and_seq
    (e : fictionet_interface_datagrams.Errored (Slice U8))
    (quoted : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (v6 : Bool)
    (i7 i13 : U16) (quoted_seq : U32)
    (hcontrol : 2 ≤ (tcpErroredOf e).messageLength)
    (h8 : 8 ≤ quoted.val.length)
    (hq_eq : quoted.val = if e.upper.val ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length then
        e.packet.val.slice e.upper.val e.«end».val else [])
    (hnet : net = TcpEffect.endpointsNetwork e.quoted_endpoints)
    (hv6_eq : v6 = (tcpErroredOf e).ipv6)
    (hv6_net : v6 = quotedNetworkIpv6 net)
    (hwell : v6 = false → ipv4HeaderLengthOk e.quoted_header_len.val = true)
    (hi7 : i7.val = (quoted.val[0]'(by omega)).val * 256 + (quoted.val[1]'(by omega)).val)
    (hi13 : i13.val = (quoted.val[2]'(by omega)).val * 256 + (quoted.val[3]'(by omega)).val)
    (hqseq : quoted_seq.val =
      ((quoted.val[4]'(by omega)).val * 256 + (quoted.val[5]'(by omega)).val) * 65536 +
      ((quoted.val[6]'(by omega)).val * 256 + (quoted.val[7]'(by omega)).val)) :
    icmpQuotedPair (tcpErroredOf e) = some (endsToPair { network := net, local_port := i7, remote_port := i13 }) ∧
    (tcpErroredOf e).quotedSeq = some (UInt32.ofNat quoted_seq.val) := by
  have hcond_q : e.upper.val ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length := by
    by_contra hnc
    rw [ite_eq_right hnc] at hq_eq
    rw [hq_eq] at h8; simp at h8
  have hq_tcp : (tcpErroredOf e).quoted = tcpOcts quoted.val := by
    unfold tcpErroredOf; dsimp only
    rw [ite_eq_left ⟨hcond_q.1, by simpa [Slice.length] using hcond_q.2⟩, hq_eq, ite_eq_left hcond_q]
  have hq_len : (tcpErroredOf e).quoted.length = quoted.val.length := by
    rw [hq_tcp]; simp [tcpOcts]
  have hbe16_0 : be16At (tcpErroredOf e).quoted 0 = i7.val := by
    unfold be16At; rw [hq_tcp, byteAt_tcpOcts (by omega), byteAt_tcpOcts (by omega)]
    simp only [Nat.zero_add]; omega
  have hbe16_2 : be16At (tcpErroredOf e).quoted 2 = i13.val := by
    unfold be16At; rw [hq_tcp, byteAt_tcpOcts (by omega), byteAt_tcpOcts (by omega)]
    change (quoted.val[2]'(by omega)).val * 256 + (quoted.val[3]'(by omega)).val = i13.val; omega
  have hbe32_4 : be32At (tcpErroredOf e).quoted 4 = quoted_seq.val := by
    unfold be32At be16At
    rw [hq_tcp, byteAt_tcpOcts (by omega), byteAt_tcpOcts (by omega),
        byteAt_tcpOcts (by omega), byteAt_tcpOcts (by omega)]
    change ((quoted.val[4]'(by omega)).val * 256 + (quoted.val[5]'(by omega)).val) * 65536 +
      ((quoted.val[6]'(by omega)).val * 256 + (quoted.val[7]'(by omega)).val) = quoted_seq.val
    omega
  have hsrc : (tcpErroredOf e).quotedSource = tcpDgSource e.quoted_endpoints := rfl
  have hdst : (tcpErroredOf e).quotedDestination = tcpDgDestination e.quoted_endpoints := rfl
  have hhl : (tcpErroredOf e).quotedHeaderLength = e.quoted_header_len.val := rfl
  constructor
  · unfold icmpQuotedPair
    rw [hbe16_0, hbe16_2, hsrc, hdst, hhl, ← hv6_eq]
    subst hnet
    cases hq : e.quoted_endpoints with
    | V4 s d =>
      have hv : v6 = false := by rw [hv6_net, hq]; rfl
      rw [ite_eq_left ⟨hcontrol, by omega, by rw [hv]; rfl, by rw [hv]; rfl,
        Or.inr (hwell hv)⟩]
      simp [endsToPair, TcpEffect.endpointsNetwork, tcpDgSource, tcpDgDestination]
    | V6 s d =>
      have hv : v6 = true := by rw [hv6_net, hq]; rfl
      rw [ite_eq_left ⟨hcontrol, by omega, by rw [hv]; rfl, by rw [hv]; rfl, Or.inl hv⟩]
      simp [endsToPair, TcpEffect.endpointsNetwork, tcpDgSource, tcpDgDestination]
  · unfold IcmpError.quotedSeq
    rw [ite_eq_left (by omega : 8 ≤ (tcpErroredOf e).quoted.length), hbe32_4]

/-- A quote whose family is not the error's, or whose IPv4 header length is
not IHL x 4 for an IHL of 5 to 15, names no connection. -/
theorem icmp_quoted_pair_none
    (e : fictionet_interface_datagrams.Errored (Slice U8)) (v6 : Bool)
    (hv6_eq : v6 = (tcpErroredOf e).ipv6)
    (bad : v6 ≠ quotedNetworkIpv6 (TcpEffect.endpointsNetwork e.quoted_endpoints) ∨
      (v6 = false ∧ ipv4HeaderLengthOk e.quoted_header_len.val = false)) :
    icmpQuotedPair (tcpErroredOf e) = none := by
  have hsrc : (tcpErroredOf e).quotedSource = tcpDgSource e.quoted_endpoints := rfl
  have hhl : (tcpErroredOf e).quotedHeaderLength = e.quoted_header_len.val := rfl
  unfold icmpQuotedPair
  rw [hsrc, hhl, ← hv6_eq]
  refine ite_eq_right (fun ⟨_, _, fam, _, well⟩ => ?_)
  rcases bad with bad | ⟨hv, ill⟩
  · apply bad
    rw [fam]
    cases e.quoted_endpoints <;> rfl
  · rcases well with h | h
    · rw [hv] at h; cases h
    · rw [ill] at h; cases h

/-- The malformed-quote check of `Tcp.report`: an IPv4 error whose quoted
header length is not IHL x 4 for an IHL of 5 to 15. -/
theorem malformed_header_iff (v6 : Bool) (x : U16) :
    ((¬ v6) && (((x &&& 3#u16) != 0#u16 || x < 20#u16) || x > 60#u16)) = true ↔
      (v6 = false ∧ ipv4HeaderLengthOk x.val = false) := by
  have hmask : (x &&& 3#u16).val = x.val % 4 := by
    rw [UScalar.val_and]
    change (x.val &&& (2 ^ 2 - 1)) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  have hA : (x &&& 3#u16) = 0#u16 ↔ x.val % 4 = 0 :=
    ⟨fun h => by rw [← hmask, h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [hmask, h]; rfl)⟩
  have hB : x < 20#u16 ↔ x.val < 20 := by constructor <;> intro h <;> scalar_tac
  have hC : x > 60#u16 ↔ 60 < x.val := by constructor <;> intro h <;> scalar_tac
  cases v6 <;>
    by_cases h1 : x.val % 4 = 0 <;> by_cases h2 : x.val < 20 <;> by_cases h3 : 60 < x.val <;>
    simp_all [ipv4HeaderLengthOk]

end TcpLayerTopHandshakeArriveIcmp
