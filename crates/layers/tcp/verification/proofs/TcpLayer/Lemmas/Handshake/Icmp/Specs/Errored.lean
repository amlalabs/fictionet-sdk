import CodecMeaning
import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Scoreboard
import DatagramsInterface.Effect.ErroredBytes
import DatagramsInterface.Effect.ErroredIpv6
import DatagramsInterface.Effect.ErroredMessage
import DatagramsInterface.Effect.ErroredOriginalHeader
import DatagramsInterface.Lemmas.Read
import TcpLayer.Effect.Tcp.Report
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 1 ICMP per-function `*_spec` lemmas, quoted-header bridge, and 2-event `HostReads`

Small, self-contained specs for `Tcp.report` and `icmp.Conn.icmp_error`:
* `errored_bytes_spec`, `errored_original_header_spec_full`, `errored_ipv6_spec`,
  `errored_message_spec`
* `quoted_ends_spec`, `icmp_quoted_pair_and_seq` (exact bridge to `icmpQuotedPair`
  and `IcmpError.quotedSeq`)
* `tcp_connection_spec` (exact spec of `Tcp.connection`)
* `path_mtu_spec`, `icmp_reading_spec`, `icmp_error_spec`, `seqInFlight_of_lift_seq`,
  `abort_syn_sent_spec`
* `upsertReport_icmp_spec` (coalescing `.icmp` report slot in `pendingReports`)
* `hostReads_append2_existing_conn` (2-event extension of a live incarnation in `HostReads`)
-/

/-! The parts, each its own module:

- `TcpLayerTopHandshakeIcmpSpecsErrored`: Usize casts and the octet and ErroredSharedASliceU8 specs of the quoted header
- `TcpLayerTopHandshakeIcmpSpecsQuoted`: quoted_ends_spec, the icmpQuotedPair and quotedSeq bridge and the quote's disposition
- `TcpLayerTopHandshakeIcmpSpecsPathMtu`: path_mtu_spec: the Path MTU window, the floor and the legacy plateau
- `TcpLayerTopHandshakeIcmpSpecsReading`: icmp_reading_spec, the Path MTU feedback and icmp_error_spec
- `TcpLayerTopHandshakeIcmpSpecsFlightAbort`: seqInFlight from lift_seq, the hard close and abort_syn_sent_spec
- `TcpLayerTopHandshakeIcmpSpecsUpsert`: the upsertReport coalescing spec for .icmp
- `TcpLayerTopHandshakeIcmpSpecsHostReads`: the two-event HostReads extension for a live incarnation
-/

/-! # TcpLayerTopHandshakeIcmpSpecs: Usize casts and the octet and ErroredSharedASliceU8 specs of the quoted header -/

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open Machines Machines.Calls

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

open TcpLayerTopInv TcpLayerTopAssembly

open TcpLayerTopHandshakeSpecs

open TcpLayerTopHandshakeRowSpecs


open TcpLayerTopHandshakeHostSpecs


open TcpLayerTopHandshakeHostLog


open TcpLayerTopHandshakeArriveDispatch


set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeIcmpSpecs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## `Usize` cast & `octet` / `ErroredSharedASliceU8` specs -/

private theorem cast_u32_usize_val (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have hx := x.hBounds
  rcases System.Platform.numBits_eq with h | h <;> (simp [UScalarTy.numBits, h] at hx ⊢; try omega)

theorem usize_max_eq : UScalar.max .Usize = Usize.max := by
  rw [Usize.max_def]; simp only [UScalar.max]
  rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, Usize.numBits, h]

private theorem usize_max_lt_pow : Usize.max < 2 ^ UScalarTy.Usize.numBits := by
  rw [Usize.max_def]; rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, Usize.numBits, h]

private theorem u32_val_le_usize_max (x : U32) : x.val ≤ Usize.max := by
  have hx := x.hBounds; rw [Usize.max_def]
  rcases System.Platform.numBits_eq with h | h <;> (simp [UScalarTy.numBits, Usize.numBits, h] at hx ⊢; try omega)

private theorem usize_sat_add_val (x y : Usize) :
    (core.num.Usize.saturating_add x y).val = min Usize.max (x.val + y.val) := by
  unfold core.num.Usize.saturating_add UScalar.saturating_add
  rw [usize_max_eq]
  have hlt : min Usize.max (x.val + y.val) < 2 ^ UScalarTy.Usize.numBits := by
    have := usize_max_lt_pow; omega
  change (BitVec.ofNat _ (min Usize.max (x.val + y.val))).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem u8_ofNat_toNat (x : U8) : (UInt8.ofNat x.val).toNat = x.val :=
  UInt8.toNat_ofNat_of_lt' (by show x.val < 256; scalar_tac)

theorem errored_bytes_spec (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ b, fictionet_interface_datagrams.ErroredSharedASliceU8.bytes e = ok b ∧
      b.val = (if e.start.val ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length then
        e.packet.val.slice e.start.val e.«end».val else []) ∧
      b.val.length = (tcpErroredOf e).messageLength ∧
      (2 ≤ b.val.length → e.start.val + 2 ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length) := by
  let b := DatagramsEffect.withinSlice e.packet (UScalar.cast .Usize e.start) (UScalar.cast .Usize e.«end»)
  have hbv : b.val = (if e.start.val ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length then
      e.packet.val.slice e.start.val e.«end».val else []) := by
    dsimp only [b]
    rw [DatagramsInterface.withinSlice_val, cast_u32_usize_val, cast_u32_usize_val]
  refine ⟨b, DatagramsEffect.errored_bytes_eq e, hbv, ?_, ?_⟩
  · rw [hbv]
    unfold tcpErroredOf
    by_cases hc : e.start.val ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length
    · rw [ite_eq_left hc, ite_eq_left (by simpa [Slice.length] using hc)]
      simp only [List.slice, List.length_take, List.length_drop]
      omega
    · rw [ite_eq_right hc, ite_eq_right (by simpa [Slice.length] using hc)]
      rfl
  · intro hlen
    by_cases hc : e.start.val ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length
    · rw [hbv, ite_eq_left hc] at hlen
      simp only [List.slice, List.length_take, List.length_drop] at hlen
      omega
    · rw [hbv, ite_eq_right hc] at hlen; simp at hlen

theorem errored_quoted_readback (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ q, fictionet_interface_datagrams.ErroredSharedASliceU8.quoted e = ok q ∧
      tcpOcts q.val = (tcpErroredOf e).quoted := by
  obtain ⟨q, hq, hqv⟩ := errored_quoted_spec e
  refine ⟨q, hq, ?_⟩
  unfold tcpErroredOf
  dsimp only
  rw [hqv, Slice.length]
  split <;> rfl

variable {M Bf Rn Rw Ow : Type}

/-- A quote that lacks the TCP sequence number is discarded before row lookup. -/
theorem report_discards_incomplete_tcp_quote
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (e : fictionet_interface_datagrams.Errored (Slice U8))
    (hshort : (tcpErroredOf e).quoted.length < 8) :
    Tcp.report mem s e = ok { s with too_big := none } ∧ icmpQuotedPair (tcpErroredOf e) = none := by
  constructor
  · obtain ⟨bs, hbs, -, -, -⟩ := errored_bytes_spec e
    obtain ⟨quoted, hquoted, hq⟩ := errored_quoted_readback e
    have hlen : Slice.len quoted < 8#usize := by
      change (Slice.len quoted).val < 8
      rw [Slice.len_val]
      simpa [← hq, tcpOcts, Slice.length] using hshort
    simp only [TcpEffect.Tcp.report_eq]
    by_cases hproto : e.protocol != 6#u8
    · simp only [hproto, ↓reduceIte]
    · by_cases hbytes : Slice.len bs < 2#usize <;>
        simp only [hproto, Bool.false_eq_true, ↓reduceIte, hbs, bind_ok, hbytes, hquoted, hlen]
  · unfold icmpQuotedPair
    rw [ite_eq_right (fun h => Nat.not_le_of_lt hshort h.2.1)]

theorem append_unmatched_tcp_error {l : List (CallsEv Msg)} {receiveBytes : Nat → Usize}
    {key : Std.Array U8 32#usize} (t : Nat) (e : IcmpError Msg)
    (before : UnmatchedIcmpOk (tcpNamedConfigOf receiveBytes deviceMtu) key 0 tcpEndpointConfig l (tcpCookieTags cookieKey))
    (unmatched : e.protocol = 6 → ∀ pair, icmpQuotedPair e = some pair →
      ∀ cs, HostReads (tcpNamedConfigOf receiveBytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
        pair ∉ (held cs (toHostLog l)).tcbs) :
    UnmatchedIcmpOk (tcpNamedConfigOf receiveBytes deviceMtu) key 0 tcpEndpointConfig
      (l ++ [.unmatchedIcmp t e]) (tcpCookieTags cookieKey) := by
  apply unmatchedIcmpOk_append_iff.mpr
  refine ⟨before, ?_⟩
  intro i t' e' member protocol pair quote cs reads
  have hi : i = 0 := by
    have bound := (List.getElem?_eq_some_iff.mp member).1
    simp at bound
    omega
  subst i
  obtain ⟨rfl, rfl⟩ := CallsEv.unmatchedIcmp.inj (Option.some.inj member)
  simpa using unmatched protocol pair quote cs (by simpa using reads)

theorem errored_ipv6_spec (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    fictionet_interface_datagrams.ErroredSharedASliceU8.ipv6 e = ok (tcpErroredOf e).ipv6 := by
  rw [DatagramsEffect.errored_ipv6_eq]
  unfold DatagramsEffect.erroredIsIpv6 tcpErroredOf
  cases e.control_endpoints <;> rfl

theorem errored_message_spec (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ msg, fictionet_interface_datagrams.ErroredSharedASliceU8.message e = ok msg ∧
      msg.kind.val = (tcpErroredOf e).type ∧ msg.code.val = (tcpErroredOf e).code :=
  ⟨DatagramsEffect.erroredMessageOf e, DatagramsEffect.errored_message_eq e, rfl, rfl⟩

/-- The four native ICMP data octets are the error's `rest`. -/
theorem errored_message_rest_spec
    (e : fictionet_interface_datagrams.Errored (Slice U8))
    (msg : fictionet_interface_datagrams.IcmpMessage)
    (run : fictionet_interface_datagrams.ErroredSharedASliceU8.message e = ok msg)
    (i : Nat) (index : i < 4) :
    (msg.rest.val.getD i 0#u8).val = byteAt (tcpErroredOf e).rest i := by
  rw [DatagramsEffect.errored_message_eq] at run
  obtain rfl := (TcpLayerScoreboard.ok_inj run).symm
  have hi : i < e.icmp.rest.val.length := by rw [e.icmp.rest.property]; exact index
  unfold byteAt tcpErroredOf
  simp only [DatagramsEffect.erroredMessageOf, tcpOcts, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, u8_ofNat_toNat]

end TcpLayerTopHandshakeIcmpSpecs
