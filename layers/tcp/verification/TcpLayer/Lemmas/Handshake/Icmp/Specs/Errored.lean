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

set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeIcmpSpecs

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

theorem octet_spec (p : Slice U8) (at_ : Usize) :
    fictionet_interface_datagrams.octet p at_ = ok (p.val.getD at_.val 0#u8) := by
  unfold fictionet_interface_datagrams.octet
  by_cases hlt : at_ < Slice.len p
  · simp only [hlt, ↓reduceIte]
    have hlt_v : at_.val < p.val.length := by
      have : at_.val < (Slice.len p).val := hlt
      rwa [Slice.len_val, Slice.length] at this
    obtain ⟨v, hv, hveq⟩ := ok_of_spec (Slice.index_usize_spec p at_ (by simpa [Slice.length] using hlt_v))
    rw [hv, hveq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_v]
    rfl
  · simp only [hlt, ↓reduceIte]
    have hge : p.val.length ≤ at_.val := by
      have : ¬ at_.val < (Slice.len p).val := hlt
      rw [Slice.len_val, Slice.length] at this; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    rfl

theorem errored_bytes_spec (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ b, fictionet_interface_datagrams.ErroredSharedASliceU8.bytes e = ok b ∧
      b.val = (if e.start.val ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length then
        e.packet.val.slice e.start.val e.«end».val else []) ∧
      tcpOcts b.val = (tcpErroredOf e).control.bytes ∧
      (2 ≤ b.val.length → e.start.val + 2 ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length) := by
  unfold fictionet_interface_datagrams.ErroredSharedASliceU8.bytes
  simp only [lift, bind_ok]
  obtain ⟨b, hb, hbv⟩ := within_spec e.packet (UScalar.cast .Usize e.start) (UScalar.cast .Usize e.«end»)
  rw [cast_u32_usize_val, cast_u32_usize_val] at hbv
  refine ⟨b, hb, hbv, ?_, ?_⟩
  · unfold tcpErroredOf; dsimp only; rw [hbv]
    by_cases hc : e.start.val ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length <;> simp [hc, tcpOcts, Slice.length]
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
    Tcp.report mem s e = ok s ∧ icmpQuotedPair (tcpErroredOf e) = none := by
  constructor
  · obtain ⟨bs, hbs, -, -, -⟩ := errored_bytes_spec e
    obtain ⟨quoted, hquoted, hq⟩ := errored_quoted_readback e
    have hlen : Slice.len quoted < 8#usize := by
      change (Slice.len quoted).val < 8
      rw [Slice.len_val]
      simpa [← hq, tcpOcts, Slice.length] using hshort
    unfold Tcp.report
    by_cases hproto : e.protocol != 6#u8
    · simp only [hproto, ↓reduceIte]
    · by_cases hbytes : Slice.len bs < 2#usize <;>
        simp only [hproto, Bool.false_eq_true, ↓reduceIte, hbs, bind_ok, hbytes, hquoted, hlen]
  · unfold icmpQuotedPair
    rw [ite_eq_right (fun h => Nat.not_le_of_lt hshort h.2.1)]

theorem icmp_quote_pair_of_short_original {M : Type} (e : IcmpError M)
    (hshort : e.originalHeader.length <
      if byteAt e.originalHeader 0 / 16 = 6 then 40 else 20) :
    icmpQuotedPair e = none := by
  unfold icmpQuotedPair
  split
  · rename_i hvalid
    by_cases hfamily : byteAt e.originalHeader 0 / 16 = 6
    · rw [ite_eq_left hfamily] at hshort
      have hv6 : e.ipv6 = true := hvalid.2.2.trans (decide_eq_true hfamily)
      simp [hv6, Nat.not_le_of_lt hshort]
    · rw [ite_eq_right hfamily] at hshort
      have hv4 : e.ipv6 = false := hvalid.2.2.trans (decide_eq_false hfamily)
      simp [hv4, Nat.not_le_of_lt hshort]
  · rfl

theorem append_unmatched_tcp_error {l : List (CallsEv Msg)} {receiveBytes : Usize}
    {key : Std.Array U8 32#usize} (t : Nat) (e : IcmpError Msg)
    (before : UnmatchedIcmpOk (tcpLocalConfigOf receiveBytes) key 0 tcpEndpointConfig l)
    (unmatched : e.protocol = 6 → ∀ pair, icmpQuotedPair e = some pair →
      ∀ cs, HostReads (tcpLocalConfigOf receiveBytes) key 0 tcpEndpointConfig (toHostLog l) cs →
        pair ∉ (held cs (toHostLog l)).tcbs) :
    UnmatchedIcmpOk (tcpLocalConfigOf receiveBytes) key 0 tcpEndpointConfig
      (l ++ [.unmatchedIcmp t e]) := by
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

theorem errored_original_header_spec_full (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ orig, fictionet_interface_datagrams.ErroredSharedASliceU8.original_header e = ok orig ∧
      tcpOcts orig.val = (tcpErroredOf e).originalHeader ∧
      (20 ≤ orig.val.length →
        e.start.val + 8 ≤ e.upper.val ∧ e.upper.val ≤ e.packet.val.length ∧
        orig.val = e.packet.val.slice (e.start.val + 8) e.upper.val ∧
        tcpOcts orig.val = (tcpErroredOf e).originalHeader) := by
  unfold fictionet_interface_datagrams.ErroredSharedASliceU8.original_header
  simp only [lift, bind_ok]
  let i1 := core.num.Usize.saturating_add (UScalar.cast .Usize e.start) 8#usize
  obtain ⟨orig, horig, hv⟩ := within_spec e.packet i1 (UScalar.cast .Usize e.upper)
  have hi1_val : i1.val = min Usize.max (e.start.val + 8) := by
    dsimp only [i1]
    rw [usize_sat_add_val, cast_u32_usize_val]; rfl
  have hup_val := cast_u32_usize_val e.upper
  rw [hup_val] at hv
  have hup_le_max : e.upper.val ≤ Usize.max := u32_val_le_usize_max e.upper
  have hread : tcpOcts orig.val = (tcpErroredOf e).originalHeader := by
    unfold tcpErroredOf
    dsimp only
    rw [hv, hi1_val, Slice.length]
    by_cases hfit : e.start.val + 8 ≤ Usize.max
    · rw [Nat.min_eq_right hfit]
      split <;> rfl
    · rw [Nat.min_eq_left (by omega)]
      rw [ite_eq_right (by omega :
        ¬ (e.start.val + 8 ≤ e.upper.val ∧ e.upper.val ≤ e.packet.val.length))]
      split
      · rename_i hbound
        have heq : e.upper.val = Usize.max := by omega
        simp [heq, List.slice, tcpOcts]
      · rfl
  refine ⟨orig, horig, hread, fun h20 => ?_⟩
  by_cases hc : i1.val ≤ e.upper.val ∧ e.upper.val ≤ e.packet.val.length
  · rw [ite_eq_left hc] at hv
    have hlen : (e.packet.val.slice i1.val e.upper.val).length = e.upper.val - i1.val := by
      simp only [List.slice, List.length_take, List.length_drop]; omega
    rw [hv, hlen] at h20
    have hno_sat : e.start.val + 8 ≤ Usize.max := by omega
    have hi1_eq : i1.val = e.start.val + 8 := by rw [hi1_val]; omega
    rw [hi1_eq] at hv hc
    exact ⟨hc.1, hc.2, hv, hread⟩
  · rw [ite_eq_right hc] at hv; rw [hv] at h20; simp at h20

theorem errored_ipv6_spec (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    fictionet_interface_datagrams.ErroredSharedASliceU8.ipv6 e = ok (tcpErroredOf e).ipv6 := by
  unfold fictionet_interface_datagrams.ErroredSharedASliceU8.ipv6
    fictionet_interface_datagrams.ErroredSharedASliceU8.header_at
  unfold IcmpError.ipv6 tcpErroredOf
  dsimp only
  have hdiv : ∀ b : U8, ∃ q : U8, (b >>> 4#i32) = ok q ∧ q.val = b.val / 16 := fun b => by
    obtain ⟨q, hq, hqv, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec b 4#i32 (by decide) (by decide))
    refine ⟨q, hq, ?_⟩
    have : q.val = b.val >>> 4 := by simpa using hqv
    rw [this, Nat.shiftRight_eq_div_pow]
  by_cases h0 : e.start = 0#u32
  · simp only [h0, ↓reduceIte, bind_ok, octet_spec]
    have h8 : (8#usize).val = 8 := rfl
    rw [h8]
    obtain ⟨q, hq, hqv⟩ := hdiv (e.packet.val.getD 8 0#u8)
    rw [hq, bind_ok]
    simp only [ok.injEq, decide_eq_decide]
    constructor
    · intro heq; rw [← hqv, heq]; rfl
    · intro heq; apply UScalar.eq_of_val_eq; rw [hqv, heq]; rfl
  · simp only [h0, ↓reduceIte, bind_ok, octet_spec]
    have h0v : (0#usize).val = 0 := rfl
    rw [h0v]
    obtain ⟨q, hq, hqv⟩ := hdiv (e.packet.val.getD 0 0#u8)
    rw [hq, bind_ok]
    simp only [ok.injEq, decide_eq_decide]
    constructor
    · intro heq; rw [← hqv, heq]; rfl
    · intro heq; apply UScalar.eq_of_val_eq; rw [hqv, heq]; rfl

theorem errored_message_spec (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    ∃ msg, fictionet_interface_datagrams.ErroredSharedASliceU8.message e = ok msg ∧
      (e.start.val + 2 ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length →
        msg.kind.val = (tcpErroredOf e).type ∧ msg.code.val = (tcpErroredOf e).code) := by
  unfold fictionet_interface_datagrams.ErroredSharedASliceU8.message
  simp only [lift, bind_ok, octet_spec]
  refine ⟨_, rfl, fun ⟨h2, hle⟩ => ?_⟩
  have hcs := cast_u32_usize_val e.start
  have hmax : e.«end».val ≤ Usize.max := u32_val_le_usize_max e.«end»
  have hsat1 : (core.num.Usize.saturating_add (UScalar.cast .Usize e.start) 1#usize).val = e.start.val + 1 := by
    rw [usize_sat_add_val, cast_u32_usize_val]
    have h1 : (1#usize).val = 1 := rfl
    rw [h1]; omega
  have hget : ∀ k, k < 2 →
      ((tcpErroredOf e).control.bytes.getD k 0).toNat = (e.packet.val.getD (e.start.val + k) 0#u8).val := by
    intro k hk
    unfold tcpErroredOf; dsimp only
    have hcond : e.start.val ≤ e.«end».val ∧ e.«end».val ≤ e.packet.length := ⟨by omega, by simpa [Slice.length] using hle⟩
    rw [ite_eq_left hcond]
    have hsl_len : (e.packet.val.slice e.start.val e.«end».val).length = e.«end».val - e.start.val := by
      simp only [List.slice, List.length_take, List.length_drop]; omega
    have hk_sl : k < (e.packet.val.slice e.start.val e.«end».val).length := by omega
    have hk_p : e.start.val + k < e.packet.val.length := by omega
    simp only [tcpOcts, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk_sl,
      List.getElem?_eq_getElem hk_p, Option.map_some, Option.getD_some]
    simp only [List.slice, List.getElem_take, List.getElem_drop, UInt8.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  refine ⟨?_, ?_⟩
  · unfold IcmpError.type
    rw [hget 0 (by omega), hcs, Nat.add_zero]
  · unfold IcmpError.code
    rw [hget 1 (by omega), hsat1]

/-- The four native ICMP data octets agree with the RFC control-message bytes. -/
theorem errored_message_rest_spec
    (e : fictionet_interface_datagrams.Errored (Slice U8))
    (msg : fictionet_interface_datagrams.IcmpMessage)
    (run : fictionet_interface_datagrams.ErroredSharedASliceU8.message e = ok msg)
    (bounds : e.start.val + 8 ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length)
    (i : Nat) (index : i < 4) :
    (msg.rest.val.getD i 0#u8).val = byteAt (tcpErroredOf e).control.bytes (4 + i) := by
  unfold fictionet_interface_datagrams.ErroredSharedASliceU8.message at run
  simp only [lift, bind_ok, octet_spec] at run
  obtain rfl := (TcpLayerScoreboard.ok_inj run).symm
  obtain ⟨hlen, hend⟩ := bounds
  have endianByte (j : Usize) (inHeader : j.val < 8) :
      (e.packet.val.getD
        (core.num.Usize.saturating_add (UScalar.cast .Usize e.start) j).val 0#u8).val =
      byteAt (tcpErroredOf e).control.bytes j.val := by
    have indexRead : (core.num.Usize.saturating_add (UScalar.cast .Usize e.start) j).val =
        e.start.val + j.val := by
      rw [usize_sat_add_val, cast_u32_usize_val]
      have hmax := u32_val_le_usize_max e.«end»
      omega
    rw [indexRead]
    unfold byteAt tcpErroredOf
    dsimp only
    have packet : e.start.val ≤ e.«end».val ∧ e.«end».val ≤ e.packet.length := by
      exact ⟨by omega, by simpa [Slice.length] using hend⟩
    rw [ite_eq_left packet]
    have length : (e.packet.val.slice e.start.val e.«end».val).length =
        e.«end».val - e.start.val := by
      simp only [List.slice, List.length_take, List.length_drop]
      omega
    have inSlice : j.val < (e.packet.val.slice e.start.val e.«end».val).length := by omega
    have inPacket : e.start.val + j.val < e.packet.val.length := by omega
    simp only [tcpOcts, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem inSlice,
      List.getElem?_eq_getElem inPacket, Option.map_some, Option.getD_some]
    simp only [List.slice, List.getElem_take, List.getElem_drop]
    let selected : U8 := e.packet.val[e.start.val + j.val]'inPacket
    change selected.val = selected.val % 256
    exact (Nat.mod_eq_of_lt (by scalar_tac)).symm
  have readings : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases readings with rfl | rfl | rfl | rfl
  · exact endianByte 4#usize (by decide)
  · exact endianByte 5#usize (by decide)
  · exact endianByte 6#usize (by decide)
  · exact endianByte 7#usize (by decide)

end TcpLayerTopHandshakeIcmpSpecs
