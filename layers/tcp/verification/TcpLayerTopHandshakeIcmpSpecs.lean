import TcpLayerCongestion
import TcpLayerTopHandshakeArriveDispatch
import TcpLayerTopHandshakeIcmpTrace
import TcpLayerTopRecoverable
import TcpLayerTopTimersRtoSpecs
import CodecMeaning
import TcpProtoSpec.Progress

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
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeSynSentSpecs
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeIcmpTrace

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeIcmpSpecs

/-! ## `Usize` cast & `octet` / `ErroredSharedASliceU8` specs -/

private theorem cast_u32_usize_val (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have hx := x.hBounds
  rcases System.Platform.numBits_eq with h | h <;> (simp [UScalarTy.numBits, h] at hx ⊢; try omega)

private theorem usize_max_eq : UScalar.max .Usize = Usize.max := by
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

/-- A quote that lacks the TCP sequence number is discarded before row lookup. -/
theorem report_discards_incomplete_tcp_quote {M Bf Rn Rw Ow : Type}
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

/-! ## `quoted_ends_spec` and `icmpQuotedPair` / `quotedSeq` bridge -/

private theorem quoted_ends_loop_spec (orig : Slice U8) (h40 : 40 ≤ orig.val.length)
    (s d : Std.Array U8 16#usize) (at_ : Usize) (hle : at_.val ≤ 16)
    (hs : ∀ j, j < at_.val → s.val[j]? = orig.val[8 + j]?)
    (hd : ∀ j, j < at_.val → d.val[j]? = orig.val[24 + j]?) :
    ∃ s' d' : Std.Array U8 16#usize,
      quoted_ends_loop orig s d at_ = ok (s', d') ∧
      (∀ j, j < 16 → s'.val[j]? = orig.val[8 + j]?) ∧
      (∀ j, j < 16 → d'.val[j]? = orig.val[24 + j]?) := by
  have hwf : ∀ rem (at_ : Usize) (s d : Std.Array U8 16#usize),
      rem = 16 - at_.val → at_.val ≤ 16 →
      (∀ j, j < at_.val → s.val[j]? = orig.val[8 + j]?) →
      (∀ j, j < at_.val → d.val[j]? = orig.val[24 + j]?) →
      ∃ s' d' : Std.Array U8 16#usize,
        quoted_ends_loop orig s d at_ = ok (s', d') ∧
        (∀ j, j < 16 → s'.val[j]? = orig.val[8 + j]?) ∧
        (∀ j, j < 16 → d'.val[j]? = orig.val[24 + j]?) := by
    intro rem
    induction rem with
    | zero =>
      intro at_ s d hrem hle hs hd
      have h16 : at_.val = 16 := by omega
      unfold quoted_ends_loop
      have hnot : ¬ (at_ < 16#usize) := by
        intro h; have : at_.val < (16#usize).val := h; simp at this; omega
      simp only [hnot, ↓reduceIte]
      exact ⟨s, d, rfl, fun j hj => hs j (by omega), fun j hj => hd j (by omega)⟩
    | succ r ih =>
      intro at_ s d hrem hle hs hd
      have hlt : at_ < 16#usize := by
        change at_.val < (16#usize).val; simp; omega
      have hlt_v : at_.val < 16 := by omega
      have hmax40 := usize_max_ge_40
      have hmax_eq := usize_max_eq
      unfold quoted_ends_loop
      simp only [hlt, ↓reduceIte]
      obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := 8#usize) (y := at_) (by rw [hmax_eq]; simp; omega))
      rw [hi, bind_ok]
      have hiv' : i.val = 8 + at_.val := by simpa using hiv
      obtain ⟨b1, hb1, hb1v⟩ := ok_of_spec (Slice.index_usize_spec orig i (by simp [Slice.length]; omega))
      rw [hb1, bind_ok]
      obtain ⟨a, ha, hav⟩ := ok_of_spec (Array.update_spec s at_ b1 (by simp; omega))
      rw [ha, bind_ok]
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := 24#usize) (y := at_) (by rw [hmax_eq]; simp; omega))
      rw [hi2, bind_ok]
      have hi2v' : i2.val = 24 + at_.val := by simpa using hi2v
      obtain ⟨b2, hb2, hb2v⟩ := ok_of_spec (Slice.index_usize_spec orig i2 (by simp [Slice.length]; omega))
      rw [hb2, bind_ok]
      obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (Array.update_spec d at_ b2 (by simp; omega))
      rw [ha1, bind_ok]
      obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize) (by rw [hmax_eq]; simp; omega))
      rw [hat1, bind_ok]
      have hat1v' : at1.val = at_.val + 1 := by simpa using hat1v
      apply ih at1 a a1 (by omega) (by omega)
      · intro j hj
        by_cases hje : j = at_.val
        · subst hje
          have hs_len : s.val.length = 16 := by simp
          simp only [hav, Array.set_val_eq, List.getElem?_set_self (by omega : at_.val < s.val.length), hb1v,
            List.getElem?_eq_getElem (by omega : 8 + at_.val < orig.val.length), hiv']
        · simp only [hav, Array.set_val_eq, List.getElem?_set_ne (Ne.symm hje)]
          exact hs j (by omega)
      · intro j hj
        by_cases hje : j = at_.val
        · subst hje
          have hd_len : d.val.length = 16 := by simp
          simp only [ha1v, Array.set_val_eq, List.getElem?_set_self (by omega : at_.val < d.val.length), hb2v,
            List.getElem?_eq_getElem (by omega : 24 + at_.val < orig.val.length), hi2v']
        · simp only [ha1v, Array.set_val_eq, List.getElem?_set_ne (Ne.symm hje)]
          exact hd j (by omega)
  exact hwf (16 - at_.val) at_ s d rfl hle hs hd

private theorem beNat_map_tcpOcts (l : List U8) :
    Wire.beNat ((tcpOcts l).map fun b => (⟨b.toBitVec⟩ : Wire.Byte)) =
      (BitVec.fromBEBytes (l.map UScalar.bv)).toNat := by
  have h1 : (tcpOcts l).map (fun b => (⟨b.toBitVec⟩ : Wire.Byte)) = l := by
    induction l with
    | nil => rfl
    | cons x rest ih =>
      simp only [tcpOcts, List.map_cons, List.cons.injEq] at ih ⊢
      refine ⟨?_, ih⟩
      apply UScalar.eq_of_val_eq
      change (BitVec.ofNat 8 x.val).toNat = x.val
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by scalar_tac)
  rw [h1, CodecMeaning.fromBEBytes_toNat]

private theorem u32_from_be_toNat_eq (a : Std.Array U8 4#usize) :
    (core.num.U32.from_be_bytes a).bv =
      BitVec.ofNat 32 (Wire.beNat ((tcpOcts a.val).map fun b => (⟨b.toBitVec⟩ : Wire.Byte))) := by
  rw [beNat_map_tcpOcts]
  apply BitVec.eq_of_toNat_eq
  have h1 : (core.num.U32.from_be_bytes a).bv.toNat = (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat := rfl
  have hlt : (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat < 2 ^ 32 := by
    have hlen : 8 * (a.val.map UScalar.bv).length = 32 := by simp [a.property]
    exact hlen ▸ (BitVec.fromBEBytes (a.val.map UScalar.bv)).isLt
  rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem u128_from_be_toNat_eq (a : Std.Array U8 16#usize) :
    (core.num.U128.from_be_bytes a).bv =
      BitVec.ofNat 128 (Wire.beNat ((tcpOcts a.val).map fun b => (⟨b.toBitVec⟩ : Wire.Byte))) := by
  rw [beNat_map_tcpOcts]
  apply BitVec.eq_of_toNat_eq
  have h1 : (core.num.U128.from_be_bytes a).bv.toNat = (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat := rfl
  have hlt : (BitVec.fromBEBytes (a.val.map UScalar.bv)).toNat < 2 ^ 128 := by
    have hlen : 8 * (a.val.map UScalar.bv).length = 128 := by simp [a.property]
    exact hlen ▸ (BitVec.fromBEBytes (a.val.map UScalar.bv)).isLt
  rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem byteAt_tcpOcts {l : List U8} {i : Nat} (hi : i < l.length) :
    byteAt (tcpOcts l) i = (l[i]'hi).val := by
  unfold byteAt tcpOcts
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some, Option.getD_some, UInt8.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by scalar_tac)

def quotedNetworkIpv6 : fictionet_proto_tcp.segment.Network → Bool
  | .V4 _ _ => false
  | .V6 _ _ => true

theorem quoted_ends_spec (orig : Slice U8) :
    ∃ o, quoted_ends orig = ok o ∧
      (o = none → orig.val.length <
        if byteAt (tcpOcts orig.val) 0 / 16 = 6 then 40 else 20) ∧
      (∀ src dst, o = some (src, dst) →
        ∃ net, network_of src dst = ok (some net) ∧
          decide (byteAt (tcpOcts orig.val) 0 / 16 = 6) = quotedNetworkIpv6 net) ∧
      ∀ src dst net, o = some (src, dst) → network_of src dst = ok (some net) →
        20 ≤ orig.val.length ∧
        (∀ s d, net = .V4 s d →
          AddressesRoutes.decodeAddress false (((tcpOcts orig.val).drop 12).take 4 |>.map fun b => (⟨b.toBitVec⟩ : Wire.Byte)) = some (.v4 s.bv) ∧
          AddressesRoutes.decodeAddress false (((tcpOcts orig.val).drop 16).take 4 |>.map fun b => (⟨b.toBitVec⟩ : Wire.Byte)) = some (.v4 d.bv)) ∧
        (∀ s d, net = .V6 s d →
          40 ≤ orig.val.length ∧
          AddressesRoutes.decodeAddress true (((tcpOcts orig.val).drop 8).take 16 |>.map fun b => (⟨b.toBitVec⟩ : Wire.Byte)) = some (.v6 s.bv) ∧
          AddressesRoutes.decodeAddress true (((tcpOcts orig.val).drop 24).take 16 |>.map fun b => (⟨b.toBitVec⟩ : Wire.Byte)) = some (.v6 d.bv)) := by
  unfold quoted_ends core.slice.Slice.is_empty
  by_cases hemp : orig.length = 0
  · simp only [hemp, decide_true, ↓reduceIte, bind_ok]
    refine ⟨none, rfl, (fun _ => ?_), (fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
    split <;> decide
  · have hpos : 0 < orig.val.length := by rw [← Slice.length]; omega
    simp only [hemp, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
    obtain ⟨b0, hb0, hb0_val⟩ := ok_of_spec (Slice.index_usize_spec orig 0#usize (by simpa [Slice.length] using hpos))
    rw [hb0, bind_ok]
    obtain ⟨i1, hi1, hi1_val, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec b0 4#i32 (by decide) (by decide))
    rw [hi1, bind_ok]
    have hversion : i1.val = byteAt (tcpOcts orig.val) 0 / 16 := by
      have hshift : i1.val = b0.val >>> 4 := by simpa using hi1_val
      rw [hshift, Nat.shiftRight_eq_div_pow, byteAt_tcpOcts hpos, hb0_val]
      rfl
    have hv6eq : i1 = 6#u8 ↔ byteAt (tcpOcts orig.val) 0 / 16 = 6 := by
      constructor
      · intro h
        rw [← hversion, h]
        rfl
      · intro h
        apply UScalar.eq_of_val_eq
        rw [hversion, h]
        rfl
    by_cases hv6 : i1 = 6#u8
    · simp only [hv6, ↓reduceIte]
      by_cases h40 : Slice.len orig < 40#usize
      · simp only [h40, ↓reduceIte]
        refine ⟨none, rfl, (fun _ => ?_), (fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
        rw [ite_eq_left (hv6eq.mp hv6)]
        have hlt : (Slice.len orig).val < (40#usize).val := h40
        simpa [Slice.len_val, Slice.length] using hlt
      · simp only [h40, ↓reduceIte]
        have h40_v : 40 ≤ orig.val.length := by
          have : ¬ (Slice.len orig).val < (40#usize).val := h40
          rw [Slice.len_val, Slice.length] at this; simp at this; omega
        obtain ⟨s1, d1, hloop, hs1, hd1⟩ := quoted_ends_loop_spec orig h40_v
          (Array.repeat 16#usize 0#u8) (Array.repeat 16#usize 0#u8) 0#usize (by simp)
          (fun _ h => by simp at h) (fun _ h => by simp at h)
        rw [hloop, bind_ok]
        refine ⟨some (.V6 s1, .V6 d1), rfl, (fun h => by cases h), ?_, (fun src dst net ho hnet => ?_)⟩
        · rintro _ _ h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact ⟨.V6 (core.num.U128.from_be_bytes s1) (core.num.U128.from_be_bytes d1),
            by simp [network_of, lift, bind_ok],
            decide_eq_true (hv6eq.mp hv6)⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ho)
        simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet
        subst hnet
        have hs_eq : s1.val = (orig.val.drop 8).take 16 := by
          apply List.ext_getElem?
          intro j
          by_cases hj : j < 16
          · rw [hs1 j hj, List.getElem?_take_of_lt hj, List.getElem?_drop]
          · have hl1 : s1.val.length = 16 := by simp
            have hl2 : ((orig.val.drop 8).take 16).length = 16 := by simp; omega
            rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
        have hd_eq : d1.val = (orig.val.drop 24).take 16 := by
          apply List.ext_getElem?
          intro j
          by_cases hj : j < 16
          · rw [hd1 j hj, List.getElem?_take_of_lt hj, List.getElem?_drop]
          · have hl1 : d1.val.length = 16 := by simp
            have hl2 : ((orig.val.drop 24).take 16).length = 16 := by simp; omega
            rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
        refine ⟨by omega, (fun _ _ h => by cases h), fun s d h => ?_⟩
        obtain ⟨rfl, rfl⟩ := fictionet_proto_tcp.segment.Network.V6.inj h
        have hlen16 : ∀ l : List U8, l.length = 16 →
            ((tcpOcts l).map fun b => (⟨b.toBitVec⟩ : Wire.Byte)).length = 16 := fun l hl => by simp [tcpOcts, hl]
        have hdrop_take : ∀ a b, ((tcpOcts orig.val).drop a).take b = tcpOcts ((orig.val.drop a).take b) := by
          intro a b; simp [tcpOcts, List.map_take, List.map_drop]
        refine ⟨h40_v, ?_, ?_⟩
        · unfold AddressesRoutes.decodeAddress
          rw [hdrop_take, ← hs_eq, ite_eq_left rfl, ite_eq_left (hlen16 s1.val (by simp)),
            ← u128_from_be_toNat_eq s1]
        · unfold AddressesRoutes.decodeAddress
          rw [hdrop_take, ← hd_eq, ite_eq_left rfl, ite_eq_left (hlen16 d1.val (by simp)),
            ← u128_from_be_toNat_eq d1]
    · simp only [hv6, ↓reduceIte]
      by_cases h20 : Slice.len orig < 20#usize
      · simp only [h20, ↓reduceIte]
        refine ⟨none, rfl, (fun _ => ?_), (fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
        rw [ite_eq_right (fun h => hv6 (hv6eq.mpr h))]
        have hlt : (Slice.len orig).val < (20#usize).val := h20
        simpa [Slice.len_val, Slice.length] using hlt
      · simp only [h20, ↓reduceIte]
        have h20_v : 20 ≤ orig.val.length := by
          have : ¬ (Slice.len orig).val < (20#usize).val := h20
          rw [Slice.len_val, Slice.length] at this; simp at this; omega
        obtain ⟨b12, hb12, hv12⟩ := ok_of_spec (Slice.index_usize_spec orig 12#usize (by simp [Slice.length]; omega))
        obtain ⟨b13, hb13, hv13⟩ := ok_of_spec (Slice.index_usize_spec orig 13#usize (by simp [Slice.length]; omega))
        obtain ⟨b14, hb14, hv14⟩ := ok_of_spec (Slice.index_usize_spec orig 14#usize (by simp [Slice.length]; omega))
        obtain ⟨b15, hb15, hv15⟩ := ok_of_spec (Slice.index_usize_spec orig 15#usize (by simp [Slice.length]; omega))
        obtain ⟨b16, hb16, hv16⟩ := ok_of_spec (Slice.index_usize_spec orig 16#usize (by simp [Slice.length]; omega))
        obtain ⟨b17, hb17, hv17⟩ := ok_of_spec (Slice.index_usize_spec orig 17#usize (by simp [Slice.length]; omega))
        obtain ⟨b18, hb18, hv18⟩ := ok_of_spec (Slice.index_usize_spec orig 18#usize (by simp [Slice.length]; omega))
        obtain ⟨b19, hb19, hv19⟩ := ok_of_spec (Slice.index_usize_spec orig 19#usize (by simp [Slice.length]; omega))
        rw [hb12, bind_ok, hb13, bind_ok, hb14, bind_ok, hb15, bind_ok,
            hb16, bind_ok, hb17, bind_ok, hb18, bind_ok, hb19, bind_ok]
        let s4 := Array.make 4#usize [b12, b13, b14, b15]
        let d4 := Array.make 4#usize [b16, b17, b18, b19]
        refine ⟨some (.V4 s4, .V4 d4), rfl, (fun h => by cases h), ?_, (fun src dst net ho hnet => ?_)⟩
        · rintro _ _ h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact ⟨.V4 (core.num.U32.from_be_bytes s4) (core.num.U32.from_be_bytes d4),
            by simp [network_of, lift, bind_ok],
            decide_eq_false (fun h => hv6 (hv6eq.mpr h))⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ho)
        simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at hnet
        subst hnet
        have hs_eq : s4.val = (orig.val.drop 12).take 4 := by
          apply List.ext_getElem?
          intro j
          match j with
          | 0 => simp [s4, Array.make, hv12, List.getElem?_take_of_lt, List.getElem?_drop, List.getElem?_eq_getElem (by omega : 12 < orig.val.length)]
          | 1 => simp [s4, Array.make, hv13, List.getElem?_take_of_lt, List.getElem?_drop, List.getElem?_eq_getElem (by omega : 13 < orig.val.length)]
          | 2 => simp [s4, Array.make, hv14, List.getElem?_take_of_lt, List.getElem?_drop, List.getElem?_eq_getElem (by omega : 14 < orig.val.length)]
          | 3 => simp [s4, Array.make, hv15, List.getElem?_take_of_lt, List.getElem?_drop, List.getElem?_eq_getElem (by omega : 15 < orig.val.length)]
          | k + 4 =>
            rw [List.getElem?_eq_none (by simp [s4, Array.make]), List.getElem?_eq_none (by simp)]
        have hd_eq : d4.val = (orig.val.drop 16).take 4 := by
          apply List.ext_getElem?
          intro j
          match j with
          | 0 => simp [d4, Array.make, hv16, List.getElem?_take_of_lt, List.getElem?_drop, List.getElem?_eq_getElem (by omega : 16 < orig.val.length)]
          | 1 => simp [d4, Array.make, hv17, List.getElem?_take_of_lt, List.getElem?_drop, List.getElem?_eq_getElem (by omega : 17 < orig.val.length)]
          | 2 => simp [d4, Array.make, hv18, List.getElem?_take_of_lt, List.getElem?_drop, List.getElem?_eq_getElem (by omega : 18 < orig.val.length)]
          | 3 => simp [d4, Array.make, hv19, List.getElem?_take_of_lt, List.getElem?_drop, List.getElem?_eq_getElem (by omega : 19 < orig.val.length)]
          | k + 4 =>
            rw [List.getElem?_eq_none (by simp [d4, Array.make]), List.getElem?_eq_none (by simp)]
        refine ⟨h20_v, fun s d h => ?_, fun _ _ h => by cases h⟩
        obtain ⟨rfl, rfl⟩ := fictionet_proto_tcp.segment.Network.V4.inj h
        have hdrop_take : ∀ a b, ((tcpOcts orig.val).drop a).take b = tcpOcts ((orig.val.drop a).take b) := by
          intro a b; simp [tcpOcts, List.map_take, List.map_drop]
        constructor
        · unfold AddressesRoutes.decodeAddress
          rw [hdrop_take, ← hs_eq, ite_eq_right (by decide), ite_eq_left (by simp [tcpOcts, s4, Array.make]),
            ← u32_from_be_toNat_eq s4]
        · unfold AddressesRoutes.decodeAddress
          rw [hdrop_take, ← hd_eq, ite_eq_right (by decide), ite_eq_left (by simp [tcpOcts, d4, Array.make]),
            ← u32_from_be_toNat_eq d4]

private theorem nat_mul_pow2_or_add {x y k : Nat} (hy : y < 2 ^ k) :
    (x * 2 ^ k) ||| y = x * 2 ^ k + y := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  have h1 : (x * 2 ^ k).testBit i = (decide (k ≤ i) && x.testBit (i - k)) := by
    rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
  have h2 : (x * 2 ^ k + y).testBit i = if i < k then y.testBit i else x.testBit (i - k) := by
    rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hy]
  rw [h1, h2]
  by_cases hi : i < k
  · have hge : ¬ k ≤ i := by omega
    simp [hi, hge]
  · have hge : k ≤ i := by omega
    have hy0 : y.testBit i = false :=
      Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) hge))
    simp [hi, hge, hy0]

theorem quoted_be16_val (a b : U8) :
    ∃ r : U16,
      (do
        let i3 ← lift (core.convert.num.FromU16U8.from a)
        let i4 ← i3 <<< 8#i32
        let i6 ← lift (core.convert.num.FromU16U8.from b)
        lift (i4 ||| i6)) = ok r ∧
      r.val = a.val * 256 + b.val := by
  simp only [lift, bind_ok]
  have ha_lt : a.val < 256 := by scalar_tac
  have hb_lt : b.val < 256 := by scalar_tac
  have ha : (core.convert.num.FromU16U8.from a).val = a.val := by
    unfold core.convert.num.FromU16U8.from
    change (BitVec.setWidth 16 a.bv).toNat = a.bv.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hb : (core.convert.num.FromU16U8.from b).val = b.val := by
    unfold core.convert.num.FromU16U8.from
    change (BitVec.setWidth 16 b.bv).toNat = b.bv.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨i4, hi4, hi4v, -⟩ := ok_of_spec
    (UScalar.ShiftLeft_IScalar_spec (core.convert.num.FromU16U8.from a) 8#i32 (UScalar.size .U16) (by decide) (by decide) rfl)
  rw [hi4, bind_ok]
  refine ⟨i4 ||| core.convert.num.FromU16U8.from b, rfl, ?_⟩
  have hi4_eq : i4.val = a.val * 2 ^ 8 := by
    rw [hi4v, ha]; simp only [UScalar.size_def, UScalarTy.numBits, Nat.shiftLeft_eq]
    have h8 : (8#i32).toNat = 8 := by decide
    rw [h8]; exact Nat.mod_eq_of_lt (by omega)
  rw [UScalar.val_or, hi4_eq, hb, nat_mul_pow2_or_add (k := 8) (by omega)]
  omega

theorem quoted_be32_val (a b c d : U8) :
    ∃ r : U32,
      (do
        let i15 ← lift (core.convert.num.FromU32U8.from a)
        let i16 ← i15 <<< 24#i32
        let i18 ← lift (core.convert.num.FromU32U8.from b)
        let i19 ← i18 <<< 16#i32
        let i20 ← lift (i16 ||| i19)
        let i22 ← lift (core.convert.num.FromU32U8.from c)
        let i23 ← i22 <<< 8#i32
        let i24 ← lift (i20 ||| i23)
        let i26 ← lift (core.convert.num.FromU32U8.from d)
        lift (i24 ||| i26)) = ok r ∧
      r.val = ((a.val * 256 + b.val) * 65536) + (c.val * 256 + d.val) := by
  simp only [lift, bind_ok]
  have ha_lt : a.val < 256 := by scalar_tac
  have hb_lt : b.val < 256 := by scalar_tac
  have hc_lt : c.val < 256 := by scalar_tac
  have hd_lt : d.val < 256 := by scalar_tac
  have hfrom : ∀ x : U8, (core.convert.num.FromU32U8.from x).val = x.val := fun x => by
    have hx : x.val < 256 := by scalar_tac
    unfold core.convert.num.FromU32U8.from
    change (BitVec.setWidth 32 x.bv).toNat = x.bv.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨i16, hi16, hi16v, -⟩ := ok_of_spec
    (UScalar.ShiftLeft_IScalar_spec (core.convert.num.FromU32U8.from a) 24#i32 (UScalar.size .U32) (by decide) (by decide) rfl)
  obtain ⟨i19, hi19, hi19v, -⟩ := ok_of_spec
    (UScalar.ShiftLeft_IScalar_spec (core.convert.num.FromU32U8.from b) 16#i32 (UScalar.size .U32) (by decide) (by decide) rfl)
  obtain ⟨i23, hi23, hi23v, -⟩ := ok_of_spec
    (UScalar.ShiftLeft_IScalar_spec (core.convert.num.FromU32U8.from c) 8#i32 (UScalar.size .U32) (by decide) (by decide) rfl)
  rw [hi16, bind_ok, hi19, bind_ok, hi23, bind_ok]
  refine ⟨_, rfl, ?_⟩
  have h16 : i16.val = a.val * 2 ^ 24 := by
    rw [hi16v, hfrom]; simp only [UScalar.size_def, UScalarTy.numBits, Nat.shiftLeft_eq]
    have h24 : (24#i32).toNat = 24 := by decide
    rw [h24]; exact Nat.mod_eq_of_lt (by omega)
  have h19 : i19.val = b.val * 2 ^ 16 := by
    rw [hi19v, hfrom]; simp only [UScalar.size_def, UScalarTy.numBits, Nat.shiftLeft_eq]
    have h16n : (16#i32).toNat = 16 := by decide
    rw [h16n]; exact Nat.mod_eq_of_lt (by omega)
  have h23 : i23.val = c.val * 2 ^ 8 := by
    rw [hi23v, hfrom]; simp only [UScalar.size_def, UScalarTy.numBits, Nat.shiftLeft_eq]
    have h8n : (8#i32).toNat = 8 := by decide
    rw [h8n]; exact Nat.mod_eq_of_lt (by omega)
  simp only [UScalar.val_or, h16, h19, h23, hfrom]
  have h1 : (a.val * 2 ^ 24) ||| (b.val * 2 ^ 16) = (a.val * 256 + b.val) * 2 ^ 16 := by
    rw [show a.val * 2 ^ 24 = (a.val * 2 ^ 8) <<< 16 by simp [Nat.shiftLeft_eq]; omega,
        show b.val * 2 ^ 16 = b.val <<< 16 by simp [Nat.shiftLeft_eq],
        ← Nat.shiftLeft_or_distrib, nat_mul_pow2_or_add (k := 8) (by omega), Nat.shiftLeft_eq]
    omega

  have h2 : ((a.val * 256 + b.val) * 2 ^ 16) ||| (c.val * 2 ^ 8) = ((a.val * 256 + b.val) * 256 + c.val) * 2 ^ 8 := by
    rw [show (a.val * 256 + b.val) * 2 ^ 16 = ((a.val * 256 + b.val) * 2 ^ 8) <<< 8 by simp [Nat.shiftLeft_eq]; omega,
        show c.val * 2 ^ 8 = c.val <<< 8 by simp [Nat.shiftLeft_eq],
        ← Nat.shiftLeft_or_distrib, nat_mul_pow2_or_add (k := 8) (by omega), Nat.shiftLeft_eq]
    omega
  rw [h1, h2, nat_mul_pow2_or_add (k := 8) (by omega)]
  omega

theorem icmp_quote_ignored_by_connection {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool)
    (quotedSeq : U32) (total ihl : U16) (said : icmp.Reading)
    (kind : icmp.reading msg v6 = ok said)
    (ignored : said = .Quench ∨
      ∃ pos, seq.lift_seq row.send.una quotedSeq = ok pos ∧
        (pos < row.send.una ∨ row.send.max ≤ pos)) :
    icmp.Conn.icmp_error_with_quote bR bM eR eM row msg v6 quotedSeq total ihl =
      ok (.Kept, row) := by
  unfold icmp.Conn.icmp_error_with_quote
  rw [kind, bind_ok]
  rcases ignored with rfl | ⟨pos, position, outside⟩
  · simp only [bind_ok, ↓reduceIte]
  · cases said
    case Quench => simp only [bind_ok, ↓reduceIte]
    all_goals
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, position]
      rcases outside with below | atOrAbove
      · rw [ite_eq_left below]
      · by_cases below : pos < row.send.una
        · rw [ite_eq_left below]
        · rw [ite_eq_right below, ite_eq_left atOrAbove]

def icmpQuoteDisposition {B E : Type} (row : conn.Conn B E)
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (said : icmp.Reading) :
    icmp.Effect × conn.Conn B E :=
    let abort := match said, row.state with
      | .Hard, .SynSent | .Hard, .SynReceived => true
      | _, _ => false
    let reports :=
      match row.settings.reports with
      | .On =>
        { row.reports with
          icmp := { active := true, ipv6 := v6, kind := msg.kind, code := msg.code },
          pending := true }
      | .Off => row.reports
    (if abort then .Abort else .Kept,
     { row with
       changed := true
       reports := reports
       incarnation.soft_error := if abort then row.soft_error else some msg })

/-- An ordinary handled ICMP error keeps the connection outside an opening hard error. -/
theorem icmp_quote_disposition_kept {B E : Type} (row : conn.Conn B E)
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (said : icmp.Reading)
    (ordinary : said = .Hard ∨ said = .Soft)
    (notOpening : ¬ (said = .Hard ∧ (row.state = .SynSent ∨ row.state = .SynReceived))) :
    icmpQuoteDisposition row msg v6 said =
      (.Kept, { row with
        changed := true
        incarnation.soft_error := some msg
        reports := (icmpQuoteDisposition row msg v6 said).2.reports }) := by
  rcases ordinary with rfl | rfl
  · have noSent : row.state ≠ .SynSent := fun state => notOpening ⟨rfl, Or.inl state⟩
    have noRecv : row.state ≠ .SynReceived := fun state => notOpening ⟨rfl, Or.inr state⟩
    unfold icmpQuoteDisposition
    cases st : row.state
    case SynSent => exact (noSent st).elim
    case SynReceived => exact (noRecv st).elim
    all_goals rfl
  · rfl

#print axioms icmp_quote_disposition_kept

/-- An in-flight error that carries no path limit records its disposition and
queues a report only when reports are enabled. -/
theorem icmp_quote_handled_without_path_reduction {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool)
    (quotedSeq : U32) (total ihl : U16) (said : icmp.Reading) (pos : U64)
    (kind : icmp.reading msg v6 = ok said)
    (noMtu : said = .Hard ∨ said = .Soft)
    (position : seq.lift_seq row.send.una quotedSeq = ok pos)
    (inFlight : row.send.una ≤ pos ∧ pos < row.send.max) :
    icmp.Conn.icmp_error_with_quote bR bM eR eM row msg v6 quotedSeq total ihl =
      ok (icmpQuoteDisposition row msg v6 said) := by
  have notBelow : ¬ pos < row.send.una := not_lt_of_ge inFlight.1
  have notAfter : ¬ row.send.max ≤ pos := not_le_of_gt inFlight.2
  unfold icmp.Conn.icmp_error_with_quote icmpQuoteDisposition
  rw [kind, bind_ok]
  rcases noMtu with rfl | rfl
  · cases hstate : row.state <;> cases henabled : row.settings.reports <;>
      simp only [hstate, henabled, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
        position, notBelow, notAfter]
  · cases henabled : row.settings.reports <;>
      simp only [henabled, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
        position, notBelow, notAfter]

theorem icmp_quote_keeps_path_update {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row reduced : conn.Conn B E) (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool)
    (quotedSeq : U32) (total ihl : U16) (mtu : U32) (pos : U64)
    (kind : icmp.reading msg v6 = ok (.TooBig mtu))
    (position : seq.lift_seq row.send.una quotedSeq = ok pos)
    (inFlight : row.send.una ≤ pos ∧ pos < row.send.max)
    (path : icmp.Conn.path_mtu bR bM eR eM row mtu total ihl = ok reduced) :
    ∃ after,
      icmp.Conn.icmp_error_with_quote bR bM eR eM row msg v6 quotedSeq total ihl =
        ok (.Kept, after) ∧
      if reduced.congestion.mss < row.congestion.mss ∧
          reduced.send.una = core.num.U64.saturating_add reduced.send.iss 1#u64 then
        ∃ cwnd : U64,
          cwnd.val = reduced.congestion.cwnd.val * reduced.congestion.mss.val / row.congestion.mss.val ∧
            after = { reduced with incarnation.congestion := { reduced.congestion with cwnd := cwnd } }
      else after = reduced := by
  have notBelow : ¬ pos < row.send.una := not_lt_of_ge inFlight.1
  have notAfter : ¬ row.send.max ≤ pos := not_le_of_gt inFlight.2
  unfold icmp.Conn.icmp_error_with_quote
  simp only [kind, bind_ok, Bool.false_eq_true, ↓reduceIte, position, notBelow, notAfter, path]
  by_cases decrease : reduced.congestion.mss < row.congestion.mss
  · by_cases initial : reduced.send.una = core.num.U64.saturating_add reduced.send.iss 1#u64
    · simp only [decrease, initial, and_self, ↓reduceIte, lift, bind_ok]
      have from64 (x : U64) : (core.convert.num.FromU128U64.from x).val = x.val := by
        change (BitVec.setWidth 128 x.bv).toNat = x.val
        rw [BitVec.toNat_setWidth]
        exact Nat.mod_eq_of_lt (by have := x.bv.isLt; change x.val < 2 ^ 64 at this; omega)
      have bound (x : U64) : x.val ≤ 2 ^ 64 - 1 := by
        have h := x.bv.isLt
        change x.val < 2 ^ 64 at h
        omega
      have productBound : reduced.congestion.cwnd.val * reduced.congestion.mss.val ≤ U128.max :=
        (Nat.mul_le_mul (bound reduced.congestion.cwnd) (bound reduced.congestion.mss)).trans
          (by rw [U128.max_eq]; decide)
      obtain ⟨product, hproduct, hproductVal⟩ := ok_of_spec (U128.mul_spec
        (x := core.convert.num.FromU128U64.from reduced.congestion.cwnd)
        (y := core.convert.num.FromU128U64.from reduced.congestion.mss) (by simpa only [from64] using productBound))
      have oldPositive : row.congestion.mss.val ≠ 0 := by
        have hlt : reduced.congestion.mss.val < row.congestion.mss.val := decrease
        omega
      obtain ⟨quotient, hquotient, hquotientVal⟩ := UScalar.div_spec product
        (y := core.convert.num.FromU128U64.from row.congestion.mss) (by simpa only [from64] using oldPositive)
      rw [hproduct, bind_ok, hquotient, bind_ok]
      have quotientRead : quotient.val =
          reduced.congestion.cwnd.val * reduced.congestion.mss.val / row.congestion.mss.val := by
        rw [hquotientVal, hproductVal, from64, from64, from64]
      have quotientFit : quotient.val < 2 ^ 64 := by
        have decreases : reduced.congestion.mss.val ≤ row.congestion.mss.val :=
          Nat.le_of_lt (show reduced.congestion.mss.val < row.congestion.mss.val from decrease)
        have hle : quotient.val ≤ reduced.congestion.cwnd.val := by
          rw [quotientRead]
          apply Nat.div_le_of_le_mul
          rw [Nat.mul_comm row.congestion.mss.val]
          exact Nat.mul_le_mul_left _ decreases
        have hbound := bound reduced.congestion.cwnd
        omega
      refine ⟨_, rfl, UScalar.cast .U64 quotient, ?_, rfl⟩
      rw [UScalar.cast_val_eq]
      exact (Nat.mod_eq_of_lt quotientFit).trans quotientRead
    · simp only [decrease, initial, and_false, ↓reduceIte, lift, bind_ok]
      exact ⟨reduced, rfl, rfl⟩
  · simp only [decrease, false_and, ↓reduceIte]
    exact ⟨reduced, rfl, rfl⟩

/-! ## `path_mtu_spec`, `icmp_reading_spec`, `icmp_error_spec`, `seqInFlight_of_lift_seq`, `abort_syn_sent_spec` -/

private theorem plateau_below_spec (mtu : U64) :
    ∃ r : U32, icmp.plateau_below mtu = ok r := by
  unfold icmp.plateau_below
  repeat (first | exact ⟨_, rfl⟩ | split)

/-- Quoted length presented to the IPv4 legacy plateau table by the native writer. -/
def legacyPathMtuInput {B E : Type} (row : conn.Conn B E) (total ihl : U16) : U64 :=
  let options := match row.agreed.stamps with | .Off => 0#u64 | .On => arrive.TIMESTAMPS_LEN
  let send := core.num.U64.saturating_add row.agreed.send_mss options
  let raw := if row.send_cold.path_mss < send then row.send_cold.path_mss else send
  let current := core.num.U64.saturating_add raw 40#u64
  let quoted := core.convert.num.FromU64U16.from total
  if current ≤ quoted then core.num.U64.saturating_sub quoted (core.convert.num.FromU64U16.from ihl)
  else quoted

private theorem min64_readback (a b result : U64) (run : seq.min64 a b = ok result) :
    result = if a < b then a else b := by
  unfold seq.min64 at run
  split at run <;> rename_i branch
  · rw [ite_eq_left branch]
    exact (TcpLayerScoreboard.ok_inj run).symm
  · rw [ite_eq_right branch]
    exact (TcpLayerScoreboard.ok_inj run).symm

/-- The pre-data path reduction also caps the initial congestion window: in
SYN-RECEIVED and at SND.UNA = ISS (no data sent before our SYN is acknowledged,
`icmp.rs` `path_mtu`, RFC 5681 section 3.1). -/
def PathMtuWindow {B E : Type} (row : conn.Conn B E) (mss cwnd : U64) : Prop :=
  ((row.state = .SynReceived ∨ row.send.una = row.send.iss) ∧ mss < row.congestion.mss →
    (row.congestion.cwnd.val ≤ row.congestion.mss.val →
      cwnd.val = min row.congestion.cwnd.val mss.val) ∧
    (row.congestion.mss.val < row.congestion.cwnd.val →
      cwnd.val = min row.congestion.cwnd.val (initialWindow mss.val))) ∧
  (¬ ((row.state = .SynReceived ∨ row.send.una = row.send.iss) ∧ mss < row.congestion.mss) →
    cwnd = row.congestion.cwnd)

/-- Reducing the path MSS can only reduce the current window. -/
theorem PathMtuWindow.cwnd_le {B E : Type} {row : conn.Conn B E} {mss cwnd : U64}
    (w : PathMtuWindow row mss cwnd) : cwnd.val ≤ row.congestion.cwnd.val := by
  by_cases lowering : (row.state = .SynReceived ∨ row.send.una = row.send.iss) ∧
      mss < row.congestion.mss
  · by_cases one : row.congestion.cwnd.val ≤ row.congestion.mss.val
    · rw [(w.1 lowering).1 one]; exact Nat.min_le_left _ _
    · rw [(w.1 lowering).2 (Nat.lt_of_not_le one)]; exact Nat.min_le_left _ _
  · exact Nat.le_of_eq (congrArg UScalar.val (w.2 lowering))

/-- RFC 5681 section 3.1 across the pre-data path reduction of a SYN-RECEIVED
row, or of a row at SND.UNA = ISS: the window stays within the initial window of the new SMSS, and at one
SMSS when it was (`lowered_before_data`). -/
theorem PathMtuWindow.synRecv_cap {B E : Type} {row : conn.Conn B E} {mss cwnd : U64}
    (w : PathMtuWindow row mss cwnd) (hle : mss.val ≤ row.congestion.mss.val)
    (hsr : row.state = .SynReceived ∨ row.send.una = row.send.iss)
    (hiw : row.congestion.cwnd.val ≤ initialWindow row.congestion.mss.val) :
    cwnd.val ≤ initialWindow mss.val ∧
      (row.congestion.cwnd.val ≤ row.congestion.mss.val → cwnd.val ≤ mss.val) := by
  have le_iw : ∀ m : Nat, m ≤ initialWindow m := by
    intro m
    unfold initialWindow initialWindowSegments
    split
    · omega
    · split <;> omega
  by_cases hlt : mss.val < row.congestion.mss.val
  · have w1 := w.1 ⟨hsr, hlt⟩
    by_cases hc : row.congestion.cwnd.val ≤ row.congestion.mss.val
    · have e := w1.1 hc
      have hm : min row.congestion.cwnd.val mss.val ≤ mss.val := Nat.min_le_right _ _
      refine ⟨?_, fun _ => ?_⟩
      · rw [e]; exact Nat.le_trans hm (le_iw _)
      · rw [e]; exact hm
    · have e := w1.2 (Nat.lt_of_not_le hc)
      refine ⟨?_, fun h => absurd h hc⟩
      rw [e]; exact Nat.min_le_right _ _
  · have e := w.2 (fun h => hlt h.2)
    have heq : mss.val = row.congestion.mss.val := by omega
    rw [e, heq]
    exact ⟨hiw, id⟩

/-- A cut SMSS is positive: the written path MSS `min path (room - ip - 20)` stays above 12
(`path_mtu_preserves_floor`) and the options are at most 12, so a cut SMSS
`room - ip - 20 - options` below the old one is at least 1. -/
theorem cut_mss_pos {pm cm path mss room ip options : Nat}
    (hp : pm = min path (room - ip - 20)) (hc : cm = min mss (room - ip - 20 - options))
    (ho : options ≤ 12) (floor : 12 < pm) : cm < mss → 0 < cm := by
  omega

/-- A window of at most the new SMSS after the path MSS update came from a window of at most the
old SMSS, for a SYN-RECEIVED row or a row at SND.UNA = ISS whose lowered SMSS is positive: a larger
window becomes `min cwnd (initialWindow mss)`, and `mss < initialWindow mss` for `0 < mss`. -/
theorem PathMtuWindow.small_of_small {B E : Type} {row : conn.Conn B E} {mss cwnd : U64}
    (w : PathMtuWindow row mss cwnd) (hle : mss.val ≤ row.congestion.mss.val)
    (hsr : row.state = .SynReceived ∨ row.send.una = row.send.iss)
    (hpos : mss.val < row.congestion.mss.val → 0 < mss.val)
    (hsmall : cwnd.val ≤ mss.val) :
    row.congestion.cwnd.val ≤ row.congestion.mss.val := by
  have lt_iw : ∀ m : Nat, 0 < m → m < initialWindow m := by
    intro m hm
    unfold initialWindow initialWindowSegments
    split
    · omega
    · split <;> omega
  by_cases hlt : mss.val < row.congestion.mss.val
  · have w1 := w.1 ⟨hsr, hlt⟩
    refine Classical.byContradiction fun hc => ?_
    have e := w1.2 (Nat.lt_of_not_le hc)
    have hp := lt_iw _ (hpos hlt)
    rw [e] at hsmall
    omega
  · have e := w.2 (fun h => hlt h.2)
    have heq : mss.val = row.congestion.mss.val := by omega
    rw [e] at hsmall
    omega

/-- A window above one SMSS stays above the new SMSS across the path MSS update: a lowered SMSS
with the window following it gives `min cwnd (initialWindow mss)`, above `mss` for `0 < mss`;
otherwise the window is kept and the SMSS does not grow. -/
theorem PathMtuWindow.wide_of_wide {B E : Type} {row : conn.Conn B E} {mss cwnd : U64}
    (w : PathMtuWindow row mss cwnd) (hle : mss.val ≤ row.congestion.mss.val)
    (hpos : mss.val < row.congestion.mss.val → 0 < mss.val)
    (wide : row.congestion.mss.val < row.congestion.cwnd.val) : mss.val < cwnd.val := by
  have lt_iw : ∀ m : Nat, 0 < m → m < initialWindow m := by
    intro m hm
    unfold initialWindow initialWindowSegments
    split
    · omega
    · split <;> omega
  by_cases lowering : (row.state = .SynReceived ∨ row.send.una = row.send.iss) ∧
      mss < row.congestion.mss
  · have e := (w.1 lowering).2 wide
    have hlt : mss.val < row.congestion.mss.val := lowering.2
    have hp := lt_iw _ (hpos hlt)
    rw [e]
    omega
  · rw [w.2 lowering]
    omega

private def pathMtuLower {B E : Type} (row : conn.Conn B E)
    (pathMss sendMss mss : U64) (owes : Bool) : Result (conn.Conn B E) := do
  let (st, syn) ←
    match row.incarnation.state with
    | .Closed => ok (conn.State.Closed, false)
    | .Listen => ok (conn.State.Listen, false)
    | .SynSent => ok (conn.State.SynSent, false)
    | .SynReceived => ok (conn.State.SynReceived, true)
    | .Established => ok (conn.State.Established, false)
    | .FinWait1 => ok (conn.State.FinWait1, false)
    | .FinWait2 => ok (conn.State.FinWait2, false)
    | .CloseWait => ok (conn.State.CloseWait, false)
    | .Closing => ok (conn.State.Closing, false)
    | .LastAck => ok (conn.State.LastAck, false)
    | .TimeWait => ok (conn.State.TimeWait, false)
  if syn || (row.incarnation.send.una = row.incarnation.send.iss) then
    let cg ← congestion.Congestion.lowered_before_data row.congestion mss
    ok { row with
      owes := owes
      incarnation.state := st
      incarnation.agreed := { row.agreed with send_mss := sendMss }
      incarnation.congestion := cg
      incarnation.send_cold := { row.send_cold with path_mss := pathMss } }
  else
    ok { row with
      owes := owes
      incarnation.state := st
      incarnation.agreed := { row.agreed with send_mss := sendMss }
      incarnation.congestion := { row.congestion with mss := mss }
      incarnation.send_cold := { row.send_cold with path_mss := pathMss } }

def PathMtuWrite {B E : Type} (row after : conn.Conn B E) (room ip options : Nat) : Prop :=
  ∃ pmss smss cmss : U64, ∃ owes : Bool,
    pmss.val = min row.send_cold.path_mss.val (room - ip - 20) ∧
    smss.val = min row.agreed.send_mss.val (room - ip - 20 - options) ∧
    cmss.val = min row.congestion.mss.val (room - ip - 20 - options) ∧
    smss.val ≤ row.agreed.send_mss.val ∧
    cmss.val ≤ row.congestion.mss.val ∧
    (row.agreed.send_mss.val ≤ row.congestion.mss.val → smss.val ≤ cmss.val) ∧
    (row.agreed.send_mss = row.congestion.mss → smss = cmss) ∧
    (row.owes = true → owes = true) ∧
    PathMtuWindow row cmss after.congestion.cwnd ∧
    after = { row with
      owes := owes,
      incarnation.agreed := { row.agreed with send_mss := smss },
      incarnation.congestion := { row.congestion with mss := cmss, cwnd := after.congestion.cwnd },
      incarnation.send_cold := { row.send_cold with path_mss := pmss } }

private def pathMtuReject
    (network : fictionet_proto_tcp.segment.Network) (mtu : U32) (total : U16) : Prop :=
  if quotedNetworkIpv6 network then mtu < icmp.MTU_MIN_V6
  else if mtu = 0#u32 then total = 0#u16 else mtu < icmp.MTU_MIN_V4

private theorem plateau_below_at_least_floor {x : U64} {reported : U32}
    (run : icmp.plateau_below x = ok reported) : 68 ≤ reported.val := by
  unfold icmp.plateau_below icmp.MTU_MIN_V4 at run
  split_ifs at run <;> simp only [ok.injEq] at run <;> subst run <;> scalar_tac

/-- Read the selected limit and all three MSS values from the native MTU write. -/
private theorem path_mtu_exact_with_floor {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (mtu : U32) (quoted_total_len quoted_ihl_bytes : U16) :
    ∃ row', icmp.Conn.path_mtu bR bM eR eM row mtu quoted_total_len quoted_ihl_bytes = ok row' ∧
      ((row' = row ∧ pathMtuReject row.ends.network mtu quoted_total_len) ∨
      ∃ reported : U32, (mtu ≠ 0#u32 → reported = mtu) ∧
        (match row.ends.network with | .V4 _ _ => 20 | .V6 _ _ => 40) + 48 ≤ reported.val ∧
        PathMtuWrite row row' reported.val
          (match row.ends.network with | .V4 _ _ => 20 | .V6 _ _ => 40)
          (match row.agreed.stamps with | .Off => 0 | .On => 12) ∧
        (mtu = 0#u32 → quotedNetworkIpv6 row.ends.network = false →
          quoted_total_len ≠ 0#u16 ∧
          icmp.plateau_below (legacyPathMtuInput row quoted_total_len quoted_ihl_bytes) = ok reported)) := by
  unfold icmp.Conn.path_mtu
  have finish_tail : ∀ (room ip opt : U64),
      ip.val ≤ 40 → opt.val ≤ 12 → ip.val + 20 + opt.val < room.val →
      ∃ row',
        (do
          let i2 ← room - ip
          let raw_mss ← i2 - 20#u64
          let i3 ←
            if raw_mss < row.send_cold.path_mss
            then ok raw_mss
            else ok row.send_cold.path_mss
          let mss ← raw_mss - opt
          let (i4, b) ←
            if mss < row.agreed.send_mss
            then ok (mss, true)
            else ok (row.agreed.send_mss, row.owes)
          if mss < row.congestion.mss
          then pathMtuLower row i3 i4 mss b
          else ok { row with
            owes := b,
            incarnation.agreed := { row.agreed with send_mss := i4 },
            incarnation.send_cold := { row.send_cold with path_mss := i3 } }) = ok row' ∧
        PathMtuWrite row row' room.val ip.val opt.val := by
    intro room ip opt hip hopt hgt
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.sub_spec (x := room) (y := ip) (by scalar_tac))
    obtain ⟨raw_mss, hrm, hrmv⟩ := ok_of_spec (UScalar.sub_spec (x := i2) (y := 20#u64) (by scalar_tac))
    obtain ⟨mss, hmss, hmssv⟩ := ok_of_spec (UScalar.sub_spec (x := raw_mss) (y := opt) (by scalar_tac))
    rw [hi2, bind_ok, hrm, bind_ok]
    let pmss : U64 := if raw_mss < row.send_cold.path_mss then raw_mss else row.send_cold.path_mss
    have hpm : (if raw_mss < row.send_cold.path_mss then ok raw_mss else ok row.send_cold.path_mss) = ok pmss := by
      dsimp only [pmss]; split <;> rfl
    rw [hpm, bind_ok, hmss, bind_ok]
    let ow : Bool := if mss < row.agreed.send_mss then true else row.owes
    let smss : U64 := if mss < row.agreed.send_mss then mss else row.agreed.send_mss
    have hbi4 : (if mss < row.agreed.send_mss then ok (mss, true) else ok (row.agreed.send_mss, row.owes)) = ok (smss, ow) := by
      dsimp only [ow, smss]; split <;> rfl
    rw [hbi4, bind_ok]; simp only [uncurry_apply_pair]
    have hsm_le : smss.val ≤ row.agreed.send_mss.val := by
      dsimp only [smss]; split <;> rename_i h <;> [exact Nat.le_of_lt h; exact Nat.le_refl _]
    have hsm_le_mss : smss.val ≤ mss.val := by
      dsimp only [smss]; split
      · exact Nat.le_refl _
      · rename_i h; change ¬ mss.val < row.agreed.send_mss.val at h; omega
    have how_m : row.owes = true → ow = true := by
      dsimp only [ow]; split <;> intro h <;> [rfl; exact h]
    have minRead (current candidate : U64) :
        (if candidate < current then candidate else current).val =
          min current.val candidate.val := by
      by_cases below : candidate < current
      · rw [ite_eq_left below, Nat.min_eq_right (Nat.le_of_lt below)]
      · rw [ite_eq_right below, Nat.min_eq_left (Nat.le_of_not_gt below)]
    have rawRead : raw_mss.val = room.val - ip.val - 20 := by scalar_tac
    have mssRead : mss.val = room.val - ip.val - 20 - opt.val := by scalar_tac
    have pathRead : pmss.val = min row.send_cold.path_mss.val (room.val - ip.val - 20) := by
      rw [← rawRead]
      exact minRead _ _
    have sendRead : smss.val = min row.agreed.send_mss.val (room.val - ip.val - 20 - opt.val) := by
      rw [← mssRead]
      exact minRead _ _
    by_cases hcm : mss < row.congestion.mss
    · simp only [hcm, ↓reduceIte]
      have mssReadback : mss.val = min row.congestion.mss.val
          (room.val - ip.val - 20 - opt.val) := by
        rw [← mssRead, Nat.min_eq_right (Nat.le_of_lt hcm)]
      have sameMss (same : row.agreed.send_mss = row.congestion.mss) : smss = mss := by
        simp [smss, same, hcm]
      by_cases pre : row.state = .SynReceived ∨ row.send.una = row.send.iss
      ·
        obtain ⟨cwnd, lowered, one, many⟩ :=
          TcpLayerCongestion.lowered_before_data_spec row.congestion mss
        have hrun : pathMtuLower row pmss smss mss ow = ok { row with
            owes := ow,
            incarnation.agreed := { row.agreed with send_mss := smss },
            incarnation.congestion := { row.congestion with mss := mss, cwnd := cwnd },
            incarnation.send_cold := { row.send_cold with path_mss := pmss } } := by
          rcases pre with syn | awaiting
          · simp [pathMtuLower, conn.Conn.state, syn, lowered]
          · cases state : row.incarnation.state <;>
              simp [pathMtuLower, state, conn.Conn.send, awaiting, lowered]
        rw [hrun]
        exact ⟨_, rfl, pmss, smss, mss, ow, pathRead, sendRead, mssReadback,
          hsm_le, Nat.le_of_lt hcm, fun _ => hsm_le_mss, sameMss, how_m,
          by simpa [PathMtuWindow, pre, hcm] using And.intro one many, rfl⟩
      · have notSyn : row.incarnation.state ≠ .SynReceived := fun h => pre (Or.inl h)
        have acknowledged : row.incarnation.send.una ≠ row.incarnation.send.iss :=
          fun h => pre (Or.inr h)
        have hrun : pathMtuLower row pmss smss mss ow = ok { row with
            owes := ow,
            incarnation.agreed := { row.agreed with send_mss := smss },
            incarnation.congestion := { row.congestion with mss := mss },
            incarnation.send_cold := { row.send_cold with path_mss := pmss } } := by
          cases state : row.incarnation.state <;>
            simp_all [pathMtuLower, conn.Conn.send]
        rw [hrun]
        exact ⟨_, rfl, pmss, smss, mss, ow, pathRead, sendRead, mssReadback,
          hsm_le, Nat.le_of_lt hcm, fun _ => hsm_le_mss, sameMss, how_m,
          by simp [PathMtuWindow, pre], rfl⟩
    · simp only [hcm, ↓reduceIte]
      refine ⟨_, rfl, pmss, smss, row.congestion.mss, ow, pathRead, sendRead, ?_,
        hsm_le, Nat.le_refl _, fun hle => Nat.le_trans hsm_le hle, ?_, how_m,
        by simp [PathMtuWindow], rfl⟩
      · rw [← mssRead, Nat.min_eq_left (Nat.le_of_not_gt hcm)]
      · intro same
        simp [smss, same, hcm]
  have roomRead (reported : U32) : (core.convert.num.FromU64U32.from reported).val = reported.val := by
    change (BitVec.setWidth 64 reported.bv).toNat = reported.val
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  have finish : ∀ (ip opt : U64),
      ip.val ≤ 40 → opt.val ≤ 12 → ip.val + 48 ≤ mtu.val →
      (mtu = 0#u32 → quotedNetworkIpv6 row.ends.network = true) →
      ∃ row',
        (do
          let room ← lift (core.convert.num.FromU64U32.from mtu)
          let i ← ip + 20#u64
          let i1 ← i + opt
          if room <= i1 then ok row
          else
            let i2 ← room - ip
            let raw_mss ← i2 - 20#u64
            let i3 ←
              if raw_mss < row.send_cold.path_mss
              then ok raw_mss
              else ok row.send_cold.path_mss
            let mss ← raw_mss - opt
            let (i4, b) ←
              if mss < row.agreed.send_mss
              then ok (mss, true)
              else ok (row.agreed.send_mss, row.owes)
            if mss < row.congestion.mss
            then pathMtuLower row i3 i4 mss b
            else ok { row with
              owes := b,
              incarnation.agreed := { row.agreed with send_mss := i4 },
              incarnation.send_cold := { row.send_cold with path_mss := i3 } }) = ok row' ∧
        ((row' = row ∧ pathMtuReject row.ends.network mtu quoted_total_len) ∨
      ∃ reported : U32, (mtu ≠ 0#u32 → reported = mtu) ∧
          ip.val + 48 ≤ reported.val ∧ PathMtuWrite row row' reported.val ip.val opt.val ∧
          (mtu = 0#u32 → quotedNetworkIpv6 row.ends.network = false →
            quoted_total_len ≠ 0#u16 ∧
            icmp.plateau_below (legacyPathMtuInput row quoted_total_len quoted_ihl_bytes) = ok reported)) := by
    intro ip opt hip hopt floor explicit
    simp only [lift, bind_ok]
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := ip) (y := 20#u64) (by scalar_tac))
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := opt) (by scalar_tac))
    rw [hi, bind_ok, hi1, bind_ok]
    by_cases hrm : core.convert.num.FromU64U32.from mtu <= i1
    · have small : (core.convert.num.FromU64U32.from mtu).val ≤ i1.val := hrm
      rw [roomRead] at small
      have twenty : (20#u64 : U64).val = 20 := rfl
      omega
    · simp only [hrm, ↓reduceIte]
      have hgt : ip.val + 20 + opt.val < (core.convert.num.FromU64U32.from mtu).val := by
        have : ¬ (core.convert.num.FromU64U32.from mtu).val ≤ i1.val := hrm
        have h20 : (20#u64 : U64).val = 20 := rfl; omega
      obtain ⟨row', hok, hpost⟩ := finish_tail (core.convert.num.FromU64U32.from mtu) ip opt hip hopt hgt
      rw [roomRead] at hpost
      refine ⟨row', hok, Or.inr ⟨mtu, fun _ => rfl, floor, hpost, ?_⟩⟩
      intro zero v4
      exact Bool.noConfusion ((explicit zero).symm.trans v4)
  have floor4 (reported : U32) (h : ¬ reported < icmp.MTU_MIN_V4) : 20 + 48 ≤ reported.val := by
    change ¬ reported.val < icmp.MTU_MIN_V4.val at h
    rw [show icmp.MTU_MIN_V4.val = 68 by unfold icmp.MTU_MIN_V4; decide] at h
    omega
  have floor6 (reported : U32) (h : ¬ reported < icmp.MTU_MIN_V6) : 40 + 48 ≤ reported.val := by
    change ¬ reported.val < icmp.MTU_MIN_V6.val at h
    rw [show icmp.MTU_MIN_V6.val = 1280 by unfold icmp.MTU_MIN_V6; decide] at h
    omega
  have hnorm : ∀ (n : fictionet_proto_tcp.segment.Network) (s : conn.Stamps),
      row.ends.network = n → row.agreed.stamps = s →
      ({ row with incarnation.ends := { row.ends with network := n }, incarnation.agreed := { row.agreed with stamps := s } } : conn.Conn B E) = row ∧
      (∀ b i4 i3, ({ row with
          owes := b, incarnation.ends := { row.ends with network := n },
          incarnation.agreed := { row.agreed with send_mss := i4, stamps := s },
          incarnation.send_cold := { row.send_cold with path_mss := i3 } } : conn.Conn B E) =
        { row with
          owes := b, incarnation.agreed := { row.agreed with send_mss := i4 },
          incarnation.send_cold := { row.send_cold with path_mss := i3 } }) ∧
      (∀ st b i4 cg i3, ({ row with
          owes := b, incarnation.state := st, incarnation.ends := { row.ends with network := n },
          incarnation.agreed := { row.agreed with send_mss := i4, stamps := s },
          incarnation.congestion := cg,
          incarnation.send_cold := { row.send_cold with path_mss := i3 } } : conn.Conn B E) =
        { row with
          owes := b, incarnation.state := st,
          incarnation.agreed := { row.agreed with send_mss := i4 },
          incarnation.congestion := cg,
          incarnation.send_cold := { row.send_cold with path_mss := i3 } }) := by
    intro n s hn hs
    subst hn
    subst hs
    exact ⟨rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  cases hn : row.ends.network with
  | V6 a b =>
    cases hs : row.agreed.stamps with
    | Off =>
      obtain ⟨h1, h2, h4⟩ := hnorm (.V6 a b) .Off hn hs
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, h1, h2, h4]
      by_cases hfl : mtu < icmp.MTU_MIN_V6
      · simp only [hfl, ↓reduceIte]
        exact ⟨row, rfl, Or.inl ⟨rfl, by simp [pathMtuReject, hn, quotedNetworkIpv6, hfl]⟩⟩
      · simp only [hfl, ↓reduceIte]
        obtain ⟨row', hok, hpost⟩ :=
          finish 40#u64 0#u64 (by decide) (by decide) (floor6 mtu hfl) (by intro _; rw [hn]; rfl)
        exact ⟨row', hok, by simpa [hn] using hpost⟩
    | On =>
      obtain ⟨h1, h2, h4⟩ := hnorm (.V6 a b) .On hn hs
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, h1, h2, h4]
      by_cases hfl : mtu < icmp.MTU_MIN_V6
      · simp only [hfl, ↓reduceIte]
        exact ⟨row, rfl, Or.inl ⟨rfl, by simp [pathMtuReject, hn, quotedNetworkIpv6, hfl]⟩⟩
      · simp only [hfl, ↓reduceIte]
        obtain ⟨row', hok, hpost⟩ :=
          finish 40#u64 arrive.TIMESTAMPS_LEN (by decide) (by simp [arrive.TIMESTAMPS_LEN]) (floor6 mtu hfl) (by intro _; rw [hn]; rfl)
        exact ⟨row', hok, by simpa [arrive.TIMESTAMPS_LEN, hn] using hpost⟩
  | V4 a b =>
    cases hs : row.agreed.stamps with
    | Off =>
      obtain ⟨h1, h2, h4⟩ := hnorm (.V4 a b) .Off hn hs
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, h1, h2, h4]
      by_cases hm0 : mtu = 0#u32
      · simp only [hm0, ↓reduceIte]
        by_cases hq0 : quoted_total_len = 0#u16
        · simp only [hq0, ↓reduceIte]
          exact ⟨row, rfl, Or.inl ⟨rfl, by simp [pathMtuReject, hn, quotedNetworkIpv6, hm0, hq0]⟩⟩
        · simp only [hq0, ↓reduceIte, lift, bind_ok]
          obtain ⟨cur_raw, hcr, -⟩ := min64_spec row.send_cold.path_mss (core.num.U64.saturating_add row.agreed.send_mss 0#u64)
          rw [hcr, bind_ok]
          obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := 20#u64) (y := 20#u64) (by scalar_tac))
          rw [hi1, bind_ok]
          let total := core.convert.num.FromU64U16.from quoted_total_len
          let cur_pmtu := core.num.U64.saturating_add cur_raw i1
          let corrected := if total >= cur_pmtu then core.num.U64.saturating_sub total (core.convert.num.FromU64U16.from quoted_ihl_bytes) else total
          have hcorr : (if total >= cur_pmtu then ok (core.num.U64.saturating_sub total (core.convert.num.FromU64U16.from quoted_ihl_bytes)) else ok total) = ok corrected := by
            dsimp only [corrected]; split <;> rfl
          rw [hcorr, bind_ok]
          obtain ⟨rep, hrep⟩ := plateau_below_spec corrected
          rw [hrep, bind_ok]
          by_cases hfl : rep < icmp.MTU_MIN_V4
          · have below : rep.val < icmp.MTU_MIN_V4.val := hfl
            have floor := plateau_below_at_least_floor hrep
            rw [show icmp.MTU_MIN_V4.val = 68 by unfold icmp.MTU_MIN_V4; decide] at below
            omega
          · simp only [hfl, ↓reduceIte]
            obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := i1) (y := 0#u64) (by scalar_tac))
            rw [hi2, bind_ok]
            by_cases hrm : core.convert.num.FromU64U32.from rep <= i2
            · have small : (core.convert.num.FromU64U32.from rep).val ≤ i2.val := hrm
              rw [roomRead] at small
              have floor := floor4 rep hfl
              scalar_tac
            · simp only [hrm, ↓reduceIte]
              have hgt : (20#u64 : U64).val + 20 + (0#u64 : U64).val < (core.convert.num.FromU64U32.from rep).val := by
                have : ¬ (core.convert.num.FromU64U32.from rep).val ≤ i2.val := hrm; scalar_tac
              obtain ⟨row', hok, hpost⟩ := finish_tail (core.convert.num.FromU64U32.from rep) 20#u64 0#u64 (by decide) (by decide) hgt
              rw [roomRead] at hpost
              have headerSum : i1 = 40#u64 := by apply UScalar.eq_of_val_eq; scalar_tac
              have selected : legacyPathMtuInput row quoted_total_len quoted_ihl_bytes = corrected := by
                unfold legacyPathMtuInput
                rw [hs]
                simp only [corrected, total, cur_pmtu, min64_readback _ _ _ hcr, headerSum]
              refine ⟨row', hok, Or.inr ⟨rep, fun nonzero => (nonzero rfl).elim, floor4 rep hfl, hpost, ?_⟩⟩
              intro _ _
              rw [selected]
              exact ⟨hq0, hrep⟩
      · simp only [hm0, ↓reduceIte]
        by_cases hfl : mtu < icmp.MTU_MIN_V4
        · simp only [hfl, ↓reduceIte]
          exact ⟨row, rfl, Or.inl ⟨rfl, by simp [pathMtuReject, hn, quotedNetworkIpv6, hm0, hfl]⟩⟩
        · simp only [hfl, ↓reduceIte]
          obtain ⟨row', hok, hpost⟩ :=
            finish 20#u64 0#u64 (by decide) (by decide) (floor4 mtu hfl) (fun zero => (hm0 zero).elim)
          exact ⟨row', hok, by simpa [hn, hm0] using hpost⟩
    | On =>
      obtain ⟨h1, h2, h4⟩ := hnorm (.V4 a b) .On hn hs
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, h1, h2, h4]
      by_cases hm0 : mtu = 0#u32
      · simp only [hm0, ↓reduceIte]
        by_cases hq0 : quoted_total_len = 0#u16
        · simp only [hq0, ↓reduceIte]
          exact ⟨row, rfl, Or.inl ⟨rfl, by simp [pathMtuReject, hn, quotedNetworkIpv6, hm0, hq0]⟩⟩
        · simp only [hq0, ↓reduceIte, lift, bind_ok]
          obtain ⟨cur_raw, hcr, -⟩ := min64_spec row.send_cold.path_mss (core.num.U64.saturating_add row.agreed.send_mss arrive.TIMESTAMPS_LEN)
          rw [hcr, bind_ok]
          obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := 20#u64) (y := 20#u64) (by scalar_tac))
          rw [hi1, bind_ok]
          let total := core.convert.num.FromU64U16.from quoted_total_len
          let cur_pmtu := core.num.U64.saturating_add cur_raw i1
          let corrected := if total >= cur_pmtu then core.num.U64.saturating_sub total (core.convert.num.FromU64U16.from quoted_ihl_bytes) else total
          have hcorr : (if total >= cur_pmtu then ok (core.num.U64.saturating_sub total (core.convert.num.FromU64U16.from quoted_ihl_bytes)) else ok total) = ok corrected := by
            dsimp only [corrected]; split <;> rfl
          rw [hcorr, bind_ok]
          obtain ⟨rep, hrep⟩ := plateau_below_spec corrected
          rw [hrep, bind_ok]
          by_cases hfl : rep < icmp.MTU_MIN_V4
          · have below : rep.val < icmp.MTU_MIN_V4.val := hfl
            have floor := plateau_below_at_least_floor hrep
            rw [show icmp.MTU_MIN_V4.val = 68 by unfold icmp.MTU_MIN_V4; decide] at below
            omega
          · simp only [hfl, ↓reduceIte]
            obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := i1) (y := arrive.TIMESTAMPS_LEN) (by simp [arrive.TIMESTAMPS_LEN]; scalar_tac))
            rw [hi2, bind_ok]
            by_cases hrm : core.convert.num.FromU64U32.from rep <= i2
            · have small : (core.convert.num.FromU64U32.from rep).val ≤ i2.val := hrm
              rw [roomRead] at small
              have floor := floor4 rep hfl
              have h20 : (20#u64 : U64).val = 20 := rfl
              have h12 : (12#u64 : U64).val = 12 := rfl
              simp only [arrive.TIMESTAMPS_LEN] at hi2v
              omega
            · simp only [hrm, ↓reduceIte]
              have hgt : (20#u64 : U64).val + 20 + arrive.TIMESTAMPS_LEN.val < (core.convert.num.FromU64U32.from rep).val := by
                have : ¬ (core.convert.num.FromU64U32.from rep).val ≤ i2.val := hrm
                have h20 : (20#u64 : U64).val = 20 := rfl
                simp only [arrive.TIMESTAMPS_LEN] at hi2v ⊢
                omega
              obtain ⟨row', hok, hpost⟩ := finish_tail (core.convert.num.FromU64U32.from rep) 20#u64 arrive.TIMESTAMPS_LEN (by decide) (by simp [arrive.TIMESTAMPS_LEN]) hgt
              rw [roomRead] at hpost
              have headerSum : i1 = 40#u64 := by
                apply UScalar.eq_of_val_eq
                have h20 : (20#u64 : U64).val = 20 := rfl
                have h40 : (40#u64 : U64).val = 40 := rfl
                omega
              have selected : legacyPathMtuInput row quoted_total_len quoted_ihl_bytes = corrected := by
                unfold legacyPathMtuInput
                rw [hs]
                simp only [corrected, total, cur_pmtu, min64_readback _ _ _ hcr, headerSum]
              refine ⟨row', hok, Or.inr ⟨rep, fun nonzero => (nonzero rfl).elim, floor4 rep hfl, (by simpa [arrive.TIMESTAMPS_LEN] using hpost), ?_⟩⟩
              intro _ _
              rw [selected]
              exact ⟨hq0, hrep⟩
      · simp only [hm0, ↓reduceIte]
        by_cases hfl : mtu < icmp.MTU_MIN_V4
        · simp only [hfl, ↓reduceIte]
          exact ⟨row, rfl, Or.inl ⟨rfl, by simp [pathMtuReject, hn, quotedNetworkIpv6, hm0, hfl]⟩⟩
        · simp only [hfl, ↓reduceIte]
          obtain ⟨row', hok, hpost⟩ :=
            finish 20#u64 arrive.TIMESTAMPS_LEN (by decide) (by simp [arrive.TIMESTAMPS_LEN]) (floor4 mtu hfl) (fun zero => (hm0 zero).elim)
          exact ⟨row', hok, by simpa [arrive.TIMESTAMPS_LEN, hn, hm0] using hpost⟩

/-- A report below the family floor preserves the whole native row. -/
theorem path_mtu_below_floor {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (mtu : U32) (total ihl : U16)
    (below : if quotedNetworkIpv6 row.ends.network then mtu < icmp.MTU_MIN_V6
      else mtu ≠ 0#u32 ∧ mtu < icmp.MTU_MIN_V4) :
    icmp.Conn.path_mtu bR bM eR eM row mtu total ihl = ok row := by
  have normalize (network : fictionet_proto_tcp.segment.Network) (stamps : conn.Stamps)
      (net : row.ends.network = network) (ts : row.agreed.stamps = stamps) :
      ({ row with incarnation.ends := { row.ends with network := network }, incarnation.agreed := { row.agreed with stamps := stamps } } : conn.Conn B E) = row := by
    subst net
    subst ts
    rfl
  unfold icmp.Conn.path_mtu
  cases family : row.ends.network with
  | V6 src dst =>
    have small : mtu < icmp.MTU_MIN_V6 := by simpa only [family, quotedNetworkIpv6, ↓reduceIte] using below
    cases stamps : row.agreed.stamps <;>
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, small, normalize _ _ family stamps]
  | V4 src dst =>
    have rejected : mtu ≠ 0#u32 ∧ mtu < icmp.MTU_MIN_V4 := by
      simpa only [family, quotedNetworkIpv6, Bool.false_eq_true, ↓reduceIte] using below
    cases stamps : row.agreed.stamps <;>
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
        rejected.1, rejected.2, normalize _ _ family stamps]

/-- Read the selected limit and all three MSS values from the native MTU write. -/
theorem path_mtu_exact_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (mtu : U32) (quoted_total_len quoted_ihl_bytes : U16) :
    ∃ row', icmp.Conn.path_mtu bR bM eR eM row mtu quoted_total_len quoted_ihl_bytes = ok row' ∧
      (row' = row ∨ ∃ reported : U32, (mtu ≠ 0#u32 → reported = mtu) ∧
        PathMtuWrite row row' reported.val
          (match row.ends.network with | .V4 _ _ => 20 | .V6 _ _ => 40)
          (match row.agreed.stamps with | .Off => 0 | .On => 12)) := by
  obtain ⟨after, run, unchanged | ⟨reported, chosen, _, write, _⟩⟩ :=
    path_mtu_exact_with_floor bR bM eR eM row mtu quoted_total_len quoted_ihl_bytes
  · exact ⟨after, run, Or.inl unchanged.1⟩
  · exact ⟨after, run, Or.inr ⟨reported, chosen, write⟩⟩

/-- A native IPv4 zero-MTU write uses the plateau selected after quote correction. -/
theorem path_mtu_legacy_plateau {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row after : conn.Conn B E} {total ihl : U16}
    (ipv4 : quotedNetworkIpv6 row.ends.network = false)
    (run : icmp.Conn.path_mtu bR bM eR eM row 0#u32 total ihl = ok after) :
    after = row ∨ ∃ reported : U32, total ≠ 0#u16 ∧
      icmp.plateau_below (legacyPathMtuInput row total ihl) = ok reported ∧
      68 ≤ reported.val ∧ PathMtuWrite row after reported.val 20
        (match row.agreed.stamps with | .Off => 0 | .On => 12) := by
  obtain ⟨observed, native, result⟩ := path_mtu_exact_with_floor bR bM eR eM row 0#u32 total ihl
  have same := TcpLayerScoreboard.ok_inj (native.symm.trans run)
  subst observed
  rcases result with unchanged | ⟨reported, _, floor, write, read⟩
  · exact Or.inl unchanged.1
  · obtain ⟨positive, selected⟩ := read rfl ipv4
    cases family : row.ends.network with
    | V4 _ _ =>
      exact Or.inr ⟨reported, positive, selected, by simpa [family] using floor, by simpa [family] using write⟩
    | V6 _ _ => simp [family, quotedNetworkIpv6] at ipv4

/-- A nonempty IPv4 legacy quote selects a plateau and writes its path bounds. -/
theorem path_mtu_legacy_write_of_nonzero {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row after : conn.Conn B E} {total ihl : U16}
    (ipv4 : quotedNetworkIpv6 row.ends.network = false)
    (nonzero : total ≠ 0#u16)
    (run : icmp.Conn.path_mtu bR bM eR eM row 0#u32 total ihl = ok after) :
    ∃ reported : U32, icmp.plateau_below (legacyPathMtuInput row total ihl) = ok reported ∧
      68 ≤ reported.val ∧ PathMtuWrite row after reported.val 20
        (match row.agreed.stamps with | .Off => 0 | .On => 12) := by
  obtain ⟨observed, native, result⟩ := path_mtu_exact_with_floor bR bM eR eM row 0#u32 total ihl
  have same := TcpLayerScoreboard.ok_inj (native.symm.trans run)
  subst observed
  rcases result with ⟨_, rejected⟩ | ⟨reported, _, floor, write, read⟩
  · exact False.elim (nonzero (by simpa [pathMtuReject, ipv4] using rejected))
  · obtain ⟨_, selected⟩ := read rfl ipv4
    cases family : row.ends.network with
    | V4 _ _ => exact ⟨reported, selected, by simpa [family] using floor, by simpa [family] using write⟩
    | V6 _ _ => simp [family, quotedNetworkIpv6] at ipv4

/-- An explicit MTU at or above the family floor writes its path bounds. -/
theorem path_mtu_explicit_write_of_ge_floor {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row after : conn.Conn B E} {mtu : U32} {total ihl : U16}
    (floor : (if quotedNetworkIpv6 row.ends.network then 1280 else 68) ≤ mtu.val)
    (run : icmp.Conn.path_mtu bR bM eR eM row mtu total ihl = ok after) :
    PathMtuWrite row after mtu.val (match row.ends.network with | .V4 _ _ => 20 | .V6 _ _ => 40)
      (match row.agreed.stamps with | .Off => 0 | .On => 12) := by
  have nonzero : mtu ≠ 0#u32 := by
    intro zero
    rw [zero] at floor
    split at floor <;> scalar_tac
  obtain ⟨observed, native, result⟩ := path_mtu_exact_with_floor bR bM eR eM row mtu total ihl
  have same := TcpLayerScoreboard.ok_inj (native.symm.trans run)
  subst observed
  rcases result with ⟨_, rejected⟩ | ⟨reported, chosen, _, write, _⟩
  · unfold pathMtuReject at rejected
    split at rejected <;> rename_i version
    · simp only [version, ↓reduceIte] at floor
      change mtu.val < icmp.MTU_MIN_V6.val at rejected
      rw [show icmp.MTU_MIN_V6.val = 1280 by unfold icmp.MTU_MIN_V6; decide] at rejected
      omega
    · simp only [version, Bool.false_eq_true, ↓reduceIte, nonzero] at floor rejected
      change mtu.val < icmp.MTU_MIN_V4.val at rejected
      rw [show icmp.MTU_MIN_V4.val = 68 by unfold icmp.MTU_MIN_V4; decide] at rejected
      omega
  · obtain rfl := chosen nonzero
    exact write

#print axioms path_mtu_legacy_write_of_nonzero
#print axioms path_mtu_explicit_write_of_ge_floor

/-- The native path MTU writer preserves room for the largest supported
Timestamp option when the row already has that room. -/
theorem path_mtu_preserves_floor {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row row' : conn.Conn B E} (mtu : U32) (quoted_total_len quoted_ihl_bytes : U16)
    (h : icmp.Conn.path_mtu bR bM eR eM row mtu quoted_total_len quoted_ihl_bytes = ok row')
    (floor : 12 < row.send_cold.path_mss.val) : 12 < row'.send_cold.path_mss.val := by
  obtain ⟨after, run, outcome⟩ :=
    path_mtu_exact_with_floor bR bM eR eM row mtu quoted_total_len quoted_ihl_bytes
  rw [h] at run
  obtain rfl := TcpLayerArrive.ok_inj run
  rcases outcome with unchanged | ⟨reported, _, room, write, _⟩
  · rwa [unchanged.1]
  · obtain ⟨pmss, _, _, _, path, _, _, _, _, _, _, _, _, shape⟩ := write
    rw [shape]
    change 12 < pmss.val
    rw [path]
    omega

#print axioms path_mtu_preserves_floor

/-- A path-limit reduction caps SMSS while preserving the prior handshake and route observations. -/
theorem smssCap_append_icmp_path_reduction {M : Type} (cfg : LocalConfig) (net : Network)
    (a : Agreed) (tr : List (Entry M)) (t limit : Nat) (ie : IcmpError M) :
    smssCap cfg net a (tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)]) =
      min (smssCap cfg net a tr)
        (limit - (fixedHeaderLen + (if tsOkNow a (proj tr) then 12 else 0)) - routeOptionFloor net tr) := by
  let reduction : Event := .pathMtuReduced t limit
  have projected :
      proj (tr ++ [.icmp t ie, .wire reduction]) = proj tr ++ [reduction] := by
    unfold proj
    rw [List.filterMap_append]
    rfl
  have rx : rxs (proj tr ++ [reduction]) = rxs (proj tr) := by
    simp [rxs, reduction, List.filterMap_append, Event.rx?]
  have tx : txs (proj tr ++ [reduction]) = txs (proj tr) := by
    simp [txs, reduction, List.filterMap_append, Event.tx?]
  have peers : peerSyns (proj tr ++ [reduction]) = peerSyns (proj tr) := by
    simp [peerSyns, rx, TcpLayerTopHandshakeReclaim.withPrefix_snoc, reduction,
      List.findSome?_append]
  have stamps : tsOkNow a (proj tr ++ [reduction]) = tsOkNow a (proj tr) := by
    simp [tsOkNow, handshakeSeen, peerSyn, ourSyns, rx, tx, peers]
  have sendMss : sendMssNow net.version a (proj tr ++ [reduction]) =
      sendMssNow net.version a (proj tr) := by
    simp [sendMssNow, peerSyn, rx]
  have route : routeOptionFloor net (tr ++ [.icmp t ie, .wire reduction]) = routeOptionFloor net tr := by
    simp [routeOptionFloor, userRoute, returnRoutes, lastCall_append, lastCall, List.filterMap_append]
  change smssCap cfg net a (tr ++ [.icmp t ie, .wire reduction]) = _
  unfold smssCap
  rw [projected, sendMss, stamps, route]
  simp only [pathLimit, List.foldl_append, List.foldl_cons, List.foldl_nil, reduction, effSndMss]
  omega

/-- Read the congestion record bound after a native MTU reduction on a route without options. -/
theorem PathMtuWrite.congestion_le_smssCap {B E M : Type} {row after : conn.Conn B E}
    {room ip options : Nat} (write : PathMtuWrite row after room ip options)
    (cfg : LocalConfig) (net : Network) (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (ie : IcmpError M)
    (oldCap : row.congestion.mss.val ≤ smssCap cfg net a tr)
    (optionBytes : options = if tsOkNow a (proj tr) then 12 else 0)
    (route : routeOptionFloor net tr = 0) :
    after.congestion.mss.val ≤
      smssCap cfg net a (tr ++ [.icmp t ie, .wire (.pathMtuReduced t (room - ip))]) := by
  obtain ⟨_, _, cmss, _, _, _, readMss, _, _, _, _, _, _, shape⟩ := write
  rw [smssCap_append_icmp_path_reduction, shape]
  change cmss.val ≤ _
  rw [readMss, optionBytes, route, Nat.sub_zero, fixedHeaderLen]
  omega

theorem path_mtu_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (mtu : U32) (quoted_total_len quoted_ihl_bytes : U16) :
    ∃ row', icmp.Conn.path_mtu bR bM eR eM row mtu quoted_total_len quoted_ihl_bytes = ok row' ∧
      (row' = row ∨
       ∃ pmss smss cmss cwnd : U64, ∃ ow : Bool,
         smss.val ≤ row.agreed.send_mss.val ∧
         cmss.val ≤ row.congestion.mss.val ∧
         (row.agreed.send_mss.val ≤ row.congestion.mss.val → smss.val ≤ cmss.val) ∧
         (row.agreed.send_mss = row.congestion.mss → smss = cmss) ∧
         (row.owes = true → ow = true) ∧
         row' = { row with
           owes := ow,
           incarnation.agreed := { row.agreed with send_mss := smss },
           incarnation.congestion := { row.congestion with mss := cmss, cwnd := cwnd },
           incarnation.send_cold := { row.send_cold with path_mss := pmss } }) := by
  obtain ⟨after, run, unchanged | ⟨_, _, update⟩⟩ :=
    path_mtu_exact_spec bR bM eR eM row mtu quoted_total_len quoted_ihl_bytes
  · exact ⟨after, run, Or.inl unchanged⟩
  · obtain ⟨pmss, smss, cmss, owes, _, _, _, send, cong, bound, equal, owed, _, rowEq⟩ := update
    exact ⟨after, run, Or.inr ⟨pmss, smss, cmss, after.congestion.cwnd, owes, send, cong, bound, equal, owed, rowEq⟩⟩

theorem icmp_reading_spec (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) :
    ∃ said, icmp.reading msg v6 = ok said ∧
      (said ≠ .Quench → !( !v6 && msg.kind.val == 4 ) = true) ∧
      (said = .Hard →
        (v6 = false ∧ msg.kind.val = 3 ∧ (msg.code.val = 2 ∨ msg.code.val = 3)) ∨
        (v6 = true ∧ msg.kind.val = 1 ∧ (msg.code.val = 1 ∨ msg.code.val = 4))) ∧
      (∀ mtu, said = .TooBig mtu →
        (v6 = true ∧ msg.kind.val = 2) ∨
        (v6 = false ∧ msg.kind.val = 3 ∧ msg.code.val = 4)) := by
  unfold icmp.reading
  cases v6 with
  | true =>
    simp only [↓reduceIte]
    by_cases hk : msg.kind = 2#u8
    · simp only [hk, ↓reduceIte]
      obtain ⟨r0, hr0, -⟩ := ok_of_spec (Array.index_usize_spec msg.rest 0#usize (by simp))
      obtain ⟨r1, hr1, -⟩ := ok_of_spec (Array.index_usize_spec msg.rest 1#usize (by simp))
      obtain ⟨r2, hr2, -⟩ := ok_of_spec (Array.index_usize_spec msg.rest 2#usize (by simp))
      obtain ⟨r3, hr3, -⟩ := ok_of_spec (Array.index_usize_spec msg.rest 3#usize (by simp))
      obtain ⟨i2, hi2, -, -⟩ := ok_of_spec (UScalar.ShiftLeft_IScalar_spec (UScalar.cast .U32 r0) 24#i32 (UScalar.size .U32) (by decide) (by decide) rfl)
      obtain ⟨i5, hi5, -, -⟩ := ok_of_spec (UScalar.ShiftLeft_IScalar_spec (UScalar.cast .U32 r1) 16#i32 (UScalar.size .U32) (by decide) (by decide) rfl)
      obtain ⟨i9, hi9, -, -⟩ := ok_of_spec (UScalar.ShiftLeft_IScalar_spec (UScalar.cast .U32 r2) 8#i32 (UScalar.size .U32) (by decide) (by decide) rfl)
      simp only [hr0, hr1, hr2, hr3, hi2, hi5, hi9, lift, bind_ok]
      exact ⟨_, rfl, (fun _ => rfl), (fun h => by cases h), (fun _ _ => Or.inl ⟨trivial, by simp [hk]⟩)⟩
    · simp only [hk, ↓reduceIte]
      by_cases hk1 : msg.kind = 1#u8
      · simp only [hk1, ↓reduceIte]
        by_cases hc14 : (msg.code = 1#u8) || (msg.code = 4#u8)
        · simp only [hc14, ↓reduceIte]
          refine ⟨.Hard, rfl, (fun _ => rfl), (fun _ => Or.inr ⟨trivial, by simp [hk1], ?_⟩), (fun _ h => by cases h)⟩
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hc14
          rcases hc14 with h | h <;> simp [h]
        · simp only [hc14, ↓reduceIte]
          exact ⟨.Soft, rfl, (fun _ => rfl), (fun h => by cases h), (fun _ h => by cases h)⟩
      · simp only [hk1, ↓reduceIte]
        exact ⟨.Soft, rfl, (fun _ => rfl), (fun h => by cases h), (fun _ h => by cases h)⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hk4 : msg.kind = 4#u8
    · simp only [hk4, ↓reduceIte]
      exact ⟨.Quench, rfl, (fun h => absurd rfl h), (fun h => by cases h), (fun _ h => by cases h)⟩
    · have hk4v : msg.kind.val ≠ 4 := fun hv => hk4 (UScalar.eq_of_val_eq hv)
      simp only [hk4, ↓reduceIte]
      by_cases hk3 : msg.kind = 3#u8
      · simp only [hk3, ↓reduceIte]
        by_cases hc4 : msg.code = 4#u8
        · simp only [hc4, ↓reduceIte]
          obtain ⟨r2, hr2, -⟩ := ok_of_spec (Array.index_usize_spec msg.rest 2#usize (by simp))
          obtain ⟨r3, hr3, -⟩ := ok_of_spec (Array.index_usize_spec msg.rest 3#usize (by simp))
          obtain ⟨i2, hi2, -, -⟩ := ok_of_spec (UScalar.ShiftLeft_IScalar_spec (UScalar.cast .U32 r2) 8#i32 (UScalar.size .U32) (by decide) (by decide) rfl)
          simp only [hr2, hr3, hi2, lift, bind_ok]
          exact ⟨_, rfl, (fun _ => by simp [hk4v]), (fun h => by cases h),
            (fun _ _ => Or.inr ⟨trivial, by simp [hk3], by simp [hc4]⟩)⟩
        · simp only [hc4, ↓reduceIte]
          by_cases hc23 : (msg.code = 2#u8) || (msg.code = 3#u8)
          · simp only [hc23, ↓reduceIte]
            refine ⟨.Hard, rfl, (fun _ => by simp [hk4v]), (fun _ => Or.inl ⟨trivial, by simp [hk3], ?_⟩), (fun _ h => by cases h)⟩
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hc23
            rcases hc23 with h | h <;> simp [h]
          · simp only [hc23, ↓reduceIte]
            exact ⟨.Soft, rfl, (fun _ => by simp [hk4v]), (fun h => by cases h), (fun _ h => by cases h)⟩
      · simp only [hk3, ↓reduceIte]
        exact ⟨.Soft, rfl, (fun _ => by simp [hk4v]), (fun h => by cases h), (fun _ h => by cases h)⟩

/-- The MTU in the native reading equals the MTU in the received message. -/
theorem icmp_reading_mtu_wire
    (e : fictionet_interface_datagrams.Errored (Slice U8))
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (mtu : U32)
    (message : fictionet_interface_datagrams.ErroredSharedASliceU8.message e = ok msg)
    (bounds : e.start.val + 8 ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length)
    (reading : icmp.reading msg v6 = ok (.TooBig mtu)) :
    mtu.val = if v6 then be32At (tcpErroredOf e).control.bytes 4
      else be16At (tcpErroredOf e).control.bytes 6 := by
  let rest (i : Nat) := msg.rest.val.getD i 0#u8
  have restIndex (i : Usize) (bound : i.val < 4) :
      Array.index_usize msg.rest i = ok (rest i.val) := by
    obtain ⟨value, read, atIndex⟩ := ok_of_spec
      (Array.index_usize_spec msg.rest i (by simpa using bound))
    rw [read, atIndex]
    unfold rest
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using bound)]
    rfl
  have b0 := errored_message_rest_spec e msg message bounds 0 (by decide)
  have b1 := errored_message_rest_spec e msg message bounds 1 (by decide)
  have b2 := errored_message_rest_spec e msg message bounds 2 (by decide)
  have b3 := errored_message_rest_spec e msg message bounds 3 (by decide)
  have index0 : (0#usize).val = 0 := by decide
  have index1 : (1#usize).val = 1 := by decide
  have index2 : (2#usize).val = 2 := by decide
  have index3 : (3#usize).val = 3 := by decide
  change (rest 0).val = _ at b0
  change (rest 1).val = _ at b1
  change (rest 2).val = _ at b2
  change (rest 3).val = _ at b3
  obtain ⟨said, native, _, _, isMtu⟩ := icmp_reading_spec msg v6
  have kind := isMtu mtu (TcpLayerScoreboard.ok_inj (native.symm.trans reading))
  rcases kind with ⟨rfl, kind⟩ | ⟨rfl, kind, code⟩
  · have kindEq : msg.kind = 2#u8 := UScalar.eq_of_val_eq kind
    unfold icmp.reading at reading
    simp only [kindEq, ↓reduceIte, restIndex 0#usize (by decide), restIndex 1#usize (by decide),
      restIndex 2#usize (by decide), restIndex 3#usize (by decide), lift, bind_ok] at reading
    obtain ⟨decoded, decode, value⟩ := quoted_be32_val (rest 0) (rest 1) (rest 2) (rest 3)
    obtain ⟨high, highRead, -, -⟩ := ok_of_spec
      (UScalar.ShiftLeft_IScalar_spec (UScalar.cast .U32 (rest 0)) 24#i32
        (UScalar.size .U32) (by decide) (by decide) rfl)
    obtain ⟨middle, middleRead, -, -⟩ := ok_of_spec
      (UScalar.ShiftLeft_IScalar_spec (UScalar.cast .U32 (rest 1)) 16#i32
        (UScalar.size .U32) (by decide) (by decide) rfl)
    obtain ⟨low, lowRead, -, -⟩ := ok_of_spec
      (UScalar.ShiftLeft_IScalar_spec (UScalar.cast .U32 (rest 2)) 8#i32
        (UScalar.size .U32) (by decide) (by decide) rfl)
    have fromByte (x : U8) : core.convert.num.FromU32U8.from x = UScalar.cast .U32 x := rfl
    simp only [lift, bind_ok, fromByte, highRead, middleRead, lowRead] at decode
    simp only [index0, index1, index2, index3, highRead, middleRead, lowRead, bind_ok] at reading
    have first := TcpLayerScoreboard.ok_inj decode
    have second : (high ||| middle ||| low ||| UScalar.cast .U32 (rest 3)) = mtu := by
      simpa only [icmp.Reading.TooBig.injEq] using TcpLayerScoreboard.ok_inj reading
    rw [← second, first]
    simpa [be32At, be16At, b0, b1, b2, b3] using value
  · have kindEq : msg.kind = 3#u8 := UScalar.eq_of_val_eq kind
    have codeEq : msg.code = 4#u8 := UScalar.eq_of_val_eq code
    have notQuench : (3#u8) ≠ 4#u8 := by decide
    unfold icmp.reading at reading
    simp only [kindEq, codeEq, notQuench, Bool.false_eq_true, ↓reduceIte, restIndex 2#usize (by decide),
      restIndex 3#usize (by decide), lift, bind_ok] at reading
    obtain ⟨shifted, shiftRead, shiftValue, -⟩ := ok_of_spec
      (UScalar.ShiftLeft_IScalar_spec (UScalar.cast .U32 (rest 2)) 8#i32
        (UScalar.size .U32) (by decide) (by decide) rfl)
    simp only [index2, index3, shiftRead, bind_ok] at reading
    obtain rfl : shifted ||| UScalar.cast .U32 (rest 3) = mtu := by
      simpa only [icmp.Reading.TooBig.injEq] using TcpLayerScoreboard.ok_inj reading
    have castValue (x : U8) : (UScalar.cast .U32 x).val = x.val := by
      change (BitVec.setWidth 32 x.bv).toNat = x.bv.toNat
      rw [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by scalar_tac)
    have shiftedValue : shifted.val = (rest 2).val * 2 ^ 8 := by
      rw [shiftValue, castValue]
      simp only [UScalar.size_def, UScalarTy.numBits, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by scalar_tac)
    rw [UScalar.val_or, shiftedValue, castValue, nat_mul_pow2_or_add (k := 8) (by scalar_tac)]
    simp [be16At, b2, b3]

/-- Match an explicit native MTU reading to the RFC transport limit. -/
theorem icmp_reading_explicit_path_feedback
    (e : fictionet_interface_datagrams.Errored (Slice U8))
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (mtu : U32)
    (a : Agreed) (pre : List Event) (current : Nat)
    (message : fictionet_interface_datagrams.ErroredSharedASliceU8.message e = ok msg)
    (bounds : e.start.val + 8 ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length)
    (reading : icmp.reading msg v6 = ok (.TooBig mtu))
    (version : v6 = (tcpErroredOf e).ipv6)
    (protocol : (tcpErroredOf e).protocol = 6)
    (flight : (tcpErroredOf e).seqInFlight a pre = true)
    (nonzero : v6 = false → mtu.val ≠ 0) :
    (tcpErroredOf e).pathMtuFeedback a pre current =
      if (if v6 then 1280 else 68) ≤ mtu.val ∧ mtu.val - (if v6 then 40 else 20) < current then
        some (.explicit (mtu.val - (if v6 then 40 else 20)))
      else none := by
  have length : 8 ≤ (tcpErroredOf e).control.bytes.length := by
    obtain ⟨header, packet⟩ := bounds
    have valid : e.start.val ≤ e.«end».val ∧ e.«end».val ≤ e.packet.length :=
      ⟨by omega, by simpa [Slice.length] using packet⟩
    unfold tcpErroredOf
    dsimp only
    rw [ite_eq_left valid]
    simp only [tcpOcts, List.length_map, List.slice, List.length_take, List.length_drop]
    exact Nat.le_min.mpr ⟨by omega, by omega⟩
  have wire := icmp_reading_mtu_wire e msg v6 mtu message bounds reading
  obtain ⟨checked, checkedRun, checkedTags⟩ := errored_message_spec e
  have checkedEq : checked = msg := TcpLayerScoreboard.ok_inj (checkedRun.symm.trans message)
  subst checked
  obtain ⟨nativeType, nativeCode⟩ := checkedTags ⟨by have := bounds.1; omega, bounds.2⟩
  obtain ⟨said, native, _, _, isMtu⟩ := icmp_reading_spec msg v6
  have kind := isMtu mtu (TcpLayerScoreboard.ok_inj (native.symm.trans reading))
  rcases kind with ⟨rfl, kind⟩ | ⟨rfl, kind, code⟩
  · have kindEq : (tcpErroredOf e).type = 2 := nativeType.symm.trans kind
    have versionEq := version.symm
    have wireEq : be32At (tcpErroredOf e).control.bytes 4 = mtu.val := wire.symm
    by_cases supported : 1280 ≤ mtu.val <;> by_cases lowers : mtu.val - 40 < current <;>
      simp [IcmpError.pathMtuFeedback, protocol, length, flight, versionEq, kindEq, wireEq,
        guard, Option.bind, supported, lowers]
  · have kindEq : (tcpErroredOf e).type = 3 := nativeType.symm.trans kind
    have codeEq : (tcpErroredOf e).code = 4 := nativeCode.symm.trans code
    have versionEq := version.symm
    have wireEq : be16At (tcpErroredOf e).control.bytes 6 = mtu.val := wire.symm
    have positive := nonzero rfl
    by_cases supported : 68 ≤ mtu.val <;> by_cases lowers : mtu.val - 20 < current <;>
      simp [IcmpError.pathMtuFeedback, protocol, length, flight, versionEq, kindEq, codeEq,
        wireEq, guard, Option.bind, positive, supported, lowers]

/-- A supported explicit reduction follows its quoted ICMP immediately. -/
theorem icmpPathMtuOk_append_explicit_reading {cfg : LocalConfig} {a : Agreed}
    {tr : List (Entry Msg)} (old : IcmpPathMtuOk cfg a tr) (t : Nat)
    (e : fictionet_interface_datagrams.Errored (Slice U8))
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (mtu : U32)
    (message : fictionet_interface_datagrams.ErroredSharedASliceU8.message e = ok msg)
    (bounds : e.start.val + 8 ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length)
    (reading : icmp.reading msg v6 = ok (.TooBig mtu))
    (version : v6 = (tcpErroredOf e).ipv6)
    (protocol : (tcpErroredOf e).protocol = 6)
    (flight : (tcpErroredOf e).seqInFlight a (proj tr) = true)
    (floor : (if v6 then 1280 else 68) ≤ mtu.val)
    (decrease : mtu.val - (if v6 then 40 else 20) <
      pathLimit (cfg.pathVersion (if v6 then .v6 else .v4)) (proj tr)) :
    IcmpPathMtuOk cfg a
      (tr ++ [.icmp t (tcpErroredOf e), .wire (.pathMtuReduced t (mtu.val - (if v6 then 40 else 20)))]) := by
  have nonzero : v6 = false → mtu.val ≠ 0 := by
    intro ipv4
    simp [ipv4] at floor
    omega
  apply icmpPathMtuOk_append_icmp old
  · intro i t' error entry
    cases i <;> cases entry
  · dsimp only
    rw [← version, icmp_reading_explicit_path_feedback e msg v6 mtu a (proj tr) _
      message bounds reading version protocol flight nonzero, ite_eq_left ⟨floor, decrease⟩]
    rfl

/-- A path reduction respects the connection's negotiated fields and its mandatory close rules. -/
theorem pathMtuReduced_eventOk (net : Network) (cfg : LocalConfig) (a : Agreed)
    (p : List Event) (t limit : Nat)
    (agreed : AgreedOk net.version cfg.rcvShiftWanted p a)
    (live : ended p = false)
    (reset : awaitingRstClose p = false)
    (abort : pendingAbort a p = false)
    (lastAck : lastAck a p = true → ourFinAcked a p = false)
    (timeWait : timeWait a p = true → t < twAnchor a p + 2 * mslMs)
    (bound : fixedHeaderLen ≤ limit ∧ limit ≤ maxSegmentLen net) :
    EventOk net cfg a (p, .pathMtuReduced t limit) := by
  let reduction : Event := .pathMtuReduced t limit
  have rx : rxs (p ++ [reduction]) = rxs p := by
    simp [rxs, List.filterMap_append, reduction, Event.rx?]
  have tx : txs (p ++ [reduction]) = txs p := by
    simp [txs, List.filterMap_append, reduction, Event.tx?]
  have ours : ourSyns (p ++ [reduction]) = ourSyns p := by
    simp [ourSyns, tx]
  have peer : peerSyn (p ++ [reduction]) = peerSyn p := by
    simp [peerSyn, rx]
  have peers : peerSyns (p ++ [reduction]) = peerSyns p := by
    simp [peerSyns, rx, TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.findSome?_append, reduction]
  have handshake : handshakeSeen (p ++ [reduction]) = handshakeSeen p := by
    simp [handshakeSeen, peer, ours]
  have crossed : crossingSyns (p ++ [reduction]) = crossingSyns p := by
    simp [crossingSyns, ours, rx]
  have scale : windowScaleSeen (p ++ [reduction]) = windowScaleSeen p := by
    simp [windowScaleSeen, ours, peers]
  have settled : crossingOptionsSettled (p ++ [reduction]) = crossingOptionsSettled p := by
    simp [crossingOptionsSettled, TcpProtoSpec.Progress.crossingAckSeen_snoc_other p reduction rfl rfl,
      ours, peers]
  have agreedAfter : AgreedOk net.version cfg.rcvShiftWanted (p ++ [reduction]) a := by
    unfold AgreedOk at agreed ⊢
    rw [peer, handshake, peers, ours, crossed, scale, settled]
    exact agreed
  refine ⟨agreedAfter, live, fun h => by simp [reset] at h, fun h => by simp [abort] at h,
    fun active acked => by simp [lastAck active] at acked, ?_, bound⟩
  intro active due
  exact (Nat.not_le_of_gt (timeWait active) due).elim

/-- A path reduction leaves the prior packets, clocks and ACK count intact. -/
theorem validTraceUntimed_append_icmp_path_reduction {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {a : Agreed} {tr : List (Entry M)} (t limit : Nat) (ie : IcmpError M)
    (before : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr))
    (time : ∀ ev ∈ proj tr, ev.time ≤ t)
    (next : EventOk net (cfgOf secret) a (proj tr, .pathMtuReduced t limit)) :
    ValidTraceUntimed cfgOf secret net tolPpm a
      (proj (tr ++ [.icmp t ie, .wire (.pathMtuReduced t limit)])) := by
  let p := proj tr
  let reduction : Event := .pathMtuReduced t limit
  change ValidTraceUntimed cfgOf secret net tolPpm a p at before
  have projection : proj (tr ++ [.icmp t ie, .wire reduction]) = p ++ [reduction] := by
    unfold proj p
    rw [List.filterMap_append]
    rfl
  change ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ [.icmp t ie, .wire reduction]))
  rw [projection]
  have rx : rxs (p ++ [reduction]) = rxs p := by
    simp [rxs, List.filterMap_append, reduction, Event.rx?]
  have tx : txs (p ++ [reduction]) = txs p := by
    simp [txs, List.filterMap_append, reduction, Event.tx?]
  have send : sndState a (p ++ [reduction]) = sndState a p := by
    unfold sndState
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append]
    rfl
  have acks : acksSpent a (p ++ [reduction]) = acksSpent a p := by
    unfold acksSpent
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.filter_append]
    simp [reduction]
  obtain ⟨ports, minMms, maxMms, window, minPath, maxPath, times, stamps, isn, ackCount, events⟩ := before
  refine ⟨?_, minMms, maxMms, ?_, minPath, maxPath, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ConnectionPortsOk at ports ⊢
    rw [List.filterMap_append]
    simpa [reduction] using ports
  · rw [send]
    exact window
  · exact TcpLayerTopHandshakeReclaim.timesOk_snoc p reduction times time
  · rw [tx, show bytesSent (p ++ [reduction]) = bytesSent p by unfold bytesSent; rw [tx]]
    exact stamps
  · unfold ourSyns at isn ⊢
    rwa [tx]
  · refine ⟨fun n => ?_, fun pe member => ?_⟩
    · by_cases earlier : n ≤ p.length
      · rw [List.take_append_of_le_length earlier]
        exact ackCount.1 n
      · have through : (p ++ [reduction]).length ≤ n := by
          simp only [List.length_append, List.length_singleton]
          omega
        rw [List.take_of_length_le through, acks, rx]
        simpa only [List.take_length] using ackCount.1 p.length
    · rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.mem_append, List.mem_singleton] at member
      rcases member with member | rfl
      · exact ackCount.2 pe member
      · trivial
  · intro pe member
    rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.mem_append, List.mem_singleton] at member
    rcases member with member | rfl
    · exact events pe member
    · exact next

private theorem pathLimit_le_initial (cfg : LocalConfig) (p : List Event) :
    pathLimit cfg p ≤ cfg.initialPathLimit := by
  unfold pathLimit
  generalize cfg.initialPathLimit = initial
  suffices bound : ∀ (xs : List Event) (acc : Nat), acc ≤ initial →
      List.foldl (fun limit e => match e with
        | .pathMtuReduced _ n => min limit n
        | .pathMtuConfirmed _ n => min initial n
        | _ => limit) acc xs ≤ initial from bound p initial (le_refl _)
  intro xs
  induction xs with
  | nil => exact fun _ h => h
  | cons e tail ih =>
    intro acc h
    rw [List.foldl_cons]
    apply ih
    cases e <;> dsimp only
    all_goals first | exact h | exact (Nat.min_le_left _ _).trans h | exact Nat.min_le_left _ _

/-- An explicit native MTU reduction extends the full endpoint trace. -/
theorem icmp_reading_explicit_reduction_trace {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Msg)}
    {reopened : Bool} (t : Nat) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool) (mtu : U32)
    (before : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (pending : NoPendingEndpointObligations cfg a tr reopened)
    (time : ∀ entry ∈ tr, entry.time ≤ t)
    (message : fictionet_interface_datagrams.ErroredSharedASliceU8.message e = ok msg)
    (bounds : e.start.val + 8 ≤ e.«end».val ∧ e.«end».val ≤ e.packet.val.length)
    (reading : icmp.reading msg v6 = ok (.TooBig mtu))
    (version : v6 = (tcpErroredOf e).ipv6)
    (network : net.version = if v6 then .v6 else .v4)
    (protocol : (tcpErroredOf e).protocol = 6)
    (flight : (tcpErroredOf e).seqInFlight a (proj tr) = true)
    (floor : (if v6 then 1280 else 68) ≤ mtu.val)
    (decrease : mtu.val - (if v6 then 40 else 20) <
      pathLimit ((cfgOf secret).pathVersion net.version) (proj tr))
    (live : ended (proj tr) = false)
    (reset : awaitingRstClose (proj tr) = false)
    (abort : pendingAbort a (proj tr) = false)
    (fin : lastAck a (proj tr) = true → ourFinAcked a (proj tr) = false)
    (tw : timeWait a (proj tr) = true → t < twAnchor a (proj tr) + 2 * mslMs) :
    let limit := mtu.val - (if v6 then 40 else 20)
    let after := tr ++ [.icmp t (tcpErroredOf e), .wire (.pathMtuReduced t limit)]
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a after reopened ∧
      NoPendingEndpointObligations cfg a after reopened := by
  dsimp only
  have valid := before.2.2.2.2.1
  have maxLimit := (pathLimit_le_initial ((cfgOf secret).pathVersion net.version) (proj tr)).trans
    valid.2.2.2.2.2.1
  have minLimit : fixedHeaderLen ≤ mtu.val - (if v6 then 40 else 20) := by
    cases v6 <;> simp only [Bool.false_eq_true, ↓reduceIte, fixedHeaderLen] at floor ⊢ <;> omega
  have next := pathMtuReduced_eventOk net (cfgOf secret) a (proj tr) t
    (mtu.val - (if v6 then 40 else 20))
    (TcpLayerTopHandshakeReclaim.agreedOk_of_validTraceUntimed valid) live reset abort fin tw
    ⟨minLimit, (Nat.le_of_lt decrease).trans maxLimit⟩
  have wire := validTraceUntimed_append_icmp_path_reduction t
    (mtu.val - (if v6 then 40 else 20)) (tcpErroredOf e) valid
    (TcpLayerTopHandshakeReclaim.entry_time_le_of_proj time) next
  have path := icmpPathMtuOk_append_explicit_reading before.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2
    t e msg v6 mtu message bounds reading version protocol flight floor (by rwa [← network])
  have soft : (tcpErroredOf e).soft = false := by
    obtain ⟨checked, checkedRun, checkedTags⟩ := errored_message_spec e
    have checkedEq : checked = msg := TcpLayerScoreboard.ok_inj (checkedRun.symm.trans message)
    subst checked
    obtain ⟨nativeType, nativeCode⟩ := checkedTags ⟨by have := bounds.1; omega, bounds.2⟩
    obtain ⟨said, native, _, _, isMtu⟩ := icmp_reading_spec msg v6
    have kind := isMtu mtu (TcpLayerScoreboard.ok_inj (native.symm.trans reading))
    unfold IcmpError.soft
    rw [← version, ← nativeType, ← nativeCode]
    rcases kind with ⟨rfl, kind⟩ | ⟨rfl, kind, code⟩
    · simp [kind]
    · simp [kind, code]
  exact endpointTraceUntimed_and_noPending_snoc_icmp_path_reduction cfgOf secret net tolPpm cfg a tr
    reopened t _ (tcpErroredOf e) before pending time soft wire path

/-- The native reading separates MTU feedback from other ICMP errors. -/
theorem icmp_reading_not_mtu (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool)
    {said : icmp.Reading} (reading : icmp.reading msg v6 = ok said)
    (other : ∀ mtu, said ≠ .TooBig mtu) :
    (v6 = true → msg.kind.val ≠ 2) ∧
      (v6 = false → ¬ (msg.kind.val = 3 ∧ msg.code.val = 4)) := by
  constructor
  · intro ipv6 kind
    have tag : msg.kind = 2#u8 := UScalar.eq_of_val_eq kind
    unfold icmp.reading at reading
    simp only [ipv6, tag, ↓reduceIte] at reading
    iterate 14
      obtain ⟨_, _, reading⟩ := TcpLayerArrive.bind_ok_inv reading
    exact other _ (TcpLayerArrive.ok_inj reading).symm
  · rintro ipv4 ⟨kind, code⟩
    have tag : msg.kind = 3#u8 := UScalar.eq_of_val_eq kind
    have code' : msg.code = 4#u8 := UScalar.eq_of_val_eq code
    have distinct : (3#u8 : U8) ≠ 4#u8 := by decide
    unfold icmp.reading at reading
    simp only [ipv4, tag, code', distinct, Bool.false_eq_true, ↓reduceIte] at reading
    iterate 6
      obtain ⟨_, _, reading⟩ := TcpLayerArrive.bind_ok_inv reading
    exact other _ (TcpLayerArrive.ok_inj reading).symm

/-- An explicit IPv6 report below the floor or at or above the learned limit gives no feedback. -/
theorem icmpPathMtuFeedback_ipv6_none {M : Type} (ie : IcmpError M)
    (a : Agreed) (pre : List Event) (limit : Nat)
    (ipv6 : ie.ipv6 = true)
    (reject : be32At ie.control.bytes 4 < 1280 ∨ limit ≤ be32At ie.control.bytes 4 - 40) :
    ie.pathMtuFeedback a pre limit = none := by
  rcases reject with small | unchanged
  · simp [IcmpError.pathMtuFeedback, ipv6, Nat.not_le.mpr small, guard, Option.bind]
    repeat' (first | rfl | split)
  · simp [IcmpError.pathMtuFeedback, ipv6, Nat.not_lt.mpr unchanged, guard, Option.bind]
    repeat' (first | rfl | split)

/-- An explicit IPv4 report below the floor or at or above the learned limit gives no feedback. -/
theorem icmpPathMtuFeedback_ipv4_explicit_none {M : Type} (ie : IcmpError M)
    (a : Agreed) (pre : List Event) (limit : Nat)
    (ipv4 : ie.ipv6 = false) (nonzero : be16At ie.control.bytes 6 ≠ 0)
    (reject : be16At ie.control.bytes 6 < 68 ∨ limit ≤ be16At ie.control.bytes 6 - 20) :
    ie.pathMtuFeedback a pre limit = none := by
  rcases reject with small | unchanged
  · simp [IcmpError.pathMtuFeedback, ipv4, nonzero, Nat.not_le.mpr small, guard, Option.bind]
    repeat' (first | rfl | split)
  · simp [IcmpError.pathMtuFeedback, ipv4, nonzero, Nat.not_lt.mpr unchanged, guard, Option.bind]
    repeat' (first | rfl | split)

/-- An IPv4 zero report needs a useful quote and a path above the transport floor. -/
theorem icmpPathMtuFeedback_ipv4_legacy_none {M : Type} (ie : IcmpError M)
    (a : Agreed) (pre : List Event) (limit : Nat)
    (ipv4 : ie.ipv6 = false) (zero : be16At ie.control.bytes 6 = 0)
    (reject : ie.originalHeader.length < 4 ∨ be16At ie.originalHeader 2 = 0 ∨ limit ≤ 48) :
    ie.pathMtuFeedback a pre limit = none := by
  rcases reject with short | empty | floor
  · simp [IcmpError.pathMtuFeedback, ipv4, zero, Nat.not_le.mpr short, guard, Option.bind]
    repeat' (first | rfl | split)
  · simp [IcmpError.pathMtuFeedback, ipv4, zero, empty, guard, Option.bind]
    repeat' (first | rfl | split)
  · simp [IcmpError.pathMtuFeedback, ipv4, zero, Nat.not_lt.mpr floor, guard, Option.bind]
    repeat' (first | rfl | split)

theorem icmpPathMtuFeedback_none_of_non_mtu {M : Type} (ie : IcmpError M)
    (a : Agreed) (pre : List Event) (limit : Nat)
    (ipv6 : ie.ipv6 = true → ie.type ≠ 2)
    (ipv4 : ie.ipv6 = false → ¬ (ie.type = 3 ∧ ie.code = 4)) :
    ie.pathMtuFeedback a pre limit = none := by
  unfold IcmpError.pathMtuFeedback
  cases version : ie.ipv6
  · have notMtu : (ie.type == 3 && ie.code == 4) = false := by
      apply Bool.eq_false_iff.mpr
      intro test
      obtain ⟨kind, code⟩ := (Bool.and_eq_true _ _).mp test
      exact ipv4 version ⟨beq_iff_eq.mp kind, beq_iff_eq.mp code⟩
    simp [version, notMtu, guard, Option.bind]
    split <;> rfl
  · simp [version, ipv6 version, guard, Option.bind]
    split <;> rfl

/-- A hard native reading denotes a hard quote and carries no path MTU feedback. -/
theorem hard_icmp_quote_facts {M : Type} (ie : IcmpError M)
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool)
    (reading : icmp.reading msg v6 = ok .Hard)
    (version : ie.ipv6 = v6) (kind : ie.type = msg.kind.val) (code : ie.code = msg.code.val) :
    ie.hard = true ∧ (ie.ipv6 = true ∨ ie.code ≠ 4) ∧
      ∀ a pre limit, ie.pathMtuFeedback a pre limit = none := by
  obtain ⟨said, hreading, _, hard, _⟩ := icmp_reading_spec msg v6
  have identifies : said = .Hard := TcpLayerArrive.ok_inj (hreading.symm.trans reading)
  rcases hard identifies with ⟨v, k, c | c⟩ | ⟨v, k, c | c⟩ <;>
    refine ⟨by simp [IcmpError.hard, version, kind, code, v, k, c], ?_, ?_⟩
  all_goals first
    | simp [version, code, v, c]
    | intro a pre limit
      apply icmpPathMtuFeedback_none_of_non_mtu <;> simp [version, kind, code, v, k, c]

/-- Appending the typed hard close preserves the current path MTU limits. -/
theorem hard_icmp_close_preserves_path_limits {M : Type} {cfg : LocalConfig} {a : Agreed}
    {pre : List (Entry M)} (t : Nat) (ie : IcmpError M) (passive : Bool)
    (before : IcmpPathMtuOk cfg a pre)
    (feedback : ∀ limit, ie.pathMtuFeedback a (proj pre) limit = none) :
    IcmpPathMtuOk cfg a (pre ++ [.icmp t ie, .wire (.closed t (.hardIcmp passive))]) := by
  apply icmpPathMtuOk_append_icmp before t ie [.wire (.closed t (.hardIcmp passive))]
  · intro i ti err; cases i <;> simp
  · dsimp only
    rw [feedback]
    intro ti limit
    simp

/-- An ordinary native ICMP reading adds no path-MTU reaction. -/
theorem icmpPathMtuOk_append_from_non_mtu_reading {M : Type} {cfg : LocalConfig}
    {a : Agreed} {tr : List (Entry M)} (old : IcmpPathMtuOk cfg a tr)
    (t : Nat) (ie : IcmpError M) (tail : List (Entry M))
    (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool)
    {said : icmp.Reading} (reading : icmp.reading msg v6 = ok said)
    (other : ∀ mtu, said ≠ .TooBig mtu)
    (version : v6 = ie.ipv6) (kind : msg.kind.val = ie.type) (code : msg.code.val = ie.code)
    (notIcmp : ∀ (i ti : Nat) (e : IcmpError M), tail[i]? ≠ some (.icmp ti e))
    (notReduction : ∀ ti limit, tail[0]? ≠ some (.wire (.pathMtuReduced ti limit))) :
    IcmpPathMtuOk cfg a (tr ++ .icmp t ie :: tail) := by
  obtain ⟨ipv6, ipv4⟩ := icmp_reading_not_mtu msg v6 reading other
  have noFeedback : ∀ limit, ie.pathMtuFeedback a (proj tr) limit = none := by
    intro limit
    apply icmpPathMtuFeedback_none_of_non_mtu ie a (proj tr) limit
    · simpa only [← version, ← kind] using ipv6
    · simpa only [← version, ← kind, ← code] using ipv4
  apply icmpPathMtuOk_append_icmp old t ie tail notIcmp
  dsimp only
  rw [noFeedback]
  exact notReduction

theorem icmp_error_with_quote_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (msg : fictionet_interface_datagrams.IcmpMessage)
    (v6 : Bool) (quotedSeq : U32) (total ihl : U16)
    (huna : row.send.una.val < 2 ^ 62) :
    ∃ said eff after,
      icmp.reading msg v6 = ok said ∧
      icmp.Conn.icmp_error_with_quote bR bM eR eM row msg v6 quotedSeq total ihl = ok (eff, after) ∧
      ((eff = .Kept ∧ after = row ∧
          (said = .Quench ∨ ∃ pos, seq.lift_seq row.send.una quotedSeq = ok pos ∧
            (pos < row.send.una ∨ row.send.max ≤ pos))) ∨
       ∃ pos, seq.lift_seq row.send.una quotedSeq = ok pos ∧
         row.send.una ≤ pos ∧ pos < row.send.max ∧
         match said with
         | .Quench => False
         | .Hard | .Soft => (eff, after) = icmpQuoteDisposition row msg v6 said
         | .TooBig mtu =>
           eff = .Kept ∧
           ∃ reduced,
             icmp.Conn.path_mtu bR bM eR eM row mtu total ihl = ok reduced ∧
             (reduced = row ∨
              ∃ pmss smss cmss cwnd : U64, ∃ owes : Bool,
                smss.val ≤ row.agreed.send_mss.val ∧
                cmss.val ≤ row.congestion.mss.val ∧
                (row.agreed.send_mss.val ≤ row.congestion.mss.val → smss.val ≤ cmss.val) ∧
                (row.agreed.send_mss = row.congestion.mss → smss = cmss) ∧
                (row.owes = true → owes = true) ∧
                reduced = { row with
                  owes := owes,
                  incarnation.agreed := { row.agreed with send_mss := smss },
                  incarnation.congestion := { row.congestion with mss := cmss, cwnd := cwnd },
                  incarnation.send_cold := { row.send_cold with path_mss := pmss } }) ∧
             if reduced.congestion.mss < row.congestion.mss ∧
                 reduced.send.una = core.num.U64.saturating_add reduced.send.iss 1#u64 then
               ∃ cwnd : U64,
                 cwnd.val = reduced.congestion.cwnd.val * reduced.congestion.mss.val / row.congestion.mss.val ∧
                 after = { reduced with incarnation.congestion := { reduced.congestion with cwnd := cwnd } }
             else after = reduced) := by
  obtain ⟨said, kind, _, _, _⟩ := icmp_reading_spec msg v6
  by_cases quench : said = .Quench
  · exact ⟨said, .Kept, row, kind,
      icmp_quote_ignored_by_connection bR bM eR eM row msg v6 quotedSeq total ihl said kind (Or.inl quench),
      Or.inl ⟨rfl, rfl, Or.inl quench⟩⟩
  obtain ⟨pos, position, _⟩ := ok_of_spec (lift_seq_spec row.send.una quotedSeq huna)
  by_cases flight : row.send.una ≤ pos ∧ pos < row.send.max
  · rcases said with _ | mtu | _ | _
    · exact False.elim (quench rfl)
    · obtain ⟨reduced, path, reducedFields⟩ := path_mtu_spec bR bM eR eM row mtu total ihl
      obtain ⟨after, step, fields⟩ := icmp_quote_keeps_path_update bR bM eR eM row reduced msg v6
        quotedSeq total ihl mtu pos kind position flight path
      exact ⟨.TooBig mtu, .Kept, after, kind, step,
        Or.inr ⟨pos, position, flight.1, flight.2, rfl, reduced, path, reducedFields, fields⟩⟩
    · exact ⟨.Hard, _, _, kind,
        icmp_quote_handled_without_path_reduction bR bM eR eM row msg v6 quotedSeq total ihl
          .Hard pos kind (Or.inl rfl) position flight,
        Or.inr ⟨pos, position, flight.1, flight.2, rfl⟩⟩
    · exact ⟨.Soft, _, _, kind,
        icmp_quote_handled_without_path_reduction bR bM eR eM row msg v6 quotedSeq total ihl
          .Soft pos kind (Or.inr rfl) position flight,
        Or.inr ⟨pos, position, flight.1, flight.2, rfl⟩⟩
  · have outside : pos < row.send.una ∨ row.send.max ≤ pos := by
      by_cases below : pos < row.send.una
      · exact Or.inl below
      · exact Or.inr (le_of_not_gt (fun above => flight ⟨le_of_not_gt below, above⟩))
    exact ⟨said, .Kept, row, kind,
      icmp_quote_ignored_by_connection bR bM eR eM row msg v6 quotedSeq total ihl said kind
        (Or.inr ⟨pos, position, outside⟩),
      Or.inl ⟨rfl, rfl, Or.inr ⟨pos, position, outside⟩⟩⟩

theorem seqInFlight_of_lift_seq {M : Type} {a : Agreed} {p : List Event}
    {ie : IcmpError M} {una max pos : U64} {q : U32}
    (hiss : (sndState a p).iss.isSome = true)
    (huna : (sndState a p).una = UInt32.ofNat una.val)
    (hnxt : (sndState a p).nxt = UInt32.ofNat max.val)
    (hq : ie.quotedSeq = some (UInt32.ofNat q.val))
    (huna_ge : 4294967296 ≤ una.val)
    (huna_lt : una.val < 2 ^ 62)
    (hdiff : max.val - una.val ≤ 1073741826)
    (hlift : seq.lift_seq una q = ok pos)
    (hle : una.val ≤ pos.val) (hlt : pos.val < max.val) :
    ie.seqInFlight a p = true := by
  unfold IcmpError.seqInFlight
  dsimp only
  rw [hiss, ite_eq_left rfl, hq, huna, hnxt]
  have hpos_eq : pos.val = TcpLayerAcceptable.lifted una.val q.val := by
    obtain ⟨p', hp', hpv⟩ := ok_of_spec (lift_seq_spec una q huna_lt)
    rw [hlift] at hp'; obtain rfl := TcpLayerScoreboard.ok_inj hp'; exact hpv
  have hmod : pos.val % 4294967296 = q.val := by
    have hq_lt : q.val < 4294967296 := by scalar_tac
    have hlo : una.val % 4294967296 < 4294967296 := Nat.mod_lt _ (by norm_num)
    have hpos_le := hle
    rw [hpos_eq] at hpos_le ⊢
    unfold TcpLayerAcceptable.lifted at hpos_le ⊢
    set d := TcpLayerAcceptable.dist una.val q.val with hd_def
    have hd_lt : d < 4294967296 := by
      rw [hd_def]; unfold TcpLayerAcceptable.dist; exact Nat.mod_lt _ (by norm_num)
    have hadd_mod : (una.val + d) % 4294967296 = q.val := by
      rw [hd_def]; unfold TcpLayerAcceptable.dist
      rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod,
          show una.val % 4294967296 + (q.val + 4294967296 - una.val % 4294967296) =
            q.val + 4294967296 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hq_lt]
    by_cases hhalf : d < 2147483648
    · rw [ite_eq_left hhalf]; exact hadd_mod
    · rw [ite_eq_right hhalf] at hpos_le
      omega
  have hq_eq : UInt32.ofNat q.val = UInt32.ofNat pos.val := by
    apply UInt32.toNat_inj.mp
    change q.val % 4294967296 = pos.val % 4294967296
    have hq_lt : q.val < 4294967296 := by scalar_tac
    rw [hmod, Nat.mod_eq_of_lt hq_lt]
  have hlt32_of_gap : ∀ (x y : Nat), x < y → y - x < 2 ^ 31 →
      TcpProtoSpec.lt32 (UInt32.ofNat x) (UInt32.ofNat y) = true := by
    intro x y hxy hgap
    unfold TcpProtoSpec.lt32 SerialArithmetic.classify
    have hx_v : SerialArithmetic.Valid SerialArithmetic.tcpBits (UInt32.ofNat x).toNat :=
      ⟨by decide, (UInt32.ofNat x).toNat_lt⟩
    have hy_v : SerialArithmetic.Valid SerialArithmetic.tcpBits (UInt32.ofNat y).toNat :=
      ⟨by decide, (UInt32.ofNat y).toNat_lt⟩
    rw [ite_eq_left ⟨hx_v, hy_v⟩]
    have hxm : (UInt32.ofNat x).toNat = x % 4294967296 := rfl
    have hym : (UInt32.ofNat y).toNat = y % 4294967296 := rfl
    have hne : (UInt32.ofNat x).toNat ≠ (UInt32.ofNat y).toNat := by omega
    rw [ite_eq_right hne]
    have hcond : ((UInt32.ofNat x).toNat < (UInt32.ofNat y).toNat ∧
        (UInt32.ofNat y).toNat - (UInt32.ofNat x).toNat < SerialArithmetic.half SerialArithmetic.tcpBits) ∨
        ((UInt32.ofNat y).toNat < (UInt32.ofNat x).toNat ∧
        SerialArithmetic.half SerialArithmetic.tcpBits < (UInt32.ofNat x).toNat - (UInt32.ofNat y).toNat) := by
      simp only [SerialArithmetic.half, SerialArithmetic.modulus, SerialArithmetic.tcpBits, hxm, hym]; omega
    rw [ite_eq_left hcond]
    decide
  rw [hq_eq]
  simp only [Bool.and_eq_true]
  constructor
  · unfold TcpProtoSpec.le32
    simp only [Bool.or_eq_true, beq_iff_eq]
    by_cases heq : una.val = pos.val
    · exact Or.inl (by rw [heq])
    · exact Or.inr (hlt32_of_gap una.val pos.val (by omega) (by omega))
  · exact hlt32_of_gap pos.val max.val hlt (by omega)

/-- A quoted sequence outside the native send flight is also outside the
RFC serial interval. -/
theorem seqInFlight_eq_false_of_outside_lift {M : Type} {a : Agreed} {p : List Event}
    {ie : IcmpError M} {una max pos : U64} {q : U32}
    (huna : (sndState a p).una = UInt32.ofNat una.val)
    (hnxt : (sndState a p).nxt = UInt32.ofNat max.val)
    (hq : ie.quotedSeq = some (UInt32.ofNat q.val))
    (huna_lt : una.val < 2 ^ 62)
    (ordered : una.val ≤ max.val) (_span : max.val - una.val ≤ 1073741826)
    (lift : seq.lift_seq una q = ok pos)
    (outside : pos.val < una.val ∨ max.val ≤ pos.val) :
    ie.seqInFlight a p = false := by
  by_cases flight : ie.seqInFlight a p = true
  · exfalso
    unfold IcmpError.seqInFlight at flight
    dsimp only at flight
    by_cases issued : (sndState a p).iss.isSome = true
    · rw [issued, ite_eq_left rfl, hq, huna, hnxt, Bool.and_eq_true] at flight
      obtain ⟨low, high⟩ := flight
      have hq_lt : q.val < 4294967296 := by scalar_tac
      have qRead : (UInt32.ofNat q.val).toNat = q.val :=
        UInt32.toNat_ofNat_of_lt' hq_lt
      have unaRead : (UInt32.ofNat una.val).toNat = una.val % 4294967296 := rfl
      have maxRead : (UInt32.ofNat max.val).toNat = max.val % 4294967296 := rfl
      rw [← TcpProtoSpec.SerialEquivalence.lt32_eq] at high
      unfold TcpProtoSpec.Before.lt32 at high
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt32.toNat_sub, qRead, maxRead,
        Nat.reducePow] at high
      have lowBound :
          (q.val + 4294967296 - una.val % 4294967296) % 4294967296 < 2147483648 := by
        unfold TcpProtoSpec.le32 at low
        rw [Bool.or_eq_true, beq_iff_eq] at low
        rcases low with equal | less
        · have same := congrArg UInt32.toNat equal
          rw [unaRead, qRead] at same
          omega
        · rw [← TcpProtoSpec.SerialEquivalence.lt32_eq] at less
          unfold TcpProtoSpec.Before.lt32 at less
          simp only [Bool.and_eq_true, decide_eq_true_eq, UInt32.toNat_sub, qRead, unaRead,
            Nat.reducePow] at less
          omega
      obtain ⟨out, run, value⟩ := ok_of_spec (lift_seq_spec una q huna_lt)
      rw [lift] at run
      have value' : pos.val = TcpLayerAcceptable.lifted una.val q.val :=
        (TcpLayerScoreboard.ok_inj run) ▸ value
      rw [value', TcpLayerAcceptable.lifted, TcpLayerAcceptable.dist, ite_eq_left lowBound] at outside
      omega
    · rw [ite_eq_right issued] at flight
      cases flight
  · exact Bool.eq_false_iff.mpr flight

/-- An out-of-flight quote is recorded without a path reduction. -/
theorem icmpPathMtuOk_snoc_of_outside_flight {M : Type} {cfg : LocalConfig} {a : Agreed}
    {tr : List (Entry M)} (old : IcmpPathMtuOk cfg a tr) (t : Nat) (ie : IcmpError M)
    (outside : ie.seqInFlight a (proj tr) = false) :
    IcmpPathMtuOk cfg a (tr ++ [.icmp t ie]) := by
  apply icmpPathMtuOk_append_icmp old t ie []
  · simp
  · simp [IcmpError.pathMtuFeedback, outside, guard, Option.bind]

/-- Hard ICMP restores a passive row to LISTEN and clears an active row.
Both paths retain settings and allocations and refresh the cold mask. -/
theorem hard_icmp_close_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    ∃ after : conn.Conn B E,
      icmp.Conn.hard_icmp_close bR bM eR eM row =
        ok ((match row.incarnation.opened with | .Passive => true | .Active => false), after) ∧
      after.state = (match row.incarnation.opened with | .Passive => .Listen | .Active => .Closed) ∧
      after.settings = row.settings ∧ after.reports = row.reports ∧
      after.generation = row.generation ∧ after.ends = row.ends ∧
      after.send_buffer.storage = row.send_buffer.storage ∧ after.send_buffer.len = 0#usize ∧
      after.recv_buffer.storage = row.recv_buffer.storage ∧ after.recv_buffer.len = 0#usize ∧
      after.early.rows = row.early.rows ∧ after.early.len = 0#usize ∧
      ColdMaskSound after ∧
      (after.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
      after.reopen.saved = none ∧ after.reopen.from_tw = false ∧ after.tw_at_far = false := by
  unfold icmp.Conn.hard_icmp_close
  cases opened : row.incarnation.opened with
  | Active =>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
      reduceCtorEq]
    have same : ({ row with incarnation.opened := .Active } : conn.Conn B E) = row := by
      rw [← opened]
    rw [same]
    obtain ⟨_, closed, _, run, shape, deferred, saved, fromTw, _⟩ :=
      TcpLayerTopTimersTickRow.close_row_spec bR bM eR eM row
    rw [run, bind_ok]
    simp only [ring.Ring.clear, assemble.Runs.clear, bind_ok]
    let cleared := { closed with
      send_buffer := { closed.send_buffer with start := 0#usize, len := 0#usize },
      recv_buffer := { closed.recv_buffer with start := 0#usize, len := 0#usize },
      early := { closed.early with len := 0#usize, dropped := 0#u64 } }
    obtain ⟨mask, refresh, kept⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM cleared
    rw [refresh, bind_ok]
    have sound := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_sound bR bM eR eM cleared mask refresh
    refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, rfl, ?_, rfl, sound,
      kept.trans deferred, ?_, ?_, ?_⟩
    all_goals simp only [cleared, shape]
    · exact saved
    · exact fromTw
  | Passive =>
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
    have same : ({ row with incarnation.opened := .Passive } : conn.Conn B E) = row := by
      rw [← opened]
    rw [same]
    obtain ⟨_, listener, _, run, shape, deferred, _, fromTw, saved⟩ :=
      TcpLayerTopTimersTickRto.listen_again_spec bR bM eR eM row
    rw [run, bind_ok]
    obtain ⟨mask, refresh, kept⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM listener
    rw [refresh, bind_ok]
    have sound := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_sound bR bM eR eM listener mask refresh
    refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sound,
      kept.trans deferred, by rw [shape]; exact saved, by rw [shape]; exact fromTw, ?_⟩ <;>
      rw [shape]

#print axioms hard_icmp_close_spec

/-- The native aborted SYN-SENT row with its buffers cleared. -/
def synSentAbortedRow {B E : Type} (row : conn.Conn B E)
    (reopen : conn.ReopenState) : conn.Conn B E :=
  { row with
    incarnation.state := .Closed
    owes := false
    incarnation.ack_owed := false
    changed := true
    incarnation.keep_alive_owed := .No
    incarnation.cold_mask := row.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)
    incarnation.timers := conn.Timers.NONE
    incarnation.send := { row.send with fin := .None }
    incarnation.retrans.first_handoff := .None
    send_buffer := { row.send_buffer with start := 0#usize, len := 0#usize }
    recv_buffer := { row.recv_buffer with start := 0#usize, len := 0#usize }
    early := { row.early with len := 0#usize, dropped := 0#u64 }
    incarnation.keep_alive_at := seq.FAR
    incarnation.user_timeout_at := seq.FAR
    incarnation.tw_at_far := false
    reopen := reopen }

/-- A hard ICMP error on an active open clears the row and its buffers, then
refreshes the cold mask. Reports already recorded by the ICMP step survive. -/
theorem hard_icmp_close_active_exact {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (opened : row.incarnation.opened = .Active) (reset : row.reset = .None) :
    ∃ rs mask, rs.from_tw = false ∧
      icmp.Conn.hard_icmp_close bR bM eR eM row =
        ok (false, { synSentAbortedRow row rs with incarnation.cold_mask := mask }) ∧
      ColdMaskSound { synSentAbortedRow row rs with incarnation.cold_mask := mask } ∧
      (mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
  unfold icmp.Conn.hard_icmp_close
  have same : ({ row with incarnation.opened := .Active } : conn.Conn B E) = row := by
    rw [← opened]
  simp only [opened, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, same]
  obtain ⟨rs, closed, _, close, shape, deferred, _, fromTw, _⟩ :=
    TcpLayerTopTimersTickRow.close_row_spec bR bM eR eM row
  rw [close, bind_ok]
  simp only [ring.Ring.clear, assemble.Runs.clear, bind_ok]
  let cleared := { closed with
    send_buffer := { closed.send_buffer with start := 0#usize, len := 0#usize },
    recv_buffer := { closed.recv_buffer with start := 0#usize, len := 0#usize },
    early := { closed.early with len := 0#usize, dropped := 0#u64 } }
  obtain ⟨mask, refresh, kept⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM cleared
  rw [refresh, bind_ok]
  have sound := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_sound bR bM eR eM cleared mask refresh
  have frame : cleared = synSentAbortedRow row rs := by
    simp only [cleared, shape, synSentAbortedRow, reset]
  exact ⟨rs, mask, fromTw, by rw [frame], by rw [← frame]; exact sound, kept.trans deferred⟩

#print axioms hard_icmp_close_active_exact

/-- An in-flight hard quote closes the active opening and keeps the report
recorded by the error handler. -/
theorem icmp_opening_hard_active_result {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool)
    (quotedSeq : U32) (total ihl : U16) (pos : U64)
    (kind : icmp.reading msg v6 = ok .Hard)
    (position : seq.lift_seq row.send.una quotedSeq = ok pos)
    (inFlight : row.send.una ≤ pos ∧ pos < row.send.max)
    (opening : row.state = .SynSent ∨ row.state = .SynReceived)
    (active : row.incarnation.opened = .Active) (reset : row.reset = .None) :
    let marked := (icmpQuoteDisposition row msg v6 .Hard).2
    ∃ rs mask,
      icmp.Conn.icmp_error_with_quote bR bM eR eM row msg v6 quotedSeq total ihl =
        ok (.Abort, marked) ∧
      icmp.Conn.hard_icmp_close bR bM eR eM marked =
        ok (false, { synSentAbortedRow marked rs with incarnation.cold_mask := mask }) ∧
      rs.from_tw = false ∧
      ColdMaskSound { synSentAbortedRow marked rs with incarnation.cold_mask := mask } ∧
      (mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
  intro marked
  have received := icmp_quote_handled_without_path_reduction bR bM eR eM row msg v6 quotedSeq
    total ihl .Hard pos kind (Or.inl rfl) position inFlight
  have abort : (icmpQuoteDisposition row msg v6 .Hard).1 = .Abort := by
    rcases opening with state | state <;>
      simp [icmpQuoteDisposition, state]
  have markedActive : marked.incarnation.opened = .Active := active
  have markedReset : marked.reset = .None := reset
  obtain ⟨rs, mask, reopen, closed, sound, deferred⟩ :=
    hard_icmp_close_active_exact bR bM eR eM marked markedActive markedReset
  have disposition : icmpQuoteDisposition row msg v6 .Hard = (.Abort, marked) := by
    apply Prod.ext
    · exact abort
    · rfl
  exact ⟨rs, mask, received.trans (congrArg ok disposition), closed, reopen, sound, deferred⟩

#print axioms icmp_opening_hard_active_result

/-- Read the complete row written by a native SYN-SENT abort. -/
theorem abort_syn_sent_exact {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (hst : row.state = .SynSent) (hrst : row.reset = .None) :
    ∃ rs : conn.ReopenState, conn.ReopenState.NONE = rs ∧ rs.from_tw = false ∧
      user.Conn.abort bR bM eR eM row = ok (.Ok (), synSentAbortedRow row rs) ∧
      ((synSentAbortedRow row rs).cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
  unfold user.Conn.abort user.Conn.abort_refusal
  simp only [hst, bind_ok, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair]
  have unchanged : ({ row with incarnation.state := .SynSent } : conn.Conn B E) = row := by
    rw [← hst]
  rw [unchanged]
  obtain ⟨rs, closed, empty, run, shape, noDeferred, _, fromTw, _⟩ :=
    TcpLayerTopTimersTickRow.close_row_spec bR bM eR eM row
  refine ⟨rs, empty, fromTw, ?_, ?_⟩
  · rw [run, bind_ok, shape, hrst]
    unfold ring.Ring.clear assemble.Runs.clear
    simp only [bind_ok, synSentAbortedRow, hrst]
  · rw [shape] at noDeferred
    exact noDeferred

theorem abort_syn_sent_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (hst : row.state = .SynSent) (hrst : row.reset = .None) :
    ∃ row2 : conn.Conn B E,
      user.Conn.abort bR bM eR eM row = ok (.Ok (), row2) ∧
      row2.state = .Closed ∧
      row2.owes = false ∧
      row2.ack_owed = false ∧
      row2.reset = .None ∧
      row2.timers = conn.Timers.NONE ∧
      row2.reports = row.reports ∧
      row2.generation = row.generation ∧
      row2.now = row.now ∧
      row2.ends = row.ends ∧
      row2.bound = row.bound ∧
      row2.ack_delay_ms = row.ack_delay_ms ∧
      row2.challenge = row.challenge ∧
      row2.keep_alive_ms = row.keep_alive_ms ∧
      row2.user_timeout_ms = row.user_timeout_ms ∧
      row2.idle = row.idle ∧
      row2.keep_alive_owed = conn.KeepAlive.No ∧
      row2.keep_alive_at = seq.FAR ∧
      row2.user_timeout_at = seq.FAR ∧
      row2.tw_at_far = false ∧
      row2.rtt_config = row.rtt_config ∧
      row2.send_buffer.storage = row.send_buffer.storage ∧
      row2.send_buffer.start = 0#usize ∧
      row2.send_buffer.len = 0#usize ∧
      row2.send.fin = conn.Fin.None ∧
      row2.recv_buffer.storage = row.recv_buffer.storage ∧
      row2.recv_buffer.start = 0#usize ∧
      row2.recv_buffer.len = 0#usize ∧
      row2.recv.next = row.recv.next ∧
      row2.recv.edge = row.recv.edge ∧
      row2.early.rows = row.early.rows ∧
      row2.early.len = 0#usize ∧
      row2.sacked = row.sacked ∧
      (row2.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
      row2.cold_mask = (row.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)) := by
  obtain ⟨rs, _, _, run, noDeferred⟩ := abort_syn_sent_exact bR bM eR eM row hst hrst
  exact ⟨synSentAbortedRow row rs, run, rfl, rfl, rfl, hrst, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    noDeferred, rfl⟩

#print axioms abort_syn_sent_exact

/-! ## `upsertReport` coalescing spec for `.icmp` -/

/-- The native report queue has at most one ICMP report. -/
theorem rowPendingReports_icmp {B E : Type} (row : conn.Conn B E) (v6 : Bool) (k c : Nat) :
    Report.icmp v6 k c ∈ rowPendingReports row ↔
      row.reports.icmp.active = true ∧
        Report.icmp v6 k c =
          .icmp row.reports.icmp.ipv6 row.reports.icmp.kind.val row.reports.icmp.code.val := by
  cases close : row.reports.close <;> cases active : row.reports.icmp.active <;>
    cases urgent : row.reports.urgent <;> cases r1 : row.reports.r1 <;>
    simp [rowPendingReports, close, active, urgent, r1]

/-- Replacing the native ICMP report preserves pending reports of other kinds. -/
theorem rowPendingReports_replace_icmp {B E : Type} (row : conn.Conn B E)
    (icmpReport : conn.IcmpReport) (active : icmpReport.active = true) (r : Report) :
    r ∈ rowPendingReports { row with reports.icmp := icmpReport } ↔
      r = .icmp icmpReport.ipv6 icmpReport.kind.val icmpReport.code.val ∨
        (r ∈ rowPendingReports row ∧ ¬ ∃ v6 k c, r = .icmp v6 k c) := by
  cases r with
  | icmp v6 k c =>
    simp [rowPendingReports_icmp, active]
  | _ =>
    cases close : row.reports.close <;> cases old : row.reports.icmp.active <;>
      simp [rowPendingReports, close, old, active, List.mem_append]

theorem upsertReport_icmp_spec (prs : List (Nat × Report)) (nm : Nat) (v6 : Bool) (k c : Nat)
    (hnd : prs.Nodup)
    (huniq : ∀ r1 r2, (nm, r1) ∈ prs → (nm, r2) ∈ prs →
      (∃ v1 k1 c1, r1 = .icmp v1 k1 c1) → (∃ v2 k2 c2, r2 = .icmp v2 k2 c2) → r1 = r2) :
    let rNew : Report := .icmp v6 k c
    (upsertReport prs nm rNew).Nodup ∧
    ∀ n r, (n, r) ∈ upsertReport prs nm rNew ↔
      (n = nm ∧ r = rNew) ∨
      ((n, r) ∈ prs ∧ ¬ (n = nm ∧ ∃ v6' k' c', r = .icmp v6' k' c')) := by
  intro rNew
  have his_icmp : ∀ r : Report, sameReportSlot r rNew = true ↔ ∃ v6' k' c', r = .icmp v6' k' c' := by
    intro r; cases r <;> simp [sameReportSlot, rNew]
  have hgo : ∀ xs : List (Nat × Report), xs.Nodup →
      (∀ r1 r2, (nm, r1) ∈ xs → (nm, r2) ∈ xs →
        (∃ v1 k1 c1, r1 = .icmp v1 k1 c1) → (∃ v2 k2 c2, r2 = .icmp v2 k2 c2) → r1 = r2) →
      let res := upsertReport.go nm rNew xs
      (res.1 = true →
        res.2.Nodup ∧
        (∀ n r, (n, r) ∈ res.2 ↔
          (n = nm ∧ r = rNew) ∨ ((n, r) ∈ xs ∧ ¬ (n = nm ∧ ∃ v6' k' c', r = .icmp v6' k' c')))) ∧
      (res.1 = false →
        res.2 = xs ∧ ∀ n r, (n, r) ∈ xs → ¬ (n = nm ∧ ∃ v6' k' c', r = .icmp v6' k' c')) := by
    intro xs
    induction xs with
    | nil =>
      intro _ _; simp [upsertReport.go]
    | cons hd tl ih =>
      intro hnd_c hu_c
      rcases hd with ⟨n0, r0⟩
      rw [List.nodup_cons] at hnd_c
      obtain ⟨hnot_in, hnd_tl⟩ := hnd_c
      have hu_tl : ∀ r1 r2, (nm, r1) ∈ tl → (nm, r2) ∈ tl →
          (∃ v1 k1 c1, r1 = .icmp v1 k1 c1) → (∃ v2 k2 c2, r2 = .icmp v2 k2 c2) → r1 = r2 :=
        fun r1 r2 h1 h2 => hu_c r1 r2 (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2)
      obtain ⟨ih_t, ih_f⟩ := ih hnd_tl hu_tl
      unfold upsertReport.go
      by_cases hm : (n0 == nm && sameReportSlot r0 rNew) = true
      · simp only [hm, ↓reduceIte]
        have hn0 : n0 = nm := by simp at hm; exact hm.1
        have hr0 : ∃ v6' k' c', r0 = .icmp v6' k' c' := (his_icmp r0).mp (by simp at hm; exact hm.2)
        subst hn0
        have hno_tl_icmp : ∀ r, (n0, r) ∈ tl → ¬ ∃ v6' k' c', r = .icmp v6' k' c' := by
          intro r hrt hri
          have heq := hu_c r0 r List.mem_cons_self (List.mem_cons_of_mem _ hrt) hr0 hri
          subst heq; exact hnot_in hrt
        refine ⟨fun _ => ⟨?_, fun n r => ?_⟩, fun hf => by cases hf⟩
        · rw [List.nodup_cons]
          exact ⟨fun hm' => hno_tl_icmp rNew hm' ⟨v6, k, c, rfl⟩, hnd_tl⟩
        · simp only [List.mem_cons, Prod.mk.injEq]
          constructor
          · rintro (⟨rfl, rfl⟩ | hin)
            · exact Or.inl ⟨rfl, rfl⟩
            · refine Or.inr ⟨Or.inr hin, ?_⟩
              rintro ⟨rfl, hri⟩
              exact hno_tl_icmp r hin hri
          · rintro (⟨rfl, rfl⟩ | ⟨(⟨rfl, rfl⟩ | hin), hni⟩)
            · exact Or.inl ⟨rfl, rfl⟩
            · exact False.elim (hni ⟨rfl, hr0⟩)
            · exact Or.inr hin
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        have hnot_m : ¬ (n0 = nm ∧ ∃ v6' k' c', r0 = .icmp v6' k' c') := by
          rintro ⟨rfl, h⟩; have := (his_icmp r0).mpr h; simp [this] at hm
        cases hg : (upsertReport.go nm rNew tl).1 with
        | true =>
          obtain ⟨hnd_r, hmem_r⟩ := ih_t hg
          refine ⟨fun _ => ⟨?_, fun n r => ?_⟩, fun hf => by cases hf⟩
          · rw [List.nodup_cons]
            refine ⟨fun hm' => ?_, hnd_r⟩
            rcases (hmem_r n0 r0).mp hm' with ⟨rfl, rfl⟩ | ⟨hin, _⟩
            · exact hnot_m ⟨rfl, v6, k, c, rfl⟩
            · exact hnot_in hin
          · simp only [List.mem_cons, Prod.mk.injEq, hmem_r]
            constructor
            · rintro (⟨rfl, rfl⟩ | (⟨rfl, rfl⟩ | ⟨hin, hni⟩))
              · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hnot_m⟩
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨Or.inr hin, hni⟩
            · rintro (⟨rfl, rfl⟩ | ⟨(⟨rfl, rfl⟩ | hin), hni⟩)
              · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr (Or.inr ⟨hin, hni⟩)
        | false =>
          obtain ⟨heq_r, hnone_r⟩ := ih_f hg
          refine ⟨(fun ht => by cases ht), fun _ => ⟨by simp [heq_r], fun n r hin => ?_⟩⟩
          rcases List.mem_cons.mp hin with heq | htl
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact hnot_m
          · exact hnone_r n r htl
  obtain ⟨ht, hf⟩ := hgo prs hnd huniq
  unfold upsertReport
  dsimp only
  cases hg : (upsertReport.go nm rNew prs).1 with
  | true =>
    simp only [↓reduceIte]
    exact ht hg
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨heq, hnone⟩ := hf hg
    rw [heq]
    refine ⟨?_, fun n r => ?_⟩
    · rw [List.nodup_append]
      refine ⟨hnd, List.nodup_singleton _, fun a ha b hb heq' => ?_⟩
      rw [List.mem_singleton] at hb; subst hb; subst heq'
      exact hnone nm rNew ha ⟨rfl, v6, k, c, rfl⟩
    · simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro (hin | ⟨rfl, rfl⟩)
        · exact Or.inr ⟨hin, hnone n r hin⟩
        · exact Or.inl ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨hin, _⟩)
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl hin

/-! ## 2-event `HostReads` extension for a live incarnation (`[.icmp, .report]` / `[.icmp, .closed .abort]`) -/

theorem hostReads_append2_existing_conn {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv M)} {cs : Nat → List (Inc M)}
    (hreads : HostReads cfgOf secret tolPpm cfg log cs)
    (nm : Nat) (x1 x2 : Tagged M) (init : List (Inc M)) (inc : Inc M)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [inc])
    (hend_ns : ended (({ inc with own := inc.own ++ [x1.ev, x2.ev] } : Inc M).proto) = true →
      nextStart ({ inc with own := inc.own ++ [x1.ev, x2.ev] } : Inc M).toConn = .fresh)
    (hreop : IncReopens cfgOf secret tolPpm (init ++ [{ inc with own := inc.own ++ [x1.ev, x2.ev] }]))
    (htag1 : TagOk inc.pair x1) (htag2 : TagOk inc.pair x2)
    (hok : ({ inc with own := inc.own ++ [x1.ev, x2.ev] } : Inc M).Ok cfgOf secret tolPpm cfg)
    (hev1 : EvOk cs log (.conn nm x1))
    (hev2_triv : ∀ cs' pre', EvOk cs' pre' (.conn nm x2))
    (hno1 : x1.ev.isOpen = false) (hno2 : x2.ev.isOpen = false)
    (htime1 : ∀ a ∈ log, ∀ ta tb, a.time = some ta → x1.ev.time = some tb → ta ≤ tb)
    (htime2 : ∀ a ∈ log, ∀ ta tb, a.time = some ta → x2.ev.time = some tb → ta ≤ tb)
    (htime12 : ∀ t1 t2, x1.ev.time = some t1 → x2.ev.time = some t2 → t1 ≤ t2)
    (huniq_tcb1 : ∀ nm' p, nm' ≠ nm →
      p ∈ (stateOf (init ++ [{ inc with own := inc.own ++ [x1.ev, x2.ev] }])
        ((subLog nm log).length + 1) (awaitsAt nm log)).tcbs →
      p ∉ (recordAt cs log nm').tcbs)
    (huniq_tcb2 : ∀ nm' p, nm' ≠ nm →
      p ∈ (stateOf (init ++ [{ inc with own := inc.own ++ [x1.ev, x2.ev] }])
        ((subLog nm log).length + 2) (awaitsAt nm log)).tcbs →
      p ∉ (recordAt cs log nm').tcbs) :
    HostReads cfgOf secret tolPpm cfg (log ++ [.conn nm x1, .conn nm x2])
      (fun n => if n = nm then init ++ [{ inc with own := inc.own ++ [x1.ev, x2.ev] }] else cs n) := by
  obtain ⟨hrecs, hev_all, hopen_ok, huniq_all, hact_all, hlis_all, hto_listen, hpw⟩ := hreads
  set inc' : Inc M := { inc with own := inc.own ++ [x1.ev, x2.ev] }
  set cs' : Nat → List (Inc M) := fun n => if n = nm then init ++ [inc'] else cs n
  have hrec_nm := hrecs nm hmem
  rw [hcs_nm] at hrec_nm
  obtain ⟨hfirst, hlink, hplink, _, _, hflat, hpw_sub, htag_sub, hok_sub⟩ := hrec_nm
  have htot : (subLog nm log).length = totalOwn (init ++ [inc]) := by
    have hlen := congrArg List.length hflat
    simpa [totalOwn] using hlen
  have hstate_le : ∀ k, k ≤ totalOwn (init ++ [inc]) → ∀ aw,
      stateOf (init ++ [inc']) k aw = stateOf (init ++ [inc]) k aw := by
    intro k hk aw
    unfold stateOf
    by_cases hlt : k < totalOwn init
    · rw [current_append_left init [inc'] hlt, current_append_left init [inc] hlt]
    · have hge : totalOwn init ≤ k := by omega
      rw [current_append_right init [inc'] (by simp) hge,
          current_append_right init [inc] (by simp) hge]
      simp only [current]
      have hkle : k - totalOwn init ≤ inc.own.length := by
        rw [totalOwn_append, totalOwn_cons, totalOwn_nil] at hk; omega
      simp [inc', List.take_append_of_le_length hkle]
  have hrec_pre : ∀ k, k ≤ log.length → ∀ n,
      recordAt cs' (log.take k) n = recordAt cs (log.take k) n := by
    intro k _ n
    unfold recordAt
    by_cases hn : n = nm
    · subst n
      simp only [cs', ↓reduceIte, hcs_nm]
      have hle : (subLog nm (log.take k)).length ≤ totalOwn (init ++ [inc]) := by
        rw [← htot]; exact subLog_length_take_le nm log k
      exact hstate_le _ hle (awaitsAt nm (log.take k))
    · simp [cs', hn]
  have hheld_pre : ∀ k, k ≤ log.length → held cs' (log.take k) = held cs (log.take k) := by
    intro k hk
    unfold held
    congr 1
    · apply List.flatMap_congr; intro n _; rw [hrec_pre k hk n]
    · apply List.flatMap_congr; intro n _; rw [hrec_pre k hk n]
  have hkey_pre (pre : List (HostEv M)) (n : Nat)
      (hn : n = nm → (subLog n pre).length ≤ totalOwn (init ++ [inc])) :
      (current (cs' n) (subLog n pre).length).map TcpLayerTopHandshakeHostLog.hardIcmpKey =
        (current (cs n) (subLog n pre).length).map TcpLayerTopHandshakeHostLog.hardIcmpKey := by
    by_cases heq : n = nm
    · subst n
      simp only [cs', ↓reduceIte, hcs_nm, inc']
      let mid : Inc M := { inc with own := inc.own ++ [x1.ev] }
      have hb := hn rfl
      have hm : (subLog nm pre).length ≤ totalOwn (init ++ [mid]) := by
        simp only [totalOwn_append, totalOwn_cons, totalOwn_nil, mid, List.length_append,
          List.length_singleton] at hb ⊢
        omega
      have h1 := TcpLayerTopHandshakeHostLog.hardIcmpKey_current_snoc_own_extend_le
        init inc x1.ev hb
      have h2 := TcpLayerTopHandshakeHostLog.hardIcmpKey_current_snoc_own_extend_le
        init mid x2.ev hm
      simpa only [mid, List.append_assoc, List.singleton_append] using h2.trans h1
    · simp [cs', heq]
  have hts_pre (pre : List (HostEv M)) (n : Nat)
      (hn : n = nm → (subLog n pre).length ≤ totalOwn (init ++ [inc])) :
      tsForNewAt cs' pre n = tsForNewAt cs pre n := by
    have read (c : Nat → List (Inc M)) :
        tsForNewAt c pre n =
          (((current (c n) (subLog n pre).length).map TcpLayerTopHandshakeHostLog.hardIcmpKey).map
            (fun k => timestampOfferNow k.1 (entries k.2.2))).getD false := by
      unfold tsForNewAt
      cases current (c n) (subLog n pre).length <;> rfl
    rw [read cs', read cs, hkey_pre pre n hn]
  have hsub2 : subLog nm (log ++ [HostEv.conn nm x1, HostEv.conn nm x2]) = subLog nm log ++ [x1, x2] := by
    rw [TcpLayerTopHandshakeHostLog.subLog_append]; simp [subLog]
  have haw1 : awaitsAt nm (log ++ [HostEv.conn nm x1]) = awaitsAt nm log :=
    awaitsAt_snoc_non_open nm log x1 hno1
  have haw2 : awaitsAt nm (log ++ [HostEv.conn nm x1, HostEv.conn nm x2]) = awaitsAt nm log := by
    have hsp : log ++ [HostEv.conn nm x1, HostEv.conn nm x2] = (log ++ [HostEv.conn nm x1]) ++ [HostEv.conn nm x2] := by simp
    rw [hsp, awaitsAt_snoc_non_open nm _ x2 hno2, haw1]
  have blocked_old : ∀ n k, 1 ≤ k → k ≤ (subLog n log).length →
      ((∃ aw, awaitsAt n (hostPrefixAt n (log ++ [HostEv.conn nm x1, HostEv.conn nm x2]) k) = some aw ∧
        otherListenerAt cs' (hostPrefixAt n (log ++ [HostEv.conn nm x1, HostEv.conn nm x2]) k) n aw) ↔
       (∃ aw, awaitsAt n (hostPrefixAt n log k) = some aw ∧
        otherListenerAt cs (hostPrefixAt n log k) n aw)) := by
    intro n k positive bounded
    rw [hostPrefixAt_append_left n log [HostEv.conn nm x1, HostEv.conn nm x2] k positive bounded]
    obtain ⟨m, hm, historyPrefix⟩ := hostPrefixAt_eq_take n log k
    rw [historyPrefix]
    constructor
    · rintro ⟨aw, awaited, other, named, different, otherAw, member, overlap⟩
      exact ⟨aw, awaited, other, named, different, otherAw,
        by rwa [← hrec_pre m hm other], overlap⟩
    · rintro ⟨aw, awaited, other, named, different, otherAw, member, overlap⟩
      exact ⟨aw, awaited, other, named, different, otherAw,
        by rwa [hrec_pre m hm other], overlap⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. RecReads
  · intro n hn
    rw [TcpLayerTopHandshakeHostLog.names_append] at hn
    by_cases hne : n = nm
    · subst n
      simp only [cs', ↓reduceIte, hsub2]
      refine ⟨?_, ?_, ?_, hreop, ?_, ?_, ?_, ?_, ?_⟩
      · cases init with
        | nil =>
          rcases hfirst with ⟨c, rest, heq, hst, hcr⟩
          simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact ⟨inc', [], rfl, hst, hcr⟩
        | cons a ds =>
          rcases hfirst with ⟨c, rest, heq, hst, hcr⟩
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact ⟨a, ds ++ [inc'], rfl, hst, hcr⟩
      · rw [List.map_append] at hlink ⊢
        have hstep : ∀ before (xs : List (Conn M)) (c : Conn M) (es : List (Ev M)),
            Linked before (xs ++ [c]) → Linked before (xs ++ [{ c with own := c.own ++ es }]) := by
          intro before xs
          induction xs generalizing before with
          | nil => intro _ _ _; simp [Linked]
          | cons a rest ih =>
            intro c es hl
            cases rest with
            | nil =>
              simp only [List.cons_append, List.nil_append, Linked] at hl ⊢
              exact ⟨⟨hl.1.1, hl.1.2.1, hl.1.2.2⟩, trivial⟩
            | cons b ds =>
              simp only [List.cons_append, Linked] at hl ⊢
              exact ⟨hl.1, ih (some a) c es hl.2⟩
        exact hstep none (init.map Inc.toConn) inc.toConn [x1.ev, x2.ev] hlink
      · have hpl : ∀ (xs : List (Inc M)) (c : Inc M) (es : List (Ev M)),
            PairsLinked (xs ++ [c]) → PairsLinked (xs ++ [{ c with own := c.own ++ es }]) := by
          intro xs
          induction xs with
          | nil => intro _ _ _; simp [PairsLinked]
          | cons a rest ih =>
            intro c es hl
            cases rest with
            | nil =>
              simp only [List.cons_append, List.nil_append, PairsLinked] at hl ⊢
              refine ⟨?_, trivial⟩
              rcases hl.1 with hp | ⟨hst, hne_own⟩
              · exact Or.inl hp
              · exact Or.inr ⟨hst, fun hnil => hne_own (List.append_eq_nil_iff.mp hnil).1⟩
            | cons b ds =>
              simp only [List.cons_append, PairsLinked] at hl ⊢
              exact ⟨hl.1, ih c es hl.2⟩
        exact hpl init inc [x1.ev, x2.ev] hplink
      · intro c hlast hend
        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
          Option.some.injEq] at hlast
        subst hlast; exact Or.inl (hend_ns hend)
      · simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
          List.flatten_cons, List.flatten_nil, List.append_nil, inc'] at hflat ⊢
        rw [hflat, List.append_assoc]
      · simp only [List.map_append, List.map_cons, List.map_nil]
        rw [List.pairwise_append]
        refine ⟨hpw_sub, List.pairwise_cons.mpr ⟨fun y hy => ?_, List.pairwise_singleton _ _⟩,
          fun a ha b hb ta tb hta htb => ?_⟩
        · rw [List.mem_singleton] at hy; subst hy; exact htime12
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
          have hxlog := mem_conn_of_mem_subLog hx
          rw [List.mem_cons, List.mem_singleton] at hb
          rcases hb with rfl | rfl
          · exact htime1 (HostEv.conn nm x) hxlog ta tb hta htb
          · exact htime2 (HostEv.conn nm x) hxlog ta tb hta htb
      · intro k y hk
        by_cases hklt : k < (subLog nm log).length
        · rw [List.getElem?_append_left hklt] at hk
          obtain ⟨c, hc, ht⟩ := htag_sub k y hk
          by_cases hki : k < totalOwn init
          · rw [incAt_append_left init [inc] hki] at hc
            exact ⟨c, by rw [incAt_append_left init [inc'] hki]; exact hc, ht⟩
          · have hge : totalOwn init ≤ k := by omega
            rw [incAt_append_right init [inc] hge] at hc
            have hlt_own : k - totalOwn init < inc.own.length := by
              rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil] at hklt; omega
            simp only [incAt, hlt_own, ↓reduceIte, Option.some.injEq] at hc
            subst hc
            refine ⟨inc', ?_, ht⟩
            rw [incAt_append_right init [inc'] hge]
            have hlt_own' : k - totalOwn init < inc'.own.length := by simp [inc']; omega
            simp [incAt, hlt_own']
        · have hlen : k < (subLog nm log).length + 2 := by
            have := (List.getElem?_eq_some_iff.mp hk).1; simp at this; omega
          have hge : totalOwn init ≤ k := by rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil] at hklt; omega
          have hlt' : k - totalOwn init < inc'.own.length := by
            rw [htot, totalOwn_append, totalOwn_cons, totalOwn_nil] at hlen; simp [inc']; omega
          have hinc' : incAt (init ++ [inc']) k = some inc' := by
            rw [incAt_append_right init [inc'] hge]; simp [incAt, hlt']
          by_cases hk1 : k = (subLog nm log).length
          · subst hk1; simp at hk; subst hk; exact ⟨inc', hinc', htag1⟩
          · have hk2 : k = (subLog nm log).length + 1 := by omega
            subst hk2
            rw [List.getElem?_append_right (by omega)] at hk
            simp [show (subLog nm log).length + 1 - (subLog nm log).length = 1 by omega] at hk
            subst hk; exact ⟨inc', hinc', htag2⟩
      · intro c hc
        rw [List.mem_append, List.mem_singleton] at hc
        rcases hc with hi | rfl
        · exact hok_sub c (List.mem_append_left _ hi)
        · exact hok
    · simp only [cs', hne, ↓reduceIte]
      have hne_sub : subLog n (log ++ [HostEv.conn nm x1, HostEv.conn nm x2]) = subLog n log := by
        rw [TcpLayerTopHandshakeHostLog.subLog_append]; simp [subLog, Ne.symm hne]
      rw [hne_sub]
      have hmem_n : n ∈ names log := by
        rw [List.mem_append] at hn
        rcases hn with h | h
        · exact h
        · simp [names] at h; exact absurd h hne
      exact hrecs n hmem_n
  -- 2. EvOk
  · intro i e hi
    by_cases hilt : i < log.length
    · rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)]
      have bounded (n : Nat) (eq : n = nm) :
          (subLog n (log.take i)).length ≤ totalOwn (init ++ [inc]) := by
        subst n
        rw [← htot]
        exact subLog_length_take_le nm log i
      exact TcpLayerTopHandshakeHostLog.evOk_congr (hheld_pre i (by omega)).symm
        (fun n _ => (hrec_pre i (by omega) n).symm)
        (fun n _ _ => (hrec_pre i (by omega) n).symm)
        (fun n _ => (hts_pre _ n (bounded n)).symm)
        (fun n _ _ => (hts_pre _ n (bounded n)).symm)
        (fun n _ _ => (hkey_pre _ n (bounded n)).symm)
        (hev_all i e hi)
    · have hlen : i < log.length + 2 := by
        have := (List.getElem?_eq_some_iff.mp hi).1; simp at this; omega
      by_cases hi1 : i = log.length
      · subst hi1
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          Option.some.injEq] at hi
        subst hi
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        have hheld_full : held cs' log = held cs log := by
          simpa [List.take_length] using hheld_pre log.length (Nat.le_refl _)
        have hrec_full : ∀ n, recordAt cs' log n = recordAt cs log n := fun n => by
          simpa [List.take_length] using hrec_pre log.length (Nat.le_refl _) n
        have bounded (n : Nat) (eq : n = nm) :
            (subLog n log).length ≤ totalOwn (init ++ [inc]) := by
          subst n
          rw [htot]
        exact TcpLayerTopHandshakeHostLog.evOk_congr hheld_full.symm
          (fun n _ => (hrec_full n).symm) (fun n _ _ => (hrec_full n).symm)
          (fun n _ => (hts_pre _ n (bounded n)).symm)
          (fun n _ _ => (hts_pre _ n (bounded n)).symm)
          (fun n _ _ => (hkey_pre _ n (bounded n)).symm) hev1
      · have hi2 : i = log.length + 1 := by omega
        subst hi2
        rw [List.getElem?_append_right (by omega)] at hi
        simp [show log.length + 1 - log.length = 1 by omega] at hi
        subst hi
        exact hev2_triv _ _
  -- 3. IncHostOpenOk
  · refine ⟨?_, ?_⟩
    · intro i n y hi hpass j hji y' hj
      by_cases hilt : i < log.length
      · rw [List.getElem?_append_left hilt] at hi
        rw [List.getElem?_append_left (by omega)] at hj
        exact hopen_ok.1 i n y hi hpass j hji y' hj
      · exfalso
        have hlen : i < log.length + 2 := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simp at this; omega
        rcases hpass with ⟨t0, la, hy⟩
        by_cases hi1 : i = log.length
        · subst hi1; simp at hi; obtain ⟨rfl, rfl⟩ := hi; rw [hy] at hno1; simp [Ev.isOpen] at hno1
        · have hi2 : i = log.length + 1 := by omega
          subst hi2; rw [List.getElem?_append_right (by omega)] at hi
          simp [show log.length + 1 - log.length = 1 by omega] at hi
          obtain ⟨rfl, rfl⟩ := hi; rw [hy] at hno2; simp [Ev.isOpen] at hno2
    · intro i t0 l la hi
      have hilt : i < log.length := by
        by_contra hge
        have hlen : i < log.length + 2 := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simp at this; omega
        by_cases hi1 : i = log.length
        · subst hi1; simp at hi
        · have hi2 : i = log.length + 1 := by omega
          subst hi2; rw [List.getElem?_append_right (by omega)] at hi
          simp [show log.length + 1 - log.length = 1 by omega] at hi
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hilt)]
      obtain ⟨n, hn, c, evs, hcur, hend, hns, hnr, hdisj⟩ := hopen_ok.2 i t0 l la hi
      by_cases hne : n = nm
      · subst n
        simp only [cs', ↓reduceIte]
        have hle : (subLog nm (log.take i)).length ≤ totalOwn (init ++ [inc]) := by
          rw [← htot]; exact subLog_length_take_le nm log i
        rw [hcs_nm] at hcur
        by_cases hlt_init : (subLog nm (log.take i)).length < totalOwn init
        · rw [current_append_left init [inc] hlt_init] at hcur
          exact ⟨nm, hn, c, evs, by simp only [↓reduceIte]; rw [current_append_left init [inc'] hlt_init]; exact hcur, hend, hns, hnr, hdisj⟩
        · have hge_init : totalOwn init ≤ (subLog nm (log.take i)).length := by omega
          rw [current_append_right init [inc] (by simp) hge_init] at hcur
          simp only [current, Option.some.injEq, Prod.mk.injEq] at hcur
          obtain ⟨rfl, rfl⟩ := hcur
          have hkle : (subLog nm (log.take i)).length - totalOwn init ≤ inc.own.length := by
            rw [totalOwn_append, totalOwn_cons, totalOwn_nil] at hle; omega
          refine ⟨nm, hn, inc', _, ?_, hend, hns, hnr, hdisj⟩
          simp only [↓reduceIte]
          rw [current_append_right init [inc'] (by simp) hge_init]
          simp [current, inc', List.take_append_of_le_length hkle]
      · exact ⟨n, hn, c, evs, by simpa [cs', hne] using hcur, hend, hns, hnr, hdisj⟩
  -- 4. TcbUnique (for all k ≤ log.length + 2)
  · intro k n1 n2 p hne h1 h2
    by_cases hk : k ≤ log.length
    · rw [List.take_append_of_le_length hk] at h1 h2
      rw [hrec_pre k hk n1] at h1
      rw [hrec_pre k hk n2] at h2
      exact huniq_all k n1 n2 p hne h1 h2
    · have hk_cases : k = log.length + 1 ∨ log.length + 2 ≤ k := by omega
      have hrec_other : ∀ n, n ≠ nm →
          recordAt cs' ((log ++ [HostEv.conn nm x1, HostEv.conn nm x2]).take k) n = recordAt cs log n := by
        intro n hnn
        unfold recordAt; simp only [cs', hnn, ↓reduceIte]
        rcases hk_cases with rfl | hge2
        · have htk : (log ++ [HostEv.conn nm x1, HostEv.conn nm x2]).take (log.length + 1) = log ++ [HostEv.conn nm x1] := by
            rw [List.take_append]; simp
          rw [htk, subLog_snoc_ne (Ne.symm hnn), awaitsAt_snoc_ne (Ne.symm hnn)]
        · have htk : (log ++ [HostEv.conn nm x1, HostEv.conn nm x2]).take k = log ++ [HostEv.conn nm x1, HostEv.conn nm x2] :=
            List.take_of_length_le (by simp; omega)
          rw [htk, TcpLayerTopHandshakeHostLog.subLog_append]; simp only [subLog, Ne.symm hnn, ↓reduceIte, List.append_nil]
          have hsp : log ++ [HostEv.conn nm x1, HostEv.conn nm x2] = (log ++ [HostEv.conn nm x1]) ++ [HostEv.conn nm x2] := by simp
          rw [hsp, awaitsAt_snoc_ne (Ne.symm hnn), awaitsAt_snoc_ne (Ne.symm hnn)]
      have hrec_self :
          recordAt cs' ((log ++ [HostEv.conn nm x1, HostEv.conn nm x2]).take k) nm =
            stateOf (init ++ [inc'])
              ((subLog nm log).length + if k = log.length + 1 then 1 else 2) (awaitsAt nm log) := by
        unfold recordAt; simp only [cs', ↓reduceIte]
        rcases hk_cases with rfl | hge2
        · have htk : (log ++ [HostEv.conn nm x1, HostEv.conn nm x2]).take (log.length + 1) = log ++ [HostEv.conn nm x1] := by
            rw [List.take_append]; simp
          rw [htk, subLog_snoc_eq, haw1]; simp
        · have htk : (log ++ [HostEv.conn nm x1, HostEv.conn nm x2]).take k = log ++ [HostEv.conn nm x1, HostEv.conn nm x2] :=
            List.take_of_length_le (by simp; omega)
          have hne1 : k ≠ log.length + 1 := by omega
          rw [htk, hsub2, haw2]; simp [hne1]
      by_cases hn1 : n1 = nm
      · subst hn1
        rw [hrec_self] at h1
        rw [hrec_other n2 (Ne.symm hne)] at h2
        rcases hk_cases with rfl | hge2
        · simp only [↓reduceIte] at h1; exact huniq_tcb1 n2 p (Ne.symm hne) h1 h2
        · have hne1 : k ≠ log.length + 1 := by omega
          simp only [hne1, ↓reduceIte] at h1; exact huniq_tcb2 n2 p (Ne.symm hne) h1 h2
      · by_cases hn2 : n2 = nm
        · subst hn2
          rw [hrec_other n1 hn1] at h1
          rw [hrec_self] at h2
          rcases hk_cases with rfl | hge2
          · simp only [↓reduceIte] at h2; exact huniq_tcb1 n1 p hn1 h2 h1
          · have hne1 : k ≠ log.length + 1 := by omega
            simp only [hne1, ↓reduceIte] at h2; exact huniq_tcb2 n1 p hn1 h2 h1
        · rw [hrec_other n1 hn1] at h1
          rw [hrec_other n2 hn2] at h2
          have := huniq_all log.length n1 n2 p hne
          rw [List.take_length] at this
          exact this h1 h2
  -- 5. ActiveOpenUnique
  · intro i n x t l b r p hi hx hp n' hne'
    by_cases hilt : i < log.length
    · rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega), hrec_pre i (by omega) n']
      rw [List.take_append_of_le_length (by omega)] at hp
      have hp' : x.pair = some p ∨ ∃ c, incAt (cs n) (subLog n (log.take i)).length = some c ∧ c.pair = p := by
        rcases hp with h | ⟨c, hc, hcp⟩
        · exact Or.inl h
        · right
          by_cases hnn : n = nm
          · subst hnn
            simp only [cs', ↓reduceIte] at hc
            rw [hcs_nm]
            have hlt_tot : (subLog n (log.take i)).length < totalOwn (init ++ [inc]) := by
              rw [← htot]
              have hsplit : log = log.take i ++ HostEv.conn n x :: log.drop (i + 1) := by
                have hget : log[i] = HostEv.conn n x := Option.some.inj (by rwa [List.getElem?_eq_getElem hilt] at hi)
                conv_lhs => rw [← List.take_append_drop i log, List.drop_eq_getElem_cons hilt, hget]
              conv_rhs => rw [hsplit, TcpLayerTopHandshakeHostLog.subLog_append]
              simp [subLog]
            by_cases hki : (subLog n (log.take i)).length < totalOwn init
            · rw [incAt_append_left init [inc'] hki] at hc
              exact ⟨c, by rw [incAt_append_left init [inc] hki]; exact hc, hcp⟩
            · have hge : totalOwn init ≤ (subLog n (log.take i)).length := by omega
              rw [incAt_append_right init [inc'] hge] at hc
              have hlt_own : (subLog n (log.take i)).length - totalOwn init < inc.own.length := by
                rw [totalOwn_append, totalOwn_cons, totalOwn_nil] at hlt_tot; omega
              have hlt_own' : (subLog n (log.take i)).length - totalOwn init < inc'.own.length := by
                simp [inc']; omega
              simp only [incAt, hlt_own', ↓reduceIte, Option.some.injEq] at hc
              subst hc
              exact ⟨inc, by rw [incAt_append_right init [inc] hge]; simp [incAt, hlt_own], hcp⟩
          · simp only [cs', hnn, ↓reduceIte] at hc
            exact ⟨c, hc, hcp⟩
      exact hact_all i n x t l b r p hi hx hp' n' hne'
    · exfalso
      have hlen : i < log.length + 2 := by
        have := (List.getElem?_eq_some_iff.mp hi).1; simp at this; omega
      by_cases hi1 : i = log.length
      · subst hi1; simp at hi; obtain ⟨rfl, rfl⟩ := hi; rw [hx] at hno1; simp [Ev.isOpen] at hno1
      · have hi2 : i = log.length + 1 := by omega
        subst hi2; rw [List.getElem?_append_right (by omega)] at hi
        simp [show log.length + 1 - log.length = 1 by omega] at hi
        obtain ⟨rfl, rfl⟩ := hi; rw [hx] at hno2; simp [Ev.isOpen] at hno2
  · intro k n1 n2 aw1 aw2 different member1 member2
    by_cases before : k ≤ log.length
    · rw [List.take_append_of_le_length before, hrec_pre k before n1] at member1
      rw [List.take_append_of_le_length before, hrec_pre k before n2] at member2
      exact hlis_all k n1 n2 aw1 aw2 different member1 member2
    · let middle : Inc M := { inc with own := inc.own ++ [x1.ev] }
      have middleTotal : totalOwn (init ++ [middle]) = totalOwn (init ++ [inc]) + 1 := by
        simp [middle, totalOwn_append, totalOwn_cons, totalOwn_nil, Nat.add_assoc]
      have middleState : ∀ aw,
          stateOf (init ++ [inc']) (totalOwn (init ++ [inc]) + 1) aw =
          stateOf (init ++ [middle]) (totalOwn (init ++ [middle])) aw := by
        intro aw
        rw [← middleTotal]
        have extended : inc' = { middle with own := middle.own ++ [x2.ev] } := by
          simp [inc', middle, List.append_assoc]
        rw [extended]
        unfold stateOf
        rw [current_end, current_append_right init [_] (by simp)
          (by rw [totalOwn_append]; omega)]
        simp [current, totalOwn_append, totalOwn_cons, totalOwn_nil]
      have noPassive1 : ∀ t la, x1.ev ≠ .entry (.user t (.openPassive la)) := by
        intro t la same
        rw [same] at hno1
        cases hno1
      have noPassive2 : ∀ t la, x2.ev ≠ .entry (.user t (.openPassive la)) := by
        intro t la same
        rw [same] at hno2
        cases hno2
      have oldMember : ∀ n w,
          w ∈ (recordAt cs' ((log ++ [HostEv.conn nm x1, HostEv.conn nm x2]).take k) n).listening →
          w ∈ (recordAt cs (log.take log.length) n).listening := by
        intro n w member
        rw [List.take_length]
        by_cases same : n = nm
        · subst n
          have oldRecord : recordAt cs log nm =
              stateOf (init ++ [inc]) (totalOwn (init ++ [inc])) (awaitsAt nm log) := by
            simp only [recordAt, hcs_nm, htot]
          rw [oldRecord]
          by_cases firstOnly : k = log.length + 1
          · have historyPrefix : (log ++ [HostEv.conn nm x1, HostEv.conn nm x2]).take k = log ++ [HostEv.conn nm x1] := by
              rw [firstOnly, List.take_append]; simp
            rw [historyPrefix] at member
            simp only [recordAt, cs', ↓reduceIte] at member
            rw [subLog_snoc_eq, List.length_append, List.length_singleton, htot, middleState] at member
            rw [middleTotal, haw1] at member
            exact listening_snoc_extend_sub init inc x1.ev (awaitsAt nm log) (awaitsAt nm log)
              noPassive1 (fun _ => rfl) w member
          · have past : (log ++ [HostEv.conn nm x1, HostEv.conn nm x2]).length ≤ k := by simp; omega
            rw [List.take_of_length_le past] at member
            simp only [recordAt, cs', ↓reduceIte] at member
            rw [hsub2, List.length_append, htot] at member
            have extended : inc' = { middle with own := middle.own ++ [x2.ev] } := by
              simp [inc', middle, List.append_assoc]
            have counts : totalOwn (init ++ [inc]) + [x1, x2].length =
                totalOwn (init ++ [middle]) + 1 := by rw [middleTotal]; simp [Nat.add_assoc]
            rw [counts, extended] at member
            have intermediate := listening_snoc_extend_sub init middle x2.ev _ _ noPassive2
              (fun _ => by simpa [haw1] using haw2) w member
            rw [middleTotal] at intermediate
            exact listening_snoc_extend_sub init inc x1.ev (awaitsAt nm log) (awaitsAt nm log)
              noPassive1 (fun _ => rfl) w intermediate
        · have otherRecord : recordAt cs' ((log ++ [HostEv.conn nm x1, HostEv.conn nm x2]).take k) n =
              recordAt cs log n := by
            unfold recordAt
            simp only [cs', same, ↓reduceIte]
            by_cases firstOnly : k = log.length + 1
            · have historyPrefix : (log ++ [HostEv.conn nm x1, HostEv.conn nm x2]).take k = log ++ [HostEv.conn nm x1] := by
                rw [firstOnly, List.take_append]; simp
              rw [historyPrefix, subLog_snoc_ne (Ne.symm same), awaitsAt_snoc_ne (Ne.symm same)]
            · have past : (log ++ [HostEv.conn nm x1, HostEv.conn nm x2]).length ≤ k := by simp; omega
              rw [List.take_of_length_le past, TcpLayerTopHandshakeHostLog.subLog_append]
              simp only [subLog, Ne.symm same, ↓reduceIte, List.append_nil]
              have splitLog : log ++ [HostEv.conn nm x1, HostEv.conn nm x2] =
                  (log ++ [HostEv.conn nm x1]) ++ [HostEv.conn nm x2] := by simp
              rw [splitLog, awaitsAt_snoc_ne (Ne.symm same), awaitsAt_snoc_ne (Ne.symm same)]
          rw [otherRecord] at member
          exact member
      exact hlis_all log.length n1 n2 aw1 aw2 different
        (oldMember n1 aw1 member1) (oldMember n2 aw2 member2)
  · intro n named idx current member ended next
    have oldNamed : n ∈ names log := by
      rw [TcpLayerTopHandshakeHostLog.names_append] at named
      rcases List.mem_append.mp named with named | named
      · exact named
      · simp only [names, List.mem_cons, List.not_mem_nil, or_false] at named
        rcases named with rfl | rfl <;> exact hmem
    have oldReads := hrecs n oldNamed
    by_cases same : n = nm
    · subst n
      simp only [cs', ↓reduceIte] at member ⊢
      by_cases previous : idx < init.length
      · have oldMember : (init ++ [inc])[idx]? = some current := by
          rw [List.getElem?_append_left previous]
          rwa [List.getElem?_append_left previous] at member
        have takeSame : (init ++ [inc']).take (idx + 1) = (init ++ [inc]).take (idx + 1) := by
          rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
        obtain ⟨positive, bounded⟩ := toListen_k_bounds (subLog nm log) (init ++ [inc])
          idx current hfirst hlink hflat oldMember ended
        have blocked := blocked_old nm _ positive bounded
        have original := hto_listen nm hmem idx current (by rw [hcs_nm]; exact oldMember) ended next
        rw [hcs_nm] at original
        rw [takeSame]
        dsimp only at original ⊢
        by_cases successor : idx + 1 < init.length
        · rw [List.getElem?_append_left successor] at original ⊢
          cases following : init[idx + 1]? with
          | none => rw [following] at original; exact blocked.mpr original
          | some followingInc =>
            rw [following] at original
            exact ⟨original.1.trans blocked.symm, original.2.trans (not_congr blocked.symm)⟩
        · have boundary : idx + 1 = init.length := by omega
          have oldLast : (init ++ [inc])[idx + 1]? = some inc := by
            rw [boundary, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
          have newLast : (init ++ [inc'])[idx + 1]? = some inc' := by
            rw [boundary, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
          rw [oldLast] at original
          rw [newLast]
          exact ⟨original.1.trans blocked.symm, original.2.trans (not_congr blocked.symm)⟩
      · have boundary : idx = init.length := by
          have shorter := (List.getElem?_eq_some_iff.mp member).1
          simp only [List.length_append, List.length_singleton] at shorter
          omega
        subst idx
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at member
        simp only [List.getElem?_cons_zero, Option.some.injEq] at member
        subst current
        cases (hend_ns ended).symm.trans next
    · have sameRows : cs' n = cs n := by simp [cs', same]
      rw [sameRows] at member ⊢
      obtain ⟨positive, bounded⟩ := toListen_k_bounds (subLog n log) (cs n) idx current
        oldReads.1 oldReads.2.1 oldReads.2.2.2.2.2.1 member ended
      have blocked := blocked_old n _ positive bounded
      have original := hto_listen n oldNamed idx current member ended next
      dsimp only at original ⊢
      cases following : (cs n)[idx + 1]? with
      | none => rw [following] at original; exact blocked.mpr original
      | some followingInc =>
        rw [following] at original
        exact ⟨original.1.trans blocked.symm, original.2.trans (not_congr blocked.symm)⟩
  -- Pairwise times
  · rw [List.pairwise_append]
    refine ⟨hpw, List.pairwise_cons.mpr ⟨fun y hy => ?_, List.pairwise_singleton _ _⟩,
      fun a ha b hb ta tb hta htb => ?_⟩
    · rw [List.mem_singleton] at hy; subst hy; exact htime12
    · rw [List.mem_cons, List.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact htime1 a ha ta tb hta htb
      · exact htime2 a ha ta tb hta htb

end TcpLayerTopHandshakeIcmpSpecs

#print axioms TcpLayerTopHandshakeIcmpSpecs.icmpPathMtuFeedback_ipv6_none
#print axioms TcpLayerTopHandshakeIcmpSpecs.icmpPathMtuFeedback_ipv4_explicit_none
#print axioms TcpLayerTopHandshakeIcmpSpecs.icmpPathMtuFeedback_ipv4_legacy_none
#print axioms TcpLayerTopHandshakeIcmpSpecs.path_mtu_below_floor
