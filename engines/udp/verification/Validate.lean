import Receive
import Outputs
import ProtoBridge

/-! # Validating a datagram

`validate_refines`: the engine's `validate` gives the spec's `validate`, on
every datagram: the first failing reason in the spec's order (RFC 768
Fields, RFC 8200 8.1, RFC 1122 4.1.3.4, 4.1.3.6), or the header. The
checksum test is the spec's `sumChecks`, through `checksum_refines`.
`receive_refines`: `receive` takes the spec's `receive` transition on every
datagram: drop, delivery within the receive buffer, `full`, or `unreachable`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_udp UdpRefines UdpEngine Wire
open fictionet_core.net.header fictionet_core.endpoints

namespace UdpValidate

/-- The number a big-endian 16-bit field holds. -/
local notation "num " x => core.num.U16.from_be_bytes x

variable {P B : Type} {N M : Usize}

/-- A header as the spec's. -/
def hdr (h : fictionet_proto_udp.udp.Header) : UdpSpec.Header :=
  ⟨(num h.source).val, (num h.destination).val, (num h.length).val, (num h.checksum).val⟩

def valRes : core.result.Result fictionet_proto_udp.udp.Header DropReason →
    Except UdpSpec.DropReason UdpSpec.Header
  | .Ok h => .ok (hdr h)
  | .Err e => .error (reason e)

theorem beNat_two (x y : U8) : beNat [x, y] = UdpSpec.word (octet x) (octet y) := by
  simp [beNat, UdpSpec.word_val, octet]
  ring

theorem eight (l : List U8) (h8 : 8 ≤ l.length) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 rest, l = b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest := by
  match l, h8 with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, _ => exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩

/-- The spec reads the same header from at least 8 octets. -/
theorem spec_header (l : List U8) (h8 : 8 ≤ l.length) :
    UdpSpec.header (l.map octet) = some (hdr (UdpHeader.headerValue l)) := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, rfl⟩ := eight l h8
  have v : ∀ k, k + 2 ≤ 8 → (UdpHeader.field16 (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) k).val =
      beNat (((b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest).drop k).take 2) :=
    fun k h => UdpHeader.field16_val _ k (by simp; omega)
  simp only [List.map_cons, UdpSpec.header_eight, hdr, UdpHeader.source_num, UdpHeader.destination_num,
    UdpHeader.length_num, UdpHeader.checksum_num, v 0 (by omega),
    v 2 (by omega), v 4 (by omega), v 6 (by omega)]
  simp [beNat_two]

/-- The spec finds no header in fewer than 8 octets. -/
theorem spec_header_short (l : List U8) (h8 : l.length < 8) : UdpSpec.header (l.map octet) = none := by
  match l, h8 with
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | [_, _, _], _ => rfl
  | [_, _, _, _], _ => rfl
  | [_, _, _, _, _], _ => rfl
  | [_, _, _, _, _, _], _ => rfl
  | [_, _, _, _, _, _, _], _ => rfl

/-- The checksum over a received datagram is zero exactly when the spec's
sum is a multiple of 65535, for a positive sum. -/
theorem zero_iff (S : Nat) (hS : 0 < S) : (65535 - foldCarries S = 0) ↔ S % 65535 = 0 := by
  rw [foldCarries_eq]
  split <;> omega

/-- The words of a datagram's first `len` octets: its four header words,
then its data's. -/
theorem words_take (l : List U8) (len : Nat) (h8 : 8 ≤ len) (hl : 8 ≤ l.length) :
    UdpSpec.words ((l.map octet).take len) =
      (UdpHeader.field16 l 0).val + (UdpHeader.field16 l 2).val + (UdpHeader.field16 l 4).val +
        (UdpHeader.field16 l 6).val + UdpSpec.words (((l.drop 8).take (len - 8)).map octet) := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, rfl⟩ := eight l hl
  have v : ∀ k, k + 2 ≤ 8 → (UdpHeader.field16 (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) k).val =
      beNat (((b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest).drop k).take 2) :=
    fun k h => UdpHeader.field16_val _ k (by simp; omega)
  rw [v 0 (by omega), v 2 (by omega), v 4 (by omega), v 6 (by omega)]
  obtain ⟨k, rfl⟩ : ∃ k, len = k + 8 := ⟨len - 8, by omega⟩
  simp only [List.map_cons, List.take_succ_cons, Nat.add_sub_cancel, List.drop_succ_cons,
    List.drop_zero, List.take, List.map_take]
  simp only [UdpSpec.words, beNat_two]
  omega

theorem slice_len_le (l : List U8) (a b : Nat) (h : l.length ≤ Usize.max) :
    (l.slice a b).length ≤ Usize.max := by
  simp only [List.slice, List.length_take, List.length_drop]
  omega

/-- The engine's test for a whole header with a zero Checksum field is the
spec's `zeroChecksumField`. -/
theorem zero_checksum_field_spec (sl : Slice U8) :
    zero_checksum_field sl = ok (UdpSpec.zeroChecksumField (sl.val.map octet)) := by
  unfold zero_checksum_field UdpSpec.zeroChecksumField
  by_cases h8 : sl.val.length < 8
  · have hlt : Slice.len sl < fictionet_proto_udp.udp.HEADER_LEN :=
      (UScalar.lt_equiv _ _).mpr (by rw [Slice.len_val, header_len_val]; exact h8)
    simp [hlt, spec_header_short _ h8]
  · have hlt : ¬ Slice.len sl < fictionet_proto_udp.udp.HEADER_LEN := fun h' =>
      h8 (by have := (UScalar.lt_equiv _ _).mp h'; rwa [Slice.len_val, header_len_val] at this)
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rest, hl⟩ := eight sl.val (by omega)
    have i6 : Slice.index_usize sl 6#usize = ok b6 := by
      rw [slice_index sl 6#usize (by simp; omega)]; simp [hl]
    have i7 : Slice.index_usize sl 7#usize = ok b7 := by
      rw [slice_index sl 7#usize (by simp; omega)]; simp [hl]
    obtain ⟨w, hw, hwv⟩ := word_spec b6 b7
    have hc : (hdr (UdpHeader.headerValue sl.val)).checksum = w.val := by
      simp only [hdr, UdpHeader.checksum_num]
      rw [UdpHeader.field16_val _ 6 (by omega), hwv, hl]
      simp [beNat_two]
    rw [spec_header _ (by omega)]
    simp only [hlt, ↓reduceIte, i6, i7, hw, bind_ok, hc]
    by_cases hz : w = 0#u16
    · simp [hz]
    · have hz' : w.val ≠ 0 := fun h0 => hz (UScalar.eq_of_val_eq h0)
      simp [hz, hz']

/-- RFC 8200 8.1: the engine's test for an IPv6 datagram with a zero Checksum
field is the spec's. -/
theorem ipv6_zero_checksum_spec (src : Address) (sl : Slice U8) :
    ipv6_zero_checksum src sl =
      ok (decide ((addr src).isV4 = false ∧ UdpSpec.zeroChecksumField (sl.val.map octet) = true)) := by
  unfold ipv6_zero_checksum
  simp only [is_v4_spec, bind_ok, zero_checksum_field_spec]
  cases (addr src).isV4 <;> simp

/-- Validation, as the spec's `validate`, on every datagram. -/
theorem validate_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes)
    (s : Udp P B N M) (p : Datagram B) :
    ∃ r, Udp.validate ipI asRef s p = ok r ∧
      valRes r = UdpSpec.validate s.config.require_checksum (datagram bytes p) := by
  obtain ⟨sl, hsl, hslv⟩ := hasRef p.bytes
  have hdb : StackBoundary.Datagram.bytes (datagram bytes p) = sl.val.map octet := by simp [datagram, hslv]
  unfold Udp.validate UdpSpec.validate
  rw [hdb]
  simp only [same_family_spec, bind_ok, datagram, UdpSpec.invalidSource_eq]
  by_cases hf : UdpSpec.sameFamily (addr p.source) (addr p.destination) = true
  · simp only [hf, ↓reduceIte, not_true_eq_false, hsl, bind_ok, ipv6_zero_checksum_spec]
    by_cases hz6 : (addr p.source).isV4 = false ∧ UdpSpec.zeroChecksumField (sl.val.map octet) = true
    · exact ⟨.Err .Ipv6ZeroChecksum, by simp [hz6], by simp [hz6, valRes, reason]⟩
    simp only [hz6, decide_false, Bool.false_eq_true, ↓reduceIte, is_group_spec, bind_ok]
    by_cases hg : UdpSpec.groupDestination (addr p.source) = true
    · exact ⟨.Err .InvalidSource, by simp [hg], by simp [hg, valRes, reason]⟩
    · simp only [hg, Bool.false_eq_true, ↓reduceIte, bind_ok, UdpReceive.header_spec]
      by_cases h8 : sl.val.length < 8
      · refine ⟨.Err .Short, ?_, ?_⟩
        · simp [h8, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
        · simp [spec_header_short _ h8, valRes, reason]
      · rw [spec_header _ (by omega)]
        have hlen := UdpHeader.field16_val sl.val 4 (by omega)
        by_cases hr : beNat ((sl.val.drop 4).take 2) < 8
        · refine ⟨.Err .BadLength, ?_, ?_⟩
          · simp [h8, hr, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
          · have : (hdr (UdpHeader.headerValue sl.val)).length < 8 := by
              simp only [hdr, UdpHeader.length_num]; omega
            simp [this, valRes, reason]
        · simp only [h8, hr, ↓reduceIte, core.result.Result.Insts.CoreOpsTry.branch, bind_ok, lift,
            Pz.u16_get]
          generalize hv : UdpHeader.headerValue sl.val = v
          have hvl : (num v.length).val = beNat ((sl.val.drop 4).take 2) := by
            rw [← hv]; exact hlen
          have hlv := core.convert.num.FromUsizeU16.from_val_eq (num v.length)
          have hl8 : ¬ (hdr v).length < 8 := by simp only [hdr]; omega
          by_cases hbl : sl.val.length < (num v.length).val
          · have hlt : Slice.len sl < core.convert.num.FromUsizeU16.from (num v.length) :=
              (UScalar.lt_equiv _ _).mpr (by rw [Slice.len_val, hlv]; exact hbl)
            refine ⟨.Err .BadLength, by simp [hlt], ?_⟩
            have hc : (hdr v).length < 8 ∨ (sl.val.map octet).length < (hdr v).length := by
              right; simp [hdr]; exact hbl
            simp only [hc, ↓reduceIte, valRes, reason]
          · have hlt : ¬ Slice.len sl < core.convert.num.FromUsizeU16.from (num v.length) := fun h' =>
              hbl (by have := (UScalar.lt_equiv _ _).mp h'; rwa [Slice.len_val, hlv] at this)
            have hcond : ¬ ((hdr v).length < 8 ∨ (sl.val.map octet).length < (hdr v).length) := by
              simp [hdr] at hl8 ⊢; omega
            simp only [hlt, ↓reduceIte, hcond]
            by_cases hz : (num v.checksum) = 0#u16
            · have hz' : (hdr v).checksum = 0 := by simp [hdr, hz]
              simp only [hz, ↓reduceIte, hz']
              by_cases hc : s.config.require_checksum = true
              · exact ⟨.Err .NoChecksum, by simp [hc], by simp [hc, valRes, reason]⟩
              · exact ⟨.Ok v, by simp [hc], by simp [hc, valRes]⟩
            · have hz' : (hdr v).checksum ≠ 0 := by
                simp only [hdr]; intro h0; exact hz (UScalar.eq_of_val_eq h0)
              simp only [hz, ↓reduceIte, hz']
              -- The data the checksum covers.
              have hok : (fictionet_proto_udp.udp.HEADER_LEN ≤ core.convert.num.FromUsizeU16.from (num v.length) ∧
                  core.convert.num.FromUsizeU16.from (num v.length) ≤ sl.length) :=
                ⟨(UScalar.le_equiv _ _).mpr (by rw [header_len_val, hlv]; simp [hdr] at hl8; omega),
                  by rw [Slice.length, hlv]; omega⟩
              have hdata : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) sl
                  { start := fictionet_proto_udp.udp.HEADER_LEN,
                    «end» := core.convert.num.FromUsizeU16.from (num v.length) } =
                  ok (Slice.from (sl.val.slice 8 (num v.length).val) (by
                    exact slice_len_le sl.val 8 (num v.length).val sl.property)) := by
                simp [core.slice.index.Slice.index,
                  core.slice.index.SliceIndexRangeUsizeSlice.index, hok, header_len_val, hlv]
                omega
              rw [hdata, bind_ok]
              obtain ⟨c, hc, hcv⟩ := Library.ok_of_spec (UdpChecksumSpec.checksum_refines p.source
                p.destination ((num v.source), (num v.destination)) (num v.length) (num v.checksum)
                (Slice.from (sl.val.slice 8 (num v.length).val) (by
                  exact slice_len_le sl.val 8 (num v.length).val sl.property)))
              rw [hc, bind_ok]
              simp only [Slice.from_val] at hcv
              have hw := words_take sl.val (num v.length).val (by simp [hdr] at hl8; omega) (by omega)
              have f0 : (UdpHeader.field16 sl.val 0) = (num v.source) := by rw [← hv]; rfl
              have f2 : (UdpHeader.field16 sl.val 2) = (num v.destination) := by rw [← hv]; rfl
              have f4 : (UdpHeader.field16 sl.val 4) = (num v.length) := by rw [← hv]; rfl
              have f6 : (UdpHeader.field16 sl.val 6) = (num v.checksum) := by rw [← hv]; rfl
              rw [f0, f2, f4, f6] at hw
              have hcs : (num v.checksum).val ≠ 0 := fun h0 => hz (UScalar.eq_of_val_eq h0)
              have hsum : UdpSpec.sumChecks (addr p.source) (addr p.destination)
                  ((sl.val.map octet).take (hdr v).length) (hdr v).length ↔ c.val = 0 := by
                rw [hcv, zero_iff _ (by omega)]
                simp only [UdpSpec.sumChecks, hdr, hw, List.slice]
                constructor <;> intro h0 <;> omega
              by_cases hc0 : c = 0#u16
              · have hs' := hsum.mpr (by rw [hc0]; rfl)
                exact ⟨.Ok v, by simp [hc0], by simp [hs', valRes]⟩
              · have hs' : ¬ UdpSpec.sumChecks (addr p.source) (addr p.destination)
                    ((sl.val.map octet).take (hdr v).length) (hdr v).length :=
                  fun h' => hc0 (UScalar.eq_of_val_eq (hsum.mp h'))
                exact ⟨.Err .BadChecksum, by simp [hc0], by simp [hs', valRes, reason]⟩
  · exact ⟨.Err .FamilyMismatch, by simp [hf], by simp [hf, valRes, reason]⟩

/-- A datagram from IP, as the spec's `receive` (RFC 768 Fields, RFC 1122
4.1.1, 4.1.3): an invalid one is dropped under its first failing reason; a
valid one goes, whole, to the endpoint demultiplexing finds when its receive
buffer has room for its Length, is dropped as `full` otherwise, and with no
endpoint goes to `unreachable`. Every datagram leaves its verdict: the
engine's, set as `ip_input` sets it, is the spec's. -/
theorem receive_refines (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes)
    (s : Udp P B N M) (a : UdpSpec.State) (h : Rel bytes s a) (p : Datagram B) :
    ∃ v s', Udp.receive ipI asRef s p = ok (v, s') ∧
      Rel bytes { s' with verdict := some v } (UdpSpec.receive a (datagram bytes p)) ∧
        s'.ip = s.ip := by
  obtain ⟨r, hr, hrv⟩ := validate_refines bytes ipI asRef hasRef s p
  unfold Udp.receive UdpSpec.receive
  rw [hr, bind_ok, h.checksum, ← hrv]
  cases r with
  | Err e => exact h.release bytes ipI asRef e
  | Ok v =>
    have hval := UdpSpec.validated_length _ _ _ hrv.symm
    simp only [valRes, hdr] at hval ⊢
    simp only [Pz.u16_get, bind_ok]
    obtain ⟨o, ho, hob, hoo⟩ := lookup_refines ipI asRef s a h.bound p.specific_destination
      (num v.destination)
    have hsd : (datagram bytes p).specificDestination = addr p.specific_destination := rfl
    rw [ho, bind_ok, hsd, ← hob]
    cases o with
    | none => exact UdpOutputs.unreachable_refines bytes ipI asRef s a h p
    | some i =>
      obtain ⟨hi, k, hk⟩ := hoo i rfl
      cases hrow : s.bindings.table.rows.val[i.val] with
      | none => rw [hrow] at hk; cases hk
      | some kv =>
        rcases kv with ⟨k', w⟩
        rw [hrow] at hk
        simp only [TableProofs.keyOf, Option.some.injEq] at hk
        subst hk
        have hrb' : rowBinding s.bindings.table (some i) = some (binding k') := by
          simp [rowBinding, List.getElem?_eq_getElem hi, hrow, TableProofs.keyOf]
        rw [hrb']
        simp only
        have hii : i.val < s.inboxes.val.length := by rw [inboxes_length]; exact hi
        have hgetv : Endpoints.get s.bindings i = ok (some w) := by
          rw [EndpointsProofs.get_spec, List.getElem?_eq_getElem hi, hrow]; rfl
        obtain ⟨gback, hget, hgb⟩ := EndpointsProofs.get_mut_spec s.bindings i
        have hgv : (s.bindings.table.rows.val[i.val]?).bind TableProofs.valueOf = some w := by
          rw [List.getElem?_eq_getElem hi, hrow]; rfl
        rw [hgv] at hget
        obtain ⟨⟨sel, ibk⟩, hacc, hsel, hibk⟩ :=
          TableProofs.ok_of_spec (Array.index_mut_usize_spec s.inboxes i hii)
        subst hsel
        subst hibk
        have hrowok := h.row i.val hi
        rw [hrow] at hrowok
        obtain ⟨xs, hq, hm, huv, hrp, hd⟩ := hrowok
        have hkb : binding k' ∈ a.bound := (h.bound.1 k').mp ⟨i.val, hi, by rw [hrow]; rfl⟩
        have hwithin := h.within _ hkb
        have hbuf := h.buffer
        have hlv := core.convert.num.FromUsizeU16.from_val_eq (num v.length)
        have hdl : (datagram bytes p).bytes = bytes p.bytes := rfl
        rw [hdl] at hval
        have hpl : ∀ u : Nat, u + (UdpSpec.received (datagram bytes p)
            ⟨(num v.source).val, (num v.destination).val, (num v.length).val, (num v.checksum).val⟩).payload.length + 8 =
            u + (num v.length).val := by
          intro u
          simp only [UdpSpec.received, hdl, List.length_drop, List.length_take]
          omega
        rw [hpl]
        obtain ⟨room, hroom, hroomv⟩ := Library.ok_of_spec (Usize.sub_spec
          (x := s.config.receive_buffer) (y := w.used) (by rw [huv, ← hbuf]; exact hwithin))
        by_cases hfull : a.receiveBuffer < UdpSpec.used a (binding k') + (num v.length).val
        · simp only [hfull, ↓reduceIte]
          obtain ⟨vr, s', hd', hrel, hsip⟩ := h.release bytes ipI asRef .Full
          refine ⟨vr, s', ?_, hrel, hsip⟩
          have hltv : room.val < (num v.length).val := by rw [hroomv.1, huv, ← hbuf]; omega
          simp [lift, hgetv, hroom, hltv, hd']
        · have hgev : ¬ room.val < (num v.length).val := by rw [hroomv.1, huv, ← hbuf]; omega
          obtain ⟨hv8, hvb⟩ := hval
          simp only [hfull, ↓reduceIte]
          have hlen : xs.length = (a.inbox (binding k')).length := by rw [← hm]; simp
          have hcount := UdpSpec.used_bounds_deliveries a (binding k')
          have hroomM : xs.length < M.val := by
            have := h.fits
            have := h.reportsWithin _ hkb
            have : 8 * (xs.length + 1) ≤ a.receiveBuffer + 8 * a.reportCapacity := by omega
            omega
          let rcv : Received B := ⟨p.source, (num v.source), p.destination, p.specific_destination,
            (num v.destination), p.bytes,
            ⟨fictionet_proto_udp.udp.HEADER_LEN, core.convert.num.FromUsizeU16.from (num v.length)⟩,
            p.options, p.tos, (num v.checksum) != 0#u16⟩
          obtain ⟨res, q, hpush, hcase⟩ := QueueProofs.push_spec _ xs hq (.Datagram rcv)
          rcases hcase with ⟨_, hok, hq'⟩ | ⟨hbad, _, _⟩
          swap
          · omega
          subst hok
          obtain ⟨u, hu, huv'⟩ := Library.ok_of_spec (Usize.add_spec (x := w.used)
            (y := core.convert.num.FromUsizeU16.from (num v.length)) (by
              rw [hlv]; have := s.config.receive_buffer.hmax; scalar_tac))
          have hdel : delivery bytes (.Datagram rcv) = .datagram (UdpSpec.received (datagram bytes p)
              ⟨(num v.source).val, (num v.destination).val, (num v.length).val, (num v.checksum).val⟩) := by
            have hcz : ((num v.checksum) != 0#u16) = !decide ((num v.checksum).val = 0) := by
              by_cases hz : (num v.checksum).val = 0
              · have : (num v.checksum) = 0#u16 := UScalar.eq_of_val_eq hz
                simp [this]
              · have : (num v.checksum) ≠ 0#u16 := fun h0 => hz (by rw [h0]; rfl)
                simp [this, hz]
            simp [delivery, received, rcv, UdpSpec.received, datagram, hlv, header_len_val, hcz]
          have hdok : DeliveryOk bytes (.Datagram rcv) := by
            have he : rcv.data.«end».val = (num v.length).val := hlv
            have hs : rcv.data.start.val = 8 := header_len_val
            have hb : rcv.bytes = p.bytes := rfl
            exact ⟨hs, by rw [he]; exact hv8, by rw [he, hb]; exact hvb⟩
          let s' : Udp P B N M :=
            { s with bindings := gback (some { w with used := u }), inboxes := s.inboxes.set i q }
          refine ⟨.Release, s', by simp [lift, hgetv, hroom, hgev, hacc, hpush, hget, hu, rcv, s'],
            ?_, rfl⟩
          suffices hset : Rel bytes s' (UdpSpec.enqueue a (binding k') (.datagram
              (UdpSpec.received (datagram bytes p)
                ⟨(num v.source).val, (num v.destination).val, (num v.length).val, (num v.checksum).val⟩))) from
            hset.setVerdict bytes .Release
          rw [enqueue_eq]
          have hused' : UdpSpec.used (setInbox a (binding k') (a.inbox (binding k') ++
              [delivery bytes (.Datagram rcv)])) (binding k') =
              UdpSpec.used a (binding k') + (num v.length).val := by
            rw [used_eq, used_eq]
            simp only [setInbox, ↓reduceIte, List.map_append, List.sum_append, List.map_cons,
              List.map_nil, List.sum_cons, List.sum_nil, cost_delivery bytes _ hdok]
            simp [rcv, hlv]
          have hreports' : UdpSpec.reports (setInbox a (binding k') (a.inbox (binding k') ++
              [delivery bytes (.Datagram rcv)])) (binding k') = UdpSpec.reports a (binding k') := by
            rw [reports_eq, reports_eq]
            simp [setInbox, delivery, specCount]
          rw [← hdel]
          exact h.set_row bytes i hi k' w hrow _ { w with used := u } q _
            (by rw [hgb, modify_put _ _ hi k' w _ hrow])
            ⟨xs ++ [.Datagram rcv], hq', by simp [setInbox, hm],
              by rw [hused']; show u.val = _; rw [huv', hlv, huv],
              by rw [hreports']; exact hrp,
              fun d hd' => by
                rcases List.mem_append.mp hd' with hx | hx
                · exact hd d hx
                · simp at hx; subst hx; exact hdok⟩
            (by rw [hused']; omega)
            (by rw [hreports']; exact h.reportsWithin _ hkb) s.full
            (by rw [h.full, fullCount_setInbox_same a _ _ h.nodup hkb hreports'])

/-- Protocol and engine joined, for receiving: on every datagram from IP,
the engine's validation takes the outcome the UDP protocol spec recommends
(`Udp.ReceiveRecommended`, RFC 768, RFC 8200 8.1, RFC 1122 4.1.3.4 to
4.1.3.6). A datagram it accepts is accepted there with the meaning the engine
delivers; one it discards may be discarded there, logged as the engine counts
it (an IPv6 zero checksum under its own count). `ha` says the IP header's
addresses are of one family; `invalid` is IP's classification of invalid
sources, and `hip` says IP handed up none (RFC 1122 4.1.3.6); `hsd` is IP's
fact about the specific destination at a host with addresses `addresses`,
which `UdpBridge.fromIp_valid` gives from the interface's `UdpSpec.FromIp`. -/
theorem validate_wire (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes)
    (s : Udp P B N M) (p : Datagram B) (addrs : Udp.IpAddrs) (addresses : List UdpSpec.Address)
    (invalid : UdpSpec.Address → Bool)
    (ha : UdpBridge.addrsOf (addr p.source) (addr p.destination) = some addrs)
    (hip : invalid (addr p.source) = false)
    (hsd : Udp.SpecificDestinationValid
      (UdpBridge.recvCtx (datagram bytes p) s.config.require_checksum addrs addresses invalid)) :
    ∃ r, Udp.validate ipI asRef s p = ok r ∧
      match r with
      | .Ok v => Udp.ReceiveRecommended
          (UdpBridge.recvCtx (datagram bytes p) s.config.require_checksum addrs addresses invalid)
          ((bytes p.bytes).map UdpSpec.toU)
          (.accept (UdpBridge.delivered (datagram bytes p) (hdr v) addrs))
      | .Err e => ∃ re, Udp.ReceiveRecommended
          (UdpBridge.recvCtx (datagram bytes p) s.config.require_checksum addrs addresses invalid)
          ((bytes p.bytes).map UdpSpec.toU)
          (.reject re (UdpBridge.logged (reason e)) (UdpBridge.zeroLogged (reason e))) := by
  obtain ⟨r, hr, hrv⟩ := validate_refines bytes ipI asRef hasRef s p
  refine ⟨r, hr, ?_⟩
  cases r with
  | Ok v =>
    exact Udp.acceptRecommended
      (UdpBridge.validate_accepts _ (datagram bytes p) (hdr v) hrv.symm addrs ha hip hsd)
  | Err e =>
    exact UdpBridge.validate_rejects _ (datagram bytes p) (reason e) hrv.symm addrs ha

/-- A datagram is delivered to at most one endpoint, the one the spec's
`lookup` names for its specific destination and Destination Port; every
other endpoint's deliveries are unchanged. -/
theorem receive_isolation (bytes : B → List UdpSpec.Octet) (ipI : Ip P)
    (asRef : core.convert.AsRef B (Slice U8)) (hasRef : AsRefLaw asRef bytes)
    (s : Udp P B N M) (a : UdpSpec.State) (h : Rel bytes s a) (p : Datagram B) (c : Binding)
    (hc : ∀ hd, UdpSpec.validate a.requireChecksum (datagram bytes p) = .ok hd →
      UdpSpec.lookup a (addr p.specific_destination) hd.dstPort ≠ some (binding c)) :
    ∃ v s', Udp.receive ipI asRef s p = ok (v, s') ∧ Holding bytes s' c (a.inbox (binding c)) := by
  obtain ⟨v, s', hs', hrel, -⟩ := receive_refines bytes ipI asRef hasRef s a h p
  refine ⟨v, s', hs', ?_⟩
  have : Holding bytes s' c _ := holding_of_rel bytes _ _ hrel c
  suffices he : (UdpSpec.receive a (datagram bytes p)).inbox (binding c) = a.inbox (binding c) by
    rwa [he] at this
  unfold UdpSpec.receive
  split
  · rfl
  · rename_i hd hv
    have hl := hc hd hv
    split
    · rename_i k hk
      dsimp only
      split
      · rfl
      · simp only [UdpSpec.release, UdpSpec.enqueue]
        have : binding c ≠ k := fun e' => hl (by
          have hk' : UdpSpec.lookup a (addr p.specific_destination) hd.dstPort = some k := hk
          rw [hk', e'])
        simp [this]
    · unfold UdpSpec.unreachable
      split <;> rfl

#print axioms validate_refines
#print axioms validate_wire
#print axioms receive_isolation
#print axioms receive_refines

end UdpValidate
