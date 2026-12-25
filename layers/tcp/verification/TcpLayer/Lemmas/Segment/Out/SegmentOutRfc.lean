import CodecMeaning.Copy
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import TcpProtoSpec.Endpoint
import RttProofs
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.BeginEstablishedSpec
import TcpLayer.Lemmas.Segment.Out.BeginEstablishedTotal
import TcpLayer.Lemmas.Segment.Out.BuiltText
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Segment.Out.PlanOk
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Output.BeginSyn
import TcpLayer.Effect.Output.Write
import TcpLayer.Effect.Seq.Min64

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TcpLayerSegmentOut

open TcpLayerAcceptable (sub0_spec ok_of_spec)
open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok mul_ok usize_lt cast_usize_u64
  cast_u64_usize)

set_option quotPrecheck false in
/-- The board of a table: its first `len` rows, each `(start, end)`. A
notation, so no statement mentions a definition of this package. -/
local notation "board⟦" rows ", " len "⟧" =>
  List.map
    (fun r : fictionet_layer_tcp.assemble.Run =>
      (UScalar.val (fictionet_layer_tcp.assemble.Run.start r),
        UScalar.val (fictionet_layer_tcp.assemble.Run.«end» r)))
    (List.take (UScalar.val len) (rows).val)

section plan
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Octets of the translation as the spec's octets. -/
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

/-- The IP layer of the translation as the spec's. -/
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

/-- Given a header `(sum, s2)` matching `HlOut`, `hdrR`, and `Holds` (from either
`segment.begin_established` or `segment.begin`), finishing `write`'s text-copy and
`seal` steps yields `rfc/tcp`'s encoding of `segOf o [] payload`. -/
theorem finish_write_ok (c : conn.Conn B E) (b : output.Built) (o : fictionet_proto_tcp.segment.Outgoing)
    (out out' s1 s2 : Slice U8) (back : Slice U8 → Slice U8) (text : Usize)
    (sum : fictionet_codec.checksum.Internet)
    (hol : out.length = b.header.val + text.val)
    (htv : text.val = b.plan.text.val % 2 ^ System.Platform.numBits)
    (hsz : b.plan.text.val % 2 ^ System.Platform.numBits + 8 ≤ Usize.max)
    (hs1l : s1.length = b.header.val)
    (hback : ∀ s', (back s').val = out.val.setSlice! 0 s'.val)
    (hhl : TcpSegmentRfc.HlOut c.ends.network o 0 text.val (some (Slice.len s1)))
    (hs2v : s2.val = TcpSegmentRfc.hdrR o [] s1.length)
    (hsum : CodecMeaning.Holds sum (TcpSegmentRfc.pseudoBytes c.ends.network (s1.length + text.val) ++ s2.val))
    (hbuf : ∃ st, iR.as_ref c.send_buffer.storage = ok st)
    (h : (do
      let (out1, sum1) ←
        if text > 0#usize then do
          let i5 ← seq.sub0 b.plan.seq c.incarnation.send.una
          let (s4, index_mut_back1) ←
            core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (back s2)
              { start := b.header }
          let (s5, s6) ← output.Conn.copy_text iR iM eR eM c sum (UScalar.cast .Usize i5) s4
          ok (index_mut_back1 s6, s5)
        else ok (back s2, sum)
      let (s4, index_mut_back1) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeToUsizeSlice U8) out1
          { «end» := b.header }
      let s5 ← fictionet_proto_tcp.segment.seal s4 sum1
      ok (true, index_mut_back1 s5)) = ok (true, out')) :
    ∃ (st : Slice U8) (s : TcpProtoSpec.Segment),
      iR.as_ref c.send_buffer.storage = ok st ∧
      ⟪out'.val⟫ = TcpProtoSpec.WireRoundTrip.encode net⟦c.ends.network⟧ s ∧
      TcpProtoSpec.Encodes net⟦c.ends.network⟧ (TcpProtoSpec.WireRoundTrip.sent net⟦c.ends.network⟧ s)
        ⟪out'.val⟫ ∧
      s.header.seq = UInt32.ofNat o.sequence.val ∧
      s.header.ack = UInt32.ofNat o.acknowledgment.val ∧
      s.header.flags = TcpProtoSpec.Flags.ofNat o.flags.val ∧
      s.data.length = b.plan.text.val % 2 ^ System.Platform.numBits ∧
      s.data = ⟪((st.val ++ st.val).drop
          (if c.send_buffer.start.val + (b.plan.seq.val - c.incarnation.send.una.val) % 2 ^ System.Platform.numBits <
              st.length
            then c.send_buffer.start.val + (b.plan.seq.val - c.incarnation.send.una.val) % 2 ^ System.Platform.numBits
            else c.send_buffer.start.val + (b.plan.seq.val - c.incarnation.send.una.val) % 2 ^ System.Platform.numBits -
              st.length)).take
          (b.plan.text.val % 2 ^ System.Platform.numBits)⟫ := by
  have hs2l : s2.val.length = b.header.val := by
    rw [hs2v, hdrR_length _ _ _ (by
      simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl
      simp only [List.length_nil]; omega)]
    exact hs1l
  have hout1_base : (back s2).val = s2.val ++ out.val.drop b.header.val := by
    rw [hback]; unfold List.setSlice!
    simp only [List.take_zero, List.nil_append, Nat.zero_add]
    rw [show min s2.val.length (out.val.length - 0) = b.header.val by
      simp only [Slice.length] at hol; omega, List.take_of_length_le (by omega)]
  obtain ⟨⟨out1, sum1⟩, hmid, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  -- Both text > 0 and text = 0 yield a payload slice `s4` of length `text.val` with `out1 = s2 ++ s4` and `sum1 = foldl s4 sum`.
  have hmid_facts : ∃ (st : Slice U8) (s4 : Slice U8),
      iR.as_ref c.send_buffer.storage = ok st ∧
      out1.val = s2.val ++ s4.val ∧
      s4.val.length = text.val ∧
      sum1 = s4.val.foldl CodecMeaning.ibyte sum ∧
      s4.val = ((st.val ++ st.val).drop
        (if c.send_buffer.start.val + (b.plan.seq.val - c.incarnation.send.una.val) % 2 ^ System.Platform.numBits <
            st.length
          then c.send_buffer.start.val + (b.plan.seq.val - c.incarnation.send.una.val) % 2 ^ System.Platform.numBits
          else c.send_buffer.start.val + (b.plan.seq.val - c.incarnation.send.una.val) % 2 ^ System.Platform.numBits -
            st.length)).take text.val := by
    split at hmid
    · obtain ⟨i2, hi2, hmid⟩ := bind_ok_inv hmid
      obtain ⟨i2', hi2', hi2v⟩ := ok_of_spec (sub0_spec b.plan.seq c.incarnation.send.una)
      rw [hi2] at hi2'
      obtain rfl := ok_inj hi2'
      obtain ⟨⟨s3, back1⟩, hs3, hmid⟩ := bind_ok_inv hmid
      obtain ⟨⟨s3', back1'⟩, hs3', hs3v, hs3l, hback1⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := b.header }
          (back s2) (by show b.header.val ≤ (back s2).val.length; rw [hout1_base]; simp; omega))
      rw [Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, hs3'] at hs3
      obtain ⟨e3, e4⟩ := Prod.mk.inj (ok_inj hs3)
      subst e3 e4
      obtain ⟨⟨sum1', s4⟩, hct, hmid⟩ := bind_ok_inv hmid
      obtain ⟨e5, e6⟩ := Prod.mk.inj (ok_inj hmid)
      subst e5 e6
      have hs3val : s3'.val = out.val.drop b.header.val := by
        have : s3'.val = (back s2).val.drop b.header.val := hs3v
        rw [this, hout1_base, List.drop_left' hs2l]
      have hs3len : s3'.length = text.val := by
        show s3'.val.length = _
        rw [hs3val, List.length_drop]; simp only [Slice.length] at hol; omega
      obtain ⟨st, hst, hs4v, hs4l, hsum1⟩ := copy_text_facts iR iM eR eM _ _ _ _ _ _
        (by rw [hs3len, htv]; exact hsz) hct
      have hs4len : s4.val.length = text.val := by rw [hs4l, hs3len]
      have hback1' : ∀ s', (back1' s').val = (back s2).val.setSlice! b.header.val s'.val := hback1
      have hout2 : (back1' s4).val = s2.val ++ s4.val := by
        rw [hback1', hout1_base, CodecMeaning.setSlice_eq _ _ _ (by simp; simp only [Slice.length] at hol; omega),
          List.take_left' hs2l, List.drop_eq_nil_of_le (by simp; simp only [Slice.length] at hol; omega),
          List.append_nil]
      have hoff : (UScalar.cast UScalarTy.Usize i2).val =
          (b.plan.seq.val - c.incarnation.send.una.val) % 2 ^ System.Platform.numBits := by
        rw [UScalar.cast_val_eq, hi2v]; rfl
      refine ⟨st, s4, hst, hout2, hs4len, hsum1, by rw [hs4v, hs3len, hoff]⟩
    · rename_i hle0
      have ht0 : text.val = 0 := by
        have := mt (TcpLayerArrive.uscalar_lt_iff 0#usize text).mpr hle0
        change ¬ 0 < text.val at this; omega
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hmid)
      subst e1 e2
      obtain ⟨st, hst⟩ := hbuf
      have hdrop0 : out.val.drop b.header.val = [] :=
        List.drop_eq_nil_of_le (by simp only [Slice.length] at hol; omega)
      refine ⟨st, (Std.Array.empty U8).to_slice, hst, ?_, ?_, ?_, ?_⟩
      · rw [hout1_base, hdrop0]; simp [Std.Array.empty]
      · simp [Std.Array.empty, ht0]
      · simp [Std.Array.empty]
      · simp [Std.Array.empty, ht0]
  obtain ⟨st, s4, hst, hout2, hs4len, hsum1, hs4v⟩ := hmid_facts
  obtain ⟨⟨s5, back2⟩, hs5, h⟩ := bind_ok_inv h
  obtain ⟨⟨s5', back2'⟩, hs5', hs5v, hs5l, hback2⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header }
      out1 (by show b.header.val ≤ out1.val.length; rw [hout2]; simp; omega))
  rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs5'] at hs5
  obtain ⟨e5, e6⟩ := Prod.mk.inj (ok_inj hs5)
  subst e5 e6
  have hs52 : s5' = s2 := by
    apply Slice.ext
    have : s5'.val = out1.val.slice 0 b.header.val := hs5v
    rw [this, hout2, List.slice]
    simp only [List.drop_zero, Nat.sub_zero]
    rw [List.take_left' hs2l]
  obtain ⟨s6, hs6, h⟩ := bind_ok_inv h
  rw [hs52] at hs6
  have hs6l : s6.val.length = b.header.val := by
    have := seal_length _ _ _ (by
      show 18 ≤ s2.val.length; rw [hs2l]
      simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl; omega) hs6
    exact this.trans hs2l
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
  have hback2' : ∀ s', (back2' s').val = out1.val.setSlice! 0 s'.val := hback2
  have hout3 : (back2' s6).val = s6.val ++ s4.val := by
    rw [hback2', hout2]; unfold List.setSlice!
    simp only [List.take_zero, List.nil_append, Nat.zero_add, List.length_append]
    rw [show min s6.val.length (s2.val.length + s4.val.length - 0) = b.header.val by omega,
      List.take_of_length_le (by omega), List.drop_left' hs2l]
  -- Finish encoding and Encodes from Holds + seal + encode_eq.
  have hh3 := CodecMeaning.holds_foldl s4.val _ _ hsum
  rw [← hsum1] at hh3
  obtain ⟨csum, hcsum_ok, hcsum_val⟩ := ok_of_spec (CodecMeaning.value_holds _ _ hh3)
  have hs2_len : s2.length = b.header.val := hs2l
  have h16 : (16#usize : Usize).val = 16 := rfl
  obtain ⟨sealed, hseal_ok, hseal_val⟩ := ok_of_spec
    (TcpSegmentRfc.put16_spec s2 16#usize csum (by
      simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl; omega))
  have hseal_eq : fictionet_proto_tcp.segment.seal s2 sum1 = ok sealed := by
    unfold fictionet_proto_tcp.segment.seal; rw [hcsum_ok, bind_ok]; exact hseal_ok
  rw [hs6] at hseal_eq
  obtain rfl := ok_inj hseal_eq
  have hhl' := hhl
  simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl'
  obtain ⟨hs_sack, hL_opt, hlen_opt, hmax_opt⟩ := hhl'
  have henc : ⟪(s6.val ++ s4.val)⟫ =
      TcpProtoSpec.WireRoundTrip.encode net⟦c.ends.network⟧ (TcpSegmentRfc.segOf o [] s4.val) := by
    have hx0 : TcpSegmentRfc.tb ([] : List U8) = TcpProtoSpec.WireRoundTrip.optionBytes [] := rfl
    rw [hseal_val, hcsum_val, hs2v, h16, ← hs4len]
    unfold TcpSegmentRfc.hdrR
    exact TcpSegmentRfc.encode_eq c.ends.network o [] [] s4.val hx0 hs_sack (by simpa using hL_opt)
      s1.length (by simpa using hlen_opt)
  have hencs : TcpProtoSpec.Encodes net⟦c.ends.network⟧
      (TcpProtoSpec.WireRoundTrip.sent net⟦c.ends.network⟧ (TcpSegmentRfc.segOf o [] s4.val))
      ⟪(s6.val ++ s4.val)⟫ := by
    rw [henc]
    have hal := TcpSegmentRfc.area_length o [] [] rfl hs_sack
    simp only [List.append_nil, List.length_nil] at hal
    apply TcpProtoSpec.WireRoundTrip.encode_encodes
    · refine ⟨?_, ?_⟩
      · intro x hxm
        simp only [TcpSegmentRfc.segOf, List.append_nil] at hxm
        exact TcpSegmentRfc.optsOf_encodable _ hs_sack x hxm
      · simp only [TcpSegmentRfc.segOf, List.append_nil]; rw [hal]; omega
    · simp only [TcpSegmentRfc.segOf, List.append_nil, TcpSegmentRfc.tb_length,
        TcpProtoSpec.fixedHeaderLen]
      rw [hal, hs4len]
      exact Nat.le_trans (by omega) hmax_opt
  refine ⟨st, TcpSegmentRfc.segOf o [] s4.val, hst, by rw [hout3]; exact henc,
    by rw [hout3]; exact hencs, rfl, rfl, rfl, by simp [TcpSegmentRfc.segOf, TcpSegmentRfc.tb, hs4len, htv],
    by simp only [TcpSegmentRfc.segOf, TcpSegmentRfc.tb]; rw [hs4v, htv]⟩

/-- What `write` writes: `rfc/tcp`'s encoding of the segment of the built
header and the text from its place in the send buffer. -/
theorem write_facts_psh (c : conn.Conn B E) (b : output.Built) (out out' : Slice U8)
    (hsz : b.plan.text.val % 2 ^ System.Platform.numBits + 8 ≤ Usize.max)
    (hsum : ∃ pc, fictionet_proto_tcp.segment.pseudo_const c.ends.network = ok pc ∧
      c.tx_base_sum.val = pc.val + c.ends.local_port.val + c.ends.remote_port.val)
    (hml : fictionet_proto_tcp.segment.max_segment_len c.ends.network = ok c.tx_max_len)
    (hbuf : ∃ st, iR.as_ref c.send_buffer.storage = ok st)
    (h : output.Conn.write iR iM eR eM c b out = ok (true, out')) :
    ∃ (st : Slice U8) (s : TcpProtoSpec.Segment),
      iR.as_ref c.send_buffer.storage = ok st ∧
      ⟪out'.val⟫ = TcpProtoSpec.WireRoundTrip.encode net⟦c.ends.network⟧ s ∧
      TcpProtoSpec.Encodes net⟦c.ends.network⟧ (TcpProtoSpec.WireRoundTrip.sent net⟦c.ends.network⟧ s)
        ⟪out'.val⟫ ∧
      s.header.seq = UInt32.ofNat b.plan.seq.val ∧
      (b.plan.flags.val.testBit 4 = true → s.header.ack = UInt32.ofNat c.incarnation.recv.next.val) ∧
      s.header.flags.ack = (TcpProtoSpec.Flags.ofNat b.plan.flags.val).ack ∧
      s.header.flags.syn = (TcpProtoSpec.Flags.ofNat b.plan.flags.val).syn ∧
      s.header.flags.fin = (TcpProtoSpec.Flags.ofNat b.plan.flags.val).fin ∧
      s.header.flags.psh = (TcpProtoSpec.Flags.ofNat b.plan.flags.val).psh ∧
      s.data.length = b.plan.text.val % 2 ^ System.Platform.numBits ∧
      s.data = ⟪((st.val ++ st.val).drop
          (if c.send_buffer.start.val + (b.plan.seq.val - c.incarnation.send.una.val) % 2 ^ System.Platform.numBits <
              st.length
            then c.send_buffer.start.val + (b.plan.seq.val - c.incarnation.send.una.val) % 2 ^ System.Platform.numBits
            else c.send_buffer.start.val + (b.plan.seq.val - c.incarnation.send.una.val) % 2 ^ System.Platform.numBits -
              st.length)).take
          (b.plan.text.val % 2 ^ System.Platform.numBits)⟫ := by
  have htv : (TcpEffect.writeText b).val = b.plan.text.val % 2 ^ System.Platform.numBits := by
    rw [UScalar.cast_val_eq]; rfl
  match (TcpEffect.output_write_effect iR iM eR eM c b out (true, out')).mp h with
  | .written (totalLen := totalLen) (sum0 := sum) (len_ok := hi1) (len_eq := hlen)
      (header_run := hhdr) (tail_run := htail) =>
    have hi1v := add_ok _ _ _ hi1
    have hol : out.length = b.header.val + (TcpEffect.writeText b).val := by
      have hlenv : (Slice.len out).val = totalLen.val := congrArg UScalar.val hlen
      rw [Slice.len_val] at hlenv
      exact hlenv.trans hi1v
    have mkTailDo : ∀ {s2 : Slice U8} {back' : Slice U8 → Slice U8},
        TcpEffect.OutputWriteTail iR iM eR eM c b (back' s2) sum out' →
        (do
          let (out1, sum1) ←
            if TcpEffect.writeText b > 0#usize then do
              let i5 ← seq.sub0 b.plan.seq c.incarnation.send.una
              let (s4, index_mut_back1) ←
                core.slice.index.Slice.index_mut
                  (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (back' s2)
                  { start := b.header }
              let (s5, s6) ← output.Conn.copy_text iR iM eR eM c sum (UScalar.cast .Usize i5) s4
              ok (index_mut_back1 s6, s5)
            else ok (back' s2, sum)
          let (s4, index_mut_back1) ←
            core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeToUsizeSlice U8) out1
              { «end» := b.header }
          let s5 ← fictionet_proto_tcp.segment.seal s4 sum1
          ok (true, index_mut_back1 s5)) = ok (true, out') := by
      intro s2 back' ht
      cases ht with
      | with_text hpos hsub hslBody hcopy hslSeal hseal =>
        simp only [hpos, ↓reduceIte, hsub, bind_ok, hslBody, uncurry_apply_pair, hcopy, hslSeal,
          hseal]
      | empty_text hz hslSeal hseal =>
        have hno : ¬ (TcpEffect.writeText b > 0#usize) := by
          rw [hz]; exact Nat.lt_irrefl _
        simp only [hno, ↓reduceIte, bind_ok, uncurry_apply_pair, hslSeal, hseal]
    match hhdr with
    | .full (hdr := s1) (hdr1 := s2) (back := back) _ hs1 hbeg =>
      -- Full-header path via `begin_syn` → `segment.begin`.
      obtain ⟨⟨s1', back'⟩, hs1', hs1v, hs1l, hback⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
          (by show b.header.val ≤ out.length; omega))
      rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs1)
      subst e1 e2
      match (TcpEffect.begin_syn_effect iR iM eR eM c b s1' (TcpEffect.writeText b) (some sum, s2)).mp hbeg with
      | .mk (outgoing := o) (outgoing_ok := ho) (begin_ok := hbeg) =>
      obtain ⟨osq, ofl, oack⟩ := outgoing_facts iR iM eR eM c b.plan b.window o ho
      have hemp : ((Std.Array.empty U8).to_slice).val = [] := by simp [Std.Array.empty]
      obtain ⟨r0, hr0, hp0⟩ := ok_of_spec (TcpSegmentRfc.begin_spec c.ends.network o
        (Std.Array.empty U8).to_slice s1' (TcpEffect.writeText b))
      rw [hbeg] at hr0
      obtain rfl := ok_inj hr0
      simp only [hemp] at hp0
      obtain ⟨hhl, hs2v, hhs⟩ := hp0
      obtain ⟨st, s, hst, henc, hencs, hs_seq, hs_ack, hs_fl, hs_len, hs_data⟩ :=
        finish_write_ok iR iM eR eM c b o out out' s1' s2 back' (TcpEffect.writeText b) sum
          hol htv hsz hs1l hback hhl hs2v hhs hbuf (mkTailDo htail)
      refine ⟨st, s, hst, henc, hencs, ?_, ?_, ?_, ?_, ?_, ?_, hs_len, hs_data⟩
      · rw [hs_seq, TcpLayerArrive.ofNat32_eq, osq]; simp
      · intro hb; rw [hs_ack, TcpLayerArrive.ofNat32_eq, oack hb]; simp
      · rw [hs_fl]; exact ofl 4 (Or.inr (Or.inr rfl))
      · rw [hs_fl]; exact ofl 1 (Or.inr (Or.inl rfl))
      · rw [hs_fl]; exact ofl 0 (Or.inl rfl)
      · rw [hs_fl]; simp only [TcpProtoSpec.Flags.ofNat]
        rw [outgoing_psh iR iM eR eM c b.plan b.window o ho]
    | .established (ack := ack) (seqWire := sq) (timestamps := timestamps)
        (hdr := s1) (hdr1 := s2) (back := back) _ hack _ hsq hs1 hbeg =>
      -- Established (non-full-header) fast path via `begin_established`.
      have hack_val : b.plan.flags.val.testBit 4 = true →
          ack.val = c.incarnation.recv.next.val % 4294967296 := by
        intro hbit
        have hne_ack : b.plan.flags &&& arrive.ACK ≠ 0#u8 := by
          intro e
          have := congrArg UScalar.val e
          rw [UScalar.val_and] at this
          have h16 : (arrive.ACK : U8).val = 2 ^ 4 := arrive.ACK_val
          rw [h16, Nat.and_two_pow, hbit] at this; simp at this
        have hc_ack : (b.plan.flags &&& arrive.ACK != 0#u8) = true := by simpa using hne_ack
        cases hack with
        | ack _ ha1 => exact wire_val _ _ ha1
        | no_ack hno => rw [hc_ack] at hno; cases hno
      obtain ⟨⟨s1', back'⟩, hs1', hs1v, hs1l, hback⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
          (by show b.header.val ≤ out.length; omega))
      rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs1'] at hs1
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hs1)
      subst e1 e2
      obtain ⟨pc, hpc, hbs⟩ := hsum
      obtain ⟨hhl, hs2v, hhs⟩ := begin_established_spec c.ends.network c.tx_base_sum pc c.tx_max_len
        c.ends.local_port c.ends.remote_port sq ack b.plan.flags b.window timestamps s1'
        (TcpEffect.writeText b) sum s2 hpc hbs hml hbeg
      obtain ⟨st, s, hst, henc, hencs, hs_seq, hs_ack, hs_fl, hs_len, hs_data⟩ :=
        finish_write_ok iR iM eR eM c b _ out out' s1' s2 back' (TcpEffect.writeText b) sum
          hol htv hsz hs1l hback hhl hs2v hhs hbuf (mkTailDo htail)
      refine ⟨st, s, hst, henc, hencs, ?_, ?_, by rw [hs_fl], by rw [hs_fl], by rw [hs_fl],
        by rw [hs_fl], hs_len, hs_data⟩
      · rw [hs_seq, TcpLayerArrive.ofNat32_eq, wire_val _ _ hsq]; simp
      · intro hb; rw [hs_ack, TcpLayerArrive.ofNat32_eq, hack_val hb]; simp

theorem write_facts (c : conn.Conn B E) (b : output.Built) (out out' : Slice U8)
    (hsz : b.plan.text.val % 2 ^ System.Platform.numBits + 8 ≤ Usize.max)
    (hsum : ∃ pc, fictionet_proto_tcp.segment.pseudo_const c.ends.network = ok pc ∧
      c.tx_base_sum.val = pc.val + c.ends.local_port.val + c.ends.remote_port.val)
    (hml : fictionet_proto_tcp.segment.max_segment_len c.ends.network = ok c.tx_max_len)
    (hbuf : ∃ st, iR.as_ref c.send_buffer.storage = ok st)
    (h : output.Conn.write iR iM eR eM c b out = ok (true, out')) :
    ∃ (st : Slice U8) (s : TcpProtoSpec.Segment),
      iR.as_ref c.send_buffer.storage = ok st ∧
      ⟪out'.val⟫ = TcpProtoSpec.WireRoundTrip.encode net⟦c.ends.network⟧ s ∧
      TcpProtoSpec.Encodes net⟦c.ends.network⟧ (TcpProtoSpec.WireRoundTrip.sent net⟦c.ends.network⟧ s)
        ⟪out'.val⟫ ∧
      s.header.seq = UInt32.ofNat b.plan.seq.val ∧
      (b.plan.flags.val.testBit 4 = true → s.header.ack = UInt32.ofNat c.incarnation.recv.next.val) ∧
      s.header.flags.ack = (TcpProtoSpec.Flags.ofNat b.plan.flags.val).ack ∧
      s.header.flags.syn = (TcpProtoSpec.Flags.ofNat b.plan.flags.val).syn ∧
      s.header.flags.fin = (TcpProtoSpec.Flags.ofNat b.plan.flags.val).fin ∧
      s.data.length = b.plan.text.val % 2 ^ System.Platform.numBits ∧
      s.data = ⟪((st.val ++ st.val).drop
          (if c.send_buffer.start.val + (b.plan.seq.val - c.incarnation.send.una.val) % 2 ^ System.Platform.numBits <
              st.length
            then c.send_buffer.start.val + (b.plan.seq.val - c.incarnation.send.una.val) % 2 ^ System.Platform.numBits
            else c.send_buffer.start.val + (b.plan.seq.val - c.incarnation.send.una.val) % 2 ^ System.Platform.numBits -
              st.length)).take
          (b.plan.text.val % 2 ^ System.Platform.numBits)⟫ := by
  obtain ⟨st, s, h1, h2, h3, h4, h5, h6, h7, h8, -, h9, h10⟩ :=
    write_facts_psh iR iM eR eM c b out out' hsz hsum hml hbuf h
  exact ⟨st, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

end plan

end TcpLayerSegmentOut

namespace TcpLayerSegmentOut

open TcpLayerAcceptable (sub0_spec ok_of_spec)
open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok mul_ok usize_lt cast_usize_u64
  cast_u64_usize)

set_option quotPrecheck false in
/-- The board of a table: its first `len` rows, each `(start, end)`. A
notation, so no statement mentions a definition of this package. -/
local notation "board⟦" rows ", " len "⟧" =>
  List.map
    (fun r : fictionet_layer_tcp.assemble.Run =>
      (UScalar.val (fictionet_layer_tcp.assemble.Run.start r),
        UScalar.val (fictionet_layer_tcp.assemble.Run.«end» r)))
    (List.take (UScalar.val len) (rows).val)

/-- Octets of the translation as the spec's octets. -/
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

/-- The IP layer of the translation as the spec's. -/
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

/-! ## The top theorem -/

/-- RFC 9293 section 3.1: the segment written for a plan. For any planned
segment `pl` at or below the highest position sent, of no more text than a
`usize` counts, that `build` builds and `write` writes, the octets
written are ones `rfc/tcp`'s decoder (`TcpProtoSpec.decode`) decodes to a
segment whose sequence number is the planned position's wire value, whose
acknowledgment number is RCV.NXT's wire value when the ACK bit is set, and
whose text is the send buffer's octets from that position on (the ring's
storage read from `start + (position - SND.UNA)`, less the capacity once
past it, and on round its end), as long as planned. `segment_out_rfc` is
this for the segment `plan` chooses. -/
theorem segment_written_rfc_with_flags {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c : conn.Conn B E) (pl : output.Plan)
    (b : output.Built) (out out' : Slice U8)
    (hsq : pl.seq.val ≤ c.incarnation.send.max.val)
    (htlt : pl.text.val < 2 ^ System.Platform.numBits)
    (hN2 : c.incarnation.send.max.val - c.incarnation.send.una.val ≤ 1073741826)
    (hsum : ∃ pc, fictionet_proto_tcp.segment.pseudo_const c.ends.network = ok pc ∧
      c.tx_base_sum.val = pc.val + c.ends.local_port.val + c.ends.remote_port.val)
    (hml : fictionet_proto_tcp.segment.max_segment_len c.ends.network = ok c.tx_max_len)
    (hbuf : ∃ st, iR.as_ref c.send_buffer.storage = ok st)
    (hbuild : output.Conn.build iR iM eR eM c pl = ok (some b))
    (hw : output.Conn.write iR iM eR eM c b out = ok (true, out')) :
    ∃ s : TcpProtoSpec.Segment,
      TcpProtoSpec.decode net⟦c.ends.network⟧ ⟪out'.val⟫ = .ok s ∧
      s.header.seq = UInt32.ofNat pl.seq.val ∧
      (s.header.flags.ack = true → s.header.ack = UInt32.ofNat c.incarnation.recv.next.val) ∧
      (∃ st, iR.as_ref c.send_buffer.storage = ok st ∧
        s.data = ⟪((st.val ++ st.val).drop
          (if c.send_buffer.start.val + (pl.seq.val - c.incarnation.send.una.val) < st.length
            then c.send_buffer.start.val + (pl.seq.val - c.incarnation.send.una.val)
            else c.send_buffer.start.val + (pl.seq.val - c.incarnation.send.una.val) - st.length)).take
          s.data.length⟫) ∧
      s.data.length = pl.text.val ∧
      s.header.flags.syn = pl.flags.val.testBit 1 ∧
      s.header.flags.fin = pl.flags.val.testBit 0 := by
  have hbp := build_facts iR iM eR eM c pl b hbuild
  have hpow : 4294967296 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
  have hmax : 4294967295 ≤ Usize.max := by
    rw [Usize.max_def]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, e]
  obtain ⟨st, s0, hst, henc, hencs, h1, h2, h3, hsyn, hfin, hdl, h4⟩ := write_facts iR iM eR eM c b out out'
    (by simpa only [hbp, UScalar.cast_val_eq, UScalarTy.numBits] using built_text_room iR iM eR eM c pl b hbuild) hsum hml hbuf hw
  rw [hbp] at h1 h2 h3 h4 hsyn hfin
  rw [Nat.mod_eq_of_lt htlt,
    Nat.mod_eq_of_lt (by omega : pl.seq.val - c.incarnation.send.una.val < 2 ^ System.Platform.numBits)] at h4
  rw [hbp, Nat.mod_eq_of_lt htlt] at hdl
  refine ⟨TcpProtoSpec.WireRoundTrip.sent net⟦c.ends.network⟧ s0, hencs.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame]
    exact h1
  · simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame]
    intro ha
    rw [h3] at ha
    exact h2 ha
  · refine ⟨st, hst, ?_⟩
    simp only [TcpProtoSpec.WireRoundTrip.sent]
    rw [hdl, h4]
  · simp only [TcpProtoSpec.WireRoundTrip.sent]
    exact hdl
  · simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame]
    simpa only [TcpProtoSpec.Flags.ofNat] using hsyn
  · simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame]
    simpa only [TcpProtoSpec.Flags.ofNat] using hfin

#print axioms segment_written_rfc_with_flags

/-- The existing decoded-output interface is the projection of the same
source proof with its exact wire flag readbacks retained. -/
theorem segment_written_rfc {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c : conn.Conn B E) (pl : output.Plan)
    (b : output.Built) (out out' : Slice U8)
    (hsq : pl.seq.val ≤ c.incarnation.send.max.val)
    (htlt : pl.text.val ≤ 1073741826)
    (hN2 : c.incarnation.send.max.val - c.incarnation.send.una.val ≤ 1073741826)
    (hsum : ∃ pc, fictionet_proto_tcp.segment.pseudo_const c.incarnation.ends.network = ok pc ∧
      c.incarnation.tx_base_sum.val = pc.val + c.incarnation.ends.local_port.val + c.incarnation.ends.remote_port.val)
    (hml : fictionet_proto_tcp.segment.max_segment_len c.incarnation.ends.network = ok c.incarnation.tx_max_len)
    (hbuf : ∃ st, iR.as_ref c.send_buffer.storage = ok st)
    (hbuild : output.Conn.build iR iM eR eM c pl = ok (some b))
    (hw : output.Conn.write iR iM eR eM c b out = ok (true, out')) :
    ∃ s : TcpProtoSpec.Segment,
      TcpProtoSpec.decode net⟦c.incarnation.ends.network⟧ ⟪out'.val⟫ = .ok s ∧
      s.header.seq = UInt32.ofNat pl.seq.val ∧
      (s.header.flags.ack = true → s.header.ack = UInt32.ofNat c.incarnation.recv.next.val) ∧
      (∃ st, iR.as_ref c.send_buffer.storage = ok st ∧
        s.data = ⟪((st.val ++ st.val).drop
          (if c.send_buffer.start.val + (pl.seq.val - c.incarnation.send.una.val) < st.length
            then c.send_buffer.start.val + (pl.seq.val - c.incarnation.send.una.val)
            else c.send_buffer.start.val + (pl.seq.val - c.incarnation.send.una.val) - st.length)).take
          s.data.length⟫) ∧
      s.data.length = pl.text.val := by
  obtain ⟨s, decoded, seq, ack, data, length, _, _⟩ := segment_written_rfc_with_flags
    iR iM eR eM c pl b out out' hsq (htlt.trans_lt (by
      rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num)) hN2 hsum hml hbuf hbuild hw
  exact ⟨s, decoded, seq, ack, data, length⟩

section
attribute [-instance] TcpLayerArrive.instDecidableEqRecovery_tcpLayer
open Classical

/-- RFC 9293 sections 3.1, 3.4, 3.8.4 and 3.8.6.2.1, RFC 5681 sections 3.1
and 3.2: the segment a pull writes. For the segment `plan` chooses, `build`
builds and `write` writes (the steps `Tcp::choose` and `Tcp::write_chosen`
take), the octets written are ones `rfc/tcp`'s decoder
(`TcpProtoSpec.decode`) decodes to a segment whose sequence number is the
planned position's wire value, whose acknowledgment number is RCV.NXT's wire
value when the ACK bit is set, and whose text is the send buffer's octets
from that position on (the ring's storage read from `start + (position -
SND.UNA)`, less the capacity once past it, and on round its end), as long as
planned; the plan is one of `PlanOk`'s kinds: at `send.next` (the point the
row sends from) with no text, text that fits the send window and cwnd from
SND.UNA and Eff.snd.MSS, the one-octet probe of an expired persist timer
(RFC 9293 section 3.8.6.1), or a Limited Transmit segment (RFC 3042 section 2)
sent past cwnd or the initial window's segment count (RFC 5681 section 3.1)
within the advertised window and cwnd plus two SMSS; an acknowledgment alone at the highest position
sent (rfc/tcp's SND.NXT); a retransmission of text sent before (a fast
retransmit, a partial acknowledgment's retransmission, or a lost segment of
the SACK scoreboard, RFC 6675 section 4 `NextSeg` rule 1), from SND.UNA or
past it, of no more than is outstanding and one segment; or a keep-alive at
SND.NXT - 1.

While the scoreboard's lost segments are owed (`Resend::Lost`), and in no
other state, the theorem asks for the scoreboard facts the lost segment
needs (`hlost`): the storage law `PoolProofs.Lawful` for the scoreboard's
storage, a board of discontiguous SACKed sequences
(`TcpProtoSpec.SackRecovery.Apart`), and every run ending at or before the
highest position sent. What else that segment is (`NextSeg1Ok`, in a hole,
within cwnd) is `TcpLayerSackRecovery.plan_lost_rfc`.

Hypotheses, each a layer invariant of every reachable row: SND.UNA ≤
`send.next` ≤ `send.max` ≤ SND.UNA + 2^30 + 2 (the layer never
has more than a window plus SYN and FIN outstanding, and a window is at
most 2^30 octets, RFC 7323 section 2.3), what is left of the last window taken is at most 2^30
(a window is a 16-bit field shifted by at most 14), `tx_base_sum` and `tx_max_len`
hold the cached pseudo-header/port sum and maximum segment length for `ends`,
and the send buffer's `AsRef` succeeds. The steps are ones that complete
(`= ok`); the theorem does not prove they never panic. -/
theorem segment_out_rfc {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run)) (c : conn.Conn B E) (pl : output.Plan)
    (b : output.Built) (out out' : Slice U8)
    (hN : c.incarnation.send.una.val ≤ c.incarnation.send.next.val) (hX : c.incarnation.send.next.val ≤ c.incarnation.send.max.val)
    (hN2 : c.incarnation.send.max.val - c.incarnation.send.una.val ≤ 1073741826)
    (hW : c.incarnation.send.window.val ≤ 1073741824)
    (hsum : ∃ pc, fictionet_proto_tcp.segment.pseudo_const c.incarnation.ends.network = ok pc ∧
      c.incarnation.tx_base_sum.val = pc.val + c.incarnation.ends.local_port.val + c.incarnation.ends.remote_port.val)
    (hml : fictionet_proto_tcp.segment.max_segment_len c.incarnation.ends.network = ok c.incarnation.tx_max_len)
    (hbuf : ∃ st, iR.as_ref c.send_buffer.storage = ok st)
    (hlost : c.incarnation.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful eR eM,
        TcpProtoSpec.SackRecovery.Apart board⟦lw.view c.sacked.rows, c.sacked.len⟧ ∧
        ∀ r ∈ board⟦lw.view c.sacked.rows, c.sacked.len⟧, r.2 ≤ c.incarnation.send.max.val)
    (hplan : output.Conn.plan iR iM eR eM c = ok (.Segment pl))
    (hbuild : output.Conn.build iR iM eR eM c pl = ok (some b))
    (hw : output.Conn.write iR iM eR eM c b out = ok (true, out')) :
    ∃ s : TcpProtoSpec.Segment,
      TcpProtoSpec.decode net⟦c.incarnation.ends.network⟧ ⟪out'.val⟫ = .ok s ∧
      s.header.seq = UInt32.ofNat pl.seq.val ∧
      (s.header.flags.ack = true → s.header.ack = UInt32.ofNat c.incarnation.recv.next.val) ∧
      (∃ st, iR.as_ref c.send_buffer.storage = ok st ∧
        s.data = ⟪((st.val ++ st.val).drop
          (if c.send_buffer.start.val + (pl.seq.val - c.incarnation.send.una.val) < st.length
            then c.send_buffer.start.val + (pl.seq.val - c.incarnation.send.una.val)
            else c.send_buffer.start.val + (pl.seq.val - c.incarnation.send.una.val) - st.length)).take
          s.data.length⟫) ∧
      s.data.length = pl.text.val ∧
      ((pl.seq = c.incarnation.send.next ∧
        (pl.text.val = 0 ∨
          (c.incarnation.send.next.val + pl.text.val ≤
              c.incarnation.send.una.val + min (if c.incarnation.send.next = c.incarnation.send.max then
                  max c.incarnation.send.window.val
                    (min c.incarnation.send.taken.val (c.incarnation.send.edge.val - c.incarnation.send.una.val))
                else c.incarnation.send.window.val) c.incarnation.congestion.cwnd.val ∧
            pl.text.val ≤ c.incarnation.agreed.send_mss.val) ∨
          (pl.text.val = 1 ∧ seq.reached c.incarnation.timers.persist c.now = ok true ∧
            c.incarnation.send.max = c.incarnation.send.una) ∨
          (c.incarnation.send.next = c.incarnation.send.max ∧
            c.incarnation.send_cold.limited_credit ≠ 0#u8 ∧ c.incarnation.ecn.timer_hold = false ∧
            (c.incarnation.congestion.cwnd.val ≤ c.incarnation.send.max.val - c.incarnation.send.una.val ∨
              (c.incarnation.congestion.recovery ≠ .Fast ∧ c.incarnation.send.una.val = c.incarnation.send.iss.val + 1 ∧
                (if c.incarnation.congestion.cwnd.val ≤ c.incarnation.congestion.mss.val ∧ c.incarnation.congestion.recovery ≠ .Timeout
                  then 1 else TcpProtoSpec.initialWindowSegments c.incarnation.congestion.mss.val) ≤ c.incarnation.send_cold.iw_sent.val)) ∧
            0 < pl.text.val ∧ pl.text.val ≤ c.incarnation.agreed.send_mss.val ∧
            c.incarnation.send.next.val + pl.text.val ≤ c.incarnation.send.una.val + c.incarnation.send.window.val ∧
            c.incarnation.send.max.val - c.incarnation.send.una.val + pl.text.val ≤
              c.incarnation.congestion.cwnd.val + 2 * c.incarnation.congestion.mss.val ∧
            pl.flags = if pl.text.val ≥ c.send_buffer.len.val - (c.incarnation.send.next.val - c.incarnation.send.una.val) then arrive.ACK ||| arrive.PSH else arrive.ACK))) ∨
      (pl.seq = (if c.incarnation.send.window = 0#u64 ∧ c.incarnation.send.una > c.incarnation.send.iss
          then c.incarnation.send.una else c.incarnation.send.max) ∧ pl.text.val = 0) ∨
      (c.incarnation.send.una.val ≤ pl.seq.val ∧ pl.text.val ≤ c.incarnation.send.max.val - pl.seq.val ∧
        pl.text.val ≤ c.incarnation.agreed.send_mss.val ∧
        (pl.seq = c.incarnation.send.una ∨ pl.seq.val + pl.text.val ≤ c.incarnation.send.max.val)) ∨
      (pl.seq.val + 1 = c.incarnation.send.next.val ∧ pl.text.val = 0 ∧ c.incarnation.send.max = c.incarnation.send.una)) := by
  have hpo := plan_ok iR iM eR eM c pl hplan hlost
  obtain ⟨hsq, htlt⟩ := PlanOk.native_bounds c pl hpo hN hX hN2 hW
  obtain ⟨s, k1, k2, k3, k4, k5, _, _⟩ := segment_written_rfc_with_flags iR iM eR eM c pl b out out' hsq htlt hN2
    hsum hml hbuf hbuild hw
  refine ⟨s, k1, k2, k3, k4, k5, ?_⟩
  rcases hpo with fresh | ack | resent | ⟨sequence, empty, quiet, _⟩
  · refine Or.inl ⟨fresh.1, fresh.2.imp_right (Or.imp (fun text => ⟨text.1, text.2.1⟩) (Or.imp
      (fun probe => ⟨probe.1, probe.2.1, probe.2.2.1⟩)
      (fun lim => ?_)))⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := lim
    refine ⟨h1, h2, h3, h4.imp_right ?_, h5, h6, h7, h8, h9⟩
    rintro ⟨hr, hu, hiw⟩
    refine ⟨hr, hu, ?_⟩
    by_cases hcond : c.incarnation.congestion.cwnd.val ≤ c.incarnation.congestion.mss.val ∧
        c.incarnation.congestion.recovery ≠ .Timeout
    · rw [ite_eq_left hcond] at hiw ⊢; exact hiw
    · rw [ite_eq_right hcond] at hiw ⊢; exact hiw
  · exact Or.inr (Or.inl ack)
  · exact Or.inr (Or.inr (Or.inl resent))
  · exact Or.inr (Or.inr (Or.inr ⟨sequence, empty, quiet⟩))
end

end TcpLayerSegmentOut

#print axioms TcpLayerSegmentOut.segment_out_rfc
