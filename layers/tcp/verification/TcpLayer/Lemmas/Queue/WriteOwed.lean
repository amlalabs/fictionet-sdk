import FictionetLayerTcp
import Library
import TcpSegment
import TcpSegmentRfc
import TcpLayer.Effect.Tcp.WriteReset
import TcpLayer.Effect.Tcp.OwedWireLen
import TcpLayer.Lemmas.Queue.OwedOptions

/-! # What `Tcp::write_reset` writes for any owed item

`write_reset` takes the first owed item `o` (`take_owed`) and writes it in
`wireLen o` octets: its ports, sequence and acknowledgment numbers and flags,
window and urgent pointer 0, the options `owedOptions o` (Timestamps, or the
MSS option of a cookie `<SYN,ACK>`, or none) and no text. Writing a cookie
`<SYN,ACK>` (`syn_mss` not zero) records the clock in `cookie_sent_at` (`cookie_sent` set to `Sent`)
(`owedWritten`). `write_reset_of_take_owed` states this for every item, reset
or cookie, with no premise on the item.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopInv

local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- The host `write_reset` leaves after taking `o` and leaving `s1`: writing a
cookie `<SYN,ACK>` records the clock in `cookie_sent_at` (`cookie_sent` set to `Sent`). -/
def owedWritten (o : Owed) (s1 : Tcp M Bf Rn Rw Ow) : Tcp M Bf Rn Rw Ow :=
  if o.syn_mss != 0#u16 then { s1 with cookie_sent := .Sent, cookie_sent_at := s1.clock } else s1

/-- A reset leaves the host `take_owed` left. -/
theorem owedWritten_reset {o : Owed} {s1 : Tcp M Bf Rn Rw Ow} (reset : o.syn_mss = 0#u16) :
    owedWritten o s1 = s1 := by
  simp [owedWritten, reset]

/-- `TcpSegmentRfc.netOf` as the match the layer proofs write. -/
theorem netOf_eq (n : fictionet_proto_tcp.segment.Network) :
    TcpSegmentRfc.netOf n = (match n with
      | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
      | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv) := by
  cases n <;> rfl

private theorem absent_fields :
    ∃ ab, fictionet_proto_tcp.segment.Summary.absent = ok ab ∧
      ab.mss = none ∧ ab.window_scale = none ∧ ab.timestamps = none ∧
      ab.sack_permitted = .No ∧ ab.sack_len.val = 0 :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem empty_options :
    ⟪((Std.Array.empty U8).to_slice).val⟫ = TcpProtoSpec.WireRoundTrip.optionBytes [] := by
  simp [Std.Array.empty, TcpProtoSpec.WireRoundTrip.optionBytes]

/-- `Tcp::write_reset` on a buffer of the owed item's wire length writes the
item: reset or cookie `<SYN,ACK>`. -/
theorem write_reset_of_take_owed {s s1 : Tcp M Bf Rn Rw Ow} {o : Owed} (out : Slice U8)
    (htake : Tcp.take_owed mem s = ok (o, s1))
    (hout : out.length = (TcpEffect.wireLen o).val) :
    ∃ (out' : Slice U8) (r : TcpProtoSpec.Segment),
      Tcp.write_reset mem s out = ok (owedWritten o s1, out') ∧
      out'.length = (TcpEffect.wireLen o).val ∧
      ⟪out'.val⟫ = TcpProtoSpec.WireRoundTrip.encode (TcpSegmentRfc.netOf o.ends.network) r ∧
      TcpProtoSpec.Encodes (TcpSegmentRfc.netOf o.ends.network)
        (TcpProtoSpec.WireRoundTrip.sent (TcpSegmentRfc.netOf o.ends.network) r) ⟪out'.val⟫ ∧
      r.header.srcPort = UInt16.ofNat o.ends.local_port.val ∧
      r.header.dstPort = UInt16.ofNat o.ends.remote_port.val ∧
      r.header.seq = UInt32.ofNat o.seq.val ∧
      r.header.ack = UInt32.ofNat o.ack.val ∧
      r.header.flags = TcpProtoSpec.Flags.ofNat o.flags.val ∧
      r.header.window = 0 ∧
      r.header.urgent = 0 ∧
      r.options = owedOptions o ∧
      r.data = [] := by
  obtain ⟨ab, hab, hm0, hw0, ht0, hs0, hl0⟩ := absent_fields
  have hlen_eq : out.val.length = out.length := rfl
  rw [TcpEffect.wireLen_val] at hout
  cases hts : o.ts_present with
  | true =>
    simp only [hts, ↓reduceIte] at hout
    let opts : fictionet_proto_tcp.segment.Summary :=
      { ab with timestamps := some { value := o.ts_val, echo := o.ts_ecr } }
    let outgoing : fictionet_proto_tcp.segment.Outgoing :=
      { source_port := o.ends.local_port, destination_port := o.ends.remote_port,
        sequence := o.seq, acknowledgment := o.ack, flags := o.flags,
        window := 0#u16, urgent := 0#u16, options := opts }
    obtain ⟨⟨b, out'⟩, hw, hm⟩ := TcpSegmentRfc.write_rfc o.ends.network outgoing
      (Std.Array.empty U8).to_slice 32#usize out [] empty_options (fun _ hx => by simp at hx)
    have hdrop : out.val.drop 32 = [] := List.drop_eq_nil_iff.mpr (by omega)
    have harea : (TcpProtoSpec.WireRoundTrip.optionAreaOf
        [TcpProtoSpec.TcpOption.timestamps (UInt32.ofNat o.ts_val.val) (UInt32.ofNat o.ts_ecr.val)]).length
        = 12 := by
      simp [TcpProtoSpec.WireRoundTrip.optionAreaOf, TcpProtoSpec.WireRoundTrip.optionBytes,
        TcpProtoSpec.WireRoundTrip.encodeOption, TcpProtoSpec.WireRoundTrip.be4]
    have h32v : (32#usize).val = 32 := rfl
    cases b with
    | false =>
      exfalso
      simp only [outgoing, opts, hm0, hw0, hs0, hl0, h32v, hdrop, List.nil_append,
        List.append_nil, List.map_nil, List.length_nil, Nat.lt_irrefl, ↓reduceIte] at hm
      apply hm.2
      refine ⟨by omega, by omega, ⟨fun x hx => by simp at hx; subst hx; trivial, ?_⟩, ?_, ?_⟩
      · rw [harea]; decide
      · simp [TcpProtoSpec.fixedHeaderLen, harea]
      · cases o.ends.network <;>
          simp [TcpProtoSpec.fixedHeaderLen, harea, TcpProtoSpec.maxSegmentLen]
    | true =>
      simp only [outgoing, opts, hm0, hw0, hs0, hl0, h32v, hdrop, List.nil_append,
        List.append_nil, List.map_nil, Nat.lt_irrefl, ↓reduceIte] at hm
      obtain ⟨-, henc_eq, henc⟩ := hm
      have hwr : Tcp.write_reset mem s out = ok (owedWritten o s1, out') := by
        rw [TcpEffect.Tcp.write_reset_eq]
        by_cases hmss : o.syn_mss = 0#u16
        · simp [htake, hab, hts, lift, hw, outgoing, opts, TcpEffect.owed_wire_len_eq,
            TcpEffect.wireLen, owedWritten, hmss]
        · have hmssv : o.syn_mss.val ≠ 0 := fun h => hmss (UScalar.eq_of_val_eq h)
          simp [htake, hab, hts, lift, hw, outgoing, opts, TcpEffect.owed_wire_len_eq,
            TcpEffect.wireLen, owedWritten, hmss, hmssv]
      have hlen' : out'.length = 32 := by
        have h1 : ⟪out'.val⟫.length = out'.length := by simp [Slice.length]
        rw [← h1, henc_eq]
        simp [TcpProtoSpec.WireRoundTrip.encode, TcpProtoSpec.WireRoundTrip.frame,
          TcpProtoSpec.WireRoundTrip.headerBytes, harea, hdrop]
      refine ⟨out', _, hwr, by rw [TcpEffect.wireLen_val, hts]; exact hlen', henc_eq, henc,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
      simp [owedOptions, hts]
  | false =>
    simp only [hts, Bool.false_eq_true, ↓reduceIte] at hout
    by_cases hmss : o.syn_mss = 0#u16
    · simp only [hmss, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hout
      let outgoing : fictionet_proto_tcp.segment.Outgoing :=
        { source_port := o.ends.local_port, destination_port := o.ends.remote_port,
          sequence := o.seq, acknowledgment := o.ack, flags := o.flags,
          window := 0#u16, urgent := 0#u16, options := ab }
      obtain ⟨⟨b, out'⟩, hw, hm⟩ := TcpSegmentRfc.write_rfc o.ends.network outgoing
        (Std.Array.empty U8).to_slice 20#usize out [] empty_options (fun _ hx => by simp at hx)
      have hdrop : out.val.drop 20 = [] := List.drop_eq_nil_iff.mpr (by omega)
      have h20v : (20#usize).val = 20 := rfl
      cases b with
      | false =>
        exfalso
        simp only [outgoing, hm0, hw0, ht0, hs0, hl0, h20v, hdrop, List.nil_append,
          List.map_nil, List.length_nil, Nat.lt_irrefl, ↓reduceIte] at hm
        apply hm.2
        refine ⟨by omega, by omega, ⟨fun _ hx => by simp at hx, by decide⟩, by decide, ?_⟩
        cases o.ends.network <;>
          simp [TcpProtoSpec.fixedHeaderLen, TcpProtoSpec.WireRoundTrip.optionAreaOf,
            TcpProtoSpec.WireRoundTrip.optionBytes, TcpProtoSpec.maxSegmentLen]
      | true =>
        simp only [outgoing, hm0, hw0, ht0, hs0, hl0, h20v, hdrop, List.nil_append,
          List.map_nil, Nat.lt_irrefl, ↓reduceIte] at hm
        obtain ⟨-, henc_eq, henc⟩ := hm
        have hwr : Tcp.write_reset mem s out = ok (owedWritten o s1, out') := by
          rw [TcpEffect.Tcp.write_reset_eq]
          simp [htake, hab, hts, lift, hw, outgoing, TcpEffect.owed_wire_len_eq,
            TcpEffect.wireLen, owedWritten, hmss]
        have hlen' : out'.length = 20 := by
          have h1 : ⟪out'.val⟫.length = out'.length := by simp [Slice.length]
          rw [← h1, henc_eq]
          simp [TcpProtoSpec.WireRoundTrip.encode, TcpProtoSpec.WireRoundTrip.frame,
            TcpProtoSpec.WireRoundTrip.headerBytes, TcpProtoSpec.WireRoundTrip.optionAreaOf,
            TcpProtoSpec.WireRoundTrip.optionBytes, hdrop]
        refine ⟨out', _, hwr, by rw [TcpEffect.wireLen_val]; simp [hts, hmss, hlen'], henc_eq, henc,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
        simp [owedOptions, hts, hmss]
    · have hne : (o.syn_mss != 0#u16) = true := by simp [hmss]
      simp only [hne, ↓reduceIte] at hout
      let opts : fictionet_proto_tcp.segment.Summary := { ab with mss := some o.syn_mss }
      let outgoing : fictionet_proto_tcp.segment.Outgoing :=
        { source_port := o.ends.local_port, destination_port := o.ends.remote_port,
          sequence := o.seq, acknowledgment := o.ack, flags := o.flags,
          window := 0#u16, urgent := 0#u16, options := opts }
      obtain ⟨⟨b, out'⟩, hw, hm⟩ := TcpSegmentRfc.write_rfc o.ends.network outgoing
        (Std.Array.empty U8).to_slice 24#usize out [] empty_options (fun _ hx => by simp at hx)
      have hdrop : out.val.drop 24 = [] := List.drop_eq_nil_iff.mpr (by omega)
      have harea : (TcpProtoSpec.WireRoundTrip.optionAreaOf
          [TcpProtoSpec.TcpOption.mss (UInt16.ofNat o.syn_mss.val)]).length = 4 := by
        simp [TcpProtoSpec.WireRoundTrip.optionAreaOf, TcpProtoSpec.WireRoundTrip.optionBytes,
          TcpProtoSpec.WireRoundTrip.encodeOption]
      have h24v : (24#usize).val = 24 := rfl
      cases b with
      | false =>
        exfalso
        simp only [outgoing, opts, hw0, ht0, hs0, hl0, h24v, hdrop, List.nil_append,
          List.append_nil, List.map_nil, List.length_nil, Nat.lt_irrefl, ↓reduceIte] at hm
        apply hm.2
        refine ⟨by omega, by omega, ⟨fun x hx => by simp at hx; subst hx; trivial, ?_⟩, ?_, ?_⟩
        · rw [harea]; decide
        · simp [TcpProtoSpec.fixedHeaderLen, harea]
        · cases o.ends.network <;>
            simp [TcpProtoSpec.fixedHeaderLen, harea, TcpProtoSpec.maxSegmentLen]
      | true =>
        simp only [outgoing, opts, hw0, ht0, hs0, hl0, h24v, hdrop, List.nil_append,
          List.append_nil, List.map_nil, Nat.lt_irrefl, ↓reduceIte] at hm
        obtain ⟨-, henc_eq, henc⟩ := hm
        have hwr : Tcp.write_reset mem s out = ok (owedWritten o s1, out') := by
          rw [TcpEffect.Tcp.write_reset_eq]
          have hmssv : o.syn_mss.val ≠ 0 := fun h => hmss (UScalar.eq_of_val_eq h)
          simp [htake, hab, hts, lift, hw, outgoing, opts, TcpEffect.owed_wire_len_eq,
            TcpEffect.wireLen, owedWritten, hmss, hmssv]
        have hlen' : out'.length = 24 := by
          have h1 : ⟪out'.val⟫.length = out'.length := by simp [Slice.length]
          rw [← h1, henc_eq]
          simp [TcpProtoSpec.WireRoundTrip.encode, TcpProtoSpec.WireRoundTrip.frame,
            TcpProtoSpec.WireRoundTrip.headerBytes, harea, hdrop]
        refine ⟨out', _, hwr, by rw [TcpEffect.wireLen_val]; simp [hts, hmss, hlen'], henc_eq, henc,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
        simp [owedOptions, hts, hmss]

end TcpLayerTopInv
