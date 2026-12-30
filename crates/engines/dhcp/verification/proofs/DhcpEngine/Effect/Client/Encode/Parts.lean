import DhcpEngine.Effect.Client.Encode.Write

/-! # The parts of a client send

The `*_spec` of `write_client_id`, `write_request_list`, `write_extras`,
`write_diagnostic` and `write_send_tail`, each stated with `Wrote` and the
value `DhcpEngineSend.sendToMessage` gives the option, and of
`message_type` and `Send.fixed`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpRead DhcpDecode DhcpEncode DhcpWriter
open DhcpAddress (num)

namespace DhcpClientEncode

/-- A configured list as the spec reads it is the list's wire octets. -/
theorem specBytes_eq (l : List U8) : DhcpEngineSend.specBytes l = l.map ofW := rfl

/-- The instances of a list of codes are `chunksBytes` of the list. -/
theorem fbytes_eq_chunks (l : List U8) (h : l ≠ []) :
    fbytes l = chunksBytes 55 (l.map ofW) := by
  unfold fbytes chunksBytes chunksInsts
  have hne : (l.map ofW).isEmpty = false := by
    cases l with
    | nil => exact absurd rfl h
    | cons _ _ => rfl
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_map]

/-- `write_client_id`: option 61 with the identifier the configuration
sends (RFC 2132 section 9.14). -/
theorem write_client_id_spec {fx : dhcp.Fixed} {sn fl : Slice U8} {w : dhcp.Writer}
    {out : Slice U8} {E : Dhcp.Bytes} (he : Emitted fx sn fl w out E) (cfg : ClientConfig)
    (values : Slice U8)
    (hroom : 240 + E.length + (optBytes 61 ((DhcpEngineSend.clientIdOf cfg values.val).map
      DhcpEngineSend.specBytes)).length < w.limit.val) :
    Wrote fx sn fl w out E (optBytes 61 ((DhcpEngineSend.clientIdOf cfg values.val).map
      DhcpEngineSend.specBytes)) (write_client_id cfg values w out) := by
  unfold write_client_id
  cases hcid : cfg.client_id with
  | Absent =>
    have hn : DhcpEngineSend.clientIdOf cfg values.val = none := by
      simp [DhcpEngineSend.clientIdOf, hcid]
    rw [hn]
    exact wrote_nil he
  | Octets span =>
    have hn : DhcpEngineSend.clientIdOf cfg values.val =
        some (DhcpEngineSend.spanOctets values.val span) := by
      simp [DhcpEngineSend.clientIdOf, hcid]
    rw [hn] at hroom ⊢
    dsimp only
    obtain ⟨s, hs, hsv⟩ := DhcpEngineClient.span_octets_spec values span
    rw [hs, bind_ok]
    have hw : wire s = DhcpEngineSend.specBytes (DhcpEngineSend.spanOctets values.val span) := by
      rw [wire, hsv]; rfl
    have h := put_spec he 61#u8 s (by decide) (by decide) (by decide) (by
      simp only [Option.map_some, optBytes_length, List.length_map, DhcpEngineSend.specBytes]
        at hroom
      rw [hsv]; exact hroom)
    rw [hw] at h
    exact h
  | Hardware =>
    have hn : DhcpEngineSend.clientIdOf cfg values.val =
        some (cfg.htype :: DhcpEngineSend.hwOf cfg) := by
      simp [DhcpEngineSend.clientIdOf, hcid]
    rw [hn] at hroom ⊢
    dsimp only
    obtain ⟨hw, hhw, hhwv⟩ := DhcpEngineClient.hardware_spec cfg
    rw [hhw, bind_ok]
    have hhwlen : hw.val.length ≤ 16 := by rw [hhwv]; exact DhcpEngineSend.hwOf_length_le cfg
    obtain ⟨id1, hid1, hid1v⟩ :=
      DhcpEncode.array_update_ok (Std.Array.repeat 17#usize 0#u8) 0#usize cfg.htype (by decide)
    rw [hid1, bind_ok]
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
      (Usize.add_spec (x := 1#usize) (y := Slice.len hw) (by scalar_tac))
    have hi1v' : i1.val = 1 + hw.val.length := by simpa using hi1v
    rw [hi1, bind_ok]
    obtain ⟨⟨s, back⟩, hs, hsv⟩ := Library.ok_of_spec
      (Std.Array.index_mut_SliceIndexRangeUsizeSlice.step id1 { start := 1#usize, «end» := i1 }
        (by change 1 ≤ i1.val; omega) (by change i1.val ≤ 17; omega))
    obtain ⟨hsval, -, hback⟩ := hsv
    rw [hs, bind_ok₂]
    have hid1len : id1.val.length = 17 := by simp [id1.property]
    have hslen : s.val.length = hw.val.length := by
      have hsval' : s.val = id1.val.slice 1 i1.val := hsval
      rw [hsval', DhcpValues.slice_length _ _ _ (by omega)]; omega
    rw [copy_from_slice_ok s hw hslen, bind_ok]
    rw [bind_ok]
    simp only [Std.Array.index_SliceIndexRangeToUsizeSlice]
    have hbl : (back hw).val.length = 17 := by simp [(back hw).property]
    obtain ⟨s2, hs2, hs2v⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        { «end» := i1 } (Std.Array.to_slice (back hw))
        (by change i1.val ≤ (Std.Array.to_slice (back hw)).val.length
            rw [to_slice_length]; simp; omega))
    rw [hs2, bind_ok]
    have htake1 : id1.val.take 1 = [cfg.htype] := by
      rw [hid1v]; simp [Std.Array.repeat]
    have hs2val : s2.val = cfg.htype :: hw.val := by
      have h2 : (Std.Array.to_slice (back hw)).val = (back hw).val := by simp [Std.Array.to_slice]
      have hs2' : s2.val = (Std.Array.to_slice (back hw)).val.slice 0 i1.val := hs2v.1
      have hb : (back hw).val = id1.val.setSlice! 1 hw.val := hback hw
      rw [hs2', h2, hb, setSlice_eq_append _ _ _ (by omega), htake1, hi1v']
      simp only [List.slice, List.drop_zero, Nat.sub_zero]
      rw [List.take_left' (by simp [Nat.add_comm])]
      rfl
    have hwire : wire s2 = DhcpEngineSend.specBytes (cfg.htype :: DhcpEngineSend.hwOf cfg) := by
      rw [wire, hs2val, ← hhwv]; rfl
    have h := put_spec he 61#u8 s2 (by decide) (by decide) (by decide) (by
      simp only [Option.map_some, optBytes_length, DhcpEngineSend.specBytes, List.length_map,
        List.length_cons] at hroom
      rw [hs2val, List.length_cons, hhwv]; exact hroom)
    rw [hwire] at h
    exact h

/-- The value the spec reads for option 55 in a send. -/
def prlValue (s : Send) (cfg : ClientConfig) (vals : List U8) : Option Dhcp.Bytes :=
  match s.prl with
  | .Omitted => none
  | .Configured => cfg.prl.map (fun sp =>
      DhcpEngineSend.specBytes (DhcpEngineSend.spanOctets vals sp))
  | .Filtered => cfg.prl.map (fun sp => DhcpEngineSend.specBytes
      ((DhcpEngineSend.spanOctets vals sp).filter DhcpEngineSend.keptBeforeDiscover))

/-- `write_request_list`: option 55 as the send carries it. -/
theorem write_request_list_spec {fx : dhcp.Fixed} {sn fl : Slice U8} {w : dhcp.Writer}
    {out : Slice U8} {E : Dhcp.Bytes} (he : Emitted fx sn fl w out E) (s : Send)
    (cfg : ClientConfig) (values : Slice U8)
    (hfilt : s.prl = .Filtered → ∀ sp, cfg.prl = some sp →
      (DhcpEngineSend.spanOctets values.val sp).filter DhcpEngineSend.keptBeforeDiscover ≠ [])
    (hroom : 240 + E.length + (optBytes 55 (prlValue s cfg values.val)).length < w.limit.val) :
    Wrote fx sn fl w out E (optBytes 55 (prlValue s cfg values.val))
      (write_request_list s cfg values w out) := by
  unfold write_request_list
  cases hp : cfg.prl with
  | none =>
    have hv : prlValue s cfg values.val = none := by
      unfold prlValue; cases s.prl <;> simp [hp]
    rw [hv]
    exact wrote_nil he
  | some sp =>
    cases hq : s.prl with
    | Omitted =>
      have hv : prlValue s cfg values.val = none := by simp [prlValue, hq]
      rw [hv]
      exact wrote_nil he
    | Configured =>
      have hv : prlValue s cfg values.val =
          some (DhcpEngineSend.specBytes (DhcpEngineSend.spanOctets values.val sp)) := by
        simp [prlValue, hq, hp]
      rw [hv] at hroom ⊢
      dsimp only
      obtain ⟨t, ht, htv⟩ := DhcpEngineClient.span_octets_spec values sp
      rw [ht, bind_ok]
      have hw : wire t = DhcpEngineSend.specBytes (DhcpEngineSend.spanOctets values.val sp) := by
        rw [wire, htv]; rfl
      have h := put_spec he 55#u8 t (by decide) (by decide) (by decide) (by
        simp only [optBytes_length, DhcpEngineSend.specBytes, List.length_map] at hroom
        rw [htv]; exact hroom)
      rw [hw] at h
      exact h
    | Filtered =>
      set F := (DhcpEngineSend.spanOctets values.val sp).filter DhcpEngineSend.keptBeforeDiscover
        with hF
      have hne : F ≠ [] := hfilt hq sp hp
      have hv : prlValue s cfg values.val = some (DhcpEngineSend.specBytes F) := by
        simp [prlValue, hq, hp, F]
      rw [hv] at hroom ⊢
      dsimp only
      obtain ⟨t, ht, htv⟩ := DhcpEngineClient.span_octets_spec values sp
      rw [ht, bind_ok]
      have hfb : fbytes (t.val.filter DhcpEngineSend.keptBeforeDiscover) =
          optBytes 55 (some (DhcpEngineSend.specBytes F)) := by
        rw [htv, ← hF, fbytes_eq_chunks F hne]
        rfl
      have h := write_filtered_prl_spec he t (by rw [hfb]; exact hroom)
      rw [hfb] at h
      exact h

/-- The options 57 and 60 a send carries (RFC 2131 section 4.4.1, Table 5). -/
def extrasBytes (s : Send) (cfg : ClientConfig) (vals : List U8) : Dhcp.Bytes :=
  optBytes 57 (if s.extras then some (DhcpEngineSend.be16Bytes cfg.maximum_size) else none) ++
    optBytes 60 (if s.extras then cfg.vendor_class.map (fun sp =>
      DhcpEngineSend.specBytes (DhcpEngineSend.spanOctets vals sp)) else none)

/-- `write_extras`: the maximum message size and the vendor class. -/
theorem write_extras_spec {fx : dhcp.Fixed} {sn fl : Slice U8} {w : dhcp.Writer}
    {out : Slice U8} {E : Dhcp.Bytes} (he : Emitted fx sn fl w out E) (s : Send)
    (cfg : ClientConfig) (values : Slice U8)
    (hroom : 240 + E.length + (extrasBytes s cfg values.val).length < w.limit.val) :
    Wrote fx sn fl w out E (extrasBytes s cfg values.val) (write_extras s cfg values w out) := by
  unfold write_extras
  cases hx : s.extras with
  | false =>
    have hb : extrasBytes s cfg values.val = [] := by simp [extrasBytes, hx, optBytes]
    rw [hb]
    exact wrote_nil he
  | true =>
    simp only [↓reduceIte]
    obtain ⟨a, ha, hav⟩ := u16_bytes_spec cfg.maximum_size
    rw [ha, bind_ok]
    simp only [lift, bind_ok]
    have hw57 : wire (Std.Array.to_slice a) = DhcpEngineSend.be16Bytes cfg.maximum_size := by
      rw [to_slice_wire, hav]
    have hb : extrasBytes s cfg values.val = chunksBytes (ofW 57#u8) (wire (Std.Array.to_slice a)) ++
        optBytes 60 (cfg.vendor_class.map (fun sp =>
          DhcpEngineSend.specBytes (DhcpEngineSend.spanOctets values.val sp))) := by
      rw [hw57]; simp [extrasBytes, hx, optBytes]; rfl
    rw [hb] at hroom ⊢
    have hl57 : (chunksBytes (ofW 57#u8) (wire (Std.Array.to_slice a))).length =
        minTlvCost (Std.Array.to_slice a).val.length := by
      rw [chunksBytes_length, wire_length]
    refine wrote_seq (put_spec he 57#u8 (Std.Array.to_slice a) (by decide) (by decide)
      (by decide) (by rw [List.length_append, hl57] at hroom; omega)) ?_
    intro w1 out1 he1 hl1 hn1
    cases hv : cfg.vendor_class with
    | none => exact wrote_nil he1
    | some sp =>
      dsimp only
      obtain ⟨t, ht, htv⟩ := DhcpEngineClient.span_octets_spec values sp
      rw [ht, bind_ok]
      have hw : wire t = DhcpEngineSend.specBytes (DhcpEngineSend.spanOctets values.val sp) := by
        rw [wire, htv]; rfl
      rw [hv] at hroom
      have h := put_spec he1 60#u8 t (by decide) (by decide) (by decide) (by
        simp only [Option.map_some, optBytes_length, DhcpEngineSend.specBytes, List.length_map,
          List.length_append] at hroom
        rw [List.length_append, hl1, htv, hl57]; omega)
      rw [hw] at h
      exact h

/-- `put` of a value whose octets are known. -/
theorem put_const_spec {fx : dhcp.Fixed} {sn fl : Slice U8} {w : dhcp.Writer}
    {out : Slice U8} {E : Dhcp.Bytes} (he : Emitted fx sn fl w out E) (code : U8)
    (h0 : code ≠ 0#u8) (h52 : code ≠ 52#u8) (h255 : code ≠ 255#u8) (v : Dhcp.Bytes)
    (t : Slice U8) (hw : wire t = v)
    (hroom : 240 + E.length + minTlvCost v.length < w.limit.val) :
    Wrote fx sn fl w out E (optBytes (ofW code) (some v)) (put w code t out) := by
  have h := put_spec he code t h0 h52 h255 (by rw [← wire_length, hw]; exact hroom)
  rw [hw] at h
  exact h

/-- `write_diagnostic`: option 56 with the message a DHCPDECLINE or
DHCPRELEASE carries (RFC 2131 Table 5). -/
theorem write_diagnostic_spec {fx : dhcp.Fixed} {sn fl : Slice U8} {w : dhcp.Writer}
    {out : Slice U8} {E : Dhcp.Bytes} (he : Emitted fx sn fl w out E) (s : Send)
    (hroom : 240 + E.length +
      (optBytes 56 (DhcpEngineSend.diagnosticBytes s.diagnostic)).length < w.limit.val) :
    Wrote fx sn fl w out E (optBytes 56 (DhcpEngineSend.diagnosticBytes s.diagnostic))
      (write_diagnostic s w out) := by
  unfold write_diagnostic
  cases hd : s.diagnostic with
  | None => exact wrote_nil he
  | InUse =>
    rw [hd] at hroom
    simp only [lift, bind_ok]
    simp only [DhcpEngineSend.diagnosticBytes, optBytes_length] at hroom
    exact put_const_spec he 56#u8 (by decide) (by decide) (by decide) _ _ rfl hroom
  | Released =>
    rw [hd] at hroom
    simp only [lift, bind_ok]
    simp only [DhcpEngineSend.diagnosticBytes, optBytes_length] at hroom
    exact put_const_spec he 56#u8 (by decide) (by decide) (by decide) _ _ rfl hroom

/-- `write_send_tail`: options 55, 57, 60 and 56, in that order. -/
theorem write_send_tail_spec {fx : dhcp.Fixed} {sn fl : Slice U8} {w : dhcp.Writer}
    {out : Slice U8} {E : Dhcp.Bytes} (he : Emitted fx sn fl w out E) (s : Send)
    (cfg : ClientConfig) (values : Slice U8)
    (hfilt : s.prl = .Filtered → ∀ sp, cfg.prl = some sp →
      (DhcpEngineSend.spanOctets values.val sp).filter DhcpEngineSend.keptBeforeDiscover ≠ [])
    (hroom : 240 + E.length + (optBytes 55 (prlValue s cfg values.val) ++
      (extrasBytes s cfg values.val ++
        optBytes 56 (DhcpEngineSend.diagnosticBytes s.diagnostic))).length < w.limit.val) :
    Wrote fx sn fl w out E (optBytes 55 (prlValue s cfg values.val) ++
      (extrasBytes s cfg values.val ++ optBytes 56 (DhcpEngineSend.diagnosticBytes s.diagnostic)))
      (write_send_tail s cfg values w out) := by
  unfold write_send_tail
  simp only [List.length_append] at hroom
  refine wrote_seq (write_request_list_spec he s cfg values hfilt (by omega)) ?_
  intro w1 out1 he1 hl1 _
  refine wrote_seq (write_extras_spec he1 s cfg values (by rw [hl1, List.length_append]; omega)) ?_
  intro w2 out2 he2 hl2 _
  exact write_diagnostic_spec he2 s (by simp only [List.length_append]; rw [hl2, hl1]; omega)

end DhcpClientEncode


/-! # A client send, start to finish

`Client::start_encode` writes the fixed fields (`Send::fixed`), then options
53, 61, 50, 54 and 51 and the tail (`write_send_tail`); `Client::encode`
then finishes the message with 'end' and pads it to 300 octets.
`encode_spec`: when the options fit before the octet kept for 'end', the
encoding succeeds, and its octets after the header are the options
`encBytes`, 'end' and pad octets. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpRead DhcpDecode DhcpEncode DhcpWriter

namespace DhcpClientEncode

/-- No octets: the 'sname' and 'file' a client send leaves empty. -/
abbrev noSlice : Slice U8 := Std.Array.to_slice (Std.Array.empty U8)

theorem noSlice_val : noSlice.val = [] := by simp [noSlice, Std.Array.empty]

/-- The options of a send, in the order `start_encode` writes them. -/
def encBytes (s : Send) (cfg : ClientConfig) (vals : List U8) : Dhcp.Bytes :=
  optBytes 53 (some [(DhcpEngineSend.sendTypeToMessageType s.kind).code]) ++
  (optBytes 61 ((DhcpEngineSend.clientIdOf cfg vals).map DhcpEngineSend.specBytes) ++
  (optBytes 50 (s.requested_ip.map fun a => DhcpEngineSend.specBytes a.octets.val) ++
  (optBytes 54 (s.server_id.map fun a => DhcpEngineSend.specBytes a.octets.val) ++
  (optBytes 51 (s.lease_time.map (fun d =>
    DhcpEngineSend.be32Bytes (DhcpEngineSend.durationToWord d))) ++
  (optBytes 55 (prlValue s cfg vals) ++
  (extrasBytes s cfg vals ++ optBytes 56 (DhcpEngineSend.diagnosticBytes s.diagnostic)))))))

/-- `message_type`: the DHCP message type code (RFC 2132 section 9.6). -/
theorem message_type_spec (k : SendType) :
    ∃ t, message_type k = ok t ∧ ofW t = (DhcpEngineSend.sendTypeToMessageType k).code := by
  cases k <;> exact ⟨_, rfl, rfl⟩

/-- Result of `Send::fixed`: the fixed fields of a client message. -/
structure FixedResult (s : Send) (cfg : ClientConfig) where
  fixed : dhcp.Fixed
  result : Send.fixed s cfg = ok fixed
  overload : fixed.overload = .None
  op : fixed.header.op = 1#u8
  htype : fixed.header.htype = cfg.htype
  hlen : fixed.header.hlen.val = (DhcpEngineSend.hwOf cfg).length
  hops : fixed.header.hops = 0#u8
  xid : fixed.header.xid = s.xid
  secs : fixed.header.secs = s.secs
  flags : fixed.header.flags.val = (if s.broadcast then 32768 else 0)
  ciaddr : fixed.header.ciaddr = (num s.ciaddr)
  yiaddr : fixed.header.yiaddr = 0#u32
  siaddr : fixed.header.siaddr = 0#u32
  giaddr : fixed.header.giaddr = 0#u32
  chaddr : fixed.chaddr.val = DhcpEngineSend.hwOf cfg ++
    List.replicate (16 - (DhcpEngineSend.hwOf cfg).length) 0#u8

/-- `Send::fixed`: the fixed fields of a client message (RFC 2131 section 2,
Table 5). -/
theorem fixed_spec (s : Send) (cfg : ClientConfig) :
    Nonempty (FixedResult s cfg) := by
  obtain ⟨hw, hhw, hhwv⟩ := DhcpEngineClient.hardware_spec cfg
  have hle : hw.val.length ≤ 16 := by rw [hhwv]; exact DhcpEngineSend.hwOf_length_le cfg
  obtain ⟨⟨t, back⟩, ht, htv⟩ := Library.ok_of_spec
    (Std.Array.index_mut_SliceIndexRangeToUsizeSlice (Std.Array.repeat 16#usize 0#u8)
      { «end» := Slice.len hw } (by change hw.val.length ≤ 16; exact hle))
  obtain ⟨htval, -, hback⟩ := htv
  have htlen : t.val.length = hw.val.length := by
    have h1 : t.val = (Std.Array.repeat 16#usize 0#u8).val.slice 0 hw.val.length := htval
    rw [h1, DhcpValues.slice_length _ _ _ (by simp [Std.Array.repeat]; omega)]; omega
  have hcast : (UScalar.cast .U8 (Slice.len hw)).val = hw.val.length := by
    rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits]; omega
  have hch : (back hw).val = DhcpEngineSend.hwOf cfg ++
      List.replicate (16 - (DhcpEngineSend.hwOf cfg).length) 0#u8 := by
    have h1 : (back hw).val = (Std.Array.repeat 16#usize 0#u8).val.setSlice! 0 hw.val := hback hw
    have hrep : (Std.Array.repeat 16#usize 0#u8).val = List.replicate 16 0#u8 := rfl
    rw [h1, hrep, setSlice_eq_append _ _ _ (by simp; omega), ← hhwv, List.take_zero,
      List.nil_append, List.drop_replicate]
    simp
  obtain ⟨fx, hrun⟩ : ∃ fx, Send.fixed s cfg = ok fx := by
    unfold Send.fixed
    rw [hhw, bind_ok]
    dsimp only
    rw [ht, bind_ok₂, copy_from_slice_ok t hw htlen, bind_ok]
    simp only [lift, DhcpAddress.to_bits_eq, bind_ok]
    split <;> (rw [bind_ok₂]; exact ⟨_, rfl⟩)
  have hcode := hrun
  unfold Send.fixed at hcode
  rw [hhw, bind_ok] at hcode
  dsimp only at hcode
  rw [ht, bind_ok₂, copy_from_slice_ok t hw htlen, bind_ok] at hcode
  simp only [lift, DhcpAddress.to_bits_eq, bind_ok] at hcode
  split at hcode <;> rename_i hb <;> rw [bind_ok₂, Result.ok.injEq] at hcode <;> subst hcode <;>
  exact ⟨{
    fixed := _
    result := hrun
    overload := rfl
    op := rfl
    htype := rfl
    hlen := by show (UScalar.cast .U8 (Slice.len hw)).val = _; rw [hcast, hhwv]
    hops := rfl
    xid := rfl
    secs := rfl
    flags := by split <;> first | rfl | simp_all
    ciaddr := rfl
    yiaddr := rfl
    siaddr := rfl
    giaddr := rfl
    chaddr := hch
  }⟩

/-- The fixed fields of a client send are valid for `write_fixed`. -/
theorem fixed_inputs_ok (s : Send) (cfg : ClientConfig) (fx : dhcp.Fixed) (out : Slice U8)
    (hfx : Send.fixed s cfg = ok fx) (hout : 240 ≤ out.val.length) :
    FixedInputsOk fx noSlice noSlice out := by
  obtain ⟨rfx⟩ := fixed_spec s cfg
  have hx : fx = rfx.fixed := by
    have h := rfx.result
    rw [hfx] at h
    simpa using h
  subst hx
  have hn : noSlice.val = [] := noSlice_val
  exact {
    room := hout
    op := Or.inl (by rw [rfx.op]; rfl)
    hlen := by rw [rfx.hlen]; exact DhcpEngineSend.hwOf_length_le cfg
    sname := fun _ => ⟨by rw [hn]; simp, by simp [wire, hn]⟩
    file := fun _ => ⟨by rw [hn]; simp, by simp [wire, hn]⟩
  }

variable {B M O Q V W S : Type}

/-- Result of `Client::start_encode`: the writer state and emitted option bytes. -/
structure StartEncodeResult (inst : Memory M B O Q V W S) (c : Client B M O Q V W S) (s : Send)
    (values out : Slice U8) where
  fixed : dhcp.Fixed
  writer : dhcp.Writer
  out' : Slice U8
  fixed_ok : Send.fixed s c.config = ok fixed
  result : Client.start_encode inst c s out = ok (some writer, out')
  limit : writer.limit.val = min out.val.length 65507
  out_len : out'.val.length = out.val.length
  emitted : Emitted fixed noSlice noSlice writer out' (encBytes s c.config values.val)

/-- `Client::start_encode`: the fixed fields and every option of the send,
when they fit before the octet kept for 'end'. -/
theorem start_encode_spec (inst : Memory M B O Q V W S) (c : Client B M O Q V W S) (s : Send)
    (values out : Slice U8)
    (view : inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref c.values = ok values)
    (hout : 240 < out.val.length)
    (hfilt : s.prl = .Filtered → ∀ sp, c.config.prl = some sp →
      (DhcpEngineSend.spanOctets values.val sp).filter DhcpEngineSend.keptBeforeDiscover ≠ [])
    (hroom : 240 + (encBytes s c.config values.val).length < min out.val.length 65507) :
    Nonempty (StartEncodeResult inst c s values out) := by
  obtain ⟨rfx⟩ := fixed_spec s c.config
  have hfx := rfx.result
  have hov := rfx.overload
  obtain ⟨w0, out1, hst, ⟨hlim0, hl1, he0⟩⟩ :=
    start_spec rfx.fixed noSlice noSlice out (fixed_inputs_ok s c.config rfx.fixed out hfx (by omega)) hov hout
  obtain ⟨t, ht, htv⟩ := message_type_spec s.kind
  simp only [encBytes, List.length_append, optBytes_length, List.length_singleton] at hroom
  rw [← hlim0] at hroom
  obtain ⟨w1, out2, hr1, ⟨hlw1, hn1, he1⟩⟩ :=
    put_const_spec he0 53#u8 (by decide) (by decide) (by decide)
      [(DhcpEngineSend.sendTypeToMessageType s.kind).code]
      (Std.Array.to_slice (Std.Array.make 1#usize [t])) (by simp [to_slice_wire, htv])
      (by simp only [List.length_nil, List.length_singleton]; omega)
  obtain ⟨w2, out3, hr2, ⟨hlw2, hn2, he2⟩⟩ := write_client_id_spec he1 c.config values (by
    rw [hlw1]; simp only [List.length_append, List.length_nil, optBytes_length, List.length_singleton]; omega)
  obtain ⟨w3, out4, hr3, ⟨hlw3, hn3, he3⟩⟩ := write_address_spec he2 50#u8 (by decide) (by decide)
    (by decide) s.requested_ip (by
      rw [hlw2, hlw1]; simp only [List.length_append, List.length_nil, optBytes_length, List.length_singleton]; omega)
  obtain ⟨w4, out5, hr4, ⟨hlw4, hn4, he4⟩⟩ := write_address_spec he3 54#u8 (by decide) (by decide)
    (by decide) s.server_id (by
      rw [hlw3, hlw2, hlw1]; simp only [List.length_append, List.length_nil, optBytes_length, List.length_singleton]; omega)
  obtain ⟨w5, out6, hr5, ⟨hlw5, hn5, he5⟩⟩ := write_lease_spec he4 s.lease_time (by
      rw [hlw4, hlw3, hlw2, hlw1]; simp only [List.length_append, List.length_nil, optBytes_length, List.length_singleton]; omega)
  obtain ⟨w6, out7, hr6, ⟨hlw6, hn6, he6⟩⟩ := write_send_tail_spec he5 s c.config values hfilt (by
      rw [hlw5, hlw4, hlw3, hlw2, hlw1]
      simp only [List.length_append, List.length_nil, optBytes_length, List.length_singleton]; omega)
  refine ⟨{
    fixed := rfx.fixed
    writer := w6
    out' := out7
    fixed_ok := hfx
    result := ?_
    limit := by rw [hlw6, hlw5, hlw4, hlw3, hlw2, hlw1, hlim0]
    out_len := by rw [hn6, hn5, hn4, hn3, hn2, hn1, hl1]
    emitted := ?_
  }⟩
  · have hst' : dhcp.Writer.start rfx.fixed (Std.Array.to_slice (Std.Array.empty U8))
        (Std.Array.to_slice (Std.Array.empty U8)) out = ok (.Ok w0, out1) := hst
    unfold Client.start_encode
    simp only [view, hfx, lift, bind_ok]
    rw [hst', bind_ok₂]
    simp only [ht, bind_ok]
    rw [hr1, bind_ok₃]
    simp only [↓reduceIte]
    rw [hr2, bind_ok₃]
    simp only [↓reduceIte]
    rw [hr3, bind_ok₃]
    simp only [↓reduceIte]
    rw [hr4, bind_ok₃]
    simp only [↓reduceIte]
    rw [hr5, bind_ok₃]
    simp only [↓reduceIte]
    rw [hr6, bind_ok₃]
    simp only [↓reduceIte]
  · have hE : [] ++ optBytes (ofW 53#u8) (some [(DhcpEngineSend.sendTypeToMessageType s.kind).code]) ++
        optBytes 61 ((DhcpEngineSend.clientIdOf c.config values.val).map DhcpEngineSend.specBytes) ++
        optBytes (ofW 50#u8) (s.requested_ip.map fun a => DhcpEngineSend.specBytes a.octets.val) ++
        optBytes (ofW 54#u8) (s.server_id.map fun a => DhcpEngineSend.specBytes a.octets.val) ++
        optBytes 51 (s.lease_time.map (fun d =>
          DhcpEngineSend.be32Bytes (DhcpEngineSend.durationToWord d))) ++
        (optBytes 55 (prlValue s c.config values.val) ++ (extrasBytes s c.config values.val ++
          optBytes 56 (DhcpEngineSend.diagnosticBytes s.diagnostic))) =
        encBytes s c.config values.val := by
      simp only [encBytes, List.nil_append, List.append_assoc]
      rfl
    rw [← hE]
    exact he6

/-- Result of `Client::encode`: the encoded buffer, its length, and its header
and option-area contents. -/
structure EncodeResult (inst : Memory M B O Q V W S) (c : Client B M O Q V W S) (s : Send)
    (values out : Slice U8) where
  fixed : dhcp.Fixed
  len : Usize
  out' : Slice U8
  fixed_ok : Send.fixed s c.config = ok fixed
  result : Client.encode inst c s out = ok (some len, out')
  len_eq : len.val = max (241 + (encBytes s c.config values.val).length) 300
  len_le_out : len.val ≤ out'.val.length
  len_le_max : len.val ≤ 65507
  header : HeaderWritten fixed noSlice noSlice out'.val
  area : (out'.val.slice 240 len.val).map ofW = encBytes s c.config values.val ++
    (255 :: List.replicate (len.val - 241 - (encBytes s c.config values.val).length) 0)

/-- `Client::encode`: the message, 'end' and pad octets to 300, when the
options fit before the octet kept for 'end'. -/
theorem encode_spec (inst : Memory M B O Q V W S) (c : Client B M O Q V W S) (s : Send)
    (values out : Slice U8)
    (view : inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref c.values = ok values)
    (hout : 300 ≤ out.val.length)
    (hfilt : s.prl = .Filtered → ∀ sp, c.config.prl = some sp →
      (DhcpEngineSend.spanOctets values.val sp).filter DhcpEngineSend.keptBeforeDiscover ≠ [])
    (hroom : 241 + (encBytes s c.config values.val).length ≤ min out.val.length 65507) :
    Nonempty (EncodeResult inst c s values out) := by
  obtain ⟨rs⟩ := start_encode_spec inst c s values out view (by omega) hfilt (by omega)
  have he := rs.emitted
  have hlim := rs.limit
  obtain ⟨n, out2, hfin, ⟨hn, hnl, hl2, ⟨hh2, harea⟩⟩⟩ :=
    finish_spec rs.fixed noSlice noSlice rs.writer rs.out' _ he 300#usize (by rw [he.pos, hlim]; omega)
      (by change 300 ≤ rs.writer.limit.val; rw [hlim]; omega)
  have hpos := he.pos
  have hl1 := rs.out_len
  refine ⟨{
    fixed := rs.fixed
    len := n
    out' := out2
    fixed_ok := rs.fixed_ok
    result := ?_
    len_eq := by rw [hn, hpos]; simp; omega
    len_le_out := by omega
    len_le_max := by omega
    header := hh2
    area := ?_
  }⟩
  · unfold Client.encode
    rw [rs.result, bind_ok₂]
    simp only []
    rw [hfin, bind_ok₂]
  · rw [harea, hpos]
    have hk : n.val - (240 + (encBytes s c.config values.val).length) - 1 =
        n.val - 241 - (encBytes s c.config values.val).length := by omega
    rw [hk]

end DhcpClientEncode
