import DhcpEngineClientEncodePrl

/-! # The parts of a client send

The `*_spec` of `write_client_id`, `write_request_list`, `write_extras`,
`write_diagnostic` and `write_send_tail`, each stated with `Wrote` and the
value `DhcpEngineSend.sendToMessage` gives the option, and of
`message_type` and `Send.fixed`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpRead DhcpDecode DhcpEncode DhcpWriter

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
