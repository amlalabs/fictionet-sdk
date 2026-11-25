import DhcpEngineClientEncodeParts

/-! # A client send, start to finish

`Send::start_encode` writes the fixed fields (`Send::fixed`), then options
53, 61, 50, 54 and 51 and the tail (`write_send_tail`); `Send::encode`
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
  (optBytes 50 (s.requested_ip.map DhcpEngineSend.be32Bytes) ++
  (optBytes 54 (s.server_id.map DhcpEngineSend.be32Bytes) ++
  (optBytes 51 (s.lease_time.map (fun d =>
    DhcpEngineSend.be32Bytes (DhcpEngineSend.durationToWord d))) ++
  (optBytes 55 (prlValue s cfg vals) ++
  (extrasBytes s cfg vals ++ optBytes 56 (DhcpEngineSend.diagnosticBytes s.diagnostic)))))))

/-- `message_type`: the DHCP message type code (RFC 2132 section 9.6). -/
theorem message_type_spec (k : SendType) :
    ∃ t, message_type k = ok t ∧ ofW t = (DhcpEngineSend.sendTypeToMessageType k).code := by
  cases k <;> exact ⟨_, rfl, rfl⟩

/-- `Send::fixed`: the fixed fields of a client message (RFC 2131 section 2,
Table 5). -/
theorem fixed_spec (s : Send) (cfg : ClientConfig) :
    ∃ fx, Send.fixed s cfg = ok fx ∧ fx.overload = .None ∧
      fx.header.op = 1#u8 ∧ fx.header.htype = cfg.htype ∧
      fx.header.hlen.val = (DhcpEngineSend.hwOf cfg).length ∧ fx.header.hops = 0#u8 ∧
      fx.header.xid = s.xid ∧ fx.header.secs = s.secs ∧
      fx.header.flags.val = (if s.broadcast then 32768 else 0) ∧ fx.header.ciaddr = s.ciaddr ∧
      fx.header.yiaddr = 0#u32 ∧ fx.header.siaddr = 0#u32 ∧ fx.header.giaddr = 0#u32 ∧
      fx.chaddr.val = DhcpEngineSend.hwOf cfg ++
        List.replicate (16 - (DhcpEngineSend.hwOf cfg).length) 0#u8 := by
  unfold Send.fixed
  obtain ⟨hw, hhw, hhwv⟩ := DhcpEngineClient.hardware_spec cfg
  rw [hhw, bind_ok]
  dsimp only
  have hle : hw.val.length ≤ 16 := by rw [hhwv]; exact DhcpEngineSend.hwOf_length_le cfg
  obtain ⟨⟨t, back⟩, ht, htv⟩ := Library.ok_of_spec
    (Std.Array.index_mut_SliceIndexRangeToUsizeSlice (Std.Array.repeat 16#usize 0#u8)
      { «end» := Slice.len hw } (by change hw.val.length ≤ 16; exact hle))
  obtain ⟨htval, -, hback⟩ := htv
  rw [ht, bind_ok₂]
  have htlen : t.val.length = hw.val.length := by
    have h1 : t.val = (Std.Array.repeat 16#usize 0#u8).val.slice 0 hw.val.length := htval
    rw [h1, DhcpValues.slice_length _ _ _ (by simp [Std.Array.repeat]; omega)]; omega
  rw [copy_from_slice_ok t hw htlen, bind_ok]
  simp only [lift, bind_ok]
  have hcast : (UScalar.cast .U8 (Slice.len hw)).val = hw.val.length := by
    rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits]; omega
  have hch : (back hw).val = DhcpEngineSend.hwOf cfg ++
      List.replicate (16 - (DhcpEngineSend.hwOf cfg).length) 0#u8 := by
    have h1 : (back hw).val = (Std.Array.repeat 16#usize 0#u8).val.setSlice! 0 hw.val := hback hw
    have hrep : (Std.Array.repeat 16#usize 0#u8).val = List.replicate 16 0#u8 := rfl
    rw [h1, hrep, setSlice_eq_append _ _ _ (by simp; omega), ← hhwv, List.take_zero,
      List.nil_append, List.drop_replicate]
    simp
  cases hb : s.broadcast with
  | true =>
    simp only [↓reduceIte]
    exact ⟨_, rfl, rfl, rfl, rfl, by rw [hcast, hhwv], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hch⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, rfl, rfl, rfl, by rw [hcast, hhwv], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hch⟩

/-- The fixed fields of a client send are valid for `write_fixed`. -/
theorem fixed_inputs_ok (s : Send) (cfg : ClientConfig) (fx : dhcp.Fixed) (out : Slice U8)
    (hfx : Send.fixed s cfg = ok fx) (hout : 240 ≤ out.val.length) :
    FixedInputsOk fx noSlice noSlice out := by
  obtain ⟨fx', hfx', -, hop, -, hhlen, -⟩ := fixed_spec s cfg
  rw [hfx] at hfx'
  have hx : fx = fx' := by simpa using hfx'
  subst hx
  have hn : noSlice.val = [] := noSlice_val
  refine ⟨hout, Or.inl (by rw [hop]; rfl), by rw [hhlen]; exact DhcpEngineSend.hwOf_length_le cfg,
    fun _ => ⟨by rw [hn]; simp, by simp [wire, hn]⟩, fun _ => ⟨by rw [hn]; simp, by simp [wire, hn]⟩⟩

/-- `Send::start_encode`: the fixed fields and every option of the send,
when they fit before the octet kept for 'end'. -/
theorem start_encode_spec (s : Send) (cfg : ClientConfig) (values out : Slice U8)
    (hout : 240 < out.val.length)
    (hfilt : s.prl = .Filtered → ∀ sp, cfg.prl = some sp →
      (DhcpEngineSend.spanOctets values.val sp).filter DhcpEngineSend.keptBeforeDiscover ≠ [])
    (hroom : 240 + (encBytes s cfg values.val).length < min out.val.length 65507) :
    ∃ fx w out', Send.fixed s cfg = ok fx ∧ Send.start_encode s cfg values out = ok (some w, out') ∧
      w.limit.val = min out.val.length 65507 ∧ out'.val.length = out.val.length ∧
      Emitted fx noSlice noSlice w out' (encBytes s cfg values.val) := by
  obtain ⟨fx, hfx, hov, -⟩ := fixed_spec s cfg
  obtain ⟨w0, out1, hst, hlim0, hl1, he0⟩ :=
    start_spec fx noSlice noSlice out (fixed_inputs_ok s cfg fx out hfx (by omega)) hov hout
  obtain ⟨t, ht, htv⟩ := message_type_spec s.kind
  simp only [encBytes, List.length_append, optBytes_length, List.length_singleton] at hroom
  rw [← hlim0] at hroom
  obtain ⟨w1, out2, hr1, hlw1, hn1, he1⟩ :=
    put_const_spec he0 53#u8 (by decide) (by decide) (by decide)
      [(DhcpEngineSend.sendTypeToMessageType s.kind).code]
      (Std.Array.to_slice (Std.Array.make 1#usize [t])) (by simp [to_slice_wire, htv])
      (by simp only [List.length_nil, List.length_singleton]; omega)
  obtain ⟨w2, out3, hr2, hlw2, hn2, he2⟩ := write_client_id_spec he1 cfg values (by
    rw [hlw1]; simp only [List.length_append, List.length_nil, optBytes_length, List.length_singleton]; omega)
  obtain ⟨w3, out4, hr3, hlw3, hn3, he3⟩ := write_address_spec he2 50#u8 (by decide) (by decide)
    (by decide) s.requested_ip (by
      rw [hlw2, hlw1]; simp only [List.length_append, List.length_nil, optBytes_length, List.length_singleton]; omega)
  obtain ⟨w4, out5, hr4, hlw4, hn4, he4⟩ := write_address_spec he3 54#u8 (by decide) (by decide)
    (by decide) s.server_id (by
      rw [hlw3, hlw2, hlw1]; simp only [List.length_append, List.length_nil, optBytes_length, List.length_singleton]; omega)
  obtain ⟨w5, out6, hr5, hlw5, hn5, he5⟩ := write_lease_spec he4 s.lease_time (by
      rw [hlw4, hlw3, hlw2, hlw1]; simp only [List.length_append, List.length_nil, optBytes_length, List.length_singleton]; omega)
  obtain ⟨w6, out7, hr6, hlw6, hn6, he6⟩ := write_send_tail_spec he5 s cfg values hfilt (by
      rw [hlw5, hlw4, hlw3, hlw2, hlw1]
      simp only [List.length_append, List.length_nil, optBytes_length, List.length_singleton]; omega)
  refine ⟨fx, w6, out7, hfx, ?_, by rw [hlw6, hlw5, hlw4, hlw3, hlw2, hlw1, hlim0],
    by rw [hn6, hn5, hn4, hn3, hn2, hn1, hl1], ?_⟩
  · have hst' : dhcp.Writer.start fx (Std.Array.to_slice (Std.Array.empty U8))
        (Std.Array.to_slice (Std.Array.empty U8)) out = ok (.Ok w0, out1) := hst
    unfold Send.start_encode
    simp only [hfx, lift, bind_ok]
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
        optBytes 61 ((DhcpEngineSend.clientIdOf cfg values.val).map DhcpEngineSend.specBytes) ++
        optBytes (ofW 50#u8) (s.requested_ip.map DhcpEngineSend.be32Bytes) ++
        optBytes (ofW 54#u8) (s.server_id.map DhcpEngineSend.be32Bytes) ++
        optBytes 51 (s.lease_time.map (fun d =>
          DhcpEngineSend.be32Bytes (DhcpEngineSend.durationToWord d))) ++
        (optBytes 55 (prlValue s cfg values.val) ++ (extrasBytes s cfg values.val ++
          optBytes 56 (DhcpEngineSend.diagnosticBytes s.diagnostic))) =
        encBytes s cfg values.val := by
      simp only [encBytes, List.nil_append, List.append_assoc]
      rfl
    rw [← hE]
    exact he6

/-- `Send::encode`: the message, 'end' and pad octets to 300, when the
options fit before the octet kept for 'end'. -/
theorem encode_spec (s : Send) (cfg : ClientConfig) (values out : Slice U8)
    (hout : 300 ≤ out.val.length)
    (hfilt : s.prl = .Filtered → ∀ sp, cfg.prl = some sp →
      (DhcpEngineSend.spanOctets values.val sp).filter DhcpEngineSend.keptBeforeDiscover ≠ [])
    (hroom : 241 + (encBytes s cfg values.val).length ≤ min out.val.length 65507) :
    ∃ fx n out', Send.fixed s cfg = ok fx ∧ Send.encode s cfg values out = ok (some n, out') ∧
      n.val = max (241 + (encBytes s cfg values.val).length) 300 ∧
      n.val ≤ out'.val.length ∧ n.val ≤ 65507 ∧
      HeaderWritten fx noSlice noSlice out'.val ∧
      (out'.val.slice 240 n.val).map ofW = encBytes s cfg values.val ++
        (255 :: List.replicate (n.val - 241 - (encBytes s cfg values.val).length) 0) := by
  obtain ⟨fx, w, out1, hfx, hst, hlim, hl1, he⟩ :=
    start_encode_spec s cfg values out (by omega) hfilt (by omega)
  obtain ⟨n, out2, hfin, hn, hnl, hl2, hh2, harea⟩ :=
    finish_spec fx noSlice noSlice w out1 _ he 300#usize (by rw [he.pos, hlim]; omega)
      (by change 300 ≤ w.limit.val; rw [hlim]; omega)
  have hpos := he.pos
  refine ⟨fx, n, out2, hfx, ?_, by rw [hn, hpos]; simp; omega, by omega, by omega, hh2, ?_⟩
  · unfold Send.encode
    rw [hst, bind_ok₂]
    simp only []
    rw [hfin, bind_ok₂]
  · rw [harea, hpos]
    have hk : n.val - (240 + (encBytes s cfg values.val).length) - 1 =
        n.val - 241 - (encBytes s cfg values.val).length := by omega
    rw [hk]

end DhcpClientEncode
