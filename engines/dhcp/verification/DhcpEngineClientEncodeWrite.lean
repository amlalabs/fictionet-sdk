import DhcpWriterEmit
import DhcpEngineClient

/-! # The options of a client send, one function at a time

`engines/dhcp/src/lib.rs` writes a client `Send` through
`protocols/dhcp`'s `Writer`: `put` appends one option, and `write_address`,
`write_lease`, `write_client_id`, `write_extras` and `write_diagnostic`
each write the options of one part of the send. `Wrote fx sn fl w out E B
r`: the call `r` succeeds and adds the octets `B` after the options `E`
already written (`DhcpWriter.Emitted`). Each theorem here is the `*_spec` of
one function, stated with `Wrote`; `wrote_seq` chains two calls the way the
translated code does. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpRead DhcpDecode DhcpEncode DhcpWriter

namespace DhcpClientEncode

/-- The call `r` succeeds, keeps the writer's limit and the buffer's
length, and adds the octets `B` after the options `E`. -/
def Wrote (fx : dhcp.Fixed) (sn fl : Slice U8) (w : dhcp.Writer) (out : Slice U8)
    (E B : Dhcp.Bytes) (r : Result (Bool × dhcp.Writer × Slice U8)) : Prop :=
  ∃ w' out', r = ok (true, w', out') ∧ w'.limit = w.limit ∧
    out'.val.length = out.val.length ∧ Emitted fx sn fl w' out' (E ++ B)

/-- The octets of option `c` holding `v`, none when there is no value. -/
def optBytes (c : UInt8) : Option Dhcp.Bytes → Dhcp.Bytes
  | none => []
  | some v => chunksBytes c v

theorem optBytes_length (c : UInt8) (o : Option Dhcp.Bytes) :
    (optBytes c o).length = match o with
      | none => 0
      | some v => minTlvCost v.length := by
  cases o with
  | none => rfl
  | some v => exact chunksBytes_length c v

/-- A call that writes nothing. -/
theorem wrote_nil {fx : dhcp.Fixed} {sn fl : Slice U8} {w : dhcp.Writer} {out : Slice U8}
    {E : Dhcp.Bytes} (he : Emitted fx sn fl w out E) :
    Wrote fx sn fl w out E [] (ok (true, w, out)) :=
  ⟨w, out, rfl, rfl, rfl, by rw [List.append_nil]; exact he⟩

/-- Two calls in a row, the second only when the first succeeds. -/
theorem wrote_seq {fx : dhcp.Fixed} {sn fl : Slice U8} {w : dhcp.Writer} {out : Slice U8}
    {E B1 B2 : Dhcp.Bytes} {r1 : Result (Bool × dhcp.Writer × Slice U8)}
    {k : dhcp.Writer → Slice U8 → Result (Bool × dhcp.Writer × Slice U8)}
    (h1 : Wrote fx sn fl w out E B1 r1)
    (h2 : ∀ w1 out1, Emitted fx sn fl w1 out1 (E ++ B1) → w1.limit = w.limit →
      out1.val.length = out.val.length → Wrote fx sn fl w1 out1 (E ++ B1) B2 (k w1 out1)) :
    Wrote fx sn fl w out E (B1 ++ B2)
      (do
        let (b, w1, out1) ← r1
        if b then k w1 out1 else ok (false, w1, out1)) := by
  obtain ⟨w1, out1, hr1, hl1, hn1, he1⟩ := h1
  obtain ⟨w2, out2, hr2, hl2, hn2, he2⟩ := h2 w1 out1 he1 hl1 hn1
  refine ⟨w2, out2, ?_, by rw [hl2, hl1], by rw [hn2, hn1], by rw [← List.append_assoc]; exact he2⟩
  rw [hr1, bind_ok₃]
  simp only [↓reduceIte]
  exact hr2

/-- `put`: one option, its instances after the options written. -/
theorem put_spec {fx : dhcp.Fixed} {sn fl : Slice U8} {w : dhcp.Writer} {out : Slice U8}
    {E : Dhcp.Bytes} (he : Emitted fx sn fl w out E) (code : U8) (value : Slice U8)
    (h0 : code ≠ 0#u8) (h52 : code ≠ 52#u8) (h255 : code ≠ 255#u8)
    (hroom : 240 + E.length + minTlvCost value.val.length < w.limit.val) :
    Wrote fx sn fl w out E (chunksBytes (ofW code) (wire value)) (put w code value out) := by
  obtain ⟨w', out', hopt, hlim, hl, he'⟩ :=
    emitted_option fx sn fl w out E he code value h0 h52 h255 (by rw [he.pos]; omega)
  refine ⟨w', out', ?_, hlim, hl, he'⟩
  unfold put
  rw [hopt, bind_ok₃]

/-- A wire octet of a cast: the low eight bits. -/
theorem ofW_cast {ty : UScalarTy} (x : UScalar ty) (n : Nat) (h : x.val = n) :
    ofW (UScalar.cast .U8 x) = UInt8.ofNat n := by
  apply UInt8.toNat.inj
  rw [ofW_toNat, UScalar.cast_val_eq, UInt8.toNat_ofNat', h]
  simp [UScalarTy.numBits]

/-- `u32_bytes`: the four big-endian octets (RFC 2132 section 2). -/
theorem u32_bytes_spec (v : U32) :
    ∃ a, u32_bytes v = ok a ∧ a.val.map ofW = DhcpEngineSend.be32Bytes v := by
  unfold u32_bytes
  obtain ⟨r24, hr24, hr24v⟩ := Library.ok_of_spec
    (U32.ShiftRight_IScalar_spec (x := v) (y := 24#i32) (by decide) (by decide))
  obtain ⟨r16, hr16, hr16v⟩ := Library.ok_of_spec
    (U32.ShiftRight_IScalar_spec (x := v) (y := 16#i32) (by decide) (by decide))
  obtain ⟨r8, hr8, hr8v⟩ := Library.ok_of_spec
    (U32.ShiftRight_IScalar_spec (x := v) (y := 8#i32) (by decide) (by decide))
  rw [hr24, bind_ok, lift, bind_ok, hr16, bind_ok, lift, bind_ok, hr8, bind_ok, lift, bind_ok,
    lift, bind_ok]
  have h24 : r24.val = v.val / 16777216 := by
    have h1 : r24.val = v.val >>> 24 := hr24v.1; rw [h1, Nat.shiftRight_eq_div_pow]
  have h16 : r16.val = v.val / 65536 := by
    have h1 : r16.val = v.val >>> 16 := hr16v.1; rw [h1, Nat.shiftRight_eq_div_pow]
  have h8 : r8.val = v.val / 256 := by
    have h1 : r8.val = v.val >>> 8 := hr8v.1; rw [h1, Nat.shiftRight_eq_div_pow]
  refine ⟨_, rfl, ?_⟩
  change List.map ofW [UScalar.cast .U8 r24, UScalar.cast .U8 r16, UScalar.cast .U8 r8,
    UScalar.cast .U8 v] = _
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
    ofW_cast r24 _ h24, ofW_cast r16 _ h16, ofW_cast r8 _ h8, ofW_cast v v.val rfl]
  rfl

/-- `u16_bytes`: the two big-endian octets (RFC 2132 section 2). -/
theorem u16_bytes_spec (v : U16) :
    ∃ a, u16_bytes v = ok a ∧ a.val.map ofW = DhcpEngineSend.be16Bytes v := by
  unfold u16_bytes
  obtain ⟨r8, hr8, hr8v⟩ := Library.ok_of_spec
    (U16.ShiftRight_IScalar_spec (x := v) (y := 8#i32) (by decide) (by decide))
  rw [hr8, bind_ok, lift, bind_ok, lift, bind_ok]
  have h8 : r8.val = v.val / 256 := by
    have h1 : r8.val = v.val >>> 8 := hr8v.1; rw [h1, Nat.shiftRight_eq_div_pow]
  refine ⟨_, rfl, ?_⟩
  change List.map ofW [UScalar.cast .U8 r8, UScalar.cast .U8 v] = _
  rw [List.map_cons, List.map_cons, List.map_nil, ofW_cast r8 _ h8, ofW_cast v v.val rfl]
  rfl

/-- An array as a slice, read in place. -/
theorem to_slice_wire {N : Usize} (a : Std.Array U8 N) :
    wire (Std.Array.to_slice a) = a.val.map ofW := by
  simp [wire, Std.Array.to_slice]

theorem to_slice_length {N : Usize} (a : Std.Array U8 N) :
    (Std.Array.to_slice a).val.length = N.val := by
  simp [Std.Array.to_slice, a.property]

/-- `write_address`: option `code` with the address, when there is one. -/
theorem write_address_spec {fx : dhcp.Fixed} {sn fl : Slice U8} {w : dhcp.Writer}
    {out : Slice U8} {E : Dhcp.Bytes} (he : Emitted fx sn fl w out E) (code : U8)
    (h0 : code ≠ 0#u8) (h52 : code ≠ 52#u8) (h255 : code ≠ 255#u8) (a : Option U32)
    (hroom : 240 + E.length + (optBytes (ofW code) (a.map DhcpEngineSend.be32Bytes)).length <
      w.limit.val) :
    Wrote fx sn fl w out E (optBytes (ofW code) (a.map DhcpEngineSend.be32Bytes))
      (write_address w code a out) := by
  unfold write_address
  cases a with
  | none => exact wrote_nil he
  | some x =>
    obtain ⟨arr, harr, harrv⟩ := u32_bytes_spec x
    simp only [harr, bind_ok, lift]
    have hlen : (Std.Array.to_slice arr).val.length = 4 := to_slice_length arr
    have hw : wire (Std.Array.to_slice arr) = DhcpEngineSend.be32Bytes x := by
      rw [to_slice_wire, harrv]
    have h := put_spec he code (Std.Array.to_slice arr) h0 h52 h255 (by
      rw [hlen]; simp only [Option.map_some, optBytes_length] at hroom
      simp [DhcpEngineSend.be32Bytes] at hroom; exact hroom)
    rw [hw] at h
    exact h

/-- `write_lease`: the lease time option (51), when there is one. -/
theorem write_lease_spec {fx : dhcp.Fixed} {sn fl : Slice U8} {w : dhcp.Writer}
    {out : Slice U8} {E : Dhcp.Bytes} (he : Emitted fx sn fl w out E)
    (lease : Option fictionet_engine_dhcp.Duration)
    (hroom : 240 + E.length + (optBytes 51 (lease.map (fun d =>
      DhcpEngineSend.be32Bytes (DhcpEngineSend.durationToWord d)))).length < w.limit.val) :
    Wrote fx sn fl w out E (optBytes 51 (lease.map (fun d =>
      DhcpEngineSend.be32Bytes (DhcpEngineSend.durationToWord d)))) (write_lease w lease out) := by
  unfold write_lease
  cases lease with
  | none => exact wrote_nil he
  | some d =>
    have key : ∀ word, word = DhcpEngineSend.durationToWord d →
        Wrote fx sn fl w out E (optBytes 51 (some (DhcpEngineSend.be32Bytes
          (DhcpEngineSend.durationToWord d))))
          (do
            let a ← u32_bytes word
            let s ← lift (Std.Array.to_slice a)
            put w 51#u8 s out) := by
      intro word hword
      subst hword
      obtain ⟨arr, harr, harrv⟩ := u32_bytes_spec (DhcpEngineSend.durationToWord d)
      simp only [harr, bind_ok, lift]
      have hlen : (Std.Array.to_slice arr).val.length = 4 := to_slice_length arr
      have hw : wire (Std.Array.to_slice arr) =
          DhcpEngineSend.be32Bytes (DhcpEngineSend.durationToWord d) := by
        rw [to_slice_wire, harrv]
      have h := put_spec he 51#u8 (Std.Array.to_slice arr) (by decide) (by decide) (by decide) (by
        rw [hlen]; simp only [Option.map_some, optBytes_length] at hroom
        simp [DhcpEngineSend.be32Bytes] at hroom; exact hroom)
      rw [hw] at h
      exact h
    dsimp only
    split <;> (rw [bind_ok]; exact key _ rfl)

end DhcpClientEncode
