import DhcpWriterEmit
import DhcpEngine.Effect.Client.Base
import DhcpEngine.Effect.Send.Message

/-! # The options of a client send, one function at a time

`crates/engines/dhcp/src/lib.rs` writes a client `Send` through
`crates/protocols/dhcp`'s `Writer`: `put` appends one option, and `write_address`,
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
  ⟨w, out, rfl, ⟨rfl, rfl, by rw [List.append_nil]; exact he⟩⟩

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
  obtain ⟨w1, out1, hr1, ⟨hl1, hn1, he1⟩⟩ := h1
  obtain ⟨w2, out2, hr2, ⟨hl2, hn2, he2⟩⟩ := h2 w1 out1 he1 hl1 hn1
  refine ⟨w2, out2, ?_, ⟨by rw [hl2, hl1], by rw [hn2, hn1], by rw [← List.append_assoc]; exact he2⟩⟩
  rw [hr1, bind_ok₃]
  simp only [↓reduceIte]
  exact hr2

/-- `put`: one option, its instances after the options written. -/
theorem put_spec {fx : dhcp.Fixed} {sn fl : Slice U8} {w : dhcp.Writer} {out : Slice U8}
    {E : Dhcp.Bytes} (he : Emitted fx sn fl w out E) (code : U8) (value : Slice U8)
    (h0 : code ≠ 0#u8) (h52 : code ≠ 52#u8) (h255 : code ≠ 255#u8)
    (hroom : 240 + E.length + minTlvCost value.val.length < w.limit.val) :
    Wrote fx sn fl w out E (chunksBytes (ofW code) (wire value)) (put w code value out) := by
  obtain ⟨w', out', hopt, ⟨hlim, hl, he'⟩⟩ :=
    emitted_option fx sn fl w out E he code value h0 h52 h255 (by rw [he.pos]; omega)
  refine ⟨w', out', ?_, ⟨hlim, hl, he'⟩⟩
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


/-! # The request list of a DHCPINFORM before any DHCPDISCOVER

`write_filtered_prl` writes the parameter request list without the lease
time codes 51, 58 and 59 (RFC 2131 section 4.4.3). It gathers the codes it
keeps in a 255-octet buffer and writes an instance of option 55 each time
the buffer fills, then one for the codes left (RFC 3396 section 5).
`write_filtered_prl_spec`: the octets it writes are the instances of the
kept codes, `chunksBytes` of option 55, the same octets one option of the
whole list would take. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpRead DhcpDecode DhcpEncode DhcpWriter

namespace DhcpClientEncode

/-- The instances of option 55 holding the codes `l`, 255 to an instance. -/
def fbytes (l : List U8) : Dhcp.Bytes :=
  (splitChunks (l.map ofW)).flatMap (fun c => tlvBytes 55 c)

theorem fbytes_nil : fbytes [] = [] := by
  simp [fbytes, splitChunks]

/-- A full instance of 255 octets comes first. -/
theorem splitChunks_full (a b : Dhcp.Bytes) (ha : a.length = 255) :
    splitChunks (a ++ b) = a :: splitChunks b := by
  cases a with
  | nil => simp at ha
  | cons x xs =>
    have h1 : (x :: (xs ++ b)).take 255 = x :: xs := by
      rw [← List.cons_append]; exact List.take_left' ha
    have h2 : (x :: (xs ++ b)).drop 255 = b := by
      rw [← List.cons_append]; exact List.drop_left' ha
    rw [List.cons_append, splitChunks]
    simp only [h1, h2]

/-- A full instance, then the rest. -/
theorem fbytes_full (a b : List U8) (ha : a.length = 255) :
    fbytes (a ++ b) = tlvBytes 55 (a.map ofW) ++ fbytes b := by
  unfold fbytes
  rw [List.map_append, splitChunks_full _ _ (by simp [ha]), List.flatMap_cons]

/-- The last instance, of at most 255 codes. -/
theorem fbytes_short (a : List U8) (h0 : a ≠ []) (h255 : a.length ≤ 255) :
    fbytes a = chunksBytes 55 (a.map ofW) := by
  unfold fbytes chunksBytes
  rw [chunksInsts_short _ _ (by simp; omega), splitChunks_short _ (by simp [h0]) (by simp; omega)]
  simp

/-- The kept codes from `i` on: the next code, if kept, then the rest. -/
theorem filter_drop_succ (l : List U8) (i : Nat) (hi : i < l.length) :
    (l.drop i).filter DhcpEngineSend.keptBeforeDiscover =
      (if DhcpEngineSend.keptBeforeDiscover l[i] then [l[i]] else []) ++
        (l.drop (i + 1)).filter DhcpEngineSend.keptBeforeDiscover := by
  rw [List.drop_eq_getElem_cons hi, List.filter_cons]
  split <;> simp

/-- Setting the octet after the first `n` extends them by it. -/
theorem take_set_end (l : List U8) (n : Nat) (c : U8) (h : n < l.length) :
    (l.set n c).take (n + 1) = l.take n ++ [c] := by
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp only [List.getElem_take]
    by_cases hj : j < n
    · rw [List.getElem_append_left (by simp; omega), List.getElem_take,
        List.getElem_set_ne (by omega)]
    · have hjn : j = n := by simp at h1; omega
      subst hjn
      rw [List.getElem_append_right (by simp)]
      simp [Nat.min_eq_left (Nat.le_of_lt h)]

/-- A call after options already written, read from the start. -/
theorem wrote_trans {fx : dhcp.Fixed} {sn fl : Slice U8} {w w1 : dhcp.Writer}
    {out out1 : Slice U8} {E B1 B2 : Dhcp.Bytes} {r : Result (Bool × dhcp.Writer × Slice U8)}
    (hl : w1.limit = w.limit) (hn : out1.val.length = out.val.length)
    (h : Wrote fx sn fl w1 out1 (E ++ B1) B2 r) : Wrote fx sn fl w out E (B1 ++ B2) r := by
  obtain ⟨w2, out2, hr, ⟨hl2, hn2, he2⟩⟩ := h
  exact ⟨w2, out2, hr, ⟨by rw [hl2, hl], by rw [hn2, hn], by rw [← List.append_assoc]; exact he2⟩⟩

/-- The length of the instances: two octets more per instance. -/
theorem fbytes_length_ge (a b : List U8) (ha : a.length = 255) :
    257 ≤ (fbytes (a ++ b)).length := by
  rw [fbytes_full a b ha, List.length_append, tlvBytes_length]
  simp [ha]

/-- The loop of `write_filtered_prl`: with the codes `pend` (fewer than
255) gathered in `chunk` and not yet written, it writes the instances of
`pend` followed by the codes kept from `i` on. -/
theorem filtered_loop_spec (prl : Slice U8) {fx : dhcp.Fixed} {sn fl : Slice U8} :
    ∀ k (w : dhcp.Writer) (out : Slice U8) (E : Dhcp.Bytes) (chunk : Std.Array U8 255#usize)
      (n i : Usize) (pend : List U8),
      prl.val.length - i.val = k → i.val ≤ prl.val.length →
      Emitted fx sn fl w out E →
      n.val = pend.length → pend.length < 255 → chunk.val.take n.val = pend →
      240 + E.length + (fbytes (pend ++ (prl.val.drop i.val).filter
        DhcpEngineSend.keptBeforeDiscover)).length < w.limit.val →
      Wrote fx sn fl w out E (fbytes (pend ++ (prl.val.drop i.val).filter
        DhcpEngineSend.keptBeforeDiscover)) (write_filtered_prl_loop w prl out chunk n i) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro w out E chunk n i pend hk hi he hn hlt hchunk hroom
    have hclen : chunk.val.length = 255 := by simp [chunk.property]
    have h55 : ofW 55#u8 = 55 := rfl
    rw [write_filtered_prl_loop]
    by_cases hlt_i : i.val < prl.val.length
    · have hlt_u : i < Slice.len prl := hlt_i
      simp only [hlt_u, ↓reduceIte]
      rw [DhcpEncode.slice_idx prl i hlt_i, bind_ok]
      obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have hi2v' : i2.val = i.val + 1 := by simpa using hi2v
      have hrest := filter_drop_succ prl.val i.val hlt_i
      obtain ⟨c, hc⟩ : ∃ c, prl.val[i.val]'hlt_i = c := ⟨_, rfl⟩
      simp only [hc] at hrest ⊢
      set rest := (prl.val.drop (i.val + 1)).filter DhcpEngineSend.keptBeforeDiscover with hrest_def
      have hk2 : prl.val.length - i2.val < k := by omega
      by_cases hkeep : DhcpEngineSend.keptBeforeDiscover c = true
      · have hkeep' : (((c != 51#u8) && (c != 58#u8)) && (c != 59#u8)) = true := hkeep
        simp only [hkeep', ↓reduceIte]
        simp only [hkeep, ↓reduceIte] at hrest
        rw [hrest] at hroom ⊢
        obtain ⟨x, back, hmut, ⟨-, hback⟩⟩ := DhcpEncode.array_index_mut_ok chunk n (by
          change n.val < 255; omega)
        rw [hmut, bind_ok₂]
        obtain ⟨n1, hn1, hn1v⟩ := Library.ok_of_spec
          (Usize.add_spec (x := n) (y := 1#usize) (by scalar_tac))
        have hn1v' : n1.val = n.val + 1 := by simpa using hn1v
        rw [hn1, bind_ok]
        have hset : (back c).val.take n1.val = pend ++ [c] := by
          rw [hback, hn1v', take_set_end _ _ _ (by omega), hchunk]
        have hassoc : pend ++ ([c] ++ rest) = (pend ++ [c]) ++ rest := by simp
        rw [hassoc] at hroom ⊢
        by_cases hfull : n1 = 255#usize
        · have h255 : n1.val = 255 := by rw [hfull]; rfl
          simp only [hfull, ↓reduceIte, lift, bind_ok]
          have hall : (back c).val = pend ++ [c] := by
            rw [← hset, h255, List.take_of_length_le (by simp [(back c).property])]
          have hplen : (pend ++ [c]).length = 255 := by simp; omega
          have hs_wire : wire (Std.Array.to_slice (back c)) = (pend ++ [c]).map ofW := by
            rw [to_slice_wire, hall]
          have hs_len : (Std.Array.to_slice (back c)).val.length = 255 := to_slice_length _
          have hge := fbytes_length_ge (pend ++ [c]) rest hplen
          obtain ⟨w1, out1, hput, ⟨hl1, hn1', he1⟩⟩ :=
            put_spec he 55#u8 (Std.Array.to_slice (back c)) (by decide) (by decide) (by decide)
              (by rw [hs_len]; change 240 + E.length + 257 < w.limit.val; omega)
          rw [hput, bind_ok₃]
          simp only [↓reduceIte]
          rw [hi2, bind_ok]
          have hb1 : chunksBytes (ofW 55#u8) (wire (Std.Array.to_slice (back c))) =
              tlvBytes 55 ((pend ++ [c]).map ofW) := by
            rw [hs_wire, h55, ← fbytes_short _ (by simp) (by omega)]
            have := fbytes_full (pend ++ [c]) [] hplen
            rw [List.append_nil, fbytes_nil, List.append_nil] at this
            exact this
          rw [hb1] at he1
          rw [fbytes_full _ _ hplen]
          apply wrote_trans hl1 hn1'
          have hrec := ih (prl.val.length - i2.val) hk2 w1 out1 (E ++ tlvBytes 55 ((pend ++ [c]).map ofW))
            (back c) 0#usize i2 [] rfl (by omega) he1 rfl (by simp) (by simp)
            (by
              rw [List.nil_append, hi2v']
              rw [fbytes_full _ _ hplen, List.length_append] at hroom
              rw [hrest_def] at hroom
              rw [hl1, List.length_append]; omega)
          rw [List.nil_append, hi2v'] at hrec
          exact hrec
        · simp only [hfull, ↓reduceIte]
          rw [hi2, bind_ok]
          have hn255 : n1.val ≠ 255 := fun h => hfull (UScalar.eq_of_val_eq (by rw [h]; rfl))
          have hrec := ih (prl.val.length - i2.val) hk2 w out E (back c) n1 i2 (pend ++ [c]) rfl
            (by omega) he (by simp; omega) (by simp; omega) hset
            (by rw [hi2v']; exact hroom)
          rw [hi2v'] at hrec
          exact hrec
      · have hkf : DhcpEngineSend.keptBeforeDiscover c = false := by simpa using hkeep
        have hkeep' : (((c != 51#u8) && (c != 58#u8)) && (c != 59#u8)) = false := hkf
        simp only [hkeep', Bool.false_eq_true, ↓reduceIte]
        simp only [hkf, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hrest
        rw [hrest] at hroom ⊢
        rw [hi2, bind_ok]
        have hrec := ih (prl.val.length - i2.val) hk2 w out E chunk n i2 pend rfl (by omega) he hn
          hlt hchunk (by rw [hi2v']; exact hroom)
        rw [hi2v'] at hrec
        exact hrec
    · have hnot : ¬ (i < Slice.len prl) := hlt_i
      simp only [hnot, ↓reduceIte]
      have hdrop : prl.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      rw [hdrop, List.filter_nil, List.append_nil] at hroom ⊢
      by_cases hpos : n > 0#usize
      · have hpos' : 0 < n.val := hpos
        simp only [hpos, ↓reduceIte, Std.Array.index_SliceIndexRangeToUsizeSlice]
        obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec
          (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
            { «end» := n } (Std.Array.to_slice chunk)
            (by change n.val ≤ (Std.Array.to_slice chunk).val.length; rw [to_slice_length]; simp; omega))
        rw [hs, bind_ok]
        have hsval : s.val = pend := by
          rw [hsv.1, ← hchunk]; simp [List.slice, Std.Array.to_slice]
        have hne : pend ≠ [] := by intro h; rw [h] at hn; simp at hn; omega
        rw [fbytes_short pend hne (by omega)] at hroom ⊢
        have h := put_spec he 55#u8 s (by decide) (by decide) (by decide) (by
          rw [chunksBytes_length, List.length_map] at hroom; rw [hsval]; exact hroom)
        rw [h55, show wire s = pend.map ofW by rw [wire, hsval]] at h
        exact h
      · have hn0 : n.val = 0 := by
          have : ¬ (0 < n.val) := hpos; omega
        simp only [hpos, ↓reduceIte]
        have hp : pend = [] := by rw [hn0] at hn; exact List.eq_nil_of_length_eq_zero hn.symm
        rw [hp, fbytes_nil]
        exact wrote_nil he

/-- `write_filtered_prl`: the instances of the codes it keeps. -/
theorem write_filtered_prl_spec {fx : dhcp.Fixed} {sn fl : Slice U8} {w : dhcp.Writer}
    {out : Slice U8} {E : Dhcp.Bytes} (he : Emitted fx sn fl w out E) (prl : Slice U8)
    (hroom : 240 + E.length +
      (fbytes (prl.val.filter DhcpEngineSend.keptBeforeDiscover)).length < w.limit.val) :
    Wrote fx sn fl w out E (fbytes (prl.val.filter DhcpEngineSend.keptBeforeDiscover))
      (write_filtered_prl w prl out) := by
  unfold write_filtered_prl
  have h := filtered_loop_spec prl prl.val.length w out E (Std.Array.repeat 255#usize 0#u8)
    0#usize 0#usize [] (by simp) (by simp) he rfl (by simp) (by simp)
    (by simpa using hroom)
  simpa using h

end DhcpClientEncode
