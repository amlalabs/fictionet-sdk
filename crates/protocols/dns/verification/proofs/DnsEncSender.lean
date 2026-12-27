import FictionetProtoDns
import Library
import Dns.Facts.ProtoSpec
import DnsFraming

/-! # The encoder's sender checks, one function at a time

What each check `Message::emitter` makes for the sender rules
(`Dns.SenderRules`) accepts, stated over the translated functions'
arguments: `section_count`, `check_opcode`, `check_type`,
`check_option_code`, `check_options`, `sig0`, `check_rcode` and
`sender_record` (crates/protocols/dns/src/dns/message.rs). The assembly into
`Dns.SenderRules` of a whole message is in the encoder's top theorem. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncSender


local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)

-- `sender_record_spec` compares `sec` with `.Additional` in a `decide`.
deriving instance DecidableEq for dns_message.Section

/-! ## Bits

A one-bit mask is a division. The opcode field (bits 11 to 14) is read off
with a shift and a low-bits mask. -/

/-- Bit `k` of `x` is clear. -/
theorem and_pow_two_eq_zero_iff (x k : Nat) : x &&& 2 ^ k = 0 ↔ x / 2 ^ k % 2 = 0 := by
  constructor
  · intro h
    have hb := congrArg (fun y => Nat.testBit y k) h
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Nat.zero_testBit, Bool.and_true] at hb
    rw [Nat.testBit_eq_decide_div_mod_eq] at hb
    simp only [Bool.eq_false_iff, ne_eq, decide_eq_true_eq] at hb
    omega
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow]
    by_cases hik : k = i
    · subst hik
      simp only [decide_true, Bool.and_true]
      rw [Nat.testBit_eq_decide_div_mod_eq]
      simp only [Bool.eq_false_iff, ne_eq, decide_eq_true_eq]
      omega
    · simp [hik]

/-- RFC 9619 4: the OPCODE field (bits 11 to 14) of a 16-bit value is zero. -/
theorem and_opcode (x : Nat) : x &&& 30720 = 0 ↔ x / 2048 % 16 = 0 := by
  have hlow : (x &&& 30720) &&& 2047 = 0 := by
    rw [Nat.and_assoc, show (30720 : Nat) &&& 2047 = 0 by decide, Nat.and_zero]
  have hmod : (x &&& 30720) % 2048 = 0 := by
    have h := Nat.and_two_pow_sub_one_eq_mod (x &&& 30720) 11
    have e2 : (2:Nat)^11 - 1 = 2047 := by decide
    have e3 : (2:Nat)^11 = 2048 := by decide
    rw [e2, e3] at h
    rw [← h, hlow]
  have e1 : ∀ m : Nat, m / 2048 = m >>> 11 := fun m => by
    rw [Nat.shiftRight_eq_div_pow]
  have e4 : (30720 : Nat) >>> 11 = 2 ^ 4 - 1 := by decide
  have hshift : (x &&& 30720) / 2048 = x / 2048 % 16 := by
    rw [e1 (x &&& 30720), e1 x, Nat.shiftRight_and_distrib, e4, Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · intro h
    have h0 : (x &&& 30720) / 2048 = 0 := by rw [h]
    omega
  · intro h
    omega

theorem u16_opcode_eq_zero (flags : U16) :
    (flags &&& 30720#u16) = 0#u16 ↔ flags.val / 2 ^ 11 % 16 = 0 := by
  rw [UScalar.eq_equiv, UScalar.val_and]
  exact and_opcode flags.val

theorem u16_qr_eq_zero (flags : U16) :
    (flags &&& 32768#u16) = 0#u16 ↔ flags.val / 2 ^ 15 % 2 = 0 := by
  rw [UScalar.eq_equiv, UScalar.val_and]
  show flags.val &&& 2 ^ 15 = 0 ↔ _
  exact and_pow_two_eq_zero_iff _ _

theorem u16_low4 (flags : U16) : (flags &&& 15#u16).val = flags.val % 16 := by
  rw [UScalar.val_and]
  show flags.val &&& 2 ^ 4 - 1 = _
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem u32_ttl_low15 (ttl : U32) : (ttl &&& 32767#u32).val = ttl.val % 2 ^ 15 := by
  rw [UScalar.val_and]
  show ttl.val &&& 2 ^ 15 - 1 = _
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem u32_ttl_top_eq_zero (ttl : U32) :
    (ttl &&& 2147483648#u32) = 0#u32 ↔ ttl.val < 2 ^ 31 := by
  rw [UScalar.eq_equiv, UScalar.val_and]
  show ttl.val &&& 2 ^ 31 = 0 ↔ _
  rw [and_pow_two_eq_zero_iff]
  have hb : ttl.val < 2 ^ 32 := ttl.hBounds
  have e1 : (2:Nat) ^ 31 = 2147483648 := by decide
  have e2 : (2:Nat) ^ 32 = 4294967296 := by decide
  rw [e2] at hb
  rw [e1]
  omega

/-! ## Scalar steps

The `Result`-valued operations of the translation, with their values. -/

theorem usize_mul_ok (x y : Usize) (h : x.val * y.val ≤ Usize.max) :
    ∃ z : Usize, x * y = ok z ∧ z.val = x.val * y.val := by
  obtain ⟨z, hz, hv⟩ := Library.ok_of_spec (Usize.mul_bv_spec h)
  exact ⟨z, hz, hv.1⟩

theorem usize_add_ok (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    ∃ z : Usize, x + y = ok z ∧ z.val = x.val + y.val := by
  obtain ⟨z, hz, hv⟩ := Library.ok_of_spec (Usize.add_bv_spec h)
  exact ⟨z, hz, hv.1⟩

theorem u32_mul_ok (x y : U32) (h : x.val * y.val ≤ U32.max) :
    ∃ z : U32, x * y = ok z ∧ z.val = x.val * y.val := by
  obtain ⟨z, hz, hv⟩ := Library.ok_of_spec (U32.mul_bv_spec h)
  exact ⟨z, hz, hv.1⟩

theorem u32_add_ok (x y : U32) (h : x.val + y.val ≤ U32.max) :
    ∃ z : U32, x + y = ok z ∧ z.val = x.val + y.val := by
  obtain ⟨z, hz, hv⟩ := Library.ok_of_spec (U32.add_bv_spec h)
  exact ⟨z, hz, hv.1⟩

theorem u32_shr24 (x : U32) :
    ∃ z : U32, x >>> 24#i32 = ok z ∧ z.val = x.val / 2 ^ 24 := by
  obtain ⟨z, hz, hv⟩ := Library.ok_of_spec (U32.ShiftRight_IScalar_spec x 24#i32
    (by decide) (by decide))
  exact ⟨z, hz, by rw [hv.1, Nat.shiftRight_eq_div_pow]; rfl⟩

theorem sat_val (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    (core.num.Usize.saturating_add a b).val = a.val + b.val := by
  rw [Library.usize_sat_add_val, min_eq_right h]

/-! ## The spec's side: octets and the slice reads -/

theorem octet_wire (msg : List U8) (q : Nat) (h : q < msg.length) :
    Dns.octet wire(msg) q = (msg[q]!).val := by
  simp only [Dns.octet, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem h, Option.map_some, Option.getD_some,
    List.getElem!_eq_getElem?_getD]
  rfl

theorem be16_wire (l : List U8) (k : Nat) (h : k + 2 ≤ l.length) :
    Dns.be16 wire(l) k = (l[k]!).val * 256 + (l[k + 1]!).val :=
  DnsFraming.be16_at l k h

/-- The slice read at position `i`, given as its value `k`. -/
theorem get_at (s : Slice U8) (i : Usize) (k : Nat) (hi : i.val = k) (hk : k < s.val.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) s i =
      ok (some (s.val[k]!)) := by
  subst hi
  rw [getElem!_pos s.val i.val hk]
  simp [core.slice.Slice.get, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hk]

/-! ## The option code -/

theorem option_code_eq (high low : U8) :
    dns_message.check_option_code high low = ok (if high.val = 255 ∧ low.val = 255 then
      .Err (.Sender .OptionCode) else .Ok ()) := by
  unfold dns_message.check_option_code
  by_cases hH : high.val = 255
  · have hH' : high = 255#u8 := (UScalar.eq_equiv _ _).2 (by simpa using hH)
    by_cases hL : low.val = 255
    · have hL' : low = 255#u8 := (UScalar.eq_equiv _ _).2 (by simpa using hL)
      simp [hH', hL']
    · have hL' : ¬ low = 255#u8 := fun h => hL (by
        have := (UScalar.eq_equiv _ _).1 h; simpa using this)
      simp [hH', hL', hL]
  · have hH' : ¬ high = 255#u8 := fun h => hH (by
      have := (UScalar.eq_equiv _ _).1 h; simpa using this)
    simp [hH', hH]

theorem section_count_key (n : Usize) : dns_message.section_count n = ok (if n.val < 2 ^ 16 then
      core.result.Result.Ok (UScalar.cast .U16 n)
      else core.result.Result.Err dns_message.Error.Length) := by
  have hM : (UScalar.cast .Usize core.num.U16.MAX).val = 65535 := by
    rw [U16.cast_Usize_val_eq]; rfl
  have hgt : (UScalar.cast .Usize core.num.U16.MAX < n) ↔ 2 ^ 16 ≤ n.val := by
    rw [UScalar.lt_equiv, hM]; omega
  unfold dns_message.section_count
  simp only [lift, bind_ok]
  by_cases h : n.val < 2 ^ 16
  · have hn : ¬ (UScalar.cast .Usize core.num.U16.MAX < n) := fun h' => by
      have := hgt.1 h'; omega
    rw [ite_eq_right hn, ite_eq_left h]
  · have hn : UScalar.cast .Usize core.num.U16.MAX < n := hgt.2 (by omega)
    rw [ite_eq_left hn, ite_eq_right h]

/-- The count of one section fits in 16 bits (RFC 1035 4.1.1). -/
theorem section_count_spec (n : Usize) :
    ∃ r, dns_message.section_count n = ok r ∧
      (n.val < 2 ^ 16 → ∃ c : U16, r = .Ok c ∧ c.val = n.val) ∧
      (2 ^ 16 ≤ n.val → r = .Err .Length) := by
  refine ⟨_, section_count_key n, fun h => ⟨UScalar.cast .U16 n, by rw [ite_eq_left h], ?_⟩,
    fun h => by rw [ite_eq_right (show ¬ n.val < 2 ^ 16 by omega)]⟩
  exact UScalar.cast_val_mod_pow_of_inBounds_eq .U16 n h

theorem check_opcode_key (flags : U16) (q : Usize) :
    dns_message.check_opcode flags q = ok (if q.val ≤ 1 then .Ok ()
      else if (flags &&& 30720#u16) = 0#u16 then .Err (.Sender .Questions) else .Ok ()) := by
  have hq : q ≤ 1#usize ↔ q.val ≤ 1 := UScalar.le_equiv _ _
  unfold dns_message.check_opcode
  simp only [lift, bind_ok]
  by_cases h1 : q.val ≤ 1
  · rw [ite_eq_left (hq.2 h1), ite_eq_left h1]
  · rw [ite_eq_right (fun h => h1 (hq.1 h)), ite_eq_right h1]
    split_ifs <;> rfl

/-- RFC 9619 4: OPCODE (flag bits 11 to 14) 0 allows one question. -/
theorem check_opcode_spec (flags : U16) (q : Usize) :
    ∃ r, dns_message.check_opcode flags q = ok r ∧
      (r = .Ok () ↔ (flags.val / 2 ^ 11 % 16 = 0 → q.val ≤ 1)) := by
  refine ⟨_, check_opcode_key flags q, ?_⟩
  by_cases h1 : q.val ≤ 1
  · rw [ite_eq_left h1]
    exact ⟨fun _ _ => h1, fun _ => rfl⟩
  · rw [ite_eq_right h1]
    by_cases h2 : (flags &&& 30720#u16) = 0#u16
    · rw [ite_eq_left h2]
      exact ⟨(fun h => by cases h), fun h => absurd (h ((u16_opcode_eq_zero flags).1 h2)) h1⟩
    · rw [ite_eq_right h2]
      exact ⟨fun _ hf => absurd ((u16_opcode_eq_zero flags).2 hf) h2, fun _ => rfl⟩

theorem check_type_key (kind : U16) :
    dns_message.check_type kind = ok (if kind.val < 251 then .Ok ()
      else if kind.val ≤ 255 then .Err (.Sender .QueryOnlyType) else .Ok ()) := by
  have hl : kind < 251#u16 ↔ kind.val < 251 := UScalar.lt_equiv _ _
  have hle : kind ≤ 255#u16 ↔ kind.val ≤ 255 := UScalar.le_equiv _ _
  unfold dns_message.check_type
  by_cases h1 : kind.val < 251
  · rw [ite_eq_left (hl.2 h1), ite_eq_left h1]
  · rw [ite_eq_right (fun h => h1 (hl.1 h)), ite_eq_right h1]
    by_cases h2 : kind.val ≤ 255
    · rw [ite_eq_left (hle.2 h2), ite_eq_left h2]
    · rw [ite_eq_right (fun h => h2 (hle.1 h)), ite_eq_right h2]

/-- RFC 1035 3.2.3: the query-only TYPEs. -/
theorem check_type_spec (kind : U16) :
    ∃ r, dns_message.check_type kind = ok r ∧
      (r = .Ok () ↔ Dns.RRType.isQueryOnly kind.val = false) := by
  refine ⟨_, check_type_key kind, ?_⟩
  simp only [Dns.RRType.isQueryOnly, Bool.and_eq_false_iff, 
    decide_eq_false_iff_not, not_le]
  split_ifs <;> simp <;> omega

/-- SIG(0) (RFC 2931 3.1): TYPE 24 with type covered 0, the first two
octets of RDATA, which lie in `bytes`. -/
theorem sig0_spec (record : dns_message.Record) (bytes : Slice U8)
    (h2 : record.data.start.val + 2 ≤ bytes.length) :
    dns_message.sig0 record bytes =
      ok (decide (record.kind.val = 24 ∧ Dns.octet wire(bytes.val) record.data.start.val = 0 ∧
        Dns.octet wire(bytes.val) (record.data.start.val + 1) = 0)) := by
  replace h2 : record.data.start.val + 2 ≤ bytes.val.length := h2
  have hmx := Slice.length_ineq bytes
  have one : (1#usize).val = 1 := rfl
  have hs1 : (core.num.Usize.saturating_add record.data.start 1#usize).val =
      record.data.start.val + 1 := by
    rw [sat_val _ _ (by omega), one]
  rw [octet_wire bytes.val _ (by omega), octet_wire bytes.val _ (by omega)]
  unfold dns_message.sig0
  by_cases hk : record.kind.val = 24
  · have hk' : record.kind = 24#u16 := (UScalar.eq_equiv _ _).2 (by rw [hk]; rfl)
    have hne : (record.kind != 24#u16) = false := by rw [hk']; exact bne_self_eq_false _
    simp only [hne, Bool.false_eq_true, ite_false]
    rw [get_at bytes record.data.start record.data.start.val rfl (by omega)]
    simp only [bind_ok, lift]
    rw [get_at bytes (core.num.Usize.saturating_add record.data.start 1#usize)
      (record.data.start.val + 1) hs1 (by omega)]
    simp only [bind_ok]
    by_cases hh : bytes.val[record.data.start.val]! = 0#u8
    · have hv0 : (bytes.val[record.data.start.val]!).val = 0 := by rw [hh]; rfl
      have hlo : bytes.val[record.data.start.val + 1]! = 0#u8 ↔
          (bytes.val[record.data.start.val + 1]!).val = 0 := by
        rw [UScalar.eq_equiv]; rfl
      have hne3 : (bytes.val[record.data.start.val]! != 0#u8) = false := by
        rw [hh]; exact bne_self_eq_false _
      simp only [hne3, Bool.false_eq_true, ite_false]
      congr 1
      exact decide_eq_decide.mpr ⟨fun h => ⟨hk, hv0, hlo.1 h⟩, fun h => hlo.2 h.2.2⟩
    · have hne2 : (bytes.val[record.data.start.val]! != 0#u8) = true := bne_iff_ne.2 hh
      rw [ite_eq_left hne2]
      congr 1
      exact (decide_eq_false fun h => hh ((UScalar.eq_equiv _ _).2 (h.2.1.trans rfl))).symm
  · have hk' : ¬ record.kind = 24#u16 := fun h => hk (((UScalar.eq_equiv _ _).1 h).trans rfl)
    rw [ite_eq_left (bne_iff_ne.2 hk')]
    congr 1
    exact (decide_eq_false fun h => hk h.1).symm


theorem u8_lt (x : U8) : x.val < 256 := by
  exact x.hBounds

/-- The options loop, by induction on the bytes it has left (`limit - pos`). -/
theorem check_options_loop_spec (bytes : Slice U8) (limit : Usize)
    (hl : limit.val ≤ bytes.val.length) (hmax : bytes.val.length + 65600 ≤ Usize.max) :
    ∀ (n : Nat) (pos : Usize) (os : List Dns.EdnsOption), limit.val - pos.val = n →
      Dns.decodeOptions wire(bytes.val) limit.val pos.val = .ok os →
      dns_message.check_options_loop bytes limit pos =
        ok (if os.all (fun op => op.code.val != 65535) then .Ok () else .Err (.Sender .OptionCode)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro pos os hn hd
  rw [dns_message.check_options_loop]
  by_cases hat : pos.val < limit.val
  · have hlt : pos < limit := (UScalar.lt_equiv _ _).2 hat
    rw [ite_eq_left hlt]
    rw [Dns.decodeOptions, dite_eq_left hat] at hd
    by_cases hfit : pos.val + 4 + Dns.be16 wire(bytes.val) (pos.val + 2) ≤ limit.val
    · rw [ite_eq_left hfit] at hd
      cases hr : Dns.decodeOptions wire(bytes.val) limit.val
          (pos.val + 4 + Dns.be16 wire(bytes.val) (pos.val + 2)) with
      | error e => simp only [hr] at hd; cases hd
      | ok rest =>
        simp only [hr, Except.ok.injEq] at hd
        subst hd
        have hbe := be16_wire bytes.val pos.val (by omega)
        have hbl := be16_wire bytes.val (pos.val + 2) (by omega)
        rw [show pos.val + 2 + 1 = pos.val + 3 by omega] at hbl
        have hg0 : pos.val < bytes.val.length := by omega
        have hg1 : pos.val + 1 < bytes.val.length := by omega
        have hg2 : pos.val + 2 < bytes.val.length := by omega
        have hg3 : pos.val + 3 < bytes.val.length := by omega
        have one : (1#usize).val = 1 := rfl
        have two : (2#usize).val = 2 := rfl
        have three : (3#usize).val = 3 := rfl
        have four : (4#usize).val = 4 := rfl
        have c256 : (256#usize).val = 256 := rfl
        rw [get_at bytes pos pos.val rfl hg0]
        simp only [bind_ok, lift]
        rw [get_at bytes (core.num.Usize.saturating_add pos 1#usize) (pos.val + 1)
          (by rw [sat_val pos 1#usize (by omega), one]) hg1]
        simp only [bind_ok]
        rw [option_code_eq]
        simp only [bind_ok]
        by_cases hHL : (bytes.val[pos.val]!).val = 255 ∧ (bytes.val[pos.val + 1]!).val = 255
        · rw [ite_eq_left hHL]
          simp only [bind_ok, Library.result_branch_err, Library.result_residual_same]
          have hcode : (Dns.bits 16 (Dns.be16 wire(bytes.val) pos.val)).val = 65535 := by
            show Dns.be16 wire(bytes.val) pos.val % 65536 = 65535
            rw [hbe, hHL.1, hHL.2]
          simp [List.all_cons, hcode]
        · rw [ite_eq_right hHL]
          simp only [bind_ok, Library.result_branch_ok]
          rw [get_at bytes (core.num.Usize.saturating_add pos 2#usize) (pos.val + 2)
            (by rw [sat_val pos 2#usize (by omega), two]) hg2]
          simp only [bind_ok]
          rw [get_at bytes (core.num.Usize.saturating_add pos 3#usize) (pos.val + 3)
            (by rw [sat_val pos 3#usize (by omega), three]) hg3]
          simp only [bind_ok]
          have hlh : (core.convert.num.FromUsizeU8.from (bytes.val[pos.val + 2]!)).val =
              (bytes.val[pos.val + 2]!).val := core.convert.num.FromUsizeU8.from_val_eq _
          have hll : (core.convert.num.FromUsizeU8.from (bytes.val[pos.val + 3]!)).val =
              (bytes.val[pos.val + 3]!).val := core.convert.num.FromUsizeU8.from_val_eq _
          have hlh8 := u8_lt (bytes.val[pos.val + 2]!)
          have hll8 := u8_lt (bytes.val[pos.val + 3]!)
          obtain ⟨i5, hi5, hi5v⟩ := usize_mul_ok
            (core.convert.num.FromUsizeU8.from (bytes.val[pos.val + 2]!)) 256#usize (by
              rw [hlh, c256]; omega)
          rw [hi5]
          simp only [bind_ok]
          obtain ⟨len, hlen, hlenv⟩ := usize_add_ok i5
            (core.convert.num.FromUsizeU8.from (bytes.val[pos.val + 3]!)) (by
              rw [hi5v, hlh, hll, c256]; omega)
          rw [hlen]
          simp only [bind_ok]
          have hlen_le : len.val ≤ 65535 := by
            rw [hlenv, hi5v, hlh, hll, c256]; omega
          have h4 : (core.num.Usize.saturating_add pos 4#usize).val = pos.val + 4 :=
            by rw [sat_val pos 4#usize (by omega), four]
          have hat1v : (core.num.Usize.saturating_add (core.num.Usize.saturating_add pos 4#usize)
              len).val = pos.val + 4 + Dns.be16 wire(bytes.val) (pos.val + 2) := by
            rw [sat_val _ len (by rw [h4]; omega), h4, hlenv, hi5v, hlh, hll, c256, hbl]
          have hd1 : Dns.decodeOptions wire(bytes.val) limit.val
              (core.num.Usize.saturating_add (core.num.Usize.saturating_add pos 4#usize)
                len).val = .ok rest := by
            rw [hat1v]; exact hr
          have hlt1 : limit.val - (core.num.Usize.saturating_add
              (core.num.Usize.saturating_add pos 4#usize) len).val < n := by
            rw [hat1v]; omega
          rw [ih _ hlt1 _ rest rfl hd1]
          have hxb : ((Dns.bits 16 (Dns.be16 wire(bytes.val) pos.val)).val != 65535) = true := by
            show (Dns.be16 wire(bytes.val) pos.val % 65536 != 65535) = true
            rw [bne_iff_ne, ne_eq, hbe]
            have hA : (bytes.val[pos.val]!).val < 256 := u8_lt _
            have hB : (bytes.val[pos.val + 1]!).val < 256 := u8_lt _
            intro h
            apply hHL
            omega
          simp only [List.all_cons, hxb, Bool.true_and]
    · rw [ite_eq_right hfit] at hd
      cases hd
  · have hlt : ¬ pos < limit := fun h => hat ((UScalar.lt_equiv _ _).1 h)
    rw [ite_eq_right hlt]
    rw [Dns.decodeOptions, dite_eq_right hat] at hd
    cases hd
    simp

theorem check_options_spec (bytes : Slice U8) (data : fictionet_codec.parse.Span)
    {os : List Dns.EdnsOption}
    (hd : Dns.decodeOptions wire(bytes.val) data.end.val data.start.val = .ok os)
    (hse : data.start.val ≤ data.end.val) (he : data.end.val ≤ bytes.length)
    (hmax : bytes.length + 65600 ≤ Usize.max) :
    dns_message.check_options bytes data =
      ok (if os.all (fun op => op.code.val != 65535) then .Ok () else .Err (.Sender .OptionCode)) := by
  have _ := hse
  unfold dns_message.check_options
  exact check_options_loop_spec bytes data.end he hmax _ data.start os rfl hd

/-- The RCODE of a message: the header's four bits, and with OPT the top
octet of its TTL above them (RFC 6891 6.1.3). -/
theorem check_rcode_eval (flags : U16) (seen : dns_message.Seen) :
    ∃ rc : Nat, rc = (if seen.opt then seen.opt_ttl.val / 2 ^ 24 * 16 else 0) + flags.val % 16 ∧
      dns_message.check_rcode flags seen = ok (if flags.val / 2 ^ 15 % 2 = 0 then
        (if rc = 0 then .Ok () else .Err (.Sender .Rcode))
      else if rc ≤ 6 ∨ rc = 9 then .Ok ()
      else if rc = 16 ∧ seen.opt = true then .Ok () else .Err (.Sender .Rcode)) := by
  obtain ⟨c, hc⟩ : ∃ c : U32, UScalar.cast .U32 (flags &&& 15#u16) = c := ⟨_, rfl⟩
  have hcv : c.val = flags.val % 16 := by rw [← hc, U16.cast_U32_val_eq, u16_low4]
  have hT : seen.opt_ttl.val < 4294967296 := seen.opt_ttl.hBounds
  have hmx : U32.max = 4294967295 := U32.max_eq
  have z32 : (0#u32).val = 0 := rfl
  have s6 : (6#u32).val = 6 := rfl
  have s9 : (9#u32).val = 9 := rfl
  have s16 : (16#u32).val = 16 := rfl
  have z16 : (16#u32).val = 16 := rfl
  refine ⟨_, rfl, ?_⟩
  unfold dns_message.check_rcode
  simp only [lift, bind_ok]
  rw [hc]
  by_cases hopt : seen.opt = true
  · rw [ite_eq_left hopt]
    obtain ⟨s1, hs1, hs1v⟩ := u32_shr24 seen.opt_ttl
    obtain ⟨s2, hs2, hs2v⟩ := u32_mul_ok s1 16#u32 (by rw [hs1v, z16, hmx]; omega)
    obtain ⟨s3, hs3, hs3v⟩ := u32_add_ok c s2 (by rw [hs2v, hcv, hs1v, z16, hmx]; omega)
    rw [hs1, bind_ok, hs2, bind_ok, hs3, bind_ok]
    have hsR : s3.val = seen.opt_ttl.val / 2 ^ 24 * 16 + flags.val % 16 := by
      rw [hs3v, hs2v, hs1v, hcv, z16]; omega
    by_cases hq : flags.val / 2 ^ 15 % 2 = 0
    · rw [ite_eq_left ((u16_qr_eq_zero flags).2 hq), ite_eq_left hq]
      simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, z32, hsR]
      split_ifs <;> first | omega | simp_all
    · rw [ite_eq_right (fun h => hq ((u16_qr_eq_zero flags).1 h)), ite_eq_right hq]
      simp only [UScalar.le_equiv, UScalar.eq_equiv, bne_iff_ne, ne_eq, s6, s9, s16, hsR]
      split_ifs <;> first | omega | simp_all
  · have hF : ¬ (seen.opt = true) := hopt
    rw [ite_eq_right hF]
    simp only [bind_ok]
    have hsR : c.val = 0 + flags.val % 16 := by rw [hcv]; omega
    by_cases hq : flags.val / 2 ^ 15 % 2 = 0
    · rw [ite_eq_left ((u16_qr_eq_zero flags).2 hq), ite_eq_left hq]
      simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, z32, hsR]
      split_ifs <;> first | omega | simp_all
    · rw [ite_eq_right (fun h => hq ((u16_qr_eq_zero flags).1 h)), ite_eq_right hq]
      simp only [UScalar.le_equiv, UScalar.eq_equiv, bne_iff_ne, ne_eq, s6, s9, s16, hsR]
      split_ifs <;> first | omega | simp_all

theorem check_rcode_spec (flags : U16) (seen : dns_message.Seen) :
    ∃ r, dns_message.check_rcode flags seen = ok r ∧
      (r = .Ok () ↔
        let rc := (if seen.opt then seen.opt_ttl.val / 2 ^ 24 * 16 else 0) + flags.val % 16
        if flags.val / 2 ^ 15 % 2 = 0 then rc = 0
        else rc ≤ 6 ∨ rc = 9 ∨ (rc = 16 ∧ seen.opt = true)) := by
  obtain ⟨rc, hrc, heq⟩ := check_rcode_eval flags seen
  refine ⟨_, heq, ?_⟩
  subst hrc
  split_ifs <;> (try omega) <;> (try simp_all)
  all_goals omega


/-- `isQueryOnly` on the TYPEs below 251. -/
theorem isQO_false (t : Nat) (h : t < 251) : Dns.RRType.isQueryOnly t = false := by
  unfold Dns.RRType.isQueryOnly
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le]
  left; omega

/-- `isQueryOnly` on the QTYPEs 251 to 255. -/
theorem isQO_true (t : Nat) (h1 : 251 ≤ t) (h2 : t ≤ 255) : Dns.RRType.isQueryOnly t = true := by
  unfold Dns.RRType.isQueryOnly
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem nat_and_low15 (t : Nat) : t &&& 32767 = t % 32768 := by
  have h := Nat.and_two_pow_sub_one_eq_mod t 15
  rw [show (2 : Nat) ^ 15 - 1 = 32767 by decide, show (2 : Nat) ^ 15 = 32768 by decide] at h
  exact h

theorem nat_and_top (t : Nat) (ht : t < 4294967296) :
    t &&& 2147483648 = 0 ↔ t < 2147483648 := by
  have h := and_pow_two_eq_zero_iff t 31
  rw [show (2 : Nat) ^ 31 = 2147483648 by decide] at h
  rw [h]
  omega

/-- The TTL bits 15 to 30 of a record: the low 15 bits (the OPT flags). -/
theorem u32_and_low15_iff (x : U32) : (x &&& 32767#u32) = 0#u32 ↔ x.val % 2 ^ 15 = 0 := by
  rw [UScalar.eq_equiv, u32_ttl_low15]
  rfl

/-- The OPT record (RFC 6891 6.1.1): its TTL's low 15 bits are zero and its
options are accepted. -/
theorem sender_41 (record : dns_message.Record) (sec : dns_message.Section)
    (seen : dns_message.Seen) (bytes : Slice U8) (optOk sig : Bool)
    (hm0 : seen.meta = false) (h41 : record.kind.val = 41)
    (hopt : record.kind.val = 41 → dns_message.check_options bytes record.data =
      ok (if optOk then .Ok () else .Err (.Sender .OptionCode))) :
    ∃ r seen', dns_message.sender_record record sec seen bytes = ok (r, seen') ∧
      seen'.opt = seen.opt ∧ seen'.opt_ttl = seen.opt_ttl ∧
      (r = .Ok () ↔ record.ttl.val % 2 ^ 15 = 0 ∧ optOk = true) ∧
      (r = .Ok () → seen'.meta = decide (record.kind.val ≠ 41 ∧ sec = .Additional ∧
        (record.kind.val = 250 ∨ sig = true))) := by
  have k41 : (41#u16).val = 41 := rfl
  have hK : record.kind = 41#u16 := (UScalar.eq_equiv _ _).2 (by rw [h41]; rfl)
  unfold dns_message.sender_record
  simp only [hm0, Bool.false_eq_true, ite_false]
  rw [ite_eq_left hK, hopt h41]
  simp only [bind_ok, lift]
  split_ifs <;> refine ⟨_, seen, rfl, rfl, rfl, ?_, ?_⟩ <;>
    simp_all [bne_iff_ne, ne_eq, UScalar.eq_equiv, nat_and_low15]

theorem sender_non41_add (record : dns_message.Record) (sec : dns_message.Section)
    (seen : dns_message.Seen) (bytes : Slice U8) (sig : Bool) (hsec : sec = .Additional)
    (hm0 : seen.meta = false) (hK : record.kind.val ≠ 41)
    (hsig : dns_message.sig0 record bytes = ok sig) :
    ∃ r seen', dns_message.sender_record record sec seen bytes = ok (r, seen') ∧
      seen'.opt = seen.opt ∧ seen'.opt_ttl = seen.opt_ttl ∧
      (r = .Ok () ↔
        record.ttl.val < 2 ^ 31 ∧ Dns.RRType.isQueryOnly record.kind.val = false ∧
        (sec ≠ .Additional → record.kind.val ≠ 250 ∧ record.class.val ≠ 255) ∧
        (sec = .Additional → record.kind.val = 250 →
          record.class.val = 255 ∧ record.ttl.val = 0) ∧
        (sec = .Additional → record.class.val = 255 → record.kind.val = 250 ∨ sig = true)) ∧
      (r = .Ok () → seen'.meta =
        decide (record.kind.val ≠ 41 ∧ sec = .Additional ∧ (record.kind.val = 250 ∨ sig = true))) := by
  subst hsec
  have k41 : (41#u16).val = 41 := rfl
  have k250 : (250#u16).val = 250 := rfl
  have k255 : (255#u16).val = 255 := rfl
  have k251 : (251#u16).val = 251 := rfl
  have z32 : (0#u32).val = 0 := rfl
  have hK' : ¬ record.kind = 41#u16 := fun h => hK (by rw [(UScalar.eq_equiv _ _).1 h]; rfl)
  have hTB : record.ttl.val < 4294967296 := record.ttl.hBounds
  unfold dns_message.sender_record
  rw [check_type_key, hsig]
  clear hsig
  simp only [hm0, Bool.false_eq_true, ite_false, bind_ok, lift]
  rw [ite_eq_right hK']
  split_ifs <;>
    try simp only [Library.result_branch_ok, Library.result_branch_err, bind_ok,
      Library.result_residual_same]
  all_goals
    refine ⟨_, _, rfl, rfl, rfl, ?_, ?_⟩ <;>
      simp_all [bne_iff_ne, ne_eq, UScalar.eq_equiv,
        nat_and_top, Dns.RRType.isQueryOnly]

theorem sender_non41_other (record : dns_message.Record) (sec : dns_message.Section)
    (seen : dns_message.Seen) (bytes : Slice U8) (sig : Bool) (hsec : sec ≠ .Additional)
    (hm0 : seen.meta = false) (hK : record.kind.val ≠ 41)
    (hsig : dns_message.sig0 record bytes = ok sig) :
    ∃ r seen', dns_message.sender_record record sec seen bytes = ok (r, seen') ∧
      seen'.opt = seen.opt ∧ seen'.opt_ttl = seen.opt_ttl ∧
      (r = .Ok () ↔
        record.ttl.val < 2 ^ 31 ∧ Dns.RRType.isQueryOnly record.kind.val = false ∧
        (sec ≠ .Additional → record.kind.val ≠ 250 ∧ record.class.val ≠ 255) ∧
        (sec = .Additional → record.kind.val = 250 →
          record.class.val = 255 ∧ record.ttl.val = 0) ∧
        (sec = .Additional → record.class.val = 255 → record.kind.val = 250 ∨ sig = true)) ∧
      (r = .Ok () → seen'.meta =
        decide (record.kind.val ≠ 41 ∧ sec = .Additional ∧ (record.kind.val = 250 ∨ sig = true))) := by
  have k41 : (41#u16).val = 41 := rfl
  have k250 : (250#u16).val = 250 := rfl
  have k255 : (255#u16).val = 255 := rfl
  have k251 : (251#u16).val = 251 := rfl
  have z32 : (0#u32).val = 0 := rfl
  have hK' : ¬ record.kind = 41#u16 := fun h => hK (by rw [(UScalar.eq_equiv _ _).1 h]; rfl)
  have hTB : record.ttl.val < 4294967296 := record.ttl.hBounds
  unfold dns_message.sender_record
  rw [check_type_key, hsig]
  clear hsig
  simp only [hm0, Bool.false_eq_true, ite_false, bind_ok, lift]
  rw [ite_eq_right hK']
  cases sec <;> (try exact absurd rfl hsec) <;> split_ifs <;>
    try simp only [Library.result_branch_ok, Library.result_branch_err, bind_ok,
      Library.result_residual_same]
  all_goals
    refine ⟨_, _, rfl, rfl, rfl, ?_, ?_⟩ <;>
      simp_all [bne_iff_ne, ne_eq, UScalar.eq_equiv,
        nat_and_top, Dns.RRType.isQueryOnly]

theorem sender_record_spec (record : dns_message.Record) (sec : dns_message.Section)
    (seen : dns_message.Seen) (bytes : Slice U8) (optOk sig : Bool)
    (hopt : record.kind.val = 41 → dns_message.check_options bytes record.data =
      ok (if optOk then .Ok () else .Err (.Sender .OptionCode)))
    (hsig : dns_message.sig0 record bytes = ok sig) :
    ∃ r seen', dns_message.sender_record record sec seen bytes = ok (r, seen') ∧
      seen'.opt = seen.opt ∧ seen'.opt_ttl = seen.opt_ttl ∧
      (r = .Ok () ↔
        seen.meta = false ∧
        (record.kind.val = 41 → record.ttl.val % 2 ^ 15 = 0 ∧ optOk = true) ∧
        (record.kind.val ≠ 41 →
          record.ttl.val < 2 ^ 31 ∧ Dns.RRType.isQueryOnly record.kind.val = false ∧
          (sec ≠ .Additional → record.kind.val ≠ 250 ∧ record.class.val ≠ 255) ∧
          (sec = .Additional → record.kind.val = 250 →
            record.class.val = 255 ∧ record.ttl.val = 0) ∧
          (sec = .Additional → record.class.val = 255 → record.kind.val = 250 ∨ sig = true))) ∧
      (r = .Ok () → seen'.meta =
        decide (record.kind.val ≠ 41 ∧ sec = .Additional ∧ (record.kind.val = 250 ∨ sig = true))) := by
  have k41 : (41#u16).val = 41 := rfl
  by_cases hm : seen.meta = true
  · have hmr : (dns_message.sender_record record sec seen bytes) =
        ok (.Err (.Sender .NotLast), seen) := by
      unfold dns_message.sender_record
      simp only [hm, ite_true]
    refine ⟨_, seen, hmr, rfl, rfl, ?_, ?_⟩
    · exact ⟨(fun h => by cases h), fun h => absurd h.1 (by simp [hm])⟩
    · intro h; cases h
  · have hm0 : seen.meta = false := by simpa using hm
    by_cases h41 : record.kind.val = 41
    · obtain ⟨r, s, h1, h2, h3, h4, h5⟩ := sender_41 record sec seen bytes optOk sig hm0 h41 hopt
      refine ⟨r, s, h1, h2, h3, ?_, h5⟩
      exact ⟨fun hr => ⟨hm0, fun _ => h4.1 hr, fun hne => absurd h41 hne⟩, fun h => h4.2 (h.2.1 h41)⟩
    · have hK : record.kind.val ≠ 41 := h41
      by_cases hsec : sec = .Additional
      · obtain ⟨r, s, h1, h2, h3, h4, h5⟩ :=
          sender_non41_add record sec seen bytes sig hsec hm0 hK hsig
        refine ⟨r, s, h1, h2, h3, ?_, h5⟩
        exact ⟨fun hr => ⟨hm0, fun hk => absurd hk h41, fun _ => h4.1 hr⟩, fun h => h4.2 (h.2.2 h41)⟩
      · obtain ⟨r, s, h1, h2, h3, h4, h5⟩ :=
          sender_non41_other record sec seen bytes sig hsec hm0 hK hsig
        refine ⟨r, s, h1, h2, h3, ?_, h5⟩
        exact ⟨fun hr => ⟨hm0, fun hk => absurd hk h41, fun _ => h4.1 hr⟩, fun h => h4.2 (h.2.2 h41)⟩

theorem sig0_ne24 (record : dns_message.Record) (bytes : Slice U8)
    (hk : record.kind.val ≠ 24) : dns_message.sig0 record bytes = ok false := by
  have hk' : record.kind ≠ 24#u16 := fun e => hk (by rw [e]; rfl)
  have hb : (record.kind != 24#u16) = true := bne_iff_ne.2 hk'
  unfold dns_message.sig0
  simp [hb]

end DnsEncSender
