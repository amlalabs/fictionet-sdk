import MptcpProofs.Lemmas.Bytes

/-! # The MPTCP option decoder against RFC 8684

`decode` (`protocols/mptcp/src/mptcp.rs`) reads one option from the
parser's buffer once Length octets are in. `decode_rel`: for every option
whose Kind and Length octets the parser has checked, the translated `decode`
returns, and what it returns is what `MptcpSpec.decode` (`rfc/mptcp`) says
on every segment: a value `v` exactly when the spec decodes the octets, on
the segments `Fits` names, to `abs`, and an error exactly when the spec
decodes them on no segment. The codec reads one option without the
segment's flags; MP_CAPABLE and MP_JOIN tie their forms to SYN and ACK
(RFC 8684 §3.1, §3.2), which `Fits` states. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_mptcp MptcpOptionBytes

namespace MptcpOptionDecode

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## The spec's value of a decoded option -/

/-- A translated octet as the spec's. -/
abbrev b8 (x : U8) : UInt8 := UInt8.ofBitVec x.bv

@[simp] theorem b8_toNat (x : U8) : (b8 x).toNat = x.val := rfl

/-- A sequence number field. -/
def seq : mptcp.Sequence → MptcpSpec.SeqField
  | .Short v => .short (UInt32.ofNat v.val)
  | .Long v => .long (UInt64.ofNat v.val)

/-- A DSS mapping. -/
def mapping (m : mptcp.Mapping) : MptcpSpec.Mapping :=
  { dsn := seq m.data_sequence_number,
    ssn := UInt32.ofNat m.subflow_sequence_number.val,
    dataLevelLength := UInt16.ofNat m.data_level_length.val,
    checksum := m.checksum.map (fun c => UInt16.ofNat c.val) }

/-- MP_CAPABLE: the version-1 flags. -/
def flags1 (c : mptcp.Capable) : MptcpSpec.FlagsV1 :=
  { checksumRequired := c.checksum_required, noNewSubflowsToSource := c.no_new_subflows,
    crypto := c.algorithms.val }

/-- MP_CAPABLE: the version-0 flags. -/
def flags0 (c : mptcp.Capable) : MptcpSpec.FlagsV0 :=
  { checksumRequired := c.checksum_required, crypto := c.algorithms.val }

/-- MP_CAPABLE: the form the keys and the segment select. -/
def capable (ctx : MptcpSpec.SegFlags) (c : mptcp.Capable) : MptcpSpec.Capable :=
  if c.version.val = 0 then
    match c.keys with
    | .Sender k =>
      if ctx.ack then .synAckV0 (flags0 c) (UInt64.ofNat k.val) else .synV0 (flags0 c) (UInt64.ofNat k.val)
    | .Both k r => .ackV0 (flags0 c) (UInt64.ofNat k.val) (UInt64.ofNat r.val)
    | _ => .synV1 0 (flags1 c)
  else
    match c.keys with
    | .Absent => .synV1 c.version.val (flags1 c)
    | .Sender k => .synAckV1 (flags1 c) (UInt64.ofNat k.val)
    | .Both k r => .ackV1 (flags1 c) (UInt64.ofNat k.val) (UInt64.ofNat r.val)
    | .Data k r n cs => .ackDataV1 (flags1 c) (UInt64.ofNat k.val) (UInt64.ofNat r.val)
        (UInt16.ofNat n.val) (cs.map (fun x => UInt16.ofNat x.val))

/-- The octets a span names in the option. -/
def spanned (opt : List U8) (s : fictionet_codec.parse.Span) : List UInt8 :=
  ((wire opt).take s.«end».val).drop s.start.val

/-- The spec's value of a decoded option `v` on a segment with flags `ctx`;
`opt` is the option's octets, which the spans name. -/
def abs (ctx : MptcpSpec.SegFlags) (opt : List U8) : mptcp.MptcpOption → MptcpSpec.MptcpOption
  | .Capable c => .capable (capable ctx c)
  | .Join (.Syn b id tok r) => .joinSyn b (b8 id) (UInt32.ofNat tok.val) (UInt32.ofNat r.val)
  | .Join (.SynAck b id h r) => .joinSynAck b (b8 id) (MptcpSpec.u64 (wire h.val)) (UInt32.ofNat r.val)
  | .Join (.Ack h) => .joinAck (wire h.val)
  | .Dss d => .dss
      { dataAck := d.data_ack.map seq,
        mapping := d.mapping.map mapping,
        dataFin := d.data_fin }
  | .AddAddr a => .addAddr
      { echo := a.hmac.isNone,
        addrId := b8 a.address_id,
        addr := (match a.address with
          | .V4 o => .v4 (wire o.val)
          | .V6 o => .v6 (wire o.val)),
        port := a.port.map (fun p => UInt16.ofNat p.val),
        truncHmac := a.hmac.map (fun h => MptcpSpec.u64 (wire h.val)) }
  | .RemoveAddr s => .removeAddr (spanned opt s)
  | .Prio b => .prio b
  | .Fail n => .fail (UInt64.ofNat n.val)
  | .FastClose k => .fastClose (UInt64.ofNat k.val)
  | .TcpRst t r => .tcpRst t (MptcpSpec.TcpRstReason.ofCode (b8 r))
  | .Experimental lo s => .experimental lo.val (spanned opt s)

/-- The segments a decoded option's form belongs to (RFC 8684 §3.1, §3.2). -/
def Fits (ctx : MptcpSpec.SegFlags) : mptcp.MptcpOption → Prop
  | .Capable c =>
    match c.keys with
    | .Absent => c.version.val ≠ 0 ∧ ctx.syn = true ∧ ctx.ack = false
    | .Sender _ => if c.version.val = 0 then ctx.syn = true else ctx.syn = true ∧ ctx.ack = true
    | .Both _ _ => ctx.syn = false ∧ ctx.ack = true
    | .Data _ _ _ _ => c.version.val ≠ 0 ∧ ctx.syn = false ∧ ctx.ack = true
  | .Join (.Syn ..) => ctx.syn = true ∧ ctx.ack = false
  | .Join (.SynAck ..) => ctx.syn = true ∧ ctx.ack = true
  | .Join (.Ack _) => ctx.syn = false ∧ ctx.ack = true
  | _ => True

/-- What the decoder returned is what the spec says of `opt` on every
segment. -/
def Rel (opt : List U8) : core.result.Result mptcp.MptcpOption mptcp.Error → Prop
  | .Ok v => ∀ ctx o, MptcpSpec.decode ctx (wire opt) = .ok o ↔ (Fits ctx v ∧ o = abs ctx opt v)
  | .Err _ => ∀ ctx o, MptcpSpec.decode ctx (wire opt) ≠ .ok o

/-! ## The buffer -/

/-- `buf` holds `opt` and zeros after it. -/
def Holds (buf : Std.Array U8 40#usize) (opt : List U8) : Prop :=
  buf.val = opt ++ List.replicate (40 - opt.length) 0#u8

theorem window {buf : Std.Array U8 40#usize} {opt : List U8} (h : Holds buf opt) (j w : Nat)
    (hj : j + w ≤ opt.length) : (buf.val.drop j).take w = (opt.drop j).take w := by
  rw [h, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem at_holds {buf : Std.Array U8 40#usize} {opt : List U8} (h : Holds buf opt) (i : Usize)
    (hi : i.val < opt.length) : Std.Array.index_usize buf i = ok opt[i.val]! := by
  have hb : opt.length ≤ 40 := by
    have := congrArg List.length h
    simp at this
    omega
  rw [arr_index buf i (by simp; omega)]
  rw [h]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hi]

theorem be_at {buf : Std.Array U8 40#usize} {opt : List U8} (h : Holds buf opt) (start width : Usize)
    (hw : width.val ≤ 8) (hs : start.val + width.val ≤ 40) :
    ∃ x, mptcp.be buf start width = ok x ∧
      (start.val + width.val ≤ opt.length → x.val = Wire.beNat ((opt.drop start.val).take width.val)) := by
  obtain ⟨x, hx, hxv⟩ := be_val buf start width hw hs
  exact ⟨x, hx, fun hin => by rw [hxv, window h _ _ hin]⟩

theorem octets_at {buf : Std.Array U8 40#usize} {opt : List U8} (h : Holds buf opt) (N start : Usize)
    (hs : start.val + N.val ≤ opt.length) (h40 : opt.length ≤ 40) :
    ∃ y, mptcp.octets N buf start = ok y ∧ y.val = (opt.drop start.val).take N.val := by
  obtain ⟨y, hy, hyv⟩ := octets_val N buf start (by omega)
  exact ⟨y, hy, by rw [hyv, window h _ _ hs]⟩

/-! ## Values -/

theorem u64_eq {x : U64} {l : List U8} (h : x.val = Wire.beNat l) :
    UInt64.ofNat x.val = MptcpSpec.u64 (wire l) := by
  simp [MptcpSpec.u64, beNat_wire, h]

theorem cast32_eq {x : U64} {l : List U8} (h : x.val = Wire.beNat l) (hl : l.length = 4) :
    UInt32.ofNat (UScalar.cast .U32 x).val = MptcpSpec.u32 (wire l) := by
  have hlt := Wire.beNat_lt l
  rw [hl] at hlt
  simp only [MptcpSpec.u32, beNat_wire, UScalar.cast_val_eq, h]
  congr 1
  apply Nat.mod_eq_of_lt
  simpa using hlt

theorem cast16_eq {x : U64} {l : List U8} (h : x.val = Wire.beNat l) (hl : l.length = 2) :
    UInt16.ofNat (UScalar.cast .U16 x).val = MptcpSpec.u16 (wire l) := by
  have hlt := Wire.beNat_lt l
  rw [hl] at hlt
  simp only [MptcpSpec.u16, beNat_wire, UScalar.cast_val_eq, h]
  congr 1
  apply Nat.mod_eq_of_lt
  simpa using hlt

/-! ## Bits of an octet -/

theorem u8_bit_and (x : U8) (m : U8) (k : Nat) (hm : m.val = 2 ^ k) (hk : k < 8) :
    ((x &&& m) != 0#u8) = (x.val / 2 ^ k % 2 == 1) := by
  have hv : (x &&& m).val = (x.val.testBit k).toNat * 2 ^ k := by
    rw [UScalar.val_and, hm, Nat.and_two_pow]
  rw [Nat.testBit_eq_decide_div_mod_eq] at hv
  by_cases hb : x.val / 2 ^ k % 2 = 1
  · have hne : x &&& m ≠ 0#u8 := by
      intro e
      rw [e] at hv
      simp [hb] at hv
    simp [hne, hb]
  · have he : x &&& m = 0#u8 := UScalar.eq_of_val_eq (by rw [hv]; simp [hb])
    simp [he, hb]

theorem u8_and_mod (x : U8) (m : U8) (k : Nat) (hm : m.val = 2 ^ k - 1) :
    (x &&& m).val = x.val % 2 ^ k := by
  rw [UScalar.val_and, hm, Nat.and_two_pow_sub_one_eq_mod]

theorem u8_and_zero (x : U8) (m : U8) (k : Nat) (hm : m.val = 2 ^ k) (hk : k < 8) :
    ((x &&& m) = 0#u8) = ¬ (x.val / 2 ^ k % 2 = 1) := by
  have h := u8_bit_and x m k hm hk
  apply propext
  constructor
  · intro e
    rw [e] at h
    simp at h
    intro h1
    simp [h1] at h
  · intro hn
    by_contra e
    have : ((x &&& m) != 0#u8) = true := by simp [e]
    rw [h] at this
    simp at this
    exact hn this


/-! ## Scalar steps -/

theorem u8_add_eq (x y : U8) (h : x.val + y.val < 256) :
    x + y = ok (UScalar.ofNatCore (x.val + y.val) (by scalar_tac)) := by
  obtain ⟨z, hz, hzv⟩ := returns (U8.add_spec (x := x) (y := y) (by scalar_tac))
  rw [hz]
  congr 1
  exact UScalar.eq_of_val_eq (by simpa using hzv)

theorem usize_add_eq (x y : Usize) (h : x.val + y.val < 4294967296) :
    x + y = ok (UScalar.ofNatCore (x.val + y.val) (by scalar_tac)) := by
  obtain ⟨z, hz, hzv⟩ := returns (Usize.add_spec (x := x) (y := y) (by scalar_tac))
  rw [hz]
  congr 1
  exact UScalar.eq_of_val_eq (by simpa using hzv)

theorem u8_checked_sub_some (x y : U8) (h : y.val ≤ x.val) :
    U8.checked_sub x y = some (UScalar.ofNatCore (x.val - y.val) (by scalar_tac)) := by
  have spec := U8.checked_sub_bv_spec x y
  cases hs : U8.checked_sub x y with
  | none => rw [hs] at spec; simp at spec; omega
  | some z =>
    rw [hs] at spec
    exact congrArg some (UScalar.eq_of_val_eq (by simp at spec ⊢; omega))

theorem u8_checked_sub_none (x y : U8) (h : x.val < y.val) : U8.checked_sub x y = none := by
  have spec := U8.checked_sub_bv_spec x y
  cases hs : U8.checked_sub x y with
  | none => rfl
  | some z => rw [hs] at spec; simp at spec; omega

/-! ## The readers as values -/

/-- The value `be` returns: the big-endian number of the octets it reads. -/
def beOf (buf : Std.Array U8 40#usize) (start width : Usize) : U64 :=
  ⟨BitVec.ofNat 64 (Wire.beNat ((buf.val.drop start.val).take width.val))⟩

theorem beNat_small (l : List U8) (hl : l.length ≤ 8) : Wire.beNat l < 18446744073709551616 := by
  have h := Wire.beNat_lt l
  calc _ < 256 ^ l.length := h
    _ ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) hl
    _ = 18446744073709551616 := by norm_num

theorem be_eq (buf : Std.Array U8 40#usize) (start width : Usize) (hw : width.val ≤ 8)
    (hs : start.val + width.val ≤ 40) : mptcp.be buf start width = ok (beOf buf start width) := by
  obtain ⟨x, hx, hxv⟩ := be_val buf start width hw hs
  rw [hx]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [hxv]
  show _ = (BitVec.ofNat 64 _).toNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (beNat_small _ (by simp; omega))]

@[simp] theorem beOf_val (buf : Std.Array U8 40#usize) (start width : Usize) (hw : width.val ≤ 8) :
    (beOf buf start width).val = Wire.beNat ((buf.val.drop start.val).take width.val) := by
  show (BitVec.ofNat 64 _).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (beNat_small _ (by simp; omega))]

@[simp] theorem beNat_take4_mod (l : List U8) :
    Wire.beNat (l.take 4) % 4294967296 = Wire.beNat (l.take 4) := by
  apply Nat.mod_eq_of_lt
  have h := Wire.beNat_lt (l.take 4)
  have hl : (l.take 4).length ≤ 4 := by simp
  calc _ < 256 ^ (l.take 4).length := h
    _ ≤ 256 ^ 4 := Nat.pow_le_pow_right (by decide) hl
    _ = 4294967296 := by norm_num

@[simp] theorem beNat_take2_mod (l : List U8) :
    Wire.beNat (l.take 2) % 65536 = Wire.beNat (l.take 2) := by
  apply Nat.mod_eq_of_lt
  have h := Wire.beNat_lt (l.take 2)
  have hl : (l.take 2).length ≤ 2 := by simp
  calc _ < 256 ^ (l.take 2).length := h
    _ ≤ 256 ^ 2 := Nat.pow_le_pow_right (by decide) hl
    _ = 65536 := by norm_num

@[simp] theorem bit_b8 (x : U8) (i : Nat) : MptcpSpec.bit (b8 x) i = (x.val / 2 ^ i % 2 == 1) := rfl

@[simp] theorem u8_bne_lit (x : U8) (n : Nat) (h : n < 2 ^ UScalarTy.U8.numBits) :
    (x != UScalar.ofNatCore n h) = !decide (x.val = n) := by
  by_cases e : x.val = n
  · have : x = UScalar.ofNatCore n h := UScalar.eq_of_val_eq (by simp [e])
    simp [this, e]
  · have : x ≠ UScalar.ofNatCore n h := fun he => e (by rw [he]; simp)
    simp [this, e]

@[simp] theorem u8_eq_lit (x : U8) (n : Nat) (h : n < 2 ^ UScalarTy.U8.numBits) :
    (x = UScalar.ofNatCore n h) = (x.val = n) := by
  apply propext
  constructor
  · intro e; rw [e]; simp
  · intro e; exact UScalar.eq_of_val_eq (by simp [e])

theorem u16_ofNat_mod (n : Nat) : UInt16.ofNat (n % 65536) = UInt16.ofNat n :=
  UInt16.ofNat_mod_size (x := n)

theorem u32_ofNat_mod (n : Nat) : UInt32.ofNat (n % 4294967296) = UInt32.ofNat n :=
  UInt32.ofNat_mod_size (x := n)

theorem u64_ofNat_mod (n : Nat) : UInt64.ofNat (n % 18446744073709551616) = UInt64.ofNat n :=
  UInt64.ofNat_mod_size (x := n)

end MptcpOptionDecode
