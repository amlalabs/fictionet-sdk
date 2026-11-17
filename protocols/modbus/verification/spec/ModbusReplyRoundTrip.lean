import ModbusRoundTrip

/-! # Normal responses: one encoding each

`encodeNormal` writes a normal response of the TCP subset (`Spec.NormalResponse`)
as its PDU ([APP] 6). Decoding pins the bytes: any PDU that decodes to such a
response, against any request, is `encodeNormal` of it
(`decodeResponse_canonical`). So a response that has one encoding has this
one, for every request it answers. -/

namespace Modbus.RoundTrip

open Modbus
open scoped Modbus

/-- One group of a Read File Record response: file response length,
reference type 6, the registers ([APP] 6.14). -/
def groupBytes (g : List Nat) : Bytes :=
  [Wire.byte (1 + 2 * g.length), Wire.byte 6] ++ regsBytes g

/-- One object of a Read Device Identification response: id, length,
value ([APP] 6.21). -/
def objectBytes (o : Nat × Bytes) : Bytes :=
  [Wire.byte o.1, Wire.byte o.2.length] ++ o.2

/-- The PDU of a normal response ([APP] 6). The serial-line responses have
no TCP reply and are written as nothing. -/
def encodeNormal : NormalResponse → Bytes
  | .readCoils bs => [Wire.byte 1, Wire.byte (ceil8 bs.length)] ++ packBits bs
  | .readDiscreteInputs bs => [Wire.byte 2, Wire.byte (ceil8 bs.length)] ++ packBits bs
  | .readHoldingRegisters vs => [Wire.byte 3, Wire.byte (2 * vs.length)] ++ regsBytes vs
  | .readInputRegisters vs => [Wire.byte 4, Wire.byte (2 * vs.length)] ++ regsBytes vs
  | .writeSingleCoil a on => encodeRequest (.writeSingleCoil a on)
  | .writeSingleRegister a v => encodeRequest (.writeSingleRegister a v)
  | .writeMultipleCoils a n => [Wire.byte 15] ++ u16 a ++ u16 n
  | .writeMultipleRegisters a n => [Wire.byte 16] ++ u16 a ++ u16 n
  | .readFileRecord gs =>
      let body := gs.flatMap groupBytes
      [Wire.byte 20, Wire.byte body.length] ++ body
  | .writeFileRecord subs => encodeRequest (.writeFileRecord subs)
  | .maskWriteRegister a n o => encodeRequest (.maskWriteRegister a n o)
  | .readWriteMultipleRegisters vs => [Wire.byte 23, Wire.byte (2 * vs.length)] ++ regsBytes vs
  | .readFifoQueue vs => [Wire.byte 24] ++ u16 (2 + 2 * vs.length) ++ u16 vs.length ++ regsBytes vs
  | .canopenGeneralReference d => [Wire.byte 43, Wire.byte 13] ++ d
  | .readDeviceIdentification r =>
      [Wire.byte 43, Wire.byte 14, Wire.byte r.code.toNat, Wire.byte r.conformity,
        Wire.byte (if r.moreFollows then 0xFF else 0x00), Wire.byte r.nextObjectId,
        Wire.byte r.objects.length] ++ r.objects.flatMap objectBytes
  | .other fc d => Wire.byte fc :: d
  | _ => []

/-! ## Reading pins the bytes -/

theorem byte_eq_val (b : Byte) : b = Wire.byte b.val := (Wire.byte_val_self b).symm

theorem u16_be16 (x y : Byte) : u16 (be16 x y) = [x, y] := by
  have := Wire.beBytes_beNat [x, y]
  simpa [u16, be16] using this

theorem regsOf_bytes : ∀ {bs : Bytes} {vs : List Nat}, regsOf bs = some vs → bs = regsBytes vs
  | [], vs, h => by simp only [regsOf, Option.some.injEq] at h; subst h; rfl
  | [_], vs, h => by simp [regsOf] at h
  | hi :: lo :: rest, vs, h => by
    simp only [regsOf, Option.map_eq_some_iff] at h
    obtain ⟨vs', h', rfl⟩ := h
    have ih := regsOf_bytes h'
    simp only [regsBytes, List.flatMap_cons, u16_be16, List.cons_append, List.nil_append]
    rw [ih]; rfl

/-- The bits of a byte, read back. -/
theorem bitsVal_bits (n : Nat) : ∀ k, bitsVal ((List.range k).map (fun i => n / 2 ^ i % 2 == 1)) =
    n % 2 ^ k
  | 0 => by simp [bitsVal, Nat.mod_one]
  | k + 1 => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have ih := bitsVal_bits (n / 2) k
    have hfun : (fun i => n / 2 ^ i % 2 == 1) ∘ Nat.succ = (fun i => n / 2 / 2 ^ i % 2 == 1) := by
      funext i
      simp only [Function.comp_apply, pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]
    rw [hfun, bitsVal, ih, pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mod_mul]
    simp only [pow_zero, Nat.div_one]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

theorem bitsOfByte_inj {a b : Byte} (h : bitsOfByte a = bitsOfByte b) : a = b := by
  have ha := bitsVal_bits a.val 8
  have hb := bitsVal_bits b.val 8
  unfold bitsOfByte bitOf at h
  rw [h] at ha
  have he := ha.symm.trans hb
  simp only [show (2 : Nat) ^ 8 = 256 by norm_num, Nat.mod_eq_of_lt (Wire.val_lt a),
    Nat.mod_eq_of_lt (Wire.val_lt b)] at he
  exact Aeneas.Std.UScalar.eq_of_val_eq he

theorem length_bitsOfByte (b : Byte) : (bitsOfByte b).length = 8 := by simp [bitsOfByte]

theorem unpackBits_inj : ∀ {a b : Bytes}, a.length = b.length → unpackBits a = unpackBits b → a = b
  | [], [], _, _ => rfl
  | x :: a, y :: b, hl, h => by
    simp only [unpackBits, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [length_bitsOfByte, length_bitsOfByte])
    rw [bitsOfByte_inj h1, unpackBits_inj (by simpa using hl) h2]

/-- Zero padding after `n` bits makes the packed bits the bytes read. -/
theorem pack_of_padding {vals : Bytes} {n : Nat} (hl : vals.length = ceil8 n)
    (hp : paddingZero vals n = true) :
    ((unpackBits vals).take n).length = n ∧ packBits ((unpackBits vals).take n) = vals := by
  have hlen : (unpackBits vals).length = 8 * ceil8 n := by rw [length_unpackBits, hl]
  have htl : ((unpackBits vals).take n).length = n := by
    rw [List.length_take, hlen]; simp only [ceil8]; omega
  refine ⟨htl, ?_⟩
  apply unpackBits_inj
  · rw [length_packBits, htl, hl]
  · rw [unpack_pack, htl]
    conv_rhs => rw [← List.take_append_drop n (unpackBits vals)]
    congr 1
    unfold paddingZero at hp
    rw [List.all_eq_true] at hp
    symm
    apply List.eq_replicate_iff.mpr
    refine ⟨?_, fun x hx => by simpa using hp x hx⟩
    rw [List.length_drop, hlen]; rfl

theorem parseFileResps_bytes_of : ∀ {subs : List FileReadSub} {rest : Bytes}
    {gs : List (List Nat)}, parseFileResps subs rest = some gs → rest = gs.flatMap groupBytes
  | [], [], gs, h => by simp only [parseFileResps, Option.some.injEq] at h; subst h; rfl
  | [], _ :: _, gs, h => by simp [parseFileResps] at h
  | s :: ss, frl :: rt :: rest, gs, h => by
    simp only [parseFileResps] at h
    split_ifs at h with hc
    split at h
    · next vs hvs =>
      obtain ⟨gs', h', rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := parseFileResps_bytes_of h'
      obtain ⟨hl, _⟩ := Interface.regsOf_spec hvs
      have hrest := regsOf_bytes hvs
      rw [List.length_take] at hl
      have hlv : vs.length = s.recordLength := by omega
      simp only [List.flatMap_cons, groupBytes, ← ih, ← hrest, hlv]
      rw [byte_eq_val frl, byte_eq_val rt, hc.1, hc.2.1]
      simp
    · simp at h
  | _ :: _, [], gs, h => by simp [parseFileResps] at h
  | _ :: _, [_], gs, h => by simp [parseFileResps] at h

theorem parseObjects_bytes_of : ∀ {n : Nat} {objs : Bytes} {os : List (Nat × Bytes)},
    parseObjects n objs = some os → objs = os.flatMap objectBytes ∧ os.length = n
  | 0, [], os, h => by simp only [parseObjects, Option.some.injEq] at h; subst h; simp
  | 0, _ :: _, os, h => by simp [parseObjects] at h
  | n + 1, oid :: len :: rest, os, h => by
    simp only [parseObjects] at h
    split_ifs at h with hc
    obtain ⟨os', h', rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ih, hl⟩ := parseObjects_bytes_of h'
    refine ⟨?_, by simp [hl]⟩
    have htake : (rest.take len.val).length = len.val := by
      rw [List.length_take]; omega
    simp only [List.flatMap_cons, objectBytes, ← ih, htake, ← byte_eq_val, List.cons_append,
      List.nil_append, List.take_append_drop]
  | _ + 1, [], os, h => by simp [parseObjects] at h
  | _ + 1, [_], os, h => by simp [parseObjects] at h


/-- The responses of the TCP subset are not serial-line responses. -/
theorem tcp_not_serial {w : NormalResponse} (hw : ∃ r : Spec.NormalResponse, r.toWire = w) :
    (∀ b, w ≠ .readExceptionStatus b) ∧ (∀ x, w ≠ .diagnostics x) ∧
    (∀ b e, w ≠ .getCommEventCounter b e) ∧ (∀ b e m es, w ≠ .getCommEventLog b e m es) ∧
    (∀ x, w ≠ .reportServerId x) := by
  obtain ⟨r, rfl⟩ := hw
  cases r <;> simp [Spec.NormalResponse.toWire]

theorem diag_response {d : DiagRequest} {sub : Nat} {data : Bytes} {w : NormalResponse}
    (h : decodeDiagResponse d sub data = .ok w) : ∃ x, w = .diagnostics x := by
  unfold decodeDiagResponse at h
  repeat' split at h
  all_goals first | (cases h; exact ⟨_, rfl⟩) | contradiction

/-- Registers read back: the byte count and the register bytes. -/
theorem regs_canonical {fcb bc : Byte} {vals : Bytes} {vs : List Nat} {fc n : Nat}
    (hfcb : fcb = Wire.byte fc) (h1 : bc.val = 2 * n) (h2 : vals.length = bc.val)
    (hvs : regsOf vals = some vs) :
    fcb :: bc :: vals = [Wire.byte fc, Wire.byte (2 * vs.length)] ++ regsBytes vs := by
  have hb := regsOf_bytes hvs
  obtain ⟨hl, _⟩ := Interface.regsOf_spec hvs
  have e2 : bc = Wire.byte (2 * vs.length) := by rw [byte_eq_val bc]; congr 1; omega
  rw [hfcb, e2, ← hb]; rfl

/-- Packed bits read back: the byte count and the bytes. -/
theorem bits_canonical {fcb bc : Byte} {vals : Bytes} {fc n : Nat}
    (hfcb : fcb = Wire.byte fc) (h1 : bc.val = ceil8 n) (h2 : vals.length = bc.val)
    (h3 : paddingZero vals n = true) :
    fcb :: bc :: vals = [Wire.byte fc, Wire.byte (ceil8 ((unpackBits vals).take n).length)] ++
      packBits ((unpackBits vals).take n) := by
  obtain ⟨hlen, hpack⟩ := pack_of_padding (n := n) (by rw [h2, h1]) h3
  rw [hlen, hpack, hfcb, byte_eq_val bc, h1]; rfl

/-- A normal response PDU of the TCP subset is the canonical one, whatever
request it was read against ([APP] 6). -/
theorem decodeNormal_canonical (q : Request) (fcb : Byte) (d : Bytes) (w : NormalResponse)
    (hf : fcb.val = q.functionCode) (h : decodeNormal q (fcb :: d) d = .ok w)
    (hw : ∃ r : Spec.NormalResponse, r.toWire = w) : fcb :: d = encodeNormal w := by
  have hfcb : fcb = Wire.byte q.functionCode := by rw [byte_eq_val fcb, hf]
  obtain ⟨n1, n2, n3, n4, n5⟩ := tcp_not_serial hw
  cases q with
  | readCoils a n =>
    rcases d with _ | ⟨bc, vals⟩
    · simp [decodeNormal] at h
    · simp only [decodeNormal] at h
      split_ifs at h with h1 h2 h3
      simp only [Except.ok.injEq] at h
      subst h
      simp only [ne_eq, not_not, Bool.not_eq_false] at h1 h2 h3
      exact bits_canonical hfcb h1 h2 h3
  | readDiscreteInputs a n =>
    rcases d with _ | ⟨bc, vals⟩
    · simp [decodeNormal] at h
    · simp only [decodeNormal] at h
      split_ifs at h with h1 h2 h3
      simp only [Except.ok.injEq] at h
      subst h
      simp only [ne_eq, not_not, Bool.not_eq_false] at h1 h2 h3
      exact bits_canonical hfcb h1 h2 h3
  | readHoldingRegisters a n =>
    rcases d with _ | ⟨bc, vals⟩
    · simp [decodeNormal] at h
    · simp only [decodeNormal] at h
      split_ifs at h with h1 h2
      simp only [ne_eq, not_not] at h1 h2
      rcases hr : regsOf vals with _ | vs
      · simp [hr] at h
      · simp [hr] at h
        subst h
        exact regs_canonical hfcb h1 h2 hr
  | readInputRegisters a n =>
    rcases d with _ | ⟨bc, vals⟩
    · simp [decodeNormal] at h
    · simp only [decodeNormal] at h
      split_ifs at h with h1 h2
      simp only [ne_eq, not_not] at h1 h2
      rcases hr : regsOf vals with _ | vs
      · simp [hr] at h
      · simp [hr] at h
        subst h
        exact regs_canonical hfcb h1 h2 hr
  | writeSingleCoil a on =>
    simp only [decodeNormal] at h
    split_ifs at h with h1
    simp only [Except.ok.injEq] at h
    subst h
    exact h1
  | writeSingleRegister a v =>
    simp only [decodeNormal] at h
    split_ifs at h with h1
    simp only [Except.ok.injEq] at h
    subst h
    exact h1
  | readExceptionStatus =>
    simp only [decodeNormal] at h
    split at h
    · simp only [Except.ok.injEq] at h; exact absurd h.symm (n1 _)
    · contradiction
  | diagnostics dr =>
    simp only [decodeNormal] at h
    split at h
    · obtain ⟨x, rfl⟩ := diag_response h; exact absurd rfl (n2 x)
    · contradiction
  | getCommEventCounter =>
    simp only [decodeNormal] at h
    repeat' split at h
    all_goals first | contradiction | (simp only [Except.ok.injEq] at h; exact absurd h.symm (n3 _ _))
  | getCommEventLog =>
    simp only [decodeNormal] at h
    repeat' split at h
    all_goals first | contradiction | (simp only [Except.ok.injEq] at h; exact absurd h.symm (n4 _ _ _ _))
  | writeMultipleCoils a vs =>
    rcases d with _ | ⟨a1, _ | ⟨a0, _ | ⟨q1, _ | ⟨q0, _ | ⟨e, rest⟩⟩⟩⟩⟩
    all_goals simp only [decodeNormal] at h
    all_goals try contradiction
    split_ifs at h with hc
    simp only [Except.ok.injEq] at h
    subst h
    simp only [encodeNormal, ← hc.1, ← hc.2, u16_be16, List.cons_append, List.nil_append]
    rw [hfcb]; rfl
  | writeMultipleRegisters a vs =>
    rcases d with _ | ⟨a1, _ | ⟨a0, _ | ⟨q1, _ | ⟨q0, _ | ⟨e, rest⟩⟩⟩⟩⟩
    all_goals simp only [decodeNormal] at h
    all_goals try contradiction
    split_ifs at h with hc
    simp only [Except.ok.injEq] at h
    subst h
    simp only [encodeNormal, ← hc.1, ← hc.2, u16_be16, List.cons_append, List.nil_append]
    rw [hfcb]; rfl
  | reportServerId =>
    simp only [decodeNormal] at h
    repeat' split at h
    all_goals first | contradiction | (simp only [Except.ok.injEq] at h; exact absurd h.symm (n5 _))
  | readFileRecord subs =>
    rcases d with _ | ⟨rdl, rest⟩
    · simp [decodeNormal] at h
    · simp only [decodeNormal] at h
      split_ifs at h with h1 h2
      simp only [ne_eq, not_not] at h1
      rcases hr : parseFileResps subs rest with _ | gs
      · simp [hr] at h
      · simp [hr] at h
        subst h
        have hb := parseFileResps_bytes_of hr
        have e2 : rdl = Wire.byte (gs.flatMap groupBytes).length := by
          rw [byte_eq_val rdl, ← hb, h1]
        simp only [encodeNormal]
        rw [hfcb, e2, ← hb]; rfl
  | writeFileRecord subs =>
    simp only [decodeNormal] at h
    split_ifs at h with h1
    simp only [Except.ok.injEq] at h
    subst h
    exact h1
  | maskWriteRegister a n o =>
    simp only [decodeNormal] at h
    split_ifs at h with h1
    simp only [Except.ok.injEq] at h
    subst h
    exact h1
  | readWriteMultipleRegisters rs rq ws vs =>
    rcases d with _ | ⟨bc, vals⟩
    · simp [decodeNormal] at h
    · simp only [decodeNormal] at h
      split_ifs at h with h1 h2
      simp only [ne_eq, not_not] at h1 h2
      rcases hr : regsOf vals with _ | out
      · simp [hr] at h
      · simp [hr] at h
        subst h
        exact regs_canonical hfcb h1 h2 hr
  | readFifoQueue p =>
    rcases d with _ | ⟨b1, _ | ⟨b0, _ | ⟨c1, _ | ⟨c0, vals⟩⟩⟩⟩
    all_goals simp only [decodeNormal] at h
    all_goals try contradiction
    split_ifs at h with h1 h2 h3
    simp only [ne_eq, not_not] at h2 h3
    rcases hr : regsOf vals with _ | vs
    · simp [hr] at h
    · simp [hr] at h
      subst h
      have hb := regsOf_bytes hr
      obtain ⟨hl, _⟩ := Interface.regsOf_spec hr
      have hcnt : vs.length = be16 c1 c0 := by omega
      have hbc : 2 + 2 * vs.length = be16 b1 b0 := by omega
      rw [hb]
      have e1 : u16 (2 + 2 * vs.length) = [b1, b0] := by rw [hbc, u16_be16]
      have e2 : u16 vs.length = [c1, c0] := by rw [hcnt, u16_be16]
      simp only [encodeNormal, e1, e2, List.cons_append, List.nil_append]
      rw [hfcb]; rfl
  | canopenGeneralReference x =>
    rcases d with _ | ⟨mei, rest⟩
    · simp [decodeNormal] at h
    · simp only [decodeNormal] at h
      split_ifs at h with hm
      simp only [Except.ok.injEq] at h
      subst h
      simp only [encodeNormal, List.cons_append, List.nil_append]
      rw [hfcb, byte_eq_val mei, hm]; rfl
  | readDeviceIdentification code obj =>
    rcases d with _ | ⟨mei, _ | ⟨c, _ | ⟨conf, _ | ⟨more, _ | ⟨next, _ | ⟨num, objs⟩⟩⟩⟩⟩⟩
    all_goals simp only [decodeNormal] at h
    all_goals try contradiction
    split_ifs at h with h1 h2 h3 h4
    rcases hp : parseObjects num.val objs with _ | os
    · simp [hp] at h
    · simp only [hp] at h
      split_ifs at h with h5 h6 h7 h8 h9
      simp only [Except.ok.injEq] at h
      subst h
      obtain ⟨hobjs, hnum⟩ := parseObjects_bytes_of hp
      simp only [not_or, ne_eq, not_not] at h1 h3
      have emei : mei = Wire.byte 14 := by rw [byte_eq_val mei, h1.1]
      have ec : c = Wire.byte code.toNat := by rw [byte_eq_val c, h1.2]
      have emore : more = Wire.byte (if decide (more.val = 0xFF) = true then 0xFF else 0x00) := by
        rcases h3 with h3 | h3 <;> rw [byte_eq_val more, h3] <;> rfl
      have enum : num = Wire.byte os.length := by rw [byte_eq_val num, hnum]
      simp only [encodeNormal, List.cons_append, List.nil_append, ← hobjs]
      rw [hfcb, emei, ec, ← byte_eq_val conf, ← emore, ← byte_eq_val next, ← enum]
      rfl
  | other fc x =>
    simp only [decodeNormal, Except.ok.injEq] at h
    subst h
    simp only [encodeNormal]
    rw [hfcb]; rfl

/-- A normal response PDU of the TCP subset is the canonical one, whatever
request it answers ([APP] 4.1, 6). -/
theorem decodeResponse_canonical {q : Request} {b : Bytes} {w : NormalResponse}
    (h : decodeResponse q b = .ok (.normal w)) (hw : ∃ r : Spec.NormalResponse, r.toWire = w) :
    b = encodeNormal w := by
  unfold decodeResponse at h
  rcases b with _ | ⟨fcb, d⟩
  · dsimp only at h
    split_ifs at h
  · dsimp only at h
    split_ifs at h
    all_goals first
      | (obtain ⟨w', hw', he⟩ := Except.map_eq_ok.mp h
         cases he
         exact decodeNormal_canonical q fcb d w (by assumption) hw' hw)
      | (split at h <;> (try split_ifs at h) <;> simp at h)

/-! ## Writing a reply that decodes -/

theorem functionCode_lt (q : Spec.Request) (hq : q.Valid) : q.functionCode < 128 := by
  have h := hq.1
  cases q <;> simp only [Spec.Request.functionCode] <;> try omega
  case other fc d =>
    simp only [Spec.Request.FieldsValid, List.mem_cons, List.not_mem_nil, or_false] at h
    omega

/-- The decoder's checks of a Read Device Identification response, as facts
about the response ([APP] 6.21; `decodeNormal`). -/
structure DevIdWire (code : ReadDevIdCode) (obj : Nat) (dr : DevIdResponse) : Prop where
  codeEq : dr.code = code
  conformity : conformityOk dr.conformity = true
  next : dr.nextObjectId < 256
  last : dr.moreFollows = false → dr.nextObjectId = 0
  ids : ∀ o ∈ dr.objects, o.1 < 256
  size : devIdResponseSize dr.objects ≤ maxPduLength
  unreserved : ∀ o ∈ dr.objects, reservedObjectId o.1 = false
  individual : code = .specific →
    dr.moreFollows = false ∧ dr.objects.map Prod.fst = [obj] ∧ 0x80 ≤ dr.conformity
  level : ∀ o ∈ dr.objects, objCategory o.1 ≤ dr.conformity % 0x80 ∧
    (code = .specific ∨ objCategory o.1 ≤ code.level)
  stream : code ≠ .specific →
    dr.objects ≠ [] ∧ (dr.objects.map Prod.fst).Nodup ∧
    (dr.objects.head?.map Prod.fst = some obj ∨
      (2 < obj ∧ dr.objects.head?.map Prod.fst = some 0)) ∧
    (dr.moreFollows = false ∧ dr.objects.head?.map Prod.fst = some 0 →
      ∀ i ∈ [0, 1, 2], i ∈ dr.objects.map Prod.fst) ∧
    (dr.moreFollows = true →
      dr.nextObjectId ∉ dr.objects.map Prod.fst ∧ reservedObjectId dr.nextObjectId = false ∧
      objCategory dr.nextObjectId ≤ min code.level (dr.conformity % 0x80))
  ascii : ∀ o ∈ dr.objects, objectValueOk o = true

/-- The facts a normal reply needs to have its canonical bytes as an
answer to the request ([APP] 4.1, 6). -/
def WireReply : Spec.Request → Spec.NormalResponse → Prop
  | .readCoils _ n, .readCoils bs | .readDiscreteInputs _ n, .readDiscreteInputs bs => bs.length = n
  | .readHoldingRegisters _ n, .readHoldingRegisters vs
  | .readInputRegisters _ n, .readInputRegisters vs
  | .readWriteMultipleRegisters _ n _ _, .readWriteMultipleRegisters vs =>
      vs.length = n ∧ ∀ v ∈ vs, v < 65536
  | .writeSingleCoil a b, .writeSingleCoil a' b' => a = a' ∧ b = b'
  | .writeSingleRegister a v, .writeSingleRegister a' v' => a = a' ∧ v = v'
  | .writeMultipleCoils a vs, .writeMultipleCoils a' n => a = a' ∧ n = vs.length
  | .writeMultipleRegisters a vs, .writeMultipleRegisters a' n => a = a' ∧ n = vs.length
  | .maskWriteRegister a n o, .maskWriteRegister a' n' o' => a = a' ∧ n = n' ∧ o = o'
  | .readFileRecord subs, .readFileRecord gs =>
      List.Forall₂ (fun s g => g.length = s.recordLength ∧ ∀ v ∈ g, v < 65536) subs gs
  | .writeFileRecord subs, .writeFileRecord subs' => subs = subs'
  | .readFifoQueue _, .readFifoQueue vs => vs.length ≤ 31 ∧ ∀ v ∈ vs, v < 65536
  | .canopenGeneralReference _, .canopenGeneralReference d => d.length ≤ 251
  | .readDeviceIdentification code o, .readDeviceIdentification dr => DevIdWire code o dr
  | .other f _, .other f' d => f = f' ∧ d.length ≤ 252
  | _, _ => False

theorem decodeResponse_normal (q : Spec.Request) (hq : q.Valid) (d : Bytes) (w : NormalResponse)
    (hl : d.length + 1 ≤ maxPduLength)
    (hn : decodeNormal q.toWire (Wire.byte q.functionCode :: d) d = .ok w) :
    decodeResponse q.toWire (Wire.byte q.functionCode :: d) = .ok (.normal w) := by
  have hfc := functionCode_lt q hq
  unfold decodeResponse
  rw [decodeRequest_encode q hq]
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons,
    Spec.Request.functionCode_toWire, byte_val_lt (show q.functionCode < 256 by omega), hn,
    Except.map]
  split_ifs with hx
  · exact absurd hx (by omega)
  · rfl

theorem parseFileResps_groups : ∀ (subs : List FileReadSub) (gs : List (List Nat)),
    List.Forall₂ (fun s g => g.length = s.recordLength ∧ ∀ v ∈ g, v < 65536) subs gs →
    (∀ g ∈ gs, 1 + 2 * g.length < 256) →
    parseFileResps subs (gs.flatMap groupBytes) = some gs
  | [], [], _, _ => rfl
  | s :: ss, g :: gs, h, hb => by
    obtain ⟨⟨hl, hv⟩, hrest⟩ := List.forall₂_cons.mp h
    have ih := parseFileResps_groups ss gs hrest (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    have hg : 1 + 2 * s.recordLength < 256 := by rw [← hl]; exact hb g List.mem_cons_self
    have htake : (regsBytes g ++ gs.flatMap groupBytes).take (2 * s.recordLength) = regsBytes g := by
      rw [List.take_left' (by rw [length_regsBytes, hl])]
    have hdrop : (regsBytes g ++ gs.flatMap groupBytes).drop (2 * s.recordLength) =
        gs.flatMap groupBytes := by
      rw [List.drop_left' (by rw [length_regsBytes, hl])]
    have hlen : 2 * s.recordLength ≤ (regsBytes g ++ gs.flatMap groupBytes).length := by
      rw [List.length_append, length_regsBytes, hl]; omega
    simp only [List.flatMap_cons, groupBytes, List.cons_append, List.nil_append, parseFileResps,
      byte_val_lt hg, byte_val_lt (show 6 < 256 by omega), hl, hlen, and_self, ↓reduceIte, htake,
      hdrop, regsOf_regsBytes g hv, ih, Option.map_some]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

theorem parseObjects_objects : ∀ (os : List (Nat × Bytes)),
    (∀ o ∈ os, o.1 < 256 ∧ o.2.length < 256) →
    parseObjects os.length (os.flatMap objectBytes) = some os
  | [], _ => rfl
  | o :: os, h => by
    obtain ⟨h1, h2⟩ := h o List.mem_cons_self
    have ih := parseObjects_objects os (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.flatMap_cons, objectBytes, List.cons_append,
      List.nil_append, parseObjects, byte_val_lt h1, byte_val_lt h2, List.length_append]
    split_ifs with hx
    · exact absurd hx (by simp)
    rw [List.take_left' rfl, List.drop_left' rfl, ih]
    rfl

/-- An echo reply ([APP] 6.5, 6.6, 6.15, 6.16): the request's own bytes. -/
theorem echo_encodes (q : Spec.Request) (hq : q.Valid) (w : NormalResponse)
    (hecho : ∀ fcb d, encodeRequest q.toWire = fcb :: d →
      decodeNormal q.toWire (fcb :: d) d = .ok w) :
    decodeResponse q.toWire (encodeRequest q.toWire) = .ok (.normal w) := by
  have hhead : (encodeRequest q.toWire).head? = some (Wire.byte q.functionCode) := by
    cases q <;> rfl
  have hl := Interface.decodeRequest_length (decodeRequest_encode q hq)
  rcases he : encodeRequest q.toWire with _ | ⟨fcb, d⟩
  · rw [he] at hl; simp at hl
  · rw [he] at hhead hl
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    exact decodeResponse_normal q hq d w (by simpa using hl.2) (hecho _ _ he)

theorem devId_decodes (code : ReadDevIdCode) (obj : Nat) (dr : DevIdResponse)
    (h : DevIdWire code obj dr) :
    decodeNormal (.readDeviceIdentification code obj)
      (encodeNormal (.readDeviceIdentification dr))
      ((encodeNormal (.readDeviceIdentification dr)).drop 1) =
      .ok (.readDeviceIdentification dr) := by
  obtain ⟨hcode, hconf, hnext, hlast, hids, hsize, hres, hind, hlevel, hstream, hascii⟩ := h
  have hconf' : dr.conformity < 256 := by
    simp only [conformityOk, Bool.or_eq_true, decide_eq_true_eq] at hconf
    omega
  have hobj : ∀ o ∈ dr.objects, o.1 < 256 ∧ o.2.length < 256 := by
    intro o ho
    refine ⟨hids o ho, ?_⟩
    have : 2 + o.2.length ≤ (dr.objects.map fun o => 2 + o.2.length).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem ho)
    simp only [devIdResponseSize, maxPduLength] at hsize
    omega
  have hcount : dr.objects.length < 256 := by
    have : 2 * dr.objects.length ≤ (dr.objects.map fun o => 2 + o.2.length).sum := by
      clear hobj hids hres hlevel hascii hstream hind
      induction dr.objects with
      | nil => simp
      | cons o os ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    simp only [devIdResponseSize, maxPduLength] at hsize
    omega
  have hmore : (Wire.byte (if dr.moreFollows then 0xFF else 0x00)).val =
      if dr.moreFollows then 0xFF else 0x00 := by
    split <;> rfl
  have hcodev : (Wire.byte code.toNat).val = code.toNat := by cases code <;> rfl
  subst hcode
  simp only [encodeNormal, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
    decodeNormal, byte_val_lt (show 14 < 256 by omega), hcodev, byte_val_lt hconf',
    byte_val_lt hnext, byte_val_lt hcount, parseObjects_objects _ hobj, hmore]
  have f1 : ¬(14 ≠ 14 ∨ dr.code.toNat ≠ dr.code.toNat) := by simp
  have f2 : ¬(conformityOk dr.conformity = false) := by simp [hconf]
  have f3 : ¬¬((if dr.moreFollows = true then 255 else 0) = 0 ∨
      (if dr.moreFollows = true then 255 else 0) = 255) := by
    cases dr.moreFollows <;> simp
  have f4 : ¬((if dr.moreFollows = true then 255 else 0) = 0 ∧ dr.nextObjectId ≠ 0) := by
    cases hm : dr.moreFollows
    · simp [hlast hm]
    · simp
  have f5 : ¬((dr.objects.any fun o => reservedObjectId o.1) = true) := by
    simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true]
    exact hres
  have f6 : ¬(dr.code = ReadDevIdCode.specific ∧
      ¬((if dr.moreFollows = true then 255 else 0) = 0 ∧
        List.map Prod.fst dr.objects = [obj] ∧ 128 ≤ dr.conformity)) := by
    rintro ⟨hc, hn⟩
    obtain ⟨hm, hidsl, hc8⟩ := hind hc
    exact hn ⟨by simp [hm], hidsl, hc8⟩
  have f7 : ¬¬((dr.objects.all fun o =>
      decide (objCategory o.1 ≤ dr.conformity % 128) &&
        (decide (dr.code = ReadDevIdCode.specific) || decide (objCategory o.1 ≤ dr.code.level))) =
      true) := by
    simp only [not_not, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact hlevel
  have f8 : ¬(dr.code ≠ ReadDevIdCode.specific ∧
      ¬(dr.objects ≠ [] ∧ (List.map Prod.fst dr.objects).Nodup ∧
        (Option.map Prod.fst dr.objects.head? = some obj ∨
          2 < obj ∧ Option.map Prod.fst dr.objects.head? = some 0) ∧
        ((if dr.moreFollows = true then 255 else 0) = 0 ∧
            Option.map Prod.fst dr.objects.head? = some 0 →
          ([0, 1, 2].all fun i => decide (i ∈ List.map Prod.fst dr.objects)) = true) ∧
        ((if dr.moreFollows = true then 255 else 0) = 255 →
          dr.nextObjectId ∉ List.map Prod.fst dr.objects ∧
            reservedObjectId dr.nextObjectId = false ∧
            objCategory dr.nextObjectId ≤ min dr.code.level (dr.conformity % 128)))) := by
    rintro ⟨hc, hn⟩
    obtain ⟨s1, s2, s3, s4, s5⟩ := hstream hc
    refine hn ⟨s1, s2, s3, fun hx => ?_, fun hx => s5 ?_⟩
    · have hm : dr.moreFollows = false := by
        cases hm : dr.moreFollows
        · rfl
        · rw [hm] at hx; simp at hx
      have := s4 ⟨hm, hx.2⟩
      simpa [List.all_eq_true] using this
    · cases hm : dr.moreFollows
      · rw [hm] at hx; simp at hx
      · rfl
  have f9 : ¬(dr.objects.all objectValueOk = false) := by
    simp only [Bool.not_eq_false, List.all_eq_true]
    exact hascii
  simp only [f1, f2, f3, f4, f5, f6, f7, f8, f9, ↓reduceIte]
  cases dr with
  | mk code conformity moreFollows nextObjectId objects =>
    cases moreFollows <;> rfl

/-- A normal reply with these facts has its canonical bytes as an answer to
the request ([APP] 4.1, 6). -/
theorem encodes_normal (q : Spec.Request) (hq : q.Valid) (r : Spec.NormalResponse)
    (hr : WireReply q r) :
    EncodesResponse q.toWire (.normal r.toWire) (encodeNormal r.toWire) := by
  unfold EncodesResponse
  have hv := hq.1
  cases q <;> cases r <;> simp only [WireReply] at hr
  case readCoils.readCoils a n bs =>
    obtain ⟨ha, hn1, hn2⟩ := hv
    subst hr
    have hc : ceil8 bs.length < 256 := by simp only [ceil8]; omega
    have e : encodeNormal (Spec.NormalResponse.readCoils bs).toWire =
        Wire.byte (Spec.Request.readCoils a bs.length).functionCode ::
          (Wire.byte (ceil8 bs.length) :: packBits bs) := rfl
    rw [e]
    apply decodeResponse_normal _ hq
    · simp only [List.length_cons, length_packBits, maxPduLength, ceil8]; omega
    · simp only [Spec.Request.toWire, decodeNormal, byte_val_lt hc, length_packBits, ne_eq,
        not_true_eq_false, ↓reduceIte, paddingZero_pack, Bool.true_eq_false, take_unpack_pack,
        Spec.NormalResponse.toWire]
  case readDiscreteInputs.readDiscreteInputs a n bs =>
    obtain ⟨ha, hn1, hn2⟩ := hv
    subst hr
    have hc : ceil8 bs.length < 256 := by simp only [ceil8]; omega
    have e : encodeNormal (Spec.NormalResponse.readDiscreteInputs bs).toWire =
        Wire.byte (Spec.Request.readDiscreteInputs a bs.length).functionCode ::
          (Wire.byte (ceil8 bs.length) :: packBits bs) := rfl
    rw [e]
    apply decodeResponse_normal _ hq
    · simp only [List.length_cons, length_packBits, maxPduLength, ceil8]; omega
    · simp only [Spec.Request.toWire, decodeNormal, byte_val_lt hc, length_packBits, ne_eq,
        not_true_eq_false, ↓reduceIte, paddingZero_pack, Bool.true_eq_false, take_unpack_pack,
        Spec.NormalResponse.toWire]
  case readHoldingRegisters.readHoldingRegisters a n vs =>
    obtain ⟨ha, hn1, hn2⟩ := hv
    obtain ⟨hl, hvs⟩ := hr
    subst hl
    have e : encodeNormal (Spec.NormalResponse.readHoldingRegisters vs).toWire =
        Wire.byte (Spec.Request.readHoldingRegisters a vs.length).functionCode ::
          (Wire.byte (2 * vs.length) :: regsBytes vs) := rfl
    rw [e]
    apply decodeResponse_normal _ hq
    · simp only [List.length_cons, length_regsBytes, maxPduLength]; omega
    · simp only [Spec.Request.toWire, decodeNormal, byte_val_lt (show 2 * vs.length < 256 by omega),
        length_regsBytes, ne_eq, not_true_eq_false, ↓reduceIte, regsOf_regsBytes vs hvs,
        Spec.NormalResponse.toWire]
  case readInputRegisters.readInputRegisters a n vs =>
    obtain ⟨ha, hn1, hn2⟩ := hv
    obtain ⟨hl, hvs⟩ := hr
    subst hl
    have e : encodeNormal (Spec.NormalResponse.readInputRegisters vs).toWire =
        Wire.byte (Spec.Request.readInputRegisters a vs.length).functionCode ::
          (Wire.byte (2 * vs.length) :: regsBytes vs) := rfl
    rw [e]
    apply decodeResponse_normal _ hq
    · simp only [List.length_cons, length_regsBytes, maxPduLength]; omega
    · simp only [Spec.Request.toWire, decodeNormal, byte_val_lt (show 2 * vs.length < 256 by omega),
        length_regsBytes, ne_eq, not_true_eq_false, ↓reduceIte, regsOf_regsBytes vs hvs,
        Spec.NormalResponse.toWire]
  case readWriteMultipleRegisters.readWriteMultipleRegisters rs rq ws wv vs =>
    obtain ⟨hrs, hrq1, hrq2, -⟩ := hv
    obtain ⟨hl, hvs⟩ := hr
    subst hl
    have e : encodeNormal (Spec.NormalResponse.readWriteMultipleRegisters vs).toWire =
        Wire.byte (Spec.Request.readWriteMultipleRegisters rs vs.length ws wv).functionCode ::
          (Wire.byte (2 * vs.length) :: regsBytes vs) := rfl
    rw [e]
    apply decodeResponse_normal _ hq
    · simp only [List.length_cons, length_regsBytes, maxPduLength]; omega
    · simp only [Spec.Request.toWire, decodeNormal, byte_val_lt (show 2 * vs.length < 256 by omega),
        length_regsBytes, ne_eq, not_true_eq_false, ↓reduceIte, regsOf_regsBytes vs hvs,
        Spec.NormalResponse.toWire]
  case writeSingleCoil.writeSingleCoil a b a' b' =>
    obtain ⟨rfl, rfl⟩ := hr
    exact echo_encodes (.writeSingleCoil a b) hq _ (fun fcb d he => by
      simp only [Spec.Request.toWire, decodeNormal, ← he, ↓reduceIte, Spec.NormalResponse.toWire])
  case writeSingleRegister.writeSingleRegister a v a' v' =>
    obtain ⟨rfl, rfl⟩ := hr
    exact echo_encodes (.writeSingleRegister a v) hq _ (fun fcb d he => by
      simp only [Spec.Request.toWire, decodeNormal, ← he, ↓reduceIte, Spec.NormalResponse.toWire])
  case writeFileRecord.writeFileRecord subs subs' =>
    subst hr
    exact echo_encodes (.writeFileRecord subs) hq _ (fun fcb d he => by
      simp only [Spec.Request.toWire, decodeNormal, ← he, ↓reduceIte, Spec.NormalResponse.toWire])
  case maskWriteRegister.maskWriteRegister a n o a' n' o' =>
    obtain ⟨rfl, rfl, rfl⟩ := hr
    exact echo_encodes (.maskWriteRegister a n o) hq _ (fun fcb d he => by
      simp only [Spec.Request.toWire, decodeNormal, ← he, ↓reduceIte, Spec.NormalResponse.toWire])
  case writeMultipleCoils.writeMultipleCoils a vs a' n =>
    obtain ⟨ha, hn1, hn2⟩ := hv
    obtain ⟨rfl, rfl⟩ := hr
    have e : encodeNormal (Spec.NormalResponse.writeMultipleCoils a vs.length).toWire =
        Wire.byte (Spec.Request.writeMultipleCoils a vs).functionCode ::
          [Wire.byte (a / 256), Wire.byte a, Wire.byte (vs.length / 256), Wire.byte vs.length] := by
      simp [encodeNormal, Spec.NormalResponse.toWire, u16_eq, Spec.Request.functionCode]
    rw [e]
    apply decodeResponse_normal _ hq
    · simp [maxPduLength]
    · simp only [Spec.Request.toWire, decodeNormal, be16_bytes ha,
        be16_bytes (show vs.length < 65536 by omega), and_self, ↓reduceIte,
        Spec.NormalResponse.toWire]
  case writeMultipleRegisters.writeMultipleRegisters a vs a' n =>
    obtain ⟨ha, hn1, hn2, -⟩ := hv
    obtain ⟨rfl, rfl⟩ := hr
    have e : encodeNormal (Spec.NormalResponse.writeMultipleRegisters a vs.length).toWire =
        Wire.byte (Spec.Request.writeMultipleRegisters a vs).functionCode ::
          [Wire.byte (a / 256), Wire.byte a, Wire.byte (vs.length / 256), Wire.byte vs.length] := by
      simp [encodeNormal, Spec.NormalResponse.toWire, u16_eq, Spec.Request.functionCode]
    rw [e]
    apply decodeResponse_normal _ hq
    · simp [maxPduLength]
    · simp only [Spec.Request.toWire, decodeNormal, be16_bytes ha,
        be16_bytes (show vs.length < 65536 by omega), and_self, ↓reduceIte,
        Spec.NormalResponse.toWire]
  case readFileRecord.readFileRecord subs gs =>
    obtain ⟨-, -, hsize, -⟩ := hv
    have hsum : (gs.flatMap groupBytes).length =
        (subs.map (fun s => 2 + 2 * s.recordLength)).sum := by
      clear hsize hq
      induction hr with
      | nil => rfl
      | cons hsg _ ih =>
        simp only [List.flatMap_cons, List.length_append, groupBytes, List.length_cons,
          List.length_nil, length_regsBytes, List.map_cons, List.sum_cons, ih, hsg.1]
    have hb : ∀ g ∈ gs, 1 + 2 * g.length < 256 := by
      intro g hg
      have hle : (groupBytes g).length ≤ (gs.flatMap groupBytes).length := by
        rw [List.length_flatMap]
        exact List.le_sum_of_mem (List.mem_map_of_mem hg)
      simp only [groupBytes, List.length_append, List.length_cons, List.length_nil,
        length_regsBytes] at hle
      omega
    have e : encodeNormal (Spec.NormalResponse.readFileRecord gs).toWire =
        Wire.byte (Spec.Request.readFileRecord subs).functionCode ::
          (Wire.byte (gs.flatMap groupBytes).length :: gs.flatMap groupBytes) := rfl
    rw [e]
    apply decodeResponse_normal _ hq
    · simp only [List.length_cons, hsum, maxPduLength]; omega
    · simp only [Spec.Request.toWire, decodeNormal,
        byte_val_lt (show (gs.flatMap groupBytes).length < 256 by omega), ne_eq,
        not_true_eq_false, ↓reduceIte, parseFileResps_groups subs gs hr hb,
        Spec.NormalResponse.toWire]
      split_ifs with hx
      · exact absurd hx (by omega)
      · rfl
  case readFifoQueue.readFifoQueue p vs =>
    obtain ⟨hl, hvs⟩ := hr
    have e : encodeNormal (Spec.NormalResponse.readFifoQueue vs).toWire =
        Wire.byte (Spec.Request.readFifoQueue p).functionCode ::
          (Wire.byte ((2 + 2 * vs.length) / 256) :: Wire.byte (2 + 2 * vs.length) ::
            Wire.byte (vs.length / 256) :: Wire.byte vs.length :: regsBytes vs) := by
      simp [encodeNormal, Spec.NormalResponse.toWire, u16_eq, Spec.Request.functionCode]
    rw [e]
    apply decodeResponse_normal _ hq
    · simp only [List.length_cons, length_regsBytes, maxPduLength]; omega
    · simp only [Spec.Request.toWire, decodeNormal,
        be16_bytes (show 2 + 2 * vs.length < 65536 by omega),
        be16_bytes (show vs.length < 65536 by omega), length_regsBytes, ne_eq, not_true_eq_false,
        ↓reduceIte, regsOf_regsBytes vs hvs, Spec.NormalResponse.toWire]
      split_ifs with hx
      · exact absurd hx (by omega)
      · rfl
  case canopenGeneralReference.canopenGeneralReference x d =>
    have e : encodeNormal (Spec.NormalResponse.canopenGeneralReference d).toWire =
        Wire.byte (Spec.Request.canopenGeneralReference x).functionCode ::
          (Wire.byte 13 :: d) := rfl
    rw [e]
    apply decodeResponse_normal _ hq
    · simp only [List.length_cons, maxPduLength]; omega
    · simp only [Spec.Request.toWire, decodeNormal, byte_val_lt (show 13 < 256 by omega),
        ↓reduceIte, Spec.NormalResponse.toWire]
  case readDeviceIdentification.readDeviceIdentification code obj dr =>
    have hlen : (dr.objects.flatMap objectBytes).length =
        (dr.objects.map fun o => 2 + o.2.length).sum := by
      rw [List.length_flatMap]
      congr 1
      apply List.map_congr_left
      intro o _
      simp only [objectBytes, List.length_append, List.length_cons, List.length_nil]
    have hsz := hr.size
    have e : encodeNormal (Spec.NormalResponse.readDeviceIdentification dr).toWire =
        Wire.byte (Spec.Request.readDeviceIdentification code obj).functionCode ::
          (encodeNormal (.readDeviceIdentification dr)).drop 1 := rfl
    rw [e]
    apply decodeResponse_normal _ hq
    · simp only [encodeNormal, List.cons_append, List.nil_append, List.drop_succ_cons,
        List.drop_zero, List.length_cons, hlen]
      simp only [devIdResponseSize, maxPduLength] at hsz ⊢
      omega
    · exact devId_decodes code obj dr hr
  case other.other fc x fc' d =>
    obtain ⟨rfl, hd⟩ := hr
    have e : encodeNormal (Spec.NormalResponse.other fc d).toWire =
        Wire.byte (Spec.Request.other fc x).functionCode :: d := rfl
    rw [e]
    apply decodeResponse_normal _ hq
    · simp only [maxPduLength]; omega
    · rfl

/-- A reply with these facts has one PDU that answers every request it can
answer: the shape of `Spec.Interface.OutboundPdu` for a normal response
([APP] 4.1, 6). -/
theorem canonical_answers (q : Spec.Request) (hq : q.Valid) (r : Spec.NormalResponse)
    (hr : WireReply q r) :
    (∃ q', EncodesResponse q' (.normal r.toWire) (encodeNormal r.toWire)) ∧
    ∀ q', (∃ b', EncodesResponse q' (.normal r.toWire) b') →
      EncodesResponse q' (.normal r.toWire) (encodeNormal r.toWire) := by
  refine ⟨⟨q.toWire, encodes_normal q hq r hr⟩, fun q' ⟨b', hb'⟩ => ?_⟩
  have := decodeResponse_canonical hb' ⟨r, rfl⟩
  rw [← this]
  exact hb'

/-- The review's witness ([APP] 4.1): a private function reply carries at most
252 data octets. With 252 it has bytes; with 253 it has none, for any request. -/
theorem other_252 (fc : Nat) (x d : Bytes) (hq : (Spec.Request.other fc x).Valid)
    (hd : d.length = 252) :
    EncodesResponse (Spec.Request.other fc x).toWire (.normal (.other fc d))
      (encodeNormal (.other fc d)) :=
  encodes_normal _ hq (.other fc d) ⟨rfl, by omega⟩

theorem other_253 (fc : Nat) (d : Bytes) (hd : d.length = 253) (q : Request) (b : Bytes) :
    ¬EncodesResponse q (.normal (.other fc d)) b := by
  intro h
  have hl := (Interface.decodeResponse_length h).2
  have := decodeResponse_canonical h ⟨.other fc d, rfl⟩
  subst this
  simp only [encodeNormal, List.length_cons, hd, maxPduLength] at hl
  omega

#print axioms decodeRequest_encode
#print axioms encodeRequest_padding
#print axioms decodeResponse_canonical
#print axioms encodes_normal
#print axioms canonical_answers
#print axioms other_252
#print axioms other_253
end Modbus.RoundTrip
