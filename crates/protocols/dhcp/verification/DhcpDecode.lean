import DhcpDecode.Areas

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_dhcp CodecInputProofs DhcpArea DhcpSpecFacts DhcpRead
open DhcpValues

namespace DhcpDecode

/-! ## Option 53 -/

theorem kind_spec (j : dhcp.Joined) (o : Option Dhcp.Bytes) (hc : Canon j o) :
    ∃ r, dhcp.kind j = ok r ∧
      match r with
      | .Ok k => ∃ v, o = some v ∧
          Dhcp.Kind.messageType.decode v = some (.messageType (typeOf k))
      | .Err .NoMessageType => o = none
      | .Err .BadMessageType => ∃ v, o = some v ∧
          ∀ t, Dhcp.Kind.messageType.decode v ≠ some (.messageType t)
      | .Err _ => False := by
  unfold dhcp.kind
  cases o with
  | none =>
    have : j.seen = false := by simpa using hc.1
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, trivial⟩
  | some v =>
    have hs : j.seen = true := by simpa using hc.1
    simp only [hs, ↓reduceIte, octet_spec, bind_ok, octet_canon j v hc]
    by_cases h1 : v.length = 1
    · simp only [h1, ↓reduceIte]
      obtain ⟨r, hr, hrv⟩ := of_spec (toW (Dhcp.byteAt v 0))
      rw [hr, bind_ok]
      have hdec : Dhcp.Kind.messageType.decode v =
          (Dhcp.MessageType.ofCode (Dhcp.byteAt v 0).toNat).map Dhcp.Value.messageType := by
        simp [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, h1]
      have hval : (toW (Dhcp.byteAt v 0)).val = (Dhcp.byteAt v 0).toNat := rfl
      rw [hval] at hrv
      cases r with
      | none =>
        refine ⟨_, rfl, v, rfl, fun t ht => ?_⟩
        rw [hdec, ← hrv] at ht
        simp at ht
      | some k =>
        refine ⟨_, rfl, v, rfl, ?_⟩
        rw [hdec, ← hrv]
        rfl
    · simp only [h1, ↓reduceIte]
      refine ⟨_, rfl, v, rfl, fun t ht => ?_⟩
      simp [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, h1] at ht

#print axioms kind_spec

/-! ## The message a reading means -/

/-- Every option instance of a payload with overload `ov`, in the order of
interpretation (RFC 2131 §4.1, RFC 3396 §5): the options field, then
'file' and 'sname' when they hold options. -/
def instsR (b : Dhcp.Bytes) (ov : Option Dhcp.Overload) : List (UInt8 × Dhcp.Bytes) :=
  (Dhcp.scan (b.drop (Dhcp.optionsOffset + 4))).insts ++
    (if Dhcp.usesFile ov then (Dhcp.scan (Dhcp.slice b Dhcp.fileOffset 128)).insts else []) ++
    (if Dhcp.usesSname ov then (Dhcp.scan (Dhcp.slice b Dhcp.snameOffset 64)).insts else [])

theorem scanOverloaded_insts {a : Dhcp.Area} {r : Dhcp.Reject} {bytes : Dhcp.Bytes}
    {fs : Dhcp.AreaScan} (h : Dhcp.scanOverloaded a r bytes = .ok fs) :
    fs.insts = (Dhcp.scan bytes).insts := by
  unfold Dhcp.scanOverloaded at h
  cases hst : (Dhcp.scan bytes).stop <;> simp [hst] at h <;> rw [← h]

theorem instsOf_eq (b : Dhcp.Bytes) (ov : Option Dhcp.Overload) (fs ss : Dhcp.AreaScan)
    (ha : AreasOk b ov fs ss) : instsOf b fs ss = instsR b ov := by
  have hf := ha.file
  have hs := ha.sname
  unfold FileIs at hf
  unfold SnameIs at hs
  unfold instsOf instsR
  by_cases hu : Dhcp.usesFile ov = true <;> by_cases hv : Dhcp.usesSname ov = true <;>
    simp only [hu, hv, Bool.false_eq_true, ↓reduceIte] at hf hs ⊢ <;>
    (try rw [scanOverloaded_insts hf]) <;> (try rw [scanOverloaded_insts hs]) <;>
    (try rw [hf]) <;> (try rw [hs])

/-- The spec's meaning of a translated reading of payload `b`: the fixed
fields the translation read, and the spec's own 'chaddr', 'sname', 'file'
and options for the overload it found. Proofs compare against it; the
decoder returns `readingOf`, which takes those values from the translation. -/
def messageOf (b : Dhcp.Bytes) (m : dhcp.Message) : Dhcp.Message where
  op := if m.header.op = 1#u8 then .bootRequest else .bootReply
  htype := ofW m.header.htype
  hlen := ofW m.header.hlen
  hops := ofW m.header.hops
  xid := UInt32.ofNat m.header.xid.val
  secs := UInt16.ofNat m.header.secs.val
  broadcast := decide (32768 ≤ m.header.flags.val)
  reservedFlags := UInt16.ofNat (m.header.flags.val % 32768)
  ciaddr := UInt32.ofNat m.header.ciaddr.val
  yiaddr := UInt32.ofNat m.header.yiaddr.val
  siaddr := UInt32.ofNat m.header.siaddr.val
  giaddr := UInt32.ofNat m.header.giaddr.val
  chaddr := Dhcp.slice b 28 16
  sname := if Dhcp.usesSname (ovOf m.overload) then .options
    else (Dhcp.textField .sname (Dhcp.slice b Dhcp.snameOffset 64)).1
  file := if Dhcp.usesFile (ovOf m.overload) then .options
    else (Dhcp.textField .file (Dhcp.slice b Dhcp.fileOffset 128)).1
  opts := Dhcp.collect (instsR b (ovOf m.overload))

theorem beNat2 (a b : U8) : Wire.beNat [a, b] = a.val * 256 + b.val := by
  simp [Wire.beNat]

theorem beNat4 (a b c d : U8) :
    Wire.beNat [a, b, c, d] = (a.val * 256 + b.val) * 65536 + (c.val * 256 + d.val) := by
  simp [Wire.beNat]; omega

theorem mk_ofW (x : U8) : (⟨(ofW x).toBitVec⟩ : U8) = x := rfl

theorem word32_wire (sl : Slice U8) (i : Nat) (h : i + 3 < sl.val.length) :
    Dhcp.word32 (wire sl) i = UInt32.ofNat (w32 sl.val i) := by
  simp only [Dhcp.word32, Dhcp.be32, byteAt_wire sl i (by omega), byteAt_wire sl (i + 1) (by omega),
    byteAt_wire sl (i + 2) (by omega), byteAt_wire sl (i + 3) (by omega), List.map_cons, List.map_nil,
    mk_ofW, beNat4]
  apply congrArg
  unfold w32 w16
  rw [getD_eq _ i (by omega), getD_eq _ (i + 1) (by omega), getD_eq _ (i + 2) (by omega),
    getD_eq _ (i + 2 + 1) (by omega)]

theorem be16_wire (sl : Slice U8) (i : Nat) (h : i + 1 < sl.val.length) :
    Dhcp.be16 (Dhcp.byteAt (wire sl) i) (Dhcp.byteAt (wire sl) (i + 1)) =
      UInt16.ofNat (w16 sl.val i) := by
  simp only [Dhcp.be16, byteAt_wire sl i (by omega), byteAt_wire sl (i + 1) (by omega),
    List.map_cons, List.map_nil, mk_ofW, beNat2]
  apply congrArg
  unfold w16
  rw [getD_eq _ i (by omega), getD_eq _ (i + 1) (by omega)]

theorem msgOf_eq (sl : Slice U8) (hl : 240 ≤ sl.val.length) (m : dhcp.Message)
    (hh : HeaderIs sl.val m.header) :
    msgOf (wire sl) (opOf (wire sl)) (ovOf m.overload) (instsR (wire sl) (ovOf m.overload)) =
      messageOf (wire sl) m := by
  have b0 := byteAt_wire sl 0 (by omega)
  have b1 := byteAt_wire sl 1 (by omega)
  have b2 := byteAt_wire sl 2 (by omega)
  have b3 := byteAt_wire sl 3 (by omega)
  have b10 := byteAt_wire sl 10 (by omega)
  have b11 := byteAt_wire sl 11 (by omega)
  have g0 := getD_eq sl.val 0 (by omega)
  have g1 := getD_eq sl.val 1 (by omega)
  have g2 := getD_eq sl.val 2 (by omega)
  have g3 := getD_eq sl.val 3 (by omega)
  have g10 := getD_eq sl.val 10 (by omega)
  have g11 := getD_eq sl.val 11 (by omega)
  have l10 := u8_lt sl.val[10]
  have l11 := u8_lt sl.val[11]
  have hfl := hh.flags
  simp only [w16, g10, g11] at hfl
  simp only [msgOf, messageOf, opOf, b0, b1, b2, b3, b10, b11, hh.op, hh.htype, hh.hlen,
    hh.hops, g0, g1, g2, g3, ofW_toNat, word32_wire sl 4 (by omega), word32_wire sl 12 (by omega),
    word32_wire sl 16 (by omega), word32_wire sl 20 (by omega), word32_wire sl 24 (by omega),
    be16_wire sl 8 (by omega), hh.xid, hh.secs, hh.ciaddr, hh.yiaddr, hh.siaddr, hh.giaddr, hfl]
  congr 1
  · by_cases h : sl.val[0].val = 1
    · have : sl.val[0] = 1#u8 := UScalar.eq_of_val_eq (by simpa using h)
      simp [this]
    · have : sl.val[0] ≠ 1#u8 := fun h' => h (by rw [h']; rfl)
      simp [h, this]
  · simp only [decide_eq_decide]; omega
  · congr 1; omega


/-! ## The values, from the translation -/

theorem area_options (sl : Slice U8) :
    area sl.val 240 sl.val.length = (wire sl).drop (Dhcp.optionsOffset + 4) := by
  simp [area, List.slice, wire, Dhcp.optionsOffset, List.map_drop]

theorem area_field (sl : Slice U8) (off len : Nat) :
    area sl.val off (off + len) = Dhcp.slice (wire sl) off len := by
  simp [area, List.slice, wire, Dhcp.slice, List.map_take, List.map_drop]

/-- Every option instance, as the three areas the translation gathers. -/
theorem instsR_areas (sl : Slice U8) (ov : Option Dhcp.Overload) :
    instsR (wire sl) ov =
      (Dhcp.scan (area sl.val 240 sl.val.length)).insts ++
        fieldInsts (Dhcp.usesFile ov) sl.val 108 236 ++
        fieldInsts (Dhcp.usesSname ov) sl.val 44 108 := by
  unfold instsR fieldInsts
  rw [area_options, area_field sl 108 128, area_field sl 44 64]
  rfl

/-- The translated `option`, on a payload long enough to be a message and
an output as long as the payload: it returns, the value always fits, and it
is the spec's joined value of the code (`collect`, RFC 3396 §7) over every
option area in the order of interpretation (RFC 2131 §4.1). -/
theorem option_spec (sl : Slice U8) (ov : dhcp.Overload) (code : U8) (out : Slice U8)
    (hl : 240 ≤ sl.val.length) (hroom : sl.val.length ≤ out.val.length) :
    ∃ r out', dhcp.option sl ov code out = ok (r, out') ∧ out'.val.length = out.val.length ∧
      match r with
      | .Absent => Dhcp.collect (instsR (wire sl) (ovOf ov)) (ofW code) = none
      | .Held n => n.val ≤ out'.val.length ∧ Dhcp.collect (instsR (wire sl) (ovOf ov)) (ofW code) =
          some ((out'.val.take n.val).map ofW)
      | .NoRoom => False := by
  unfold dhcp.option
  have hlen : (Slice.len sl).val = sl.val.length := by simp
  have hshort : ¬ Slice.len sl < dhcp.MIN_MESSAGE := by
    intro h
    have := (UScalar.lt_equiv _ _).mp h
    rw [min_val, hlen] at this
    omega
  simp only [hshort, ↓reduceIte]
  have h0 : Holds dhcp.Gathered.NONE out none :=
    ⟨by simp [dhcp.Gathered.NONE], by simp [dhcp.Gathered.NONE],
      by simp [dhcp.Gathered.NONE], by simp [dhcp.Gathered.NONE]⟩
  obtain ⟨f1, o1, hg1, hl1, hh1⟩ := gather_spec sl dhcp.MIN_MESSAGE (Slice.len sl) code out
    dhcp.Gathered.NONE none (by rw [min_val, hlen]; omega) (by rw [hlen]) h0
    (by rw [min_val, hlen]; simp; omega)
  rw [min_val, hlen, joinO_none_left] at hh1
  have b1 := field_length true sl.val 240 sl.val.length (ofW code) (le_refl _)
  simp only [fieldInsts, ↓reduceIte] at b1
  obtain ⟨f2, o2, hg2, hl2, hh2⟩ := gather_field_spec sl (Dhcp.usesFile (ovOf ov)) dhcp.FILE_AT
    dhcp.OPTIONS_AT code o1 f1 _ (by rw [file_val, options_val]; omega)
    (by rw [options_val]; omega) hh1 (by rw [file_val, options_val, hl1]; omega)
  rw [file_val, options_val] at hh2
  have b2 := field_length (Dhcp.usesFile (ovOf ov)) sl.val 108 236 (ofW code) (by omega)
  obtain ⟨f3, o3, hg3, hl3, hh3⟩ := gather_field_spec sl (Dhcp.usesSname (ovOf ov)) dhcp.SNAME_AT
    dhcp.FILE_AT code o2 f2 _ (by rw [sname_val, file_val]; omega)
    (by rw [file_val]; omega) hh2
    (by rw [sname_val, file_val, hl2, hl1, joinO_getD, List.length_append]; omega)
  rw [sname_val, file_val, ← collect_append, ← collect_append, ← instsR_areas] at hh3
  refine ⟨if f3.seen then (if f3.fits then .Held f3.len else .NoRoom) else .Absent, o3, ?_,
    by rw [hl3, hl2, hl1], ?_⟩
  · cases hs : f3.seen <;> cases hf : f3.fits <;>
      simp [hg1, file_spec, hg2, sname_spec, hg3, hs, hf]
  · rw [hh3.fits, hh3.seen]
    cases hc : Dhcp.collect (instsR (wire sl) (ovOf ov)) (ofW code) with
    | none => simp
    | some v =>
      have hv := hh3.value
      rw [hc] at hv
      simp only [Option.isSome_some, ↓reduceIte, hv, Option.getD_some, and_true]
      exact hh3.room

#print axioms option_spec

/-- The translated `option` returns on every payload, overload, code and
output: it never panics, whatever the output's length. -/
theorem option_returns (sl : Slice U8) (ov : dhcp.Overload) (code : U8) (out : Slice U8) :
    ∃ r out', dhcp.option sl ov code out = ok (r, out') := by
  unfold dhcp.option
  have hlen : (Slice.len sl).val = sl.val.length := by simp
  by_cases hshort : Slice.len sl < dhcp.MIN_MESSAGE
  · exact ⟨.Absent, out, by simp [hshort]⟩
  have hl : 240 ≤ sl.val.length := by
    have : ¬ (Slice.len sl).val < dhcp.MIN_MESSAGE.val :=
      fun h => hshort ((UScalar.lt_equiv _ _).mpr h)
    rw [min_val, hlen] at this
    omega
  obtain ⟨f1, o1, hg1, -⟩ := gather_loop_returns sl (Slice.len sl) code (by rw [hlen]) _
    dhcp.MIN_MESSAGE out dhcp.Gathered.NONE (le_refl _)
  obtain ⟨f2, o2, hg2⟩ := gather_field_returns sl (Dhcp.usesFile (ovOf ov)) dhcp.FILE_AT dhcp.OPTIONS_AT
    code o1 f1 (by rw [options_val]; omega)
  obtain ⟨f3, o3, hg3⟩ := gather_field_returns sl (Dhcp.usesSname (ovOf ov)) dhcp.SNAME_AT dhcp.FILE_AT
    code o2 f2 (by rw [file_val]; omega)
  have hg1' : dhcp.gather sl dhcp.MIN_MESSAGE (Slice.len sl) code out dhcp.Gathered.NONE =
      ok (f1, o1) := hg1
  refine ⟨if f3.seen then (if f3.fits then .Held f3.len else .NoRoom) else .Absent, o3, ?_⟩
  cases hs : f3.seen <;> cases hf : f3.fits <;>
    simp [hshort, hg1', file_spec, hg2, sname_spec, hg3, hs, hf]

#print axioms option_returns

/-- The output option values are read into: as long as the payload, so
every value fits (`option_spec`). -/
def roomFor (sl : Slice U8) : Slice U8 :=
  Slice.from (List.replicate sl.val.length 0#u8) (by simp)

theorem roomFor_length (sl : Slice U8) : (roomFor sl).val.length = sl.val.length := by
  simp [roomFor]

/-- The octets a translated call returned. -/
def octets (r : Result (Slice U8)) : Dhcp.Bytes :=
  match r.match with
  | .ok s => s.val.map ofW
  | _ => []

/-- The flag a translated call returned. -/
def flagOf (r : Result Bool) : Bool :=
  match r.match with
  | .ok b => b
  | _ => false

/-- The value a translated `option` call returned: the octets it wrote. -/
def valueOf (r : Result (dhcp.Value × Slice U8)) : Option Dhcp.Bytes :=
  match r.match with
  | .ok (.Held n, out) => some ((out.val.take n.val).map ofW)
  | _ => none

/-- The message a translated reading `m` of the payload `sl` is: the fixed
fields `decode` returned, 'chaddr', 'sname' and 'file' as the translated
`chaddr`, `sname` and `file` return them, and each option's value as the
translated `option` returns it. -/
def readingOf (sl : Slice U8) (m : dhcp.Message) : Dhcp.Message where
  op := if m.header.op = 1#u8 then .bootRequest else .bootReply
  htype := ofW m.header.htype
  hlen := ofW m.header.hlen
  hops := ofW m.header.hops
  xid := UInt32.ofNat m.header.xid.val
  secs := UInt16.ofNat m.header.secs.val
  broadcast := decide (32768 ≤ m.header.flags.val)
  reservedFlags := UInt16.ofNat (m.header.flags.val % 32768)
  ciaddr := UInt32.ofNat m.header.ciaddr.val
  yiaddr := UInt32.ofNat m.header.yiaddr.val
  siaddr := UInt32.ofNat m.header.siaddr.val
  giaddr := UInt32.ofNat m.header.giaddr.val
  chaddr := octets (dhcp.chaddr sl)
  sname := if flagOf (dhcp.Overload.sname m.overload) then .options
    else .text (octets (dhcp.sname sl))
  file := if flagOf (dhcp.Overload.file m.overload) then .options
    else .text (octets (dhcp.file sl))
  opts := fun c => valueOf (dhcp.option sl m.overload (toW c) (roomFor sl))

/-- What the translation returns for a payload long enough to be a message
is the spec's meaning of it: 'chaddr', the text of 'sname' and 'file', and
the joined value of every option code. -/
theorem readingOf_eq (sl : Slice U8) (hl : 240 ≤ sl.val.length) (m : dhcp.Message) :
    readingOf sl m = messageOf (wire sl) m := by
  have h1 : octets (dhcp.chaddr sl) = Dhcp.slice (wire sl) 28 16 := by
    obtain ⟨s, hs, hv⟩ := chaddr_spec sl (by omega)
    simp only [octets, hs]
    exact hv
  have h2 : (if flagOf (dhcp.Overload.sname m.overload) then Dhcp.FieldContent.options
      else .text (octets (dhcp.sname sl))) =
      (if Dhcp.usesSname (ovOf m.overload) then Dhcp.FieldContent.options
        else (Dhcp.textField .sname (Dhcp.slice (wire sl) Dhcp.snameOffset 64)).1) := by
    obtain ⟨s, hs, hv⟩ := text_spec sl dhcp.SNAME_AT dhcp.FILE_AT
      (by rw [sname_val, file_val]; omega) (by rw [file_val]; omega)
    rw [sname_val, file_val, area_field sl 44 64] at hv
    have ht : dhcp.sname sl = ok s := hs
    simp [sname_spec, ht, flagOf, octets, hv, Dhcp.textField, Dhcp.snameOffset]
  have h3 : (if flagOf (dhcp.Overload.file m.overload) then Dhcp.FieldContent.options
      else .text (octets (dhcp.file sl))) =
      (if Dhcp.usesFile (ovOf m.overload) then Dhcp.FieldContent.options
        else (Dhcp.textField .file (Dhcp.slice (wire sl) Dhcp.fileOffset 128)).1) := by
    obtain ⟨s, hs, hv⟩ := text_spec sl dhcp.FILE_AT dhcp.OPTIONS_AT
      (by rw [file_val, options_val]; omega) (by rw [options_val]; omega)
    rw [file_val, options_val, area_field sl 108 128] at hv
    have ht : dhcp.file sl = ok s := hs
    simp [file_spec, ht, flagOf, octets, hv, Dhcp.textField, Dhcp.fileOffset]
  have h4 : (fun c => valueOf (dhcp.option sl m.overload (toW c) (roomFor sl))) =
      Dhcp.collect (instsR (wire sl) (ovOf m.overload)) := by
    funext c
    obtain ⟨r, out', hr, -, hv⟩ := option_spec sl m.overload (toW c) (roomFor sl) hl
      (by rw [roomFor_length])
    rw [ofW_toW] at hv
    cases r with
    | Absent => simp [valueOf, hr, hv]
    | Held n => simp [valueOf, hr, hv]
    | NoRoom => exact absurd hv id
  simp only [readingOf, messageOf, h1, h2, h3, h4]

#print axioms readingOf_eq

/-! ## The decoder -/

theorem msgType_of (m : Dhcp.Message) (v : Dhcp.Bytes) (t : Dhcp.MessageType)
    (hv : m.opts 53 = some v) (hd : Dhcp.Kind.messageType.decode v = some (.messageType t)) :
    m.msgType = some t := by
  simp [Dhcp.Message.msgType, Dhcp.Message.value, hv, Dhcp.kindOf, hd]

/-- The translated `decode`, on every payload: it returns, and its answer
is the spec's reading (the message, its type) or the spec's rejection. -/
theorem decode_spec (sl : Slice U8) :
    ∃ r, dhcp.decode sl = ok r ∧
      match r with
      | .Ok m => ∃ rd, Dhcp.decode (wire sl) = .ok rd ∧ rd.msg = messageOf (wire sl) m ∧
          rd.msg.msgType = some (typeOf m.kind)
      | .Err e => Dhcp.decode (wire sl) = .error (rejectOf e) := by
  unfold dhcp.decode
  obtain ⟨r1, hr1, hv1⟩ := fixed_spec sl
  rw [hr1, bind_ok]
  cases r1 with
  | Err e =>
    simp only [Library.result_branch_err, bind_ok, Library.result_residual_same]
    exact ⟨_, rfl, hv1⟩
  | Ok hd =>
    obtain ⟨hf, hh⟩ := hv1
    have hl : 240 ≤ sl.val.length := by
      have := hf.long; simp [wire_length, Dhcp.optionsOffset] at this; omega
    simp only [Library.result_branch_ok, bind_ok]
    obtain ⟨r2, hr2, hv2⟩ := areas_spec sl hf
    rw [hr2, bind_ok]
    cases r2 with
    | Err e =>
      simp only [Library.result_branch_err, bind_ok, Library.result_residual_same]
      exact ⟨_, rfl, hv2⟩
    | Ok p =>
      obtain ⟨o, j⟩ := p
      obtain ⟨fs, ss, ha, h52, hcj⟩ := hv2
      simp only [Library.result_branch_ok, bind_ok]
      obtain ⟨r3, hr3, hv3⟩ := kind_spec j _ hcj
      simp only [uncurry, hr3, bind_ok]
      cases r3 with
      | Ok k =>
        simp only [Library.result_branch_ok, bind_ok]
        obtain ⟨v, hv, hdec⟩ := hv3
        obtain ⟨rd, hrd, hmsg⟩ := decode_ok _ hf _ fs ss ha h52 v hv _ hdec
        refine ⟨_, rfl, rd, hrd, ?_, ?_⟩
        · rw [hmsg, instsOf_eq _ _ _ _ ha]
          exact msgOf_eq sl hl ⟨hd, o, k⟩ hh
        · apply msgType_of _ v _ _ hdec
          rw [hmsg]
          exact hv
      | Err e =>
        simp only [Library.result_branch_err, bind_ok, Library.result_residual_same]
        refine ⟨_, rfl, ?_⟩
        cases e with
        | NoMessageType => exact decode_noType _ hf _ fs ss ha h52 hv3
        | BadMessageType =>
          obtain ⟨v, hv, hdec⟩ := hv3
          exact decode_badType _ hf _ fs ss ha h52 v hv hdec
        | _ => exact absurd hv3 id

#print axioms decode_spec

/-- A wire octet list as a slice, for payloads a slice can hold. -/
def sliceOf (b : Dhcp.Bytes) (h : b.length ≤ Usize.max) : Slice U8 :=
  Slice.from (b.map toW) (by simp; scalar_tac)

theorem wire_sliceOf (b : Dhcp.Bytes) (h : b.length ≤ Usize.max) : wire (sliceOf b h) = b := by
  simp [wire, sliceOf]
  conv_rhs => rw [← List.map_id b]
  apply List.map_congr_left
  intro x _
  rfl

/-- The decoder: the translated `decode`, on a payload a slice holds, with
'chaddr', 'sname', 'file' and every option value from the translated
`chaddr`, `sname`, `file` and `option` (`readingOf`); a payload longer than
any slice is longer than 65507 octets, so too long. -/
def decoder : Dhcp.Bytes → Except Dhcp.DecodeError Dhcp.Message := fun b =>
  if h : b.length ≤ Usize.max then
    match (dhcp.decode (sliceOf b h)).match with
    | .ok (.Ok m) => .ok (readingOf (sliceOf b h) m)
    | .ok (.Err e) => .error (.reject (rejectOf e))
    | _ => .error (.reject .tooLong)
  else .error (.reject .tooLong)

/-- The decoder's answer for a translated result. -/
def outcome (sl : Slice U8) : core.result.Result dhcp.Message dhcp.Reject →
    Except Dhcp.DecodeError Dhcp.Message
  | .Ok m => .ok (readingOf sl m)
  | .Err e => .error (.reject (rejectOf e))

/-- The `decoder` obligation of `CodecObligations` (`DecoderCorrect`,
Part 1): on every payload the translated decoder accepts only with the
RFC reading, and rejects only an unreadable payload, naming a rule it
breaks. -/
theorem decoder_correct : Dhcp.DecoderCorrect decoder := by
  intro b
  by_cases hb : b.length ≤ Usize.max
  · obtain ⟨r, hr, hv⟩ := decode_spec (sliceOf b hb)
    rw [wire_sliceOf] at hv
    have hd : decoder b = outcome (sliceOf b hb) r := by
      simp only [decoder, hb, ↓reduceDIte, hr]
      cases r <;> simp [outcome]
    rw [hd]
    cases r with
    | Ok m =>
      obtain ⟨rd, hrd, hmsg, -⟩ := hv
      have hlong : 240 ≤ b.length := by
        by_contra hs
        rw [decode_tooShort b (by simp [Dhcp.optionsOffset]; omega)] at hrd
        cases hrd
      have hread := readingOf_eq (sliceOf b hb) (by
        have := congrArg List.length (wire_sliceOf b hb)
        rw [wire_length] at this
        omega) m
      rw [wire_sliceOf] at hread
      exact ⟨rd, hrd, by rw [hmsg]; exact hread.symm⟩
    | Err e =>
      exact ⟨fun rd h => (by rw [hv] at h; cases h), decode_error_violates b _ hv⟩
  · have hlong : 65507 < b.length := by
      have : 65507 < Usize.max := by scalar_tac
      omega
    have h1 : ¬ b.length < Dhcp.optionsOffset + 4 := by simp [Dhcp.optionsOffset]; omega
    have hdl := decode_tooLong b h1 hlong
    have hd : decoder b = .error (.reject .tooLong) := by
      simp only [decoder, hb, ↓reduceDIte]
    rw [hd]
    exact ⟨fun rd h => (by rw [hdl] at h; cases h), hlong⟩

#print axioms decoder_correct

/-- The engine cannot represent an opcode that contradicts the message
type. Check direction on the translated reading before projecting it. -/
def checkedDecoder : Dhcp.Bytes → Except Dhcp.DecodeError Dhcp.Message := fun b =>
  match decoder b with
  | .ok m => if DhcpDirection.directionOk m then .ok m else .error (.deviation .opMismatch)
  | .error e => .error e

theorem checkedDecoder_correct : Dhcp.DecoderCorrect checkedDecoder := by
  intro b
  have correct := decoder_correct b
  unfold checkedDecoder
  cases hd : decoder b with
  | error e => simpa only [hd] using correct
  | ok m =>
    rw [hd] at correct
    obtain ⟨rd, read, same⟩ := correct
    by_cases direction : DhcpDirection.directionOk m = true
    · simp only [direction, ↓reduceIte]
      exact ⟨rd, read, same⟩
    · simp only [direction]
      refine ⟨rd, read, ?_⟩
      by_contra absent
      exact direction (by rw [← same]; exact (DhcpDirection.decode_direction read).mp absent)

theorem checkedDecoder_deliverable {b : Dhcp.Bytes} {m : Dhcp.Message}
    (accepted : checkedDecoder b = .ok m) :
    ∃ rd, Dhcp.decode b = .ok rd ∧ rd.msg = m ∧ .opMismatch ∉ rd.deviations := by
  unfold checkedDecoder at accepted
  cases hd : decoder b with
  | error e => simp only [hd, reduceCtorEq] at accepted
  | ok w =>
    simp only [hd] at accepted
    split at accepted
    next direction =>
      simp only [Except.ok.injEq] at accepted
      subst w
      have correct := decoder_correct b
      rw [hd] at correct
      obtain ⟨rd, read, same⟩ := correct
      exact ⟨rd, read, same, (DhcpDirection.decode_direction read).mpr (by rw [same]; exact direction)⟩
    next => cases accepted

#print axioms checkedDecoder_correct
#print axioms checkedDecoder_deliverable

theorem decode_overload (sl : Slice U8) (m : dhcp.Message) (hd : dhcp.decode sl = ok (.Ok m)) :
    FixedOk (wire sl) ∧ OptionsOk (wire sl) (ovOf m.overload) := by
  unfold dhcp.decode at hd
  obtain ⟨r1, hr1, hv1⟩ := fixed_spec sl
  rw [hr1, bind_ok] at hd
  cases r1 with
  | Err e =>
    simp only [Library.result_branch_err, bind_ok, Library.result_residual_same,
      Result.ok.injEq, reduceCtorEq] at hd
  | Ok hdr =>
    obtain ⟨hf, -⟩ := hv1
    simp only [Library.result_branch_ok, bind_ok] at hd
    obtain ⟨r2, hr2, hv2⟩ := areas_spec sl hf
    rw [hr2, bind_ok] at hd
    cases r2 with
    | Err e =>
      simp only [Library.result_branch_err, bind_ok, Library.result_residual_same,
        Result.ok.injEq, reduceCtorEq] at hd
    | Ok p =>
      obtain ⟨o, j⟩ := p
      obtain ⟨fs, ss, ha, -, hcj⟩ := hv2
      simp only [Library.result_branch_ok, bind_ok] at hd
      obtain ⟨r3, hr3, -⟩ := kind_spec j _ hcj
      simp only [uncurry, hr3, bind_ok] at hd
      cases r3 with
      | Err e =>
        simp only [Library.result_branch_err, bind_ok, Library.result_residual_same,
          Result.ok.injEq, reduceCtorEq] at hd
      | Ok k =>
        simp only [Library.result_branch_ok, bind_ok, Result.ok.injEq,
          core.result.Result.Ok.injEq] at hd
        subst hd
        exact ⟨hf, ha.options⟩

end DhcpDecode
