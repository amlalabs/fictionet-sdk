import DhcpClientRetry
import DhcpIndex

/-! # Reading a received message

What the client reads from a received message, against the spec's
reading of its payload.

* `msgOf`: the spec message a received message stands for, the
  protocol's reading of its payload (`DhcpDecode.messageOf`) projected by
  `ofWire`. `Decoded` says the stored reading is the translated decoder's
  reading of the payload; then `msgOf_eq` gives every field `ofWire`
  reads, so the transaction identifier, offered address and type are the
  stored header's (`msgOf_xid`, `msgOf_yiaddr`, `msgOf_type`).
* `client_locate_spec`, `word_spec`, `duration_option_spec`: an option
  read through the client's index is the spec's joined value of the code
  (`Dhcp.collect`, RFC 3396 section 7), and a four-octet option is
  `Message.addrOpt` / `Message.durationOpt` (RFC 2132 sections 9.2 and
  9.7). Each keeps every field but the scratch buffer, whose length it
  keeps.

`AsBytes` names what is assumed of the caller's buffer type: its
`AsRef<[u8]>` returns, and reads a buffer as `bytes`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

/-- The spec's reading of a received message, read through the caller's
`AsRef<[u8]>` (`bytes`). Every message the client takes decoded, so its
type is valid and `ofWire` has a value (`msgOf_wire`); the fallback is
never reached. -/
def msgOf {B : Type} (bytes : B → Slice U8) (r : Received B) : DhcpEngineSpec.Message :=
  match DhcpEngineSpec.Interface.ofWire
      (DhcpDecode.messageOf (DhcpDecode.wire (bytes r.payload)) r.reading) with
  | some m => m
  | none => { msgType := .discover, htype := 0, hwAddr := [], xid := 0 }

/-- The protocol message a received message's payload is. -/
def wireOf {B : Type} (bytes : B → Slice U8) (m : Received B) : Dhcp.Message :=
  DhcpDecode.messageOf (DhcpDecode.wire (bytes m.payload)) m.reading

/-- Every option instance of a received message's payload, in the order of
interpretation (RFC 2131 section 4.1, RFC 3396 section 5). -/
def instsOf {B : Type} (bytes : B → Slice U8) (m : Received B) : List (UInt8 × Dhcp.Bytes) :=
  DhcpDecode.instsR (DhcpDecode.wire (bytes m.payload)) (DhcpDecode.ovOf m.reading.overload)

/-- The caller's `AsRef<[u8]>` returns, and reads a buffer as `bytes`. -/
def AsBytes {B : Type} (inst : core.convert.AsRef B (Slice U8)) (bytes : B → Slice U8) : Prop :=
  ∀ p, inst.as_ref p = ok (bytes p)

/-- The stored reading is the translated decoder's reading of the payload. -/
def Decoded {B : Type} (bytes : B → Slice U8) (m : Received B) : Prop :=
  fictionet_proto_dhcp.dhcp.decode (bytes m.payload) = ok (.Ok m.reading)

/-! ## The message a decoded payload is -/

section Msg

variable {B : Type} {bytes : B → Slice U8} {m : Received B}

theorem decoded_wire (h : Decoded bytes m) :
    ∃ rd, Dhcp.decode (DhcpDecode.wire (bytes m.payload)) = .ok rd ∧ rd.msg = wireOf bytes m ∧
      (wireOf bytes m).msgType = some (DhcpDecode.typeOf m.reading.kind) := by
  obtain ⟨r, hr, hv⟩ := DhcpDecode.decode_spec (bytes m.payload)
  rw [h] at hr
  simp only [ok.injEq] at hr
  subst hr
  obtain ⟨rd, h1, h2, h3⟩ := hv
  refine ⟨rd, h1, h2, ?_⟩
  show (DhcpDecode.messageOf _ _).msgType = _
  rw [← h2]
  exact h3

theorem decode_length {b : Dhcp.Bytes} {rd : Dhcp.Reading} (h : Dhcp.decode b = .ok rd) :
    240 ≤ b.length ∧ b.length ≤ 65507 := by
  by_cases h1 : b.length < Dhcp.optionsOffset + 4
  · unfold Dhcp.decode at h
    simp [h1] at h
    cases h
  by_cases h2 : 65507 < b.length
  · unfold Dhcp.decode at h
    simp [h1, h2] at h
    cases h
  simp only [Dhcp.optionsOffset] at h1
  omega

/-- A decoded payload is a message's size. -/
theorem decoded_length (h : Decoded bytes m) :
    240 ≤ (bytes m.payload).val.length ∧ (bytes m.payload).val.length ≤ 65507 := by
  obtain ⟨rd, hd, -⟩ := decoded_wire h
  have := decode_length hd
  rwa [DhcpDecode.wire_length] at this

theorem msgOf_wire (h : Decoded bytes m) :
    DhcpEngineSpec.Interface.ofWire (wireOf bytes m) = some (msgOf bytes m) := by
  obtain ⟨_, _, _, ht⟩ := decoded_wire h
  unfold msgOf
  split
  · next x hx => exact hx
  · next hx =>
    change DhcpEngineSpec.Interface.ofWire (wireOf bytes m) = none at hx
    rw [DhcpEngineSpec.Interface.ofWire, ht] at hx
    simp at hx

/-- The spec message of a decoded message: every field `ofWire` reads. -/
theorem msgOf_eq (h : Decoded bytes m) :
    msgOf bytes m =
      let w := wireOf bytes m
      { msgType := DhcpDecode.typeOf m.reading.kind
        htype := w.htype
        hwAddr := w.hwAddr
        xid := w.xid
        secs := w.secs
        broadcast := w.broadcast
        ciaddr := w.ciaddr
        yiaddr := w.yiaddr
        siaddr := w.siaddr
        giaddr := w.giaddr
        serverId := w.serverId
        requestedIp := w.requestedIp
        leaseTime := w.durationOpt 51
        renewalTime := w.durationOpt 58
        rebindingTime := w.durationOpt 59
        clientId := w.opts 61
        prl := w.prl
        maximumSize := w.u16Opt 57
        vendorClass := w.opts 60
        parameters := DhcpEngineSpec.Interface.parametersOfWire w
        serverName := DhcpEngineSpec.Interface.fieldText w.sname
        bootFile := DhcpEngineSpec.Interface.fieldText w.file
        diagnostic := match w.value 56 with
          | some (.text s) => some s
          | _ => none } := by
  obtain ⟨_, _, _, ht⟩ := decoded_wire h
  have hw := msgOf_wire h
  rw [DhcpEngineSpec.Interface.ofWire, ht] at hw
  exact (Option.some.inj hw).symm

theorem msgOf_xid (h : Decoded bytes m) : (msgOf bytes m).xid = w32 m.reading.header.xid := by
  rw [msgOf_eq h]; rfl

theorem msgOf_yiaddr (h : Decoded bytes m) :
    (msgOf bytes m).yiaddr = w32 m.reading.header.yiaddr := by
  rw [msgOf_eq h]; rfl

theorem msgOf_type (h : Decoded bytes m) :
    (msgOf bytes m).msgType = DhcpDecode.typeOf m.reading.kind := by
  rw [msgOf_eq h]

theorem msgOf_serverId (h : Decoded bytes m) :
    (msgOf bytes m).serverId = (wireOf bytes m).addrOpt 54 := by
  rw [msgOf_eq h]; rfl

theorem msgOf_leaseTime (h : Decoded bytes m) :
    (msgOf bytes m).leaseTime = (wireOf bytes m).durationOpt 51 := by
  rw [msgOf_eq h]

theorem msgOf_parameters (h : Decoded bytes m) :
    (msgOf bytes m).parameters = DhcpEngineSpec.Interface.parametersOfWire (wireOf bytes m) := by
  rw [msgOf_eq h]

theorem wireOf_opts (m : Received B) : (wireOf bytes m).opts = Dhcp.collect (instsOf bytes m) :=
  rfl

end Msg

/-! ## Four-octet values -/

/-- A four-octet value as `Message.addrOpt` reads one: none unless the
joined value has exactly four octets. -/
def wordOf : Option Dhcp.Bytes → Option UInt32
  | some v => if v.length = 4 then some (Dhcp.word32 v 0) else none
  | none => none

theorem addrOpt_wordOf (w : Dhcp.Message) (c : UInt8) (hk : Dhcp.kindOf c = some .addr) :
    w.addrOpt c = wordOf (w.opts c) := by
  unfold Dhcp.Message.addrOpt Dhcp.Message.value
  cases ho : w.opts c with
  | none => simp [wordOf]
  | some v =>
    simp only [hk, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, wordOf]
    by_cases h4 : v.length = 4 <;> simp [h4]

theorem durationOpt_wordOf (w : Dhcp.Message) (c : UInt8) (hk : Dhcp.kindOf c = some .duration) :
    w.durationOpt c = (wordOf (w.opts c)).map Dhcp.Duration.ofWord := by
  unfold Dhcp.Message.durationOpt Dhcp.Message.value
  cases ho : w.opts c with
  | none => simp [wordOf]
  | some v =>
    simp only [hk, Dhcp.Kind.decode, Dhcp.Kind.lengthOk, wordOf]
    by_cases h4 : v.length = 4 <;> simp [h4]

theorem values_be16_eq (v : Slice U8) (a : Usize) :
    values.be16 v a = fictionet_proto_dhcp.dhcp.be16 v a := by
  unfold values.be16 fictionet_proto_dhcp.dhcp.be16
  rfl

theorem values_be32_eq (v : Slice U8) (a : Usize) :
    values.be32 v a = fictionet_proto_dhcp.dhcp.be32 v a := by
  unfold values.be32 fictionet_proto_dhcp.dhcp.be32
  simp only [values_be16_eq]

theorem w32_slice (l : List U8) (a : Nat) :
    DhcpDecode.w32 (l.slice a (a + 4)) 0 = DhcpDecode.w32 l a := by
  unfold DhcpDecode.w32 DhcpDecode.w16
  simp [List.slice, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem w32_take (l : List U8) (n : Nat) (h : 4 ≤ n) :
    DhcpDecode.w32 (l.take n) 0 = DhcpDecode.w32 l 0 := by
  unfold DhcpDecode.w32 DhcpDecode.w16
  simp [List.getD_eq_getElem?_getD, show 0 < n by omega, show 1 < n by omega,
    show 2 < n by omega, show 3 < n by omega]

theorem word32_map (l : List U8) (hl : l.length ≤ Usize.max) (h : 4 ≤ l.length) :
    Dhcp.word32 (l.map DhcpRead.ofW) 0 = UInt32.ofNat (DhcpDecode.w32 l 0) := by
  have := DhcpDecode.word32_wire (Slice.from l hl) 0 (by simp; omega)
  simpa [DhcpDecode.wire] using this

/-! ## Reads through the index -/

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {bytes : B → Slice U8}

/-- The index and scratch buffer can read `m`: the payload is a message's
size, the scratch buffer holds it, and the index is the payload's. -/
structure Reads (s : Client B OFFERS OUT) (bytes : B → Slice U8) (m : Received B) : Prop where
  long : 240 ≤ (bytes m.payload).val.length
  room : (bytes m.payload).val.length ≤ s.scratch.val.length
  index : DhcpIndex.Indexes s.index (bytes m.payload).val (instsOf bytes m)

/-- Only the scratch buffer changed, and it is as long as before. -/
theorem Reads.scratch {s : Client B OFFERS OUT} {m : Received B} (h : Reads s bytes m)
    (sc : alloc.vec.Vec U8) (hl : sc.val.length = s.scratch.val.length) :
    Reads { s with scratch := sc } bytes m :=
  ⟨h.long, by simpa [hl] using h.room, h.index⟩

/-- `locate`: the spec's joined value of `code` (RFC 3396 section 7). -/
theorem client_locate_spec (hb : AsBytes inst bytes) (s : Client B OFFERS OUT)
    (m : Received B) (code : U8) (hr : Reads s bytes m) :
    ∃ r sc, Client.locate inst cl s m code = ok (r, { s with scratch := sc }) ∧
      sc.val.length = s.scratch.val.length ∧
      match r with
      | .Absent => Dhcp.collect (instsOf bytes m) (DhcpRead.ofW code) = none
      | .At pos n => pos.val + n.val ≤ (bytes m.payload).val.length ∧
          Dhcp.collect (instsOf bytes m) (DhcpRead.ofW code) =
            some (DhcpValues.area (bytes m.payload).val pos.val (pos.val + n.val))
      | .Held n => n.val ≤ sc.val.length ∧ Dhcp.collect (instsOf bytes m) (DhcpRead.ofW code) =
          some ((sc.val.take n.val).map DhcpRead.ofW)
      | .NoRoom => False := by
  unfold Client.locate
  rw [DhcpIndex.has_spec]
  simp only [bind_ok]
  by_cases hz : s.index.count.val[code.val]! = 0#u8
  · have hf : fictionet_proto_dhcp.dhcp.Index.has s.index code = ok false := by
      rw [DhcpIndex.has_spec]; simp [hz]
    have hfz : (s.index.count.val[code.val]! != 0#u8) = false := by simp [hz]
    refine ⟨.Absent, s.scratch, ?_, rfl, ?_⟩
    · simp only [hfz, Bool.false_eq_true, ↓reduceIte]
    · exact DhcpIndex.has_false (bytes m.payload) m.reading.overload s.index code hr.index hf
  · have ht : (s.index.count.val[code.val]! != 0#u8) = true := by simpa using hz
    obtain ⟨r, out', hloc, hlen, hv⟩ := DhcpIndex.locate_spec (bytes m.payload)
      m.reading.overload s.index code s.scratch.slice hr.long hr.room hr.index
    refine ⟨r, { slice := out' }, ?_, hlen, hv⟩
    rw [ite_eq_left ht]
    simp [hb m.payload, lift, alloc.vec.Vec.deref_mut, hloc]

/-- `word`: a four-octet option's value (`Message.addrOpt`). -/
theorem word_spec (hb : AsBytes inst bytes) (s : Client B OFFERS OUT) (m : Received B)
    (code : U8) (hr : Reads s bytes m) :
    ∃ w sc, Client.word inst cl s m code = ok (w, { s with scratch := sc }) ∧
      sc.val.length = s.scratch.val.length ∧
      w.map w32 = wordOf (Dhcp.collect (instsOf bytes m) (DhcpRead.ofW code)) := by
  obtain ⟨r, sc, hloc, hlen, hv⟩ := client_locate_spec (cl := cl) hb s m code hr
  unfold Client.word
  rw [hloc, bind_ok]
  cases r with
  | Absent => exact ⟨none, sc, rfl, hlen, by rw [hv]; rfl⟩
  | At pos n =>
    obtain ⟨hfit, hc⟩ := hv
    have hal := DhcpValues.area_length (bytes m.payload).val pos.val (pos.val + n.val) hfit
    by_cases hn : n.val = 4
    · obtain ⟨w, hw, hwv⟩ := DhcpDecode.be32_spec (bytes m.payload) pos (by omega)
      refine ⟨some w, sc, ?_, hlen, ?_⟩
      · simp [hn, hb m.payload, values_be32_eq, hw]
      · rw [hc]
        have hl4 : (DhcpValues.area (bytes m.payload).val pos.val (pos.val + n.val)).length = 4 := by
          rw [hal]; omega
        simp only [wordOf, hl4, ↓reduceIte, Option.map_some, Option.some.injEq]
        have hsl := DhcpValues.slice_length (bytes m.payload).val pos.val (pos.val + 4) (by omega)
        rw [hn, DhcpValues.area, word32_map _ (by rw [hsl]; scalar_tac) (by rw [hsl]; omega),
          w32_slice _ _, ← hwv]
        rfl
    · refine ⟨none, sc, ?_, hlen, ?_⟩
      · simp
      · rw [hc]
        have hl4 : (DhcpValues.area (bytes m.payload).val pos.val (pos.val + n.val)).length ≠ 4 := by
          rw [hal]; omega
        simp [wordOf, hl4]
  | Held n =>
    have hsl : 240 ≤ sc.val.length := by rw [hlen]; exact le_trans hr.long hr.room
    have hd : (alloc.vec.Vec.deref sc).val = sc.val := by
      simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
    by_cases hn : n.val = 4
    · obtain ⟨w, hw, hwv⟩ := DhcpDecode.be32_spec (alloc.vec.Vec.deref sc) 0#usize
        (by rw [hd]; simp; omega)
      refine ⟨some w, sc, ?_, hlen, ?_⟩
      · simp [hn, values_be32_eq, hw]
      · rw [hv.2]
        have hl4 : (List.map DhcpRead.ofW (List.take n.val sc.val)).length = 4 := by
          simp; omega
        simp only [wordOf, hl4, ↓reduceIte, Option.map_some, Option.some.injEq]
        have hwv' : w.val = DhcpDecode.w32 sc.val 0 := by rw [hwv, hd]; rfl
        rw [word32_map _ (by simp) (by simp; omega), w32_take _ _ (by omega), ← hwv']
        rfl
    · refine ⟨none, sc, ?_, hlen, ?_⟩
      · simp
      · rw [hv.2]
        have hl4 : (List.map DhcpRead.ofW (List.take n.val sc.val)).length ≠ 4 := by
          simp; omega
        simp only [wordOf, hl4, ↓reduceIte]
        rfl
  | NoRoom => exact hv.elim

/-- `duration_option`: a lease duration option (`Message.durationOpt`). -/
theorem duration_option_spec (hb : AsBytes inst bytes) (s : Client B OFFERS OUT)
    (m : Received B) (code : U8) (hr : Reads s bytes m) :
    ∃ d sc, Client.duration_option inst cl s m code = ok (d, { s with scratch := sc }) ∧
      sc.val.length = s.scratch.val.length ∧
      d.map dur = (wordOf (Dhcp.collect (instsOf bytes m) (DhcpRead.ofW code))).map
        Dhcp.Duration.ofWord := by
  obtain ⟨w, sc, hw, hlen, hwv⟩ := word_spec (cl := cl) hb s m code hr
  unfold Client.duration_option
  rw [hw, bind_ok]
  cases w with
  | none => exact ⟨none, sc, rfl, hlen, by rw [← hwv]; rfl⟩
  | some x =>
    refine ⟨some (if x = 4294967295#u32 then .Infinity else .Seconds x), sc, ?_, hlen, ?_⟩
    · simp only [duration_of]
      by_cases hx : x = 4294967295#u32 <;> simp [hx]
    · rw [← hwv]
      simp only [Option.map_some, Dhcp.Duration.ofWord, Option.some.injEq]
      by_cases hx : x = 4294967295#u32
      · simp [hx, dur]; rfl
      · have : w32 x ≠ 0xFFFFFFFF := by
          intro e
          apply hx
          have := (w32_eq_iff x 4294967295#u32).mp (by rw [e]; rfl)
          exact this
        simp [hx, dur]
        simp only [this, ↓reduceIte, w32_toNat]

end Client

end DhcpClient

#print axioms DhcpClient.msgOf_eq
#print axioms DhcpClient.client_locate_spec
#print axioms DhcpClient.word_spec
#print axioms DhcpClient.duration_option_spec
