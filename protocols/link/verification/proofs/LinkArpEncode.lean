import LinkArpHeader
import LinkWire

open Aeneas Aeneas.Std Result
open fictionet_codec fictionet_proto_link CodecInputProofs Wire CodecMeaning

namespace LinkArpEncode

local notation "HeaderLayout" =>
  arp.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe1SeqPutUintBe1PutUintBe2Flaw

abbrev PutHeader := parse.Seq (emit.PutUint parse.Be 2#usize)
  (parse.Seq (emit.PutUint parse.Be 2#usize)
    (parse.Seq (emit.PutUint parse.Be 1#usize)
      (parse.Seq (emit.PutUint parse.Be 1#usize) (emit.PutUint parse.Be 2#usize))))

abbrev PutPacket := parse.Seq PutHeader
  (parse.Seq emit.PutBytes (parse.Seq emit.PutBytes (parse.Seq emit.PutBytes emit.PutBytes)))

def packetEmitter : emit.Emit PutPacket :=
  parse.Seq.Insts.Fictionet_codecEmitEmit (HeaderLayout).emitEmitInst
    (parse.Seq.Insts.Fictionet_codecEmitEmit emit.PutBytes.Insts.Fictionet_codecEmitEmit
      (parse.Seq.Insts.Fictionet_codecEmitEmit emit.PutBytes.Insts.Fictionet_codecEmitEmit
        (parse.Seq.Insts.Fictionet_codecEmitEmit emit.PutBytes.Insts.Fictionet_codecEmitEmit
          emit.PutBytes.Insts.Fictionet_codecEmitEmit)))

def requestOf (r : arp.Request) : Link.Arp.Packet :=
  { hrd := r.hardware.val, pro := r.protocol.val, op := r.operation.val,
    sha := r.sender_hardware.val.map Link.ofWire,
    spa := r.sender_protocol.val.map Link.ofWire,
    tha := r.target_hardware.val.map Link.ofWire,
    tpa := r.target_protocol.val.map Link.ofWire }

theorem valid_lengths (r : arp.Request) : Link.Arp.WellFormed (requestOf r) ↔
    r.target_hardware.val.length = r.sender_hardware.val.length ∧
    r.target_protocol.val.length = r.sender_protocol.val.length ∧
    r.sender_hardware.val.length < 256 ∧ r.sender_protocol.val.length < 256 := by
  have hh : r.hardware.val < 65536 := by scalar_tac
  have hp : r.protocol.val < 65536 := by scalar_tac
  have ho : r.operation.val < 65536 := by scalar_tac
  simp [Link.Arp.WellFormed, requestOf, hh, hp, ho]

theorem encode_valid (r : arp.Request) (hv : Link.Arp.WellFormed (requestOf r)) :
    ∃ e, arp.encode r = ok (some e) ∧
      Writes packetEmitter e ((Link.Arp.bytes (requestOf r)).map Link.toWire) := by
  obtain ⟨hh, hp, hl, pl⟩ := (valid_lengths r).mp hv
  let fixed : arp.Header := ⟨r.hardware, r.protocol,
    UScalar.cast .U8 (Slice.len r.sender_hardware),
    UScalar.cast .U8 (Slice.len r.sender_protocol), r.operation⟩
  obtain ⟨e, he, hw⟩ := LinkArpHeader.header_emitter fixed (Array.to_slice (Aeneas.Std.Array.empty U8))
  have he' : arp.Header.Insts.Fictionet_codecLayoutLayoutAHeaderFlawRecordHeaderFlawSeenPartsSeqPutUintBe2SeqPutUintBe2SeqPutUintBe1SeqPutUintBe1PutUintBe2Flaw.emitter fixed (Array.to_slice (Aeneas.Std.Array.empty U8)) = ok (.Ok e) := he
  dsimp only [fixed] at he'
  let sh : emit.PutBytes := ⟨r.sender_hardware⟩
  let sp : emit.PutBytes := ⟨r.sender_protocol⟩
  let th : emit.PutBytes := ⟨r.target_hardware⟩
  let tp : emit.PutBytes := ⟨r.target_protocol⟩
  have hsh := putBytes_writes r.sender_hardware sh (putBytes_new _)
  have hsp := putBytes_writes r.sender_protocol sp (putBytes_new _)
  have hth := putBytes_writes r.target_hardware th (putBytes_new _)
  have htp := putBytes_writes r.target_protocol tp (putBytes_new _)
  obtain ⟨tail, htail⟩ : ∃ tail, parse.Seq.new th tp = ok tail := ⟨_, seq_new _ _⟩
  obtain ⟨middle, hmiddle⟩ : ∃ middle, parse.Seq.new sp tail = ok middle := ⟨_, seq_new _ _⟩
  obtain ⟨addresses, haddresses⟩ : ∃ addresses, parse.Seq.new sh middle = ok addresses :=
    ⟨_, seq_new _ _⟩
  obtain ⟨all, hall⟩ : ∃ all, parse.Seq.new e addresses = ok all := ⟨_, seq_new _ _⟩
  refine ⟨all, ?_, ?_⟩
  · simp only [arp.encode, lift, bind_ok]
    have hhh : Slice.len r.target_hardware = Slice.len r.sender_hardware :=
      UScalar.eq_of_val_eq (by simpa using hh)
    have hpp : Slice.len r.target_protocol = Slice.len r.sender_protocol :=
      UScalar.eq_of_val_eq (by simpa using hp)
    have hhl : ¬ Slice.len r.sender_hardware ≥ 256#usize := by scalar_tac
    have hpl : ¬ Slice.len r.sender_protocol ≥ 256#usize := by scalar_tac
    simp only [hhh, hpp, bne_self_eq_false, Bool.false_eq_true, hhl, hpl, ↓reduceIte, he', bind_ok,
      show emit.PutBytes.new r.sender_hardware = ok sh from putBytes_new _,
      show emit.PutBytes.new r.sender_protocol = ok sp from putBytes_new _,
      show emit.PutBytes.new r.target_hardware = ok th from putBytes_new _,
      show emit.PutBytes.new r.target_protocol = ok tp from putBytes_new _,
      htail, hmiddle, haddresses, hall]
  · have hwrites := seq_writes _ _ hw
      (seq_writes _ _ hsh (seq_writes _ _ hsp (seq_writes _ _ hth htp tail htail)
        middle hmiddle) addresses haddresses) all hall
    have hfhl : fixed.hardware_len.val = r.sender_hardware.val.length := by
      simp [fixed, Nat.mod_eq_of_lt hl]
    have hfpl : fixed.protocol_len.val = r.sender_protocol.val.length := by
      simp [fixed, Nat.mod_eq_of_lt pl]
    have hbytes : LinkArpHeader.headerBytes fixed ++
        (r.sender_hardware.val ++ (r.sender_protocol.val ++
          (r.target_hardware.val ++ r.target_protocol.val))) =
        (Link.Arp.bytes (requestOf r)).map Link.toWire := by
      rw [LinkWire.arp_bytes]
      simp [LinkArpHeader.headerBytes, requestOf, hfhl, hfpl, fixed,
        List.map_map, Function.comp_def, List.append_assoc]
    rw [hbytes] at hwrites
    exact hwrites

#print axioms encode_valid

theorem encode_invalid (r : arp.Request) (hv : ¬ Link.Arp.WellFormed (requestOf r)) :
    arp.encode r = ok none := by
  unfold arp.encode
  simp only [lift, bind_ok]
  split
  · rfl
  · rename_i hh
    split
    · rfl
    · rename_i hp
      split
      · rfl
      · rename_i hl
        split
        · rfl
        · rename_i pl
          exfalso
          apply hv
          apply (valid_lengths r).mpr
          have hh' : r.sender_hardware.val.length = r.target_hardware.val.length := by simpa using hh
          have hp' : r.sender_protocol.val.length = r.target_protocol.val.length := by simpa using hp
          refine ⟨?_, ?_, ?_, ?_⟩
          · exact hh'.symm
          · exact hp'.symm
          · scalar_tac
          · scalar_tac

theorem encode_refines (r : arp.Request) :
    ∃ out, arp.encode r = ok out ∧ match out with
      | none => ¬ Link.Arp.WellFormed (requestOf r)
      | some e => Link.Arp.WellFormed (requestOf r) ∧
          Writes packetEmitter e ((Link.Arp.bytes (requestOf r)).map Link.toWire) := by
  by_cases hv : Link.Arp.WellFormed (requestOf r)
  · obtain ⟨e, he, hw⟩ := encode_valid r hv
    exact ⟨some e, he, hv, hw⟩
  · exact ⟨none, encode_invalid r hv, hv⟩

theorem arpEncodeSound (r : arp.Request) (e : PutPacket) (he : arp.encode r = ok (some e)) :
    ∃ b, Link.Arp.Encodes (requestOf r) b ∧ Writes packetEmitter e (b.map Link.toWire) := by
  obtain ⟨out, ho, h⟩ := encode_refines r
  rw [he] at ho
  simp only [ok.injEq] at ho
  rw [← ho] at h
  exact ⟨Link.Arp.bytes (requestOf r), ⟨h.1, rfl⟩, h.2⟩

def requestFrom (p : Link.Arp.Packet) (hp : Link.Arp.WellFormed p) : arp.Request :=
  { hardware := uintOf .U16 p.hrd
    protocol := uintOf .U16 p.pro
    operation := uintOf .U16 p.op
    sender_hardware := Slice.from (p.sha.map Link.toWire) (by
      have hm : 256 ≤ Usize.max := by scalar_tac
      have := hp.2.2.1
      simp only [List.length_map]
      omega)
    sender_protocol := Slice.from (p.spa.map Link.toWire) (by
      have hm : 256 ≤ Usize.max := by scalar_tac
      have := hp.2.2.2.1
      simp only [List.length_map]
      omega)
    target_hardware := Slice.from (p.tha.map Link.toWire) (by
      have hm : 256 ≤ Usize.max := by scalar_tac
      have := hp.1
      have := hp.2.2.1
      simp only [List.length_map]
      omega)
    target_protocol := Slice.from (p.tpa.map Link.toWire) (by
      have hm : 256 ≤ Usize.max := by scalar_tac
      have := hp.2.1
      have := hp.2.2.2.1
      simp only [List.length_map]
      omega) }

theorem requestOf_from (p : Link.Arp.Packet) (hp : Link.Arp.WellFormed p) :
    requestOf (requestFrom p hp) = p := by
  have hhrd := hp.2.2.2.2.1
  have hpro := hp.2.2.2.2.2.1
  have hop := hp.2.2.2.2.2.2
  simp [requestOf, requestFrom, uintOf_val, UScalarTy.numBits, Slice.from_val,
    Nat.mod_eq_of_lt hhrd, Nat.mod_eq_of_lt hpro, Nat.mod_eq_of_lt hop,
    List.map_map, Function.comp_def, LinkWire.ofWire_toWire]

theorem arpEncodeComplete (p : Link.Arp.Packet) (hp : Link.Arp.WellFormed p) :
    ∃ r e, requestOf r = p ∧ arp.encode r = ok (some e) ∧
      Writes packetEmitter e ((Link.Arp.bytes p).map Link.toWire) := by
  let r := requestFrom p hp
  have hr : requestOf r = p := requestOf_from p hp
  obtain ⟨e, he, hw⟩ := encode_valid r (by rw [hr]; exact hp)
  exact ⟨r, e, hr, he, by simpa only [hr] using hw⟩

#print axioms encode_refines
#print axioms arpEncodeSound
#print axioms arpEncodeComplete

end LinkArpEncode
