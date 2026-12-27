import RfcFormTcpHost
import StackProofs.Top.Accept.MessagesHost
import StackProofs.Top.Accept.MessagesUdpWire
import TcpSegmentRfc.DecodeSegment

/-! # The octets of an intact segment, as TCP's rules read them

`intact_received`: TCP's rules accept the segment of an `Intact` frame whose header has 20 octets; it has no options
(RFC 9293 3.1). -/

open Aeneas Aeneas.Std fictionet_core
open RfcFormIpReading (ipWire)
open TcpSegmentRfc (tb)

set_option autoImplicit false

namespace StackAccept

variable {flow : Flow} {frame : List U8}

/-- The octets of the segment in an IPv4 packet without options. -/
abbrev segmentOf (frame : List U8) : TcpProtoSpec.Bytes := tb (frame.drop 20)

theorem byteAt_segmentOf (frame : List U8) (i : Nat) :
    TcpProtoSpec.byteAt (segmentOf frame) i = octet frame (20 + i) := by
  rw [← octet_drop]
  unfold TcpProtoSpec.byteAt segmentOf tb octet
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (frame.drop 20)[i]? <;> simp

theorem be16At_segmentOf (frame : List U8) (i : Nat) :
    TcpProtoSpec.be16At (segmentOf frame) i = word frame (20 + i) := by
  simp only [TcpProtoSpec.be16At, word, byteAt_segmentOf, Nat.add_assoc]

theorem be32At_segmentOf (frame : List U8) (i : Nat) :
    TcpProtoSpec.be32At (segmentOf frame) i = long frame (20 + i) := by
  simp only [TcpProtoSpec.be32At, long, be16At_segmentOf, Nat.add_assoc]

/-- The network of the segment, as this host names it: its own address first. -/
abbrev networkOf (frame : List U8) : TcpProtoSpec.Network := .ipv4 (wordAt frame 16).bv (wordAt frame 12).bv

/-- The pseudo-header of the segment, as octets. -/
private abbrev pseudoOf (frame : List U8) : List U8 :=
  TcpSegmentRfc.pseudoBytes (.V4 (wordAt frame 16) (wordAt frame 12)) (segmentOf frame).length

private theorem sum16_pseudo (short : frame.length < 65536) :
    sum16 (pseudoOf frame) % 65535 = (long frame 16 + long frame 12 + 6 + (frame.length - 20)) % 65535 ∧
      0 < sum16 (pseudoOf frame) := by
  have to_ := TcpSegmentRfc.words16_beBytes_mod 2 (long frame 16)
  have from_ := TcpSegmentRfc.words16_beBytes_mod 2 (long frame 12)
  have length := TcpSegmentRfc.words16_beBytes_mod 1 (frame.length - 20)
  have := long_lt frame 16
  have := long_lt frame 12
  simp only [← sum16_eq_words16_sum, Nat.reduceMul, Nat.reducePow] at to_ from_ length
  have cut : sum16 (pseudoOf frame) = sum16 (Wire.beBytes 4 (long frame 16)) + sum16 (Wire.beBytes 4 (long frame 12)) +
      6 + sum16 (Wire.beBytes 2 (frame.length - 20)) := by
    rw [pseudoOf, TcpSegmentRfc.pseudoBytes, wordAt_val, wordAt_val, TcpSegmentRfc.tb_length, List.length_drop,
      sum16_append (by simp [Wire.beBytes]), sum16_append (by simp [Wire.beBytes]),
      sum16_append (by simp [Wire.beBytes])]
    simp [sum16]
  omega

theorem intact_checksum (intact : Intact flow frame) :
    TcpProtoSpec.checksumOk (networkOf frame) (segmentOf frame) = true := by
  obtain ⟨-, -, -, total, least, -, -, -, -, -, -, -, -, sum⟩ := intact
  have small := word_lt frame 2
  have ends : sum16 ((frame.drop 12).take 8) = word frame 12 + word frame 14 + word frame 16 + word frame 18 := by
    rw [sum16_of_word (by simp; omega), sum16_of_word (by simp; omega), sum16_of_word (by simp; omega),
      sum16_of_word (by simp; omega)]
    simp [List.drop_take, sum16]
    simp [word, octet]
    omega
  have field : sum16 (frame.drop 20) = sum16 ((frame.drop 20).take 16) + word frame 36 +
      sum16 ((frame.drop 20).drop 18) := by
    conv_lhs => rw [← List.take_append_drop 16 (frame.drop 20)]
    rw [sum16_append (by simp; omega), sum16_of_word (l := (frame.drop 20).drop 16) (by simp; omega), word_drop,
      word_drop, List.drop_drop]
    simp only [Nat.reduceAdd]
    omega
  obtain ⟨pseudo, some_⟩ := sum16_pseudo (frame := frame) (by omega)
  have even : (pseudoOf frame).length % 2 = 0 := TcpSegmentRfc.pseudoBytes_even _ _
  have low := word_lt frame 36
  have computed : TcpProtoSpec.computedChecksum (networkOf frame) (segmentOf frame) = 65535 - Wire.foldCarries
      (sum16 (pseudoOf frame) + sum16 ((frame.drop 20).take 16) + sum16 ((frame.drop 20).drop 18)) := by
    rw [TcpProtoSpec.computedChecksum,
      ← show tb (pseudoOf frame) = TcpProtoSpec.pseudoHeader (networkOf frame) (segmentOf frame).length from
        TcpSegmentRfc.pseudoBytes_tb _ _,
      TcpSegmentRfc.zeroField_tb _ (by simp; omega), ← TcpSegmentRfc.tb_append, TcpSegmentRfc.onesSum_tb, Wire.onesSum,
      TcpSegmentRfc.words16_zero_field _ _ even (by simp; omega), ← sum16_eq_words16_sum,
      sum16_append (by simp [even, Nat.add_mod]; omega), sum16_append even]
    rfl
  have held : (TcpProtoSpec.parseHeader (segmentOf frame)).checksum.toNat = word frame 36 := by
    simpa [TcpProtoSpec.parseHeader, be16At_segmentOf] using low
  rw [TcpProtoSpec.checksumOk, computed, held, Wire.foldCarries_eq]
  simp only [long, Nat.reduceAdd] at pseudo
  simp only [TcpProtoSpec.onesEq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  split_ifs <;> omega

theorem intact_received (intact : Intact flow frame) (header : octet frame 32 = 0x50) :
    TcpProtoSpec.optionArea (segmentOf frame) = [] ∧
    TcpProtoSpec.Received (networkOf frame) (segmentOf frame)
      (.accept ⟨TcpProtoSpec.parseHeader (segmentOf frame), [], TcpProtoSpec.payload (segmentOf frame)⟩) := by
  have least := intact.2.2.2.2.1
  have small := word_lt frame 2
  have length : (segmentOf frame).length = frame.length - 20 := by simp
  have first : TcpProtoSpec.byteAt (segmentOf frame) 12 = 80 := (byteAt_segmentOf frame 12).trans header
  have none_ : TcpProtoSpec.optionArea (segmentOf frame) = [] := by
    simp [TcpProtoSpec.optionArea, TcpProtoSpec.headerLen, first, TcpProtoSpec.fixedHeaderLen]
  have offset : (TcpProtoSpec.parseHeader (segmentOf frame)).dataOffset = 5 := by simp [TcpProtoSpec.parseHeader, first]
  refine ⟨none_, ?_, ?_, offset.ge, ?_, intact_checksum intact, rfl, rfl, none_ ▸ .nil⟩
  · rw [length, TcpProtoSpec.fixedHeaderLen]; omega
  · rw [length, TcpProtoSpec.maxSegmentLen, intact.2.2.2.1.symm]; omega
  · rw [offset, length]; omega

#print axioms intact_received

end StackAccept
