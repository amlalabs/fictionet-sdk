import IpLayer.Top.Runs.Answers4
import StackProofs.Acceptance.NextHop
import StackProofs.Top.Accept.MessagesWire

/-! # An ICMP message of IP answers the frame that came

`IpLayerTop.Answers4` says of the octets of two packets what `RepliesTo` asks of their frames. -/

open Aeneas Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host
open RfcFormIpReading (ipWire)

set_option autoImplicit false

namespace StackAccept

private theorem octet_drop14 (frame : List U8) (i : Nat) : byteAt (ipWire (frame.drop 14)) i = octet frame (14 + i) := by
  rw [byteAt_ipWire]; simp [octet]

private theorem word_drop14 (frame : List U8) (i : Nat) : be16 (ipWire (frame.drop 14)) i = word frame (14 + i) := by
  rw [be16_ipWire]; simp [word, octet, Nat.add_assoc]

private theorem long_drop14 (frame : List U8) (i : Nat) : be32 (ipWire (frame.drop 14)) i = long frame (14 + i) := by
  rw [be32_ipWire]; simp [long, word, octet, Nat.add_assoc]

private theorem beNat_append {b : List UInt8} (pad : List UInt8) {i n : Nat} (inside : i + n ≤ b.length) :
    beNat (b ++ pad) i n = beNat b i n := by
  unfold beNat
  refine List.foldl_ext _ _ _ fun acc k small => ?_
  rw [byteAt, byteAt, List.getElem?_append_left (by have := List.mem_range.mp small; omega)]

/-- The octets of the packet that a frame carries. -/
private theorem number_carried {frame : List U8} {f pad : List UInt8} (carries : ipWire (frame.drop 14) = f ++ pad)
    {i n : Nat} (inside : i + n ≤ f.length) : beNat (ipWire (frame.drop 14)) i n = beNat f i n := by
  rw [carries, beNat_append pad inside]

theorem octet_carried {frame : List U8} {f pad : List UInt8} (carries : ipWire (frame.drop 14) = f ++ pad) {i : Nat}
    (inside : i < f.length) : octet frame (14 + i) = byteAt f i := by
  rw [← octet_drop14, carries, byteAt, byteAt, List.getElem?_append_left inside]

theorem long_carried {frame : List U8} {f pad : List UInt8} (carries : ipWire (frame.drop 14) = f ++ pad) {i : Nat}
    (inside : i + 4 ≤ f.length) : long frame (14 + i) = be32 f i :=
  (long_drop14 frame i).symm.trans (number_carried carries inside)

private theorem be32_slice (b : List UInt8) (i : Nat) : be32 b i = beNat (slice b i 4) 0 4 := by
  unfold be32 beNat
  refine List.foldl_ext _ _ _ fun acc k small => ?_
  rw [byteAt, byteAt, slice, List.getElem?_take_of_lt (by have := List.mem_range.mp small; omega),
    List.getElem?_drop, Nat.zero_add]

/-- **The frame of an ICMP message answers the frame of the packet that the message answers.** `whole`: a first
fragment has what the text reads. -/
theorem repliesTo_of_answers {came frame : List U8} {f pad : List UInt8} (typed : word came 12 = 0x0800)
    (carries : ipWire (frame.drop 14) = f ++ pad) (header : 20 ≤ f.length)
    (whole : v4FragmentOffset f = 0 → (if byteAt f (v4HeaderLen f) = 0 then 8 else 14) ≤ (payload4 f).length)
    (answers : IpLayerTop.Answers4 (ipWire (came.drop 14)) f) : RepliesTo came frame := by
  have octets {i : Nat} (inside : i < f.length) := octet_carried carries inside
  have words {i : Nat} (inside : i + 2 ≤ f.length) : word frame (14 + i) = be16 f i :=
    (word_drop14 frame i).symm.trans (number_carried carries inside)
  have longs {i : Nat} (inside : i + 4 ≤ f.length) := long_carried carries inside
  obtain ⟨sender, first⟩ := answers
  have length : octet frame 14 % 16 * 4 = v4HeaderLen f := by rw [octets (i := 0) (by omega)]; rfl
  have cameLength : octet came 14 % 16 * 4 = v4HeaderLen (ipWire (came.drop 14)) := by
    rw [v4HeaderLen, v4Ihl, octet_drop14]
  refine ⟨typed, ?_, fun zero => ?_⟩
  · rw [← long_drop14 came 12, longs (i := 16) (by omega), be32_slice, be32_slice]
    exact congrArg (beNat · 0 4) sender.symm
  · rw [words (i := 6) (by omega)] at zero
    have fits := whole zero
    have said := first zero
    have inside : (payload4 f).length ≤ f.length - v4HeaderLen f := by simp [payload4, slice, v4HeaderLen]
    rw [length, cameLength, octets (by split_ifs at fits <;> omega)]
    split_ifs at fits said ⊢ with reply
    · rw [Nat.add_assoc 14, Nat.add_assoc 14, ← long_drop14, longs (by omega)]
      exact said.symm
    · rw [← word_drop14 came 4, Nat.add_assoc 14, words (by omega)]
      exact (said fits).symm

#print axioms repliesTo_of_answers

end StackAccept
