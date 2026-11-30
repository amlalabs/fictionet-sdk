import Quic.Witnesses.Fixtures
import SerialArithmetic
import WirePrelude
import WireVarint

section

namespace QuicSpec
/-- RFC 9000 Appendix A.1 sample encodings, checked against `VarintEnc`. -/
example : VarintEnc 151288809941952652 (ofHex "c2197c5eff14e88c") := ⟨3, by decide⟩
example : VarintEnc 494878333 (ofHex "9d7f3e7d") := ⟨2, by decide⟩
example : VarintEnc 15293 (ofHex "7bbd") := ⟨1, by decide⟩
example : VarintEnc 37 (ofHex "25") := ⟨0, by decide⟩
example : VarintEnc 37 (ofHex "4025") := ⟨1, by decide⟩

/-- A.2 examples. -/
example : PnLenOk (some 0xabe8b3) 0xac5c02 2 := by unfold PnLenOk; decide
example : ¬ PnLenOk (some 0xabe8b3) 0xac5c02 1 := by unfold PnLenOk; decide
example : PnLenOk (some 0xabe8b3) 0xace8fe 3 := by unfold PnLenOk; decide
example : ¬ PnLenOk (some 0xabe8b3) 0xace8fe 2 := by unfold PnLenOk; decide

/-! RFC 9368 sections 3 and 4: the payload is just consecutive 32-bit
values. A server may omit its chosen version from an empty Available list;
a client may not omit its chosen version. Zero is never a usable version. -/

example : VersionInformationParsed .client ⟨1, [1, 0x6b3343cf]⟩
    (ofHex "00000001000000016b3343cf") := by
  simp [VersionInformationParsed, VersionInformationEnc]; decide

example : VersionInformationParsed .server ⟨0x6b3343cf, []⟩
    (ofHex "6b3343cf") := by
  simp [VersionInformationParsed, VersionInformationEnc]; decide

example : ¬ VersionInformationParsed .client ⟨1, [0x6b3343cf]⟩
    (ofHex "000000016b3343cf") := by
  simp [VersionInformationParsed]

example : ¬ VersionInformationParsed .server ⟨0, [1]⟩
    (ofHex "0000000000000001") := by
  simp [VersionInformationParsed]

example : ¬ VersionInformationParsed .server ⟨1, [0]⟩
    (ofHex "0000000100000000") := by
  simp [VersionInformationParsed]

/- RFC 9000 §18, verbatim:

   The extension_data field of the quic_transport_parameters extension
   defined in [QUIC-TLS] contains the QUIC transport parameters.  They
   are encoded as a sequence of transport parameters, as shown in
   Figure 20:
-/
example : ¬ VersionInformationParsed .server ⟨1, []⟩
    (ofHex "0000000100") := by
  simp [VersionInformationParsed, VersionInformationEnc]; decide

/-! Section 18: initial_max_data (0x04) of 1000 in a two-byte varint, then
initial_source_connection_id (0x0f) of two bytes. The same value with a
byte after its varint is no integer value: the Length must be the varint's. -/

example : TransportParametersEnc [(0x04, ofHex "43e8"), (0x0f, ofHex "0102")]
    (ofHex "040243e80f020102") := by
  have split : ofHex "040243e80f020102" = (ofHex "0402" ++ ofHex "43e8") ++
      ((ofHex "0f02" ++ ofHex "0102") ++ []) := by decide
  rw [split]
  exact .cons ⟨ofHex "0402", .cons (b := ofHex "04") ⟨0, by decide⟩
      (.cons (b := ofHex "02") ⟨0, by decide⟩ .nil), rfl⟩
    (.cons ⟨ofHex "0f02", .cons (b := ofHex "0f") ⟨0, by decide⟩
      (.cons (b := ofHex "02") ⟨0, by decide⟩ .nil), rfl⟩ .nil)

example : IntegerValue 1000 (ofHex "43e8") := ⟨1, by decide⟩

example : ¬ ∃ v, IntegerValue v (ofHex "43e800") := by
  intro ⟨v, k, length, _⟩
  have widths : ∀ k : Fin 4, (ofHex "43e800").length ≠ 2 ^ k.val := by decide
  exact widths k length


example : FrameEnc True (.crypto 0 clientHelloExample)
    (ofHex "060040f1" ++ clientHelloExample) := by
  refine ⟨6, [6], ofHex "0040f1" ++ clientHelloExample, rfl,
    ⟨0, by decide⟩, by decide, rfl, ofHex "0040f1", ?_, rfl⟩
  exact .cons (b := [0]) (bs := [0x40, 0xf1]) (⟨0, by decide⟩)
    (.cons (v := clientHelloExample.length) (b := [0x40, 0xf1]) (⟨1, by decide +kernel⟩) .nil)

/-- RFC 9001 Appendix A.4: complete Retry image with the published tag. -/
example : PacketImage 0
    (.retry .v1 15 [] (ofHex "f067a5502a4262b5") (ofHex "746f6b656e")
      (ofHex "04a265ba2eff4d829058fb3f0f2496ba"))
    (ofHex "ff000000010008f067a5502a4262b5746f6b656e04a265ba2eff4d829058fb3f0f2496ba") 0 := by
  unfold PacketImage
  decide

/-- RFC 9369 Appendix A.4: complete version-two Retry image. -/
example : PacketImage 0
    (.retry .v2 15 [] (ofHex "f067a5502a4262b5") (ofHex "746f6b656e")
      (ofHex "c8646ce8bfe33952d955543665dcc7b6"))
    (ofHex "cf6b3343cf0008f067a5502a4262b5746f6b656ec8646ce8bfe33952d955543665dcc7b6") 0 := by
  unfold PacketImage
  decide

/-- RFC 9001 Appendix A.2: client Initial header protection. -/
example : hpApply (ofHex "437b9aec36") 18
    (ofHex "c300000001088394c8f03e5157080000449e00000002") =
    ofHex "c000000001088394c8f03e5157080000449e7b9aec34" := by decide

/-- RFC 9001 Appendix A.3: server Initial uses two packet-number bytes. -/
example : hpApply (ofHex "2ec0d8356a") 18
    (ofHex "c1000000010008f067a5502a4262b50040750001") =
    ofHex "cf000000010008f067a5502a4262b5004075c0d9" := by decide

/-- RFC 9001 Appendix A.4: Retry authenticates an original ID absent from the packet. -/
example : retryPseudoPacket (ofHex "8394c8f03e515708")
    (retryWithoutTag .v1 15 [] (ofHex "f067a5502a4262b5") (ofHex "746f6b656e")) =
    ofHex "088394c8f03e515708ff000000010008f067a5502a4262b5746f6b656e" := by decide

/-- RFC 9001 Appendix A.5: the short header's three-byte packet number. -/
example : pnTruncate 654360564 3 = 49140 := by decide

example : hpApply (ofHex "aefefe7d03") 1 (ofHex "4200bff4") =
    ofHex "4cfe4189" := by decide

example : hpRemove (ofHex "aefefe7d03") 1
    (ofHex "4cfe4189655e5cd55c41f69080575d7999c25a5bfb") =
    ofHex "4200bff4655e5cd55c41f69080575d7999c25a5bfb" := by decide

example : hpSample 1 (ofHex "4cfe4189655e5cd55c41f69080575d7999c25a5bfb") =
    ofHex "5e5cd55c41f69080575d7999c25a5bfb" := by decide

example : SampleComplete 1 (ofHex "4cfe4189655e5cd55c41f69080575d7999c25a5bfb") := by
  unfold SampleComplete hpSampleLen
  decide

/-- RFC 9369 Appendix A.2 and A.3: version-two Initial headers. -/
example : hpApply (ofHex "94a0c95e80") 18
    (ofHex "d36b3343cf088394c8f03e5157080000449e00000002") =
    ofHex "d76b3343cf088394c8f03e5157080000449ea0c95e82" := by decide

example : hpApply (ofHex "4dd92e91ea") 18
    (ofHex "d16b3343cf0008f067a5502a4262b50040750001") =
    ofHex "dc6b3343cf0008f067a5502a4262b5004075d92f" := by decide

/-- RFC 9369 Appendix A.4 and A.5: Retry input and minimal short header. -/
example : retryPseudoPacket (ofHex "8394c8f03e515708")
    (retryWithoutTag .v2 15 [] (ofHex "f067a5502a4262b5") (ofHex "746f6b656e")) =
    ofHex "088394c8f03e515708cf6b3343cf0008f067a5502a4262b5746f6b656e" := by decide

example : hpApply (ofHex "97580e32bf") 1 (ofHex "4200bff4") =
    ofHex "5558b1c6" := by decide

example : hpRemove (ofHex "97580e32bf") 1
    (ofHex "5558b1c60ae7b6b932bc27d786f4bc2bb20f2162ba") =
    ofHex "4200bff40ae7b6b932bc27d786f4bc2bb20f2162ba" := by decide

example : hpSample 1 (ofHex "5558b1c60ae7b6b932bc27d786f4bc2bb20f2162ba") =
    ofHex "e7b6b932bc27d786f4bc2bb20f2162ba" := by decide

/-- RFC 9000 section 19.11: a server with unidirectional limit three can
open streams three, seven and eleven, but not fifteen. -/
example : ([3, 7, 11].map streamInitiator = [.server, .server, .server]) ∧
    ([3, 7, 11].map streamDir = [.uni, .uni, .uni]) ∧
    ([3, 7, 11].map streamIndex = [0, 1, 2]) ∧ streamIndex 15 = 3 := by decide

/-- RFC 9000 section 19.3.1: a gap omits two plus Gap packet numbers. -/
example : ackIntervals 10 2 [⟨1, 1⟩] = [(8, 10), (4, 5)] := by decide

/-- RFC 9000 sections 12.4, 16 and 19.3.1, and RFC 9001 section 5.4.2:
reject a truncated varint, nonminimal sender frame type, negative ACK
range and incomplete header-protection sample. -/
example : ¬ VarintEnc 37 (ofHex "40") := by
  unfold VarintEnc
  decide

example : ¬ VarintMinEnc 1 (ofHex "4001") := by
  simp [VarintMinEnc, varintMinLen, Wire.Varint.minWidth, Wire.Varint.minTag, ofHex, ofHex.go]

example : AckNegative 0 1 [] := by
  unfold AckNegative ackIntervals ackFollowing
  decide

example : ¬ SampleComplete 1 (ofHex "4cfe4189655e5cd55c41f69080575d7999c25a5b") := by
  unfold SampleComplete hpSampleLen
  decide

end QuicSpec

end
