import QuicConnEngineSpec
import QuicProtoSpec

/-! Connection outputs meet the wire grammar. Unknown frame tags have no
outbound representation. The decoder's packet number agrees with RFC 9000
Appendix A.3, including its overflow guard. -/

namespace QuicConnSpec

def protocolFrame : Frame → Option QuicSpec.Frame
  | .padding => some .padding
  | .ping => some .ping
  | .ack a b c d e => some (.ack a b c d e)
  | .crypto a b => some (.crypto a b)
  | .newToken a => some (.newToken a)
  | .newConnectionId a b c d => some (.newConnectionId a b c d)
  | .retireConnectionId a => some (.retireConnectionId a)
  | .pathChallenge a => some (.pathChallenge a)
  | .pathResponse a => some (.pathResponse a)
  | .connectionCloseQuic a b c => some (.connectionCloseQuic a b c)
  | .connectionCloseApp a b => some (.connectionCloseApp a b)
  | .handshakeDone => some .handshakeDone
  | .resetStream a b c => some (.resetStream a b c)
  | .stopSending a b => some (.stopSending a b)
  | .stream a b c d => some (.stream a b c d)
  | .maxData a => some (.maxData a)
  | .maxStreamData a b => some (.maxStreamData a b)
  | .maxStreams a b => some (.maxStreams a b)
  | .dataBlocked a => some (.dataBlocked a)
  | .streamDataBlocked a b => some (.streamDataBlocked a b)
  | .streamsBlocked a b => some (.streamsBlocked a b)
  | .unknown _ => none

def protocolPacketType : Space → QuicSpec.PacketType
  | .initial => .initial
  | .handshake => .handshake
  | .application => .oneRtt

theorem frame_permitted {sender : QuicSpec.Role} {space : Space} {frame : Frame}
    (allowed : FrameAllowed sender space frame) :
    ∃ wire, protocolFrame frame = some wire ∧
      wire.PermittedIn (protocolPacketType space) := by
  cases frame <;> cases space <;>
    simp_all [FrameAllowed, protocolFrame, protocolPacketType,
      QuicSpec.Frame.PermittedIn, QuicSpec.Frame.pkts]

theorem decode_number_refines (expected pnLen truncated : Nat) :
    QuicSpec.PnDecode expected pnLen truncated (DecodeNumber truncated (8 * pnLen) expected) := by
  unfold QuicSpec.PnDecode DecodeNumber
  rw [Nat.mul_div_cancel_left pnLen (by decide)]

namespace WireEncoding

theorem bytes_length (width value : Nat) : (QuicSpec.beBytes width value).length = width := by
  simp [QuicSpec.beBytes]

theorem bytes_value (width value : Nat) :
    QuicSpec.beNat (QuicSpec.beBytes width value) = value % 256 ^ width := by
  unfold QuicSpec.beNat QuicSpec.toWire QuicSpec.beBytes
  simp only [List.map_map, Function.comp_def]
  have identity : (fun b : Wire.Byte => (⟨(⟨b.bv⟩ : UInt8).toBitVec⟩ : Wire.Byte)) = id := by
    funext b
    rfl
  rw [identity, List.map_id, Wire.beNat_beBytes]

theorem varint_exists (value : Nat) (bound : value < 2 ^ 62) :
    ∃ bytes, QuicSpec.VarintEnc value bytes :=
  ⟨Wire.Varint.write value, Wire.Varint.write_encodes value bound⟩

theorem varints_exists (values : List Nat) (bounds : ∀ v ∈ values, v < 2 ^ 62) :
    ∃ bytes, QuicSpec.VarintsEnc values bytes := by
  induction values with
  | nil => exact ⟨[], .nil⟩
  | cons value rest ih =>
    obtain ⟨first, encoded⟩ := varint_exists value (bounds value (by simp))
    obtain ⟨tail, more⟩ := ih (fun v member => bounds v (by simp [member]))
    exact ⟨first ++ tail, .cons encoded more⟩

theorem frame_from_body {frame : QuicSpec.Frame} {kind : Nat} {body : QuicSpec.Bytes}
    (small : kind < 64) (encoded : QuicSpec.BodyEnc True frame kind body) :
    ∃ bytes, QuicSpec.FrameEnc True frame bytes := by
  refine ⟨QuicSpec.beBytes 1 kind ++ body, kind, QuicSpec.beBytes 1 kind, body,
    rfl, ?_, ?_, encoded⟩
  · refine ⟨0, bytes_length _ _, small, ?_⟩
    change QuicSpec.beNat (QuicSpec.beBytes 1 kind) = _
    rw [bytes_value]
    simpa using (Nat.mod_eq_of_lt (show kind < 256 by omega))
  · simp [bytes_length, QuicSpec.varintMinLen, Wire.Varint.minWidth, Wire.Varint.minTag, small]

def ecnValues : Option QuicSpec.EcnCounts → List Nat
  | some e => [e.ect0, e.ect1, e.ce]
  | none => []

def fields : QuicSpec.Frame → List Nat
  | .padding | .ping | .pathChallenge _ | .pathResponse _ | .handshakeDone => []
  | .ack largest delay first ranges ecn =>
      [largest, delay, ranges.length, first] ++ ranges.flatMap (fun r => [r.gap, r.len]) ++
        ecnValues ecn
  | .resetStream id error size => [id, error, size]
  | .stopSending id error => [id, error]
  | .crypto offset data => [offset, data.length]
  | .newToken token => [token.length]
  | .stream id offset data _ => [id, offset, data.length]
  | .maxData value | .dataBlocked value => [value]
  | .maxStreamData id value | .streamDataBlocked id value => [id, value]
  | .maxStreams _ value | .streamsBlocked _ value => [value]
  | .newConnectionId sequence retire _ _ => [sequence, retire]
  | .retireConnectionId sequence => [sequence]
  | .connectionCloseQuic error kind reason => [error, kind, reason.length]
  | .connectionCloseApp error reason => [error, reason.length]

def shape : QuicSpec.Frame → Prop
  | .newConnectionId _ _ cid token => 1 ≤ cid.length ∧ cid.length ≤ 20 ∧ token.length = 16
  | .pathChallenge data | .pathResponse data => data.length = 8
  | _ => True

/-- Arithmetic field checks construct an actual protocol encoding; callers
do not supply an encodability assumption. Length and offset fields are all
written explicitly, so the result is valid regardless of its packet position. -/
theorem frame_exists (frame : QuicSpec.Frame)
    (small : ∀ value ∈ fields frame, value < 2 ^ 62) (fixed : shape frame) :
    ∃ bytes, QuicSpec.FrameEnc True frame bytes := by
  obtain ⟨header, encoded⟩ := varints_exists (fields frame) small
  cases frame with
  | padding => exact frame_from_body (kind := 0) (body := []) (by decide) ⟨rfl, rfl⟩
  | ping => exact frame_from_body (kind := 1) (body := []) (by decide) ⟨rfl, rfl⟩
  | ack largest delay first ranges ecn =>
      apply frame_from_body (kind := if ecn.isSome then 3 else 2) (body := header)
      · split <;> decide
      · exact ⟨rfl, encoded⟩
  | resetStream id error size => exact frame_from_body (kind := 4) (by decide) ⟨rfl, encoded⟩
  | stopSending id error => exact frame_from_body (kind := 5) (by decide) ⟨rfl, encoded⟩
  | crypto offset data =>
      exact frame_from_body (kind := 6) (body := header ++ data) (by decide)
        ⟨rfl, header, encoded, rfl⟩
  | newToken token =>
      exact frame_from_body (kind := 7) (body := header ++ token) (by decide)
        ⟨rfl, header, encoded, rfl⟩
  | stream id offset data fin =>
      apply frame_from_body (kind := 14 + fin.toNat) (body := header ++ data)
      · cases fin <;> decide
      · exact ⟨true, true, rfl, by simp, by simp, header, encoded, rfl⟩
  | maxData value => exact frame_from_body (kind := 16) (by decide) ⟨rfl, encoded⟩
  | maxStreamData id value => exact frame_from_body (kind := 17) (by decide) ⟨rfl, encoded⟩
  | maxStreams dir value =>
      apply frame_from_body (kind := if dir = .bidi then 18 else 19) (body := header)
      · split <;> decide
      · exact ⟨rfl, encoded⟩
  | dataBlocked value => exact frame_from_body (kind := 20) (by decide) ⟨rfl, encoded⟩
  | streamDataBlocked id value => exact frame_from_body (kind := 21) (by decide) ⟨rfl, encoded⟩
  | streamsBlocked dir value =>
      apply frame_from_body (kind := if dir = .bidi then 22 else 23) (body := header)
      · split <;> decide
      · exact ⟨rfl, encoded⟩
  | newConnectionId sequence retire cid token =>
      exact frame_from_body (kind := 24)
        (body := header ++ [UInt8.ofNat cid.length] ++ cid ++ token) (by decide)
        ⟨rfl, fixed.1, fixed.2.1, fixed.2.2, header, encoded, rfl⟩
  | retireConnectionId sequence => exact frame_from_body (kind := 25) (by decide) ⟨rfl, encoded⟩
  | pathChallenge data =>
      exact frame_from_body (kind := 26) (body := data) (by decide) ⟨rfl, fixed, rfl⟩
  | pathResponse data =>
      exact frame_from_body (kind := 27) (body := data) (by decide) ⟨rfl, fixed, rfl⟩
  | connectionCloseQuic error kind reason =>
      exact frame_from_body (kind := 28) (body := header ++ reason) (by decide)
        ⟨rfl, header, encoded, rfl⟩
  | connectionCloseApp error reason =>
      exact frame_from_body (kind := 29) (body := header ++ reason) (by decide)
        ⟨rfl, header, encoded, rfl⟩
  | handshakeDone => exact frame_from_body (kind := 30) (body := []) (by decide) ⟨rfl, rfl⟩

end WireEncoding

/-- Every well-formed connection frame has an actual protocol wire image. -/
theorem frame_encodable {frame : Frame} (valid : WellFormedFrame frame) :
    ∃ wire bytes, protocolFrame frame = some wire ∧ QuicSpec.FrameEnc True wire bytes := by
  have encode (wire : QuicSpec.Frame) (mapped : protocolFrame frame = some wire)
      (small : ∀ value ∈ WireEncoding.fields wire, value < 2 ^ 62)
      (fixed : WireEncoding.shape wire) :
      ∃ wire bytes, protocolFrame frame = some wire ∧ QuicSpec.FrameEnc True wire bytes := by
    obtain ⟨bytes, encoded⟩ := WireEncoding.frame_exists wire small fixed
    exact ⟨wire, bytes, mapped, encoded⟩
  cases frame with
  | ack largest delay first ranges ecn =>
    apply encode (.ack largest delay first ranges ecn) rfl
    swap
    · trivial
    intro value member
    change value ∈ [largest, delay, ranges.length, first] ++
      (ranges.flatMap (fun r => [r.gap, r.len]) ++ WireEncoding.ecnValues ecn) at member
    rcases List.mem_append.mp member with head | rest
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at head
      rcases head with rfl | rfl | rfl | rfl
      · exact valid.2.2.2.2.2.1
      · exact valid.2.2.2.1
      · exact valid.2.2.2.2.2.2.1
      · exact Nat.lt_of_le_of_lt valid.1 valid.2.2.2.2.2.1
    · rcases List.mem_append.mp rest with middle | tail
      · obtain ⟨range, present, selected⟩ := List.mem_flatMap.mp middle
        simp only [List.mem_cons, List.not_mem_nil, or_false] at selected
        rcases selected with rfl | rfl
        · exact (valid.2.2.2.2.2.2.2 range present).1
        · exact (valid.2.2.2.2.2.2.2 range present).2
      · cases ecn with
        | none => simp [WireEncoding.ecnValues] at tail
        | some counts =>
          have bounds := valid.2.2.2.2.1 counts rfl
          change value ∈ [counts.ect0, counts.ect1, counts.ce] at tail
          simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
          rcases tail with rfl | rfl | rfl
          · exact bounds.1
          · exact bounds.2.1
          · exact bounds.2.2
  | unknown _ => exact False.elim valid
  | _ =>
    first
    | apply encode .padding rfl
    | apply encode .ping rfl
    | apply encode (.crypto _ _) rfl
    | apply encode (.newToken _) rfl
    | apply encode (.newConnectionId _ _ _ _) rfl
    | apply encode (.retireConnectionId _) rfl
    | apply encode (.pathChallenge _) rfl
    | apply encode (.pathResponse _) rfl
    | apply encode (.connectionCloseQuic _ _ _) rfl
    | apply encode (.connectionCloseApp _ _) rfl
    | apply encode .handshakeDone rfl
    | apply encode (.resetStream _ _ _) rfl
    | apply encode (.stopSending _ _) rfl
    | apply encode (.stream _ _ _ _) rfl
    | apply encode (.maxData _) rfl
    | apply encode (.maxStreamData _ _) rfl
    | apply encode (.maxStreams _ _) rfl
    | apply encode (.dataBlocked _) rfl
    | apply encode (.streamDataBlocked _ _) rfl
    | apply encode (.streamsBlocked _ _) rfl
    all_goals dsimp [WireEncoding.fields, WireEncoding.shape, WellFormedFrame] at *
    all_goals try trivial
    all_goals simp at *
    all_goals omega

/-- The successful send rule exports only encodable frames permitted in the
selected packet type. The premises come from the actual transition. -/
theorem send_refines {s t : Machine} {space : Space} {number bytes : Nat} {header : Header}
    {frames : List Frame} {out : List Effect}
    (step : Step s (.send space number bytes header frames) out t)
    (sent : Effect.transmit space number bytes header frames ∈ out) :
    ∀ frame ∈ frames, ∃ wire image,
      protocolFrame frame = some wire ∧ QuicSpec.FrameEnc True wire image ∧
      wire.PermittedIn (protocolPacketType space) := by
  cases step
  case send =>
    have framesValid : ∀ frame ∈ frames, SendFrame s space header.address frame := by assumption
    have encoded : ∀ frame ∈ frames, WellFormedFrame frame := by assumption
    intro frame member
    obtain ⟨wire, image, mapped, encoding⟩ := frame_encodable (encoded frame member)
    obtain ⟨other, same, permitted⟩ := frame_permitted (framesValid frame member).1
    rw [mapped] at same
    cases same
    exact ⟨wire, image, mapped, encoding, permitted⟩
  all_goals simp at sent

/-! ## The charged size is the encoded size (RFC 9000 sections 12.4, 16, 17 and 19)

`Step.send` charges `PacketBytes` of the header and `FramesBytes` of the
frames. Here the protocol spec's own encoding is built for every well-formed
frame list, and its length is that charge, byte for byte. -/

namespace WireEncoding

theorem varint_bytes_min (v : Nat) : VarintBytes v = QuicSpec.varintMinLen v := by
  simp only [QuicSpec.varintMinLen, Wire.Varint.minWidth_eq, VarintBytes]

theorem varint_write (v : Nat) (bound : v < 2 ^ 62) :
    QuicSpec.VarintEnc v (Wire.Varint.write v : QuicSpec.Bytes) ∧
      (Wire.Varint.write v : QuicSpec.Bytes).length = VarintBytes v :=
  ⟨Wire.Varint.write_encodes v bound, by rw [Wire.Varint.write_minWidth, varint_bytes_min]⟩

theorem varints_sized (values : List Nat) (bounds : ∀ v ∈ values, v < 2 ^ 62) :
    ∃ bytes, QuicSpec.VarintsEnc values bytes ∧ bytes.length = (values.map VarintBytes).sum := by
  induction values with
  | nil => exact ⟨[], .nil, rfl⟩
  | cons v rest ih =>
    obtain ⟨enc, len⟩ := varint_write v (bounds v (by simp))
    obtain ⟨tail, more, tailLen⟩ := ih (fun w m => bounds w (by simp [m]))
    exact ⟨_ ++ tail, .cons enc more, by simp [len, tailLen]⟩

theorem frame_sized {frame : QuicSpec.Frame} {kind : Nat} {body : QuicSpec.Bytes}
    (small : kind < 64) (encoded : ∀ atEnd, QuicSpec.BodyEnc atEnd frame kind body) :
    (∀ atEnd, QuicSpec.FrameEnc atEnd frame (QuicSpec.beBytes 1 kind ++ body)) ∧
      (QuicSpec.beBytes 1 kind ++ body).length = 1 + body.length := by
  refine ⟨fun atEnd => ⟨kind, QuicSpec.beBytes 1 kind, body, rfl, ?_, ?_, encoded atEnd⟩, ?_⟩
  · refine ⟨0, bytes_length _ _, small, ?_⟩
    change QuicSpec.beNat (QuicSpec.beBytes 1 kind) = _
    rw [bytes_value]
    simpa using (Nat.mod_eq_of_lt (show kind < 256 by omega))
  · simp [bytes_length, QuicSpec.varintMinLen, Wire.Varint.minWidth, Wire.Varint.minTag, small]
  · simp [bytes_length]

theorem flat_sum (ranges : List QuicSpec.AckRange) :
    ((ranges.flatMap fun r => [r.gap, r.len]).map VarintBytes).sum =
      (ranges.map fun r => VarintBytes r.gap + VarintBytes r.len).sum := by
  induction ranges with
  | nil => rfl
  | cons r rs ih => simp [ih]; omega

end WireEncoding

open WireEncoding in
/-- RFC 9000 sections 12.4, 16 and 19: every well-formed frame has a protocol
encoding (valid wherever it stands in the payload) of exactly `FrameBytes`
bytes. -/
theorem frame_image (frame : Frame) (valid : WellFormedFrame frame) :
    ∃ wire bytes, protocolFrame frame = some wire ∧
      (∀ atEnd, QuicSpec.FrameEnc atEnd wire bytes) ∧ bytes.length = FrameBytes frame := by
  cases frame with
  | padding =>
    obtain ⟨enc, len⟩ := frame_sized (frame := .padding) (kind := 0) (body := []) (by decide)
      (fun _ => ⟨rfl, rfl⟩)
    exact ⟨_, _, rfl, enc, by rw [len]; rfl⟩
  | ping =>
    obtain ⟨enc, len⟩ := frame_sized (frame := .ping) (kind := 1) (body := []) (by decide)
      (fun _ => ⟨rfl, rfl⟩)
    exact ⟨_, _, rfl, enc, by rw [len]; rfl⟩
  | handshakeDone =>
    obtain ⟨enc, len⟩ := frame_sized (frame := .handshakeDone) (kind := 30) (body := []) (by decide)
      (fun _ => ⟨rfl, rfl⟩)
    exact ⟨_, _, rfl, enc, by rw [len]; rfl⟩
  | ack largest delay first ranges ecn =>
    obtain ⟨firstLe, -, -, delaySmall, ecnSmall, largestSmall, lenSmall, rangeSmall⟩ := valid
    obtain ⟨h, encH, lenH⟩ := varints_sized (fields (.ack largest delay first ranges ecn)) (by
        intro v m
        simp only [fields] at m
        rcases List.mem_append.mp m with m | m
        · rcases List.mem_append.mp m with m | m
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
            rcases m with rfl | rfl | rfl | rfl
            · exact largestSmall
            · exact delaySmall
            · exact lenSmall
            · omega
          · obtain ⟨r, mem, sel⟩ := List.mem_flatMap.mp m
            simp only [List.mem_cons, List.not_mem_nil, or_false] at sel
            rcases sel with rfl | rfl
            · exact (rangeSmall r mem).1
            · exact (rangeSmall r mem).2
        · cases ecn with
          | none => simp [ecnValues] at m
          | some c =>
            obtain ⟨a, b, d⟩ := ecnSmall c rfl
            simp only [ecnValues, List.mem_cons, List.not_mem_nil, or_false] at m
            rcases m with rfl | rfl | rfl <;> assumption)
    obtain ⟨enc, len⟩ := frame_sized (frame := .ack largest delay first ranges ecn)
      (kind := if ecn.isSome then 3 else 2) (body := h) (by split <;> decide)
      (fun _ => ⟨rfl, encH⟩)
    refine ⟨_, _, rfl, enc, ?_⟩
    rw [len, lenH]
    cases ecn <;> simp only [fields, ecnValues, List.map_append, List.sum_append, flat_sum, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, FrameBytes] <;> omega
  | crypto offset data =>
    have small : offset + data.length < 2 ^ 62 := valid
    obtain ⟨h, encH, lenH⟩ := varints_sized [offset, data.length] (by
      intro v m; simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl <;> omega)
    obtain ⟨enc, len⟩ := frame_sized (frame := .crypto offset data) (kind := 6)
      (body := h ++ data) (by decide) (fun _ => ⟨rfl, h, encH, rfl⟩)
    refine ⟨_, _, rfl, enc, ?_⟩
    rw [len]; simp [lenH, FrameBytes]; omega
  | newToken token =>
    have small : token.length < 2 ^ 62 := valid
    obtain ⟨h, encH, lenH⟩ := varints_sized [token.length] (by
      intro v m; simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl; exact small)
    obtain ⟨enc, len⟩ := frame_sized (frame := .newToken token) (kind := 7)
      (body := h ++ token) (by decide) (fun _ => ⟨rfl, h, encH, rfl⟩)
    refine ⟨_, _, rfl, enc, ?_⟩
    rw [len]; simp [lenH, FrameBytes]; omega
  | newConnectionId sequence retire cid token =>
    obtain ⟨seqSmall, retireLe, lo, hi, tokLen⟩ := valid
    obtain ⟨h, encH, lenH⟩ := varints_sized [sequence, retire] (by
      intro v m; simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl <;> omega)
    obtain ⟨enc, len⟩ := frame_sized (frame := .newConnectionId sequence retire cid token)
      (kind := 24) (body := h ++ [UInt8.ofNat cid.length] ++ cid ++ token) (by decide)
      (fun _ => ⟨rfl, lo, hi, tokLen, h, encH, rfl⟩)
    refine ⟨_, _, rfl, enc, ?_⟩
    rw [len]; simp [lenH, FrameBytes]; omega
  | retireConnectionId sequence =>
    have small : sequence < 2 ^ 62 := valid
    obtain ⟨h, encH, lenH⟩ := varints_sized [sequence] (by
      intro v m; simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl; exact small)
    obtain ⟨enc, len⟩ := frame_sized (frame := .retireConnectionId sequence) (kind := 25)
      (body := h) (by decide) (fun _ => ⟨rfl, encH⟩)
    refine ⟨_, _, rfl, enc, ?_⟩
    rw [len]; simp [lenH, FrameBytes]
  | pathChallenge data =>
    have eight : data.length = 8 := valid
    obtain ⟨enc, len⟩ := frame_sized (frame := .pathChallenge data) (kind := 26) (body := data)
      (by decide) (fun _ => ⟨rfl, eight, rfl⟩)
    exact ⟨_, _, rfl, enc, by rw [len]; rfl⟩
  | pathResponse data =>
    have eight : data.length = 8 := valid
    obtain ⟨enc, len⟩ := frame_sized (frame := .pathResponse data) (kind := 27) (body := data)
      (by decide) (fun _ => ⟨rfl, eight, rfl⟩)
    exact ⟨_, _, rfl, enc, by rw [len]; rfl⟩
  | connectionCloseQuic error frameType reason =>
    obtain ⟨a, b, c⟩ := valid
    obtain ⟨h, encH, lenH⟩ := varints_sized [error, frameType, reason.length] (by
      intro v m; simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl <;> assumption)
    obtain ⟨enc, len⟩ := frame_sized (frame := .connectionCloseQuic error frameType reason)
      (kind := 28) (body := h ++ reason) (by decide) (fun _ => ⟨rfl, h, encH, rfl⟩)
    refine ⟨_, _, rfl, enc, ?_⟩
    rw [len]; simp [lenH, FrameBytes]; omega
  | connectionCloseApp code reason =>
    obtain ⟨a, b⟩ := valid
    obtain ⟨h, encH, lenH⟩ := varints_sized [code, reason.length] (by
      intro v m; simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl <;> assumption)
    obtain ⟨enc, len⟩ := frame_sized (frame := .connectionCloseApp code reason)
      (kind := 29) (body := h ++ reason) (by decide) (fun _ => ⟨rfl, h, encH, rfl⟩)
    refine ⟨_, _, rfl, enc, ?_⟩
    rw [len]; simp [lenH, FrameBytes]; omega
  | resetStream id error size =>
    obtain ⟨a, b, c⟩ := valid
    obtain ⟨h, encH, lenH⟩ := varints_sized [id, error, size] (by
      intro v m; simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl <;> assumption)
    obtain ⟨enc, len⟩ := frame_sized (frame := .resetStream id error size) (kind := 4)
      (body := h) (by decide) (fun _ => ⟨rfl, encH⟩)
    refine ⟨_, _, rfl, enc, ?_⟩
    rw [len]; simp [lenH, FrameBytes]; omega
  | stopSending id error =>
    obtain ⟨a, b⟩ := valid
    obtain ⟨h, encH, lenH⟩ := varints_sized [id, error] (by
      intro v m; simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl <;> assumption)
    obtain ⟨enc, len⟩ := frame_sized (frame := .stopSending id error) (kind := 5)
      (body := h) (by decide) (fun _ => ⟨rfl, encH⟩)
    refine ⟨_, _, rfl, enc, ?_⟩
    rw [len]; simp [lenH, FrameBytes]; omega
  | stream id offset data fin =>
    obtain ⟨a, b⟩ := valid
    by_cases zero : offset = 0
    · obtain ⟨h, encH, lenH⟩ := varints_sized ([id] ++ (if false then [offset] else []) ++
          (if true then [data.length] else [])) (by
        intro v m; simp only [List.mem_cons, List.not_mem_nil, or_false, List.cons_append,
          List.nil_append, Bool.false_eq_true, ↓reduceIte] at m
        rcases m with rfl | rfl <;> omega)
      obtain ⟨enc, len⟩ := frame_sized (frame := .stream id offset data fin)
        (kind := 0x08 + 4 * (false).toNat + 2 * (true).toNat + fin.toNat) (body := h ++ data)
        (by cases fin <;> decide)
        (fun _ => by refine ⟨false, true, rfl, ?_, ?_, h, encH, rfl⟩ <;> simp [zero])
      refine ⟨_, _, rfl, enc, ?_⟩
      rw [len]; simp [lenH, FrameBytes, zero]; omega
    · obtain ⟨h, encH, lenH⟩ := varints_sized ([id] ++ (if true then [offset] else []) ++
          (if true then [data.length] else [])) (by
        intro v m; simp only [List.mem_cons, List.not_mem_nil, or_false, List.cons_append,
          List.nil_append, ↓reduceIte] at m
        rcases m with rfl | rfl | rfl <;> omega)
      obtain ⟨enc, len⟩ := frame_sized (frame := .stream id offset data fin)
        (kind := 0x08 + 4 * (true).toNat + 2 * (true).toNat + fin.toNat) (body := h ++ data)
        (by cases fin <;> decide)
        (fun _ => by refine ⟨true, true, rfl, ?_, ?_, h, encH, rfl⟩ <;> simp)
      refine ⟨_, _, rfl, enc, ?_⟩
      rw [len]; simp [lenH, FrameBytes, zero]; omega
  | maxData maximum =>
    have small : maximum < 2 ^ 62 := valid
    obtain ⟨h, encH, lenH⟩ := varints_sized [maximum] (by
      intro v m; simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl; exact small)
    obtain ⟨enc, len⟩ := frame_sized (frame := .maxData maximum) (kind := 16)
      (body := h) (by decide) (fun _ => ⟨rfl, encH⟩)
    refine ⟨_, _, rfl, enc, ?_⟩
    rw [len]; simp [lenH, FrameBytes]
  | dataBlocked maximum =>
    have small : maximum < 2 ^ 62 := valid
    obtain ⟨h, encH, lenH⟩ := varints_sized [maximum] (by
      intro v m; simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl; exact small)
    obtain ⟨enc, len⟩ := frame_sized (frame := .dataBlocked maximum) (kind := 20)
      (body := h) (by decide) (fun _ => ⟨rfl, encH⟩)
    refine ⟨_, _, rfl, enc, ?_⟩
    rw [len]; simp [lenH, FrameBytes]
  | maxStreamData id maximum =>
    obtain ⟨a, b⟩ := valid
    obtain ⟨h, encH, lenH⟩ := varints_sized [id, maximum] (by
      intro v m; simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl <;> assumption)
    obtain ⟨enc, len⟩ := frame_sized (frame := .maxStreamData id maximum) (kind := 17)
      (body := h) (by decide) (fun _ => ⟨rfl, encH⟩)
    refine ⟨_, _, rfl, enc, ?_⟩
    rw [len]; simp [lenH, FrameBytes]; omega
  | streamDataBlocked id maximum =>
    obtain ⟨a, b⟩ := valid
    obtain ⟨h, encH, lenH⟩ := varints_sized [id, maximum] (by
      intro v m; simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl <;> assumption)
    obtain ⟨enc, len⟩ := frame_sized (frame := .streamDataBlocked id maximum) (kind := 21)
      (body := h) (by decide) (fun _ => ⟨rfl, encH⟩)
    refine ⟨_, _, rfl, enc, ?_⟩
    rw [len]; simp [lenH, FrameBytes]; omega
  | maxStreams dir maximum =>
    have small : maximum < 2 ^ 62 := valid
    obtain ⟨h, encH, lenH⟩ := varints_sized [maximum] (by
      intro v m; simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl; exact small)
    obtain ⟨enc, len⟩ := frame_sized (frame := .maxStreams dir maximum)
      (kind := if dir = .bidi then 0x12 else 0x13) (body := h) (by split <;> decide)
      (fun _ => ⟨rfl, encH⟩)
    refine ⟨_, _, rfl, enc, ?_⟩
    rw [len]; simp [lenH, FrameBytes]
  | streamsBlocked dir maximum =>
    have small : maximum < 2 ^ 62 := valid
    obtain ⟨h, encH, lenH⟩ := varints_sized [maximum] (by
      intro v m; simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl; exact small)
    obtain ⟨enc, len⟩ := frame_sized (frame := .streamsBlocked dir maximum)
      (kind := if dir = .bidi then 0x16 else 0x17) (body := h) (by split <;> decide)
      (fun _ => ⟨rfl, encH⟩)
    refine ⟨_, _, rfl, enc, ?_⟩
    rw [len]; simp [lenH, FrameBytes]
  | unknown _ => exact False.elim valid

/-- RFC 9000 section 12.4: a frame list's protocol encoding, `FramesBytes` long. -/
theorem frames_image (frames : List Frame) (valid : ∀ f ∈ frames, WellFormedFrame f) :
    ∃ wires plain, List.Forall₂ (fun f w => protocolFrame f = some w) frames wires ∧
      QuicSpec.FramesEnc wires plain ∧ plain.length = FramesBytes frames := by
  induction frames with
  | nil => exact ⟨[], [], .nil, .nil, rfl⟩
  | cons f fs ih =>
    obtain ⟨wire, bytes, mapped, enc, len⟩ := frame_image f (valid f (by simp))
    obtain ⟨wires, plain, all, encs, plen⟩ := ih (fun g m => valid g (by simp [m]))
    refine ⟨wire :: wires, bytes ++ plain, .cons mapped all, .cons (enc _) encs, ?_⟩
    simp only [FramesBytes, List.map_cons, List.sum_cons, List.length_append] at plen ⊢
    omega

/-- RFC 9000 sections 17.2, 17.2.2, 17.2.4 and 17.3.1: the protocol packet a
send of `space` carries, from its header fields: the version (long headers),
the connection IDs, the token (Initial), the Packet Number length and
truncated number, the Key Phase (1-RTT) and the spin bit (1-RTT; section
17.4 leaves its value to the wire sender). The Reserved Bits are 0 ("MUST be
set to 0", sections 17.2 and 17.3.1, before header protection). -/
def ImagePacket (space : Space) (v : QuicSpec.Version) (dcid scid token : List UInt8)
    (pnLen pn : Nat) (keyPhase spin : Bool) (payload : QuicSpec.Bytes) : QuicSpec.Packet :=
  match space with
  | .initial => .initial v 0 dcid scid token pnLen pn payload
  | .handshake => .handshake v 0 dcid scid pnLen pn payload
  | .application => .oneRtt spin 0 keyPhase dcid pnLen pn payload

open WireEncoding in
/-- RFC 9000 sections 12.4, 17.2, 17.2.2, 17.2.4 and 17.3.1; RFC 9001 section
5.3: the sizing lemma. The frames have a protocol encoding of `FramesBytes`
bytes; once protected (any payload 16 bytes longer, the AEAD tag), the packet
with these header fields (`ImagePacket`) has a protocol image (QuicSpec
`PacketImage`, header protection removed) whose length is exactly the
`PacketBytes` that `Step.send` charges. -/
theorem packet_bytes_image (space : Space) (v : QuicSpec.Version) (dcid scid token : List UInt8)
    (pnLen pn : Nat) (keyPhase : Bool) (frames : List Frame)
    (ids : dcid.length ≤ 20 ∧ scid.length ≤ 20) (number : 1 ≤ pnLen ∧ pnLen ≤ 4 ∧ pn < 2 ^ (8 * pnLen))
    (valid : ∀ f ∈ frames, WellFormedFrame f)
    (tokenSmall : space = .initial → token.length < 2 ^ 62)
    (bodySmall : pnLen + FramesBytes frames + TagBytes < 2 ^ 62) :
    ∃ wires plain, List.Forall₂ (fun f w => protocolFrame f = some w) frames wires ∧
      QuicSpec.FramesEnc wires plain ∧ plain.length = FramesBytes frames ∧
      ∀ (spin : Bool) (sealed : QuicSpec.Bytes), sealed.length = plain.length + TagBytes →
        ∃ image pnOff,
          QuicSpec.PacketImage dcid.length
            (ImagePacket space v dcid scid token pnLen pn keyPhase spin sealed) image pnOff ∧
          (ImagePacket space v dcid scid token pnLen pn keyPhase spin sealed).packetType? =
            some (protocolPacketType space) ∧
          image.length = PacketBytes space dcid scid token pnLen (FramesBytes frames) := by
  obtain ⟨wires, plain, all, encs, plen⟩ := frames_image frames valid
  refine ⟨wires, plain, all, encs, plen, fun spin sealed sealedLen => ?_⟩
  have nonempty : 1 ≤ sealed.length := by rw [sealedLen]; simp [TagBytes]
  have body : pnLen + sealed.length = pnLen + FramesBytes frames + TagBytes := by
    rw [sealedLen, plen]; omega
  obtain ⟨lenEnc, lenLen⟩ := varint_write (pnLen + sealed.length) (by rw [body]; exact bodySmall)
  replace lenLen := lenLen.trans (congrArg VarintBytes body)
  cases space with
  | application =>
    refine ⟨_, _,
      ⟨by decide, number.1, number.2.1, number.2.2, rfl, ids.1, nonempty, rfl, rfl⟩, rfl, ?_⟩
    simp only [List.length_append, List.length_singleton, bytes_length, PacketBytes]
    omega
  | handshake =>
    refine ⟨_, _,
      ⟨by decide, number.1, number.2.1, number.2.2, ids.1, ids.2, nonempty, _, lenEnc, rfl, rfl⟩,
      rfl, ?_⟩
    simp only [List.length_append, List.length_singleton, bytes_length, PacketBytes, lenLen,
      List.append_nil]
    omega
  | initial =>
    obtain ⟨tokEnc, tokLen⟩ := varint_write token.length (tokenSmall rfl)
    refine ⟨_, _,
      ⟨_, tokEnc, by decide, number.1, number.2.1, number.2.2, ids.1, ids.2, nonempty, _, lenEnc,
        rfl, rfl⟩, rfl, ?_⟩
    simp only [List.length_append, List.length_singleton, bytes_length, PacketBytes, lenLen,
      tokLen]
    omega

/-- The packet a send transmits, as a protocol packet: `ImagePacket` of its
header, with the version the header names (RFC 9000 section 15, RFC 9369
section 3.1: `v` is the version whose wire identifier is `header.version`). -/
def SendPacket (space : Space) (v : QuicSpec.Version) (header : Header) (spin : Bool)
    (payload : QuicSpec.Bytes) : QuicSpec.Packet :=
  ImagePacket space v header.destinationId header.sourceId header.token (header.bits / 8)
    header.truncated header.keyPhase spin payload

/-- The sizing lemma at a send: the packet `Step.send` transmits, with its own
header (`SendPacket`: connection IDs, token, packet number and width, Key
Phase, and the version `header.version` names), has a protocol image of
exactly the `bytes` it is charged (and the datagram, the path and the
amplification limit are checked against), for either spin bit value. The
header carries the connection's version, and a 1-RTT packet the Key Phase of
the current key generation (RFC 9001 section 6). -/
theorem send_image {s t : Machine} {space : Space} {number bytes : Nat} {header : Header}
    {frames : List Frame} {out : List Effect}
    (step : Step s (.send space number bytes header frames) out t)
    (sent : Effect.transmit space number bytes header frames ∈ out) (v : QuicSpec.Version)
    (named : QuicSpec.Version.ofWire? s.version = some v)
    (ids : header.destinationId.length ≤ 20 ∧ header.sourceId.length ≤ 20)
    (small : bytes < 2 ^ 62) :
    QuicSpec.Version.ofWire? header.version = some v ∧
    (space = .application → header.keyPhase = decide (s.generation % 2 = 1)) ∧
    ∃ wires plain, List.Forall₂ (fun f w => protocolFrame f = some w) frames wires ∧
      QuicSpec.FramesEnc wires plain ∧ plain.length = FramesBytes frames ∧
      ∀ (spin : Bool) (sealed : QuicSpec.Bytes), sealed.length = plain.length + TagBytes →
        ∃ image pnOff,
          QuicSpec.PacketImage header.destinationId.length (SendPacket space v header spin sealed)
            image pnOff ∧
          (SendPacket space v header spin sealed).packetType? = some (protocolPacketType space) ∧
          image.length = bytes := by
  cases step with
  | send _ _ _ _ _ _ _ _ version _ _ encoded _ headerOk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ packetSize _ _ =>
    have size : bytes = PacketBytes space header.destinationId header.sourceId header.token
        (header.bits / 8) (FramesBytes frames) := by
      exact packetSize.2.2.1.1
    obtain ⟨bits, trunc, -, -⟩ := headerOk.2.2.2.2
    have number : 1 ≤ header.bits / 8 ∧ header.bits / 8 ≤ 4 ∧
        header.truncated < 2 ^ (8 * (header.bits / 8)) := by
      rw [trunc]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at bits
      rcases bits with e | e | e | e <;> rw [e] <;> refine ⟨by decide, by decide, Nat.mod_lt _ (by decide)⟩
    obtain ⟨wires, plain, all, encs, plen, image⟩ := packet_bytes_image space v header.destinationId
      header.sourceId header.token (header.bits / 8) header.truncated header.keyPhase frames ids
      number encoded
      (fun ini => by subst ini; simp only [PacketBytes] at size; omega)
      (by cases space <;> simp only [PacketBytes] at size <;> omega)
    refine ⟨version ▸ named, headerOk.2.2.2.1, wires, plain, all, encs, plen, fun spin sealed len => ?_⟩
    obtain ⟨img, pnOff, ok, kind, imgLen⟩ := image spin sealed len
    exact ⟨img, pnOff, ok, kind, imgLen.trans size.symm⟩
  | _ => simp at sent

#print axioms frame_permitted
#print axioms decode_number_refines
#print axioms WireEncoding.varint_exists
#print axioms WireEncoding.varints_exists
#print axioms WireEncoding.frame_from_body
#print axioms WireEncoding.frame_exists
#print axioms frame_encodable
#print axioms send_refines
#print axioms frame_image
#print axioms frames_image
#print axioms packet_bytes_image
#print axioms send_image

/-! ## Transport parameters as the connection reads them (RFC 9000 section 18) -/

section TransportParameters

open QuicSpec

/-- RFC 9000 section 18.2: integer parameter `id` of the sequence `ps` reads
as `field`; absent, it is `default` ("Transport parameters have a default
value of 0 if the transport parameter is absent, unless otherwise stated"). -/
def IntegerParameter (ps : List (Nat × List UInt8)) (id field default : Nat) : Prop :=
  match parameterValue ps id with
  | none => field = default
  | some value => IntegerValue field value

/-- RFC 9000 sections 18 and 18.2, RFC 9368 section 3: `p` is the reading of
the transport-parameter sequence `ps` that `sender` sent (the
extension_data of quic_transport_parameters, `TransportParametersEnc`). The
identifiers are those of the sequence in order, so a repeated one reaches
`ParameterValues`'s `Nodup` (section 7.4). Each integer parameter is one
varint, with the section's default when absent (3 for ack_delay_exponent,
25 for max_ack_delay, 2 for active_connection_id_limit, 65527 for
max_udp_payload_size, 0 otherwise). The connection ID and token parameters
are their bytes. disable_active_migration "is a zero-length value".
preferred_address has the Figure 22 layout, and its addresses are the
families it offers. version_information is `.parsed` when its payload parses
for the sender (RFC 9368 sections 3 and 4) and `.malformed` otherwise. A
sequence with a value that has no reading here (an integer whose Length is
not its varint's, a nonempty disable_active_migration, a preferred_address
of the wrong size) decodes to no `Parameters`; section 7.4 makes it
TRANSPORT_PARAMETER_ERROR ("receipt of a transport parameter with an invalid
value"). Other identifiers are ignored (section 18.1). -/
def ParametersDecode (sender : Role) (ps : List (Nat × List UInt8)) (p : Parameters) : Prop :=
  p.identifiers = ps.map (·.1) ∧
  p.originalId = parameterValue ps 0x00 ∧
  IntegerParameter ps 0x01 p.maxIdleTimeout 0 ∧
  p.resetToken = parameterValue ps 0x02 ∧
  IntegerParameter ps 0x03 p.maxUdpPayload 65527 ∧
  IntegerParameter ps 0x04 p.initialMaxData 0 ∧
  IntegerParameter ps 0x05 p.initialMaxStreamDataBidiLocal 0 ∧
  IntegerParameter ps 0x06 p.initialMaxStreamDataBidiRemote 0 ∧
  IntegerParameter ps 0x07 p.initialMaxStreamDataUni 0 ∧
  IntegerParameter ps 0x08 p.bidiStreams 0 ∧
  IntegerParameter ps 0x09 p.uniStreams 0 ∧
  IntegerParameter ps 0x0a p.ackDelayExponent 3 ∧
  IntegerParameter ps 0x0b p.maxAckDelay 25 ∧
  (p.disableActiveMigration = (parameterValue ps 0x0c).isSome ∧
    ∀ value, parameterValue ps 0x0c = some value → value = []) ∧
  (match parameterValue ps 0x0d with
   | none => p.preferredAddress = none ∧ p.preferredAddresses = []
   | some value => ∃ a, PreferredAddressEnc a value ∧
       p.preferredAddress = some (a.connectionId, a.resetToken) ∧
       p.preferredAddresses = a.offered.map (fun h => ⟨h.1, h.2⟩)) ∧
  IntegerParameter ps 0x0e p.activeIdLimit 2 ∧
  p.sourceId = parameterValue ps 0x0f ∧
  p.retryId = parameterValue ps 0x10 ∧
  (match parameterValue ps 0x11 with
   | none => p.versionInformation = none
   | some value =>
       (∃ info, VersionInformationParsed sender info value ∧
          p.versionInformation = some (.parsed info.chosen info.available)) ∨
       ((¬ ∃ info, VersionInformationParsed sender info value) ∧
          p.versionInformation = some .malformed))

/-- RFC 9000 sections 18 and 18.2: `body` has no reading as the transport
parameters `sender` sent: it is no parameter sequence, or a value of the
sequence has no reading (`ParametersDecode`). Sections 7.4 and 20.1 make it
TRANSPORT_PARAMETER_ERROR (`Step.unreadableParameters`). -/
def Unreadable (sender : Role) (body : List UInt8) : Prop :=
  ¬ ∃ ps p, TransportParametersEnc ps body ∧ ParametersDecode sender ps p

/-- RFC 9000 section 18.2: an integer parameter has one reading. -/
theorem integer_parameter_unique {ps : List (Nat × List UInt8)} {id field field' default : Nat}
    (h : IntegerParameter ps id field default)
    (h' : IntegerParameter ps id field' default) : field = field' := by
  unfold IntegerParameter at h h'
  split at h
  · rename_i none_
    simp only [none_] at h'
    exact h.trans h'.symm
  · rename_i value some_
    simp only [some_] at h'
    exact integer_value_unique h h'


#print axioms integer_parameter_unique

end TransportParameters

end QuicConnSpec
