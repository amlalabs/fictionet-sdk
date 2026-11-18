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

#print axioms frame_permitted
#print axioms decode_number_refines
#print axioms WireEncoding.varint_exists
#print axioms WireEncoding.varints_exists
#print axioms WireEncoding.frame_from_body
#print axioms WireEncoding.frame_exists
#print axioms frame_encodable
#print axioms send_refines

end QuicConnSpec
