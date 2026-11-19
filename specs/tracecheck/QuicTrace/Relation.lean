import QuicTrace.Encoding

namespace QuicTrace
open QuicSpec

structure PacketView where
  fromServer : Bool
  header : Bytes
  number : Nat
  payload : Bytes
  frames : List FrameView

/-- RFC 9000 17.2 and RFC 9369 3.2: the packet type of a version 1 or
version 2 header (`Version.ofWire?`, `LongType.ofBits`). Retry and Version
Negotiation carry no frames and have no packet type here. -/
def PacketView.packetType (p : PacketView) : Option PacketType := do
  let b ← p.header.head?
  if b.toNat < 128 then some .oneRtt
  else
    let v ← Version.ofWire? (beNat ((p.header.drop 1).take 4))
    match LongType.ofBits v (b.toNat / 16 % 4) with
    | .initial => some .initial
    | .zeroRtt => some .zeroRtt
    | .handshake => some .handshake
    | .retry => none

def PacketView.role (p : PacketView) : Role := if p.fromServer then .server else .client

def PacketView.frameList (p : PacketView) : List Frame := p.frames.map (·.frame)

def EncodedPayloadOk (p : PacketView) : Prop :=
  p.frames ≠ [] ∧ p.payload = p.frames.flatMap (·.bytes) ∧ EncodingsOk p.frames

instance (p : PacketView) : Decidable (EncodedPayloadOk p) := by
  unfold EncodedPayloadOk
  infer_instance

theorem EncodedPayloadOk.sound {p : PacketView} (ok : EncodedPayloadOk p) :
    FramesEnc p.frameList p.payload := by
  rw [ok.2.1]
  exact ok.2.2.sound

def firstCrypto : List Frame → Option (Nat × Bytes)
  | [] => none
  | .crypto off bytes :: _ => some (off, bytes)
  | _ :: rest => firstCrypto rest

private theorem firstCrypto_skip {f : Frame} {fs : List Frame} (h : ¬ f.IsCrypto) :
    firstCrypto (f :: fs) = firstCrypto fs := by
  cases f <;> simp_all [firstCrypto, Frame.IsCrypto]

theorem firstCrypto_iff (fs : List Frame) :
    ((firstCrypto fs).any (fun (off, _) => off == 0) = true) ↔
    ∃ before bytes after, fs = before ++ .crypto 0 bytes :: after ∧
      ∀ f ∈ before, ¬ f.IsCrypto := by
  induction fs with
  | nil =>
    constructor
    · simp [firstCrypto]
    · rintro ⟨before, _, _, eq, _⟩
      cases before <;> simp at eq
  | cons f fs ih =>
    constructor
    · intro ok
      by_cases hc : f.IsCrypto
      · cases f <;> simp only [Frame.IsCrypto] at hc
        rename_i off data
        simp [firstCrypto] at ok
        exact ⟨[], data, fs, by simp [ok], by simp⟩
      · rw [firstCrypto_skip hc] at ok
        obtain ⟨before, b, after, eq, no⟩ := ih.mp ok
        exact ⟨f :: before, b, after, by simp [eq], by simpa using And.intro hc no⟩
    · rintro ⟨before, b, after, eq, no⟩
      cases before with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj eq
        rfl
      | cons head rest =>
        have notCrypto := no head List.mem_cons_self
        have eq' : f :: fs = head :: (rest ++ .crypto 0 b :: after) := eq
        obtain ⟨rfl, sameTail⟩ := List.cons.inj eq'
        have good := ih.mpr ⟨rest, b, after, sameTail,
          fun x hx => no x (List.mem_cons_of_mem _ hx)⟩
        rwa [firstCrypto_skip notCrypto]

def zeroCrypto (f : Frame) : Bool :=
  match f with
  | .crypto off bs => off == 0 && !bs.isEmpty
  | _ => false

theorem zeroCrypto_iff (fs : List Frame) :
    fs.any zeroCrypto = true ↔ ∃ d, d ≠ [] ∧ Frame.crypto 0 d ∈ fs := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨f, hf, h⟩
    cases f <;> simp [zeroCrypto] at h
    rename_i off bytes
    exact ⟨bytes, h.2, h.1 ▸ hf⟩
  · rintro ⟨d, hd, hf⟩
    exact ⟨_, hf, by simp [zeroCrypto, hd]⟩

instance (frames : List Frame) : Decidable (ClientFirstInitialOk frames) :=
  decidable_of_iff _ (zeroCrypto_iff frames)

def OpeningOk (ps : List PacketView) : Prop :=
  match ps.find? (fun p => !p.fromServer) with
  | none => False
  | some p => p.packetType = some .initial ∧ ClientFirstInitialOk p.frameList

instance (ps : List PacketView) : Decidable (OpeningOk ps) := by
  unfold OpeningOk
  split <;> infer_instance

def FrameRules (p : PacketView) (kind : PacketType) (f : Frame) : Prop :=
  f.PermittedIn kind ∧
  match f with
  | .ack n _ first ranges _ => ¬ AckNegative n first ranges
  -- 19.4: RESET_STREAM for the receiver's send-only stream is STREAM_STATE_ERROR.
  | .resetStream id _ _ => ¬ RecvOnly p.role id
  -- 19.5: STOP_SENDING for the receiver's receive-only stream is STREAM_STATE_ERROR.
  | .stopSending id _ => ¬ SendOnly p.role id
  | .crypto off data => off + data.length ≤ varintMax
  -- 19.7: "Clients MUST NOT send NEW_TOKEN frames"; an empty Token is
  -- FRAME_ENCODING_ERROR.
  | .newToken token => p.fromServer = true ∧ token ≠ []
  | .stream id off data _ => ¬ RecvOnly p.role id ∧ off + data.length ≤ varintMax
  -- 19.10: MAX_STREAM_DATA for the receiver's receive-only stream is STREAM_STATE_ERROR.
  | .maxStreamData id _ => ¬ SendOnly p.role id
  -- 19.11 and 19.14: a stream count above 2^60 is FRAME_ENCODING_ERROR.
  | .maxStreams _ n => n ≤ 2 ^ 60
  | .streamsBlocked _ n => n ≤ 2 ^ 60
  -- 19.13: STREAM_DATA_BLOCKED for the receiver's send-only stream is STREAM_STATE_ERROR.
  | .streamDataBlocked id _ => ¬ RecvOnly p.role id
  | .newConnectionId seq retire _ _ => retire ≤ seq
  | .handshakeDone => p.fromServer = true
  | _ => True

instance (p : PacketView) (t : PacketType) (f : Frame) : Decidable (FrameRules p t f) := by
  cases f <;> unfold FrameRules <;> infer_instance

def HeaderOk (p : PacketView) (kind : PacketType) : Prop :=
  let b := (p.header.getD 0 0).toNat
  (if kind = .oneRtt then b / 8 % 4 else b / 4 % 4) = 0 ∧
  p.number < 2 ^ 62 ∧
  let width := b % 4 + 1
  width < p.header.length ∧
  beNat (p.header.drop (p.header.length - width)) = pnTruncate p.number width

instance (p : PacketView) (t : PacketType) : Decidable (HeaderOk p t) := by
  unfold HeaderOk
  infer_instance

def PacketOk (p : PacketView) : Prop :=
  EncodedPayloadOk p ∧
  match p.packetType with
  | none => False
  | some kind => HeaderOk p kind ∧ ∀ f ∈ p.frameList, FrameRules p kind f

instance (p : PacketView) : Decidable (PacketOk p) := by
  unfold PacketOk
  have : Decidable (match p.packetType with
      | none => False
      | some kind => HeaderOk p kind ∧ ∀ f ∈ p.frameList, FrameRules p kind f) := by
    split <;> infer_instance
  infer_instance

def PacketNumber (p : PacketView) : Bool × Option Space × Nat :=
  (p.fromServer, p.packetType.map (·.space), p.number)

def Conforms (ps : List PacketView) : Prop :=
  OpeningOk ps ∧ (ps.map PacketNumber).Nodup ∧ ∀ p ∈ ps, PacketOk p

instance (ps : List PacketView) : Decidable (Conforms ps) := by
  unfold Conforms
  infer_instance

theorem Conforms.payload {ps : List PacketView} (ok : Conforms ps) {p : PacketView} (hp : p ∈ ps) :
    FramesEnc p.frameList p.payload := (ok.2.2 p hp).1.sound

theorem PacketOk.permitted {p : PacketView} {kind : PacketType} (ok : PacketOk p)
    (ht : p.packetType = some kind) {f : Frame} (hf : f ∈ p.frameList) :
    f.PermittedIn kind := by
  have checks := ok.2
  rw [ht] at checks
  exact (checks.2 f hf).1

end QuicTrace
