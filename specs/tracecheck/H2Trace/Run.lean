import H2Trace.FastHpack

/-!
# What a captured HTTP/2 connection must satisfy

A capture gives one endpoint's view of a connection: in its own order, the
octets of each frame it sent and of each frame it received. The relation is
the spec's own: the observations are a run of `Conn.Step` from
`Conn.init`, with RFC 7541 decoding (`rfcHpackDecoder`), where

* each sent frame is a `send f` step for the frame `f` whose encoding
  (`encode`) is exactly the octets sent, so `SendValid` holds for it;
* each received frame is a `recv` step whose response accepts the frame
  (`Response.accept`, or `Response.discard` for a frame on a stream this
  endpoint has cut off with GOAWAY), with no error frames sent.

So a capture conforms when everything the endpoint sent was allowed and
everything it received is something a conforming endpoint must accept.

`check` decides this by computing each step's successor state, and
`check_sound` proves that `check` returning `true` gives the run. It
decodes HPACK with `fastHpackDecoder`, which is proved equal to
`rfcHpackDecoder` (`fastHpackDecoder_eq`) and is much cheaper for the
kernel to evaluate.
-/

namespace H2Trace
open Http2

/-- One frame as the endpoint saw it, in its own order. -/
inductive Obs where
  | sent (octets : Bytes)
  | received (octets : Bytes)
deriving DecidableEq, Repr

/-- A finite run of the endpoint through `events`, from `c`: each step is a
`Conn.Step` of the spec under some receiver judgement `env`. -/
inductive RunFrom (dec : HpackDecoder) : Conn → List Event → Prop
  | nil (c : Conn) : RunFrom dec c []
  | cons {c c' : Conn} {e : Event} {es : List Event} (env : Env) :
      Conn.Step dec env c e c' → RunFrom dec c' es → RunFrom dec c (e :: es)

/-- The frame whose octets are `bs`: one whole frame, decoded with the
spec's decoder. -/
def frameOf (bs : Bytes) : Option Frame :=
  match splitFrame bs with
  | some (h, p, []) => decodeFrame h p
  | _ => none

/-- The response an endpoint gives a received frame it does not reject. -/
def acceptance (c : Conn) (h : FrameHeader) (f : Frame) : Response :=
  if c.discardable h.streamId then .discard else .accept f

/-- The events a capture shows: a sent frame is `send f` for the frame whose
encoding is exactly the octets; a received frame is `recv` with the
accepting response computed from the state (`acceptance`). The state is
needed for that response, so events are built step by step in `check`;
`eventOf` gives the event for one observation in a state. -/
def eventOf (c : Conn) : Obs → Option Event
  | .sent bs =>
    match frameOf bs with
    | some f => if encode f = bs then some (.send f) else none
    | none => none
  | .received bs =>
    match parseHeader bs, frameOf bs with
    | some (h, _), some f => some (.recv bs (acceptance c h f) [])
    | _, _ => none

/-- The receiver judgement used by the checker: resources available, no
SETTINGS timeout, no round trip since any reset. -/
def env₀ : Env := ⟨false, false, fun _ => false⟩

/-- The fragments of the later CONTINUATION frames this endpoint sends on
stream `s`, up to the one that ends the block: a witness for the HPACK
validity of a block still being sent (`SendCompressionValid`). -/
def laterFragments (s : Nat) : List Obs → Bytes
  | [] => []
  | .sent bs :: rest =>
    match frameOf bs with
    | some (.continuation s' eh frag) =>
      if s' = s then (if eh then frag else frag ++ laterFragments s rest)
      else laterFragments s rest
    | _ => laterFragments s rest
  | .received _ :: rest => laterFragments s rest

/-- `SendCompressionValid`, with the later fragments as the witness for a
block that is not finished. -/
def compressionOk (c : Conn) (f : Frame) (later : Bytes) : Bool :=
  match f.fragment with
  | none => true
  | some fragment =>
    let block := c.sendPrefix f ++ fragment
    if f.endsBlock then fastHpackDecoder c.encoderLog block
    else fastHpackDecoder c.encoderLog (block ++ later)

/-- `ReceiveAllowedAt` for the two non-error responses, as a Boolean. -/
def allowedAt (c : Conn) (h : FrameHeader) (p : Bytes) (view : Settings) : Response → Bool
  | .accept f => !c.discardable h.streamId &&
      (receiveViolationsAt fastHpackDecoder env₀ c h p view).all (fun v => !v.mandatory) &&
      decide (decodeFrame h p = some f)
  | .discard => c.discardable h.streamId &&
      (frameLevelViolations fastHpackDecoder c h p (some view)).all
        (fun v => !(v.mandatory && v.scope == .connection))
  | _ => false

theorem allowedAt_sound {c : Conn} {h : FrameHeader} {p : Bytes} {view : Settings}
    {r : Response} (hr : allowedAt c h p view r = true) :
    ReceiveAllowedAt rfcHpackDecoder env₀ c h p view r := by
  cases r with
  | accept f =>
    simp only [allowedAt, fastHpackDecoder_eq, Bool.and_eq_true, Bool.not_eq_true',
      List.all_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨hd, hv⟩, hf⟩ := hr
    refine ⟨hd, fun v hv' => ?_, hf⟩
    simpa using hv v hv'
  | discard =>
    simp only [allowedAt, fastHpackDecoder_eq, Bool.and_eq_true, List.all_eq_true] at hr
    obtain ⟨hd, hv⟩ := hr
    refine ⟨hd, fun v hv' hm => ?_⟩
    have := hv v hv'
    intro hs
    simp [hm, hs] at this
  | streamError => simp [allowedAt] at hr
  | connectionError => simp [allowedAt] at hr
  | streamAndConnectionError => simp [allowedAt] at hr

/-- Whether a received frame is accepted (or discarded) in state `c`. -/
def recvOk (c : Conn) (bs : Bytes) (h : FrameHeader) (p : Bytes) (r : Response) : Bool :=
  !c.closed && c.magicReceived && decide (parseHeader bs = some (h, p)) &&
    decide (p.length = h.length) && c.localViews.any (fun view => allowedAt c h p view r)

/-- The checker: walk the observations, computing each state. -/
def check : Conn → List Obs → Bool
  | _, [] => true
  | c, .sent bs :: rest =>
    match frameOf bs with
    | some f =>
      decide (encode f = bs) && decide (sendViolations c f = []) &&
        compressionOk c f (laterFragments f.streamId rest) && check (c.afterSend f) rest
    | none => false
  | c, .received bs :: rest =>
    match parseHeader bs, frameOf bs with
    | some (h, p), some f =>
      let r := acceptance c h f
      recvOk c bs h p r &&
        check (((c.observeSettings fastHpackDecoder env₀ h p r).afterRecv h p r).sendAll []) rest
    | _, _ => false

/-- The relation: each observation, read as its event in the current state,
is a step of the spec's endpoint (`Conn.Step` with RFC 7541 decoding). -/
def Conforms : Conn → List Obs → Prop
  | _, [] => True
  | c, o :: rest => ∃ e c' env, eventOf c o = some e ∧
      Conn.Step rfcHpackDecoder env c e c' ∧ Conforms c' rest

/-- A whole connection from the client's side. -/
def ClientConforms (obs : List Obs) : Prop := Conforms (Conn.init .client) obs

/-- A whole connection from the server's side. -/
def ServerConforms (obs : List Obs) : Prop := Conforms (Conn.init .server) obs

theorem compressionOk_sound {c : Conn} {f : Frame} {later : Bytes}
    (h : compressionOk c f later = true) : SendCompressionValid c f := by
  unfold compressionOk at h
  rw [fastHpackDecoder_eq] at h
  unfold SendCompressionValid
  cases hf : f.fragment with
  | none => trivial
  | some fragment =>
    rw [hf] at h
    simp only at h ⊢
    split
    · rename_i he; simpa [he] using h
    · rename_i he; simp only [he, Bool.false_eq_true, ↓reduceIte] at h; exact ⟨later, h⟩

/-- Soundness: if the checker accepts, the observations are a run of the
spec's endpoint. -/
theorem check_sound : ∀ (c : Conn) (obs : List Obs), check c obs = true → Conforms c obs
  | _, [], _ => trivial
  | c, .sent bs :: rest, h => by
    unfold check at h
    split at h
    · rename_i f hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨he, hv⟩, hc⟩, hrest⟩ := h
      refine ⟨.send f, c.afterSend f, env₀, ?_, ?_, check_sound _ rest hrest⟩
      · simp [eventOf, hf, he]
      · exact Conn.Step.send ⟨hv, compressionOk_sound hc⟩
    · simp at h
  | c, .received bs :: rest, h => by
    unfold check at h
    split at h
    · rename_i hd p f hph hf
      simp only [Bool.and_eq_true, fastHpackDecoder_eq] at h
      obtain ⟨hr, hrest⟩ := h
      refine ⟨.recv bs (acceptance c hd f) [], _, env₀, ?_, ?_, check_sound _ rest hrest⟩
      · simp [eventOf, hph, hf]
      · unfold recvOk at hr
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.any_eq_true]
          at hr
        obtain ⟨⟨⟨⟨hcl, hmg⟩, hparse⟩, hlen⟩, view, hview, hallow⟩ := hr
        have hk : acceptance c hd f = .discard ∨ acceptance c hd f = .accept f := by
          unfold acceptance; split <;> simp
        have hra : ReceiveAllowed rfcHpackDecoder env₀ c hd p (acceptance c hd f) := by
          refine ⟨rfl, ?_⟩
          rcases hk with hk | hk <;> rw [hk] at hallow ⊢ <;>
            exact ⟨view, hview, allowedAt_sound hallow⟩
        have hrf : ResponseFrames (c.responseBase hd p (acceptance c hd f))
            (receiveViolations rfcHpackDecoder env₀ c hd p) (acceptance c hd f) [] := by
          rcases hk with hk | hk <;> rw [hk] <;> rfl
        exact Conn.Step.recv hcl hmg hparse hlen hra hrf
    · simp at h

end H2Trace
