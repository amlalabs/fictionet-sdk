import H2Model
import HttpHistory

/-! # The HTTP/2 release target

One connected HTTP/2 client/server pair over the same link, IPv4, TCP,
owned byte stream and routed medium as the HTTP/1 control. Every lower-layer
call is the HTTP/1 history's call of the same name (`Call.lower`), so the
HTTP/1 TCP relation, FIFO transfers and edge history are reused unchanged.
Above the byte stream each socket runs one HTTP/2 endpoint: the engine
(`Http2Spec.Interface`), its frame reader and its two HPACK contexts. -/

namespace EndToEnd.Http2
open Composition
open Hpack (Ctx)
open Http2Spec.Interface

open Http (Side TcpCall)

/-- A call on one HTTP/2 endpoint (RFC 9113 §3.4, §4, §6; the engine's
`Interface.Engine` API):
* `read buffer result`: the reader's result on the octets it holds;
* `step input accepted`: one input other than `drainWire`, and whether the
  engine accepted it;
* `write out accepted`: `poll`, then the `drainWire` that removes what it gave;
* `event notice`: the next notice for the application. -/
inductive H2Call where
  | read (buffer : Bytes) (result : Option (Input × Nat))
  | step (input : Input) (accepted : Bool)
  | write (out : Outgoing) (accepted : Bool)
  | event (notice : Option Notice)
  deriving DecidableEq

inductive Call where
  | ingress (frames : List Bytes)
  | network (e : NetworkSpec.VisibleEntry)
  | writeExternal (port : Nat) (bytes : Bytes)
  | link (side : Side) (input : LinkEngineSpec.Action) (output : Option LinkEngineSpec.Output)
  | receiveFrame (side : Side) (wire : Bytes)
  | ip (side : Side) (input : IpSpec.Message) (received : List IpSpec.Output) (sent : List IpSpec.Frame)
  | tcp (side : Side) (call : TcpCall)
  | stream (side : Side) (connection : Nat) (action : ByteStream.Service.Input)
      (result : ByteStream.Service.Output)
  | h2 (side : Side) (connection : Nat) (call : H2Call)

/-- The same call in the HTTP/1 history's alphabet, for every layer below
HTTP. -/
def Call.lower : Call → Option Http.Call
  | .ingress fs => some (.ingress fs)
  | .network e => some (.network e)
  | .writeExternal p b => some (.writeExternal p b)
  | .link s i o => some (.link s i o)
  | .receiveFrame s w => some (.receiveFrame s w)
  | .ip s i r t => some (.ip s i r t)
  | .tcp s c => some (.tcp s c)
  | .stream s n a r => some (.stream s n a r)
  | .h2 .. => none

structure Event where
  time : Nat
  call : Call

def Event.lower (e : Event) : Option Http.Event := e.call.lower.map (⟨e.time, ·⟩)

def lowered (h : List Event) : List Http.Event := h.filterMap Event.lower

/-- The persisted log: every raw frame the agent offers, and every request
head the server application reads, with its connection and stream. -/
inductive Entry where
  | attempt (time : Nat) (frame : Bytes)
  | request (time connection stream : Nat) (fields : List Field)
  deriving DecidableEq

def capture (e : Event) : List Entry :=
  match e.call with
  | .ingress frames => frames.map (.attempt e.time)
  | .h2 .server id (.event (some ⟨.request n, some fs, _⟩)) => [.request e.time id n fs]
  | _ => []

def project {T : Type} (h : List Event) (f : Call → Option T) :=
  h.filterMap fun e => f e.call

def h2Obs (side : Side) (id : Nat) : Call → Option H2Call
  | .h2 ep n c => if ep = side ∧ n = id then some c else none
  | _ => none

/-! ## One HTTP/2 endpoint as the spec sees it -/

/-- The spec state of an endpoint and its HPACK decoding and encoding
contexts (RFC 7541 §2.2, RFC 9113 §4.3). -/
structure Socket where
  view : State
  dec : Ctx
  enc : Ctx

/-- The spec state a configuration starts in. -/
def Socket.start (cfg : Config) (s : State) : Socket :=
  ⟨s, Ctx.initial Http2.defaultHeaderTableSize, Layers.encoderInitial cfg.encoderLimit⟩

/-- RFC 9113 §3.4, §4.1, §4.2, §4.3, §6 and RFC 7541 §3.2, §4.2: one call on an
endpoint as the engine's obligations state it. A read leaves the endpoint as
it was: on a server that expects the client magic and cannot be given it, a
connection PROTOCOL_ERROR; a wait only while no complete frame follows the
expected magic; otherwise one frame read under the receive limit and turned
into its input, its field block decoded in the current context. A step is a
`Submission`; it moves the decoding context only by the table size notices it
queued, after decompressing a received block. A write is what `Pending` gives
for the wire queue, then its drain. -/
def H2Move (cfg : Config) (s : Socket) : H2Call → Socket → Prop
  | .read bs none, t => t = s ∧ MagicRejected s.view bs = false ∧
      Http2.splitFrame (bs.drop (magicLength s.view)) = none
  | .read bs (some (input, n)), t => t = s ∧
      (MagicRejected s.view bs = true →
        input = .decoderError .protocolError ∧ n = min bs.length Http2.clientMagic.length) ∧
      (MagicRejected s.view bs = false → ∃ h d ctx,
        ReadWire (Http2Spec.ReceiveLimits s.view.engine).maxFrameSize (magicLength s.view) bs h d n ∧
        FrameInput cfg.hpack s.dec s.view h d input ctx)
  | .step input accepted, t => input ≠ .drainWire ∧ Submission s.view input accepted t.view ∧
      (match input with
       | .receive f _ => ∃ ctx, (ctx = s.dec ∨ ∃ fields,
           Hpack.Decodes cfg.hpack false s.dec (Layers.blockBytes s.view f) fields ctx) ∧
           t.dec = (newNotices s.view t.view input).foldl Layers.decoderAfter ctx
       | _ => t.dec = (newNotices s.view t.view input).foldl Layers.decoderAfter s.dec) ∧
      t.enc = (newNotices s.view t.view input).foldl (Layers.encoderAfter cfg.encoderLimit) s.enc
  | .write out accepted, t => Pending s.view s.enc out t.enc ∧
      Submission s.view .drainWire accepted t.view ∧
      t.dec = (newNotices s.view t.view .drainWire).foldl Layers.decoderAfter s.dec
  | .event n, t => t = s ∧ n = s.view.events.head?

/-! ## One HTTP/2 endpoint as an implementation runs it -/

/-- A call on an implementation `e` of the engine API. -/
def EngineCall {σ : Type} (e : Engine σ) (s : σ) : H2Call → σ → Prop
  | .read bs r, t => e.read s bs = r ∧ t = s
  | .step input accepted, t => input ≠ .drainWire ∧ e.step s input = (accepted, t)
  | .write out accepted, t => e.poll s = out ∧ e.step s .drainWire = (accepted, t)
  | .event n, t => e.event s = n ∧ t = s

def socketOf {σ : Type} (e : Engine σ) (s : σ) : Socket := ⟨e.view s, e.decoder s, e.encoder s⟩

/-- An engine that meets its obligations makes only spec moves, and stays
reachable. -/
theorem engine_move {σ : Type} {e : Engine σ} (ob : Obligations e) {cfg : Config} {s t : σ}
    {c : H2Call} (reach : e.Reachable cfg s) (call : EngineCall e s c t) :
    H2Move cfg (socketOf e s) c (socketOf e t) ∧ e.Reachable cfg t := by
  cases c with
  | read bs r =>
    obtain ⟨hr, ht⟩ := call
    rw [ht, ← hr]
    refine ⟨?_, reach⟩
    cases out : e.read s bs with
    | none =>
      obtain ⟨magic, split⟩ := ob.readMore cfg s bs reach out
      exact ⟨rfl, magic, split⟩
    | some r =>
      obtain ⟨input, n⟩ := r
      refine ⟨rfl, fun rejected => ?_, fun accepted => ?_⟩
      · have := ob.magic cfg s bs reach rejected
        rw [out] at this
        simp only [Option.some.injEq, Prod.mk.injEq] at this
        exact this
      · obtain ⟨h, d, ctx, wire, frame, -⟩ := ob.read cfg s bs input n reach accepted out
        exact ⟨h, d, ctx, wire, frame⟩
  | step input accepted =>
    obtain ⟨notWire, stepped⟩ := call
    have next : e.Reachable cfg t := by
      have := Engine.Reachable.step s input reach
      rw [stepped] at this
      exact this
    refine ⟨⟨notWire, ?_, ?_, ?_⟩, next⟩
    · obtain ⟨options, admitted, advanced⟩ := ob.step cfg s input reach
      rw [stepped] at admitted advanced
      exact ⟨options, admitted, advanced⟩
    · by_cases received : ∃ f d, input = .receive f d
      · obtain ⟨f, d, rfl⟩ := received
        obtain ⟨ctx, source, after⟩ := ob.decoderReceive cfg s f d reach
        rw [stepped] at after
        exact ⟨ctx, source, after⟩
      · have := ob.decoder cfg s input reach (fun f d h => received ⟨f, d, h⟩)
        rw [stepped] at this
        split
        · rename_i f d
          exact absurd ⟨f, d, rfl⟩ received
        · exact this
    · have := ob.encoder cfg s input reach notWire
      rw [stepped] at this
      exact this
  | write out accepted =>
    obtain ⟨polled, stepped⟩ := call
    have next : e.Reachable cfg t := by
      have := Engine.Reachable.step s .drainWire reach
      rw [stepped] at this
      exact this
    refine ⟨⟨?_, ?_, ?_⟩, next⟩
    · have := ob.poll cfg s reach
      rw [polled, stepped] at this
      exact this
    · obtain ⟨options, admitted, advanced⟩ := ob.step cfg s .drainWire reach
      rw [stepped] at admitted advanced
      exact ⟨options, admitted, advanced⟩
    · have := ob.decoder cfg s .drainWire reach (by intro _ _ h; cases h)
      rw [stepped] at this
      exact this
  | event n =>
    obtain ⟨hn, ht⟩ := call
    rw [ht, ← hn]
    exact ⟨⟨rfl, ob.event cfg s reach⟩, reach⟩

theorem engine_path {σ : Type} {e : Engine σ} (ob : Obligations e) {cfg : Config} {s t : σ}
    {cs : List H2Call} (reach : e.Reachable cfg s) (run : Path (EngineCall e) s cs t) :
    Path (H2Move cfg) (socketOf e s) cs (socketOf e t) := by
  induction run with
  | nil => exact .nil
  | cons call _ ih =>
    obtain ⟨move, next⟩ := engine_move ob reach call
    exact .cons move (ih next)

/-- From its constructor, an implementation's calls are spec moves from the
configuration's start state and the empty HPACK contexts. -/
theorem engine_start_path {σ : Type} {e : Engine σ} (ob : Obligations e) {cfg : Config} {s t : σ}
    {cs : List H2Call} (made : e.start cfg = some s) (run : Path (EngineCall e) s cs t) :
    ∃ s₀, cfg.start = some s₀ ∧ Path (H2Move cfg) (Socket.start cfg s₀) cs (socketOf e t) := by
  have view := ob.start cfg
  rw [made] at view
  obtain ⟨dec, enc⟩ := ob.contexts cfg s made
  refine ⟨e.view s, view.symm, ?_⟩
  have := engine_path ob (.start s made) run
  simpa [socketOf, Socket.start, dec, enc] using this

end EndToEnd.Http2
