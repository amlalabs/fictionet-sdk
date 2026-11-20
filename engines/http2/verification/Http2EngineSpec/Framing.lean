import Http2ProtoSpec

namespace Http2
open Violation

/-! ## Stream states (§5.1, §5.1.1) -/

/-- §5.1: how a closed stream was closed, as far as the rules for frames
received on it differ. -/
inductive ClosedBy where
  /-- This endpoint sent RST_STREAM. `peerMaySend` holds when the stream was
  open or half-closed (local) at that time. §5.1: the endpoint then "could
  receive any type of frame" sent before the peer processed the RST_STREAM
  and "MUST minimally process and then discard" them; §6.6: it "MUST handle
  PUSH_PROMISE frames that might have been created before the RST_STREAM
  frame is received and processed". From any other state, §5.1: it "might
  receive a WINDOW_UPDATE or RST_STREAM frame from its peer in the time
  before the peer receives and processes the frame that closes the
  stream". -/
  | localReset (peerMaySend : Bool)
  /-- This endpoint's END_STREAM closed the stream (sent on a half-closed
  (remote) stream). §5.1: it "might receive a WINDOW_UPDATE or RST_STREAM
  frame" sent before the peer processed it. -/
  | localEndStream
  /-- The peer's frame closed the stream: its END_STREAM on a half-closed
  (local) stream, its END_STREAM on HEADERS that opened a reserved (remote)
  stream, or its RST_STREAM. `localEndStreamSent` holds when this endpoint
  had sent END_STREAM on the stream (it was half-closed (local)). §5.1: "An
  endpoint that sends a frame with the END_STREAM flag set ... might receive
  a WINDOW_UPDATE or RST_STREAM frame from its peer in the time before the
  peer receives and processes the frame that closes the stream": the peer
  may have sent its END_STREAM from its own open state and then, from
  half-closed (local), a RST_STREAM, before it processed this endpoint's
  END_STREAM. -/
  | peerClosed (localEndStreamSent : Bool)
  /-- §5.1.1: the stream never left the idle state and was closed when a
  stream with a higher identifier of the same initiator was opened or
  reserved: "an endpoint may skip a stream identifier, with the effect being
  that the skipped stream is immediately closed". -/
  | skipped
  deriving DecidableEq, Repr

/-- §5.1: the states of a stream in one endpoint's view. `closed` records
how it closed, whether this endpoint has sent RST_STREAM on it (§5.4: "The
first stream error reported for a given stream prevents any other errors on
that stream from being reported"; §5.4.2: "A RST_STREAM is the last frame
that an endpoint can send on a stream"), and whether this endpoint knows the
peer processed the frame that closed it (§5.1: "Endpoints MAY use other
signals to detect that a peer has received the frames that caused the stream
to enter the closed state"). -/
inductive StreamState where
  | idle
  | reservedLocal
  | reservedRemote
  | «open»
  | halfClosedLocal
  | halfClosedRemote
  | closed (by_ : ClosedBy) (resetSent : Bool) (peerSawClose : Bool)
  deriving DecidableEq, Repr

/-- §5.1.1: the endpoint that initiates stream `s`: odd identifiers are the
client's, even identifiers the server's. -/
def initiatorOf (s : Nat) : Role := if s % 2 == 1 then .client else .server

/-- One endpoint's view of all streams of a connection. A stream that has
never left the idle state through its own transition has `used = none`; its
state follows from §5.1.1 (`Streams.state`). -/
structure Streams where
  /-- §5.1.1: the highest identifier the client has opened (0: none). -/
  maxClient : Nat
  /-- §5.1.1: the highest identifier the server has opened or reserved
  (0: none). -/
  maxServer : Nat
  /-- The state of each stream that has left the idle state. -/
  used : Nat → Option StreamState
  /-- §6.4: this endpoint has received a RST_STREAM on the stream ("After
  receiving a RST_STREAM on a stream, the receiver MUST NOT send additional
  frames for that stream, except for PRIORITY"). -/
  resetReceived : Nat → Bool

/-- §5.1: "All streams start in the idle state." -/
def Streams.init : Streams := ⟨0, 0, fun _ => none, fun _ => false⟩

/-- The highest identifier initiator `r` has used. -/
def Streams.maxOf (ss : Streams) : Role → Nat
  | .client => ss.maxClient
  | .server => ss.maxServer

/-- §5.1, §5.1.1: the state of stream `s`. A stream that never left the idle
state is idle while its identifier is above every identifier its initiator
has used, and closed otherwise: "When a stream transitions out of the idle
state, all streams in the idle state that might have been opened by the peer
with a lower-valued stream identifier immediately transition to closed", and
"Stream identifiers cannot be reused." -/
def Streams.state (ss : Streams) (s : Nat) : StreamState :=
  match ss.used s with
  | some st => st
  | none =>
    if s == 0 || s > ss.maxOf (initiatorOf s) then .idle else .closed .skipped false false

/-- Set the state of stream `s`. -/
def Streams.set (ss : Streams) (s : Nat) (st : StreamState) : Streams :=
  { ss with used := fun i => if i == s then some st else ss.used i }

/-- §5.1.1: record that stream `s` was opened or reserved by its initiator. -/
def Streams.bump (ss : Streams) (s : Nat) : Streams :=
  match initiatorOf s with
  | .client => { ss with maxClient := max ss.maxClient s }
  | .server => { ss with maxServer := max ss.maxServer s }

/-- §5.1: the state after this endpoint sends RST_STREAM ("Either endpoint
can send a RST_STREAM frame ... causing it to transition immediately to
closed"). -/
def StreamState.afterLocalReset : StreamState → StreamState
  | .closed by_ _ saw => .closed by_ true saw
  | .open | .halfClosedLocal => .closed (.localReset true) true false
  | _ => .closed (.localReset false) true false

/-- §5.1: the transition caused by sending frame `f`. HEADERS opens an idle
stream (half-closed (local) at once with END_STREAM) and opens a reserved
(local) stream "in a half-closed (remote) state"; END_STREAM moves open to
half-closed (local) and half-closed (remote) to closed; PUSH_PROMISE
reserves the promised stream as reserved (local); RST_STREAM closes the
stream. CONTINUATION causes no transition ("they are effectively part of the
HEADERS or PUSH_PROMISE that they follow"). -/
def Streams.onSend (ss : Streams) : Frame → Streams
  | .headers s es _ _ _ _ =>
    match ss.state s with
    | .idle => (ss.bump s).set s (if es then .halfClosedLocal else .open)
    | .reservedLocal =>
      ss.set s (if es then .closed .localEndStream false false else .halfClosedRemote)
    | .open => if es then ss.set s .halfClosedLocal else ss
    | .halfClosedRemote => if es then ss.set s (.closed .localEndStream false false) else ss
    | _ => ss
  | .data s es _ _ =>
    if es then
      match ss.state s with
      | .open => ss.set s .halfClosedLocal
      | .halfClosedRemote => ss.set s (.closed .localEndStream false false)
      | _ => ss
    else ss
  | .pushPromise _ _ _ p _ => (ss.bump p).set p .reservedLocal
  | .rstStream s _ => ss.set s (ss.state s).afterLocalReset
  | _ => ss

/-- §5.1: the transition caused by receiving and accepting frame `f`.
HEADERS opens an idle stream (half-closed (remote) at once with END_STREAM)
and moves reserved (remote) to half-closed (local); END_STREAM moves open to
half-closed (remote) and half-closed (local) to closed; PUSH_PROMISE
reserves the promised stream as reserved (remote), "even when the
PUSH_PROMISE frame is received on a closed stream"; RST_STREAM closes the
stream. -/
def Streams.onRecv (ss : Streams) : Frame → Streams
  | .headers s es _ _ _ _ =>
    match ss.state s with
    | .idle => (ss.bump s).set s (if es then .halfClosedRemote else .open)
    | .reservedRemote =>
      ss.set s (if es then .closed (.peerClosed false) false false else .halfClosedLocal)
    | .open => if es then ss.set s .halfClosedRemote else ss
    | .halfClosedLocal =>
      if es then ss.set s (.closed (.peerClosed true) false false) else ss
    | _ => ss
  | .data s es _ _ =>
    if es then
      match ss.state s with
      | .open => ss.set s .halfClosedRemote
      | .halfClosedLocal => ss.set s (.closed (.peerClosed true) false false)
      | _ => ss
    else ss
  | .pushPromise _ _ _ p _ => (ss.bump p).set p .reservedRemote
  | .rstStream s _ =>
    let ss' : Streams :=
      { ss with resetReceived := fun i => if i == s then true else ss.resetReceived i }
    match ss.state s with
    | .closed .. => ss'
    | _ => ss'.set s (.closed (.peerClosed false) false true)
  | _ => ss

/-- §5.1: this endpoint has a signal that the peer processed the frames that
closed stream `s`. -/
def Streams.markPeerSaw (ss : Streams) (s : Nat) : Streams :=
  match ss.state s with
  | .closed by_ r _ => ss.set s (.closed by_ r true)
  | _ => ss

/-! ## Settings (§6.5) -/

/-- §6.5.2: the value of each defined setting; `none` means unlimited. The
default values are the initial values of §6.5.2. -/
structure Settings where
  headerTableSize : Nat := defaultHeaderTableSize
  enablePush : Nat := 1
  maxConcurrentStreams : Option Nat := none
  initialWindowSize : Nat := defaultWindow
  maxFrameSize : Nat := minMaxFrameSize
  maxHeaderListSize : Option Nat := none
  deriving DecidableEq, Repr

/-- §6.5.2: the initial values. For a server, §6.5.2 says the initial
ENABLE_PUSH value "has no effect, and is equivalent to the value 0". -/
def Settings.initial : Settings := {}

/-- §6.5: "Each parameter in a SETTINGS frame replaces any existing value for
that parameter"; unknown identifiers are ignored (§6.5.2). -/
def Settings.apply (s : Settings) (p : Setting) : Settings :=
  match SettingId.ofNat p.id with
  | .headerTableSize => { s with headerTableSize := p.value }
  | .enablePush => { s with enablePush := p.value }
  | .maxConcurrentStreams => { s with maxConcurrentStreams := some p.value }
  | .initialWindowSize => { s with initialWindowSize := p.value }
  | .maxFrameSize => { s with maxFrameSize := p.value }
  | .maxHeaderListSize => { s with maxHeaderListSize := some p.value }
  | .unknown _ => s

/-- §6.5, §6.5.3: settings are processed in the order they appear; the value
of each setting is the last one seen. -/
def Settings.applyAll (s : Settings) (ps : List Setting) : Settings :=
  ps.foldl Settings.apply s

/-- §4.3.1: the dynamic table size after a field block: "An HPACK encoder
declares the size of the dynamic table with a Dynamic Table Size Update
instruction". The last size the block's leading updates set, else `cur`. -/
def tableSizeAfter (cur : Nat) (block : Bytes) : Nat :=
  (leadingSizeUpdates block.length block).getLastD cur

/-- The SETTINGS_HEADER_TABLE_SIZE values in a SETTINGS frame, in order. -/
def headerTableSizes (ps : List Setting) : List Nat :=
  (ps.filter (fun p => SettingId.ofNat p.id == .headerTableSize)).map (·.value)

/-- The smaller of a pending bound and `m`. -/
def minOpt (o : Option Nat) (m : Nat) : Nat :=
  match o with
  | some k => min k m
  | none => m

/-- §4.3.1: after acknowledging (or receiving the acknowledgement of) a
SETTINGS frame, the bound the next field block must open with: each
SETTINGS_HEADER_TABLE_SIZE value below the current dynamic table size
`cur` ("reduces the maximum below the current size of the dynamic table")
lowers it. RFC 7541 §4.2: when the maximum changes more than once, "the
smallest maximum size that occurs in that interval MUST be signaled". -/
def reducedBound (due : Option Nat) (cur : Nat) (ps : List Setting) : Option Nat :=
  (headerTableSizes ps).foldl (fun acc m => if m < cur then some (minOpt acc m) else acc) due

/-- What the HPACK decoder context of an endpoint has seen, in order (§4.3.1):
a new maximum table size taking effect, or a complete field block. -/
inductive HpackEvent where
  /-- A SETTINGS_HEADER_TABLE_SIZE value this endpoint sent took effect: the
  peer acknowledged it (§4.3.1: "takes effect when the endpoint acknowledges
  settings"). -/
  | maxSize (n : Nat)
  /-- A complete field block was decompressed (§4.3). -/
  | block (b : Bytes)
  deriving DecidableEq, Repr

/-- RFC 7541 decoder signature, retained for callers of the original API.
`ReceiveAllowed` and `Conn.Run.Conforms` require the concrete decoder below;
an arbitrary Boolean function cannot replace the compression rules. -/
abbrev HpackDecoder := List HpackEvent → Bytes → Bool

/-- RFC 7541 Section 4.1: dynamic entry size uses decoded name and value
lengths plus the specified thirty-two octet overhead. -/
def hpackEntrySize (entry : Bytes × Bytes) : Nat :=
  entry.1.length + entry.2.length + 32

/-- RFC 7541 Sections 4.3 and 4.4: retain the newest prefix that fits, thereby
evicting from the oldest end. Once an entry no longer fits, it and every
older entry must be evicted. -/
def hpackRetain (capacity : Nat) : List (Bytes × Bytes) → List (Bytes × Bytes)
  | [] => []
  | entry :: rest =>
    if hpackEntrySize entry ≤ capacity then
      entry :: hpackRetain (capacity - hpackEntrySize entry) rest
    else []

/-- RFC 7541 Sections 2.3 and 4, with RFC 9113 Section 4.3.1's acknowledged
maximum and the smallest reduction that the next block must signal. -/
structure HpackContext where
  entries : List (Bytes × Bytes) := []
  capacity : Nat := defaultHeaderTableSize
  maximum : Nat := defaultHeaderTableSize
  reducedMaximum : Option Nat := none
  deriving DecidableEq, Repr

/-- RFC 7541 Sections 2.3.3 and 6.1: index zero and indices beyond the
combined static and dynamic tables are decoding errors. -/
def HpackContext.lookup (context : HpackContext) (index : Nat) : Option (Bytes × Bytes) :=
  if index == 0 then none
  else if index ≤ hpackStaticTable.length then hpackStaticTable[index - 1]?
  else context.entries[index - hpackStaticTable.length - 1]?

/-- RFC 7541 Section 4.4: insertion occurs at the newest end. An entry larger
than the table capacity empties the table without itself being inserted. -/
def HpackContext.insert (context : HpackContext) (entry : Bytes × Bytes) : HpackContext :=
  { context with
    entries := if hpackEntrySize entry > context.capacity then []
      else entry :: hpackRetain (context.capacity - hpackEntrySize entry) context.entries }

/-- RFC 7541 Section 6.2: the indexed or literal name, followed by a literal
value. Name lookup precedes insertion and eviction, so a new field may name
an entry that its own insertion evicts. -/
def hpackLiteral (context : HpackContext) (prefixBits : Nat) (encoded : Bytes) :
    Option ((Bytes × Bytes) × Bytes) := do
  let (index, rest) ← hpackInt prefixBits encoded
  let («name», afterName) ←
    if index == 0 then hpackString rest
    else do
      let entry ← context.lookup index
      pure (entry.1, rest)
  let (value, afterValue) ← hpackString afterName
  pure ((«name», value), afterValue)

/-- RFC 7541 Sections 3 and 6: sequential representation decoding.
Each representation consumes at least one octet; block length plus one
therefore supplies sufficient structural recursion fuel without imposing an
implementation limit. Size updates are permitted only before any field. -/
def hpackFields : Nat → HpackContext → Bool → Bytes →
    Option (HpackContext × List HpackField)
  | _, context, _, [] => some (context, [])
  | 0, _, _, _ :: _ => none
  | fuel + 1, context, leading, encoded@(first :: _) => do
    if first.toNat ≥ 128 then
      let (index, rest) ← hpackInt 7 encoded
      let entry ← context.lookup index
      let (next, fields) ← hpackFields fuel context false rest
      pure (next, ⟨⟨entry.1, entry.2⟩, false⟩ :: fields)
    else if first.toNat ≥ 64 then
      let (entry, rest) ← hpackLiteral context 6 encoded
      let (next, fields) ← hpackFields fuel (context.insert entry) false rest
      pure (next, ⟨⟨entry.1, entry.2⟩, false⟩ :: fields)
    else if first.toNat ≥ 32 then
      if !leading then none else
        let (capacity, rest) ← hpackInt 5 encoded
        if capacity > context.maximum then none else
          hpackFields fuel
            { context with capacity := capacity, entries := hpackRetain capacity context.entries }
            true rest
    else
      let (entry, rest) ← hpackLiteral context 4 encoded
      let (next, fields) ← hpackFields fuel context false rest
      pure (next, ⟨⟨entry.1, entry.2⟩, bit first.toNat 4⟩ :: fields)

/-- RFC 7541 Sections 4.2 and 6.3, RFC 9113 Section 4.3.1: a complete block
must begin with the smallest required reduction before any field can use
the previous table. Every representation and every string must decode. -/
def hpackBlock (context : HpackContext) (block : Bytes) :
    Option (HpackContext × List HpackField) :=
  let reductionSatisfied :=
    match context.reducedMaximum with
    | none => true
    | some maximum => startsWithSizeUpdateAtMost block maximum
  if reductionSatisfied then
    hpackFields (block.length + 1) { context with reducedMaximum := none } true block
  else none

/-- RFC 9113 §4.3.1, RFC 7541 §4.2: replay acknowledged maxima and decoded blocks. A
reduction is remembered until the next block signals it, including when a
later SETTINGS increases the maximum again. Invalid prior blocks make the
whole history invalid. -/
def hpackHistory (context : HpackContext) : List HpackEvent → Option HpackContext
  | [] => some context
  | .maxSize maximum :: rest =>
    if maximum ≥ 2 ^ 32 then none else
      hpackHistory
        { context with
          maximum := maximum
          reducedMaximum :=
            if maximum < context.capacity then some (minOpt context.reducedMaximum maximum)
            else context.reducedMaximum }
        rest
  | .block block :: rest => do
    let (next, _) ← hpackBlock context block
    hpackHistory next rest

/-- The concrete RFC 7541 §§3–6 decoder verdict used by the framing specification.
It validates compression against the complete, connection-specific history;
no caller-supplied decoding verdict can replace these rules. Natural-number
arithmetic does not overflow. Indices are bounded by table contents, string
lengths by available input, and dynamic capacities by acknowledged settings. -/
def rfcHpackDecoder (history : List HpackEvent) (block : Bytes) : Bool :=
  match hpackHistory {} history with
  | none => false
  | some context => (hpackBlock context block).isSome

/-- RFC 7541 Appendix C: the variable-length integer example. -/
example : hpackInt 5 [0x1f, 0x9a, 0x0a] = some (1337, []) := by decide

/- RFC 7541 Appendix C: the first Huffman-coded request preserves its four
decoded fields and inserts the decoded authority in the dynamic table. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
example :
    hpackBlock {} [0x82, 0x86, 0x84, 0x41, 0x8c, 0xf1, 0xe3, 0xc2, 0xe5,
      0xf2, 0x3a, 0x6b, 0xa0, 0xab, 0x90, 0xf4, 0xff] =
      some ({ entries := [(hpackText ":authority", hpackText "www.example.com")] },
        [⟨⟨hpackText ":method", hpackText "GET"⟩, false⟩,
         ⟨⟨hpackText ":scheme", hpackText "http"⟩, false⟩,
         ⟨⟨hpackText ":path", hpackText "/"⟩, false⟩,
         ⟨⟨hpackText ":authority", hpackText "www.example.com"⟩, false⟩]) := by decide

/-- An indexed field cannot use zero or an absent dynamic table entry. -/
example : rfcHpackDecoder [] [0x80] = false ∧
    rfcHpackDecoder [] [0xbe] = false := by decide

/-- A dynamic entry survives into the next block, but an acknowledged
reduction to zero requires a leading update and evicts that entry. -/
example :
    let inserted := [0x40, 0x01, 0x61, 0x01, 0x62]
    rfcHpackDecoder [.block inserted] [0xbe] = true ∧
    rfcHpackDecoder [.block inserted, .maxSize 0] [0xbe] = false ∧
    rfcHpackDecoder [.block inserted, .maxSize 0] [0x20, 0xbe] = false ∧
    rfcHpackDecoder [.block inserted, .maxSize 0] [0x20] = true := by decide

/-- The smallest acknowledged reduction remains due even after a later
increase. Updating above the acknowledged maximum is always invalid. -/
example :
    rfcHpackDecoder [.maxSize 0, .maxSize 4096] [0x82] = false ∧
    rfcHpackDecoder [.maxSize 0, .maxSize 4096]
      [0x20, 0x3f, 0xe1, 0x1f, 0x82] = true ∧
    rfcHpackDecoder [] [0x3f, 0xe2, 0x1f] = false := by decide

/-- An indexed name is resolved before insertion evicts the named entry.
An entry exceeding capacity is decoded but empties the dynamic table. -/
example :
    hpackBlock {} [0x3f, 0x03, 0x40, 0x01, 0x61, 0x01, 0x62, 0x7e, 0x01, 0x63] =
      some ({ entries := [([0x61], [0x63])], capacity := 34 },
        [⟨⟨[0x61], [0x62]⟩, false⟩, ⟨⟨[0x61], [0x63]⟩, false⟩]) ∧
    rfcHpackDecoder [] [0x20, 0x40, 0x01, 0x61, 0x01, 0x62] = true ∧
    rfcHpackDecoder [] [0x20, 0x40, 0x01, 0x61, 0x01, 0x62, 0xbe] = false := by decide

/- EOS, an entire octet of padding, and padding with zero bits are invalid.
A truncated string or a size update after a field is also invalid. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
example :
    hpackHuffmanDecode [0xff, 0xff, 0xff, 0xff] = none ∧
    hpackHuffmanDecode [0xff] = none ∧
    hpackHuffmanDecode [0x00] = none ∧
    rfcHpackDecoder [] [0x00, 0x02, 0x61] = false ∧
    rfcHpackDecoder [] [0x82, 0x20] = false := by decide


/-- §4.3, §4.3.1: rules on a complete field block. `decodes` is the HPACK
decoding verdict on the block; `reducedMax` is `some m` when this is the first
field block after the acknowledgement of a reduction of this endpoint's
SETTINGS_HEADER_TABLE_SIZE to `m` below the dynamic table size. Both errors
are connection errors of type COMPRESSION_ERROR. -/
def fieldSectionViolations (decodes : Bool) (reducedMax : Option Nat) (block : Bytes) :
    List Violation :=
  (if decodes then [] else [conn .fieldBlockDecode .compressionError]) ++
  (match reducedMax with
   | some m =>
     if startsWithSizeUpdateAtMost block m then []
     else [conn .missingTableSizeUpdate .compressionError]
   | none => [])
/-! ## One endpoint's connection state -/

/-- Add `d` to the value of stream `s`. -/
def bumpAt (g : Nat → Int) (s : Nat) (d : Int) : Nat → Int :=
  fun i => if i == s then g i + d else g i

/-- §5.1.2: "Streams that are in the "open" state or in either of the
"half-closed" states count toward the maximum number of streams". -/
def StreamState.active : StreamState → Bool
  | .open | .halfClosedLocal | .halfClosedRemote => true
  | _ => false

/-- §6.9.1, §6.9.2: the streams on which this endpoint keeps a send window
(it may send DATA there now or, from reserved (local), after opening it):
"streams with active flow-control windows (that is, streams in the "open" or
"half-closed (remote)" state)", and reserved (local). -/
def StreamState.keepsSendWindow : StreamState → Bool
  | .open | .halfClosedRemote | .reservedLocal => true
  | _ => false

/-- The streams on which the peer keeps a send window, in this endpoint's view
(the mirror of `keepsSendWindow`). -/
def StreamState.peerKeepsSendWindow : StreamState → Bool
  | .open | .halfClosedLocal | .reservedRemote => true
  | _ => false

/-- Every stream identifier that has left the idle state or been skipped
(§5.1.1): 1 up to the highest identifier used. -/
def Streams.ids (ss : Streams) : List Nat :=
  (List.range (max ss.maxClient ss.maxServer + 1)).filter (· != 0)

/-- §5.1.2: the number of active streams initiated by `r`. -/
def Streams.activeCount (ss : Streams) (r : Role) : Nat :=
  (ss.ids.filter fun s => initiatorOf s == r && (ss.state s).active).length

/-- One endpoint's state of an HTTP/2 connection: everything the receive and
send rules read. It starts at `Conn.init` and changes only by the steps of
`Conn.Step`, so every fact here is determined by the frames exchanged. -/
structure Conn where
  /-- The endpoint. -/
  role : Role
  /-- §5.4.1: the connection is closed (after a connection error, a GOAWAY
  for an error condition, or the endpoint ending it). -/
  closed : Bool
  /-- §3.4: this endpoint has sent its connection preface. -/
  prefaceSent : Bool
  /-- §3.4: a server has received the 24 octets of the client magic. A client
  starts with `true`. -/
  magicReceived : Bool
  /-- §3.4: the peer's first frame has been received. -/
  peerPrefaceReceived : Bool
  /-- §6.5.3: this endpoint's settings that the peer has acknowledged. -/
  localAcked : Settings
  /-- §6.5.3: the settings of each SETTINGS frame this endpoint sent that is
  not yet acknowledged, oldest first. -/
  localPending : List (List Setting)
  /-- §6.5.3: the least prefix of pending settings consistent with frames
  already accepted. Peer settings can advance, but cannot move backward. -/
  localObserved : Nat
  /-- §6.5: the settings the peer has sent, each applied on receipt. -/
  peerSettings : Settings
  /-- §6.5.3: received SETTINGS frames without ACK not yet acknowledged,
  oldest first. -/
  settingsToAck : List (List Setting)
  /-- §6.7: opaque data of received PINGs without ACK not yet answered. -/
  pendingPingAcks : List Bytes
  /-- §5.1, §5.1.1: this endpoint's view of the streams. -/
  streams : Streams
  /-- §4.3: the field block being received: its stream and its fragments so
  far. -/
  recvBlock : Option (Nat × Bytes)
  /-- §4.3, §6.6, §6.8: the stream whose field section is being received:
  the promised stream for PUSH_PROMISE, otherwise the HEADERS stream. -/
  recvBlockTarget : Option Nat
  /-- §4.3: the field block being sent: its stream and its fragments so far. -/
  sendBlock : Option (Nat × Bytes)
  /-- §4.3.1: what this endpoint's HPACK decoder context has seen. -/
  decoderLog : List HpackEvent
  /-- §4.3.1: the peer's decoder context for blocks this endpoint sends,
  including the table maxima acknowledged by this endpoint. -/
  encoderLog : List HpackEvent
  /-- §4.3.1: the decoder's dynamic table size, as the peer's encoder last
  declared it. -/
  decoderTableSize : Nat
  /-- §4.3.1: `some m` when the next received field block must open with a
  Dynamic Table Size Update to at most `m`. -/
  tableSizeUpdateDue : Option Nat
  /-- §4.3.1: this endpoint's encoder dynamic table size, as it last declared
  it. -/
  encoderTableSize : Nat
  /-- §4.3.1: `some m` when the next field block this endpoint sends must open
  with a Dynamic Table Size Update to at most `m`. -/
  mustSignalTableSize : Option Nat
  /-- §4.3.1: the largest dynamic table size this endpoint's encoder may
  declare: the peer's SETTINGS_HEADER_TABLE_SIZE as of the last SETTINGS
  frame this endpoint acknowledged ("Any change to the maximum value set
  using SETTINGS_HEADER_TABLE_SIZE takes effect when the endpoint
  acknowledges settings"; "The HPACK encoder at that endpoint can set the
  dynamic table to any size up to the maximum value set by the decoder"). -/
  encoderMaxSize : Nat
  /-- §6.8: a GOAWAY was received. -/
  goawayReceived : Bool
  /-- §6.8: the most recent received Last-Stream-ID determines which local
  streams the peer says it might have processed. -/
  lastGoawayReceived : Option Nat
  /-- §6.8: the Last-Stream-ID of the last GOAWAY this endpoint sent. -/
  lastGoawaySent : Option Nat
  /-- §6.8: the highest peer-initiated stream on which this endpoint actually
  acted at the application layer (0 if none). -/
  lastPeerStreamProcessed : Nat
  /-- §6.8, RFC 7541 §3.1: streams with accepted DATA, a complete field
  section, or a decoded field prefix available for upper-layer delivery. -/
  applicationStreams : List Nat
  /-- §6.8, §7: streams actually passed to a higher layer or answered with
  application data; REFUSED_STREAM cannot describe them. -/
  processedStreams : List Nat
  /-- §6.9.1, §6.9.2: the connection send window. -/
  sendConnWindow : Int
  /-- §6.9.1, §6.9.2: per stream, WINDOW_UPDATE increments received minus
  DATA octets sent. The stream's send window is the peer's
  SETTINGS_INITIAL_WINDOW_SIZE plus this, so a change of that setting adjusts
  every stream window "by the difference between the new value and the old
  value", and a new stream starts at the peer's initial value. -/
  sendStreamDelta : Nat → Int
  /-- §6.9.2: a stream whose window became negative by a change to
  SETTINGS_INITIAL_WINDOW_SIZE remains blocked until a WINDOW_UPDATE on it
  leaves its window positive. A later SETTINGS increase does not unblock it. -/
  sendStreamBlocked : Nat → Bool
  /-- §6.9: the connection window this endpoint has advertised: 65,535 plus
  WINDOW_UPDATE increments sent, minus DATA octets received. -/
  recvConnWindow : Int
  /-- §6.9: per stream, WINDOW_UPDATE increments sent minus DATA octets
  received. -/
  recvStreamDelta : Nat → Int

/-- §3.4, §4.3.1, §5.1, §6.5.2, §6.9.2: the state at the start of a
connection. All streams are idle, every setting has its initial value, both
dynamic tables are 4,096 octets, and every window is 65,535 octets. -/
def Conn.init (r : Role) : Conn :=
  { role := r
    closed := false
    prefaceSent := false
    magicReceived := r == .client
    peerPrefaceReceived := false
    localAcked := Settings.initial
    localPending := []
    localObserved := 0
    peerSettings := Settings.initial
    settingsToAck := []
    pendingPingAcks := []
    streams := Streams.init
    recvBlock := none
    recvBlockTarget := none
    sendBlock := none
    decoderLog := []
    encoderLog := []
    decoderTableSize := defaultHeaderTableSize
    tableSizeUpdateDue := none
    encoderTableSize := defaultHeaderTableSize
    mustSignalTableSize := none
    encoderMaxSize := defaultHeaderTableSize
    goawayReceived := false
    lastGoawayReceived := none
    lastGoawaySent := none
    lastPeerStreamProcessed := 0
    applicationStreams := []
    processedStreams := []
    sendConnWindow := defaultWindow
    sendStreamDelta := fun _ => 0
    sendStreamBlocked := fun _ => false
    recvConnWindow := defaultWindow
    recvStreamDelta := fun _ => 0 }

/-- This endpoint's state of stream `s` (§5.1). -/
def Conn.streamState (c : Conn) (s : Nat) : StreamState := c.streams.state s

/-- §6.5.3: the settings the peer may be holding for this endpoint: the
acknowledged ones, and those after each unacknowledged SETTINGS frame in
order (the peer may have processed any prefix of them). -/
def settingsViews (acked : Settings) : List (List Setting) → List Settings
  | [] => [acked]
  | ps :: rest => acked :: settingsViews (acked.applyAll ps) rest

/-- The settings the peer may be holding for this endpoint. -/
def Conn.localViews (c : Conn) : List Settings :=
  (settingsViews c.localAcked c.localPending).drop c.localObserved

/-- §4.2: the largest SETTINGS_MAX_FRAME_SIZE the peer may be holding. -/
def Conn.localMaxFrameSize (c : Conn) : Nat :=
  c.localViews.foldl (fun m s => max m s.maxFrameSize) 0

/-- §5.1.2: the largest SETTINGS_MAX_CONCURRENT_STREAMS the peer may be
holding (`none`: unlimited). -/
def Conn.localMaxConcurrent (c : Conn) : Option Nat :=
  c.localViews.foldl
    (fun acc s =>
      match acc, s.maxConcurrentStreams with
      | some a, some b => some (max a b)
      | _, _ => none)
    (some 0)

/-- §6.5.2, §6.6: the peer holds SETTINGS_ENABLE_PUSH = 0 for this endpoint
whatever it has processed: this endpoint set it to 0, the peer acknowledged
it, and no later SETTINGS frame changes it. -/
def Conn.pushDisabled (c : Conn) : Bool :=
  c.localAcked.enablePush == 0 && c.localViews.all (·.enablePush == 0)

/-- §6.9.2: the largest SETTINGS_INITIAL_WINDOW_SIZE the peer may be holding
for this endpoint. -/
def Conn.localInitialWindowMax (c : Conn) : Nat :=
  c.localViews.foldl (fun m s => max m s.initialWindowSize) 0

/-- §6.8: frames this endpoint may discard after sending GOAWAY: on streams
initiated by the peer "with identifiers higher than the identified last
stream". -/
def Conn.discardable (c : Conn) (s : Nat) : Bool :=
  match c.lastGoawaySent with
  | some last => c.role.peer.initiates s && s > last
  | none => false

/-- §6.8: a locally initiated stream above the peer's last GOAWAY cutoff
may be treated as never created and retried on another connection. -/
def Conn.unprocessedByPeer (c : Conn) (s : Nat) : Bool :=
  match c.lastGoawayReceived with
  | some last => c.role.initiates s && s > last
  | none => false

/-- The fragments received so far of the field block a frame continues. -/
def Conn.recvPrefix (c : Conn) (f : Frame) : Bytes :=
  if f.frameType == .continuation then (c.recvBlock.map Prod.snd).getD [] else []

/-- The fragments sent so far of the field block a frame continues. -/
def Conn.sendPrefix (c : Conn) (f : Frame) : Bytes :=
  if f.frameType == .continuation then (c.sendBlock.map Prod.snd).getD [] else []

/-- §4.3 and RFC 7541 §3.1: a complete field representation may be delivered
before END_HEADERS. Its octets must actually decode against this connection's
context; an arbitrary claim of early application processing is insufficient. -/
def hpackHasDecodedField (history : List HpackEvent) (block : Bytes) : Bool :=
  match hpackHistory {} history with
  | none => false
  | some context =>
    (List.range (block.length + 1)).any fun n =>
      match hpackBlock context (block.take n) with
      | some (_, fields) => !fields.isEmpty
      | none => false

/-- §4.3, §6.6, §6.8: DATA and complete or incrementally decoded field
sections can reach the application. PUSH_PROMISE targets its promised stream. -/
def Conn.applicationStream (c : Conn) (f : Frame) : Option Nat :=
  match f with
  | .data s _ _ _ => some s
  | _ =>
    match f.fragment with
    | none => none
    | some fragment =>
      if f.endsBlock || hpackHasDecodedField c.decoderLog (c.recvPrefix f ++ fragment) then
        match f with
        | .headers s .. => some s
        | .pushPromise _ _ _ promised _ => some promised
        | .continuation .. => c.recvBlockTarget
        | _ => none
      else none

/-- §5.1, §6.8: data on reset streams and streams excluded by GOAWAY is
processed only for connection state, never delivered to the application. -/
def Conn.mayDeliver (c : Conn) (s : Nat) : Bool :=
  !c.discardable s && !c.streams.resetReceived s &&
    match c.streamState s with
    | .closed (.localReset _) _ _ | .closed .skipped _ _ => false
    | .closed _ true _ => false
    | _ => true

/-- §6.8: record actual upper-layer action, rather than merely receiving a
frame. Only peer-initiated streams contribute to Last-Stream-ID. -/
def Conn.markProcessed (c : Conn) (s : Nat) : Conn :=
  { c with
    processedStreams := s :: c.processedStreams
    lastPeerStreamProcessed :=
      if c.role.peer.initiates s then max c.lastPeerStreamProcessed s
      else c.lastPeerStreamProcessed }

/-- What the receiver judges at the moment a frame arrives, beyond the frames
exchanged: the clock-based judgements of §6.5.3 and §5.4.2, the resource
judgement of §6.9, and the implementation limits of RFC 7541 §5.1. -/
structure Env where
  /-- The receiver cannot assign resources to handle a frame (§6.9). -/
  resourcesExhausted : Bool
  /-- An acknowledgement of a SETTINGS frame this endpoint sent has not come
  within what it judges a reasonable amount of time (§6.5.3). -/
  settingsAckOverdue : Bool
  /-- More than a round-trip time has passed since this endpoint sent
  RST_STREAM on the stream (§5.4.2). -/
  rttSinceReset : Nat → Bool
  /-- RFC 7541 §5.1, §7.4: the field block the frame completes holds an
  integer beyond this receiver's implementation limits, in value or octet
  length ("Integer encodings that exceed implementation limits -- in value
  or octet length -- MUST be treated as decoding errors"). The limits are the
  implementation's; the engine spec ties this judgement to its configured
  `Hpack.Limits` (`Http2Spec.Refinement.EnvOf`). -/
  integerLimitExceeded : Bool := false

/-! ## Receiving a frame -/
/-- §4.2, §6.5.2: the SETTINGS_MAX_FRAME_SIZE limit for a selected snapshot,
or the largest possible value when used as an isolated check. -/
def sizeLimitViolations (c : Conn) (h : FrameHeader) (view : Option Settings := none) :
    List Violation :=
  if h.length > (view.map (·.maxFrameSize)).getD c.localMaxFrameSize then
    [sizeViolation .exceedsMaxFrameSize (FrameType.ofNat h.type) h.streamId]
  else []


/-- §4.3, §5.5, §6.2, §6.6, §6.10: field block contiguity. -/
def fieldBlockViolations (c : Conn) (h : FrameHeader) : List Violation :=
  let t := FrameType.ofNat h.type
  match c.recvBlock with
  | some (s, _) =>
    if t == .continuation && h.streamId == s then []
    else [conn .fieldBlockInterrupted .protocolError]
  | none => if t == .continuation then [conn .unexpectedContinuation .protocolError] else []

/-- §3.4: the peer's first frame must be the SETTINGS frame of its preface
("This sequence MUST be followed by a SETTINGS frame"; the server's SETTINGS
"MUST be the first frame the server sends"). It is a SETTINGS frame without
ACK: "The SETTINGS frames received from a peer as part of the connection
preface MUST be acknowledged", and a frame with ACK must not be (§6.5).
"Clients and servers MUST treat an invalid connection preface as a connection
error (Section 5.4.1) of type PROTOCOL_ERROR." -/
def prefaceViolations (c : Conn) (h : FrameHeader) : List Violation :=
  if !c.peerPrefaceReceived && !(FrameType.ofNat h.type == .settings && !h.ack) then
    [conn .invalidPreface .protocolError]
  else []

/-- §4.3, §4.3.1: a frame that completes a field block: the reassembled block
("A receiving endpoint reassembles the field block by concatenating its
fragments and then decompresses the block") must decode, and must open with
the Dynamic Table Size Update that is due. RFC 7541 §5.1: a block with an
integer beyond the receiver's implementation limits does not decode
(`Env.integerLimitExceeded`). -/
def compressionViolations (dec : HpackDecoder) (env : Env) (c : Conn) :
    Option Frame → List Violation
  | some f =>
    match f.fragment with
    | some frag =>
      if f.endsBlock then
        let block := c.recvPrefix f ++ frag
        fieldSectionViolations (dec c.decoderLog block && !env.integerLimitExceeded)
          c.tableSizeUpdateDue block
      else []
    | none => []
  | none => []

/-- §5.1, §6.1, §6.4, §6.6, §6.9: the rules that depend on the state of the
frame's stream. They apply to defined frame types other than PRIORITY (which
"can be sent and received in any stream state", §5.1) and CONTINUATION
(which is part of the HEADERS or PUSH_PROMISE it follows, §5.1, and is
governed by `fieldBlockViolations`). Stream 0 is handled by
`streamIdViolations`. -/
def stateViolations (c : Conn) (t : FrameType) (s : Nat) (view : Option Settings := none) :
    List Violation :=
  let st := c.streamState s
  -- §6.1: DATA outside open and half-closed (local).
  -- A stream this endpoint already reset gets no further stream error; see
  -- `afterStreamReported`.
  let dataRule : List Violation :=
    if t == .data then
      match st with
      | .open | .halfClosedLocal => []
      | _ => [strm .dataNotOpen s .streamClosed]
    else []
  -- §5.1: the per-state receive rules.
  let perState : List Violation :=
    match st with
    | .idle =>
      if t == .headers then
        (if c.role == .server && Role.client.initiates s then []
         else [conn .idleHeaders .protocolError])
      else if t == .rstStream then [conn .rstStreamIdle .protocolError]
      else [conn .idleFrame .protocolError]
    | .reservedLocal =>
      if t == .rstStream || t == .windowUpdate then []
      else [conn .reservedLocalFrame .protocolError]
    | .reservedRemote =>
      if t == .headers || t == .rstStream then []
      else [conn .reservedRemoteFrame .protocolError]
    | .open | .halfClosedLocal => []
    | .halfClosedRemote =>
      if t == .windowUpdate || t == .rstStream then []
      else [strm .halfClosedRemoteFrame s .streamClosed]
    | .closed by_ _ peerSaw =>
      if by_ == .skipped && t == .headers then
        -- §5.1.1: an attempt to open a stream below an identifier its
        -- initiator already used.
        [conn .unexpectedStreamId .protocolError]
      else if peerSaw then
        [mayConn .closedAfterPeerSaw .protocolError, mayConn .closedFrame .streamClosed]
      else
        match by_ with
        | .localReset true => []
        | .localReset false | .localEndStream =>
          if t == .windowUpdate || t == .rstStream then []
          else [mayConn .closedFrame .streamClosed]
        | .peerClosed localEnd =>
          -- A peer that sent END_STREAM may still send WINDOW_UPDATE (§6.9:
          -- "A receiver MUST NOT treat this as an error"). If this endpoint
          -- had sent END_STREAM, the peer may also have sent RST_STREAM before
          -- processing it (§5.1, the exception for an endpoint that sends a
          -- frame with END_STREAM).
          if t == .windowUpdate || (localEnd && t == .rstStream) then []
          else [mayConn .closedFrame .streamClosed]
        | .skipped => [mayConn .closedFrame .streamClosed]
  -- §6.6: the stream a PUSH_PROMISE is associated with.
  let pushRule : List Violation :=
    if t == .pushPromise then
      match st with
      | .open | .halfClosedLocal => []
      | .closed (.localReset true) _ false => []
      | _ => [conn .pushOnBadStream .protocolError]
    else []
  -- §5.1.2: HEADERS that opens or activates a peer-initiated stream beyond
  -- the selected limit, or every possible limit for an isolated check.
  let concurrency : List Violation :=
    if t == .headers then
      let activates :=
        match st with
        | .idle => c.role == .server && Role.client.initiates s
        | .reservedRemote => true
        | _ => false
      match (match view with | some v => v.maxConcurrentStreams | none => c.localMaxConcurrent) with
      | some n =>
        if activates && c.streams.activeCount c.role.peer + 1 > n then
          [strm .concurrencyExceeded s .refusedStream]
        else []
      | none => []
    else []
  match t with
  | .priority | .continuation | .unknown _ => []
  | _ => if s == 0 then [] else dataRule ++ perState ++ pushRule ++ concurrency

/-- §8.4, §6.5.2, §6.6, §5.1.1: PUSH_PROMISE rules beyond the associated
stream's state. `promised` is the decoded Promised Stream ID. -/
def pushViolations (c : Conn) (promised : Nat) (view : Option Settings := none) :
    List Violation :=
  (if c.role == .server then [conn .pushToServer .protocolError] else []) ++
  (if (match view with
       | some v => c.localAcked.enablePush == 0 && v.enablePush == 0
       | none => c.pushDisabled) then [conn .pushDisabled .protocolError] else []) ++
  (if Role.server.initiates promised && c.streamState promised == .idle then []
   else [conn .pushIllegalPromisedId .protocolError])

/-- §6.9.2: each in-range SETTINGS_INITIAL_WINDOW_SIZE value, processed in
order (§6.5.3), sets every stream send window this endpoint keeps to the new
value plus that stream's delta; any window above 2^31-1 is a connection error
of type FLOW_CONTROL_ERROR. -/
def initialWindowViolations (c : Conn) (ps : List Setting) : List Violation :=
  ps.flatMap fun p =>
    if SettingId.ofNat p.id == .initialWindowSize && p.value ≤ maxWindow &&
        c.streams.ids.any (fun s =>
          (c.streamState s).keepsSendWindow &&
            decide ((p.value : Int) + c.sendStreamDelta s > (maxWindow : Int))) then
      [conn .initialWindowOverflow .flowControlError]
    else []

/-- §6.5.2, §6.9.2: the rules on the settings in a SETTINGS frame without
ACK. -/
def settingsViolations (c : Conn) (ps : List Setting) : List Violation :=
  ps.flatMap (settingValueViolations c.role) ++ initialWindowViolations c ps

/-- §6.9, §6.9.1: WINDOW_UPDATE increment rules. A stream window exists on the
streams where this endpoint keeps one (`StreamState.keepsSendWindow`). -/
def windowUpdateViolations (c : Conn) (s inc : Nat) : List Violation :=
  if inc == 0 then
    if s == 0 then [conn .zeroIncrement .protocolError]
    else [strm .zeroIncrement s .protocolError]
  else if s == 0 then
    if c.sendConnWindow + inc > (maxWindow : Int) then
      [conn .windowOverflow .flowControlError]
    else []
  else if (c.streamState s).keepsSendWindow &&
      decide ((c.peerSettings.initialWindowSize : Int) + c.sendStreamDelta s + inc >
        (maxWindow : Int)) then
    [strm .windowOverflow s .flowControlError]
  else []

/-- §5.2.1, §7, §5.4, §6.9.3: DATA beyond the advertised windows MAY be
reported as FLOW_CONTROL_ERROR. The whole payload counts (§6.1: "The entire
DATA frame payload is included in flow control, including the Pad Length and
Padding fields"). The selected snapshot supplies the stream initial window;
the isolated check defaults to the largest possible value. `ReceiveAllowed`
compares all snapshots to protect in-flight data (§6.9.3). Empty END_STREAM
DATA is explicitly permitted even when the window is negative (§6.9.1). -/
def dataFlowViolations (c : Conn) (s len : Nat) (endStream : Bool := false)
    (view : Option Settings := none) : List Violation :=
  if len == 0 && endStream then [] else
  (if (len : Int) > c.recvConnWindow then [mayConn .flowControlExceeded .flowControlError]
   else []) ++
  (if (len : Int) >
      (((view.map (·.initialWindowSize)).getD c.localInitialWindowMax : Nat) : Int) +
        c.recvStreamDelta s then
     [mayStrm .flowControlExceeded s .flowControlError]
   else [])

/-- §6.9: a receiver unable to assign resources to a frame exempt from flow
control MAY refuse it with FLOW_CONTROL_ERROR. -/
def resourceViolations (env : Env) (t : FrameType) (s : Nat) : List Violation :=
  if env.resourcesExhausted then
    match t with
    | .data | .unknown _ => []
    | _ =>
      mayConn .cannotAssignResources .flowControlError ::
        (if s == 0 then [] else [mayStrm .cannotAssignResources s .flowControlError])
  else []

/-- §6.5.3: the SETTINGS_TIMEOUT connection error this endpoint MAY issue
once an acknowledgement of a SETTINGS frame it sent is overdue. -/
def timeoutViolations (env : Env) (c : Conn) : List Violation :=
  if env.settingsAckOverdue && !c.localPending.isEmpty then
    [mayConn .settingsTimeout .settingsTimeout]
  else []

/-- §5.4: "The first stream error reported for a given stream prevents any
other errors on that stream from being reported"; §5.4.2: "an endpoint MAY
send additional RST_STREAM frames if it receives frames on a closed stream
after more than a round-trip time". Once this endpoint has sent RST_STREAM
on stream `s`, its stream errors are dropped, or only allowed once a
round-trip time has passed. -/
def afterStreamReported (env : Env) (c : Conn) (s : Nat) (vs : List Violation) :
    List Violation :=
  match c.streamState s with
  | .closed _ true _ =>
    vs.filterMap fun v =>
      if v.scope == .stream s then
        if env.rttSinceReset s then some { v with mandatory := false } else none
      else some v
  | _ => vs

/-- §6.4: "After receiving a RST_STREAM on a stream, the receiver MUST NOT
send additional frames for that stream, except for PRIORITY." A stream error
on a stream the peer reset cannot be sent as RST_STREAM, so it is not
required; it stays listed, so §5.4.1 ("An endpoint MAY choose to treat a
stream error as a connection error") still allows a connection error with its
code. `ReceiveAllowed` rules out the RST_STREAM itself. -/
def afterPeerReset (c : Conn) (s : Nat) (vs : List Violation) : List Violation :=
  if s != 0 && c.streams.resetReceived s then
    vs.map fun v => if v.scope == .stream s then { v with mandatory := false } else v
  else vs

/-- The rules that keep the connection-level state consistent: framing and
frame size, field block contiguity, stream identifiers, payload layout, the
preface, and field compression. §6.8: frames an endpoint discards after
GOAWAY "cannot be completely ignored", so these still apply to them. -/
def frameLevelViolations (dec : HpackDecoder) (env : Env) (c : Conn) (h : FrameHeader)
    (p : Bytes) (view : Option Settings := none) :
    List Violation :=
  sizeLimitViolations c h view ++ fieldBlockViolations c h ++ streamIdViolations h ++
    structuralViolations h p ++ prefaceViolations c h ++
    compressionViolations dec env c (decodeFrame h p)

/-- §6.5.3: every rule a received frame breaks for one atomic settings
snapshot. All setting-dependent rules use the same snapshot. -/
def receiveViolationsAt (dec : HpackDecoder) (env : Env) (c : Conn) (h : FrameHeader)
    (p : Bytes) (view : Settings) : List Violation :=
  let t := FrameType.ofNat h.type
  let s := h.streamId
  let content : List Violation :=
    match decodeFrame h p with
    | some (.settings false ps) => settingsViolations c ps
    | some (.pushPromise _ _ _ promised _) => pushViolations c promised (some view)
    | some (.windowUpdate s inc) => windowUpdateViolations c s inc
    | some (.data s es _ _) => dataFlowViolations c s p.length es (some view)
    | _ => []
  afterPeerReset c s <| afterStreamReported env c s
    (frameLevelViolations dec env c h p (some view) ++ stateViolations c t s (some view) ++ content ++
      resourceViolations env t s ++ timeoutViolations env c)

/-- §6.5.3: candidate violations across the still-possible settings
snapshots. `ReceiveAllowed` checks whole snapshots, not independent maxima. -/
def receiveViolations (dec : HpackDecoder) (env : Env) (c : Conn) (h : FrameHeader)
    (p : Bytes) : List Violation :=
  c.localViews.flatMap (receiveViolationsAt dec env c h p)

/-! ## What a receiver may do (§5.4, §6.8) -/

/-- The receiver's verdict on one frame. -/
inductive Response where
  /-- The frame is processed with this meaning (an unknown type is then
  discarded, §5.5). -/
  | accept (f : Frame)
  /-- §5.4.2: a stream error, sent as RST_STREAM on that stream. -/
  | streamError (streamId : Nat) (code : ErrorCode)
  /-- §5.4.1: a connection error: optionally GOAWAY, then the TCP connection
  is closed. -/
  | connectionError (code : ErrorCode)
  /-- §5.4: one stream error and one connection error may both be reported
  for a frame that violates rules of both scopes. -/
  | streamAndConnectionError (streamId : Nat) (streamCode connectionCode : ErrorCode)
  /-- §6.8: after sending GOAWAY, "the sender can discard frames for streams
  initiated by the receiver with identifiers higher than the identified last
  stream". The field block it carries is still decompressed and a DATA frame
  still counts against the connection window. -/
  | discard
  deriving DecidableEq, Repr

/-- §5.4: "an endpoint MAY use any applicable error code when it detects an
error condition; a generic error code (such as PROTOCOL_ERROR or
INTERNAL_ERROR) can always be used in place of more specific error codes." -/
def substitutes (required sent : ErrorCode) : Bool :=
  sent == required || sent == .protocolError || sent == .internalError

/-- The stream table after a received frame's own transition (§5.1), before
any response to it. -/
def streamsAfterFrame (ss : Streams) : Option Frame → Streams
  | some f => ss.onRecv f
  | none => ss

/-- §5.4.2, §6.4: whether a stream error can be reported as RST_STREAM.
Connection errors are checked separately so both scopes can be reported. -/
def CanReportStream (c : Conn) (h : FrameHeader) (decoded : Option Frame)
    (vs : List Violation) (s : Nat) (code : ErrorCode) : Prop :=
  FrameType.ofNat h.type ≠ .rstStream ∧
  (∃ v ∈ vs, v.scope = .stream s ∧ substitutes v.code code = true) ∧
  (streamsAfterFrame c.streams decoded).state s ≠ .idle ∧
  c.streams.resetReceived s = false ∧
  (code = .refusedStream → s ∉ c.processedStreams)

/-- §5.4, §5.4.1, §5.4.2, §6.4, §6.8: the responses a receiver in state `c`
may give to a frame with header `h` and payload `p` (as split from the input
by `parseHeader`).

* The frame may be accepted only when it breaks no MUST rule.
* "If a frame causes a connection error, that error MUST be reported": when a
  required connection error exists, the response is a connection error whose
  code is applicable to a detected error (or a frame §6.8 lets
  this endpoint discard is discarded; see below).
* "If an endpoint detects multiple different errors, it MAY choose to report
  any one of those errors": otherwise any listed error may be reported, and
  §5.4.1 "An endpoint MAY choose to treat a stream error as a connection
  error".
* §5.4.2 "To avoid looping, an endpoint MUST NOT send a RST_STREAM in
  response to a RST_STREAM frame."
* §6.4 "RST_STREAM frames MUST NOT be sent for a stream in the "idle"
  state": a stream error on a stream that is still idle after the frame (a
  PRIORITY frame of the wrong length, a frame of unknown type that is too
  large) cannot be sent as RST_STREAM; since the error must still be
  reported, it is reported as a connection error (§5.4.1).
* §6.4 "After receiving a RST_STREAM on a stream, the receiver MUST NOT send
  additional frames for that stream, except for PRIORITY": no stream error is
  sent on a stream the peer reset (`afterPeerReset` makes its stream errors
  optional, so a connection error or no error report remains).
* §6.8: a frame on a stream this endpoint may discard may be discarded,
  unless it breaks a required connection-level rule (`frameLevelViolations`).
-/
def ReceiveAllowedAt (dec : HpackDecoder) (env : Env) (c : Conn) (h : FrameHeader) (p : Bytes)
    (view : Settings) (r : Response) : Prop :=
  let vs := receiveViolationsAt dec env c h p view
  let decoded := decodeFrame h p
  match r with
  | .accept f => c.discardable h.streamId = false ∧
      (∀ v ∈ vs, v.mandatory = false) ∧ decoded = some f
  | .streamError s code =>
    (∀ v ∈ vs, v.mandatory = true → v.scope ≠ .connection) ∧
    CanReportStream c h decoded vs s code
  | .connectionError code =>
    ∃ v ∈ vs, substitutes v.code code = true
  | .streamAndConnectionError s streamCode connectionCode =>
    CanReportStream c h decoded vs s streamCode ∧
    (∃ v ∈ vs, v.scope = .connection) ∧
    (∃ v ∈ vs, substitutes v.code connectionCode = true)
  | .discard =>
    c.discardable h.streamId = true ∧
    ∀ v ∈ frameLevelViolations dec env c h p (some view),
      v.mandatory = true → v.scope ≠ .connection

/-- §6.5.3, §6.9.3: acceptance requires one common possible settings
snapshot. An error report must be justified for every possible snapshot,
so an unacknowledged reduction cannot reject legal in-flight traffic.
Snapshots remain correlated across frames through `Conn.observeSettings`. -/
def ReceiveAllowed (dec : HpackDecoder) (env : Env) (c : Conn) (h : FrameHeader) (p : Bytes)
    (r : Response) : Prop :=
  dec = rfcHpackDecoder ∧
  match r with
  | .accept _ | .discard =>
    ∃ view ∈ c.localViews, ReceiveAllowedAt dec env c h p view r
  | _ => c.localViews ≠ [] ∧
    ∀ view ∈ c.localViews, ReceiveAllowedAt dec env c h p view r

/-- §6.5.3: preserve every settings history consistent with an accepted
frame by retaining the least compatible prefix and all later prefixes.
The peer may advance settings before the next frame, never undo them.
Rejected input is not evidence of conforming peer progress. -/
def Conn.observeSettings (dec : HpackDecoder) (env : Env) (c : Conn)
    (h : FrameHeader) (p : Bytes) (r : Response) : Conn :=
  let compatible (view : Settings) : Bool :=
    match r with
    | .accept _ => (receiveViolationsAt dec env c h p view).all (fun v => !v.mandatory)
    | .discard => (frameLevelViolations dec env c h p (some view)).all
        (fun v => !(v.mandatory && v.scope == .connection))
    | _ => true
  { c with localObserved := c.localObserved + c.localViews.findIdx compatible }

/-- §5.1: whether the state of stream `s` allows sending a frame of type `t`
(PRIORITY is allowed in every state; CONTINUATION follows its field block).
"An endpoint MUST NOT send frames other than PRIORITY on a closed stream."
The RST_STREAM that reports a stream error in a received frame (for example
§6.1 STREAM_CLOSED for DATA on a closed stream) is governed by
`ReceiveAllowed` and `ResponseFrames`, not by this table. -/
def stateAllowsSend (st : StreamState) (t : FrameType) : Bool :=
  match t with
  | .priority | .continuation | .unknown _ => true
  | _ =>
    match st with
    | .idle => t == .headers
    | .reservedLocal => t == .headers || t == .rstStream
    | .reservedRemote => t == .rstStream || t == .windowUpdate
    | .open => true
    | .halfClosedLocal => t == .windowUpdate || t == .rstStream
    | .halfClosedRemote => true
    | .closed .. => false
/-- §6.9.1, §6.9.2: whether a flow-controlled frame of `len` octets fits both
send windows; the stream window is the peer's SETTINGS_INITIAL_WINDOW_SIZE
plus the stream's delta. "Frames with zero length with the END_STREAM flag
set (that is, an empty DATA frame) MAY be sent if there is no available space
in either flow-control window." A negative window allows nothing else
(§6.9.2). -/
def fitsWindows (c : Conn) (s len : Nat) (endStream : Bool) : Bool :=
  (len == 0 && endStream) ||
    (!c.sendStreamBlocked s && decide ((len : Int) ≤ c.sendConnWindow) &&
      decide ((len : Int) ≤ (c.peerSettings.initialWindowSize : Int) + c.sendStreamDelta s))

/-- §6.8: the Last-Stream-ID rules for a GOAWAY this endpoint sends, on its
own or for a connection error: a 31-bit value, never above the value of an
earlier GOAWAY ("Endpoints MUST NOT increase the value they send in the last
stream identifier"), and never below a peer stream this endpoint has
actually processed at the application layer. -/
def goawayLastViolations (c : Conn) (last : Nat) : List SendRule :=
  (if last > maxStreamId then [.streamIdRange] else []) ++
    (match c.lastGoawaySent with
     | some prev => if last > prev then [.goawayIncrease] else []
     | none => []) ++
    (if last < c.lastPeerStreamProcessed then [.goawayBelowProcessed] else [])

/-- Every send rule a frame `f` breaks when sent in state `c`. -/
def sendViolations (c : Conn) (f : Frame) : List SendRule :=
  let t := f.frameType
  let s := f.streamId
  let st := c.streamState s
  let general : List SendRule :=
    (if c.closed then [.connectionClosed] else []) ++
    (if f.payload.length > c.peerSettings.maxFrameSize || f.payload.length ≥ 2 ^ 24 then
       [.frameTooLarge] else []) ++
    (if s > maxStreamId then [.streamIdRange] else []) ++
    (match c.sendBlock with
     | some (b, _) => if t == .continuation && s == b then [] else [.fieldBlockOrder]
     | none => if t == .continuation then [.fieldBlockOrder] else []) ++
    (match t with
     | .data | .headers | .priority | .rstStream | .pushPromise | .continuation =>
       if s == 0 then [.streamIdZero] else []
     | _ => []) ++
    (if s != 0 && !stateAllowsSend st t then [.stateForbids] else []) ++
    -- §6.4, §5.4.2: unknown extensions do not bypass reset finality.
    -- CONTINUATION still completes the logically earlier field block (§5.1).
    (match t with
     | .unknown _ =>
       if c.streams.resetReceived s ||
           (match st with | .closed _ true _ => true | _ => false) then [.stateForbids]
       else []
     | _ => []) ++
    -- §6.8: application responses cannot contradict our advertised cutoff.
    (if c.discardable s && (t == .headers || t == .data) then [.afterGoaway] else []) ++
    -- §3.4, §6.5: the preface SETTINGS comes first.
    (if !c.prefaceSent && !(match f with | .settings false _ => true | _ => false) then
       [.prefaceFirst] else []) ++
    -- §6.5.3: an owed SETTINGS acknowledgement goes out immediately, once the
    -- preface is sent and outside a field block of this endpoint (§4.3).
    (if c.prefaceSent && !c.settingsToAck.isEmpty && c.sendBlock.isNone &&
        !(match f with | .settings true _ => true | _ => false) then
       [.settingsAckNotImmediate] else []) ++
    -- §4.3.1: the reassembled block (the fragments sent so far in this block
    -- and this one) starts with a conformant Dynamic Table Size Update; until
    -- the block ends its octets must still be able to start one.
    (match c.mustSignalTableSize, f.fragment with
     | some m, some frag =>
       let block := c.sendPrefix f ++ frag
       if f.endsBlock then
         (if startsWithSizeUpdateAtMost block m then [] else [.missingTableSizeUpdate])
       else if sizeUpdatePrefixOk block m then [] else [.missingTableSizeUpdate]
     | _, _ => []) ++
    -- §4.3.1: every size the block's Dynamic Table Size Updates declare (those
    -- complete in the fragments sent so far) is at most the maximum the peer
    -- set and this endpoint acknowledged.
    (match f.fragment with
     | some frag =>
       let block := c.sendPrefix f ++ frag
       let updates := leadingSizeUpdates block.length block
       (if updates.all (· ≤ c.encoderMaxSize) then [] else [.tableSizeAboveMax]) ++
         (if updates.length ≤ 2 then [] else [.tableSizeUpdateOrder])
     | none => [])
  let specific : List SendRule :=
    match f with
    | .data s es pad _ =>
      padSendViolations pad ++
        (if fitsWindows c s f.payload.length es then [] else [.flowControl])
    | .headers s _ _ pad pri _ =>
      padSendViolations pad ++
        (match pri with | some p => prioritySendViolations p | none => []) ++
        (match st with
         | .idle =>
           (if c.role == .client && Role.client.initiates s then [] else [.badNewStream]) ++
             (if c.goawayReceived then [.afterGoaway] else []) ++
             (match c.peerSettings.maxConcurrentStreams with
              | some n => if c.streams.activeCount c.role + 1 > n then [.concurrencyLimit] else []
              | none => [])
         | .reservedLocal =>
           -- §5.1: this HEADERS opens the stream in half-closed (remote).
           (if c.goawayReceived then [.afterGoaway] else []) ++
             (match c.peerSettings.maxConcurrentStreams with
              | some n => if c.streams.activeCount c.role + 1 > n then [.concurrencyLimit] else []
              | none => [])
         | _ => [])
    | .priority _ p => prioritySendViolations p
    | .rstStream s code =>
      (if code.valid then [] else [.errorCodeRange]) ++
        (if code == .refusedStream && c.processedStreams.contains s then
           [.refusedAfterProcessing] else [])
    | .settings ack ps =>
      if ack then
        (if ps.isEmpty && !c.settingsToAck.isEmpty then [] else [.settingsAck])
      else ps.flatMap (settingSendViolations c.role)
    | .pushPromise s _ pad promised _ =>
      padSendViolations pad ++
        (if c.role == .server then [] else [.pushFromClient]) ++
        (if c.peerSettings.enablePush == 0 then [.pushDisabled] else []) ++
        (if Role.client.initiates s && (st == .open || st == .halfClosedRemote) then []
         else [.pushBadStream]) ++
        (if Role.server.initiates promised && c.streamState promised == .idle then []
         else [.pushBadPromisedId])
    | .ping ack d =>
      (if d.length != 8 then [.pingLength] else []) ++
        (if ack && !c.pendingPingAcks.contains d then [.pingAck] else [])
    | .goaway last code _ =>
      goawayLastViolations c last ++ (if code.valid then [] else [.errorCodeRange])
    | .windowUpdate _ inc =>
      if inc == 0 || inc > maxWindow then [.incrementRange] else []
    | .continuation .. => []
    | .unknown ty fl _ _ =>
      if ty < 256 && fl < 256 && (match FrameType.ofNat ty with | .unknown _ => true | _ => false)
      then [] else [.unknownRange]
  general ++ specific

/-- §4.3, §4.3.1: a sent field block must be valid HPACK for the peer's
decoder context. An unfinished fragment must extend to a valid block. -/
def SendCompressionValid (c : Conn) (f : Frame) : Prop :=
  match f.fragment with
  | none => True
  | some fragment =>
    let block := c.sendPrefix f ++ fragment
    if f.endsBlock then rfcHpackDecoder c.encoderLog block = true
    else ∃ suffix, rfcHpackDecoder c.encoderLog (block ++ suffix) = true

/-- §4, §6: a frame this endpoint may send now, including actual HPACK
validity rather than an unconstrained encoder verdict. -/
def SendValid (c : Conn) (f : Frame) : Prop :=
  sendViolations c f = [] ∧ SendCompressionValid c f

/-- The octets a sender may emit on its own as one frame: the encoding of a
frame it may send, preceded by the 24 magic octets when it is the client's
first frame (§3.4: "The client sends the client connection preface as the
first application data octets of a connection"). -/
def Emits (c : Conn) (bs : Bytes) : Prop :=
  ∃ f, SendValid c f ∧
    bs = (if c.role == .client && !c.prefaceSent then clientMagic else []) ++ encode f

/-! ## How the state changes -/

/-- §4.3, §4.3.1, §6.9: what every received frame not answered by a
connection error does: it completes the preface, extends or completes the
field block it belongs to (a completed block is decompressed and enters the
decoder context, its leading Dynamic Table Size Updates set the table size,
and the update that was due is discharged), and a DATA frame counts against
the connection window ("A receiver that receives a flow-controlled frame MUST
always account for its contribution against the connection flow-control
window, unless the receiver treats this as a connection error"). §4.3: "An
endpoint receiving HEADERS, PUSH_PROMISE, or CONTINUATION frames needs to
reassemble field blocks and perform decompression even if the frames are to
be discarded." -/
def Conn.recvCommon (c : Conn) (h : FrameHeader) (decoded : Option Frame) : Conn :=
  let c1 : Conn :=
    { c with
      peerPrefaceReceived := true
      recvConnWindow :=
        if FrameType.ofNat h.type == .data then c.recvConnWindow - h.length
        else c.recvConnWindow }
  match decoded with
  | some f =>
    match f.fragment with
    | some frag =>
      let block := c1.recvPrefix f ++ frag
      if f.endsBlock then
        { c1 with
          recvBlock := none
          recvBlockTarget := none
          decoderLog := c1.decoderLog ++ [.block block]
          decoderTableSize := tableSizeAfter c1.decoderTableSize block
          tableSizeUpdateDue := none }
      else { c1 with
        recvBlock := some (f.streamId, block)
        recvBlockTarget := match f with
          | .headers s .. => some s
          | .pushPromise _ _ _ promised _ => some promised
          | _ => c1.recvBlockTarget }
    | none => c1
  | none => c1

/-- §6.9.2: "A change to SETTINGS_INITIAL_WINDOW_SIZE can cause the available
space in a flow-control window to become negative. A sender MUST track the
negative flow-control window": a stream whose window is negative after a
SETTINGS_INITIAL_WINDOW_SIZE value is applied becomes blocked. A SETTINGS
value never ends a block: the sender "MUST NOT send new flow-controlled
frames until it receives WINDOW_UPDATE frames that cause the flow-control
window to become positive". -/
def Conn.blockNegativeWindows (c : Conn) : Conn :=
  { c with sendStreamBlocked := fun s =>
      c.sendStreamBlocked s ||
        decide ((c.peerSettings.initialWindowSize : Int) + c.sendStreamDelta s < 0) }

/-- §6.9.2: a blocked stream stays blocked "until it receives WINDOW_UPDATE
frames that cause the flow-control window to become positive". After a
WINDOW_UPDATE on stream `s`, that stream is blocked exactly when it was
blocked and its window is still not positive. No other stream changes. -/
def Conn.unblockPositiveWindow (c : Conn) (s : Nat) : Conn :=
  { c with sendStreamBlocked := fun i =>
      if i == s then
        c.sendStreamBlocked i &&
          decide ((c.peerSettings.initialWindowSize : Int) + c.sendStreamDelta i ≤ 0)
      else c.sendStreamBlocked i }

/-- §5.1, §6.5, §6.5.3, §6.7, §6.8, §6.9.1: what accepting frame `f` (whose
payload is `len` octets) does: the stream makes its transition;
DATA reduces the stream's advertised window; a
SETTINGS frame without ACK is applied and owes an acknowledgement; a SETTINGS
ACK confirms this endpoint's oldest unacknowledged SETTINGS frame, whose
SETTINGS_HEADER_TABLE_SIZE values take effect in the decoder (§4.3.1); a PING
without ACK owes a reply with the same data; GOAWAY is recorded; WINDOW_UPDATE
"updates the corresponding window by the amount specified in the frame". -/
def Conn.applyAccepted (c : Conn) (f : Frame) (len : Nat) : Conn :=
  let c1 : Conn :=
    { c with streams := c.streams.onRecv f }
  match f with
  | .data s _ _ _ => { c1 with recvStreamDelta := bumpAt c1.recvStreamDelta s (-(len : Int)) }
  | .settings false ps =>
    let updated := ps.foldl (fun acc p =>
      let next := { acc with peerSettings := acc.peerSettings.apply p }
      if SettingId.ofNat p.id == .initialWindowSize then next.blockNegativeWindows else next) c1
    { updated with settingsToAck := c1.settingsToAck ++ [ps] }
  | .settings true _ =>
    match c1.localPending with
    | [] => c1
    | ps :: rest =>
      { c1 with
        localAcked := c1.localAcked.applyAll ps
        localPending := rest
        localObserved := c1.localObserved - 1
        decoderLog := c1.decoderLog ++ (headerTableSizes ps).map HpackEvent.maxSize
        tableSizeUpdateDue := reducedBound c1.tableSizeUpdateDue c1.decoderTableSize ps }
  | .ping false d => { c1 with pendingPingAcks := c1.pendingPingAcks ++ [d] }
  | .goaway last _ _ => { c1 with goawayReceived := true, lastGoawayReceived := some last }
  | .windowUpdate 0 inc => { c1 with sendConnWindow := c1.sendConnWindow + inc }
  | .windowUpdate s inc =>
    ({ c1 with sendStreamDelta := bumpAt c1.sendStreamDelta s inc }).unblockPositiveWindow s
  | _ => c1

/-- The state after this endpoint's response to a received frame (before the
error frames of the response are sent). A connection error closes the
connection (§5.4.1: "the endpoint MUST close the TCP connection"). A stream
error applies the frame's stream transition; the RST_STREAM then sent closes
the stream. A discarded frame retains connection state, including identifier
allocation and promise reservations (§5.1.1, §6.6, §6.8). -/
def Conn.afterRecv (c : Conn) (h : FrameHeader) (p : Bytes) : Response → Conn
  | .connectionError _ => { c with closed := true }
  | .streamAndConnectionError _ _ _ => { c with closed := true }
  | .accept f =>
    let c1 := (c.recvCommon h (decodeFrame h p)).applyAccepted f p.length
    match c.applicationStream f with
    | some s =>
      if c.mayDeliver s then { c1 with applicationStreams := s :: c1.applicationStreams }
      else c1
    | none => c1
  | .streamError _ _ =>
    let c1 := c.recvCommon h (decodeFrame h p)
    { c1 with streams := streamsAfterFrame c1.streams (decodeFrame h p) }
  | .discard =>
    let c1 := c.recvCommon h (decodeFrame h p)
    match decodeFrame h p with
    | some (.headers s ..) =>
      if c.role == .server && Role.client.initiates s && c.streamState s == .idle then
        { c1 with streams := c1.streams.bump s }
      else c1
    | some (.pushPromise associated _ _ promised _) =>
      if c.role == .client && Role.client.initiates associated &&
          Role.server.initiates promised && c.streamState promised == .idle then
        { c1 with streams := (c1.streams.bump promised).set promised .reservedRemote }
      else c1
    | _ => c1

/-- §3.4, §4.3, §4.3.1, §5.1, §5.4.1, §6.5.3, §6.7, §6.8, §6.9.1: the state
after this endpoint sends frame `f`. The preface is sent; the stream makes its
transition; a field block opens, continues or ends (its leading Dynamic Table
Size Updates set the encoder's table size, and an owed update is discharged);
a SETTINGS ACK acknowledges the oldest received SETTINGS frame, whose
SETTINGS_HEADER_TABLE_SIZE becomes the encoder's maximum and whose reduction
below the encoder's table size must be signalled; a SETTINGS frame waits for its acknowledgement; an owed PING reply
is discharged; a GOAWAY records its Last-Stream-ID, and one for an error
condition (an error code other than NO_ERROR) closes the connection ("After
sending the GOAWAY frame for an error condition, the endpoint MUST close the
TCP connection"); DATA reduces both send windows by its length ("the sender
reduces the space available in both windows by the length of the transmitted
frame"); WINDOW_UPDATE enlarges the advertised window. -/
def Conn.afterSend (c : Conn) (f : Frame) : Conn :=
  let c1 : Conn := { c with prefaceSent := true, streams := c.streams.onSend f }
  let c1 :=
    if c.role.peer.initiates f.streamId &&
        (f.frameType == .headers || f.frameType == .data) then c1.markProcessed f.streamId
    else c1
  let c2 : Conn :=
    match f.fragment with
    | some frag =>
      let block := c1.sendPrefix f ++ frag
      if f.endsBlock then
        { c1 with
          sendBlock := none
          encoderLog := c1.encoderLog ++ [.block block]
          encoderTableSize := tableSizeAfter c1.encoderTableSize block
          mustSignalTableSize := none }
      else { c1 with sendBlock := some (f.streamId, block) }
    | none => c1
  match f with
  | .settings true _ =>
    match c2.settingsToAck with
    | [] => c2
    | ps :: rest =>
      { c2 with
        settingsToAck := rest
        mustSignalTableSize := reducedBound c2.mustSignalTableSize c2.encoderTableSize ps
        encoderLog := c2.encoderLog ++ (headerTableSizes ps).map HpackEvent.maxSize
        encoderMaxSize := (headerTableSizes ps).getLastD c2.encoderMaxSize }
  | .settings false ps => { c2 with localPending := c2.localPending ++ [ps] }
  | .ping true d => { c2 with pendingPingAcks := c2.pendingPingAcks.erase d }
  | .goaway last code _ =>
    { c2 with lastGoawaySent := some last, closed := c2.closed || code != .noError }
  | .data s _ _ _ =>
    let n : Int := f.payload.length
    { c2 with
      sendConnWindow := c2.sendConnWindow - n
      sendStreamDelta := bumpAt c2.sendStreamDelta s (-n) }
  | .windowUpdate 0 inc => { c2 with recvConnWindow := c2.recvConnWindow + inc }
  | .windowUpdate s inc => { c2 with recvStreamDelta := bumpAt c2.recvStreamDelta s inc }
  | .rstStream s .refusedStream =>
    { c2 with applicationStreams := c2.applicationStreams.filter (· != s) }
  | _ => c2

/-- Send frames in order. -/
def Conn.sendAll (c : Conn) (out : List Frame) : Conn := out.foldl Conn.afterSend c

/-- Frames sent in order, each allowed by `SendValid` in the state left by the
ones before it. -/
def SendsValid : Conn → List Frame → Prop
  | _, [] => True
  | c, f :: fs => SendValid c f ∧ SendsValid (c.afterSend f) fs

/-- The frames that report an error may go out now: the preface is sent
(§3.4), no field block of this endpoint is in progress (§4.3: "Field blocks
MUST be transmitted as a contiguous sequence of frames"), and no SETTINGS
acknowledgement is owed (§6.5.3: it goes out "immediately"). -/
def Conn.readyToRespond (c : Conn) : Bool :=
  c.prefaceSent && c.sendBlock.isNone && c.settingsToAck.isEmpty

/-- The frames an endpoint may send ahead of an error frame to become ready
to send it (`Conn.readyToRespond`): its preface SETTINGS (§3.4), the
CONTINUATION frames that finish its own field block (§4.3), and the SETTINGS
acknowledgements it owes (§6.5.3). Each must still be allowed by `SendValid`
when sent. -/
def Frame.preliminary : Frame → Bool
  | .continuation .. => true
  | .settings .. => true
  | _ => false

/-- §6.9.1: "If a sender receives a WINDOW_UPDATE that causes a flow-control
window to exceed this maximum ... for the connection, a GOAWAY frame with an
error code of FLOW_CONTROL_ERROR is sent." -/
def goawayRequired (vs : List Violation) : Bool :=
  vs.any (fun v => v.rule == .windowOverflow && v.scope == .connection && v.mandatory)

/-- §5.4.1, §5.4.2, §6.4, §6.8, §6.9.1: the frames that carry the receiver's
response to a frame breaking the rules `vs`, sent from state `base`. An
accepted or discarded frame is answered by no error frame (the replies an
accepted frame obliges are recorded by `Conn.afterRecv` and sent under
`SendValid`). A stream error is one RST_STREAM on the stream with the error
code ("An endpoint that detects a stream error sends a RST_STREAM frame"). For
a connection error the endpoint "SHOULD first send a GOAWAY frame", which §3.4
allows omitting for an invalid preface and §6.8 for misbehaving peers, except
that §6.9.1 requires it for a connection window overflow; its Last-Stream-ID
obeys the §6.8 rules (`goawayLastViolations`). The connection is then closed
(`Conn.afterRecv`).

The error frame obeys the ordering rules of every frame (§3.4, §4.3, §6.5.3).
When the endpoint is not ready to send it, it first sends what makes it
ready (`Frame.preliminary`): the preface, the rest of its own field block, and
the owed SETTINGS acknowledgements. So a stream error is reported by
RST_STREAM, and a connection window overflow by GOAWAY, also while a field
block or an acknowledgement is outstanding. -/
def ResponseFrames (base : Conn) (vs : List Violation) : Response → List Frame → Prop
  | .accept _, out => out = []
  | .discard, out => out = []
  | .streamError s code, out =>
    ∃ pre, out = pre ++ [.rstStream s code] ∧ pre.all Frame.preliminary = true ∧
      SendsValid base pre ∧ (base.sendAll pre).readyToRespond = true ∧ code.valid = true
  | .connectionError code, out =>
    (out = [] ∧ goawayRequired vs = false) ∨
      ∃ pre last dbg, out = pre ++ [.goaway last code dbg] ∧
        pre.all Frame.preliminary = true ∧ SendsValid base pre ∧
        (base.sendAll pre).readyToRespond = true ∧ code.valid = true ∧
        goawayLastViolations (base.sendAll pre) last = [] ∧
        SendValid (base.sendAll pre) (.goaway last code dbg)
  | .streamAndConnectionError s streamCode connectionCode, out =>
    ∃ pre last dbg,
      out = pre ++ [.rstStream s streamCode, .goaway last connectionCode dbg] ∧
      pre.all Frame.preliminary = true ∧ SendsValid base pre ∧
      (base.sendAll pre).readyToRespond = true ∧ streamCode.valid = true ∧
      SendValid ((base.sendAll pre).afterSend (.rstStream s streamCode))
        (.goaway last connectionCode dbg)

/-- The state the error frames of a response go out from: for a stream error,
after the frame's own transition (§5.1); for a connection error, the state
before the frame, which is not processed (§5.4.1: it "prevents further
processing of the frame layer"). -/
def Conn.responseBase (c : Conn) (h : FrameHeader) (p : Bytes) (r : Response) : Conn :=
  match r with
  | .connectionError _ | .streamAndConnectionError _ _ _ => c
  | _ => c.afterRecv h p r
/-- What happens to one endpoint. -/
inductive Event where
  /-- §3.4: a server reads the octets of the client magic (at most 24), and
  sends `out` if they are invalid. -/
  | magic (octets : Bytes) (out : List Frame)
  /-- The endpoint receives one frame (its 9-octet header and exactly its
  payload), responds with `r`, and sends `out` to report an error. -/
  | recv (frame : Bytes) (r : Response) (out : List Frame)
  /-- The endpoint sends a frame on its own. -/
  | send (f : Frame)
  /-- §5.1: "Endpoints MAY use other signals to detect that a peer has
  received the frames that caused the stream to enter the closed state":
  this endpoint has such a signal for stream `s`. -/
  | peerSaw (s : Nat)
  /-- §6.8: accepted stream data is passed to a higher layer that might
  act on it. A framing implementation must record every such delivery. -/
  | process (s : Nat)
  /-- §5.4.3, §6.5: input ends with an optional partial frame. An incomplete
  SETTINGS frame is a connection error, rather than pending input. -/
  | eof (trailing : Bytes) (error : Option ErrorCode) (out : List Frame)
  /-- §5.4.1: "An endpoint can end a connection at any time." -/
  | close

/-- One step of an endpoint, with RFC 7541 decoding `dec` and the receiver's
judgements `env`. Nothing happens on a closed connection. -/
inductive Conn.Step (dec : HpackDecoder) (env : Env) : Conn → Event → Conn → Prop
  /-- §3.4: the client magic arrives intact. -/
  | magicValid {c : Conn} :
      c.closed = false → c.magicReceived = false →
      Conn.Step dec env c (.magic clientMagic []) { c with magicReceived := true }
  /-- §3.4: octets that cannot begin the client magic are an invalid preface:
  "a connection error (Section 5.4.1) of type PROTOCOL_ERROR. A GOAWAY frame
  (Section 6.8) MAY be omitted in this case". -/
  | magicInvalid {c : Conn} {octets : Bytes} {code : ErrorCode} {out : List Frame} :
      c.closed = false → c.magicReceived = false →
      octets.length ≤ clientMagic.length → octets ≠ clientMagic.take octets.length →
      substitutes .protocolError code = true →
      ResponseFrames c [] (.connectionError code) out →
      Conn.Step dec env c (.magic octets out) ({ c with closed := true }.sendAll out)
  /-- A received frame: an allowed response, its error frames, and the
  resulting state. -/
  | recv {c : Conn} {frame : Bytes} {h : FrameHeader} {p : Bytes} {r : Response}
      {out : List Frame} :
      c.closed = false → c.magicReceived = true →
      parseHeader frame = some (h, p) → p.length = h.length →
      ReceiveAllowed dec env c h p r →
      ResponseFrames (c.responseBase h p r) (receiveViolations dec env c h p) r out →
      Conn.Step dec env c (.recv frame r out)
        (((c.observeSettings dec env h p r).afterRecv h p r).sendAll out)
  /-- A frame sent on the endpoint's own initiative. -/
  | send {c : Conn} {f : Frame} :
      SendValid c f → Conn.Step dec env c (.send f) (c.afterSend f)
  /-- §5.1: a signal that the peer processed the frame closing stream `s`. -/
  | peerSaw {c : Conn} (s : Nat) :
      c.closed = false →
      Conn.Step dec env c (.peerSaw s) { c with streams := c.streams.markPeerSaw s }
  /-- §6.8: only previously accepted application data can be delivered, and
  no delivery can contradict a GOAWAY cutoff already sent. -/
  | process {c : Conn} (s : Nat) :
      c.closed = false → s ∈ c.applicationStreams → c.discardable s = false →
      Conn.Step dec env c (.process s) (c.markProcessed s)
  /-- §5.4.3: termination without a complete next frame. -/
  | eof {c : Conn} (trailing : Bytes) :
      c.closed = false → splitFrame trailing = none → incompleteSettings trailing = false →
      Conn.Step dec env c (.eof trailing none []) { c with closed := true }
  /-- §6.5: an incomplete SETTINGS frame is a connection PROTOCOL_ERROR. -/
  | eofSettings {c : Conn} {trailing : Bytes} {code : ErrorCode} {out : List Frame} :
      c.closed = false → incompleteSettings trailing = true →
      substitutes .protocolError code = true →
      ResponseFrames c [conn .incompleteSettings .protocolError] (.connectionError code) out →
      Conn.Step dec env c (.eof trailing (some code) out) ({ c with closed := true }.sendAll out)
  /-- §5.4.1: the endpoint ends the connection. -/
  | close {c : Conn} : c.closed = false → Conn.Step dec env c .close { c with closed := true }

/-- The states an endpoint can reach from the start of a connection. The
receive and send rules are meant for these states. -/
inductive Conn.Reachable (dec : HpackDecoder) : Conn → Prop
  | init (r : Role) : Conn.Reachable dec (Conn.init r)
  | step {c c' : Conn} (env : Env) (e : Event) :
      Conn.Reachable dec c → Conn.Step dec env c e c' → Conn.Reachable dec c'

/-! ## Replies an endpoint owes (§3.4, §6.5.3, §6.7) -/

/-- The frames an event sends. -/
def Event.sentFrames : Event → List Frame
  | .magic _ out => out
  | .recv _ _ out => out
  | .eof _ _ out => out
  | .send f => [f]
  | _ => []

/-- The frame an event receives and accepts. -/
def Event.accepted : Event → Option Frame
  | .recv _ (.accept f) _ => some f
  | _ => none

/-- `g 0 + ... + g (n - 1)`. -/
def sumBelow (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumBelow g n + g n

/-- An endless run of one endpoint from the start of a connection: its states,
the events between them, and the receiver's judgements at each step. No step
is possible on a closed connection, so an endless run never closes; a run
that closes is finite. -/
structure Conn.Run (dec : HpackDecoder) where
  role : Role
  state : Nat → Conn
  event : Nat → Event
  env : Nat → Env
  start : state 0 = Conn.init role
  step : ∀ i, Conn.Step dec (env i) (state i) (event i) (state (i + 1))

/-- The number of frames with property `q` received and accepted in the
first `n` events. -/
def Conn.Run.received {dec : HpackDecoder} (run : Conn.Run dec) (q : Frame → Bool)
    (n : Nat) : Nat :=
  sumBelow (fun k => match (run.event k).accepted with
    | some f => if q f then 1 else 0
    | none => 0) n

/-- The number of frames with property `q` sent in the first `n` events. -/
def Conn.Run.sent {dec : HpackDecoder} (run : Conn.Run dec) (q : Frame → Bool)
    (n : Nat) : Nat :=
  sumBelow (fun k => ((run.event k).sentFrames.filter q).length) n

/-- §3.4, §6.5.3, §6.7: every owed reply is sent. "Receivers of a PING frame
that does not include an ACK flag MUST send a PING frame with the ACK flag set
in response"; "Once all values have been processed, the recipient MUST
immediately emit a SETTINGS frame with the ACK flag set"; "The SETTINGS frames
received from a peer as part of the connection preface MUST be acknowledged".

`SendValid` lets a PING ACK answer only an owed PING with the same data
(`SendRule.pingAck`) and a SETTINGS ACK acknowledge only an owed SETTINGS frame
(`SendRule.settingsAck`). PING replies are counted separately for each opaque
payload, so replies to later PINGs cannot hide an unanswered PING with other
data. For every point of the run, replies catch up with requests accepted up
to that point. "Immediately" is the ordering rule `SendRule.settingsAckNotImmediate`
together with this property: the acknowledgement is the next frame sent once
the endpoint's preface is out and its own field block is finished, and it is
sent. A connection may end at any time (§5.4.1: "An endpoint can end a
connection at any time"), which ends what it owes; such a run is finite and
this property is about endless runs. An endpoint conforms when every endless
run of it satisfies this. -/
def Conn.Run.RepliesSent {dec : HpackDecoder} (run : Conn.Run dec) : Prop :=
  (∀ i, ∃ j, run.received Frame.owesSettingsAck i ≤ run.sent Frame.isSettingsAck j) ∧
  (∀ payload i, ∃ j,
    run.received (fun f => f == .ping false payload) i ≤
      run.sent (fun f => f == .ping true payload) j)

/-- §4.3, §6.2, §6.6, §6.10: a sender that keeps the connection alive
finishes each field block with END_HEADERS; endless CONTINUATION fragments
cannot substitute for a complete field section. -/
def Conn.Run.BlocksCompleted {dec : HpackDecoder} (run : Conn.Run dec) : Prop :=
  ∀ i, (run.state i).sendBlock.isSome = true →
    ∃ j, i ≤ j ∧ (run.state j).sendBlock = none

/-- §4.3, §6.5.3, §6.7: a continuing conforming run uses the fixed HPACK
semantics, sends every owed reply, and finishes each field block. -/
def Conn.Run.Conforms {dec : HpackDecoder} (run : Conn.Run dec) : Prop :=
  dec = rfcHpackDecoder ∧ run.RepliesSent ∧ run.BlocksCompleted

/-! ## Sanity checks of the definitions on concrete frames -/

/-- A PING carrying 1..8 decodes to its meaning. -/
example :
    decodeFrame { length := 8, type := 6, flags := 0, reserved := false, streamId := 0 }
      [1, 2, 3, 4, 5, 6, 7, 8] = some (.ping false [1, 2, 3, 4, 5, 6, 7, 8]) := by decide

/-- A padded DATA frame whose Pad Length equals the payload length is
rejected. -/
example :
    structurallyValid { length := 3, type := 0, flags := 8, reserved := false, streamId := 1 }
      [3, 0, 0] = false := by decide

/-- The encoding of an empty SETTINGS ACK. -/
example : encode (.settings true []) = [0, 0, 0, 4, 1, 0, 0, 0, 0] := by decide

/-- §5.1.1: a server that receives HEADERS on stream 5 holds stream 3 as
skipped (closed), and stream 7 as idle. -/
example :
    (Streams.init.onRecv (.headers 5 false false none none [])).state 3 =
      .closed .skipped false false ∧
    (Streams.init.onRecv (.headers 5 false false none none [])).state 7 = .idle := by decide

/-- §5.1, §5.4.2: after this endpoint resets an open stream, the stream is
closed with the reset recorded. -/
example :
    ((Streams.init.onRecv (.headers 1 false false none none [])).onSend
      (.rstStream 1 .cancel)).state 1 = .closed (.localReset true) true false := by decide

/-- §5.1: a client stream this endpoint half-closed with END_STREAM and the
peer then closed records that END_STREAM was sent; §6.4: a later RST_STREAM
from the peer is recorded as received. -/
example :
    let ss := ((Streams.init.onSend (.headers 1 true true none none [])).onRecv
      (.data 1 true none []))
    ss.state 1 = .closed (.peerClosed true) false false ∧
      (ss.onRecv (.rstStream 1 .cancel)).resetReceived 1 = true := by decide

/-- §4.3.1: a block opening with the update "size 0" (0x20) declares size 0. -/
example : tableSizeAfter 4096 [0x20, 0x82] = 0 := by decide

/-- §6.9.1: an empty END_STREAM is legal even with a negative stream window. -/
example :
    let c := { Conn.init .client with recvStreamDelta := fun _ => -70000 }
    dataFlowViolations c 1 0 true = [] := by decide

/-- §4.3: a caller cannot bypass an invalid indexed field with a decoder
that claims every octet string is valid. -/
example :
    let c := { Conn.init .server with peerPrefaceReceived := true }
    let f := Frame.headers 1 false true none none [0x80]
    let env : Env := ⟨false, false, fun _ => false, false⟩
    ¬ ReceiveAllowed (fun _ _ => true) env c f.header f.payload (.accept f) := by
  dsimp only
  intro allowed
  have invalid := congrFun (congrFun allowed.1 []) [0x80]
  change true = false at invalid
  cases invalid

/-- RFC 7541 §5.1: a block the receiver's integer limits reject is a
decoding error, whatever the unlimited decoder says. -/
example :
    let c := { Conn.init .server with peerPrefaceReceived := true }
    let f := Frame.headers 1 false true none none [0x82]
    compressionViolations rfcHpackDecoder ⟨false, false, fun _ => false, true⟩ c (some f) =
        [conn .fieldBlockDecode .compressionError] ∧
      compressionViolations rfcHpackDecoder ⟨false, false, fun _ => false, false⟩ c (some f) = [] := by
  decide

/-- §4.3: an encoder cannot emit the invalid HPACK index zero either. -/
example :
    let c := { Conn.init .client with prefaceSent := true }
    ¬ SendValid c (.headers 1 false true none none [0x80]) := by
  dsimp only
  intro allowed
  have invalid := allowed.2
  change false = true at invalid
  cases invalid

/-- §6.9.1: advertised credit does not reveal DATA already in flight;
the peer, rather than the WINDOW_UPDATE sender, checks actual overflow. -/
example :
    let c := { Conn.init .server with prefaceSent := true, recvConnWindow := maxWindow }
    sendViolations c (.windowUpdate 0 1) = [] := by decide

/-- §6.9.1: actual connection send-window overflow still requires an error. -/
example :
    let c := { Conn.init .server with sendConnWindow := maxWindow }
    windowUpdateViolations c 0 1 = [conn .windowOverflow .flowControlError] := by decide

/-- §6.9.2: a stream that became negative stays blocked at zero, unlike a
stream that merely spent all its credit. Positive credit resumes sending. -/
example :
    let c := { Conn.init .client with sendStreamDelta := fun _ => -10 }
    let reduced := c.applyAccepted (.settings false [⟨4, 0⟩]) 6
    let zero := reduced.applyAccepted (.windowUpdate 1 10) 4
    let positive := zero.applyAccepted (.windowUpdate 1 1) 4
    fitsWindows zero 1 0 false = false ∧ fitsWindows zero 1 0 true = true ∧
      fitsWindows positive 1 1 false = true := by decide

/-- §6.5.3, §6.9.2: repeated settings are applied in order; an intermediate
negative value followed by zero must not erase the sending restriction. -/
example :
    let c := { Conn.init .client with sendStreamDelta := fun _ => -10 }
    let changed := c.applyAccepted (.settings false [⟨4, 0⟩, ⟨4, 10⟩]) 12
    fitsWindows changed 1 0 false = false := by decide

/-- §6.9.2: a SETTINGS increase that makes a negative window positive does
not release the stream ("until it receives WINDOW_UPDATE frames"); the next
WINDOW_UPDATE on that stream that leaves the window positive does, and a
WINDOW_UPDATE on another stream does not. -/
example :
    let c := { Conn.init .client with sendStreamDelta := fun _ => -10 }
    let negative := c.applyAccepted (.settings false [⟨4, 0⟩]) 6
    let raised := negative.applyAccepted (.settings false [⟨4, 100⟩]) 6
    let other := raised.applyAccepted (.windowUpdate 3 1) 4
    let updated := other.applyAccepted (.windowUpdate 1 1) 4
    fitsWindows raised 1 1 false = false ∧ fitsWindows other 1 1 false = false ∧
      fitsWindows updated 1 1 false = true := by decide

/-- §6.5.3: frame size and concurrency must fit the same atomic settings
snapshot; neither of these snapshots permits the opening frame. -/
example :
    let c := { Conn.init .server with
      localAcked := { Settings.initial with maxFrameSize := 32768, maxConcurrentStreams := some 0 }
      localPending := [[⟨5, 16384⟩, ⟨3, 1⟩]] }
    let h : FrameHeader := ⟨16385, 1, 4, false, 1⟩
    c.localViews.all (fun view =>
      (sizeLimitViolations c h (some view) ++ stateViolations c .headers 1 (some view)).any
        (·.mandatory)) = true := by decide

/-- §6.5.3: an accepted stream that requires increased concurrency rules
out earlier settings snapshots, even before the SETTINGS ACK arrives. -/
example :
    let c := { Conn.init .server with
      peerPrefaceReceived := true
      localAcked := { Settings.initial with maxConcurrentStreams := some 0 }
      localPending := [[⟨3, 1⟩]] }
    let f := Frame.headers 1 false true none none [0x82]
    let env : Env := ⟨false, false, fun _ => false, false⟩
    (c.observeSettings rfcHpackDecoder env f.header f.payload (.accept f)).localObserved = 1 := by
  decide

/-- §4.1, §6.3, §6.8: ignored extension frames and priority signals do not
prove that an application acted on a stream. -/
example :
    ((Conn.init .server).applyAccepted (.unknown 10 0 99 []) 0).lastPeerStreamProcessed = 0 ∧
    ((Conn.init .server).applyAccepted (.priority 99 ⟨false, 0, 0⟩) 5).lastPeerStreamProcessed = 0 := by
  decide

/-- §6.8: accepting a complete field block makes it available to the
application; only actual processing raises Last-Stream-ID. -/
example :
    let c := Conn.init .server
    let f := Frame.headers 1 false true none none [0x82]
    let received := c.afterRecv f.header f.payload (.accept f)
    received.applicationStreams = [1] ∧ received.lastPeerStreamProcessed = 0 ∧
      (received.markProcessed 1).lastPeerStreamProcessed = 1 := by decide

/-- §6.8: an in-flight promise above a client's GOAWAY cutoff can change
compression and reservation state, but cannot become application input. -/
example :
    let c := { Conn.init .client with lastGoawaySent := some 0 }
    let f := Frame.pushPromise 1 true none 2 [0x82]
    (c.afterRecv f.header f.payload (.accept f)).applicationStreams = [] := by decide

/-- §7: a refused stream cannot subsequently be delivered to the application. -/
example :
    let c := { Conn.init .server with applicationStreams := [1] }
    (c.afterSend (.rstStream 1 .refusedStream)).applicationStreams = [] := by decide

/-- §4.3, §6.8 and RFC 7541 §3.1: an indexed field can reach the application
before END_HEADERS, while an unfinished literal alone cannot. -/
example :
    (Conn.init .server).applicationStream (.headers 1 false false none none [0x82]) = some 1 ∧
    (Conn.init .server).applicationStream (.headers 1 false false none none [0x40]) = none := by decide

/-- §7: REFUSED_STREAM cannot retract application processing already done. -/
example :
    let c := { Conn.init .server with
      prefaceSent := true
      streams := Streams.init.onRecv (.headers 1 false true none none [0x82])
      processedStreams := [1] }
    sendViolations c (.rstStream 1 .refusedStream) = [.refusedAfterProcessing] := by decide

/-- §6.5: truncation is identifiable both in the SETTINGS header and body;
a complete empty SETTINGS frame is not truncated. -/
example :
    incompleteSettings [0, 0, 6, 4] = true ∧
    incompleteSettings [0, 0, 6, 4, 0, 0, 0, 0, 0, 0] = true ∧
    incompleteSettings (encode (.settings false [])) = false := by decide

/-- §5.1.1, §6.8: discarded new streams still advance identifier allocation;
a lower unused identifier cannot subsequently be opened. -/
example :
    let c := { Conn.init .server with lastGoawaySent := some 3 }
    let f := Frame.headers 5 false true none none [0x82]
    let discarded := c.afterRecv f.header f.payload .discard
    discarded.streamState 3 = .closed .skipped false false ∧
      discarded.streams.activeCount .client = 0 ∧
      stateViolations discarded .headers 3 = [conn .unexpectedStreamId .protocolError] := by decide

/-! ## RFC 7541 Appendix C wire blocks

The examples below check bytes, ordered decoded fields, and the complete
dynamic table. Successive checks use the preceding expected context, so an
index that is shifted by insertion or eviction cannot silently change meaning.
-/

namespace Examples

private def pair («name» value : String) : Bytes × Bytes := (hpackText «name», hpackText value)
private def field («name» value : String) : HpackField := ⟨⟨hpackText «name», hpackText value⟩, false⟩
private def authority : Bytes × Bytes := pair ":authority" "www.example.com"
private def cache : Bytes × Bytes := pair "cache-control" "no-cache"
private def requestContext : HpackContext := { entries := [authority] }
private def cachedContext : HpackContext := { entries := [cache, authority] }
private def customContext : HpackContext :=
  { entries := [pair "custom-key" "custom-value", cache, authority] }
private def firstRequest : List HpackField := [field ":method" "GET", field ":scheme" "http",
  field ":path" "/", field ":authority" "www.example.com"]
private def thirdRequest : List HpackField := [field ":method" "GET", field ":scheme" "https",
  field ":path" "/index.html", field ":authority" "www.example.com", field "custom-key" "custom-value"]

/-- C.2.1 through C.2.4: all four independent representation examples. -/
example : hpackBlock {} ([0x40, 0x0a] ++ hpackText "custom-key" ++ [0x0d] ++ hpackText "custom-header") =
    some ({ entries := [pair "custom-key" "custom-header"] }, [field "custom-key" "custom-header"]) := by decide
example : hpackBlock {} ([0x04, 0x0c] ++ hpackText "/sample/path") =
    some ({}, [field ":path" "/sample/path"]) := by decide
example : hpackBlock {} ([0x10, 0x08] ++ hpackText "password" ++ [0x06] ++ hpackText "secret") =
    some ({}, [⟨⟨hpackText "password", hpackText "secret"⟩, true⟩]) := by decide
example : hpackBlock {} [0x82] = some ({}, [field ":method" "GET"]) := by decide

/-- C.3: the three consecutive requests without Huffman coding. -/
example : hpackBlock {} ([0x82, 0x86, 0x84, 0x41, 0x0f] ++ hpackText "www.example.com") =
    some (requestContext, firstRequest) := by decide
example : hpackBlock requestContext
    ([0x82, 0x86, 0x84, 0xbe, 0x58, 0x08] ++ hpackText "no-cache") =
    some (cachedContext, firstRequest ++ [field "cache-control" "no-cache"]) := by decide
example : hpackBlock cachedContext
    ([0x82, 0x87, 0x85, 0xbf, 0x40, 0x0a] ++ hpackText "custom-key" ++ [0x0c] ++ hpackText "custom-value") =
    some (customContext, thirdRequest) := by decide

/- C.4: the same three requests with Huffman coding. -/
set_option maxRecDepth 10000 in
example : hpackBlock {} [0x82, 0x86, 0x84, 0x41, 0x8c, 0xf1, 0xe3, 0xc2, 0xe5,
    0xf2, 0x3a, 0x6b, 0xa0, 0xab, 0x90, 0xf4, 0xff] =
    some (requestContext, firstRequest) := by decide
set_option maxRecDepth 10000 in
example : hpackBlock requestContext
    [0x82, 0x86, 0x84, 0xbe, 0x58, 0x86, 0xa8, 0xeb, 0x10, 0x64, 0x9c, 0xbf] =
    some (cachedContext, firstRequest ++ [field "cache-control" "no-cache"]) := by decide
set_option maxRecDepth 10000 in
example : hpackBlock cachedContext
    [0x82, 0x87, 0x85, 0xbf, 0x40, 0x88, 0x25, 0xa8, 0x49, 0xe9, 0x5b, 0xa9, 0x7d,
      0x7f, 0x89, 0x25, 0xa8, 0x49, 0xe9, 0x5b, 0xb8, 0xe8, 0xb4, 0xbf] =
    some (customContext, thirdRequest) := by decide

private def date : Bytes × Bytes := pair "date" "Mon, 21 Oct 2013 20:13:21 GMT"
private def location : Bytes × Bytes := pair "location" "https://www.example.com"
private def privateCache : Bytes × Bytes := pair "cache-control" "private"
private def responseContext : HpackContext :=
  { entries := [location, date, privateCache, pair ":status" "302"], capacity := 256, maximum := 256 }
private def redirectedContext : HpackContext :=
  { responseContext with entries := [pair ":status" "307", location, date, privateCache] }
private def response (status : String) : List HpackField := [field ":status" status,
  field "cache-control" "private", field "date" "Mon, 21 Oct 2013 20:13:21 GMT",
  field "location" "https://www.example.com"]
private def cookie : String := "foo=ASDJKHQKBZXOQWEOPIUAXQWEOIU; max-age=3600; version=1"
private def finalContext : HpackContext := { capacity := 256, maximum := 256, entries := [
  pair "set-cookie" cookie, pair "content-encoding" "gzip", pair "date" "Mon, 21 Oct 2013 20:13:22 GMT"] }
private def finalResponse : List HpackField := [field ":status" "200", field "cache-control" "private",
  field "date" "Mon, 21 Oct 2013 20:13:22 GMT", field "location" "https://www.example.com",
  field "content-encoding" "gzip", field "set-cookie" cookie]

/-- C.5: the three consecutive responses, including all evictions. -/
example : hpackBlock { capacity := 256, maximum := 256 }
    ([0x48, 0x03] ++ hpackText "302" ++ [0x58, 0x07] ++ hpackText "private" ++
      [0x61, 0x1d] ++ hpackText "Mon, 21 Oct 2013 20:13:21 GMT" ++
      [0x6e, 0x17] ++ hpackText "https://www.example.com") =
    some (responseContext, response "302") := by decide +kernel
example : hpackBlock responseContext [0x48, 0x03, 0x33, 0x30, 0x37, 0xc1, 0xc0, 0xbf] =
    some (redirectedContext, response "307") := by decide
example : hpackBlock redirectedContext
    ([0x88, 0xc1, 0x61, 0x1d] ++ hpackText "Mon, 21 Oct 2013 20:13:22 GMT" ++
      [0xc0, 0x5a, 0x04] ++ hpackText "gzip" ++ [0x77, 0x38] ++ hpackText cookie) =
    some (finalContext, finalResponse) := by decide +kernel

/- C.6: Huffman coding changes the wire size, but not fields or eviction. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
example : hpackBlock { capacity := 256, maximum := 256 }
    [0x48, 0x82, 0x64, 0x02, 0x58, 0x85, 0xae, 0xc3, 0x77, 0x1a, 0x4b, 0x61,
      0x96, 0xd0, 0x7a, 0xbe, 0x94, 0x10, 0x54, 0xd4, 0x44, 0xa8, 0x20, 0x05,
      0x95, 0x04, 0x0b, 0x81, 0x66, 0xe0, 0x82, 0xa6, 0x2d, 0x1b, 0xff, 0x6e,
      0x91, 0x9d, 0x29, 0xad, 0x17, 0x18, 0x63, 0xc7, 0x8f, 0x0b, 0x97, 0xc8,
      0xe9, 0xae, 0x82, 0xae, 0x43, 0xd3] = some (responseContext, response "302") := by
    decide +kernel
set_option maxRecDepth 10000 in
example : hpackBlock responseContext [0x48, 0x83, 0x64, 0x0e, 0xff, 0xc1, 0xc0, 0xbf] =
    some (redirectedContext, response "307") := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
example : hpackBlock redirectedContext
    [0x88, 0xc1, 0x61, 0x96, 0xd0, 0x7a, 0xbe, 0x94, 0x10, 0x54, 0xd4, 0x44, 0xa8,
      0x20, 0x05, 0x95, 0x04, 0x0b, 0x81, 0x66, 0xe0, 0x84, 0xa6, 0x2d, 0x1b, 0xff,
      0xc0, 0x5a, 0x83, 0x9b, 0xd9, 0xab, 0x77, 0xad, 0x94, 0xe7, 0x82, 0x1d, 0xd7,
      0xf2, 0xe6, 0xc7, 0xb3, 0x35, 0xdf, 0xdf, 0xcd, 0x5b, 0x39, 0x60, 0xd5, 0xaf,
      0x27, 0x08, 0x7f, 0x36, 0x72, 0xc1, 0xab, 0x27, 0x0f, 0xb5, 0x29, 0x1f, 0x95,
      0x87, 0x31, 0x60, 0x65, 0xc0, 0x03, 0xed, 0x4e, 0xe5, 0xb1, 0x06, 0x3d, 0x50,
      0x07] = some (finalContext, finalResponse) := by decide +kernel

/-- RFC 9113 section 6.9.2: the worked negative-window example. -/
example :
    let c := { Conn.init .client with
      prefaceSent := true
      streams := Streams.init.onSend (.headers 1 false true none none [])
      sendStreamDelta := fun _ => -61440 }
    let next := c.applyAccepted (.settings false [⟨4, 16384⟩]) 6
    (next.peerSettings.initialWindowSize : Int) + next.sendStreamDelta 1 = -45056 := by decide

/-- RFC 9113 section 3.4: the literal client preface octets. -/
example : clientMagic = [0x50, 0x52, 0x49, 0x20, 0x2a, 0x20, 0x48, 0x54, 0x54,
    0x50, 0x2f, 0x32, 0x2e, 0x30, 0x0d, 0x0a, 0x0d, 0x0a, 0x53, 0x4d,
    0x0d, 0x0a, 0x0d, 0x0a] := by decide

/-- A named valid trace begins with the server receiving the exact client magic. -/
private def serverStart : Conn := Conn.init .server
private def serverAfterMagic : Conn := { serverStart with magicReceived := true }
private def validPreface : Event := .magic clientMagic []
private def invalidPreface : Event := .magic [0] []
private def environment : Env := ⟨false, false, fun _ => false, false⟩

example : Conn.Step rfcHpackDecoder environment serverStart validPreface serverAfterMagic :=
  .magicValid rfl rfl

/-- A malformed magic string cannot take that successful transition. -/
example : ¬ Conn.Step rfcHpackDecoder environment serverStart invalidPreface serverAfterMagic := by
  intro h
  cases h

/-- A continuing client run sends its actual SETTINGS preface and remains
    quiescent while no peer frame arrives. -/
private def startupRun : Conn.Run rfcHpackDecoder where
  role := .client
  state := fun n => match n with
    | 0 => Conn.init .client
    | _ + 1 => (Conn.init .client).afterSend (.settings false [])
  event := fun n => match n with
    | 0 => .send (.settings false [])
    | _ + 1 => .peerSaw 1
  env := fun _ => environment
  start := rfl
  step := by
    intro n
    cases n with
    | zero => exact .send ⟨by decide, trivial⟩
    | succ n => exact .peerSaw 1 rfl

example : startupRun.Conforms := by
  have noReceive (q : Frame → Bool) (n : Nat) : startupRun.received q n = 0 := by
    have emptyEvent (k : Nat) : (startupRun.event k).accepted = none := by
      cases k <;> rfl
    unfold Conn.Run.received
    simp only [emptyEvent]
    induction n with
    | zero => rfl
    | succ n ih => simpa [sumBelow] using ih
  refine ⟨rfl, ⟨?_, ?_⟩, ?_⟩
  · intro i
    exact ⟨0, by rw [noReceive]; exact Nat.zero_le _⟩
  · intro payload i
    exact ⟨0, by rw [noReceive]; exact Nat.zero_le _⟩
  · intro i h
    cases i <;> contradiction

/-- A client run cannot start with DATA instead of its SETTINGS preface. -/
example : ¬ ∃ run : Conn.Run rfcHpackDecoder,
    run.role = .client ∧ run.event 0 = .send (.data 1 true none [1]) := by
  rintro ⟨run, role, first⟩
  have step := run.step 0
  rw [run.start, role, first] at step
  have allowed {c c' : Conn} {env : Env} {f : Frame}
      (h : Conn.Step rfcHpackDecoder env c (.send f) c') : SendValid c f := by
    cases h with
    | send valid => exact valid
  have invalid : sendViolations (Conn.init .client) (.data 1 true none [1]) ≠ [] := by decide
  exact invalid (allowed step).1

end Examples

end Http2
