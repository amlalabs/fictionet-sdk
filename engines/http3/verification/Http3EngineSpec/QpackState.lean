import QpackProtoSpec

/-! Stateful rules and their RFC checks, using the protocol wire definitions. -/

namespace Qpack

/-- Section 3.2.3: the maximum table capacity an encoder starts from. A client
using 0-RTT uses the remembered value of the server's setting (zero if none
was sent before); every other encoder starts from zero until it processes a
SETTINGS frame with a non-zero value. -/
def initialMaxTableCapacity (zeroRttRemembered : Option Nat) : Nat :=
  zeroRttRemembered.getD 0

/-- Section 3.2.3: what the server's SETTINGS frame may say when the client
used 0-RTT with `remembered` as the server's maximum table capacity. `sent` is
the value in the server's SETTINGS (`none` when the setting is omitted). When
the remembered value is zero, the server may send any value; otherwise it
MUST send the same value. -/
def zeroRttSettingOk (remembered : Nat) (sent : Option Nat) : Prop :=
  remembered = 0 ∨ sent = some remembered

/-- Section 3.2.3: an encoder that sees a server break `zeroRttSettingOk`
treats it as a connection error of type QPACK_DECODER_STREAM_ERROR. -/
def zeroRttSettingError : QpackError := ⟨.decoderStreamError, .connection⟩


/-- The dynamic table. `entries` is newest first. `insertCount` is the total
number of insertions ever made (Section 1.1, "Insert Count"); the entry at
list position `i` has absolute index `insertCount - 1 - i` (Section 3.2.4).
Initially the capacity is zero and the table is empty (Section 3.2.2). -/
structure DynTable where
  capacity : Nat := 0
  insertCount : Nat := 0
  entries : List Entry := []
  deriving DecidableEq, Repr

/-- Section 3.2.1: the size of the table is the sum of the sizes of its
entries. -/
def DynTable.size (t : DynTable) : Nat := (t.entries.map Entry.size).sum

/-- The number of entries evicted so far ("d" in Figures 2 to 4). -/
def DynTable.dropped (t : DynTable) : Nat := t.insertCount - t.entries.length

/-- The entry with absolute index `a`, if it was inserted and not evicted. -/
def DynTable.getAbs (t : DynTable) (a : Nat) : Option Entry :=
  if a < t.insertCount then t.entries[t.insertCount - 1 - a]? else none

/-- Section 3.2.5, encoder instructions: relative index 0 is the most recently
inserted entry. -/
def DynTable.getRel (t : DynTable) (r : Nat) : Option Entry := t.entries[r]?

/-- Sections 3.2.2: evict entries from the end of the table (the oldest) until
the size is at most `limit`. -/
def evictUntil (limit : Nat) (es : List Entry) : List Entry := go es.length es
where
  go : Nat → List Entry → List Entry
    | 0, es => es
    | f + 1, es => if (es.map Entry.size).sum ≤ limit then es else go f es.dropLast

/-- The absolute indices that `evictUntil limit` removes from `t`: the oldest
ones, starting at `t.dropped`. -/
def DynTable.evictedFor (t : DynTable) (limit : Nat) : List Nat :=
  List.range' t.dropped (t.entries.length - (evictUntil limit t.entries).length)

/-- Section 3.2.2: before a new entry is added, entries are evicted until the
size is at most (capacity - size of new entry); then the entry is added with
the next absolute index. Callers check `e.size ≤ t.capacity` first. -/
def DynTable.insert (t : DynTable) (e : Entry) : DynTable :=
  { t with
    entries := e :: evictUntil (t.capacity - e.size) t.entries
    insertCount := t.insertCount + 1 }

/-- Sections 3.2.2 and 4.3.1: a new capacity evicts entries until the size is
at most the new capacity. -/
def DynTable.setCapacity (t : DynTable) (c : Nat) : DynTable :=
  { t with capacity := c, entries := evictUntil c t.entries }


/-- The entry an insert instruction adds, resolving its name reference
against the table before any eviction (Section 3.2.2: "A new entry can
reference an entry in the dynamic table that will be evicted when adding this
new entry"). `none`: the static index is invalid (Section 3.1) or the
relative index names no entry in the table (Section 2.2.3). -/
def insertedEntry (t : DynTable) : EncoderInstr → Option Entry
  | .setCapacity _ => none
  | .insertNameRef (.static i) v => (staticEntry i).map fun e => ⟨e.name, v⟩
  | .insertNameRef (.dynamic r) v => (t.getRel r).map fun e => ⟨e.name, v⟩
  | .insertLiteral n v => some ⟨n, v⟩
  | .duplicate r => t.getRel r

/-- Decoder side, Sections 3.2.2, 3.2.3, 4.3: the effect of one encoder
instruction on the decoder's table, where `maxCapacity` is the
SETTINGS_QPACK_MAX_TABLE_CAPACITY the decoder sent. `none` is a connection
error of type QPACK_ENCODER_STREAM_ERROR, raised for: a capacity above
`maxCapacity` (4.3.1); an invalid static index (3.1); a reference to an
evicted or never-inserted entry (2.2.3); an entry larger than the capacity
(3.2.2). A zero advertised maximum forbids every encoder instruction,
including Set Dynamic Table Capacity zero (3.2.3); the HTTP/3 engine already
enforces this rule. Duplicate entries are not an error (3.2). -/
def applyEncoderInstr (maxCapacity : Nat) (t : DynTable) (i : EncoderInstr) : Option DynTable :=
  if maxCapacity = 0 then none else
  match i with
  | .setCapacity c => if c ≤ maxCapacity then some (t.setCapacity c) else none
  | _ =>
    match insertedEntry t i with
    | none => none
    | some e => if e.size ≤ t.capacity then some (t.insert e) else none

def encoderStreamError : QpackError := ⟨.encoderStreamError, .connection⟩

/-- The decoder reading its peer's encoder stream. `ok t done pending`: all
complete instructions so far are applied, giving table `t`; `pending` is an
incomplete instruction still waiting for octets. -/
inductive EncoderStreamResult where
  | ok (table : DynTable) (applied : List EncoderInstr) (pending : Bytes)
  | error (e : QpackError)
  deriving DecidableEq, Repr

/-- Sections 4.3, 7.4: instructions are decoded and applied in order. Input
that ends inside an instruction waits for more; an integer or string past the
limits, bad Huffman data, or a failed `applyEncoderInstr` is a connection
error of type QPACK_ENCODER_STREAM_ERROR (Section 7.4: "a connection error of
the appropriate type if on the encoder or decoder stream"). -/
def processEncoderStream (lim : Limits) (maxCapacity : Nat) (t : DynTable) (bytes : Bytes) :
    EncoderStreamResult :=
  go (bytes.length + 1) t [] bytes
where
  go : Nat → DynTable → List EncoderInstr → Bytes → EncoderStreamResult
    | 0, t, done, rest => .ok t done.reverse rest
    | f + 1, t, done, rest =>
      if rest.isEmpty then .ok t done.reverse rest else
      match parseEncoderInstr lim rest with
      | .error .truncated => .ok t done.reverse rest
      | .error _ => .error encoderStreamError
      | .ok (i, rest') =>
        match applyEncoderInstr maxCapacity t i with
        | none => .error encoderStreamError
        | some t' => go f t' (i :: done) rest'


/-! ## Decoder state and field section decoding (Sections 2.2, 4.5) -/

/-- Section 2.2.1, MAY: whether this decoder treats a Required Insert Count
larger than needed as a connection error of type QPACK_DECOMPRESSION_FAILED. -/
structure DecoderPolicy where
  rejectExcessRequiredInsertCount : Bool

/-- A field section the decoder has started reading on a blocked stream
(Section 2.2.1): its stream, its Required Insert Count and Base from the
prefix, and the octets of its representations, kept until the stream becomes
unblocked. -/
structure BlockedSection where
  streamId : Nat
  ric : Nat
  base : Nat
  rest : Bytes
  deriving DecidableEq, Repr

/-- The decoder's side of one connection.
* `maxTableCapacity`, `blockedStreams`: the SETTINGS_QPACK_MAX_TABLE_CAPACITY
  and SETTINGS_QPACK_BLOCKED_STREAMS this decoder sent (Section 5).
* `table`: its dynamic table.
* `knownReceived`: the Known Received Count it has told the encoder so far
  through its instructions (Section 2.1.4).
* `blocked`: every field section the decoder has started reading on a blocked
  stream and not yet decoded, in arrival order (Section 2.2.1).
* `toAck`: (stream ID, Required Insert Count) of each decoded field section
  with a non-zero declared Required Insert Count not yet acknowledged,
  oldest first (Section 2.2.2.1).
* `abandoned`: streams that were reset before their end or before all their
  encoded field sections were processed, or whose reading the decoder
  abandoned, and for which it has not yet sent a Stream Cancellation
  (Sections 2.2.2.2, 4.4.2). -/
structure DecoderState where
  maxTableCapacity : Nat
  blockedStreams : Nat
  table : DynTable := {}
  knownReceived : Nat := 0
  blocked : List BlockedSection := []
  toAck : List (Nat × Nat) := []
  abandoned : List Nat := []
  deriving DecidableEq, Repr

inductive SectionOutcome where
  /-- Section 2.2.1: the stream is blocked, either because this section's
  Required Insert Count is above the decoder's insert count or because an
  earlier section on the same stream is still blocked. The section is
  decoded later, once the stream becomes unblocked. -/
  | blocked (s : BlockedSection)
  /-- The field lines, in the order of their representations (Section 2.2),
  and the declared Required Insert Count. -/
  | decoded (requiredInsertCount : Nat) (lines : List FieldLine)
  | error (e : QpackError)
  deriving DecidableEq, Repr

/-- QPACK_DECOMPRESSION_FAILED, as a connection error. -/
def dfConnection : QpackError := ⟨.decompressionFailed, .connection⟩
/-- QPACK_DECOMPRESSION_FAILED, scope not stated by the RFC. -/
def dfEither : QpackError := ⟨.decompressionFailed, .either⟩

/-- How a reading failure in a field section is reported. Section 7.4: a value
past the limits on a request stream is a stream error of type
QPACK_DECOMPRESSION_FAILED; that sentence does not prescribe the scope on a
push stream. Truncation and bad Huffman data are failures to
interpret the section (Section 6); the RFC gives no scope. -/
def sectionFail (failure : Fail) (requestStream : Bool := true) : QpackError :=
  match failure with
  | .overLimit => ⟨.decompressionFailed, if requestStream then .stream else .either⟩
  | .truncated => dfEither
  | .badHuffman => dfEither

/-- Resolving a reference in a field section with Required Insert Count `ric`
and Base `base`. Returns the entry and, for a dynamic reference, its
absolute index.
* Static: an invalid index is a connection error (Section 3.1).
* Relative: absolute index Base - 1 - index (Section 3.2.5). An index at or
  past Base names no entry (it would be negative); the RFC gives no scope.
* Post-Base: absolute index Base + index (Section 3.2.6).
* Dynamic, both kinds: an absolute index ≥ RIC, or an entry already evicted,
  is a connection error (Section 2.2.3). -/
def resolveFieldRef (t : DynTable) (ric base : Nat) : FieldRef → Except QpackError (Entry × Option Nat)
  | .static i =>
    match staticEntry i with
    | some e => .ok (e, none)
    | none => .error dfConnection
  | .relative i =>
    if i < base then resolveAbs (base - 1 - i) else .error dfEither
  | .postBase i => resolveAbs (base + i)
where
  resolveAbs (a : Nat) : Except QpackError (Entry × Option Nat) :=
    if a ≥ ric then .error dfConnection
    else
      match t.getAbs a with
      | some e => .ok (e, some a)
      | none => .error dfConnection

/-- The field line a representation stands for (Sections 4.5.2 to 4.5.6), and
the absolute index it references, if dynamic. An indexed line takes name and
value from the entry; a literal with name reference takes only the name; the
N bit is carried in `neverIndex`. -/
def resolveRep (t : DynTable) (ric base : Nat) : Rep → Except QpackError (FieldLine × Option Nat)
  | .indexed r =>
    match resolveFieldRef t ric base r with
    | .error e => .error e
    | .ok (e, a) => .ok (⟨e.name, e.value, false⟩, a)
  | .literalRef n r v =>
    match resolveFieldRef t ric base r with
    | .error e => .error e
    | .ok (e, a) => .ok (⟨e.name, v, n⟩, a)
  | .literal n name v => .ok (⟨name, v, n⟩, none)

/-- Decodes the representations after the prefix, in order, until the
section's octets are used up. Also returns one more than the largest dynamic
absolute index referenced (0 if none): the lowest Required Insert Count that
could decode the section (Section 2.1.2). -/
def decodeLines (lim : Limits) (t : DynTable) (ric base : Nat) (bytes : Bytes)
    (requestStream : Bool := true) :
    Except QpackError (List FieldLine × Nat) :=
  go (bytes.length + 1) [] 0 bytes
where
  go : Nat → List FieldLine → Nat → Bytes → Except QpackError (List FieldLine × Nat)
    | 0, acc, need, _ => .ok (acc.reverse, need)
    | f + 1, acc, need, rest =>
      if rest.isEmpty then .ok (acc.reverse, need) else
      match parseRep lim rest with
      | .error e => .error (sectionFail e requestStream)
      | .ok (rep, rest') =>
        match resolveRep t ric base rep with
        | .error e => .error e
        | .ok (line, a) =>
          let need := match a with
            | some a => max need (a + 1)
            | none => need
          go f (line :: acc) need rest'

/-- The distinct stream IDs of the held sections. -/
def streamIds (l : List BlockedSection) : List Nat := (l.map (·.streamId)).eraseDups

/-- Section 2.2.1: the streams that are blocked at insert count `ic`. A stream
is blocked while some section the decoder has started reading on it has a
Required Insert Count above the insert count; a stream whose held sections
are all covered is unblocked, even before they are resumed, and does not
count toward SETTINGS_QPACK_BLOCKED_STREAMS (Section 2.1.2). -/
def blockedStreamIds (l : List BlockedSection) (ic : Nat) : List Nat :=
  streamIds (l.filter fun b => decide (b.ric > ic))

/-- Decoding the representations of a section whose stream is not blocked,
with Required Insert Count `ric` and Base `base`. Every representation is
decoded against the table. A RIC smaller than needed cannot pass (Section
2.2.3 rejects each reference at or past RIC). A RIC larger than needed is a
connection error if the policy says so (Section 2.2.1, MAY). -/
def decodeBody (lim : Limits) (pol : DecoderPolicy) (t : DynTable) (ric base : Nat)
    (bytes : Bytes) (requestStream : Bool := true) : SectionOutcome :=
  match decodeLines lim t ric base bytes requestStream with
  | .error e => .error e
  | .ok (lines, need) =>
    if ric > need ∧ pol.rejectExcessRequiredInsertCount then .error dfConnection
    else .decoded ric lines

/-- RFC 9114 Sections 6.1 and 6.2: request streams are client-initiated
bidirectional streams, whose QUIC stream IDs are multiples of four. Push
streams are server-initiated unidirectional streams. The enclosing HTTP/3
layer checks that the stream can carry field sections. -/
def isRequestStream (sid : Nat) : Bool := sid % 4 == 0

/-- Decoding one extracted encoded field section that arrived on stream
`sid` (excluding the Push ID in a PUSH_PROMISE frame, RFC 9114 Section 7.2.5).
1. Required Insert Count (8+), reconstructed by Section 4.5.1.1.
2. Sign and Delta Base (7+), giving Base by Section 4.5.1.2.
3. The stream is blocked if the RIC is above the decoder's insert count, or if
   the decoder still holds an earlier blocked section on the same stream: a
   stream becomes unblocked only when the insert count reaches the RIC of
   "all encoded field sections the decoder has started reading from the
   stream" (Section 2.2.1), so a later section never overtakes an earlier
   one. The section is then held. Only streams with a held section whose
   RIC is above the insert count are blocked (`blockedStreamIds`); a held
   stream already unblocked by the insert count is not. If this section's
   RIC is above the insert count and that makes more blocked streams than the
   decoder's SETTINGS_QPACK_BLOCKED_STREAMS, it is a connection error of type
   QPACK_DECOMPRESSION_FAILED (Section 2.1.2).
4. Otherwise the representations are decoded by `decodeBody`. -/
def decodeSection (lim : Limits) (pol : DecoderPolicy) (st : DecoderState) (sid : Nat)
    (bytes : Bytes) : SectionOutcome :=
  match bytes with
  | [] => .error dfEither
  | b0 :: r0 =>
    match readInt lim .requiredInsertCount 8 b0 r0 with
    | .error e => .error (sectionFail e (isRequestStream sid))
    | .ok (enc, r1) =>
      match decodeRequiredInsertCount st.maxTableCapacity st.table.insertCount enc with
      | none => .error dfConnection
      | some ric =>
        match r1 with
        | [] => .error dfEither
        | b1 :: r2 =>
          match readInt lim .deltaBase 7 b1 r2 with
          | .error e => .error (sectionFail e (isRequestStream sid))
          | .ok (delta, r3) =>
            match decodeBase ric (b1.toNat ≥ 0x80) delta with
            | none => .error dfEither
            | some base =>
              let ic := st.table.insertCount
              if ric > ic ∨ sid ∈ streamIds st.blocked then
                let ids := blockedStreamIds st.blocked ic
                let ids := if ric > ic ∧ sid ∉ ids then sid :: ids else ids
                if ids.length > st.blockedStreams then .error dfConnection
                else .blocked ⟨sid, ric, base, r3⟩
              else decodeBody lim pol st.table ric base r3 (isRequestStream sid)

/-- Section 2.2.1: stream `sid` is unblocked when the insert count is at least
the Required Insert Count of every section the decoder has started reading on
it. -/
def DecoderState.streamUnblocked (st : DecoderState) (sid : Nat) : Bool :=
  st.blocked.all fun b => b.streamId != sid || decide (b.ric ≤ st.table.insertCount)

/-- Resuming stream `sid`: once it is unblocked, its earliest held section is
decoded, with the Required Insert Count and Base read from its prefix when it
arrived (Section 2.2.1). `none` while the stream is still blocked or holds no
section. -/
def resumeSection (lim : Limits) (pol : DecoderPolicy) (st : DecoderState) (sid : Nat) :
    Option SectionOutcome :=
  if st.streamUnblocked sid then
    (st.blocked.find? (·.streamId == sid)).map fun b =>
      decodeBody lim pol st.table b.ric b.base b.rest (isRequestStream sid)
  else none

/-- Sections 4.5.2 through 4.5.6: read just a representation's reference,
before reading any literal value. This permits detecting an invalid name
reference even if the following literal is also malformed. -/
def parseRepReference (lim : Limits) : Bytes → Except Fail (Option FieldRef)
  | [] => .error .truncated
  | b :: rest =>
    let x := b.toNat
    let read (n : Nat) (ref : Nat → FieldRef) :=
      match readInt lim .fieldIndex n b rest with
      | .error e => .error e
      | .ok (i, _) => .ok (some (ref i))
    if x ≥ 0x80 then read 6 (if (x / 0x40) % 2 == 1 then .static else .relative)
    else if x ≥ 0x40 then read 4 (if (x / 0x10) % 2 == 1 then .static else .relative)
    else if x ≥ 0x20 then .ok none
    else if x ≥ 0x10 then read 4 .postBase
    else read 3 .postBase

/-- Sections 2.2.1, 2.2.3 and 3.1: independently detectable reference
faults. While blocked, an insertion that has not arrived is not an invalid
reference; an evicted entry or an index at or past RIC is invalid already.
Static indices can be checked even when the section's prefix is invalid. -/
def referenceFault (t : DynTable) (ricBase : Option (Nat × Nat)) : FieldRef → Option QpackError
  | .static i => if (staticEntry i).isNone then some dfConnection else none
  | .relative i => ricBase.bind fun (ric, base) =>
      if i < base then dynamicFault ric (base - 1 - i) else some dfEither
  | .postBase i => ricBase.bind fun (ric, base) => dynamicFault ric (base + i)
where
  dynamicFault (ric a : Nat) : Option QpackError :=
    if a ≥ ric ∨ (a < t.insertCount ∧ (t.getAbs a).isNone) then some dfConnection else none

/-- Sections 2.2.3, 4.1, 4.5 and 7.4: faults independently established in
the representation sequence. Syntax locates the next representation even
when a previous reference was invalid. No arbitrary byte suffix is treated
as a representation. A malformed literal can prevent locating later fields,
but cannot conceal a fault in its own already parsed name reference. -/
def representationFaults (lim : Limits) (t : DynTable) (ricBase : Option (Nat × Nat))
    (requestStream : Bool) (bytes : Bytes) : List QpackError :=
  go (bytes.length + 1) bytes
where
  go : Nat → Bytes → List QpackError
    | 0, _ => []
    | fuel + 1, bytes =>
      if bytes.isEmpty then [] else
      let headFault := match parseRepReference lim bytes with
        | .ok (some ref) => (referenceFault t ricBase ref).toList
        | _ => []
      match parseRep lim bytes with
      | .error e => headFault ++ [sectionFail e requestStream]
      | .ok (_, rest) => headFault ++ go fuel rest

/-- Sections 2.2 and 4.5.1: independent prefix and representation faults.
Parsing the Delta Base is possible even when the encoded RIC is invalid;
checking its literal lengths does not require a valid Base. The ordinary
decoder additionally detects blocked-stream overflow and an excessive RIC
under the selected policy. Those faults are included separately by
`SectionOutcomeAllowed`. -/
def sectionFaults (lim : Limits) (st : DecoderState) (sid : Nat) : Bytes → List QpackError
  | [] => [dfEither]
  | b0 :: r0 =>
    match readInt lim .requiredInsertCount 8 b0 r0 with
    | .error e => [sectionFail e (isRequestStream sid)]
    | .ok (enc, r1) =>
      let ric := decodeRequiredInsertCount st.maxTableCapacity st.table.insertCount enc
      let ricFault := if ric.isNone then [dfConnection] else []
      match r1 with
      | [] => ricFault ++ [dfEither]
      | b1 :: r2 =>
        match readInt lim .deltaBase 7 b1 r2 with
        | .error e => ricFault ++ [sectionFail e (isRequestStream sid)]
        | .ok (delta, rest) =>
          let ricBase := ric.bind fun r =>
            (decodeBase r (b1.toNat ≥ 0x80) delta).map fun base => (r, base)
          let baseFault := if ric.isSome && ricBase.isNone then [dfEither] else []
          ricFault ++ baseFault ++
            representationFaults lim st.table ricBase (isRequestStream sid) rest

/-- Sections 2.2, 6 and 7.4; RFC 9114 Section 8: decoder conformance permits
any independently established fault, with that fault's required scope.
Success still requires exactly the specified lines and their order. This
does not infer error precedence from the required order of emitted fields,
or weaken a sole invalid static index into an optional stream error. -/
def SectionOutcomeAllowed (lim : Limits) (pol : DecoderPolicy) (st : DecoderState)
    (sid : Nat) (bytes : Bytes) (result : SectionOutcome) : Prop :=
  match result with
  | .error actual =>
    (∃ expected, decodeSection lim pol st sid bytes = .error expected ∧ expected.allows actual) ∨
    (∃ expected ∈ sectionFaults lim st sid bytes, expected.allows actual)
  | _ => decodeSection lim pol st sid bytes = result

/-- Sections 2.2.1, 2.2.3 and 7.4: the same choice of independently
established faults for a body whose RIC and Base have already been read. -/
def BodyOutcomeAllowed (lim : Limits) (pol : DecoderPolicy) (t : DynTable)
    (ric base : Nat) (bytes : Bytes) (requestStream : Bool) (result : SectionOutcome) : Prop :=
  match result with
  | .error actual =>
    (∃ expected, decodeBody lim pol t ric base bytes requestStream = .error expected ∧
      expected.allows actual) ∨
    (∃ expected ∈ representationFaults lim t (some (ric, base)) requestStream bytes,
      expected.allows actual)
  | _ => decodeBody lim pol t ric base bytes requestStream = result

/-- Section 2.2.1: resumption uses the earliest held section and the RIC
and Base saved when its prefix arrived. Reconstructing its encoded RIC
against the later insert count could select a different wrap. Competing
fault choices and error escalation remain available after blocking. -/
def ResumeOutcomeAllowed (lim : Limits) (pol : DecoderPolicy) (st : DecoderState)
    (sid : Nat) (result : Option SectionOutcome) : Prop :=
  if st.streamUnblocked sid then
    match st.blocked.find? (·.streamId == sid) with
    | none => result = none
    | some b => ∃ outcome, result = some outcome ∧
        BodyOutcomeAllowed lim pol st.table b.ric b.base b.rest (isRequestStream sid) outcome
  else result = none

/-- The decoder's state after a section outcome on stream `sid`. A blocked
section is held. A decoded section (fresh, or the earliest held section of
`sid` when resumed) is no longer held, and with a non-zero declared Required
Insert Count it is owed a Section Acknowledgment (Sections 2.2.2.1, 4.4.1). -/
def DecoderState.afterSection (st : DecoderState) (sid : Nat) : SectionOutcome → DecoderState
  | .blocked b => { st with blocked := st.blocked ++ [b] }
  | .decoded ric _ =>
    let st := { st with blocked := st.blocked.eraseP (·.streamId == sid) }
    if ric = 0 then st else { st with toAck := st.toAck ++ [(sid, ric)] }
  | .error _ => st

/-- Sections 2.2.2.2, 4.4.2: stream `sid` was reset before its end or before
all its encoded field sections were processed, or the decoder abandoned
reading it. Its held sections will never be decoded; a Stream Cancellation
for it becomes due. Sections already decoded stay owed their
acknowledgments (Section 2.2.2.1 has no exception). -/
def DecoderState.onAbandon (st : DecoderState) (sid : Nat) : DecoderState :=
  { st with
    blocked := st.blocked.filter (·.streamId != sid)
    abandoned := if sid ∈ st.abandoned then st.abandoned else st.abandoned ++ [sid] }

/-- The decoder instructions a decoder MUST send (it may send them in any
order and at any time; the RFC sets no deadline).
* A Section Acknowledgment for each decoded section with a non-zero declared
  Required Insert Count (Section 2.2.2.1: "After the decoder finishes
  decoding a field section encoded using representations containing dynamic
  table references, it MUST emit a Section Acknowledgment instruction").
* A Stream Cancellation for each abandoned stream (Sections 2.2.2.2, 4.4.2),
  except that a decoder whose maximum table capacity is zero MAY omit it. -/
def DecoderState.owes (st : DecoderState) : DecoderInstr → Prop
  | .sectionAck sid => ∃ ric, (sid, ric) ∈ st.toAck
  | .streamCancel sid => sid ∈ st.abandoned ∧ st.maxTableCapacity ≠ 0
  | .insertCountIncrement _ => False

/-- A decoder has met its sending obligations when it owes nothing. -/
def DecoderState.settled (st : DecoderState) : Prop :=
  st.toAck = [] ∧ (st.maxTableCapacity = 0 ∨ st.abandoned = [])

/-- What a decoder may send on its decoder stream.
* Section Acknowledgment for stream `sid`: only for a decoded section with a
  non-zero Required Insert Count not yet acknowledged on that stream
  (anything else is an error at the encoder, Section 4.4.1).
* Stream Cancellation: only for a stream that was reset or whose reading it
  abandoned (Sections 2.2.2.2, 4.4.2). A cancellation tells the encoder that
  every reference on that stream is no longer outstanding, so it is never
  sent for a stream the decoder is still reading.
* Insert Count Increment: non-zero, and never past the decoder's insert
  count (Section 4.4.3: anything else is an error at the encoder). -/
def DecoderMaySend (st : DecoderState) : DecoderInstr → Prop
  | .sectionAck sid => ∃ ric, (sid, ric) ∈ st.toAck
  | .streamCancel sid => sid ∈ st.abandoned
  | .insertCountIncrement k => 1 ≤ k ∧ st.knownReceived + k ≤ st.table.insertCount

/-- The decoder's state after sending an instruction. A Section
Acknowledgment acknowledges the earliest unacknowledged section on that
stream and raises the Known Received Count to its RIC if lower
(Section 2.1.4); a Stream Cancellation discharges the cancellation owed for
that stream; an Increment adds to the Known Received Count (Section 4.4.3). -/
def DecoderState.afterSend (st : DecoderState) : DecoderInstr → DecoderState
  | .sectionAck sid =>
    match st.toAck.find? (fun p => p.1 == sid) with
    | some p => { st with
        toAck := st.toAck.erase p
        knownReceived := max st.knownReceived p.2 }
    | none => st
  | .streamCancel sid => { st with abandoned := st.abandoned.erase sid }
  | .insertCountIncrement k => { st with knownReceived := st.knownReceived + k }

/-! ## Encoder state and what an encoder may send (Sections 2.1, 3.2, 4.3, 4.5) -/

end Qpack
namespace Http3Engine

/-- A sent field section with a non-zero Required Insert Count that is not yet
acknowledged: its stream, Required Insert Count, the absolute indices it
references, and whether its stream was cancelled. A cancelled section's
references are no longer outstanding (Section 2.2.2.2), but the section was
not acknowledged, so a later Section Acknowledgment can still name it
(Sections 2.2.2.1, 4.4.1). The HTTP/3 engine keeps the same record. -/
structure Outstanding where
  stream : Nat
  required : Nat
  references : List Nat
  cancelled : Bool := false
  deriving DecidableEq, Repr

/-- Cancellation releases reference storage but does not acknowledge the
section. Keep its stream and Required Insert Count for a later ACK (RFC 9204
sections 2.1.4, 2.2.2.2 and 4.4.1). These are live feedback obligations, charged
to local sender admission, not a history that can grow without reservation. -/
def Outstanding.cancel (entry : Outstanding) : Outstanding :=
  { entry with references := [], cancelled := true }

def Outstanding.storage (entry : Outstanding) : Nat := 1 + entry.references.length

def outstandingStorage (sections : List Outstanding) : Nat := (sections.map Outstanding.storage).sum

theorem cancel_storage (sections : List Outstanding) (stream : Nat) :
    outstandingStorage (sections.map fun entry =>
      if entry.stream == stream then entry.cancel else entry) ≤ outstandingStorage sections := by
  induction sections with
  | nil => simp [outstandingStorage]
  | cons entry rest ih =>
    simp only [outstandingStorage, List.map_cons, List.sum_cons, List.map_map] at *
    split <;> simp_all [Outstanding.storage, Outstanding.cancel] <;> omega

theorem erase_storage (sections : List Outstanding) (entry : Outstanding) :
    outstandingStorage (sections.erase entry) ≤ outstandingStorage sections := by
  induction sections with
  | nil => simp [outstandingStorage]
  | cons first rest ih =>
    simp only [List.erase_cons]
    split <;> simp_all [outstandingStorage, Outstanding.storage] <;> omega

end Http3Engine
namespace Qpack

/-- The encoder's side of one connection.
* `maxTableCapacity`, `blockedStreams`: the peer decoder's settings (Section 5,
  and Section 3.2.3 for the value in force before SETTINGS arrive).
* `table`: the encoder's dynamic table.
* `knownReceived`: Known Received Count (Section 2.1.4).
* `outstanding`: unacknowledged field sections with a non-zero Required
  Insert Count, oldest first.
The N bit belongs to a field occurrence, not to all equal table entries.
`EncoderMayInsertField` checks that occurrence at insertion time
(Sections 4.5.4 and 7.1.3). -/
structure EncoderState where
  maxTableCapacity : Nat
  blockedStreams : Nat
  table : DynTable := {}
  knownReceived : Nat := 0
  outstanding : List Http3Engine.Outstanding := []
  deriving DecidableEq, Repr

/-- Sections 2.1.1, 2.2.2.2: an entry is evictable once its insertion is
acknowledged (absolute index below the Known Received Count) and no
unacknowledged, uncancelled field section references it. References on the
encoder stream never count. -/
def EncoderState.evictable (st : EncoderState) (a : Nat) : Prop :=
  a < st.knownReceived ∧ ∀ o ∈ st.outstanding, o.cancelled = false → a ∉ o.references

/-- What an encoder may send on its encoder stream.
* Nothing at all while the decoder's maximum table capacity is zero
  (Section 3.2.3).
* Set Dynamic Table Capacity: at most the decoder's maximum (Sections 3.2.3,
  4.3.1), and evicting only evictable entries (Section 4.3.1).
* An insert or duplicate: its name or entry reference resolves (Sections 3.1,
  2.2.3), the new entry fits the capacity (Section 3.2.2), and every entry it
  evicts is evictable (Sections 2.1.1, 3.2.2: "the encoder MUST NOT insert
  that entry ... (including duplicates of existing entries)"). This is the
  table rule; inserting an application field additionally requires
  `EncoderMayInsertField`. Independent speculative insertions are permitted
  by Section 2.1. -/
def EncoderMaySend (st : EncoderState) (i : EncoderInstr) : Prop :=
  st.maxTableCapacity ≠ 0 ∧
  match i with
  | .setCapacity c =>
    c ≤ st.maxTableCapacity ∧ ∀ a ∈ st.table.evictedFor c, st.evictable a
  | _ =>
    ∃ e, insertedEntry st.table i = some e ∧ e.size ≤ st.table.capacity ∧
      ∀ a ∈ st.table.evictedFor (st.table.capacity - e.size), st.evictable a

/-- Sections 2.1, 4.5.4 and 7.1.3: inserting this particular input field
requires its permission to index and must insert exactly its name and value.
An equal, unprotected occurrence does not change this occurrence's N bit. -/
def EncoderMayInsertField (st : EncoderState) (line : FieldLine) (i : EncoderInstr) : Prop :=
  line.neverIndex = false ∧
  insertedEntry st.table i = some ⟨line.name, line.value⟩ ∧ EncoderMaySend st i

/-- The encoder's table after sending an allowed instruction: the same update
the decoder makes. -/
def EncoderState.afterSend (st : EncoderState) (i : EncoderInstr) : EncoderState :=
  match applyEncoderInstr st.maxTableCapacity st.table i with
  | some t => { st with table := t }
  | none => st


/-- Encoder side, Section 4.4: the effect of one decoder instruction. `none`
is a connection error of type QPACK_DECODER_STREAM_ERROR, raised for: a
Section Acknowledgment on a stream on which every section with a non-zero RIC
has already been acknowledged (4.4.1; a cancelled section was not
acknowledged, so it does not count as acknowledged here); an Increment of
zero, or one that takes the Known Received Count past the number of
insertions the encoder has sent (4.4.3).
* Section Acknowledgment: acknowledges the earliest unacknowledged section
  with dynamic references on that stream, cancelled or not (2.2.2.1), and
  raises the Known Received Count to its RIC if lower (2.1.4).
* Stream Cancellation: every reference on that stream is no longer
  outstanding (2.2.2.2). It says nothing about received inserts, and it
  acknowledges nothing.
* Insert Count Increment: adds to the Known Received Count (4.4.3). -/
def applyDecoderInstr (st : EncoderState) : DecoderInstr → Option EncoderState
  | .sectionAck sid =>
    match st.outstanding.find? (fun o => o.stream == sid) with
    | none => none
    | some o => some { st with
        outstanding := st.outstanding.erase o
        knownReceived := max st.knownReceived o.required }
  | .streamCancel sid => some { st with
      outstanding := st.outstanding.map fun o =>
        if o.stream == sid then o.cancel else o }
  | .insertCountIncrement k =>
    if k = 0 ∨ st.knownReceived + k > st.table.insertCount then none
    else some { st with knownReceived := st.knownReceived + k }

def decoderStreamError : QpackError := ⟨.decoderStreamError, .connection⟩

inductive DecoderStreamResult where
  | ok (st : EncoderState) (applied : List DecoderInstr) (pending : Bytes)
  | error (e : QpackError)
  deriving DecidableEq, Repr

/-- The encoder reading its peer's decoder stream, in order. Input that ends
inside an instruction waits; an integer past the limits or a failed
`applyDecoderInstr` is a connection error of type QPACK_DECODER_STREAM_ERROR
(Sections 4.4, 7.4). -/
def processDecoderStream (lim : Limits) (st : EncoderState) (bytes : Bytes) : DecoderStreamResult :=
  go (bytes.length + 1) st [] bytes
where
  go : Nat → EncoderState → List DecoderInstr → Bytes → DecoderStreamResult
    | 0, st, done, rest => .ok st done.reverse rest
    | f + 1, st, done, rest =>
      if rest.isEmpty then .ok st done.reverse rest else
      match parseDecoderInstr lim rest with
      | .error .truncated => .ok st done.reverse rest
      | .error _ => .error decoderStreamError
      | .ok (i, rest') =>
        match applyDecoderInstr st i with
        | none => .error decoderStreamError
        | some st' => go f st' (i :: done) rest'

/-- Encoder side: the entry a reference in a field section names in the
encoder's table, with its absolute index if dynamic. Relative indices count
down from Base - 1 and must stay below Base; post-Base indices count up from
Base (Sections 3.2.5, 3.2.6). -/
def lookupFieldRef (t : DynTable) (base : Nat) : FieldRef → Option (Entry × Option Nat)
  | .static i => (staticEntry i).map fun e => (e, none)
  | .relative i =>
    if i < base then (t.getAbs (base - 1 - i)).map fun e => (e, some (base - 1 - i)) else none
  | .postBase i => (t.getAbs (base + i)).map fun e => (e, some (base + i))

/-- The dynamic absolute index a representation references, if any. -/
def repRef (t : DynTable) (base : Nat) : Rep → Option Nat
  | .indexed r => (lookupFieldRef t base r).bind Prod.snd
  | .literalRef _ r _ => (lookupFieldRef t base r).bind Prod.snd
  | .literal _ _ _ => none

/-- Which representations may stand for field line `l` (Sections 4.5.2 to
4.5.6, 7.1.3), given the encoder's table and the Base.
* Indexed: the referenced entry has exactly the line's name and value.
* Literal with name reference: the entry's name is the line's name, the value
  is the line's value.
* Literal with literal name: name and value are the line's.
* A line with `neverIndex` (received with the N bit set, or one the encoder
  protects) MUST use a literal representation with the N bit set
  (Sections 4.5.4, 7.1.3). The N bit may be set on any literal. -/
def RepFor (t : DynTable) (base : Nat) (rep : Rep) (l : FieldLine) : Prop :=
  match rep with
  | .indexed r =>
    l.neverIndex = false ∧ ∃ e a, lookupFieldRef t base r = some (e, a) ∧ e.name = l.name ∧ e.value = l.value
  | .literalRef n r v =>
    (l.neverIndex → n = true) ∧ v = l.value ∧
      ∃ e a, lookupFieldRef t base r = some (e, a) ∧ e.name = l.name
  | .literal n name v => (l.neverIndex → n = true) ∧ name = l.name ∧ v = l.value


/-- Section 2.1.2: the streams that could become blocked are those with an
unacknowledged section whose RIC is above the Known Received Count (a
cancelled stream is no longer read, so it cannot block). Sending
a section with Required Insert Count `ric` on stream `sid` must keep their
number within the decoder's SETTINGS_QPACK_BLOCKED_STREAMS ("at all
times"). -/
def EncoderState.blockingOk (st : EncoderState) (sid ric : Nat) : Prop :=
  let ids := (st.outstanding.filter (fun o => !o.cancelled && o.required > st.knownReceived)).map
    (·.stream) |>.eraseDups
  let ids := if ric > st.knownReceived ∧ sid ∉ ids then sid :: ids else ids
  ids.length ≤ st.blockedStreams


/-- What an encoder may send as the encoded field section for field lines
`lines` on stream `sid`: some Base, one representation per line in the same
order (Section 2.1: "MUST emit field representations in the order they
appear in the input field section"), each one allowed by `RepFor`, the
Required Insert Count exactly as Section 2.1.2 defines it (a decoder MUST
reject a smaller one and MAY reject a larger one, Section 2.2.1), the
blocked-stream limit kept, and every permitted wire encoding. The same
representation witnesses determine both the bytes and `refs`; these cannot
be chosen independently for reference tracking (Section 2.1.1). -/
def EncodedSection (st : EncoderState) (sid : Nat) (lines : List FieldLine)
    (bytes : Bytes) (refs : List Nat) : Prop :=
  ∃ (base : Nat) (reps : List Rep) (chunks : List Bytes) (prefixBytes : Bytes),
    reps.length = lines.length ∧
    chunks.length = reps.length ∧
    (∀ p ∈ reps.zip lines, RepFor st.table base p.1 p.2) ∧
    (∀ p ∈ reps.zip chunks, RepOctets p.1 p.2) ∧
    refs = reps.filterMap (repRef st.table base) ∧
    let ric := requiredInsertCount refs
    st.blockingOk sid ric ∧
    PrefixOctets st.maxTableCapacity ric base prefixBytes ∧
    bytes = prefixBytes ++ chunks.flatten

/-- Sections 2.1 and 4.5: permission to send, projecting the reference
witnesses of `EncodedSection`. State transitions must use those same
witnesses, as `EncoderStep.section` does. -/
def EncoderMaySendSection (st : EncoderState) (sid : Nat) (lines : List FieldLine)
    (bytes : Bytes) : Prop := ∃ refs, EncodedSection st sid lines bytes refs

/-- The encoder's state after sending a section with references `refs` on
stream `sid`: a section with dynamic references is outstanding until
acknowledged or cancelled (Section 2.1.1). -/
def EncoderState.afterSection (st : EncoderState) (sid : Nat) (refs : List Nat) : EncoderState :=
  let ric := requiredInsertCount refs
  if ric = 0 then st else { st with outstanding := st.outstanding ++ [{ stream := sid, required := ric, references := refs }] }

/-! ## Connection histories (Sections 2 through 5) -/

/-- Sections 2.1 and 3.2: the initial encoder has an empty table and no
feedback or outstanding references. `EncoderTrace` supplies zero capacity
unless HTTP/3 accepted 0-RTT using a remembered setting. -/
def EncoderState.initial (maxTableCapacity blockedStreams : Nat) : EncoderState :=
  { maxTableCapacity, blockedStreams }

/-- Sections 2.2 and 3.2: the initial decoder has an empty table and no
pending sections or feedback. The settings are the values it advertises. -/
def DecoderState.initial (maxTableCapacity blockedStreams : Nat) : DecoderState :=
  { maxTableCapacity, blockedStreams }

/-- Sections 2.1, 4.3 through 4.5, and 7.1.3: semantic encoder actions.
`insertField` identifies the actual input occurrence being inserted;
`instruction` covers capacity changes and independent speculative inserts,
not insertion on behalf of an input occurrence. This distinction is input
provenance, not a flag the encoder may change to clear a received N bit.
The section event carries its actual ordered input field lines. -/
inductive EncoderEvent where
  | settings (capacity : Option Nat) (blockedStreams : Nat)
  | instruction (i : EncoderInstr) (bytes : Bytes)
  | insertField (line : FieldLine) (i : EncoderInstr) (bytes : Bytes)
  | section (sid : Nat) (lines : List FieldLine) (bytes : Bytes)
  | feedback (bytes : Bytes)

/-- Sections 2.1, 3.2 and 4: successful encoder transitions. The sent
section's bytes, source lines, and outstanding references share one witness.
Received feedback is parsed with fixed implementation limits and applied
only when valid. Errors are specified by `processDecoderStream`.
Stream fragments are assembled by that function; a feedback event here is
one complete instruction, preserving decoder-stream order. -/
inductive EncoderStep (lim : Limits) : EncoderState → EncoderEvent → EncoderState → Prop where
  /-- Section 3.2.3: receipt of SETTINGS must preserve a nonzero remembered
  capacity; otherwise it raises `zeroRttSettingError`. SETTINGS framing,
  duplicate settings and other 0-RTT setting restrictions are HTTP/3 rules. -/
  | settings : zeroRttSettingOk st.maxTableCapacity capacity →
      EncoderStep lim st (.settings capacity blockedStreams)
        { st with maxTableCapacity := capacity.getD 0, blockedStreams }
  | instruction : EncoderMaySend st i → EncoderInstrOctets i bytes →
      EncoderStep lim st (.instruction i bytes) (st.afterSend i)
  | insertField : EncoderMayInsertField st line i → EncoderInstrOctets i bytes →
      EncoderStep lim st (.insertField line i bytes) (st.afterSend i)
  | section : EncodedSection st sid lines bytes refs →
      EncoderStep lim st (.section sid lines bytes) (st.afterSection sid refs)
  | feedback : parseDecoderInstr lim bytes = .ok (i, []) →
      applyDecoderInstr st i = some next →
      EncoderStep lim st (.feedback bytes) next

/-- Sections 2.2 and 4: decoder events expose the actual section result,
including held sections. `abandon` is notification from the enclosing
stream layer that the reset/abandonment condition in Section 2.2.2.2 occurred;
it is not an arbitrary reason to cancel a stream still being read. -/
inductive DecoderEvent where
  | instruction (bytes : Bytes)
  | section (sid : Nat) (bytes : Bytes) (result : SectionOutcome)
  | resume (sid : Nat) (result : SectionOutcome)
  | abandon (sid : Nat)
  | feedback (i : DecoderInstr) (bytes : Bytes)

/-- Sections 2.2, 3.2 and 4: successful decoder transitions bind decoded
outcomes to their input and stream, then account for precisely those outcomes.
Error outcomes cannot continue this successful history; `decodeSection`,
`resumeSection`, and `processEncoderStream` specify their errors. -/
inductive DecoderStep (lim : Limits) (pol : DecoderPolicy) :
    DecoderState → DecoderEvent → DecoderState → Prop where
  | instruction : parseEncoderInstr lim bytes = .ok (i, []) →
      applyEncoderInstr st.maxTableCapacity st.table i = some table →
      DecoderStep lim pol st (.instruction bytes) { st with table }
  | section : decodeSection lim pol st sid bytes = result →
      (∀ e, result ≠ .error e) →
      DecoderStep lim pol st (.section sid bytes result) (st.afterSection sid result)
  | resume : resumeSection lim pol st sid = some result →
      (∀ e, result ≠ .error e) →
      DecoderStep lim pol st (.resume sid result) (st.afterSection sid result)
  | abandon : DecoderStep lim pol st (.abandon sid) (st.onAbandon sid)
  | feedback : DecoderMaySend st i → DecoderInstrOctets i bytes →
      DecoderStep lim pol st (.feedback i bytes) (st.afterSend i)

/-- Sections 2 through 5: compose actual transitions; intermediate states
are consequences of events, not arbitrary parameters of the history. -/
inductive EncoderRun (lim : Limits) :
    EncoderState → List EncoderEvent → EncoderState → Prop where
  | nil : EncoderRun lim st [] st
  | cons : EncoderStep lim st event next → EncoderRun lim next events final →
      EncoderRun lim st (event :: events) final

/-- Sections 2 through 5: decoder histories preserve stream order and all
state changes of the decoder transitions. -/
inductive DecoderRun (lim : Limits) (pol : DecoderPolicy) :
    DecoderState → List DecoderEvent → DecoderState → Prop where
  | nil : DecoderRun lim pol st [] st
  | cons : DecoderStep lim pol st event next → DecoderRun lim pol next events final →
      DecoderRun lim pol st (event :: events) final

/-- Section 3.2.3; RFC 9114 Section 7.2.4: SETTINGS is processed once.
This is the enclosing protocol's notification, not an encoder choice. -/
def EncoderEvent.isSettings : EncoderEvent → Bool
  | .settings _ _ => true
  | _ => false

/-- Sections 2.1 and 3.2.3: histories start with zero capacity, or the
remembered setting for accepted 0-RTT. `blocked` is the effective initial
blocked-stream setting supplied by HTTP/3. Receipt of SETTINGS is a checked
event, and cannot silently change a remembered nonzero capacity. -/
def EncoderTrace (lim : Limits) (zeroRttRemembered : Option Nat) (blocked : Nat) (events : List EncoderEvent)
    (final : EncoderState) : Prop :=
  (events.filter EncoderEvent.isSettings).length ≤ 1 ∧
  EncoderRun lim (EncoderState.initial (initialMaxTableCapacity zeroRttRemembered) blocked) events final

/-- Sections 2.2 and 3.2: decoder histories also start from the empty state.
This is a finite prefix; required feedback may still be owed. -/
def DecoderTrace (lim : Limits) (pol : DecoderPolicy) (capacity blocked : Nat)
    (events : List DecoderEvent) (final : DecoderState) : Prop :=
  DecoderRun lim pol (DecoderState.initial capacity blocked) events final

/-- Sections 2.2.2.1 and 2.2.2.2: a completed successful history must also
discharge every required acknowledgment and cancellation. Merely allowing
feedback transitions does not discharge these obligations. -/
def DecoderTraceComplete (lim : Limits) (pol : DecoderPolicy) (capacity blocked : Nat)
    (events : List DecoderEvent) (final : DecoderState) : Prop :=
  DecoderTrace lim pol capacity blocked events final ∧ final.blocked = [] ∧ final.settled


def strictPolicy : DecoderPolicy := ⟨true⟩

/-- RFC 7541 Appendix C.1: 10 with a 5-bit prefix, 1337 with a 5-bit prefix,
42 at an octet boundary. -/
example : intEncode 5 0 10 = [0x0a] := by decide +kernel
example : intEncode 5 0 1337 = [0x1f, 0x9a, 0x0a] := by decide +kernel
example : intEncode 8 0 42 = [0x2a] := by decide +kernel
example : readInt floorLimits .capacity 5 0x1f [0x9a, 0x0a] = .ok (1337, []) := by decide +kernel

/-- RFC 7541 Appendix C.4.1: "www.example.com" Huffman encoded. -/
example : huffmanEncode (ascii "www.example.com") =
    [0xf1, 0xe3, 0xc2, 0xe5, 0xf2, 0x3a, 0x6b, 0xa0, 0xab, 0x90, 0xf4, 0xff] := by decide +kernel
example : huffmanDecode [0xf1, 0xe3, 0xc2, 0xe5, 0xf2, 0x3a, 0x6b, 0xa0, 0xab, 0x90, 0xf4, 0xff] =
    some (ascii "www.example.com") := by decide +kernel
/-- RFC 7541 Appendix C.4.2: "no-cache". -/
example : huffmanEncode (ascii "no-cache") = [0xa8, 0xeb, 0x10, 0x64, 0x9c, 0xbf] := by decide +kernel
/-- Padding of eight ones (a full octet of EOS prefix) is rejected. -/
example : huffmanDecode [0xa8, 0xeb, 0x10, 0x64, 0x9c, 0xbf, 0xff] = none := by decide +kernel
/-- Padding that is not all ones is rejected: "no-cache" with its last
padding bit cleared. -/
example : huffmanDecode [0xa8, 0xeb, 0x10, 0x64, 0x9c, 0xbe] = none := by decide +kernel

/-- RFC 9204 Appendix B.1: a section on stream 0 with a literal field line
with a static name reference, `:path=/index.html`. -/
example :
    decodeSection floorLimits strictPolicy ⟨0, 0, {}, 0, [], [], []⟩ 0
      [0x00, 0x00, 0x51, 0x0b, 0x2f, 0x69, 0x6e, 0x64, 0x65, 0x78, 0x2e, 0x68, 0x74, 0x6d, 0x6c] =
    .decoded 0 [⟨ascii ":path", ascii "/index.html", false⟩] := by decide +kernel
example :
    encodePrefix 0 0 0 ++ (Rep.literalRef false (.static 1) (ascii "/index.html")).encode false false =
    [0x00, 0x00, 0x51, 0x0b, 0x2f, 0x69, 0x6e, 0x64, 0x65, 0x78, 0x2e, 0x68, 0x74, 0x6d, 0x6c] := by
  decide +kernel

/-- RFC 9204 Appendix B.2, encoder stream: Set Dynamic Table Capacity 220,
then two inserts with static name references. The decoder's maximum is 220. -/
def b2Encoder : Bytes :=
  [0x3f, 0xbd, 0x01,
   0xc0, 0x0f, 0x77, 0x77, 0x77, 0x2e, 0x65, 0x78, 0x61, 0x6d, 0x70, 0x6c, 0x65, 0x2e, 0x63,
   0x6f, 0x6d,
   0xc1, 0x0c, 0x2f, 0x73, 0x61, 0x6d, 0x70, 0x6c, 0x65, 0x2f, 0x70, 0x61, 0x74, 0x68]

def b2Table : DynTable :=
  ⟨220, 2, [⟨ascii ":path", ascii "/sample/path"⟩, ⟨ascii ":authority", ascii "www.example.com"⟩]⟩

example : processEncoderStream floorLimits 220 {} b2Encoder =
    .ok b2Table
      [.setCapacity 220, .insertNameRef (.static 0) (ascii "www.example.com"),
       .insertNameRef (.static 1) (ascii "/sample/path")] [] := by decide +kernel
example : b2Table.size = 106 := by decide +kernel
example : EncoderStreamOctets
    [.setCapacity 220, .insertNameRef (.static 0) (ascii "www.example.com"),
     .insertNameRef (.static 1) (ascii "/sample/path")] b2Encoder := by
  apply EncoderStreamOctets.cons (bytes := [0x3f, 0xbd, 0x01])
  · exact ⟨floorLimits, by decide +kernel⟩
  · apply EncoderStreamOctets.cons
      (bytes := (EncoderInstr.insertNameRef (.static 0) (ascii "www.example.com")).encode false false)
    · exact ⟨floorLimits, by decide +kernel⟩
    · apply EncoderStreamOctets.cons
        (bytes := (EncoderInstr.insertNameRef (.static 1) (ascii "/sample/path")).encode false false)
        (rest := [])
      · exact ⟨floorLimits, by decide +kernel⟩
      · exact EncoderStreamOctets.nil

/-- Appendix B.2, stream 4: Required Insert Count 2, Base 0, two post-Base
indexed lines. -/
example :
    decodeSection floorLimits strictPolicy ⟨220, 0, b2Table, 0, [], [], []⟩ 4 [0x03, 0x81, 0x10, 0x11] =
    .decoded 2 [⟨ascii ":authority", ascii "www.example.com", false⟩,
                ⟨ascii ":path", ascii "/sample/path", false⟩] := by decide +kernel
/-- With an empty table the same section blocks, and with
SETTINGS_QPACK_BLOCKED_STREAMS = 0 that is a connection error. -/
example :
    decodeSection floorLimits strictPolicy ⟨220, 1, {}, 0, [], [], []⟩ 4 [0x03, 0x81, 0x10, 0x11] =
    .blocked ⟨4, 2, 0, [0x10, 0x11]⟩ := by decide +kernel
example :
    decodeSection floorLimits strictPolicy ⟨220, 0, {}, 0, [], [], []⟩ 4 [0x03, 0x81, 0x10, 0x11] =
    .error dfConnection := by decide +kernel

/-- Appendix B.2, decoder stream: Section Acknowledgment for stream 4, which
raises the Known Received Count to 2. -/
example : parseDecoderInstr floorLimits [0x84] = .ok (.sectionAck 4, []) := by decide +kernel
example :
    applyDecoderInstr ⟨220, 0, b2Table, 0, [⟨4, 2, [0, 1], false⟩]⟩ (.sectionAck 4) =
    some ⟨220, 0, b2Table, 2, []⟩ := by decide +kernel
/-- A second acknowledgment for stream 4 is a decoder stream error. -/
example :
    processDecoderStream floorLimits ⟨220, 0, b2Table, 0, [⟨4, 2, [0, 1], false⟩]⟩ [0x84, 0x84] =
    .error decoderStreamError := by decide +kernel
/-- A Stream Cancellation for stream 4 followed by a Section Acknowledgment
for it is not an error: the cancelled section was never acknowledged. -/
example :
    processDecoderStream floorLimits ⟨220, 0, b2Table, 0, [⟨4, 2, [0, 1], false⟩]⟩ [0x44, 0x84] =
    .ok ⟨220, 0, b2Table, 2, []⟩ [.streamCancel 4, .sectionAck 4] [] := by decide +kernel
/-- After the cancellation the section's references no longer hold its
entries. -/
example :
    ({ maxTableCapacity := 220, blockedStreams := 0, table := b2Table, knownReceived := 2,
       outstanding := [⟨4, 2, [0, 1], true⟩] } : EncoderState).evictable 0 := by
  simp [EncoderState.evictable]

/-- Section 2.2.1: while stream 4 holds a blocked section, a later section on
stream 4 is blocked too, even with Required Insert Count 0 (`:method GET`,
static 17). The same section on stream 8 decodes at once. -/
example :
    decodeSection floorLimits strictPolicy ⟨220, 1, {}, 0, [⟨4, 2, 0, [0x10, 0x11]⟩], [], []⟩ 4
      [0x00, 0x00, 0xd1] = .blocked ⟨4, 0, 0, [0xd1]⟩ := by decide +kernel
example :
    decodeSection floorLimits strictPolicy ⟨220, 2, {}, 0, [⟨4, 2, 0, [0x10, 0x11]⟩], [], []⟩ 8
      [0x00, 0x00, 0xd1] = .decoded 0 [⟨ascii ":method", ascii "GET", false⟩] := by decide +kernel
/-- Once both inserts arrive, stream 4 resumes with its earliest held
section. -/
example :
    resumeSection floorLimits strictPolicy
      ⟨220, 1, b2Table, 0, [⟨4, 2, 0, [0x10, 0x11]⟩, ⟨4, 0, 0, [0xd1]⟩], [], []⟩ 4 =
    some (.decoded 2 [⟨ascii ":authority", ascii "www.example.com", false⟩,
                      ⟨ascii ":path", ascii "/sample/path", false⟩]) := by decide +kernel
example :
    resumeSection floorLimits strictPolicy ⟨220, 1, {}, 0, [⟨4, 2, 0, [0x10, 0x11]⟩], [], []⟩ 4 =
    none := by decide +kernel

/-- Section 2.1.2 with SETTINGS_QPACK_BLOCKED_STREAMS = 1: stream 4 holds a
section with Required Insert Count 2 and both inserts have arrived, so stream
4 is unblocked though not yet resumed. A section on stream 8 that needs a
third insert blocks stream 8 alone: one blocked stream, which is allowed. -/
example :
    decodeSection floorLimits strictPolicy ⟨220, 1, b2Table, 0, [⟨4, 2, 0, [0x10, 0x11]⟩], [], []⟩ 8
      [0x04, 0x00, 0x80] = .blocked ⟨8, 3, 3, [0x80]⟩ := by decide +kernel
/-- With stream 4 still blocked (empty table), the same section on stream 8
would be a second blocked stream: a connection error. -/
example :
    decodeSection floorLimits strictPolicy ⟨220, 1, {}, 0, [⟨4, 2, 0, [0x10, 0x11]⟩], [], []⟩ 8
      [0x04, 0x00, 0x80] = .error dfConnection := by decide +kernel

/-- Sections 2.2.2.2, 4.4.2: a decoder may cancel only a stream it reset or
abandoned, and with a non-zero maximum capacity it must. -/
example : ¬ DecoderMaySend ({ maxTableCapacity := 220, blockedStreams := 1 } : DecoderState)
    (.streamCancel 4) := by
  simp [DecoderMaySend]
example : (({ maxTableCapacity := 220, blockedStreams := 1 } : DecoderState).onAbandon 4).owes
    (.streamCancel 4) := by
  simp [DecoderState.owes, DecoderState.onAbandon]
/-- Section 2.2.2.1: a decoded section with a non-zero Required Insert Count
is owed an acknowledgment. -/
example : (({ maxTableCapacity := 220, blockedStreams := 0, table := b2Table } : DecoderState).afterSection 4
    (.decoded 2 [])).owes (.sectionAck 4) := by
  simp [DecoderState.owes, DecoderState.afterSection]

/-- Sections 4.5.4, 7.1.3: a never-indexed field line may not be inserted. -/
example :
    ¬ EncoderMayInsertField
      ({ maxTableCapacity := 220, blockedStreams := 0, table := b2Table } : EncoderState)
      ⟨ascii "custom-key", ascii "custom-value", true⟩
      (.insertLiteral (ascii "custom-key") (ascii "custom-value")) := by
  intro h
  exact Bool.noConfusion h.1
/-- Section 2.1: the same name and value, also given as a separate field line
without the N bit, may be inserted. -/
example :
    EncoderMayInsertField
      ({ maxTableCapacity := 220, blockedStreams := 0, table := b2Table } : EncoderState)
      ⟨ascii "custom-key", ascii "custom-value", false⟩
      (.insertLiteral (ascii "custom-key") (ascii "custom-value")) := by
  refine ⟨rfl, rfl, by decide, ⟨ascii "custom-key", ascii "custom-value"⟩, rfl, by decide, ?_⟩
  intro a ha
  have : b2Table.evictedFor
      (b2Table.capacity - Entry.size ⟨ascii "custom-key", ascii "custom-value"⟩) = [] := by
    decide +kernel
  simp [this] at ha

/-- Appendix B.3: Insert with Literal Name `custom-key=custom-value`, then an
Insert Count Increment of 1. -/
def b3Table : DynTable :=
  ⟨220, 3, [⟨ascii "custom-key", ascii "custom-value"⟩, ⟨ascii ":path", ascii "/sample/path"⟩,
    ⟨ascii ":authority", ascii "www.example.com"⟩]⟩

example : processEncoderStream floorLimits 220 b2Table
    [0x4a, 0x63, 0x75, 0x73, 0x74, 0x6f, 0x6d, 0x2d, 0x6b, 0x65, 0x79, 0x0c, 0x63, 0x75, 0x73,
     0x74, 0x6f, 0x6d, 0x2d, 0x76, 0x61, 0x6c, 0x75, 0x65] =
    .ok b3Table [.insertLiteral (ascii "custom-key") (ascii "custom-value")] [] := by decide +kernel
example : b3Table.size = 160 := by decide +kernel
example : parseDecoderInstr floorLimits [0x01] = .ok (.insertCountIncrement 1, []) := by decide +kernel
/-- An increment past the encoder's insert count is a decoder stream error. -/
example : processDecoderStream floorLimits ⟨220, 0, b3Table, 2, []⟩ [0x02] =
    .error decoderStreamError := by decide +kernel
/-- An increment of zero is a decoder stream error. -/
example : processDecoderStream floorLimits ⟨220, 0, b3Table, 2, []⟩ [0x00] =
    .error decoderStreamError := by decide +kernel

/-- Appendix B.4: Duplicate relative index 2 (absolute 0), then on stream 8 a
section with RIC 4, Base 4, referencing absolute 3, static 1 and absolute 2. -/
def b4Table : DynTable :=
  ⟨220, 4, [⟨ascii ":authority", ascii "www.example.com"⟩, ⟨ascii "custom-key", ascii "custom-value"⟩,
    ⟨ascii ":path", ascii "/sample/path"⟩, ⟨ascii ":authority", ascii "www.example.com"⟩]⟩

example : processEncoderStream floorLimits 220 b3Table [0x02] = .ok b4Table [.duplicate 2] [] := by
  decide +kernel
example : b4Table.size = 217 := by decide +kernel
example :
    decodeSection floorLimits strictPolicy ⟨220, 0, b4Table, 3, [], [], []⟩ 8 [0x05, 0x00, 0x80, 0xc1, 0x81] =
    .decoded 4 [⟨ascii ":authority", ascii "www.example.com", false⟩, ⟨ascii ":path", ascii "/", false⟩,
                ⟨ascii "custom-key", ascii "custom-value", false⟩] := by decide +kernel
example : parseDecoderInstr floorLimits [0x48] = .ok (.streamCancel 8, []) := by decide +kernel

/-- Appendix B.5: Insert with Name Reference, dynamic relative index 1
(absolute 2), value `custom-value2`; it evicts absolute 0. -/
def b5Table : DynTable :=
  ⟨220, 5, [⟨ascii "custom-key", ascii "custom-value2"⟩, ⟨ascii ":authority", ascii "www.example.com"⟩,
    ⟨ascii "custom-key", ascii "custom-value"⟩, ⟨ascii ":path", ascii "/sample/path"⟩]⟩

example : processEncoderStream floorLimits 220 b4Table
    [0x81, 0x0d, 0x63, 0x75, 0x73, 0x74, 0x6f, 0x6d, 0x2d, 0x76, 0x61, 0x6c, 0x75, 0x65, 0x32] =
    .ok b5Table [.insertNameRef (.dynamic 1) (ascii "custom-value2")] [] := by decide +kernel
example : b5Table.size = 215 := by decide +kernel
example : b4Table.evictedFor (220 - Entry.size ⟨ascii "custom-key", ascii "custom-value2"⟩) = [0] := by
  decide +kernel

/-- Section 4.5.1.1's example: a 100-byte table encodes the Required Insert
Count modulo 6; after 10 inserts, an encoded value of 4 means 9. -/
example : decodeRequiredInsertCount 100 10 4 = some 9 := by decide +kernel
example : encodeRequiredInsertCount 100 9 = 4 := by decide +kernel
/-- Section 4.5.1.2's example: RIC 9, Sign 1, Delta Base 2 gives Base 6. -/
example : decodeBase 9 true 2 = some 6 := by decide +kernel
/-- Sign 1 with RIC ≤ Delta Base is invalid. -/
example : decodeBase 2 true 2 = none := by decide +kernel
/-- An encoded RIC above 2 * MaxEntries is an error; so is any non-zero one
when MaxEntries is zero. -/
example : decodeRequiredInsertCount 100 10 7 = none := by decide +kernel
example : decodeRequiredInsertCount 0 0 1 = none := by decide +kernel
/-- An invalid static index in a field section is a connection error. -/
example : decodeSection floorLimits strictPolicy ⟨0, 0, {}, 0, [], [], []⟩ 0 [0x00, 0x00, 0xff, 0x24] =
    .error dfConnection := by decide +kernel
/-- On the encoder stream, a capacity above the maximum is an encoder stream
error. -/
example : processEncoderStream floorLimits 100 {} [0x3f, 0xbd, 0x01] = .error encoderStreamError := by
  decide +kernel
/-- A partial instruction waits. -/
example : processEncoderStream floorLimits 220 {} [0x3f, 0xbd] = .ok {} [] [0x3f, 0xbd] := by decide +kernel
/-- Ten continuation octets exceed the nine-octet floor limit. -/
example : readInt floorLimits .capacity 5 0x3f [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00] =
    .error .overLimit := by decide +kernel

/-- Sections 4.1.1, 4.3 and 4.4; RFC 7541 Section 5.1: extra zero groups
are valid encodings, subject to the receiving implementation's limits. -/
example : EncoderInstrOctets (.setCapacity 31) [0x3f, 0x80, 0x00] :=
  ⟨floorLimits, by decide +kernel⟩
example : DecoderInstrOctets (.insertCountIncrement 63) [0x3f, 0x80, 0x00] :=
  ⟨floorLimits, by decide +kernel⟩
example : RepOctets (.indexed (.static 63)) [0xff, 0x80, 0x00] :=
  ⟨floorLimits, by decide +kernel⟩
example : RepOctets (.literalRef false (.static 15) []) [0x5f, 0x80, 0x00, 0x00] :=
  ⟨floorLimits, by decide +kernel⟩

/-- Section 4.5.1.2: an empty section may use Base 127, including a
nonminimal encoding of Delta Base. No representation or reference is hidden. -/
example : EncoderMaySendSection (EncoderState.initial 0 0) 0 [] [0, 0x7f, 0x80, 0] := by
  refine ⟨[], 127, [], [], [0, 0x7f, 0x80, 0], rfl, rfl, ?_, ?_, rfl, ?_, ?_, rfl⟩
  · simp
  · simp
  · simp [EncoderState.blockingOk, EncoderState.initial, requiredInsertCount]
  · exact ⟨floorLimits, 0, [0x7f, 0x80, 0], 0, [0x7f, 0x80, 0], 0x7f,
      [0x80, 0], 127, by decide +kernel⟩

/-- Sections 2.1.1 and 4.5: the dynamic references used on the wire become
outstanding even when their insertions were previously acknowledged. -/
example : EncoderStep floorLimits ⟨220, 0, b2Table, 2, []⟩
    (.section 4 [⟨ascii ":authority", ascii "www.example.com", false⟩,
                 ⟨ascii ":path", ascii "/sample/path", false⟩] [0x03, 0x81, 0x10, 0x11])
    ⟨220, 0, b2Table, 2, [⟨4, 2, [0, 1], false⟩]⟩ := by
  apply EncoderStep.section (refs := [0, 1])
  refine ⟨0, [.indexed (.postBase 0), .indexed (.postBase 1)],
    [[0x10], [0x11]], [0x03, 0x81], rfl, rfl, ?_, ?_, rfl, ?_, ?_, rfl⟩
  · simp [RepFor, lookupFieldRef, DynTable.getAbs, b2Table]
  · intro p hp
    have h : p = (.indexed (.postBase 0), [0x10]) ∨
        p = (.indexed (.postBase 1), [0x11]) := by simpa using hp
    rcases h with rfl | rfl <;> exact ⟨floorLimits, by decide +kernel⟩
  · simp [EncoderState.blockingOk, requiredInsertCount]
  · exact ⟨floorLimits, 3, [0x81], 3, [0x81], 0x81, [], 1, by decide +kernel⟩
example : ¬ (EncoderState.afterSection ⟨220, 0, b2Table, 2, []⟩ 4 [0, 1]).evictable 0 := by
  simp [EncoderState.afterSection, requiredInsertCount, EncoderState.evictable]

/-- Sections 4.5.4 and 7.1.3: no encoder history can waive the N bit on the
actual occurrence being inserted, even if equal unprotected lines exist. -/
example (st : EncoderState) (name value : Bytes) (i : EncoderInstr) :
    ¬ EncoderMayInsertField st ⟨name, value, true⟩ i := by
  intro h
  exact Bool.noConfusion h.1

/-- Section 3.2.3: nonzero remembered capacity must be sent unchanged;
omission is an error, while a previously zero value may increase. -/
example : ¬ zeroRttSettingOk 220 none := by simp [zeroRttSettingOk]
example : ¬ zeroRttSettingOk 220 (some 221) := by simp [zeroRttSettingOk]
example : EncoderTrace floorLimits none 0 [.settings (some 220) 1]
    (EncoderState.initial 220 1) := by
  refine ⟨by decide, EncoderRun.cons (EncoderStep.settings ?_) EncoderRun.nil⟩
  exact Or.inl rfl

/-- Section 7.4 distinguishes a request stream from a push stream. -/
example : decodeSection floorLimits strictPolicy (DecoderState.initial 0 0) 0
    [0, 0, 0x50, 0x7f, 0x89, 0x26] = .error ⟨.decompressionFailed, .stream⟩ := by decide +kernel
example : decodeSection floorLimits strictPolicy (DecoderState.initial 0 0) 3
    [0, 0, 0x50, 0x7f, 0x89, 0x26] = .error dfEither := by decide +kernel

/-- Sections 3.1 and 7.4: this section has both an invalid static name
index and an over-limit value. Either fault may be detected first; the
connection scope for the static-index fault is preserved. -/
example : sectionFaults floorLimits (DecoderState.initial 0 0) 0
    [0, 0, 0x5f, 0x54, 0x7f, 0x89, 0x26] =
    [dfConnection, ⟨.decompressionFailed, .stream⟩] := by decide +kernel
example : SectionOutcomeAllowed floorLimits strictPolicy (DecoderState.initial 0 0) 0
    [0, 0, 0x5f, 0x54, 0x7f, 0x89, 0x26] (.error dfConnection) := by
  exact Or.inr ⟨dfConnection, by decide +kernel, by simp [QpackError.allows, dfConnection]⟩
example : SectionOutcomeAllowed floorLimits strictPolicy (DecoderState.initial 0 0) 0
    [0, 0, 0x5f, 0x54, 0x7f, 0x89, 0x26] (.error ⟨.decompressionFailed, .stream⟩) := by
  exact Or.inr ⟨⟨.decompressionFailed, .stream⟩, by decide +kernel, by simp [QpackError.allows]⟩
/-- RFC 9114 Section 8 permits escalation, not downgrading a required
connection error or reporting the abstract scope `either`. -/
example : QpackError.allows ⟨.decompressionFailed, .stream⟩ dfConnection := by
  simp [QpackError.allows, dfConnection]
example : ¬ dfConnection.allows ⟨.decompressionFailed, .stream⟩ := by
  simp [QpackError.allows, dfConnection]
example : ¬ dfEither.allows dfEither := by simp [QpackError.allows, dfEither]

/-- Sections 2.2.1, 3.1 and 7.4: competing faults remain independently
reportable when a held section is resumed, using its saved prefix values. -/
example : ResumeOutcomeAllowed floorLimits strictPolicy
    ⟨220, 1, b2Table, 0, [⟨4, 2, 0, [0x5f, 0x54, 0x7f, 0x89, 0x26]⟩], [], []⟩ 4
    (some (.error dfConnection)) := by
  refine ⟨.error dfConnection, rfl, Or.inr ?_⟩
  exact ⟨dfConnection, by decide +kernel, by simp [QpackError.allows, dfConnection]⟩

/-! The literal exchange in Appendix B.1 is also checked as a complete
decoder history. The bad history claims that the same bytes decoded no fields. -/

namespace Examples

def literalBytes : Bytes :=
  [0x00, 0x00, 0x51, 0x0b, 0x2f, 0x69, 0x6e, 0x64, 0x65, 0x78, 0x2e, 0x68, 0x74, 0x6d, 0x6c]

def literalResult : SectionOutcome :=
  .decoded 0 [⟨ascii ":path", ascii "/index.html", false⟩]

def literalRun : List DecoderEvent := [.section 0 literalBytes literalResult]

def emptyLiteralRun : List DecoderEvent := [.section 0 literalBytes (.decoded 0 [])]

example : DecoderTraceComplete floorLimits strictPolicy 0 0 literalRun
    (DecoderState.initial 0 0) := by
  refine ⟨DecoderRun.cons (DecoderStep.section (by decide) ?_) DecoderRun.nil,
    rfl, ?_⟩
  · intro e h
    cases h
  · simp [DecoderState.settled, DecoderState.initial]

example : ¬ DecoderTrace floorLimits strictPolicy 0 0 emptyLiteralRun
    (DecoderState.initial 0 0) := by
  intro h
  cases h with
  | cons step tail =>
    cases step with
    | «section» decoded _ =>
      have mismatch : decodeSection floorLimits strictPolicy (DecoderState.initial 0 0)
          0 literalBytes ≠ .decoded 0 [] := by decide
      exact mismatch decoded

end Examples


end Qpack

