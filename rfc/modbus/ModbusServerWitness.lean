import ModbusReplyRoundTrip
import ModbusRaises

set_option autoImplicit false

/-!
# A server that meets the server rules

`serve` is a concrete Modbus server, written from [APP] and [TCP] alone: for
a server state and a request PDU it gives the next state and the outcome. It
executes every public function code of [APP] 6 against the data model: it
reads coils, inputs, registers, file records, FIFO queues and device
identification objects, writes coils, registers and file records, runs the
Diagnostics sub-functions, enters and leaves Listen Only Mode, and keeps the
Diagnostics counters and the Comm Event Log. It answers exception 01, 02 or
03 where the [APP] state diagrams check a field, and 06 when no transaction
is free ([TCP] 4.4.2.2).

`serve_step` proves that every step of `serve` from a well-formed server is
a step `ServerStep` allows, for every PDU. So the server rules are
satisfiable by a server that does the work, and the server is never stuck:
from every well-formed state, every PDU has an allowed step.
-/

namespace Modbus.Witness

open Modbus Modbus.RoundTrip

/-! ## Decidability of the checks -/

instance (c : Capabilities) (req : Request) : Decidable (SubUnsupported c req) := by
  cases req <;> unfold SubUnsupported <;> infer_instance

instance (m : DataModel) (refType : Byte) (file recNo len : Nat) :
    Decidable (FileSubOk m refType file recNo len) := by
  unfold FileSubOk; infer_instance

instance {α : Type} (t : Nat → Option α) (start qty : Nat) : Decidable (RangeExists t start qty) := by
  unfold RangeExists; infer_instance

instance (m : DataModel) (req : Request) : Decidable (AddressOk m req) := by
  cases req <;> unfold AddressOk <;> try infer_instance
  case readDeviceIdentification code o => cases code <;> infer_instance

instance (m : DataModel) (req : Request) : Decidable (ValueOk m req) := by
  cases req <;> unfold ValueOk <;> try infer_instance
  case readDeviceIdentification code o => cases code <;> infer_instance

/-! ## Writing the data -/

/-- The table `t` with `vals` written from `start`. -/
def setAt {α : Type} (t : Nat → Option α) (start : Nat) (vals : List α) : Nat → Option α :=
  fun a => if start ≤ a ∧ a < start + vals.length then vals[a - start]? else t a

/-- The file records after Write File Record: a record a sub-request covers
holds the value of the first such sub-request ([APP] 6.15). -/
def fileWrite (subs : List FileWriteSub) (t : Nat → Nat → Option Nat) : Nat → Nat → Option Nat :=
  fun f r =>
    match subs.find? (fun sb => sb.fileNumber == f && decide (sb.recordNumber ≤ r) &&
        decide (r < sb.recordNumber + sb.data.length)) with
    | some sb => sb.data[r - sb.recordNumber]?
    | none => t f r

/-- The Mask Write Register result ([APP] 6.16). -/
def maskResult (cur andMask orMask : Nat) : Nat := (cur &&& andMask) ||| (orMask &&& (0xFFFF - andMask))

/-- The data after a request whose checks passed ([APP] 6). -/
def execData (m : DataModel) : Request → DataModel
  | .writeSingleCoil a on => { m with coils := setAt m.coils a [on] }
  | .writeSingleRegister a v => { m with holdingRegisters := setAt m.holdingRegisters a [v] }
  | .writeMultipleCoils a vs => { m with coils := setAt m.coils a vs }
  | .writeMultipleRegisters a vs => { m with holdingRegisters := setAt m.holdingRegisters a vs }
  | .writeFileRecord subs => { m with fileRecords := fileWrite subs m.fileRecords }
  | .maskWriteRegister a n o =>
      match m.holdingRegisters a with
      | some cur => { m with holdingRegisters := setAt m.holdingRegisters a [maskResult cur n o] }
      | none => m
  | .readWriteMultipleRegisters _ _ ws vs =>
      { m with holdingRegisters := setAt m.holdingRegisters ws vs }
  | _ => m

/-! ## Read Device Identification ([APP] 6.21) -/

/-- How many objects of `objs`, taken in order, fit a response whose fixed
fields and objects so far take `used` bytes. -/
def fitCount : Nat → List (Nat × Bytes) → Nat
  | _, [] => 0
  | used, o :: os => if used + 2 + o.2.length ≤ maxPduLength then fitCount (used + 2 + o.2.length) os + 1 else 0

/-- The objects a stream response carries: all of them when they fit,
otherwise the longest prefix that fits. -/
def streamCount (objs : List (Nat × Bytes)) : Nat := fitCount 7 objs

/-- The Read Device Identification response the server sends. -/
def devIdReply (m : DataModel) (code : ReadDevIdCode) (obj : Nat) : DevIdResponse :=
  match code with
  | .specific =>
      { code := .specific, conformity := m.conformity.toNat, moreFollows := false,
        nextObjectId := 0, objects := [(obj, (m.deviceObjects obj).getD [])] }
  | _ =>
      let eff := min code.level m.conformity.level
      let known := decide (objCategory obj ≤ eff) && (m.deviceObjects obj).isSome
      let start := if known then obj else 0
      let all := streamObjects m eff start
      let k := streamCount all
      { code := code, conformity := m.conformity.toNat,
        moreFollows := decide (k < all.length),
        nextObjectId := if k < all.length then ((all[k]?).map Prod.fst).getD 0 else 0,
        objects := all.take k }

/-! ## Replies -/

/-- The Diagnostics normal reply ([APP] 6.8.1). Force Listen Only Mode has
none and is not answered. -/
def diagReply (s : Server) : DiagRequest → DiagResponse
  | .returnQueryData x => .returnQueryData x
  | .restartCommunications cl => .restartCommunications cl
  | .returnDiagnosticRegister => .diagnosticRegister s.comm.diagnosticRegister
  | .changeAsciiInputDelimiter c => .changeAsciiInputDelimiter c
  | .forceListenOnly => .clearCountersAndDiagnosticRegister
  | .clearCountersAndDiagnosticRegister => .clearCountersAndDiagnosticRegister
  | .counter c => .counter c (s.comm.counters c)
  | .clearOverrunCounterAndFlag => .clearOverrunCounterAndFlag

/-- The normal reply to a request whose checks passed; `m'` is the data
after it ([APP] 6). User-defined and CANopen requests, whose content the
sources leave open, are answered with no data. -/
def execReply (s : Server) (m' : DataModel) : Request → NormalResponse
  | .readCoils a q => .readCoils ((readRange s.data.coils a q).getD [])
  | .readDiscreteInputs a q => .readDiscreteInputs ((readRange s.data.discreteInputs a q).getD [])
  | .readHoldingRegisters a q =>
      .readHoldingRegisters ((readRange s.data.holdingRegisters a q).getD [])
  | .readInputRegisters a q => .readInputRegisters ((readRange s.data.inputRegisters a q).getD [])
  | .writeSingleCoil a on => .writeSingleCoil a on
  | .writeSingleRegister a v => .writeSingleRegister a v
  | .readExceptionStatus => .readExceptionStatus s.data.exceptionStatus
  | .diagnostics d => .diagnostics (diagReply s d)
  | .getCommEventCounter => .getCommEventCounter s.comm.busy s.comm.eventCounter
  | .getCommEventLog =>
      .getCommEventLog s.comm.busy s.comm.eventCounter (s.comm.counters .busMessage)
        (pushEvent (receiveEvent s) s.comm.eventLog)
  | .writeMultipleCoils a vs => .writeMultipleCoils a vs.length
  | .writeMultipleRegisters a vs => .writeMultipleRegisters a vs.length
  | .reportServerId => .reportServerId s.data.serverIdData
  | .readFileRecord subs =>
      .readFileRecord ((subs.mapM fun sb =>
        readRange (s.data.fileRecords sb.fileNumber) sb.recordNumber sb.recordLength).getD [])
  | .writeFileRecord subs => .writeFileRecord subs
  | .maskWriteRegister a n o => .maskWriteRegister a n o
  | .readWriteMultipleRegisters rs rq _ _ =>
      .readWriteMultipleRegisters ((readRange m'.holdingRegisters rs rq).getD [])
  | .readFifoQueue p => .readFifoQueue ((s.data.fifoQueues p).getD [])
  | .canopenGeneralReference _ => .canopenGeneralReference []
  | .readDeviceIdentification code o => .readDeviceIdentification (devIdReply s.data code o)
  | .other fc _ => .other fc []

/-! ## Counters and the event log -/

/-- What a message did to the counters and the log beyond counting it. -/
inductive Mark where
  | plain
  | restart (clearLog : Bool)
  | clearAll
  | clearOverrun
  | entered
  deriving DecidableEq

def bump16 (n d : Nat) : Nat := (n + d) % 65536

/-- What one message adds to each counter ([APP] 6.8.1). -/
def delta (out : Outcome) (k : Mark) : DiagCounter → Nat
  | .busMessage => 1
  | .busExceptionError => if out.isException then 1 else 0
  | .serverMessage =>
      if out.isSilent then (match k with | .entered | .restart _ => 1 | _ => 0) else 1
  | .serverNoResponse => if out.isSilent then 1 else 0
  | .serverBusy => if out.exceptionIn [.serverDeviceBusy] then 1 else 0
  | _ => 0

/-- The counters a message clears ([APP] 6.8.1 sub-functions 01, 0A, 14). -/
def Mark.clears : Mark → DiagCounter → Bool
  | .restart _, _ => true
  | .clearAll, _ => true
  | .clearOverrun, c => c == .busCharacterOverrun
  | _, _ => false

/-- The Send Event of [APP] 6.10 for an outcome. -/
def sendEvent (s : Server) (out : Outcome) : CommEvent :=
  .send (out.exceptionIn [.illegalFunction, .illegalDataAddress, .illegalDataValue])
    (out.exceptionIn [.serverDeviceFailure]) (out.exceptionIn [.acknowledge, .serverDeviceBusy])
    false false s.comm.listenOnly

/-- The event log after a message ([APP] 6.10). -/
def logAfter (s : Server) (out : Outcome) : Mark → List CommEvent
  | .restart true => []
  | .entered =>
      pushEvent (sendEvent s out) (pushEvent .enteredListenOnly (pushEvent (receiveEvent s) s.comm.eventLog))
  | _ => pushEvent (sendEvent s out) (pushEvent (receiveEvent s) s.comm.eventLog)

/-- The server after a message: its data, the mode, busy status, event
counter, register, delimiter and flag from `core`, and the counters and log
the message leaves. -/
def finish (s : Server) (data : DataModel) (core : CommState) (out : Outcome) (k : Mark) : Server :=
  { s with
    data := data
    comm := { core with
      counters := fun c => if k.clears c then 0 else bump16 (s.comm.counters c) (delta out k c)
      eventLog := logAfter s out k } }

/-! ## The server -/

/-- The event counter after a successful message ([APP] 6.9). -/
def eventCountAfter (s : Server) (req : Request) : Nat :=
  match req with
  | .getCommEventCounter | .getCommEventLog => s.comm.eventCounter
  | _ => if s.caps.isPoll req then s.comm.eventCounter else bump16 s.comm.eventCounter 1

/-- An outcome with no action ([APP] 7, [TCP] 4.4.2.2). -/
def refuse (s : Server) (out : Outcome) : Server × Outcome :=
  (finish s s.data s.comm out .plain, out)

/-- The exception for a request PDU the decoder refuses. -/
def errorException (fc : Nat) (c : Capabilities) : RequestError → ExceptionCode
  | .addressOutOfRange => .illegalDataAddress
  | .unassignedFunctionCode => .illegalFunction
  | .reservedFunctionCode => .illegalFunction
  | .invalidFunctionCode _ => .illegalFunction
  | .reservedSubfunction => .illegalFunction
  | .reservedMeiType => .illegalFunction
  | .illegalDiagnosticData sub => if c.supportsDiag sub then .illegalDataValue else .illegalFunction
  | .illegalReadDevIdCode => if c.supportsMei 0x0E then .illegalDataValue else .illegalFunction
  | .devIdLengthMismatch => if c.supportsMei 0x0E then .illegalDataValue else .illegalFunction
  | .lengthMismatch =>
      if ExceptionCode.illegalDataValue ∈ functionExceptions fc then .illegalDataValue
      else .illegalFunction
  | _ => .illegalDataValue

/-- Execution of a request whose checks passed ([APP] figure 9 "Execute MB
function"). -/
def execute (s : Server) (req : Request) : Server × Outcome :=
  match req with
  | .diagnostics .forceListenOnly =>
      (finish s s.data { s.comm with listenOnly := true, eventCounter := eventCountAfter s req }
        .silent .entered, .silent)
  | .diagnostics (.restartCommunications cl) =>
      let out := Outcome.normal (.diagnostics (.restartCommunications cl))
      (finish s s.data { s.comm with listenOnly := false, eventCounter := 0 } out (.restart cl), out)
  | .diagnostics .clearCountersAndDiagnosticRegister =>
      let out := Outcome.normal (.diagnostics .clearCountersAndDiagnosticRegister)
      (finish s s.data
        { s.comm with diagnosticRegister := 0, eventCounter := 0,
                      overrunFlag := if s.caps.overrunFlagBit.isSome then false else s.comm.overrunFlag }
        out .clearAll, out)
  | .diagnostics .clearOverrunCounterAndFlag =>
      let out := Outcome.normal (.diagnostics .clearOverrunCounterAndFlag)
      (finish s s.data
        { s.comm with diagnosticRegister := overrunClearedRegister s.caps s.comm.diagnosticRegister,
                      overrunFlag := false, eventCounter := eventCountAfter s req }
        out .clearOverrun, out)
  | .diagnostics (.changeAsciiInputDelimiter c) =>
      let out := Outcome.normal (.diagnostics (.changeAsciiInputDelimiter c))
      (finish s s.data { s.comm with asciiDelimiter := c, eventCounter := eventCountAfter s req }
        out .plain, out)
  | _ =>
      let m' := execData s.data req
      let out := Outcome.normal (execReply s m' req)
      (finish s m' { s.comm with eventCounter := eventCountAfter s req } out .plain, out)

/-- A decoded request: sub-function support (01), address (02), value
(03), then execution ([APP] figures 9, 11-30). -/
def request (s : Server) (req : Request) : Server × Outcome :=
  if SubUnsupported s.caps req then refuse s (.exception .illegalFunction)
  else if ¬ AddressOk s.data req then refuse s (.exception .illegalDataAddress)
  else if ¬ ValueOk s.data req then refuse s (.exception .illegalDataValue)
  else execute s req

/-- A request PDU outside Listen Only Mode ([APP] figure 9, [TCP] 4.4.2.2). -/
def regular (s : Server) (pdu : Bytes) : Server × Outcome :=
  match pdu with
  | [] => refuse s .silent
  | fcb :: _ =>
    if pdu.length > maxPduLength then refuse s .silent
    else if fcb.val = 0 then refuse s (.exception .illegalFunction)
    else if 0x80 ≤ fcb.val then refuse s (.exception .illegalFunction)
    else if s.caps.supportsFunction fcb.val = false ∨ s.wrongStateFor fcb.val = true then
      refuse s (.exception .illegalFunction)
    else
      match decodeRequest pdu with
      | .error e =>
          if e.unanswered then refuse s .silent
          else refuse s (.exception (errorException fcb.val s.caps e))
      | .ok req => request s req

/-- The server, for one request PDU ([APP] 6.8.1 Listen Only Mode, [TCP]
4.4.2.2 transactions). -/
def serve (s : Server) (pdu : Bytes) : Server × Outcome :=
  if s.comm.listenOnly = true then
    match decodeRequest pdu with
    | .ok (.diagnostics (.restartCommunications cl)) =>
        if s.caps.supportsFunction 8 = true ∧ s.caps.supportsDiag .restartCommunications = true then
          (finish s s.data { s.comm with listenOnly := false, eventCounter := 0 } .silent (.restart cl),
            .silent)
        else refuse s .silent
    | _ => refuse s .silent
  else if pdu ≠ [] ∧ pdu.length ≤ maxPduLength ∧ NoTransactionFree s then
    refuse s (.exception .serverDeviceBusy)
  else regular s pdu

/-! ## The counters and the log meet `CounterStep` and `LogStep` -/

/-- The mark names what the message did, in the terms of `Restarted`,
`Entered` and `CounterCleared`. -/
structure MarkOk (s : Server) (pdu : Bytes) (out : Outcome) (s' : Server) (k : Mark) : Prop where
  restarted : ∀ cl, Restarted s pdu out s' cl ↔ k = .restart cl
  entered : (∀ cl, k ≠ .restart cl) → (Entered s s' ↔ k = .entered)
  cleared : ∀ c, CounterCleared s pdu out s' c ↔ k.clears c = true

theorem finish_counters (s : Server) (data : DataModel) (core : CommState) (out : Outcome) (k : Mark)
    (c : DiagCounter) :
    (finish s data core out k).comm.counters c =
      if k.clears c then 0 else bump16 (s.comm.counters c) (delta out k c) := rfl

theorem counterStep_of {s : Server} {pdu : Bytes} {out : Outcome} {data : DataModel}
    {core : CommState} {k : Mark} (h : MarkOk s pdu out (finish s data core out k) k) :
    CounterStep s pdu out (finish s data core out k) := by
  intro c
  refine ⟨delta out k c, ?_, ?_⟩
  · cases c <;> simp only [CountDelta, delta]
    -- serverMessage
    split
    · refine ⟨?_, ?_⟩
      · rintro (he | ⟨cl, hr⟩)
        · by_cases hk : ∃ cl, k = .restart cl
          · obtain ⟨cl, rfl⟩ := hk; rfl
          · have := (h.entered (fun cl e => hk ⟨cl, e⟩)).1 he
            subst this; rfl
        · rw [(h.restarted cl).1 hr]
      · cases k <;> simp
    · rfl
  · by_cases hc : k.clears c = true
    · exact Or.inl ⟨(h.cleared c).2 hc, Or.inl (by simp [finish_counters, hc])⟩
    · refine Or.inr ⟨fun hcl => hc ((h.cleared c).1 hcl), ?_⟩
      simp [finish_counters, hc, Bump16, bump16]

theorem logStep_of {s : Server} {pdu : Bytes} {out : Outcome} {data : DataModel}
    {core : CommState} {k : Mark} (h : MarkOk s pdu out (finish s data core out k) k) :
    LogStep s pdu out (finish s data core out k) := by
  refine ⟨sendEvent s out, ⟨false, s.comm.listenOnly, Or.inl rfl, rfl⟩, ?_⟩
  have nr : (¬ ∃ cl, Restarted s pdu out (finish s data core out k) cl) ↔
      ∀ cl, k ≠ .restart cl := by
    constructor
    · intro hn cl e; exact hn ⟨cl, (h.restarted cl).2 e⟩
    · rintro hk ⟨cl, hr⟩; exact hk cl ((h.restarted cl).1 hr)
  cases k with
  | restart cl =>
    refine Or.inl ⟨cl, (h.restarted cl).2 rfl, Or.inl ?_⟩
    cases cl
    · exact Or.inl rfl
    · exact Or.inl rfl
  | entered =>
    have hk : ∀ cl, Mark.entered ≠ .restart cl := fun _ e => nomatch e
    exact Or.inr (Or.inl ⟨nr.2 hk, (h.entered hk).2 rfl, rfl⟩)
  | plain =>
    have hk : ∀ cl, Mark.plain ≠ .restart cl := fun _ e => nomatch e
    exact Or.inr (Or.inr ⟨nr.2 hk, (fun he => nomatch (h.entered hk).1 he), rfl⟩)
  | clearAll =>
    have hk : ∀ cl, Mark.clearAll ≠ .restart cl := fun _ e => nomatch e
    exact Or.inr (Or.inr ⟨nr.2 hk, (fun he => nomatch (h.entered hk).1 he), rfl⟩)
  | clearOverrun =>
    have hk : ∀ cl, Mark.clearOverrun ≠ .restart cl := fun _ e => nomatch e
    exact Or.inr (Or.inr ⟨nr.2 hk, (fun he => nomatch (h.entered hk).1 he), rfl⟩)

/-- A message that is not a Diagnostics normal response and leaves the mode
as it was did nothing the counters and the log mark. -/
theorem markOk_plain {s s' : Server} {pdu : Bytes} {out : Outcome}
    (hout : ∀ d, out ≠ .normal (.diagnostics d))
    (hlo : s'.comm.listenOnly = s.comm.listenOnly) : MarkOk s pdu out s' .plain := by
  refine ⟨fun cl => ⟨?_, fun h => nomatch h⟩, fun _ => ⟨?_, fun h => nomatch h⟩, fun c => ⟨?_, ?_⟩⟩
  · rintro ⟨-, ho | ⟨h1, h2⟩⟩
    · exact absurd ho (hout _)
    · rw [hlo] at h2; rw [h1] at h2; cases h2
  · rintro ⟨h1, h2⟩; rw [hlo, h1] at h2; cases h2
  · rintro (⟨cl, -, ho | ⟨h1, h2⟩⟩ | ⟨-, ho⟩ | ⟨-, -, ho⟩)
    · exact absurd ho (hout _)
    · rw [hlo, h1] at h2; cases h2
    · exact absurd ho (hout _)
    · exact absurd ho (hout _)
  · intro h; cases h

/-- A decoded request other than the restart, the clears and Force Listen
Only Mode, that leaves the mode as it was, did nothing the counters and the
log mark. -/
theorem markOk_request {s s' : Server} {pdu : Bytes} {out : Outcome} {req : Request}
    (hd : decodeRequest pdu = .ok req)
    (hr : ∀ cl, req ≠ .diagnostics (.restartCommunications cl))
    (hc : req ≠ .diagnostics .clearCountersAndDiagnosticRegister)
    (ho : req ≠ .diagnostics .clearOverrunCounterAndFlag)
    (hlo : s'.comm.listenOnly = s.comm.listenOnly) : MarkOk s pdu out s' .plain := by
  refine ⟨fun cl => ⟨?_, fun h => nomatch h⟩, fun _ => ⟨?_, fun h => nomatch h⟩, fun c => ⟨?_, ?_⟩⟩
  · rintro ⟨h, -⟩; rw [hd] at h; cases h; exact absurd rfl (hr cl)
  · rintro ⟨h1, h2⟩; rw [hlo, h1] at h2; cases h2
  · rintro (⟨cl, h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩) <;> rw [hd] at h <;> cases h
    · exact absurd rfl (hr cl)
    · exact absurd rfl hc
    · exact absurd rfl ho
  · intro h; cases h

/-! ## Facts about reading and writing tables -/

theorem mapM_some_of {α β : Type} (f : α → Option β) : ∀ l : List α, (∀ a ∈ l, (f a).isSome) →
    ∃ r, l.mapM f = some r ∧ List.Forall₂ (fun a b => f a = some b) l r
  | [], _ => ⟨[], rfl, .nil⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h a (by simp))
    obtain ⟨r, hr, hf⟩ := mapM_some_of f l (fun x hx => h x (by simp [hx]))
    exact ⟨b :: r, by simp [List.mapM_cons, hb, hr], .cons hb hf⟩

theorem forall₂_mapM {α β : Type} (f : α → Option β) : ∀ (l : List α) (r : List β),
    l.mapM f = some r → List.Forall₂ (fun a b => f a = some b) l r
  | [], r, h => by simp at h; subst h; exact .nil
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some r' =>
        simp [ha, hl] at h
        subst h
        exact .cons ha (forall₂_mapM f l r' hl)

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {r : List β}, List.Forall₂ R l r → ∀ v ∈ r, ∃ a ∈ l, R a v
  | _, _, .nil, _, hv => by cases hv
  | _, _, .cons hab hf, v, hv => by
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨a, ha, h⟩ := forall₂_mem_right hf v hv
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem readRange_some {α : Type} {t : Nat → Option α} {a q : Nat} (h : RangeExists t a q) :
    ∃ l, readRange t a q = some l ∧ List.Forall₂ (fun i v => t (a + i) = some v) (List.range q) l :=
  mapM_some_of _ _ (fun i hi => h.2 i (List.mem_range.1 hi))

theorem readRange_spec {α : Type} {t : Nat → Option α} {a q : Nat} {l : List α}
    (h : readRange t a q = some l) :
    l.length = q ∧ ∀ v ∈ l, ∃ i, t (a + i) = some v := by
  have hf := forall₂_mapM _ _ _ h
  refine ⟨by rw [← hf.length_eq, List.length_range], fun v hv => ?_⟩
  obtain ⟨i, -, hi⟩ := forall₂_mem_right hf v hv
  exact ⟨i, hi⟩

theorem setAt_in {α : Type} (t : Nat → Option α) (start : Nat) (vals : List α) (i : Nat)
    (hi : i < vals.length) : setAt t start vals (start + i) = vals[i]? := by
  simp [setAt, hi]

theorem setAt_out {α : Type} (t : Nat → Option α) (start : Nat) (vals : List α) (a : Nat)
    (h : ¬ (start ≤ a ∧ a < start + vals.length)) : setAt t start vals a = t a := by
  simp only [setAt, h, ↓reduceIte]

theorem setAt_written {α : Type} (t : Nat → Option α) (start : Nat) (vals : List α) :
    Written (setAt t start vals) start vals := fun i hi => setAt_in t start vals i hi

theorem setAt_isSome {α : Type} {t : Nat → Option α} {start : Nat} {vals : List α}
    (h : ∀ i, i < vals.length → (t (start + i)).isSome) (a : Nat) :
    (setAt t start vals a).isSome = (t a).isSome := by
  by_cases ha : start ≤ a ∧ a < start + vals.length
  · have h1 := h (a - start) (by omega)
    rw [show start + (a - start) = a by omega] at h1
    simp only [setAt, ha, and_self, ↓reduceIte, h1]
    simp [List.getElem?_eq_getElem (show a - start < vals.length by omega)]
  · rw [setAt_out t start vals a ha]

theorem setAt_bound {t : Nat → Option Nat} {start : Nat} {vals : List Nat} {B : Nat}
    (ht : ∀ a v, t a = some v → v < B) (hv : ∀ v ∈ vals, v < B) :
    ∀ a v, setAt t start vals a = some v → v < B := by
  intro a v h
  by_cases ha : start ≤ a ∧ a < start + vals.length
  · simp only [setAt, ha, and_self, ↓reduceIte] at h
    exact hv v (List.mem_of_getElem? h)
  · rw [setAt_out t start vals a ha] at h
    exact ht a v h

theorem fileWrite_written (subs : List FileWriteSub) (t : Nat → Nat → Option Nat) :
    ∀ sb ∈ subs, ∀ i, i < sb.data.length →
      ∃ sb' ∈ subs, ∃ j, sb'.fileNumber = sb.fileNumber ∧
        sb'.recordNumber + j = sb.recordNumber + i ∧
        fileWrite subs t sb.fileNumber (sb.recordNumber + i) = sb'.data[j]? := by
  intro sb hsb i hi
  let p := fun (x : FileWriteSub) => x.fileNumber == sb.fileNumber &&
    decide (x.recordNumber ≤ sb.recordNumber + i) &&
    decide (sb.recordNumber + i < x.recordNumber + x.data.length)
  have hp : p sb = true := by simp [p]; omega
  cases hf : subs.find? p with
  | none => exact absurd hp (by simpa using List.find?_eq_none.1 hf sb hsb)
  | some sb' =>
    have hm := List.mem_of_find?_eq_some hf
    have hq := List.find?_some hf
    simp only [p, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
    refine ⟨sb', hm, sb.recordNumber + i - sb'.recordNumber, hq.1.1, by omega, ?_⟩
    simp only [fileWrite]
    rw [hf]

theorem fileWrite_out (subs : List FileWriteSub) (t : Nat → Nat → Option Nat) (f r : Nat)
    (h : ¬ (Request.writeFileRecord subs).fileTargets f r) : fileWrite subs t f r = t f r := by
  simp only [fileWrite]
  split
  · rename_i sb hf
    have hm := List.mem_of_find?_eq_some hf
    have hq := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
    exact absurd ⟨sb, hm, hq.1.1, hq.1.2, hq.2⟩ h
  · rfl

theorem fileWrite_cases (subs : List FileWriteSub) (t : Nat → Nat → Option Nat) (f r : Nat) :
    fileWrite subs t f r = t f r ∨
      ∃ sb ∈ subs, sb.fileNumber = f ∧ sb.recordNumber ≤ r ∧ r < sb.recordNumber + sb.data.length ∧
        fileWrite subs t f r = sb.data[r - sb.recordNumber]? := by
  simp only [fileWrite]
  split
  · rename_i sb hf
    have hm := List.mem_of_find?_eq_some hf
    have hq := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
    exact Or.inr ⟨sb, hm, hq.1.1, hq.1.2, hq.2, rfl⟩
  · exact Or.inl rfl

/-! ## The data after a request -/

theorem confined_of {c : Capabilities} {req : Request} {m m' : DataModel}
    (hc : ∀ a, (m'.coils a).isSome = (m.coils a).isSome)
    (hh : ∀ a, (m'.holdingRegisters a).isSome = (m.holdingRegisters a).isSome)
    (hf : ∀ f r, (m'.fileRecords f r).isSome = (m.fileRecords f r).isSome)
    (hco : ∀ a, ¬ req.targets (.coil a) → m'.coils a = m.coils a)
    (hho : ∀ a, ¬ req.targets (.holdingRegister a) → m'.holdingRegisters a = m.holdingRegisters a)
    (hfo : ∀ f r, ¬ req.fileTargets f r → m'.fileRecords f r = m.fileRecords f r)
    (hdi : m'.discreteInputs = m.discreteInputs) (hir : m'.inputRegisters = m.inputRegisters)
    (hes : m'.exceptionStatus = m.exceptionStatus) (hq : m'.fifoQueues = m.fifoQueues)
    (hsid : m'.serverIdData = m.serverIdData) (hob : m'.deviceObjects = m.deviceObjects)
    (hcf : m'.conformity = m.conformity) (hor : m'.objectOrder = m.objectOrder) :
    Confined c req m m' :=
  ⟨hc, by simp [hdi], by simp [hir], hh, hf, fun a hn => hco a (fun ht => hn (Or.inl ht)),
    by simp [hdi], by simp [hir], fun a hn => hho a (fun ht => hn (Or.inl ht)),
    fun _ _ _ => by rw [hes], hfo, hq, hsid, hob, hcf, hor⟩

theorem confined_refl (c : Capabilities) (req : Request) (m : DataModel) : Confined c req m m :=
  confined_of (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl

theorem wf_of {m m' : DataModel} (hw : m.WellFormed)
    (hh : ∀ a v, m'.holdingRegisters a = some v → v < 65536)
    (hfv : ∀ f r v, m'.fileRecords f r = some v → v < 65536)
    (hf : ∀ f r, (m'.fileRecords f r).isSome = (m.fileRecords f r).isSome)
    (hir : m'.inputRegisters = m.inputRegisters) (hq : m'.fifoQueues = m.fifoQueues)
    (hsid : m'.serverIdData = m.serverIdData) (hob : m'.deviceObjects = m.deviceObjects)
    (hcf : m'.conformity = m.conformity) (hor : m'.objectOrder = m.objectOrder) :
    m'.WellFormed where
  inputRegs := by rw [hir]; exact hw.inputRegs
  holdingRegs := hh
  fileRegs := hfv
  fileRange := fun f r h => hw.fileRange f r (by rw [← hf]; exact h)
  fifoRegs := by rw [hq]; exact hw.fifoRegs
  serverId := by rw [hsid]; exact hw.serverId
  serverIdSize := by rw [hsid]; exact hw.serverIdSize
  objectIds := by rw [hob]; exact hw.objectIds
  ascii := by rw [hob]; exact hw.ascii
  objectSize := by rw [hob]; exact hw.objectSize
  conformityLevel := by rw [hcf]; exact hw.conformityLevel
  objectLevel := by rw [hob, hcf]; exact hw.objectLevel
  objectOrderDistinct := by rw [hor]; exact hw.objectOrderDistinct
  objectOrderComplete := by rw [hob, hor]; exact hw.objectOrderComplete
  objectOrderStart := by rw [hor]; exact hw.objectOrderStart

/-- The data after a request whose address check passed is well formed,
changes only what the request writes, and keeps the identification
objects ([APP] 4.3, 6). -/
theorem execData_ok (c : Capabilities) (m : DataModel) (req : Request) (hw : m.WellFormed)
    (hv : req.Valid) (ha : AddressOk m req) :
    (execData m req).WellFormed ∧ Confined c req m (execData m req) ∧
      (execData m req).deviceObjects = m.deviceObjects := by
  have hfv := hv.1
  cases req
  case writeSingleCoil a on =>
    simp only [AddressOk] at ha
    have hs : ∀ i, i < [on].length → (m.coils (a + i)).isSome := by
      intro i hi; simp at hi; subst hi; simpa using ha
    refine ⟨wf_of hw hw.holdingRegs hw.fileRegs (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl,
      confined_of (setAt_isSome hs) (fun _ => rfl) (fun _ _ => rfl) (fun x hx => ?_)
        (fun _ _ => rfl) (fun _ _ _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl, rfl⟩
    apply setAt_out
    intro hr; apply hx; simp only [Request.targets]; simp at hr; congr 1; omega
  case writeSingleRegister a v =>
    simp only [AddressOk] at ha
    have hs : ∀ i, i < [v].length → (m.holdingRegisters (a + i)).isSome := by
      intro i hi; simp at hi; subst hi; simpa using ha
    refine ⟨wf_of hw (setAt_bound hw.holdingRegs (by simp [Request.FieldsValid] at hfv; simp; omega))
        hw.fileRegs (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl,
      confined_of (fun _ => rfl) (setAt_isSome hs) (fun _ _ => rfl) (fun _ _ => rfl) (fun x hx => ?_)
        (fun _ _ _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl, rfl⟩
    apply setAt_out
    intro hr; apply hx; simp only [Request.targets]; simp at hr; congr 1; omega
  case writeMultipleCoils a vs =>
    simp only [AddressOk] at ha
    refine ⟨wf_of hw hw.holdingRegs hw.fileRegs (fun _ _ => rfl) rfl rfl rfl rfl rfl rfl,
      confined_of (setAt_isSome ha.2) (fun _ => rfl) (fun _ _ => rfl) (fun x hx => ?_)
        (fun _ _ => rfl) (fun _ _ _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl, rfl⟩
    apply setAt_out
    intro hr; apply hx; simp only [Request.targets]; exact ⟨x - a, by omega, by congr 1; omega⟩
  case writeMultipleRegisters a vs =>
    simp only [AddressOk] at ha
    simp only [Request.FieldsValid] at hfv
    refine ⟨wf_of hw (setAt_bound hw.holdingRegs hfv.2.2.2) hw.fileRegs (fun _ _ => rfl)
        rfl rfl rfl rfl rfl rfl,
      confined_of (fun _ => rfl) (setAt_isSome ha.2) (fun _ _ => rfl) (fun _ _ => rfl) (fun x hx => ?_)
        (fun _ _ _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl, rfl⟩
    apply setAt_out
    intro hr; apply hx; simp only [Request.targets]; exact ⟨x - a, by omega, by congr 1; omega⟩
  case readWriteMultipleRegisters rs rq ws vs =>
    simp only [AddressOk] at ha
    simp only [Request.FieldsValid] at hfv
    refine ⟨wf_of hw (setAt_bound hw.holdingRegs hfv.2.2.2.2.2.2) hw.fileRegs (fun _ _ => rfl)
        rfl rfl rfl rfl rfl rfl,
      confined_of (fun _ => rfl) (setAt_isSome ha.2.2) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun x hx => ?_) (fun _ _ _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl, rfl⟩
    apply setAt_out
    intro hr; apply hx; simp only [Request.targets]; exact ⟨x - ws, by omega, by congr 1; omega⟩
  case maskWriteRegister a n o =>
    simp only [AddressOk] at ha
    obtain ⟨cur, hcur⟩ := Option.isSome_iff_exists.1 ha
    have hs : ∀ i, i < [maskResult cur n o].length → (m.holdingRegisters (a + i)).isSome := by
      intro i hi; simp at hi; subst hi; simpa using ha
    have hcb : cur < 65536 := hw.holdingRegs a cur hcur
    have hres : maskResult cur n o < 65536 := by
      unfold maskResult
      have h1 : cur &&& n < 2 ^ 16 := Nat.lt_of_le_of_lt Nat.and_le_left (by simpa using hcb)
      have h2 : o &&& (0xFFFF - n) < 2 ^ 16 :=
        Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
      have := Nat.or_lt_two_pow h1 h2
      simpa using this
    simp only [execData, hcur]
    refine ⟨wf_of hw (setAt_bound hw.holdingRegs (by simpa using hres)) hw.fileRegs (fun _ _ => rfl)
        rfl rfl rfl rfl rfl rfl,
      confined_of (fun _ => rfl) (setAt_isSome hs) (fun _ _ => rfl) (fun _ _ => rfl) (fun x hx => ?_)
        (fun _ _ _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl, trivial⟩
    apply setAt_out
    intro hr; apply hx; simp only [Request.targets]; simp at hr; congr 1; omega
  case writeFileRecord subs =>
    simp only [AddressOk] at ha
    simp only [Request.FieldsValid] at hfv
    have hsome : ∀ f r, (fileWrite subs m.fileRecords f r).isSome = (m.fileRecords f r).isSome := by
      intro f r
      rcases fileWrite_cases subs m.fileRecords f r with h | ⟨sb, hsb, hf, h1, h2, h⟩
      · rw [h]
      · rw [h]
        have hk := (ha sb hsb).2.2.2.2.2 (r - sb.recordNumber) (by omega)
        rw [show sb.recordNumber + (r - sb.recordNumber) = r by omega, hf] at hk
        rw [hk]
        simp [List.getElem?_eq_getElem (show r - sb.recordNumber < sb.data.length by omega)]
    have hval : ∀ f r v, fileWrite subs m.fileRecords f r = some v → v < 65536 := by
      intro f r v h
      rcases fileWrite_cases subs m.fileRecords f r with h' | ⟨sb, hsb, -, -, -, h'⟩
      · rw [h'] at h; exact hw.fileRegs f r v h
      · rw [h'] at h; exact (hfv.2.2 sb hsb).2.2 v (List.mem_of_getElem? h)
    exact ⟨wf_of hw hw.holdingRegs hval hsome rfl rfl rfl rfl rfl rfl,
      confined_of (fun _ => rfl) (fun _ => rfl) hsome (fun _ _ => rfl) (fun _ _ => rfl)
        (fun f r h => fileWrite_out subs m.fileRecords f r h) rfl rfl rfl rfl rfl rfl rfl rfl, rfl⟩
  all_goals exact ⟨hw, confined_refl _ _ _, rfl⟩

/-! ## Read Device Identification facts ([APP] 6.21) -/

/-- The bytes the objects take after the fixed fields. -/
def objBytes (l : List (Nat × Bytes)) : Nat := (l.map fun o => 2 + o.2.length).sum

theorem devIdResponseSize_eq (l : List (Nat × Bytes)) : devIdResponseSize l = 7 + objBytes l := rfl

theorem fitCount_le : ∀ (u : Nat) (l : List (Nat × Bytes)), fitCount u l ≤ l.length
  | _, [] => by simp [fitCount]
  | u, o :: os => by
    simp only [fitCount, List.length_cons]
    split
    · have := fitCount_le (u + 2 + o.2.length) os; omega
    · omega

theorem fitCount_fits : ∀ (u : Nat) (l : List (Nat × Bytes)), u ≤ maxPduLength →
    u + objBytes (l.take (fitCount u l)) ≤ maxPduLength
  | _, [], h => by simpa [fitCount, objBytes] using h
  | u, o :: os, h => by
    simp only [fitCount]
    split
    · rename_i ho
      have := fitCount_fits (u + 2 + o.2.length) os ho
      simp only [List.take_succ_cons, objBytes, List.map_cons, List.sum_cons] at this ⊢
      omega
    · simpa [objBytes] using h

theorem fitCount_all : ∀ (u : Nat) (l : List (Nat × Bytes)), u + objBytes l ≤ maxPduLength →
    fitCount u l = l.length
  | _, [], _ => by simp [fitCount]
  | u, o :: os, h => by
    simp only [objBytes, List.map_cons, List.sum_cons] at h
    have hu : u + 2 + o.2.length ≤ maxPduLength := by omega
    simp only [fitCount, List.length_cons, hu, ↓reduceIte]
    have := fitCount_all (u + 2 + o.2.length) os (by simp only [objBytes]; omega)
    omega

theorem fitCount_pos (u : Nat) (o : Nat × Bytes) (os : List (Nat × Bytes))
    (h : u + 2 + o.2.length ≤ maxPduLength) : 1 ≤ fitCount u (o :: os) := by
  simp only [fitCount, h, ↓reduceIte]; omega

/-- The device's objects of a category up to `eff`, in its order. -/
def levelObjects (m : DataModel) (eff : Nat) : List (Nat × Bytes) :=
  m.objectOrder.filterMap fun id =>
    if objCategory id ≤ eff then (m.deviceObjects id).map (id, ·) else none

theorem streamObjects_eq (m : DataModel) (eff start : Nat) :
    streamObjects m eff start = (levelObjects m eff).dropWhile (fun o => o.1 != start) := rfl

theorem mem_levelObjects {m : DataModel} {eff : Nat} {o : Nat × Bytes} :
    o ∈ levelObjects m eff ↔ o.1 ∈ m.objectOrder ∧ objCategory o.1 ≤ eff ∧ m.deviceObjects o.1 = some o.2 := by
  obtain ⟨i, v⟩ := o
  simp only [levelObjects, List.mem_filterMap]
  constructor
  · rintro ⟨id, hid, h⟩
    split at h
    · rename_i hc
      cases hd : m.deviceObjects id with
      | none => simp [hd] at h
      | some w =>
        simp [hd] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hid, hc, hd⟩
    · cases h
  · rintro ⟨hid, hc, hd⟩
    exact ⟨i, hid, by simp [hc, hd]⟩

theorem mem_streamObjects {m : DataModel} {eff start : Nat} {o : Nat × Bytes}
    (h : o ∈ streamObjects m eff start) : o ∈ levelObjects m eff :=
  (List.dropWhile_sublist _).subset h

theorem filterMap_fst_sublist {g : Nat → Option (Nat × Bytes)} (hg : ∀ a p, g a = some p → p.1 = a) :
    ∀ l : List Nat, ((l.filterMap g).map Prod.fst).Sublist l
  | [] => by simp
  | a :: l => by
    have ih := filterMap_fst_sublist hg l
    rw [List.filterMap_cons]
    cases h : g a with
    | none => exact ih.cons a
    | some p =>
      simp only [List.map_cons]
      rw [hg a p h]
      exact ih.cons_cons a

theorem levelObjects_nodup (m : DataModel) (eff : Nat) (h : m.objectOrder.Nodup) :
    ((levelObjects m eff).map Prod.fst).Nodup := by
  refine List.Nodup.sublist (filterMap_fst_sublist ?_ m.objectOrder) h
  intro a p hp
  split at hp
  · cases hd : m.deviceObjects a with
    | none => simp [hd] at hp
    | some w => simp [hd] at hp; rw [← hp]
  · cases hp

theorem dropWhile_head {l : List (Nat × Bytes)} {start : Nat} (h : ∃ o ∈ l, o.1 = start) :
    ((l.dropWhile fun o => o.1 != start).head?.map Prod.fst) = some start := by
  induction l with
  | nil => obtain ⟨o, ho, -⟩ := h; cases ho
  | cons x xs ih =>
    by_cases hx : x.1 = start
    · simp [hx]
    · have : ∃ o ∈ xs, o.1 = start := by
        obtain ⟨o, ho, he⟩ := h
        rcases List.mem_cons.1 ho with rfl | ho
        · exact absurd he hx
        · exact ⟨o, ho, he⟩
      simp only [List.dropWhile_cons, bne_iff_ne, ne_eq, hx, not_false_eq_true, ↓reduceIte]
      exact ih this

theorem dropWhile_ne_nil {l : List (Nat × Bytes)} {start : Nat} (h : ∃ o ∈ l, o.1 = start) :
    l.dropWhile (fun o => o.1 != start) ≠ [] := by
  intro he
  have := dropWhile_head h
  rw [he] at this
  cases this

theorem conformity_mod (c : ConformityLevel) (h : c.level ≤ 3) : c.toNat % 0x80 = c.level := by
  unfold ConformityLevel.toNat
  split <;> omega

theorem conformityOk_toNat (c : ConformityLevel) (h1 : 1 ≤ c.level) (h3 : c.level ≤ 3) :
    conformityOk c.toNat = true := by
  unfold ConformityLevel.toNat conformityOk
  obtain ⟨l, i⟩ := c
  simp only at h1 h3 ⊢
  have : l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases this with rfl | rfl | rfl <;> cases i <;> decide

theorem not_mem_take_of_nodup {l : List Nat} {k : Nat} (hl : l.Nodup) (hk : k < l.length) :
    l[k] ∉ l.take k := by
  intro hm
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hm
  simp only [List.length_take] at hj
  rw [List.getElem_take] at he
  have := (List.Nodup.getElem_inj_iff hl).1 he
  omega

/-- The device answers a Read Device Identification request whose checks
passed, as [APP] 6.21 describes. -/
theorem devIdReply_executes (m : DataModel) (code : ReadDevIdCode) (obj : Nat) (hw : m.WellFormed)
    (ha : AddressOk m (.readDeviceIdentification code obj)) :
    DevIdExecutes m code obj (devIdReply m code obj) := by
  cases code
  case specific =>
    simp only [AddressOk] at ha
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ha
    exact ⟨v, hv, by simp [devIdReply, hv]⟩
  all_goals
    simp only [DevIdExecutes, devIdReply]
    refine ⟨_, fitCount_le _ _, ?_, fun h => fitCount_all _ _ (by rw [← devIdResponseSize_eq]; exact h),
      ?_, ?_⟩
    · rw [devIdResponseSize_eq]; exact fitCount_fits _ _ (by simp [maxPduLength])
    · intro hne
      generalize hall : streamObjects m _ _ = all at hne ⊢
      match all, hne with
      | o :: os, _ =>
        apply fitCount_pos
        have h1 : o ∈ o :: os := List.mem_cons_self ..
        rw [← hall] at h1
        have := hw.objectSize o.1 o.2 (mem_levelObjects.1 (mem_streamObjects h1)).2.2
        omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      rfl

theorem levelObjects_zero (m : DataModel) (eff : Nat) (hw : m.WellFormed) (he : 1 ≤ eff)
    (h0 : (m.deviceObjects 0).isSome) :
    (levelObjects m eff).dropWhile (fun o => o.1 != 0) = levelObjects m eff := by
  have hs := hw.objectOrderStart
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h0
  cases ho : m.objectOrder with
  | nil => rw [ho] at hs; cases hs
  | cons a rest =>
    rw [ho] at hs
    simp only [List.head?_cons, Option.some.injEq] at hs
    subst hs
    have hc : objCategory 0 ≤ eff := by simp [objCategory]; omega
    simp [levelObjects, ho, hc, hv]

theorem take_head {α : Type} (l : List α) (k : Nat) (hk : 1 ≤ k) : (l.take k).head? = l.head? := by
  cases l with
  | nil => simp
  | cons a l => obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩; simp

theorem devIdReply_stream (m : DataModel) (code : ReadDevIdCode) (obj : Nat) (hc : code ≠ .specific) :
    devIdReply m code obj =
      let eff := min code.level m.conformity.level
      let start := if (decide (objCategory obj ≤ eff) && (m.deviceObjects obj).isSome) then obj else 0
      let all := streamObjects m eff start
      let k := streamCount all
      { code := code, conformity := m.conformity.toNat,
        moreFollows := decide (k < all.length),
        nextObjectId := if k < all.length then ((all[k]?).map Prod.fst).getD 0 else 0,
        objects := all.take k } := by
  cases code <;> first | exact absurd rfl hc | rfl

theorem devIdReply_wire_stream (m : DataModel) (code : ReadDevIdCode) (obj : Nat) (hw : m.WellFormed)
    (hbasic : ∀ i, i ≤ 2 → (m.deviceObjects i).isSome) (hc : code ≠ .specific) :
    DevIdWire code obj (devIdReply m code obj) := by
  have hcl := hw.conformityLevel
  have hconf := conformityOk_toNat m.conformity hcl.1 hcl.2
  have hmod := conformity_mod m.conformity hcl.2
  have hlvl : 1 ≤ code.level := by cases code <;> simp_all [ReadDevIdCode.level]
  rw [devIdReply_stream m code obj hc]
  dsimp only
  generalize heff : min code.level m.conformity.level = eff
  have he1 : 1 ≤ eff := by omega
  have hele : eff ≤ code.level ∧ eff ≤ m.conformity.level := by omega
  generalize hstart : (if (decide (objCategory obj ≤ eff) && (m.deviceObjects obj).isSome) then obj else 0)
    = start
  generalize hall : streamObjects m eff start = all
  generalize hk : streamCount all = k
  -- the start object is among the device's objects
  have hpres : ∃ o ∈ levelObjects m eff, o.1 = start := by
    by_cases hkn : (decide (objCategory obj ≤ eff) && (m.deviceObjects obj).isSome) = true
    · simp only [hkn, ↓reduceIte] at hstart
      subst hstart
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hkn
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hkn.2
      exact ⟨(obj, v), mem_levelObjects.2 ⟨hw.objectOrderComplete obj (by rw [hv]; rfl), hkn.1, hv⟩, rfl⟩
    · simp only [hkn, Bool.false_eq_true, ↓reduceIte] at hstart
      subst hstart
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hbasic 0 (by omega))
      exact ⟨(0, v), mem_levelObjects.2 ⟨hw.objectOrderComplete 0 (by rw [hv]; rfl),
        by simp [objCategory]; omega, hv⟩, rfl⟩
  have hallEq : all = (levelObjects m eff).dropWhile (fun o => o.1 != start) := by
    rw [← hall, streamObjects_eq]
  have hne : all ≠ [] := by rw [hallEq]; exact dropWhile_ne_nil hpres
  have hhead : all.head?.map Prod.fst = some start := by rw [hallEq]; exact dropWhile_head hpres
  have hsub : all.Sublist (levelObjects m eff) := by rw [hallEq]; exact List.dropWhile_sublist _
  have hmem : ∀ o ∈ all, o.1 ∈ m.objectOrder ∧ objCategory o.1 ≤ eff ∧ m.deviceObjects o.1 = some o.2 :=
    fun o ho => mem_levelObjects.1 (hsub.subset ho)
  have hnd : (all.map Prod.fst).Nodup :=
    (levelObjects_nodup m eff hw.objectOrderDistinct).sublist (hsub.map _)
  have hkle : k ≤ all.length := by rw [← hk]; exact fitCount_le _ _
  have hk1 : 1 ≤ k := by
    rw [← hk]
    match all, hne, hmem with
    | o :: os, _, hmem =>
      apply fitCount_pos
      have := hw.objectSize o.1 o.2 (hmem o (List.mem_cons_self ..)).2.2
      omega
  have hmemk : ∀ o ∈ all.take k, o.1 ∈ m.objectOrder ∧ objCategory o.1 ≤ eff ∧
      m.deviceObjects o.1 = some o.2 := fun o ho => hmem o (List.mem_of_mem_take ho)
  have hid : ∀ o ∈ all, o.1 ≤ 0xFF ∧ reservedObjectId o.1 = false :=
    fun o ho => hw.objectIds o.1 (by rw [(hmem o ho).2.2]; rfl)
  refine { codeEq := rfl, conformity := hconf, next := ?_, last := ?_, ids := ?_, size := ?_,
           unreserved := ?_, individual := fun h => absurd h hc, level := ?_, stream := fun _ => ?_,
           ascii := ?_ }
  · split
    · rename_i hlt
      rw [List.getElem?_eq_getElem hlt]
      have := (hid all[k] (List.getElem_mem hlt)).1
      simp only [Option.map_some, Option.getD_some]
      omega
    · simp
  · intro hm
    have : ¬ k < all.length := by simpa using hm
    simp [this]
  · intro o ho; have := (hid o (List.mem_of_mem_take ho)).1; omega
  · rw [devIdResponseSize_eq, ← hk]; exact fitCount_fits _ _ (by simp [maxPduLength])
  · intro o ho; exact (hid o (List.mem_of_mem_take ho)).2
  · intro o ho
    have := (hmemk o ho).2.1
    exact ⟨by rw [hmod]; omega, Or.inr (by omega)⟩
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h
      simp only [List.take_eq_nil_iff] at h
      rcases h with h | h
      · omega
      · exact hne h
    · exact hnd.sublist ((List.take_sublist k all).map _)
    · rw [take_head _ _ hk1, hhead]
      by_cases hkn : (decide (objCategory obj ≤ eff) && (m.deviceObjects obj).isSome) = true
      · simp only [hkn, ↓reduceIte] at hstart; exact Or.inl (by rw [hstart])
      · simp only [hkn, Bool.false_eq_true, ↓reduceIte] at hstart
        refine Or.inr ⟨?_, by rw [hstart]⟩
        by_contra hle
        apply hkn
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by simp only [objCategory, show obj ≤ 2 by omega, ↓reduceIte]; omega,
          hbasic obj (by omega)⟩
    · rintro ⟨hm, h0⟩
      have hkall : k = all.length := by
        have : ¬ k < all.length := by simpa using hm
        omega
      rw [take_head _ _ hk1, hhead] at h0
      simp only [Option.some.injEq] at h0
      subst h0
      have hlev : all = levelObjects m eff := by
        rw [hallEq]; exact levelObjects_zero m eff hw he1 (hbasic 0 (by omega))
      rw [hkall, List.take_length]
      intro i hi
      have hi2 : i ≤ 2 := by simp at hi; omega
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hbasic i hi2)
      rw [hlev]
      exact List.mem_map.2 ⟨(i, v), mem_levelObjects.2 ⟨hw.objectOrderComplete i (by rw [hv]; rfl),
        by simp only [objCategory, hi2, ↓reduceIte]; omega, hv⟩, rfl⟩
    · intro hm
      have hlt : k < all.length := by simpa using hm
      simp only [hlt, ↓reduceIte, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
      refine ⟨?_, (hid all[k] (List.getElem_mem hlt)).2, ?_⟩
      · rw [List.map_take]
        have := not_mem_take_of_nodup hnd (k := k) (by simpa using hlt)
        simpa using this
      · have := (hmem all[k] (List.getElem_mem hlt)).2.1
        rw [hmod]; omega
  · intro o ho
    unfold objectValueOk
    split
    · rename_i hle
      simp only [List.all_eq_true, decide_eq_true_eq]
      exact hw.ascii o.1 o.2 hle (hmemk o ho).2.2
    · rfl

/-- The response is one the client's reader accepts ([APP] 6.21; the
decoder's checks in `DevIdWire`). -/
theorem devIdReply_wire (m : DataModel) (code : ReadDevIdCode) (obj : Nat) (hw : m.WellFormed)
    (hbasic : ∀ i, i ≤ 2 → (m.deviceObjects i).isSome)
    (ha : AddressOk m (.readDeviceIdentification code obj))
    (hval : ValueOk m (.readDeviceIdentification code obj)) (hobj : obj < 256) :
    DevIdWire code obj (devIdReply m code obj) := by
  have hcl := hw.conformityLevel
  have hconf := conformityOk_toNat m.conformity hcl.1 hcl.2
  have hmod := conformity_mod m.conformity hcl.2
  cases code
  case specific =>
    simp only [AddressOk] at ha
    simp only [ValueOk] at hval
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ha
    have hids := hw.objectIds obj (by rw [hv]; rfl)
    have hsz := hw.objectSize obj v hv
    have hlev := hw.objectLevel obj (by rw [hv]; rfl)
    simp only [devIdReply, hv, Option.getD_some]
    refine { codeEq := rfl, conformity := hconf, next := by simp, last := fun _ => rfl,
             ids := ?_, size := ?_, unreserved := ?_, individual := ?_, level := ?_,
             stream := fun h => absurd rfl h, ascii := ?_ }
    · intro o ho; simp at ho; subst ho; exact hobj
    · simp [devIdResponseSize, maxPduLength] at hsz ⊢; omega
    · intro o ho; simp at ho; subst ho; exact hids.2
    · intro _
      refine ⟨rfl, rfl, ?_⟩
      unfold ConformityLevel.toNat; rw [hval]; simp
    · intro o ho; simp at ho; subst ho
      exact ⟨by rw [hmod]; exact hlev, Or.inl rfl⟩
    · intro o ho; simp at ho; subst ho
      unfold objectValueOk
      split
      · rename_i hle
        simp only [List.all_eq_true, decide_eq_true_eq]
        exact hw.ascii obj v hle hv
      · rfl
  all_goals exact devIdReply_wire_stream m _ obj hw hbasic (fun h => nomatch h)

/-! ## The reply and the data meet `Executes` and the wire format -/

theorem executes_ok (s s' : Server) (req : Request) (hw : s.WellFormed) (hv : req.Valid)
    (ha : AddressOk s.data req) (hflo : req ≠ .diagnostics .forceListenOnly)
    (hd : s'.data = execData s.data req) :
    Executes s req s' (execReply s (execData s.data req) req) := by
  have hdw := hw.2.1
  have hex := execData_ok s.caps s.data req hdw hv ha
  have hframed : Confined s.caps req s.data s'.data := by rw [hd]; exact hex.2.1
  cases req
  case readCoils a q =>
    obtain ⟨l, hl, -⟩ := readRange_some (show RangeExists s.data.coils a q from ha)
    exact ⟨hd, l, hl, by simp [execReply, hl]⟩
  case readDiscreteInputs a q =>
    obtain ⟨l, hl, -⟩ := readRange_some (show RangeExists s.data.discreteInputs a q from ha)
    exact ⟨hd, l, hl, by simp [execReply, hl]⟩
  case readHoldingRegisters a q =>
    obtain ⟨l, hl, -⟩ := readRange_some (show RangeExists s.data.holdingRegisters a q from ha)
    exact ⟨hd, l, hl, by simp [execReply, hl]⟩
  case readInputRegisters a q =>
    obtain ⟨l, hl, -⟩ := readRange_some (show RangeExists s.data.inputRegisters a q from ha)
    exact ⟨hd, l, hl, by simp [execReply, hl]⟩
  case writeSingleCoil a on =>
    refine ⟨?_, hframed, rfl⟩
    rw [hd]; simpa [execData] using setAt_in s.data.coils a [on] 0 (by simp)
  case writeSingleRegister a v =>
    refine ⟨?_, hframed, rfl⟩
    rw [hd]; simpa [execData] using setAt_in s.data.holdingRegisters a [v] 0 (by simp)
  case readExceptionStatus => exact ⟨hd, rfl⟩
  case diagnostics dr =>
    refine ⟨hd, ?_⟩
    cases dr
    case forceListenOnly => exact absurd rfl hflo
    case counter c => exact ⟨_, Or.inl rfl, rfl⟩
    all_goals rfl
  case getCommEventCounter => exact ⟨hd, rfl⟩
  case getCommEventLog => exact ⟨hd, _, Or.inl rfl, rfl⟩
  case writeMultipleCoils a vs =>
    exact ⟨by rw [hd]; exact setAt_written _ _ _, hframed, rfl⟩
  case writeMultipleRegisters a vs =>
    exact ⟨by rw [hd]; exact setAt_written _ _ _, hframed, rfl⟩
  case reportServerId => exact ⟨hd, rfl⟩
  case readFileRecord subs =>
    simp only [AddressOk] at ha
    obtain ⟨gs, hgs, -⟩ := mapM_some_of
      (fun sb : FileReadSub => readRange (s.data.fileRecords sb.fileNumber) sb.recordNumber sb.recordLength)
      subs (fun sb hsb => by
        obtain ⟨l, hl, -⟩ := mapM_some_of (fun i => s.data.fileRecords sb.fileNumber (sb.recordNumber + i))
          (List.range sb.recordLength)
          (fun i hi => (ha sb hsb).2.2.2.2.2 i (List.mem_range.1 hi))
        simp [readRange, hl])
    exact ⟨hd, gs, hgs, by simp [execReply, hgs]⟩
  case writeFileRecord subs =>
    exact ⟨by rw [hd]; exact fileWrite_written subs s.data.fileRecords, hframed, rfl⟩
  case maskWriteRegister a n o =>
    simp only [AddressOk] at ha
    obtain ⟨cur, hcur⟩ := Option.isSome_iff_exists.1 ha
    refine ⟨⟨cur, hcur, ?_⟩, hframed, rfl⟩
    rw [hd]; simp only [execData, hcur]
    simpa [maskResult] using setAt_in s.data.holdingRegisters a [maskResult cur n o] 0 (by simp)
  case readWriteMultipleRegisters rs rq ws vs =>
    simp only [AddressOk] at ha
    have hr : RangeExists (setAt s.data.holdingRegisters ws vs) rs rq :=
      ⟨ha.1.1, fun i hi => by rw [setAt_isSome ha.2.2]; exact ha.1.2 i hi⟩
    obtain ⟨l, hl, -⟩ := readRange_some hr
    refine ⟨by rw [hd]; exact setAt_written _ _ _, hframed, l, by rw [hd]; exact hl, ?_⟩
    simp [execReply, execData, hl]
  case readFifoQueue p =>
    simp only [AddressOk] at ha
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 ha
    exact ⟨hd, q, hq, by simp [execReply, hq]⟩
  case readDeviceIdentification code o =>
    exact ⟨hd, _, devIdReply_executes s.data code o hdw ha, rfl⟩
  case canopenGeneralReference => trivial
  case other => trivial

theorem readRange_bound {t : Nat → Option Nat} {a q : Nat} {l : List Nat} (h : readRange t a q = some l)
    (ht : ∀ x v, t x = some v → v < 65536) : l.length = q ∧ ∀ v ∈ l, v < 65536 := by
  obtain ⟨hl, hv⟩ := readRange_spec h
  exact ⟨hl, fun v hm => by obtain ⟨i, hi⟩ := hv v hm; exact ht _ _ hi⟩

/-- The reply has the field ranges of the [APP] 6 response tables, so it
has an encoding the client's reader accepts (`encodes_reply`). -/
theorem wireReply_ok (s : Server) (req : Request) (hw : s.WellFormed) (hv : req.Valid)
    (hfn : s.caps.supportsFunction req.functionCode = true) (hsub : ¬ SubUnsupported s.caps req)
    (ha : AddressOk s.data req) (hval : ValueOk s.data req)
    (hflo : req ≠ .diagnostics .forceListenOnly) :
    WireReply req (execReply s (execData s.data req) req) := by
  have hdw := hw.2.1
  have hcw := hw.2.2.1
  have hex := execData_ok s.caps s.data req hdw hv ha
  cases req
  case readCoils a q =>
    obtain ⟨l, hl, -⟩ := readRange_some (show RangeExists s.data.coils a q from ha)
    simp only [execReply, hl, Option.getD_some, WireReply]
    exact (readRange_spec hl).1
  case readDiscreteInputs a q =>
    obtain ⟨l, hl, -⟩ := readRange_some (show RangeExists s.data.discreteInputs a q from ha)
    simp only [execReply, hl, Option.getD_some, WireReply]
    exact (readRange_spec hl).1
  case readHoldingRegisters a q =>
    obtain ⟨l, hl, -⟩ := readRange_some (show RangeExists s.data.holdingRegisters a q from ha)
    simp only [execReply, hl, Option.getD_some, WireReply]
    exact readRange_bound hl hdw.holdingRegs
  case readInputRegisters a q =>
    obtain ⟨l, hl, -⟩ := readRange_some (show RangeExists s.data.inputRegisters a q from ha)
    simp only [execReply, hl, Option.getD_some, WireReply]
    exact readRange_bound hl hdw.inputRegs
  case writeSingleCoil => exact ⟨rfl, rfl⟩
  case writeSingleRegister => exact ⟨rfl, rfl⟩
  case readExceptionStatus => trivial
  case diagnostics dr =>
    cases dr
    case forceListenOnly => exact absurd rfl hflo
    case returnDiagnosticRegister => exact hcw.diagnosticRegister
    case counter c => exact ⟨rfl, hcw.counters c⟩
    all_goals first | rfl | trivial
  case getCommEventCounter => exact hcw.eventCounter
  case getCommEventLog =>
    exact ⟨hcw.eventCounter, hcw.counters _, by simp [pushEvent]⟩
  case writeMultipleCoils => exact ⟨rfl, rfl⟩
  case writeMultipleRegisters => exact ⟨rfl, rfl⟩
  case reportServerId =>
    obtain ⟨sid, run, add, hsid, hrun, heq⟩ := hdw.serverId
    have hsz := hdw.serverIdSize
    refine ⟨by simp [maxPduLength] at hsz; omega, ?_⟩
    show (s.data.serverIdData.drop 1).any _ = true
    rw [heq]
    obtain ⟨x, rest, rfl⟩ := List.exists_cons_of_ne_nil hsid
    simp only [List.cons_append, List.drop_succ_cons, List.drop_zero, List.any_eq_true]
    refine ⟨run, by simp, ?_⟩
    rcases hrun with rfl | rfl <;> decide
  case readFileRecord subs =>
    simp only [AddressOk] at ha
    obtain ⟨gs, hgs, hf⟩ := mapM_some_of
      (fun sb : FileReadSub => readRange (s.data.fileRecords sb.fileNumber) sb.recordNumber sb.recordLength)
      subs (fun sb hsb => by
        obtain ⟨l, hl, -⟩ := mapM_some_of (fun i => s.data.fileRecords sb.fileNumber (sb.recordNumber + i))
          (List.range sb.recordLength)
          (fun i hi => (ha sb hsb).2.2.2.2.2 i (List.mem_range.1 hi))
        simp [readRange, hl])
    simp only [execReply, hgs, Option.getD_some, WireReply]
    exact hf.imp (fun sb g h => readRange_bound h (hdw.fileRegs _))
  case writeFileRecord => rfl
  case maskWriteRegister => exact ⟨rfl, rfl, rfl⟩
  case readWriteMultipleRegisters rs rq ws vs =>
    simp only [AddressOk] at ha
    have hr : RangeExists (setAt s.data.holdingRegisters ws vs) rs rq :=
      ⟨ha.1.1, fun i hi => by rw [setAt_isSome ha.2.2]; exact ha.1.2 i hi⟩
    obtain ⟨l, hl, -⟩ := readRange_some hr
    simp only [execReply, execData, hl, Option.getD_some, WireReply]
    exact readRange_bound hl hex.1.holdingRegs
  case readFifoQueue p =>
    simp only [AddressOk] at ha
    simp only [ValueOk] at hval
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 ha
    simp only [execReply, hq, Option.getD_some, WireReply]
    exact ⟨hval q hq, hdw.fifoRegs p q hq⟩
  case canopenGeneralReference => simp [execReply, WireReply]
  case other => simp [execReply, WireReply]
  case readDeviceIdentification code o =>
    have hmei : s.caps.supportsMei 0x0E = true := by
      simp only [SubUnsupported] at hsub; simpa using hsub
    have hbasic := hw.2.2.2.2.1 ⟨hfn, hmei⟩
    exact devIdReply_wire s.data code o hdw hbasic ha hval (by have := hv.1; simpa [Request.FieldsValid] using this)

/-! ## The exception for a refused PDU -/

theorem errorException_raises (fc : Nat) (c : Capabilities) (e : RequestError)
    (h : e.unanswered = false) : RaisesFor c fc e (errorException fc c e) := by
  cases e <;> simp_all [RequestError.unanswered, RaisesFor, errorException]
  exact fun _ => illegalFunction_mem fc

/-! ## The server state stays well formed -/

theorem clearBit16_bit (r : Nat) (i : Fin 16) : clearBit16 r i / 2 ^ i.val % 2 = 0 := by
  unfold clearBit16
  have hp : 0 < 2 ^ i.val := Nat.two_pow_pos _
  have hs := Nat.sub_mul_div r (2 ^ i.val) 1
  rw [Nat.mul_one] at hs
  generalize 2 ^ i.val = p at hp hs ⊢
  split
  · rw [hs]
    generalize r / p = q at *
    omega
  · generalize r / p = q at *
    omega

theorem clearBit16_le (r : Nat) (i : Fin 16) : clearBit16 r i ≤ r := by
  unfold clearBit16
  generalize 2 ^ i.val = p
  split <;> omega

/-- The overrun flag and the register bit that shows it agree. -/
def FlagShown (c : Capabilities) (core : CommState) : Prop :=
  match c.overrunFlagBit with
  | none => True
  | some i => core.diagnosticRegister / 2 ^ i.val % 2 = (if core.overrunFlag then 1 else 0)

theorem finish_wf (s : Server) (data : DataModel) (core : CommState) (out : Outcome) (k : Mark)
    (hw : s.WellFormed) (hd : data.WellFormed) (hobj : data.deviceObjects = s.data.deviceObjects)
    (hec : core.eventCounter < 65536) (hreg : core.diagnosticRegister < 65536)
    (hbit : FlagShown s.caps core) : (finish s data core out k).WellFormed := by
  obtain ⟨hc, -, -, ho, hmei, -⟩ := hw
  refine ⟨hc, hd, ⟨hec, hreg, ?_, ?_⟩, ho, ?_, ?_⟩
  · intro c
    show (if k.clears c then 0 else bump16 _ _) < 65536
    split
    · omega
    · exact Nat.mod_lt _ (by omega)
  · show (logAfter s out k).length ≤ 64
    unfold logAfter
    split <;> simp [pushEvent] <;> omega
  · intro h i hi; show (data.deviceObjects i).isSome; rw [hobj]; exact hmei h i hi
  · exact hbit

theorem flagShown_same (s : Server) (hw : s.WellFormed) : FlagShown s.caps s.comm := hw.2.2.2.2.2

theorem eventCountAfter_lt (s : Server) (req : Request) (hw : s.WellFormed) :
    eventCountAfter s req < 65536 := by
  have := hw.2.2.1.eventCounter
  unfold eventCountAfter bump16
  split
  · exact this
  · exact this
  · split
    · exact this
    · exact Nat.mod_lt _ (by omega)

theorem eventCounterRule_after (s s' : Server) (req : Request)
    (h : s'.comm.eventCounter = eventCountAfter s req) : EventCounterRule s req s' := by
  cases req <;> simp only [EventCounterRule, h, eventCountAfter] <;>
    (try split) <;> simp [Bump16, bump16]

/-! ## Each branch of the server is an allowed step -/

/-- What `ServerStep` asks of every step besides its branch. -/
def Good (s : Server) (pdu : Bytes) (s' : Server) (out : Outcome) : Prop :=
  s'.WellFormed ∧ s'.caps = s.caps ∧ s'.openTransactions = s.openTransactions ∧
  s'.wrongStateFor = s.wrongStateFor ∧ CounterStep s pdu out s' ∧ LogStep s pdu out s'

theorem good_of {s : Server} {pdu : Bytes} {data : DataModel} {core : CommState} {out : Outcome}
    {k : Mark} (hw' : (finish s data core out k).WellFormed)
    (hm : MarkOk s pdu out (finish s data core out k) k) :
    Good s pdu (finish s data core out k) out :=
  ⟨hw', rfl, rfl, rfl, counterStep_of hm, logStep_of hm⟩

theorem refuse_good {s : Server} {pdu : Bytes} {out : Outcome} (hw : s.WellFormed)
    (hout : ∀ d, out ≠ .normal (.diagnostics d)) : Good s pdu (refuse s out).1 out :=
  good_of (finish_wf s s.data s.comm out .plain hw hw.2.1 rfl hw.2.2.1.eventCounter
      hw.2.2.1.diagnosticRegister (flagShown_same s hw)) (markOk_plain hout rfl)

theorem refuse_noAction (s : Server) (out : Outcome) : NoAction s (refuse s out).1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem readBitsReq_fc {d : Bytes} {mk : Nat → Nat → Request} {q : Request} {n : Nat}
    (hmk : ∀ a b, (mk a b).functionCode = n) (h : readBitsReq d mk = .ok q) : q.functionCode = n := by
  unfold readBitsReq at h; split at h <;> (try dsimp only at h)
  · split at h
    · cases h; exact hmk _ _
    · cases h
  · cases h
theorem readRegsReq_fc {d : Bytes} {mk : Nat → Nat → Request} {q : Request} {n : Nat}
    (hmk : ∀ a b, (mk a b).functionCode = n) (h : readRegsReq d mk = .ok q) : q.functionCode = n := by
  unfold readRegsReq at h; split at h <;> (try dsimp only at h)
  · split at h
    · cases h; exact hmk _ _
    · cases h
  · cases h
theorem fields_fc (fcb : Wire.Byte) (rest : Bytes) (req : Request)
    (hf : decodeRequestFields (fcb :: rest) = .ok req) : req.functionCode = fcb.val := by
  unfold decodeRequestFields at hf
  dsimp only at hf
  split at hf
  · cases hf
  split at hf
  · cases hf
  generalize hv : fcb.val = fc at hf ⊢
  split at hf
  · exact readBitsReq_fc (fun _ _ => rfl) hf
  · exact readBitsReq_fc (fun _ _ => rfl) hf
  · exact readRegsReq_fc (fun _ _ => rfl) hf
  · exact readRegsReq_fc (fun _ _ => rfl) hf
  all_goals
    repeat' (first | (cases hf; done) | split at hf)
  all_goals (cases hf; rfl)

/-- A decoded request's function code is its PDU's first byte ([APP] 4.1). -/
theorem functionCode_of_decode {fcb : Wire.Byte} {rest : Bytes} {req : Request}
    (h : decodeRequest (fcb :: rest) = .ok req) : req.functionCode = fcb.val := by
  unfold decodeRequest at h
  split at h
  · cases h
  · rename_i r hf
    split at h
    · cases h; exact fields_fc fcb rest _ hf
    · cases h

/-! ## Execution is an allowed step -/

theorem execute_generic (s : Server) (pdu : Bytes) (req : Request) (hw : s.WellFormed)
    (hdec : decodeRequest pdu = .ok req)
    (hfn : s.caps.supportsFunction req.functionCode = true) (hsub : ¬ SubUnsupported s.caps req)
    (ha : AddressOk s.data req) (hval : ValueOk s.data req)
    (hflo : req ≠ .diagnostics .forceListenOnly)
    (hr : ∀ cl, req ≠ .diagnostics (.restartCommunications cl))
    (hc : req ≠ .diagnostics .clearCountersAndDiagnosticRegister)
    (ho : req ≠ .diagnostics .clearOverrunCounterAndFlag) :
    let m' := execData s.data req
    let r := execReply s m' req
    let s' := finish s m' { s.comm with eventCounter := eventCountAfter s req } (.normal r) .plain
    Good s pdu s' (.normal r) ∧ Executes s req s' r ∧
      (s'.comm.listenOnly = s.comm.listenOnly ∧
        (s'.comm.busy = s.comm.busy ∧ s'.comm.diagnosticRegister = s.comm.diagnosticRegister) ∧
        s'.comm.asciiDelimiter = s.comm.asciiDelimiter ∧ s'.comm.overrunFlag = s.comm.overrunFlag ∧
        EventCounterRule s req s') ∧
      EncodesResponse req (.normal r) (encodeNormal r) := by
  intro m' r s'
  have hv := decodeRequest_valid hdec
  have hex := execData_ok s.caps s.data req hw.2.1 hv ha
  refine ⟨good_of (finish_wf _ _ _ _ _ hw hex.1 hex.2.2 (eventCountAfter_lt s req hw)
      hw.2.2.1.diagnosticRegister (flagShown_same s hw)) (markOk_request hdec hr hc ho rfl),
    executes_ok s s' req hw hv ha hflo rfl,
    ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, eventCounterRule_after s s' req rfl⟩,
    encodes_reply req hv r (wireReply_ok s req hw hv hfn hsub ha hval hflo)⟩

theorem execute_ok (s : Server) (pdu : Bytes) (req : Request) (hw : s.WellFormed)
    (hlo : s.comm.listenOnly = false) (hdec : decodeRequest pdu = .ok req)
    (hfn : s.caps.supportsFunction req.functionCode = true) (hsub : ¬ SubUnsupported s.caps req)
    (ha : AddressOk s.data req) (hval : ValueOk s.data req) :
    Good s pdu (execute s req).1 (execute s req).2 ∧
      ExecStep s req (execute s req).1 (execute s req).2 := by
  have hv := decodeRequest_valid hdec
  have hcw := hw.2.2.1
  -- the requests with no special effect on the communication state
  have gen := fun (hflo : req ≠ .diagnostics .forceListenOnly)
      (hr : ∀ cl, req ≠ .diagnostics (.restartCommunications cl))
      (hc : req ≠ .diagnostics .clearCountersAndDiagnosticRegister)
      (ho : req ≠ .diagnostics .clearOverrunCounterAndFlag) =>
    execute_generic s pdu req hw hdec hfn hsub ha hval hflo hr hc ho
  cases req
  case diagnostics dr =>
    cases dr
    case forceListenOnly =>
      refine ⟨good_of (finish_wf _ _ _ _ _ hw hw.2.1 rfl
          (eventCountAfter_lt s (.diagnostics .forceListenOnly) hw)
          hcw.diagnosticRegister (flagShown_same s hw)) ⟨?_, ?_, ?_⟩,
        Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl,
          eventCounterRule_after s _ _ rfl⟩)⟩
      · intro cl; exact ⟨(fun ⟨h, _⟩ => by rw [hdec] at h; cases h), fun h => nomatch h⟩
      · intro _; exact ⟨fun _ => rfl, fun _ => ⟨hlo, rfl⟩⟩
      · intro c
        refine ⟨?_, fun h => nomatch h⟩
        rintro (⟨cl, h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩) <;> rw [hdec] at h <;> cases h
    case restartCommunications cl =>
      have hwr := wireReply_ok s _ hw hv hfn hsub ha hval (fun h => nomatch h)
      refine ⟨good_of (finish_wf _ _ _ _ _ hw hw.2.1 rfl (show 0 < 65536 by decide)
          hcw.diagnosticRegister (flagShown_same s hw)) ⟨?_, ?_, ?_⟩,
        Or.inl ⟨_, rfl, executes_ok s _ _ hw hv ha (fun h => nomatch h) rfl,
          ⟨rfl, Or.inl rfl, Or.inl rfl, rfl, Or.inl rfl⟩, _, encodes_reply _ hv _ hwr⟩⟩
      · intro cl'
        refine ⟨fun ⟨h, _⟩ => ?_, fun h => ?_⟩
        · rw [hdec] at h; cases h; rfl
        · cases h; exact ⟨hdec, Or.inl rfl⟩
      · intro h; exact absurd rfl (h cl)
      · intro c; exact ⟨fun _ => rfl, fun _ => Or.inl ⟨cl, hdec, Or.inl rfl⟩⟩
    case clearCountersAndDiagnosticRegister =>
      have hwr := wireReply_ok s _ hw hv hfn hsub ha hval (fun h => nomatch h)
      have hbit : FlagShown s.caps ({ s.comm with
          diagnosticRegister := 0
          eventCounter := 0
          overrunFlag := (if s.caps.overrunFlagBit.isSome then false else s.comm.overrunFlag) }) := by
        unfold FlagShown
        cases s.caps.overrunFlagBit <;> simp
      refine ⟨good_of (finish_wf _ _ _ _ _ hw hw.2.1 rfl (show 0 < 65536 by decide)
          (show 0 < 65536 by decide) hbit) ⟨?_, ?_, ?_⟩,
        Or.inl ⟨_, rfl, executes_ok s _ _ hw hv ha (fun h => nomatch h) rfl,
          ⟨rfl, rfl, rfl, rfl, Or.inl rfl, ?_⟩, _, encodes_reply _ hv _ hwr⟩⟩
      · intro cl
        exact ⟨(fun ⟨h, _⟩ => by rw [hdec] at h; cases h), fun h => nomatch h⟩
      · intro _
        exact ⟨(fun ⟨h1, h2⟩ => by simp only [finish] at h2; rw [h1] at h2; cases h2),
          fun h => nomatch h⟩
      · intro c; exact ⟨fun _ => rfl, fun _ => Or.inr (Or.inl ⟨hdec, rfl⟩)⟩
      · show (if s.caps.overrunFlagBit.isSome then _ else _)
        cases hb : s.caps.overrunFlagBit <;> simp [execute, finish, hb]
    case clearOverrunCounterAndFlag =>
      have hwr := wireReply_ok s _ hw hv hfn hsub ha hval (fun h => nomatch h)
      have hreg : overrunClearedRegister s.caps s.comm.diagnosticRegister < 65536 := by
        unfold overrunClearedRegister
        split
        · exact hcw.diagnosticRegister
        · exact Nat.lt_of_le_of_lt (clearBit16_le _ _) hcw.diagnosticRegister
      have hbit : FlagShown s.caps { s.comm with
          diagnosticRegister := overrunClearedRegister s.caps s.comm.diagnosticRegister,
          overrunFlag := false, eventCounter := eventCountAfter s
            (.diagnostics .clearOverrunCounterAndFlag) } := by
        unfold FlagShown
        cases hb : s.caps.overrunFlagBit with
        | none => trivial
        | some i =>
          simp only [overrunClearedRegister, hb, Bool.false_eq_true, ↓reduceIte]
          exact clearBit16_bit _ _
      refine ⟨good_of (finish_wf _ _ _ _ _ hw hw.2.1 rfl
          (eventCountAfter_lt s (.diagnostics .clearOverrunCounterAndFlag) hw) hreg hbit)
          ⟨?_, ?_, ?_⟩,
        Or.inl ⟨_, rfl, executes_ok s _ _ hw hv ha (fun h => nomatch h) rfl,
          ⟨rfl, rfl, rfl, rfl, rfl, eventCounterRule_after s _ _ rfl⟩, _, encodes_reply _ hv _ hwr⟩⟩
      · intro cl
        exact ⟨(fun ⟨h, _⟩ => by rw [hdec] at h; cases h), fun h => nomatch h⟩
      · intro _
        exact ⟨(fun ⟨h1, h2⟩ => by simp only [finish] at h2; rw [h1] at h2; cases h2),
          fun h => nomatch h⟩
      · intro c
        refine ⟨?_, fun h => ?_⟩
        · rintro (⟨cl, h, -⟩ | ⟨h, -⟩ | ⟨hc, -, -⟩)
          · rw [hdec] at h; cases h
          · rw [hdec] at h; cases h
          · simp [Mark.clears, hc]
        · simp only [Mark.clears, beq_iff_eq] at h
          exact Or.inr (Or.inr ⟨h, hdec, rfl⟩)
    case changeAsciiInputDelimiter ch =>
      have hwr := wireReply_ok s _ hw hv hfn hsub ha hval (fun h => nomatch h)
      refine ⟨good_of (finish_wf _ _ _ _ _ hw hw.2.1 rfl
          (eventCountAfter_lt s (.diagnostics (.changeAsciiInputDelimiter ch)) hw)
          hcw.diagnosticRegister (flagShown_same s hw))
          (markOk_request hdec (fun _ h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) rfl),
        Or.inl ⟨_, rfl, executes_ok s _ _ hw hv ha (fun h => nomatch h) rfl,
          ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, eventCounterRule_after s _ _ rfl⟩, _, encodes_reply _ hv _ hwr⟩⟩
    all_goals
      obtain ⟨hg, he, hce, hen⟩ := gen (fun h => nomatch h) (fun _ h => nomatch h)
        (fun h => nomatch h) (fun h => nomatch h)
      exact ⟨hg, Or.inl ⟨_, rfl, he, hce, _, hen⟩⟩
  case other fc d =>
    obtain ⟨hg, -, hce, hen⟩ := gen (fun h => nomatch h) (fun _ h => nomatch h)
      (fun h => nomatch h) (fun h => nomatch h)
    exact ⟨hg, hce.1, hce.2.2.1, hce.2.2.2.1, ⟨_, hen⟩, hce.2.2.2.2⟩
  case canopenGeneralReference d =>
    obtain ⟨hg, -, hce, hen⟩ := gen (fun h => nomatch h) (fun _ h => nomatch h)
      (fun h => nomatch h) (fun h => nomatch h)
    exact ⟨hg, hce.1, hce.2.2.1, hce.2.2.2.1, ⟨_, hen⟩, hce.2.2.2.2⟩
  all_goals
    obtain ⟨hg, he, hce, hen⟩ := gen (fun h => nomatch h) (fun _ h => nomatch h)
      (fun h => nomatch h) (fun h => nomatch h)
    exact ⟨hg, Or.inl ⟨_, rfl, he, hce, _, hen⟩⟩

theorem not_normal_exception (x : ExceptionCode) : ∀ d, Outcome.exception x ≠ .normal (.diagnostics d) :=
  fun _ h => nomatch h

theorem not_normal_silent : ∀ d, Outcome.silent ≠ .normal (.diagnostics d) := fun _ h => nomatch h

theorem request_ok (s : Server) (pdu : Bytes) (req : Request) (hw : s.WellFormed)
    (hlo : s.comm.listenOnly = false) (hdec : decodeRequest pdu = .ok req)
    (hfn : s.caps.supportsFunction req.functionCode = true) :
    Good s pdu (request s req).1 (request s req).2 ∧
      RequestStep s req (request s req).1 (request s req).2 := by
  unfold request
  by_cases h1 : SubUnsupported s.caps req
  · simp only [h1, ↓reduceIte]
    exact ⟨refuse_good hw (not_normal_exception _), Or.inl ⟨h1, rfl, refuse_noAction _ _⟩⟩
  by_cases h2 : AddressOk s.data req
  · by_cases h3 : ValueOk s.data req
    · simp only [h1, h2, h3, not_true_eq_false, ↓reduceIte]
      have := execute_ok s pdu req hw hlo hdec hfn h1 h2 h3
      exact ⟨this.1, Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, this.2⟩))⟩
    · simp only [h1, h2, h3, not_true_eq_false, not_false_eq_true, ↓reduceIte]
      exact ⟨refuse_good hw (not_normal_exception _),
        Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, rfl, refuse_noAction _ _⟩))⟩
  · simp only [h1, h2, not_false_eq_true, ↓reduceIte]
    exact ⟨refuse_good hw (not_normal_exception _), Or.inr (Or.inl ⟨h1, h2, rfl, refuse_noAction _ _⟩)⟩

theorem regular_ok (s : Server) (pdu : Bytes) (hw : s.WellFormed) (hlo : s.comm.listenOnly = false) :
    Good s pdu (regular s pdu).1 (regular s pdu).2 ∧
      RegularStep s pdu (regular s pdu).1 (regular s pdu).2 := by
  cases pdu with
  | nil => exact ⟨refuse_good hw not_normal_silent, rfl, refuse_noAction _ _⟩
  | cons fcb rest =>
    unfold regular RegularStep
    dsimp only
    split_ifs with h1 h2 h3 h4
    · exact ⟨refuse_good hw not_normal_silent, rfl, refuse_noAction _ _⟩
    · exact ⟨refuse_good hw (not_normal_exception _), rfl, refuse_noAction _ _⟩
    · exact ⟨refuse_good hw (not_normal_exception _), rfl, refuse_noAction _ _⟩
    · exact ⟨refuse_good hw (not_normal_exception _), rfl, refuse_noAction _ _⟩
    · cases hdec : decodeRequest (fcb :: rest) with
      | error e =>
        simp only
        by_cases hu : e.unanswered = true
        · simp only [hu, ↓reduceIte]
          exact ⟨refuse_good hw not_normal_silent, refuse_noAction _ _, rfl⟩
        · simp only [hu, Bool.false_eq_true, ↓reduceIte]
          exact ⟨refuse_good hw (not_normal_exception _), refuse_noAction _ _,
            _, errorException_raises _ _ e (by simpa using hu), rfl⟩
      | ok req =>
        simp only
        have hfn : s.caps.supportsFunction req.functionCode = true := by
          rw [functionCode_of_decode hdec]
          simp only [not_or, Bool.not_eq_false] at h4
          exact h4.1
        exact request_ok s _ req hw hlo hdec hfn

/-- `serve` from a well-formed server is a step the server rules allow,
for every PDU: the rules are satisfiable by a server that executes every
request, and no well-formed server state is stuck. -/
theorem serve_step (s : Server) (pdu : Bytes) (hw : s.WellFormed) :
    ServerStep s pdu (serve s pdu).1 (serve s pdu).2 := by
  have hcw := hw.2.2.1
  unfold serve
  by_cases hlo : s.comm.listenOnly = true
  · simp only [hlo, ↓reduceIte]
    split
    · rename_i cl hdec
      split
      · rename_i hsup
        have hm : MarkOk s pdu .silent (finish s s.data { s.comm with listenOnly := false, eventCounter := 0 }
            .silent (.restart cl)) (.restart cl) := by
          refine ⟨fun cl' => ⟨fun ⟨h, _⟩ => ?_, fun h => ?_⟩, fun h => absurd rfl (h cl),
            fun c => ⟨fun _ => rfl, fun _ => Or.inl ⟨cl, hdec, Or.inr ⟨hlo, rfl⟩⟩⟩⟩
          · rw [hdec] at h; cases h; rfl
          · cases h; exact ⟨hdec, Or.inr ⟨hlo, rfl⟩⟩
        have hg := good_of (finish_wf s s.data ({ s.comm with listenOnly := false, eventCounter := 0 })
          .silent (.restart cl) hw hw.2.1 rfl
          (show 0 < 65536 by decide) hcw.diagnosticRegister (flagShown_same s hw)) hm
        refine ⟨hw, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2, ?_⟩
        simp only [hlo, ↓reduceIte, ListenOnlyStep, hdec, hsup, and_self]
        simp [finish, RestartComm]
      · rename_i hsup
        have hg := refuse_good (pdu := pdu) hw not_normal_silent
        refine ⟨hw, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2, ?_⟩
        simp only [hlo, ↓reduceIte, ListenOnlyStep, hdec, hsup]
        exact ⟨rfl, refuse_noAction _ _⟩
    · rename_i hnot
      have hg := refuse_good (pdu := pdu) hw not_normal_silent
      refine ⟨hw, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2, ?_⟩
      simp only [hlo, ↓reduceIte, ListenOnlyStep]
      exact ⟨rfl, refuse_noAction _ _⟩
  · have hlo' : s.comm.listenOnly = false := by simpa using hlo
    simp only [hlo, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hb
    · have hg := refuse_good (pdu := pdu) hw (not_normal_exception .serverDeviceBusy)
      refine ⟨hw, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2, ?_⟩
      simp only [hlo', Bool.false_eq_true, ↓reduceIte]
      split_ifs
      exact ⟨rfl, refuse_noAction _ _⟩
    · have hr := regular_ok s pdu hw hlo'
      refine ⟨hw, hr.1.1, hr.1.2.1, hr.1.2.2.1, hr.1.2.2.2.1, hr.1.2.2.2.2.1, hr.1.2.2.2.2.2, ?_⟩
      simp only [hlo', Bool.false_eq_true, ↓reduceIte]
      split_ifs
      exact Or.inr hr.2

#print axioms serve_step

/-! ## The do-nothing server does not meet the rules -/

theorem decode_unanswered {fcb : Wire.Byte} {rest : Bytes} {e : RequestError}
    (h : decodeRequest (fcb :: rest) = .error e) (hl : (fcb :: rest).length ≤ maxPduLength) :
    e.unanswered = false := by
  unfold decodeRequest at h
  split at h
  · rename_i e' hf
    cases h
    unfold decodeRequestFields at hf
    dsimp only at hf
    split at hf
    · omega
    split at hf
    · cases hf; rfl
    all_goals
      repeat' (first | split at hf | (dsimp only at hf; split at hf) | (unfold readBitsReq at hf) | (unfold readRegsReq at hf))
    all_goals (first | (cases hf; rfl) | cases hf)
  · split at h
    · cases h
    · cases h; rfl

theorem execStep_silent {s s' : Server} {req : Request} (h : ExecStep s req s' .silent) :
    req = .diagnostics .forceListenOnly := by
  unfold ExecStep at h
  cases req
  case other => exact absurd h.2.2.2 id
  case canopenGeneralReference => exact absurd h.2.2.2 id
  case diagnostics d =>
    cases d
    case forceListenOnly => rfl
    all_goals
      rcases h with ⟨r, hr, -⟩ | ⟨hq, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨-, hx, -⟩
      all_goals first | cases hr | cases hq | cases hx
  all_goals
    rcases h with ⟨r, hr, -⟩ | ⟨hq, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨-, hx, -⟩
    all_goals first | cases hr | cases hq | cases hx

/-- A server is silent only in Listen Only Mode, for a PDU the MBAP check
discards (empty or over 253 bytes), or for Force Listen Only Mode ([APP]
6.8.1, 7; [TCP] 4.4.2.2): every other request gets a normal or an
exception response. -/
theorem serverStep_silent {s s' : Server} {pdu : Bytes} (h : ServerStep s pdu s' .silent) :
    s.comm.listenOnly = true ∨ pdu = [] ∨ maxPduLength < pdu.length ∨
      decodeRequest pdu = .ok (.diagnostics .forceListenOnly) := by
  obtain ⟨-, -, -, -, -, -, -, h⟩ := h
  by_cases hlo : s.comm.listenOnly = true
  · exact Or.inl hlo
  simp only [hlo, Bool.false_eq_true, ↓reduceIte] at h
  split_ifs at h with hb
  · cases h.1
  rcases h with ⟨-, -, -, hg, -⟩ | h
  · rcases hg with hg | hg <;> cases hg
  cases pdu with
  | nil => exact Or.inr (Or.inl rfl)
  | cons fcb rest =>
    unfold RegularStep at h
    dsimp only at h
    split_ifs at h with h1 h2 h3 h4
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · cases h.1
    · cases h.1
    · cases h.1
    · cases hdec : decodeRequest (fcb :: rest) with
      | error e =>
        rw [hdec] at h
        have hu := decode_unanswered hdec (by omega)
        simp only [hu, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨-, x, -, hx⟩ := h
        cases hx
      | ok req =>
        rw [hdec] at h
        rcases h with ⟨-, hx, -⟩ | ⟨-, -, hx, -⟩ | ⟨-, -, -, hx, -⟩ | ⟨-, -, -, he⟩
        · cases hx
        · cases hx
        · cases hx
        · exact Or.inr (Or.inr (Or.inr (by rw [execStep_silent he])))

/-! ## A concrete device -/

set_option maxRecDepth 100000

/-- A small device: eight coils, inputs and registers, one file of four
records, a FIFO queue, and the three basic identification objects. -/
def demoData : DataModel where
  discreteInputs := fun a => if a < 8 then some false else none
  coils := fun a => if a < 8 then some false else none
  inputRegisters := fun a => if a < 8 then some 7 else none
  holdingRegisters := fun a => if a < 8 then some 42 else none
  fileRecords := fun f r => if f = 1 ∧ r < 4 then some 0 else none
  fifoQueues := fun p => if p = 0 then some [1, 2] else none
  exceptionStatus := 0
  serverIdData := [0x01, 0xFF]
  deviceObjects := fun i =>
    if i = 0 then some [0x41] else if i = 1 then some [0x42] else if i = 2 then some [0x43] else none
  conformity := { level := 1, individual := true }

def demoServer : Server where
  caps :=
    { supportsFunction := fun _ => true, supportsDiag := fun _ => true, supportsMei := fun _ => true,
      overlay := fun _ _ => False, isGateway := false, isPoll := fun _ => false,
      isProgram := fun _ => false, overrunFlagBit := none, maxServerTransactions := 1 }
  data := demoData
  comm :=
    { listenOnly := false, busy := false, eventCounter := 0, diagnosticRegister := 0,
      counters := fun _ => 0, eventLog := [], asciiDelimiter := 0x0A, overrunFlag := false }
  openTransactions := 0
  wrongStateFor := fun _ => false

theorem demoData_wf : demoData.WellFormed where
  inputRegs := by intro a v h; simp only [demoData] at h; split at h <;> simp_all
  holdingRegs := by intro a v h; simp only [demoData] at h; split at h <;> simp_all
  fileRegs := by intro f r v h; simp only [demoData] at h; split at h <;> simp_all
  fileRange := by intro f r h; simp only [demoData] at h; split at h <;> simp_all; omega
  fifoRegs := by
    intro p q h v hv; simp only [demoData] at h
    split at h
    · cases h; simp at hv; omega
    · cases h
  serverId := ⟨[0x01], 0xFF, [], by simp, Or.inr rfl, rfl⟩
  serverIdSize := by decide
  objectIds := by
    intro i h; simp only [demoData] at h
    split at h
    · subst_vars; decide
    · split at h
      · subst_vars; decide
      · split at h
        · subst_vars; decide
        · simp at h
  ascii := by
    intro i v _ h; simp only [demoData] at h
    split at h
    · cases h; decide
    · split at h
      · cases h; decide
      · split at h
        · cases h; decide
        · cases h
  objectSize := by
    intro i v h; simp only [demoData] at h
    split at h
    · cases h; decide
    · split at h
      · cases h; decide
      · split at h
        · cases h; decide
        · cases h
  conformityLevel := by decide
  objectLevel := by
    intro i h; simp only [demoData] at h
    split at h
    · subst_vars; decide
    · split at h
      · subst_vars; decide
      · split at h
        · subst_vars; decide
        · simp at h
  objectOrderDistinct := List.nodup_range
  objectOrderStart := rfl
  objectOrderComplete := by
    intro i h; simp only [demoData] at h
    simp only [demoData, List.mem_range]
    split at h
    · omega
    · split at h
      · omega
      · split at h
        · omega
        · simp at h

theorem demoServer_initial : ServerInitial demoServer := by
  refine ⟨⟨⟨by decide, by decide⟩, demoData_wf, ⟨by decide, by decide, fun _ => by simp [demoServer], by decide⟩,
    by decide, ?_, trivial⟩, rfl, rfl, fun _ => rfl, rfl⟩
  intro _ i hi
  show (demoData.deviceObjects i).isSome
  simp only [demoData]
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> rfl

/-- The device answers Read Holding Registers with the register's value
([APP] 6.3). -/
example : (serve demoServer [0x03, 0x00, 0x00, 0x00, 0x01]).2 =
    .normal (.readHoldingRegisters [42]) := by rfl

/-- It writes a register and the write is in the data ([APP] 6.6). -/
example : (serve demoServer [0x06, 0x00, 0x02, 0x00, 0x07]).1.data.holdingRegisters 2 = some 7 := by
  rfl

/-- It refuses a register it does not have with 02 ([APP] 6.3, figure 14). -/
example : (serve demoServer [0x03, 0x00, 0x08, 0x00, 0x01]).2 = .exception .illegalDataAddress := by
  rfl

/-- The do-nothing server, which keeps its state and never answers, does
not meet the rules for a read request ([APP] 7). -/
theorem silent_server_fails (s' : Server) :
    ¬ ServerStep demoServer [0x03, 0x00, 0x00, 0x00, 0x01] s' .silent := by
  intro h
  rcases serverStep_silent h with h | h | h | h
  · cases h
  · cases h
  · simp [maxPduLength] at h
  · cases h

#print axioms silent_server_fails

end Modbus.Witness
