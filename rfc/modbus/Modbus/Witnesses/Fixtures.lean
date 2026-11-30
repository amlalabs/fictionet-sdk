import Modbus.Facts.Server
import WirePrelude

section

namespace Modbus
scoped instance (n : Nat) : OfNat Byte n := ⟨Wire.byte n⟩
set_option maxRecDepth 100000
/- Modbus text (verbatim):
  None: this definition states no rule of the documents (example data of [APP] 6.21).
-/
def exampleCompany : Bytes := "Company identification".toUTF8.data.toList.map (Wire.byte ∘ UInt8.toNat)
/- Modbus text (verbatim):
  None: this definition states no rule of the documents (example data of [APP] 6.21).
-/
def exampleProduct : Bytes := "Product code XX".toUTF8.data.toList.map (Wire.byte ∘ UInt8.toNat)
/- Modbus text (verbatim):
  None: this definition states no rule of the documents (example data of [APP] 6.21).
-/
def exampleLongProduct : Bytes := "Product code XXXXXXXXXXXXXXXX".toUTF8.data.toList.map (Wire.byte ∘ UInt8.toNat)
/- Modbus text (verbatim):
  None: this definition states no rule of the documents (example data of [APP] 6.21).
-/
def exampleRevision : Bytes := "V2.11".toUTF8.data.toList.map (Wire.byte ∘ UInt8.toNat)

-- The single-response table prints length 0D for a 15-byte product string.
end Modbus

end

section

namespace Modbus
set_option maxRecDepth 100000
/- Modbus text (verbatim):
  None: this definition states no rule of the documents (example ADU of [TCP] 4.4.1.2).
-/
def exampleRequestAdu : Adu := ⟨0x1501, 0, 0xFF, [3, 0, 4, 0, 1]⟩
/- Modbus text (verbatim):
  None: this definition states no rule of the documents (example ADU).
-/
def exampleResponseAdu : Adu := ⟨0x1501, 0, 0xFF, [3, 2, 0, 42]⟩

/- Modbus text (verbatim):
  None: this definition states no rule of the documents (example actions).
-/
def exampleBadClientActions : List ClientAction :=
  [.positive 0x1501 (.normal (.readHoldingRegisters [43]))]

end Modbus

end

section

set_option autoImplicit false
namespace Modbus.Witness
open Modbus Modbus.RoundTrip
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

set_option maxRecDepth 100000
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

theorem demoServer_initial : ServerInitial demoServer := by
  refine ⟨⟨⟨by decide, by decide⟩, demoData_wf, ⟨by decide, by decide, fun _ => by simp [demoServer], by decide⟩,
    by decide, ?_, trivial⟩, rfl, rfl, fun _ => rfl, rfl⟩
  intro _ i hi
  show (demoData.deviceObjects i).isSome
  simp only [demoData]
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> rfl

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

end Modbus.Witness

end

section

set_option autoImplicit false

/-!
# The server over TCP, and the uniqueness of the wire forms

* Never stuck at the MBAP layer: every well-formed server has an allowed
  step for every ADU (`serverAdu_total`) and for everything `decodeFrame`
  finds at the head of its stream (`serverFrame_total`). A response ADU is
  sent whenever the server's step answers ([TCP] 4.4.2.5).
* Do-nothing: the server that sends no response ADU does not meet the rules
  for a read request (`silent_adu_fails`).
* Wire format, one meaning: a PDU encodes one request
  (`encodesRequest_unique`), a valid request has one canonical encoding
  (`encodeRequest_injective`), a response PDU has one meaning for the
  request it answers (`encodesResponse_unique`), and a well-formed ADU has
  one encoding (`encodeAdu_injective`). Encoding then decoding gives back
  the message, and the decoder accepts exactly the well-formed messages:
  `decodeRequest_encode`, `decodeRequest_valid` (`ModbusRoundTrip`),
  `encodes_reply`, `encodes_exception` (`ModbusReplyRoundTrip`),
  `decodeFrame_encodeAdu`, `decodeFrame_adu` (`ModbusProtoSpec`).
-/

namespace Modbus.Witness

open Modbus Modbus.RoundTrip

/-- A normal response the server rules allow has bytes that the client's
reader accepts as that response to the decoded request ([APP] 4.1, 6;
[TCP] 4.4.2.5). -/
theorem execStep_normal {s s' : Server} {req : Request} {r : NormalResponse}
    (h : ExecStep s req s' (.normal r)) : ∃ b, EncodesResponse req (.normal r) b := by
  unfold ExecStep at h
  cases req
  case other => exact h.2.2.2.1
  case canopenGeneralReference => exact h.2.2.2.1
  case diagnostics d =>
    cases d
    all_goals
      rcases h with ⟨r', hr, -, -, b, hb⟩ | ⟨-, ho, -⟩ | ⟨ho, -⟩ | ⟨ho, -⟩ | ⟨-, ho, -⟩
      · cases hr; exact ⟨b, hb⟩
      all_goals cases ho
  all_goals
    rcases h with ⟨r', hr, -, -, b, hb⟩ | ⟨-, ho, -⟩ | ⟨ho, -⟩ | ⟨ho, -⟩ | ⟨-, ho, -⟩
    · cases hr; exact ⟨b, hb⟩
    all_goals cases ho

theorem serverStep_normal {s s' : Server} {pdu : Bytes} {r : NormalResponse}
    (h : ServerStep s pdu s' (.normal r)) :
    ∃ q b, decodeRequest pdu = .ok q ∧ EncodesResponse q (.normal r) b := by
  obtain ⟨-, -, -, -, -, -, -, h⟩ := h
  split_ifs at h with hlo hb
  · exact absurd h.1 (fun e => nomatch e)
  · cases h.1
  rcases h with ⟨-, -, -, hg, -⟩ | h
  · rcases hg with hg | hg <;> cases hg
  cases pdu with
  | nil => cases h.1
  | cons fcb rest =>
    unfold RegularStep at h
    dsimp only at h
    split_ifs at h with h1 h2 h3 h4
    · cases h.1
    · cases h.1
    · cases h.1
    · cases h.1
    · cases hdec : decodeRequest (fcb :: rest) with
      | error e =>
        rw [hdec] at h
        obtain ⟨-, h⟩ := h
        split_ifs at h
        simp at h
      | ok req =>
        rw [hdec] at h
        rcases h with ⟨-, hx, -⟩ | ⟨-, -, hx, -⟩ | ⟨-, -, -, hx, -⟩ | ⟨-, -, -, he⟩
        · cases hx
        · cases hx
        · cases hx
        · obtain ⟨b, hb⟩ := execStep_normal he
          exact ⟨req, b, rfl, hb⟩

/-- The response ADU for an outcome, given the response PDU bytes. -/
def responseAdu (req : Adu) (out : Outcome) (b : Bytes) : Option Adu :=
  match out, req.pdu with
  | .silent, _ => none
  | .exception c, fcb :: _ =>
      some { transactionId := req.transactionId, protocolId := 0, unitId := req.unitId,
             pdu := [exceptionFcByte fcb, c.toByte] }
  | .exception _, [] => none
  | .normal _, _ =>
      some { transactionId := req.transactionId, protocolId := 0, unitId := req.unitId, pdu := b }

/-- Every well-formed server has an allowed step for every request ADU,
with a response ADU whenever its step answers ([TCP] 4.4.2.2, 4.4.2.5). -/
theorem serverAdu_total (s : Server) (a : Adu) (hw : s.WellFormed) :
    ∃ s' rsp, ServerAduStep s a s' rsp := by
  by_cases hd : ¬ a.WellFormed ∨ a.protocolId ≠ 0 ∨ (s.caps.isGateway = true ∧ a.unitId = 0xFF)
  · exact ⟨s, none, hw, hw, by simp [hd]⟩
  · have hstep := serve_step s a.pdu hw
    have haw : a.WellFormed := by by_contra h; exact hd (Or.inl h)
    refine ⟨(serve s a.pdu).1, ?_⟩
    generalize hout : (serve s a.pdu).2 = out at hstep
    cases out with
    | silent =>
      exact ⟨none, hw, hstep.2.1, by simp only [hd, ↓reduceIte]; exact ⟨_, hstep, by simp [ResponseAdu, haw]⟩⟩
    | exception c =>
      obtain ⟨fcb, rest, hp⟩ : ∃ fcb rest, a.pdu = fcb :: rest := by
        cases hq : a.pdu with
        | nil => have := haw.2.2.1; rw [hq] at this; simp at this
        | cons fcb rest => exact ⟨fcb, rest, rfl⟩
      exact ⟨_, hw, hstep.2.1, by
        simp only [hd, ↓reduceIte]
        exact ⟨_, hstep, haw, fcb, rest, hp, rfl⟩⟩
    | normal r =>
      obtain ⟨q, b, hq, hb⟩ := serverStep_normal hstep
      exact ⟨_, hw, hstep.2.1, by
        simp only [hd, ↓reduceIte]
        exact ⟨_, hstep, haw, q, b, hq, hb, rfl⟩⟩

/-- Every well-formed server has an allowed step for whatever is at the
head of its receive stream ([TCP] 3.1.2, figure 16). -/
theorem serverFrame_total (s : Server) (bs : Bytes) (hw : s.WellFormed) :
    ∃ s' rsp, ServerFrameStep s (decodeFrame bs) s' rsp := by
  cases hf : decodeFrame bs with
  | needMore => exact ⟨s, none, hw, hw, rfl, rfl⟩
  | error e => exact ⟨s, none, hw, hw, rfl, rfl⟩
  | adu a rest =>
    obtain ⟨s', rsp, h⟩ := serverAdu_total s a hw
    exact ⟨s', rsp, hw, h.2.1, h⟩

/-- The server that sends no response ADU does not meet the rules for a
read request ([APP] 7, [TCP] 4.4.2.5). -/
theorem silent_adu_fails (s' : Server) :
    ¬ ServerAduStep demoServer ⟨1, 0, 0xFF, [0x03, 0x00, 0x00, 0x00, 0x01]⟩ s' none := by
  intro h
  obtain ⟨-, -, h⟩ := h
  obtain ⟨out, hstep, -, hr⟩ := h
  cases out with
  | silent => exact silent_server_fails s' hstep
  | exception c => obtain ⟨_, _, _, hc⟩ := hr; cases hc
  | normal r => obtain ⟨_, _, _, _, hc⟩ := hr; cases hc

/-! ## Wire forms have one meaning -/

/-- A PDU encodes at most one request ([APP] 4.1, 6). -/
theorem encodesRequest_unique {q q' : Request} {pdu : Bytes} (h : EncodesRequest q pdu)
    (h' : EncodesRequest q' pdu) : q = q' := by
  unfold EncodesRequest at h h'
  rw [h] at h'
  cases h'
  rfl

end Modbus.Witness

end

section

set_option autoImplicit false

/-!
# The client rules: a client that meets them, and its transactions end

`act` is a concrete Modbus TCP client written from [TCP] 4.4.1 (figures 11
and 12) and 4.2.1: on a user demand it builds the request ADU with a fresh
Transaction Identifier and sends it, on a response it confirms the pending
transaction positively or negatively, on a timer it retries or gives up,
on a send error it gives up, and it accepts the server's close.

* `Inv` holds in every state the rules reach (`inv_initial`, `inv_step`).
* Never stuck: from every such state, every event has a step the rules
  allow (`act_step`); for a user demand the request is one the user
  application can make, which [TCP] 4.4.1.2 puts on it ("The user
  application that initiates the demand has to provide all required
  information which enables the Client to encode the request").
* Do-nothing: a client that sends nothing on a demand, or confirms nothing
  on a response to a pending transaction, does not meet the rules
  (`demand_acts`, `response_acts`).
* Liveness: [APP] 7 and [TCP] 4.4.1.1 promise that a request ends with a
  confirmation ("The client program will eventually process a timeout
  condition for the request"). Under timers that fire while a transaction
  is pending, every run without new demands empties the pending list
  (`drains`), and every transaction that leaves it is confirmed or retried
  (`step_confirms`). `drains_example` is a run that meets the premises.
-/

namespace Modbus.ClientWitness

open Modbus Modbus.RoundTrip

set_option maxRecDepth 100000

/-! ## What a positive Read Device Identification confirmation says -/

theorem decodeDiagResponse_diag {d : DiagRequest} {sub : Nat} {data : Bytes} {r : NormalResponse}
    (h : decodeDiagResponse d sub data = .ok r) : ∃ x, r = .diagnostics x := by
  cases d <;> unfold decodeDiagResponse at h <;> simp only at h <;> split_ifs at h <;>
    (try (repeat' split at h)) <;> cases h <;> exact ⟨_, rfl⟩

theorem decodeNormal_devId {req : Request} {pdu d : Bytes} {dr : DevIdResponse}
    (h : decodeNormal req pdu d = .ok (.readDeviceIdentification dr)) :
    ∃ obj, req = .readDeviceIdentification dr.code obj ∧
      (dr.code ≠ .specific → dr.objects ≠ [] ∧
        (dr.objects.head?.map Prod.fst = some obj ∨ (2 < obj ∧ dr.objects.head?.map Prod.fst = some 0))) := by
  cases req
  case readDeviceIdentification code obj =>
    refine ⟨obj, ?_⟩
    simp only [decodeNormal] at h
    split at h
    · split_ifs at h with h1 h2 h3 h4
      all_goals (split at h <;> try cases h)
      all_goals (split_ifs at h with h10 h11 h12 h13 h14; try cases h)
      refine ⟨rfl, fun hc => ?_⟩
      by_contra hn
      exact h13 ⟨hc, fun hh => hn ⟨hh.1, hh.2.2.1⟩⟩
    · cases h
  case diagnostics dq =>
    simp only [decodeNormal] at h
    split at h
    · obtain ⟨x, hx⟩ := decodeDiagResponse_diag h; cases hx
    · cases h
  all_goals
    simp only [decodeNormal] at h
    repeat' split at h
    all_goals cases h

theorem decodeResponse_normal_inv {req : Request} {pdu : Bytes} {w : NormalResponse}
    (h : decodeResponse req pdu = .ok (.normal w)) :
    ∃ fcb d, pdu = fcb :: d ∧ decodeNormal req pdu d = .ok w := by
  cases pdu with
  | nil => simp only [decodeResponse] at h; split at h <;> split_ifs at h
  | cons fcb d =>
    refine ⟨fcb, d, rfl, ?_⟩
    simp only [decodeResponse] at h
    split_ifs at h
    · cases hn : decodeNormal req (fcb :: d) d with
      | error e => rw [hn] at h; cases h
      | ok w' => rw [hn] at h; cases h; rfl
    · split at h
      · split at h
        · split at h <;> cases h
        · cases h
      · cases h

theorem decodeResponse_devId {req : Request} {pdu : Bytes} {dr : DevIdResponse}
    (h : decodeResponse req pdu = .ok (.normal (.readDeviceIdentification dr))) :
    ∃ obj, req = .readDeviceIdentification dr.code obj ∧
      (dr.code ≠ .specific → dr.objects ≠ [] ∧
        (dr.objects.head?.map Prod.fst = some obj ∨ (2 < obj ∧ dr.objects.head?.map Prod.fst = some 0))) := by
  obtain ⟨_, _, _, hn⟩ := decodeResponse_normal_inv h
  exact decodeNormal_devId hn

theorem clientReceive_spec {pending : List Txn} {a : Adu} {t : Txn} {cf : Confirmation}
    (h : clientReceive pending a = .confirmation t cf) :
    t ∈ pending ∧ t.tid = a.transactionId ∧ ∀ r, cf = .positive r → decodeResponse t.req a.pdu = .ok r := by
  unfold clientReceive at h
  split at h
  · cases h
  · rename_i t' hf
    have hm := List.mem_of_find?_eq_some hf
    have ht := List.find?_some hf
    simp only [decide_eq_true_eq] at ht
    have conf : ∀ r, confirm t'.req a.pdu = .positive r → decodeResponse t'.req a.pdu = .ok r := by
      intro r hr
      unfold confirm at hr
      split at hr
      · cases hr; assumption
      · cases hr
    repeat' split at h
    all_goals
      cases h
      first | exact ⟨hm, ht, fun r hr => by cases hr⟩ | exact ⟨hm, ht, conf⟩

theorem receive_spec {c : Client} {a : Adu} {t : Txn} {cf : Confirmation}
    (h : c.receive a = .confirmation t cf) :
    t ∈ c.pending ∧ t.tid = a.transactionId ∧
      ∀ r, cf = .positive r → decodeResponse t.req a.pdu = .ok r ∧
        ∀ dr, r = .normal (.readDeviceIdentification dr) → dr.code ≠ .specific →
          DevIdStreamOk (c.deviceIdReceived t dr) dr = true := by
  unfold Client.receive at h
  cases hc : clientReceive c.pending a with
  | discard => rw [hc] at h; cases h
  | confirmation t' cf' =>
    obtain ⟨hm, ht, hd⟩ := clientReceive_spec hc
    rw [hc] at h
    split at h
    · rename_i t'' dr heq
      cases heq
      dsimp only at h
      split_ifs at h with hk
      · cases h; exact ⟨hm, ht, fun r hr => by cases hr⟩
      · cases h
        refine ⟨hm, ht, fun r hr => ?_⟩
        cases hr
        refine ⟨hd _ rfl, fun dr' hdr hcode => ?_⟩
        cases hdr
        by_contra hn
        exact hk ⟨hcode, by simpa using hn⟩
    · rename_i hres
      cases h
      refine ⟨hm, ht, fun r hr => ⟨hd r hr, fun dr hdr _ => ?_⟩⟩
      subst hr; subst hdr
      exact absurd rfl (hres t dr)

/-! ## The invariant of the reachable client states -/

/-- What holds in every client state the rules reach from a new client:
the client is well formed, no transaction has more retries than allowed,
each pending transaction was sent to a target with a Unit Identifier, each
pending identification stream request continues its stream's previous
response, and one stream has at most one request pending ([TCP] 4.4.1.2,
figure 11; [APP] 6.21). -/
structure Inv (c : Client) : Prop where
  wf : c.WellFormed
  retries : ∀ t ∈ c.pending, t.retries ≤ c.maxRetries
  unit : ∀ t ∈ c.pending, ∃ u, UnitIdOk t.target u
  cont : ∀ t ∈ c.pending, ∀ code obj, t.req = .readDeviceIdentification code obj →
    DevIdContinuation (c.previousDeviceId t.operation t.target t.req) code obj
  single : ∀ t ∈ c.pending, ∀ u ∈ c.pending, t.tid ≠ u.tid → t.operation = u.operation →
    t.target = u.target → ∀ code o1 o2, code ≠ .specific →
      t.req = .readDeviceIdentification code o1 → u.req ≠ .readDeviceIdentification code o2

theorem inv_initial {c : Client} (h : ClientInitial c) : Inv c := by
  obtain ⟨hw, hp, -, -⟩ := h
  refine ⟨hw, ?_, ?_, ?_, ?_⟩ <;> simp [hp]

theorem previousDeviceId_congr {c c' : Client} (h : c'.deviceIdStreams = c.deviceIdStreams)
    (op : Nat) (tg : UnitTarget) (req : Request) :
    c'.previousDeviceId op tg req = c.previousDeviceId op tg req := by
  simp only [Client.previousDeviceId, Client.deviceIdStream, h]

theorem mem_without {c : Client} {t u : Txn} : u ∈ c.without t ↔ u ∈ c.pending ∧ u.tid ≠ t.tid := by
  simp [Client.without]

/-- The stream key of a request. -/
def streamKey (op : Nat) (tg : UnitTarget) (code : ReadDevIdCode) (p : DeviceIdStream) : Bool :=
  p.operation = op && p.target = tg && p.previous.code = code

theorem deviceIdStream_devId (c : Client) (op : Nat) (tg : UnitTarget) (code : ReadDevIdCode) (o : Nat) :
    c.deviceIdStream op tg (.readDeviceIdentification code o) =
      c.deviceIdStreams.find? (streamKey op tg code) := rfl

theorem find?_filter_of {α : Type} (p q : α → Bool) (h : ∀ x, p x = true → q x = true) :
    ∀ l : List α, (l.filter q).find? p = l.find? p
  | [] => rfl
  | x :: l => by
    by_cases hq : q x = true
    · by_cases hp : p x = true
      · simp [hq, hp]
      · simp [hq, hp, find?_filter_of p q h l]
    · have hp : p x = false := by
        cases hpx : p x
        · rfl
        · exact absurd (h x hpx) hq
      simp [hq, hp, find?_filter_of p q h l]

/-- A response for one stream leaves every other stream's continuation as
it was. -/
theorem remember_other (c : Client) (t : Txn) (r : Response) (op : Nat) (tg : UnitTarget)
    (code : ReadDevIdCode)
    (hne : ∀ dr, r = .normal (.readDeviceIdentification dr) → dr.code ≠ .specific →
      ¬ (op = t.operation ∧ tg = t.target ∧ code = dr.code)) :
    (c.rememberDeviceId t r).find? (streamKey op tg code) =
      c.deviceIdStreams.find? (streamKey op tg code) := by
  unfold Client.rememberDeviceId
  split
  · rename_i dr
    split
    · rfl
    · rename_i hsp
      have hk := hne dr rfl hsp
      have hsub : ∀ x, streamKey op tg code x = true →
          (!(x.operation = t.operation && x.target = t.target && x.previous.code = dr.code)) = true := by
        intro x hx
        simp only [streamKey, Bool.and_eq_true, decide_eq_true_eq] at hx
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_contra hc
        push Not at hc
        exact hk ⟨hx.1.1 ▸ hc.1.1, hx.1.2 ▸ hc.1.2, hx.2 ▸ hc.2⟩
      split
      · rw [List.find?_cons]
        have : streamKey op tg code ⟨t.operation, t.target, dr, c.deviceIdReceived t dr⟩ = false := by
          simp only [streamKey, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          by_contra hc
          push Not at hc
          exact hk ⟨hc.1.1.symm, hc.1.2.symm, hc.2.symm⟩
        rw [this]
        exact find?_filter_of _ _ hsub _
      · exact find?_filter_of _ _ hsub _
  · rfl

theorem send_facts {pending : List Txn} {maxT : Nat} {target : UnitTarget} {req : Request} {a : Adu}
    {prev : Option DevIdResponse} {op : Nat} (h : ClientSend pending maxT target req a prev op) :
    UnitIdOk target a.unitId ∧
      ∀ code obj, req = .readDeviceIdentification code obj → DevIdContinuation prev code obj ∧
        (code ≠ .specific → ∀ t ∈ pending, t.operation = op → t.target = target →
          ∀ other, t.req ≠ .readDeviceIdentification code other) := by
  obtain ⟨-, -, -, -, hu, -, hm⟩ := h
  refine ⟨hu, fun code obj hr => ?_⟩
  subst hr
  exact hm

/-- The pending list shrank and the streams did not change. -/
theorem inv_sub {c c' : Client} (h : Inv c) (hw : c'.WellFormed) (hm : c'.maxRetries = c.maxRetries)
    (hs : c'.deviceIdStreams = c.deviceIdStreams) (hp : ∀ u ∈ c'.pending, u ∈ c.pending) : Inv c' := by
  refine ⟨hw, fun t ht => hm ▸ h.retries t (hp t ht), fun t ht => h.unit t (hp t ht), ?_, ?_⟩
  · intro t ht code obj hr
    rw [previousDeviceId_congr hs]
    exact h.cont t (hp t ht) code obj hr
  · intro t ht u hu
    exact h.single t (hp t ht) u (hp u hu)

/-- A transaction was added to a shrunk pending list and the streams did
not change. -/
theorem inv_cons {c c' : Client} (h : Inv c) (hw : c'.WellFormed) (hm : c'.maxRetries = c.maxRetries)
    (hs : c'.deviceIdStreams = c.deviceIdStreams) (new : Txn) (rest : List Txn)
    (hp : c'.pending = new :: rest) (hrest : ∀ u ∈ rest, u ∈ c.pending)
    (hr : new.retries ≤ c.maxRetries) (hu : ∃ u, UnitIdOk new.target u)
    (hc : ∀ code obj, new.req = .readDeviceIdentification code obj →
      DevIdContinuation (c.previousDeviceId new.operation new.target new.req) code obj ∧
        (code ≠ .specific → ∀ t ∈ rest, t.operation = new.operation → t.target = new.target →
          ∀ other, t.req ≠ .readDeviceIdentification code other)) : Inv c' := by
  refine ⟨hw, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [hp] at ht
    rw [hm]
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hr
    · exact h.retries t (hrest t ht)
  · intro t ht
    rw [hp] at ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hu
    · exact h.unit t (hrest t ht)
  · intro t ht code obj hreq
    rw [hp] at ht
    rw [previousDeviceId_congr hs]
    rcases List.mem_cons.1 ht with rfl | ht
    · exact (hc code obj hreq).1
    · exact h.cont t (hrest t ht) code obj hreq
  · intro t ht u hu' htu hop htg code o1 o2 hsp h1 h2
    rw [hp] at ht hu'
    rcases List.mem_cons.1 ht with rfl | ht2 <;> rcases List.mem_cons.1 hu' with rfl | hu2
    · exact htu rfl
    · exact (hc code o1 h1).2 hsp u hu2 hop.symm htg.symm o2 h2
    · exact (hc code o2 h2).2 hsp t ht2 hop htg o1 h1
    · exact h.single t (hrest t ht2) u (hrest u hu2) htu hop htg code o1 o2 hsp h1 h2

theorem retry_facts {c c' : Client} {t : Txn} {acts : List ClientAction} (h : Inv c)
    (hw : c'.WellFormed) (hm : c'.maxRetries = c.maxRetries)
    (hs : c'.deviceIdStreams = c.deviceIdStreams) (hr : Retry c t c' acts) : Inv c' := by
  obtain ⟨hlt, a, hsend, hp, -, -⟩ := hr
  have hf := send_facts hsend
  refine inv_cons h hw hm hs _ _ hp (fun u hu => (mem_without.1 hu).1) (by simp; omega) ⟨_, hf.1⟩ ?_
  intro code obj hreq
  exact hf.2 code obj hreq

/-- Every step the rules allow keeps the invariant: it holds in every
reachable client state. -/
theorem inv_step {c c' : Client} {ev : ClientEvent} {acts : List ClientAction} (h : Inv c)
    (hs : ClientStep c ev c' acts) : Inv c' := by
  obtain ⟨-, hw', hmax, hret, hstr, hs⟩ := hs
  cases ev with
  | demand target req op =>
    rcases hs with ⟨-, a, hsend, hp, -, -⟩ | ⟨-, ⟨hp, -⟩, -⟩
    · have hf := send_facts hsend
      exact inv_cons h hw' hret hstr _ _ hp (fun u hu => hu) (Nat.zero_le _) ⟨_, hf.1⟩
        (fun code obj hreq => hf.2 code obj hreq)
    · exact inv_sub h hw' hret hstr (fun u hu => hp ▸ hu)
  | response a =>
    simp only at hstr hs
    split at hs
    · rename_i hrcv
      exact inv_sub h hw' hret (by rw [hstr, hrcv]) (fun u hu => hs.1.1 ▸ hu)
    · rename_i t r hrcv
      obtain ⟨hp, -, -⟩ := hs
      obtain ⟨htm, -, hpos⟩ := receive_spec hrcv
      obtain ⟨hdec, -⟩ := hpos r rfl
      rw [hrcv] at hstr
      refine ⟨hw', fun u hu => ?_, fun u hu => ?_, ?_, ?_⟩
      · rw [hret]; rw [hp] at hu; exact h.retries u (mem_without.1 hu).1
      · rw [hp] at hu; exact h.unit u (mem_without.1 hu).1
      · intro u hu code obj hreq
        rw [hp] at hu
        obtain ⟨hu, hne⟩ := mem_without.1 hu
        have hc := h.cont u hu code obj hreq
        by_cases hsp : code = .specific
        · exact Or.inl hsp
        · have key : c'.previousDeviceId u.operation u.target u.req =
              c.previousDeviceId u.operation u.target u.req := by
            simp only [Client.previousDeviceId, hreq, deviceIdStream_devId, hstr]
            rw [remember_other]
            intro dr hr hdsp ⟨hop, htg, hcode⟩
            subst hr
            obtain ⟨o, hto, -⟩ := decodeResponse_devId hdec
            exact h.single t htm u hu (Ne.symm hne) hop.symm htg.symm dr.code o obj hdsp hto
              (hcode ▸ hreq)
          rw [key]; exact hc
      · intro u hu v hv
        rw [hp] at hu hv
        exact h.single u (mem_without.1 hu).1 v (mem_without.1 hv).1
    · rename_i t e hrcv
      obtain ⟨hp, -, -⟩ := hs
      exact inv_sub h hw' hret (by rw [hstr, hrcv]) (fun u hu => by
        rw [hp] at hu; exact (mem_without.1 hu).1)
  | timerExpired tid =>
    simp only at hstr hs
    split at hs
    · exact inv_sub h hw' hret hstr (fun u hu => hs.1.1 ▸ hu)
    · rename_i t hf
      have htm := List.mem_of_find?_eq_some hf
      rcases hs with hr | ⟨-, hp, -, -⟩
      · exact retry_facts h hw' hret hstr hr
      · exact inv_sub h hw' hret hstr (fun u hu => by rw [hp] at hu; exact (mem_without.1 hu).1)
  | sendFailed tid =>
    simp only at hstr hs
    split at hs
    · exact inv_sub h hw' hret hstr (fun u hu => hs.1.1 ▸ hu)
    · obtain ⟨hp, -, -⟩ := hs
      exact inv_sub h hw' hret hstr (fun u hu => by rw [hp] at hu; exact (mem_without.1 hu).1)
  | closeRequest =>
    exact inv_sub h hw' hret hstr (fun u hu => hs.1 ▸ hu)

/-! ## A client -/

/-- The Unit Identifier a client puts in a request for its target: 0xFF for
a server directly on TCP/IP, the serial address behind a gateway ([TCP]
4.4.1.2). -/
def unitFor : UnitTarget → Wire.Byte
  | .direct => 0xFF
  | .gateway sl => Wire.byte sl

/-- The smallest Transaction Identifier below 17 that is not pending. -/
def freshTid (pending : List Txn) : Nat :=
  ((List.range 17).find? (fun n => decide (n ∉ pending.map Txn.tid))).getD 0

theorem freshTid_spec (pending : List Txn) (hl : pending.length ≤ 16) : freshTid pending ∉ pending.map Txn.tid ∧ freshTid pending < 65536 := by
  unfold freshTid
  cases hf : (List.range 17).find? (fun n => decide (n ∉ pending.map Txn.tid)) with
  | none =>
    exfalso
    have hall := List.find?_eq_none.1 hf
    have hsub : List.range 17 ⊆ pending.map Txn.tid := by
      intro n hn'
      have := hall n hn'
      simpa using this
    have := (List.nodup_range).subperm hsub |>.length_le
    simp at this
    omega
  | some n =>
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    simp only [Option.getD_some]
    exact ⟨hp, by simp at hm; omega⟩

theorem unitFor_ok {target : UnitTarget} (h : ∃ u, UnitIdOk target u) : UnitIdOk target (unitFor target) := by
  obtain ⟨u, hu⟩ := h
  cases target with
  | direct => exact Or.inl rfl
  | gateway sl =>
    obtain ⟨hs, hv⟩ := hu
    refine ⟨hs, ?_⟩
    have : sl < 256 := by
      rcases hs with ⟨-, h2⟩ | h0
      · omega
      · omega
    show (Wire.byte sl).val = sl
    rw [Wire.byte_val, Nat.mod_eq_of_lt this]

/-- The request the user application asks for is one it can make ([TCP]
4.4.1.2: "The user application that initiates the demand has to provide
all required information which enables the Client to encode the request";
[APP] 6.21 for the Object Id of an identification stream). -/
def DemandOk (c : Client) (target : UnitTarget) (req : Request) (op : Nat) : Prop :=
  req.Valid ∧ (∃ u, UnitIdOk target u) ∧
    ∀ code obj, req = .readDeviceIdentification code obj →
      DevIdContinuation (c.previousDeviceId op target req) code obj ∧
        (code ≠ .specific → ∀ t ∈ c.pending, t.operation = op → t.target = target →
          ∀ other, t.req ≠ .readDeviceIdentification code other)

/-- The client ([TCP] 4.4.1, figures 11 and 12, 4.2.1 rule 2). -/
def act (c : Client) : ClientEvent → Client × List ClientAction
  | .demand target req op =>
      if c.pending.length < c.maxTransactions then
        let a : Adu := ⟨freshTid c.pending, 0, unitFor target, encodeRequest req⟩
        ({ c with pending := ⟨a.transactionId, req, target, 0, op⟩ :: c.pending, connected := true },
          [.send a])
      else (c, [.negative req none .noTransactionAvailable])
  | .response a =>
      match c.receive a with
      | .discard => (c, [])
      | .confirmation t (.positive r) =>
          ({ c with pending := c.without t, deviceIdStreams := c.rememberDeviceId t r }, [.positive t.tid r])
      | .confirmation t (.negative e) =>
          ({ c with pending := c.without t }, [.negative t.req (some t.tid) (.badResponse e)])
  | .timerExpired tid =>
      match c.pending.find? (fun t => t.tid = tid) with
      | none => (c, [])
      | some t =>
        if t.retries < c.maxRetries then
          let a : Adu := ⟨t.tid, 0, unitFor t.target, encodeRequest t.req⟩
          ({ c with pending := ⟨t.tid, t.req, t.target, t.retries + 1, t.operation⟩ :: c.without t,
                    connected := true }, [.send a])
        else ({ c with pending := c.without t }, [.negative t.req (some t.tid) .timeout])
  | .sendFailed tid =>
      match c.pending.find? (fun t => t.tid = tid) with
      | none => (c, [])
      | some t => ({ c with pending := c.without t }, [.negative t.req (some t.tid) .sendError])
  | .closeRequest => ({ c with connected := false }, [.closeConnection])

/-! ## The client's states are well formed -/

theorem pendingOk_filter {pending : List Txn} {m : Nat} (p : Txn → Bool) (h : ClientPendingOk pending m) :
    ClientPendingOk (pending.filter p) m :=
  ⟨h.1.sublist (List.filter_sublist.map _), h.2.1, h.2.2.1,
    Nat.le_trans (List.length_filter_le _ _) h.2.2.2.1,
    fun t ht => h.2.2.2.2 t (List.mem_of_mem_filter ht)⟩

theorem wf_pending {c : Client} (pending : List Txn) (hw : c.WellFormed)
    (hp : ClientPendingOk pending c.maxTransactions) (conn : Bool) :
    ({ c with pending := pending, connected := conn } : Client).WellFormed :=
  ⟨hp, hw.2⟩

theorem wf_without {c : Client} (t : Txn) (hw : c.WellFormed) :
    ({ c with pending := c.without t } : Client).WellFormed :=
  ⟨pendingOk_filter _ hw.1, hw.2⟩

/-- A positive confirmation leaves the client well formed ([APP] 6.21:
the stream it continues starts at object zero). -/
theorem wf_positive {c : Client} {a : Adu} {t : Txn} {r : Response} (h : Inv c)
    (hr : c.receive a = .confirmation t (.positive r)) :
    ({ c with pending := c.without t, deviceIdStreams := c.rememberDeviceId t r } : Client).WellFormed := by
  obtain ⟨htm, -, hpos⟩ := receive_spec hr
  obtain ⟨hdec, hok⟩ := hpos r rfl
  have hw := h.wf
  refine ⟨pendingOk_filter _ hw.1, ?_⟩
  obtain ⟨hkeys, hprops⟩ := hw.2
  show ((c.rememberDeviceId t r).map _).Nodup ∧ ∀ p ∈ c.rememberDeviceId t r, _
  unfold Client.rememberDeviceId
  split
  · rename_i dr
    split
    · exact ⟨hkeys, hprops⟩
    · rename_i hsp
      have hrest_keys : ((c.deviceIdStreams.filter fun p =>
          !(p.operation = t.operation && p.target = t.target && p.previous.code = dr.code)).map
            fun p => (p.operation, p.target, p.previous.code)).Nodup :=
        hkeys.sublist (List.filter_sublist.map _)
      have hrest_props : ∀ p ∈ c.deviceIdStreams.filter (fun p =>
          !(p.operation = t.operation && p.target = t.target && p.previous.code = dr.code)),
          p.previous.code ≠ .specific ∧ p.previous.moreFollows = true ∧ p.receivedIds.Nodup ∧
            0 ∈ p.receivedIds ∧ p.previous.nextObjectId ∉ p.receivedIds :=
        fun p hp => hprops p (List.mem_of_mem_filter hp)
      split
      · rename_i hmore
        have hsok := hok dr rfl hsp
        simp only [DevIdStreamOk, hmore, ↓reduceIte, decide_eq_true_eq] at hsok
        refine ⟨?_, ?_⟩
        · simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, hrest_keys⟩
          intro hm
          obtain ⟨p, hp, he⟩ := List.mem_map.1 hm
          have hk := (List.mem_filter.1 hp).2
          simp only [Prod.mk.injEq] at he
          simp [he.1, he.2.1, he.2.2] at hk
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · refine ⟨hsp, hmore, hsok.1, ?_, hsok.2⟩
            -- the stream holds object zero
            obtain ⟨o, hto, hrest⟩ := decodeResponse_devId hdec
            obtain ⟨hne, hhead⟩ := hrest hsp
            show 0 ∈ c.deviceIdReceived t dr
            unfold Client.deviceIdReceived
            dsimp only
            by_cases h0 : dr.objects.head?.map Prod.fst = some 0
            · simp only [h0, ↓reduceIte, List.nil_append]
              obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
              rw [hx] at h0 ⊢
              simp at h0
              simp [h0]
            · simp only [h0, ↓reduceIte]
              apply List.mem_append_left
              have hho : dr.objects.head?.map Prod.fst = some o := by
                rcases hhead with h1 | ⟨-, h2⟩
                · exact h1
                · exact absurd h2 h0
              have ho0 : o ≠ 0 := by intro e; subst e; exact h0 hho
              have hc := h.cont t htm dr.code o hto
              rcases hc with hc | hc
              · exact absurd hc hsp
              · cases hpd : c.previousDeviceId t.operation t.target t.req with
                | none => rw [hpd] at hc; exact absurd hc ho0
                | some pr =>
                  simp only [Client.previousDeviceId, Option.map_eq_some_iff] at hpd
                  obtain ⟨p, hp', -⟩ := hpd
                  rw [hp']
                  simp only [Option.map_some, Option.getD_some]
                  have hpm : p ∈ c.deviceIdStreams := by
                    rw [hto, deviceIdStream_devId] at hp'
                    exact List.mem_of_find?_eq_some hp'
                  exact (hprops p hpm).2.2.2.1
          · exact hrest_props p hp
      · exact ⟨hrest_keys, hrest_props⟩
  · exact ⟨hkeys, hprops⟩

/-! ## Never stuck: every event has an allowed step -/

theorem mem_without_tid {c : Client} {t : Txn} : t.tid ∉ (c.without t).map Txn.tid := by
  simp [Client.without]

theorem without_length {c : Client} {t : Txn} (ht : t ∈ c.pending) :
    (c.without t).length < c.pending.length := by
  unfold Client.without
  rw [List.length_filter_lt_length_iff_exists]
  exact ⟨t, ht, by simp⟩

theorem pendingOk_retries {tid : Nat} {req : Request} {tg : UnitTarget} {r r' op : Nat} {l : List Txn}
    {m : Nat} (h : ClientPendingOk (⟨tid, req, tg, r, op⟩ :: l) m) :
    ClientPendingOk (⟨tid, req, tg, r', op⟩ :: l) m := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨by simpa using h1, h2, h3, by simpa using h4, ?_⟩
  intro t ht
  rcases List.mem_cons.1 ht with rfl | ht
  · exact h5 ⟨tid, req, tg, r, op⟩ (List.mem_cons_self ..)
  · exact h5 t (List.mem_cons_of_mem _ ht)

theorem act_step (c : Client) (ev : ClientEvent) (h : Inv c)
    (hd : ∀ tg rq op, ev = .demand tg rq op → DemandOk c tg rq op) :
    ClientStep c ev (act c ev).1 (act c ev).2 := by
  have hw := h.wf
  obtain ⟨⟨hnd, hm1, hm16, hlen, hall⟩, -⟩ := hw
  cases ev with
  | demand target req op =>
    obtain ⟨hv, hu, hstream⟩ := hd target req op rfl
    by_cases hl : c.pending.length < c.maxTransactions
    · have hf := freshTid_spec c.pending (by omega)
      have hpend : ClientPendingOk (⟨freshTid c.pending, req, target, 0, op⟩ :: c.pending)
          c.maxTransactions := by
        refine ⟨List.nodup_cons.2 ⟨hf.1, hnd⟩, hm1, hm16, by simp; omega, ?_⟩
        intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · exact ⟨hf.2, decodeRequest_encode _ hv⟩
        · exact hall t ht
      have hsend : ClientSend c.pending c.maxTransactions target req
          ⟨freshTid c.pending, 0, unitFor target, encodeRequest req⟩
          (c.previousDeviceId op target req) op := by
        refine ⟨rfl, hf.2, hf.1, decodeRequest_encode _ hv, unitFor_ok hu, hpend, ?_⟩
        cases req
        case readDeviceIdentification code obj => exact hstream code obj rfl
        all_goals trivial
      simp only [act, hl, ↓reduceIte]
      exact ⟨h.wf, wf_pending _ h.wf hpend true, rfl, rfl, rfl, Or.inl ⟨hl, _, hsend, rfl, rfl, rfl⟩⟩
    · simp only [act, hl, ↓reduceIte]
      exact ⟨h.wf, h.wf, rfl, rfl, rfl, Or.inr ⟨by omega, ⟨rfl, rfl⟩, rfl⟩⟩
  | response a =>
    cases hr : c.receive a with
    | discard =>
      simp only [act, hr]
      exact ⟨h.wf, h.wf, rfl, rfl, by simp [hr], by simp [hr]⟩
    | confirmation t cf =>
      cases cf with
      | positive r =>
        simp only [act, hr]
        exact ⟨h.wf, wf_positive h hr, rfl, rfl, by simp [hr], by simp [hr]⟩
      | negative e =>
        simp only [act, hr]
        exact ⟨h.wf, wf_without t h.wf, rfl, rfl, by simp [hr], by simp only [hr]; exact ⟨rfl, rfl, rfl⟩⟩
  | timerExpired tid =>
    cases hf : c.pending.find? (fun t => t.tid = tid) with
    | none =>
      simp only [act, hf]
      exact ⟨h.wf, h.wf, rfl, rfl, rfl, by simp [hf]⟩
    | some t =>
      have htm := List.mem_of_find?_eq_some hf
      by_cases hr : t.retries < c.maxRetries
      · have hpend : ClientPendingOk (⟨t.tid, t.req, t.target, t.retries + 1, t.operation⟩ :: c.without t)
            c.maxTransactions := by
          have hl := without_length htm
          refine ⟨List.nodup_cons.2 ⟨mem_without_tid, (pendingOk_filter _ h.wf.1).1⟩, hm1, hm16,
            by simp only [List.length_cons]; omega, ?_⟩
          intro u hu
          rcases List.mem_cons.1 hu with rfl | hu
          · exact hall t htm
          · exact hall u (mem_without.1 hu).1
        have hsend : ClientSend (c.without t) c.maxTransactions t.target t.req
            ⟨t.tid, 0, unitFor t.target, encodeRequest t.req⟩
            (c.previousDeviceId t.operation t.target t.req) t.operation := by
          refine ⟨rfl, (hall t htm).1, mem_without_tid, (hall t htm).2, unitFor_ok (h.unit t htm),
            pendingOk_retries hpend, ?_⟩
          have hc := h.cont t htm
          have hs := h.single t htm
          generalize hq : t.req = q at hc hs
          cases q
          case readDeviceIdentification code obj =>
            refine ⟨hc code obj rfl, fun hsp u hu hop htg other hreq => ?_⟩
            obtain ⟨hu, hne⟩ := mem_without.1 hu
            exact hs u hu (Ne.symm hne) hop.symm htg.symm code obj other hsp rfl hreq
          all_goals trivial
        simp only [act, hf, hr, ↓reduceIte]
        refine ⟨h.wf, wf_pending _ h.wf hpend true, rfl, rfl, rfl, ?_⟩
        simp only [hf]
        exact Or.inl ⟨hr, _, hsend, rfl, rfl, rfl⟩
      · simp only [act, hf, hr, ↓reduceIte]
        refine ⟨h.wf, wf_without t h.wf, rfl, rfl, rfl, ?_⟩
        simp only [hf]
        exact Or.inr ⟨by omega, rfl, rfl, rfl⟩
  | sendFailed tid =>
    cases hf : c.pending.find? (fun t => t.tid = tid) with
    | none =>
      simp only [act, hf]
      exact ⟨h.wf, h.wf, rfl, rfl, rfl, by simp [hf]⟩
    | some t =>
      simp only [act, hf]
      exact ⟨h.wf, wf_without t h.wf, rfl, rfl, rfl, by simp only [hf]; exact ⟨rfl, rfl, rfl⟩⟩
  | closeRequest =>
    exact ⟨h.wf, ⟨h.wf.1, h.wf.2⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem receive_discard {c : Client} {a : Adu} (h : c.receive a = .discard) :
    ∀ t ∈ c.pending, t.tid ≠ a.transactionId := by
  intro t ht he
  unfold Client.receive at h
  cases hc : clientReceive c.pending a with
  | discard =>
    unfold clientReceive at hc
    split at hc
    · rename_i hf
      exact absurd hf (by
        intro hn
        have := List.find?_eq_none.1 hn t ht
        simp [he] at this)
    · repeat' split at hc
      all_goals cases hc
  | confirmation t' cf =>
    rw [hc] at h
    split at h
    · dsimp only at h; split_ifs at h
    · cases h

/-! ## Liveness: every pending transaction ends -/

/-- What the pending transactions may still cost: each one has at most
`maxRetries + 1 - retries` more timer expiries ([TCP] figure 11). -/
def budget (c : Client) : Nat := (c.pending.map fun t => c.maxRetries + 1 - t.retries).sum

theorem eq_of_tid {l : List Txn} (hnd : (l.map Txn.tid).Nodup) {t u : Txn} (ht : t ∈ l) (hu : u ∈ l)
    (he : t.tid = u.tid) : t = u :=
  List.inj_on_of_nodup_map hnd ht hu he

theorem sum_without (f : Txn → Nat) : ∀ (l : List Txn) (t : Txn), (l.map Txn.tid).Nodup → t ∈ l →
    (l.map f).sum = f t + ((l.filter fun u => decide (u.tid ≠ t.tid)).map f).sum
  | [], _, _, ht => by cases ht
  | u :: l, t, hnd, ht => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hu', hnd'⟩ := hnd
    by_cases he : u.tid = t.tid
    · have hut : u = t := by
        rcases List.mem_cons.1 ht with rfl | ht
        · rfl
        · exact absurd (he ▸ List.mem_map_of_mem ht) hu'
      subst hut
      have hall : l.filter (fun x => decide (x.tid ≠ u.tid)) = l := by
        rw [List.filter_eq_self]
        intro x hx
        simp only [ne_eq, decide_eq_true_eq]
        intro hxe
        exact hu' (hxe ▸ List.mem_map_of_mem hx)
      have hc : decide (u.tid ≠ u.tid) = false := by simp
      rw [List.filter_cons, hc]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hall, List.map_cons, List.sum_cons]
    · have ht' : t ∈ l := by
        rcases List.mem_cons.1 ht with rfl | ht
        · exact absurd rfl he
        · exact ht
      have hc : decide (u.tid ≠ t.tid) = true := by simp [he]
      rw [List.map_cons, List.sum_cons, sum_without f l t hnd' ht', List.filter_cons, hc]
      simp only [↓reduceIte, List.map_cons, List.sum_cons]
      omega

theorem budget_without {c c' : Client} {t : Txn} (h : Inv c) (ht : t ∈ c.pending)
    (hp : c'.pending = c.without t) (hm : c'.maxRetries = c.maxRetries) :
    budget c' + (c.maxRetries + 1 - t.retries) = budget c := by
  unfold budget
  rw [hp, hm, sum_without _ c.pending t h.wf.1.1 ht, Client.without]
  omega

theorem timer_decreases {c c' : Client} {tid : Nat} {acts : List ClientAction} (h : Inv c)
    (hs : ClientStep c (.timerExpired tid) c' acts) (hp : tid ∈ c.pending.map Txn.tid) :
    budget c' < budget c := by
  obtain ⟨-, -, -, hret, -, hs⟩ := hs
  simp only at hs
  split at hs
  · rename_i hf
    obtain ⟨t, ht, he⟩ := List.mem_map.1 hp
    have := List.find?_eq_none.1 hf t ht
    simp [he] at this
  · rename_i t hf
    have htm := List.mem_of_find?_eq_some hf
    have hr := h.retries t htm
    rcases hs with ⟨hlt, a, -, hp', -, -⟩ | ⟨-, hp', -, -⟩
    · have hw := budget_without (c' := { c with pending := c.without t }) h htm rfl rfl
      unfold budget at hw ⊢
      rw [hp', hret]
      simp only [List.map_cons, List.sum_cons] at hw ⊢
      omega
    · have := budget_without (c' := c') h htm hp' hret
      omega

theorem step_nonincreasing {c c' : Client} {ev : ClientEvent} {acts : List ClientAction} (h : Inv c)
    (hs : ClientStep c ev c' acts) (hnd : ∀ tg rq op, ev ≠ .demand tg rq op) : budget c' ≤ budget c := by
  have hs' := hs
  obtain ⟨-, -, -, hret, -, hs⟩ := hs
  cases ev with
  | demand tg rq op => exact absurd rfl (hnd tg rq op)
  | response a =>
    simp only at hs
    split at hs
    · unfold budget; rw [hs.1.1, hret]
    · rename_i t r hr
      have := budget_without h (receive_spec hr).1 hs.1 hret; omega
    · rename_i t e hr
      have := budget_without h (receive_spec hr).1 hs.1 hret; omega
  | timerExpired tid =>
    by_cases hp : tid ∈ c.pending.map Txn.tid
    · exact Nat.le_of_lt (timer_decreases h hs' hp)
    · simp only at hs
      split at hs
      · unfold budget; rw [hs.1.1, hret]
      · rename_i t hf
        exact absurd (List.mem_map.2 ⟨t, List.mem_of_find?_eq_some hf, by
          simpa using List.find?_some hf⟩) hp
  | sendFailed tid =>
    simp only at hs
    split at hs
    · unfold budget; rw [hs.1.1, hret]
    · rename_i t hf
      have := budget_without h (List.mem_of_find?_eq_some hf) hs.1 hret; omega
  | closeRequest => unfold budget; rw [hs.1, hret]

/-- A timer fires for a pending transaction ([TCP] figure 11
"Waiting_response_timer_expires"). -/
def TimerHit (c : Client) (ev : ClientEvent) : Prop :=
  ∃ tid, ev = .timerExpired tid ∧ tid ∈ c.pending.map Txn.tid

/-- Every run of the client rules without new demands, in which a response
timer fires whenever a transaction is pending, reaches a state with no
pending transaction ([APP] 7: "The client program will eventually process
a timeout condition for the request"; [TCP] 4.4.1.1, figure 11). -/
theorem drains (f : ℕ → Client) (ev : ℕ → ClientEvent) (acts : ℕ → List ClientAction)
    (h0 : Inv (f 0)) (hstep : ∀ n, ClientStep (f n) (ev n) (f (n + 1)) (acts n))
    (hnd : ∀ n tg rq op, ev n ≠ .demand tg rq op)
    (hfair : ∀ n, (f n).pending ≠ [] → ∃ m, n ≤ m ∧ TimerHit (f m) (ev m)) :
    ∃ n, (f n).pending = [] := by
  have hinv : ∀ n, Inv (f n) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => exact inv_step ih (hstep n)
  have hmono : ∀ n k, budget (f (n + k)) ≤ budget (f n) := by
    intro n k
    induction k with
    | zero => exact le_refl _
    | succ k ih => exact Nat.le_trans (step_nonincreasing (hinv _) (hstep _) (hnd _)) ih
  by_contra hne
  have hall : ∀ n, (f n).pending ≠ [] := fun n he => hne ⟨n, he⟩
  have hk : ∀ k, ∃ n, budget (f n) + k ≤ budget (f 0) := by
    intro k
    induction k with
    | zero => exact ⟨0, by omega⟩
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, hnm, tid, hev, hp⟩ := hfair n (hall n)
      have hdec : budget (f (m + 1)) < budget (f m) := by
        have := hstep m
        rw [hev] at this
        exact timer_decreases (hinv m) this hp
      have hmn : budget (f m) ≤ budget (f n) := by
        have := hmono n (m - n)
        rwa [Nat.add_sub_cancel' hnm] at this
      exact ⟨m + 1, by omega⟩
  obtain ⟨n, hn⟩ := hk (budget (f 0) + 1)
  omega

/-- Every pending transaction stays pending, is confirmed positively or
negatively by the step, or is retried ([TCP] 4.4.1.3, figure 11). -/
theorem step_confirms {c c' : Client} {ev : ClientEvent} {acts : List ClientAction} {t : Txn}
    (h : Inv c) (hs : ClientStep c ev c' acts) (ht : t ∈ c.pending) :
    t ∈ c'.pending ∨ (∃ r, ClientAction.positive t.tid r ∈ acts) ∨
      (∃ why, ClientAction.negative t.req (some t.tid) why ∈ acts) ∨
      (∃ t' ∈ c'.pending, t'.req = t.req ∧ t'.target = t.target ∧ t'.operation = t.operation ∧
        t'.retries = t.retries + 1 ∧ ∃ a, acts = [.send a]) := by
  have hnd := h.wf.1.1
  obtain ⟨-, -, -, -, -, hs⟩ := hs
  -- a transaction other than the one the step ends is still pending
  have keep : ∀ t0 ∈ c.pending, c'.pending = c.without t0 → t.tid ≠ t0.tid → t ∈ c'.pending :=
    fun t0 _ hp hne => by rw [hp]; exact mem_without.2 ⟨ht, hne⟩
  cases ev with
  | demand tg rq op =>
    rcases hs with ⟨_, _, _, hp, _, _⟩ | ⟨_, ⟨hp, _⟩, _⟩
    · exact Or.inl (by rw [hp]; exact List.mem_cons_of_mem _ ht)
    · exact Or.inl (hp ▸ ht)
  | response a =>
    simp only at hs
    split at hs
    · exact Or.inl (hs.1.1 ▸ ht)
    · rename_i t0 r hr
      have h0 := (receive_spec hr).1
      by_cases he : t.tid = t0.tid
      · rw [eq_of_tid hnd ht h0 he, hs.2.2]; exact Or.inr (Or.inl ⟨r, by simp⟩)
      · exact Or.inl (keep t0 h0 hs.1 he)
    · rename_i t0 e hr
      have h0 := (receive_spec hr).1
      by_cases he : t.tid = t0.tid
      · rw [eq_of_tid hnd ht h0 he, hs.2.2]; exact Or.inr (Or.inr (Or.inl ⟨.badResponse e, by simp⟩))
      · exact Or.inl (keep t0 h0 hs.1 he)
  | timerExpired tid =>
    simp only at hs
    split at hs
    · exact Or.inl (hs.1.1 ▸ ht)
    · rename_i t0 hf
      have h0 := List.mem_of_find?_eq_some hf
      rcases hs with ⟨_, a, _, hp, _, hacts⟩ | ⟨_, hp, _, hacts⟩
      · by_cases he : t.tid = t0.tid
        · rw [eq_of_tid hnd ht h0 he]
          exact Or.inr (Or.inr (Or.inr ⟨⟨a.transactionId, t0.req, t0.target, t0.retries + 1, t0.operation⟩,
            by rw [hp]; exact List.mem_cons_self .., rfl, rfl, rfl, rfl, a, hacts⟩))
        · exact Or.inl (by rw [hp]; exact List.mem_cons_of_mem _ (mem_without.2 ⟨ht, he⟩))
      · by_cases he : t.tid = t0.tid
        · rw [eq_of_tid hnd ht h0 he, hacts]; exact Or.inr (Or.inr (Or.inl ⟨.timeout, by simp⟩))
        · exact Or.inl (keep t0 h0 hp he)
  | sendFailed tid =>
    simp only at hs
    split at hs
    · exact Or.inl (hs.1.1 ▸ ht)
    · rename_i t0 hf
      have h0 := List.mem_of_find?_eq_some hf
      obtain ⟨hp, -, hacts⟩ := hs
      by_cases he : t.tid = t0.tid
      · rw [eq_of_tid hnd ht h0 he, hacts]; exact Or.inr (Or.inr (Or.inl ⟨.sendError, by simp⟩))
      · exact Or.inl (keep t0 h0 hp he)
  | closeRequest => exact Or.inl (hs.1 ▸ ht)

/-! ## A run that meets the premises of `drains` -/

/-- A client with one Read Holding Registers request pending and one retry
allowed. -/
def waitingClient : Client :=
  { maxTransactions := 1, maxRetries := 1, connected := true, deviceIdStreams := [],
    pending := [⟨1, .readHoldingRegisters 0 1, .direct, 0, 0⟩] }

/-- The client's states while the response timer keeps expiring and no
response arrives. -/
def lossyRun : ℕ → Client
  | 0 => waitingClient
  | n + 1 => (act (lossyRun n) (.timerExpired 1)).1

theorem waitingClient_inv : Inv waitingClient := by
  have hv : (Request.readHoldingRegisters 0 1).Valid :=
    ⟨by simp [Request.FieldsValid], by decide⟩
  refine ⟨⟨⟨by decide, by decide, by decide, by decide, ?_⟩, by simp [waitingClient]⟩, ?_, ?_, ?_, ?_⟩
  · intro t ht
    simp only [waitingClient, List.mem_singleton] at ht
    subst ht
    exact ⟨by decide, decodeRequest_encode _ hv⟩
  · intro t ht; simp only [waitingClient, List.mem_singleton] at ht; subst ht; decide
  · intro t ht; simp only [waitingClient, List.mem_singleton] at ht; subst ht; exact ⟨0xFF, Or.inl rfl⟩
  · intro t ht code obj hr; simp only [waitingClient, List.mem_singleton] at ht; subst ht; cases hr
  · intro t ht u hu; simp only [waitingClient, List.mem_singleton] at ht hu; subst ht; subst hu
    intro hne; exact absurd rfl hne

theorem lossyRun_inv : ∀ n, Inv (lossyRun n)
  | 0 => waitingClient_inv
  | n + 1 => inv_step (lossyRun_inv n) (act_step _ _ (lossyRun_inv n) (fun _ _ _ h => nomatch h))

theorem lossyRun_late : ∀ n, (lossyRun (n + 2)).pending = []
  | 0 => rfl
  | n + 1 => by
    show (act (lossyRun (n + 2)) (.timerExpired 1)).1.pending = []
    have h := lossyRun_late n
    unfold act
    rw [h]
    exact h

/-- The premises of `drains` can hold: in this run every step is one the
rules allow, no demand arrives, and the response timer fires whenever a
transaction is pending. The run starts with a pending transaction, retries
it once and then confirms it negatively. -/
theorem drains_example :
    Inv (lossyRun 0) ∧
      (∀ n, ClientStep (lossyRun n) (.timerExpired 1) (lossyRun (n + 1))
        (act (lossyRun n) (.timerExpired 1)).2) ∧
      (∀ n, (lossyRun n).pending ≠ [] → ∃ m, n ≤ m ∧ TimerHit (lossyRun m) (.timerExpired 1)) ∧
      (lossyRun 0).pending ≠ [] ∧ (lossyRun 1).pending ≠ [] ∧
      (act (lossyRun 0) (.timerExpired 1)).2 =
        [.send ⟨1, 0, 0xFF, encodeRequest (.readHoldingRegisters 0 1)⟩] ∧
      (act (lossyRun 1) (.timerExpired 1)).2 =
        [.negative (.readHoldingRegisters 0 1) (some 1) .timeout] := by
  refine ⟨waitingClient_inv, fun n => act_step _ _ (lossyRun_inv n) (fun _ _ _ h => nomatch h),
    ?_, by decide, by decide, rfl, rfl⟩
  intro n hn
  match n, hn with
  | 0, _ => exact ⟨0, le_refl _, 1, rfl, by decide⟩
  | 1, _ => exact ⟨1, le_refl _, 1, rfl, by decide⟩
  | k + 2, hn => exact absurd (lossyRun_late k) hn

end Modbus.ClientWitness

end

section

set_option autoImplicit false
namespace Modbus.Witness
open Modbus Modbus.RoundTrip Modbus.ClientWitness
set_option maxRecDepth 100000
theorem exists_oldest : ∀ (l : List TcpConnection), l ≠ [] →
    ∃ o ∈ l, ∀ c ∈ l, o.openedAt ≤ c.openedAt
  | [], h => absurd rfl h
  | [x], _ => ⟨x, by simp, by simp⟩
  | x :: y :: l, _ => by
    obtain ⟨o, ho, hmin⟩ := exists_oldest (y :: l) (by simp)
    by_cases hxo : x.openedAt ≤ o.openedAt
    · refine ⟨x, by simp, fun c hc => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact le_refl _
      · exact Nat.le_trans hxo (hmin c hc)
    · refine ⟨o, List.mem_cons_of_mem _ ho, fun c hc => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · omega
      · exact hmin c hc

theorem connectionsOk_append {ports : List Nat} {cs : List TcpConnection} {x : TcpConnection}
    (h : TcpConnectionsOk ports cs) (hid : x.id ∉ cs.map TcpConnection.id)
    (hport : x.localPort < 65536) (hr1 : 1 ≤ x.remotePort) (hr2 : x.remotePort < 65536)
    (hrole : match x.role with | .client => 1024 < x.localPort | .server => x.localPort ∈ ports)
    (hcl : x.role = .client → x.localPort ∉ (cs.filter fun c => c.role = .client).map TcpConnection.localPort) :
    TcpConnectionsOk ports (cs ++ [x]) := by
  obtain ⟨hl, hids, hcp, hall⟩ := h
  refine ⟨hl, ?_, ?_, ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨hids, by simp, ?_⟩
    intro a ha b hb
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    subst hb
    intro he
    exact hid (he ▸ ha)
  · rw [List.filter_append, List.map_append, List.nodup_append]
    refine ⟨hcp, ?_, ?_⟩
    · cases hxr : x.role <;> simp [hxr]
    · intro a ha b hb heq
      cases hxr : x.role
      · simp [hxr] at hb; subst hb; exact hcl hxr (heq ▸ ha)
      · simp [hxr] at hb
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hall c hc
    · simp at hc; subst hc; exact ⟨hport, hr1, hr2, hrole⟩

theorem filter_filter_sublist {α : Type} (q r : α → Bool) (l : List α) :
    ((l.filter q).filter r).Sublist (l.filter r) := by
  rw [List.filter_filter, show (fun a => r a && q a) = fun a => q a && r a from
    funext fun a => Bool.and_comm _ _, ← List.filter_filter]
  exact List.filter_sublist

theorem connectionsOk_filter {ports : List Nat} {cs : List TcpConnection} (q : TcpConnection → Bool)
    (h : TcpConnectionsOk ports cs) : TcpConnectionsOk ports (cs.filter q) := by
  obtain ⟨hl, hids, hcp, hall⟩ := h
  exact ⟨hl, hids.sublist (List.filter_sublist.map _), hcp.sublist ((filter_filter_sublist _ _ _).map _),
    fun c hc => hall c (List.mem_of_mem_filter hc)⟩

theorem poolsOk_filter {p : ConnectionPolicy} {cs : List TcpConnection} (q : TcpConnection → Bool)
    (h : PoolsOk p cs) : PoolsOk p (cs.filter q) := by
  obtain ⟨hw, hc, hpr, hor, hpeer⟩ := h
  have sub : ∀ b, (poolConnections p b (cs.filter q)).Sublist (poolConnections p b cs) :=
    fun b => filter_filter_sublist _ _ _
  refine ⟨hw, Nat.le_trans (filter_filter_sublist _ _ _).length_le hc, Nat.le_trans (sub true).length_le hpr,
    Nat.le_trans (sub false).length_le hor, fun peer hm => Nat.le_trans ?_ (hpeer peer hm)⟩
  exact ((sub true).filter _).length_le

theorem pool_append_same (p : ConnectionPolicy) (b : Bool) (cs : List TcpConnection) (x : TcpConnection)
    (h : ¬ (x.role = .server ∧ p.marked x.peer = b)) :
    poolConnections p b (cs ++ [x]) = poolConnections p b cs := by
  unfold poolConnections
  rw [List.filter_append]
  have : [x].filter (fun c => decide (c.role = .server) && decide (p.marked c.peer = b)) = [] := by
    simp only [List.filter_cons, List.filter_nil]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact absurd hc h
    · rfl
  rw [this, List.append_nil]

theorem pool_append_add (p : ConnectionPolicy) (b : Bool) (cs : List TcpConnection) (x : TcpConnection)
    (h : x.role = .server ∧ p.marked x.peer = b) :
    poolConnections p b (cs ++ [x]) = poolConnections p b cs ++ [x] := by
  unfold poolConnections
  rw [List.filter_append]
  congr 1
  simp [h.1, h.2]

theorem clients_append_server (cs : List TcpConnection) (x : TcpConnection) (hx : x.role = .server) :
    (cs ++ [x]).filter (fun c => c.role = .client) = cs.filter (fun c => c.role = .client) := by
  rw [List.filter_append]
  simp [hx]

/-- A server connection joins its pool when the pool and, for a marked
peer, the peer's quota have room. -/
theorem poolsOk_append {p : ConnectionPolicy} {cs : List TcpConnection} {x : TcpConnection}
    (h : PoolsOk p cs) (hx : x.role = .server)
    (hroom : (poolConnections p (p.marked x.peer) cs).length <
      (if p.marked x.peer then p.priorityCapacity else p.ordinaryCapacity))
    (hquota : p.marked x.peer = true →
      ((poolConnections p true cs).filter fun c => c.peer = x.peer).length < p.priorityPeerLimit x.peer) :
    PoolsOk p (cs ++ [x]) := by
  obtain ⟨hw, hc, hpr, hor, hpeer⟩ := h
  refine ⟨hw, by rw [clients_append_server _ _ hx]; exact hc, ?_, ?_, ?_⟩
  · by_cases hm : p.marked x.peer = true
    · rw [pool_append_add p true cs x ⟨hx, hm⟩]
      simp only [hm, ↓reduceIte] at hroom
      simp; omega
    · rw [pool_append_same p true cs x (fun ⟨_, h⟩ => hm h)]; exact hpr
  · by_cases hm : p.marked x.peer = false
    · rw [pool_append_add p false cs x ⟨hx, hm⟩]
      simp only [hm, Bool.false_eq_true, ↓reduceIte] at hroom
      simp; omega
    · rw [pool_append_same p false cs x (fun ⟨_, h⟩ => hm h)]; exact hor
  · intro peer hmp
    by_cases hm : p.marked x.peer = true
    · rw [pool_append_add p true cs x ⟨hx, hm⟩, List.filter_append]
      by_cases hpe : x.peer = peer
      · subst hpe
        have := hquota hm
        simp; omega
      · simp [hpe]; exact hpeer peer hmp
    · rw [pool_append_same p true cs x (fun ⟨_, h⟩ => hm h)]; exact hpeer peer hmp

theorem listening_lt {ports : List Nat} {cs : List TcpConnection} (h : TcpConnectionsOk ports cs) {pt : Nat}
    (hp : pt ∈ ports) : pt < 65536 := (h.1.2.2 pt hp).2

/-- Every incoming connection request reaches an allowed outcome, from
every well-formed pool ([TCP] 4.2.1.1, 4.2.3). -/
theorem accept_total (p : ConnectionPolicy) (ports : List Nat) (cs : List TcpConnection)
    (x : TcpConnection) (hcs : TcpConnectionsOk ports cs) (hp : PoolsOk p cs) (hrole : x.role = .server)
    (hport : x.localPort ∈ ports) (hr1 : 1 ≤ x.remotePort) (hr2 : x.remotePort < 65536)
    (hid : x.id ∉ cs.map TcpConnection.id) (hnew : ∀ c ∈ cs, c.openedAt ≤ x.openedAt) :
    ∃ cs' accepted, AcceptConnection p ports cs x cs' accepted := by
  have hlt := listening_lt hcs hport
  have hcon : TcpConnectionsOk ports (cs ++ [x]) :=
    connectionsOk_append hcs hid hlt hr1 hr2 (by rw [hrole]; exact hport) (fun h => by rw [hrole] at h; cases h)
  have pre := fun cs' acc (h1 : TcpConnectionsOk ports cs') (h2 : PoolsOk p cs')
      (hb : if ¬ ConnectionAuthorized p.securityMode p.permission x.peer then acc = false ∧ cs' = cs
        else if p.marked x.peer then
          if (poolConnections p true cs).length < p.priorityCapacity ∧
             ((poolConnections p true cs).filter fun c => c.peer = x.peer).length <
               p.priorityPeerLimit x.peer then acc = true ∧ cs' = cs ++ [x]
          else acc = false ∧ cs' = cs
        else if (poolConnections p false cs).length < p.ordinaryCapacity then acc = true ∧ cs' = cs ++ [x]
        else if p.ordinaryCapacity = 0 then acc = false ∧ cs' = cs
        else acc = true ∧ ∃ oldest ∈ poolConnections p false cs,
          (∀ c ∈ poolConnections p false cs, oldest.openedAt ≤ c.openedAt) ∧
          cs' = (cs.filter fun c => c.id ≠ oldest.id) ++ [x]) =>
    (⟨cs', acc, hcs, hp, h1, h2, hrole, hport, hr1, hr2, hid, hnew, hb⟩ :
      ∃ cs' accepted, AcceptConnection p ports cs x cs' accepted)
  by_cases ha : ConnectionAuthorized p.securityMode p.permission x.peer
  · by_cases hm : p.marked x.peer = true
    · by_cases hroom : (poolConnections p true cs).length < p.priorityCapacity ∧
          ((poolConnections p true cs).filter fun c => c.peer = x.peer).length < p.priorityPeerLimit x.peer
      · exact pre (cs ++ [x]) true hcon
          (poolsOk_append hp hrole (by simp only [hm, ↓reduceIte]; exact hroom.1) (fun _ => hroom.2))
          (by simp [ha, hm, hroom])
      · exact pre cs false hcs hp (by simp only [ha, hm, hroom]; simp)
    · have hm' : p.marked x.peer = false := by simpa using hm
      by_cases hroom : (poolConnections p false cs).length < p.ordinaryCapacity
      · exact pre (cs ++ [x]) true hcon
          (poolsOk_append hp hrole (by simp only [hm', Bool.false_eq_true, ↓reduceIte]; exact hroom)
            (fun h => by rw [hm'] at h; cases h))
          (by simp [ha, hm', hroom])
      · by_cases hz : p.ordinaryCapacity = 0
        · exact pre cs false hcs hp (by simp [ha, hm', hz])
        · -- the ordinary pool is full: the oldest ordinary connection makes room
          have hne : poolConnections p false cs ≠ [] := by
            intro he; rw [he] at hroom; simp at hroom; omega
          obtain ⟨o, ho, hmin⟩ := exists_oldest _ hne
          let cs1 := cs.filter fun c => c.id ≠ o.id
          have hcs1 := connectionsOk_filter (fun c => decide (c.id ≠ o.id)) hcs
          have hp1 := poolsOk_filter (fun c => decide (c.id ≠ o.id)) hp
          have hid1 : x.id ∉ cs1.map TcpConnection.id := fun hm1 =>
            hid ((List.filter_sublist.map _).subset hm1)
          have hcon1 : TcpConnectionsOk ports (cs1 ++ [x]) :=
            connectionsOk_append hcs1 hid1 hlt hr1 hr2 (by rw [hrole]; exact hport)
              (fun h => by rw [hrole] at h; cases h)
          have hshrink : (poolConnections p false cs1).length < (poolConnections p false cs).length := by
            unfold poolConnections
            rw [List.filter_filter]
            rw [show (fun a : TcpConnection => (a.role = .server && p.marked a.peer = false) &&
                decide (a.id ≠ o.id)) = fun a => decide (a.id ≠ o.id) &&
                (a.role = .server && p.marked a.peer = false) from funext fun a => Bool.and_comm _ _,
              ← List.filter_filter]
            rw [List.length_filter_lt_length_iff_exists]
            exact ⟨o, ho, by simp⟩
          have hpool := hp.2.2.2.1
          refine pre (cs1 ++ [x]) true hcon1
            (poolsOk_append hp1 hrole (by simp only [hm', Bool.false_eq_true, ↓reduceIte]; omega)
              (fun h => by rw [hm'] at h; cases h)) ?_
          simp only [ha, hm', hroom, hz, not_true_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨trivial, o, ho, hmin, rfl⟩
  · exact pre cs false hcs hp (by simp [ha])

/-- A client can open a connection whenever it picks a fresh source port
above 1024 ([TCP] 4.2.1.1, 4.2.1.2, figure 7). -/
theorem open_total (p : ConnectionPolicy) (ports : List Nat) (cs : List TcpConnection)
    (x : TcpConnection) (established : Bool) (hcs : TcpConnectionsOk ports cs) (hp : PoolsOk p cs)
    (hrole : x.role = .client) (hlo : 1024 < x.localPort) (hhi : x.localPort < 65536)
    (hr1 : 1 ≤ x.remotePort) (hr2 : x.remotePort < 65536) (hid : x.id ∉ cs.map TcpConnection.id)
    (hnew : ∀ c ∈ cs, c.openedAt ≤ x.openedAt)
    (hfresh : x.localPort ∉ (cs.filter fun c => c.role = .client).map TcpConnection.localPort) :
    ∃ cs' opened, OpenClientConnection p ports cs x cs' opened established := by
  have pre := fun cs' op (h1 : TcpConnectionsOk ports cs') (h2 : PoolsOk p cs')
      (hb : if established = false then op = false ∧ cs' = cs
        else if (cs.filter fun c => c.role = .client).length < p.clientCapacity then
          op = true ∧ cs' = cs ++ [x]
        else (op = false ∧ cs' = cs) ∨
          (op = true ∧ ∃ unused ∈ (cs.filter fun c => c.role = .client).filter TcpConnection.unused,
            cs' = (cs.filter fun c => c.id ≠ unused.id) ++ [x])) =>
    (⟨cs', op, hcs, hp, h1, h2, hrole, hlo, hhi, hr1, hr2, hid, hnew, hb⟩ :
      ∃ cs' opened, OpenClientConnection p ports cs x cs' opened established)
  by_cases he : established = false
  · exact pre cs false hcs hp (by simp [he])
  by_cases hroom : (cs.filter fun c => c.role = .client).length < p.clientCapacity
  · have hcon : TcpConnectionsOk ports (cs ++ [x]) :=
      connectionsOk_append hcs hid hhi hr1 hr2 (by rw [hrole]; exact hlo) (fun _ => hfresh)
    have hpools : PoolsOk p (cs ++ [x]) := by
      obtain ⟨hw, hc, hpr, hor, hpeer⟩ := hp
      have hsame : ∀ b, poolConnections p b (cs ++ [x]) = poolConnections p b cs :=
        fun b => pool_append_same p b cs x (fun ⟨h, _⟩ => by rw [hrole] at h; cases h)
      refine ⟨hw, ?_, by rw [hsame]; exact hpr, by rw [hsame]; exact hor, fun peer hm => by
        rw [hsame]; exact hpeer peer hm⟩
      rw [List.filter_append]
      simp [hrole]
      omega
    exact pre (cs ++ [x]) true hcon hpools (by simp [he, hroom])
  · exact pre cs false hcs hp (by simp [he, hroom])

/-! ## Everything at once -/

/-- A new client: up to four transactions, two retries, no connection yet. -/
def newClient : Client :=
  { maxTransactions := 4, maxRetries := 2, pending := [], connected := false, deviceIdStreams := [] }

theorem newClient_initial : ClientInitial newClient :=
  ⟨⟨⟨by simp [newClient], by decide, by decide, by simp [newClient], by simp [newClient]⟩,
    by simp [newClient], by simp [newClient]⟩, rfl, rfl, rfl⟩

/-- The connection policy: no access control, no marked peers, two
ordinary server connections and one client connection. -/
def demoPolicy : ConnectionPolicy :=
  { securityMode := false, permission := fun _ => none, marked := fun _ => false,
    priorityCapacity := 0, ordinaryCapacity := 2, priorityPeerLimit := fun _ => 0,
    prioritySlots := [], clientCapacity := 1 }

/-- A server connection from 10.0.0.2 and a client connection to 10.0.0.3. -/
def demoConnections : List TcpConnection :=
  [⟨1, 0x0A000002, 502, 40000, .server, 0, false⟩, ⟨2, 0x0A000003, 1025, 502, .client, 1, false⟩]

/-- A read request and its response, each one ADU in one TCP segment. -/
def demoRequestAdu : Adu := ⟨1, 0, 0xFF, [0x03, 0x00, 0x00, 0x00, 0x01]⟩

theorem demoPolicy_wf : demoPolicy.WellFormed :=
  ⟨by simp [demoPolicy], fun peer => by simp [demoPolicy]⟩

theorem demo_connections_ok : TcpConnectionsOk [502] demoConnections := by
  refine ⟨⟨by simp [defaultServerPort], by simp, by simp⟩, by decide, by decide, ?_⟩
  intro c hc
  simp only [demoConnections, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl <;> decide

theorem demo_pools_ok : PoolsOk demoPolicy demoConnections := by
  refine ⟨demoPolicy_wf, by decide, by decide, by decide, ?_⟩
  intro peer hm
  simp [demoPolicy] at hm

/-- The rules of the Modbus documents are satisfiable at once by behaviour
that does the work. A device that starts as a new server ([APP] 6.8.1,
6.9) has, for every request PDU, the step of `serve`, which the server
rules allow, and an allowed step for every request ADU; it answers a read
of a register it has with that register's value. A new client has, for
every event, the step of `act`, which the client rules allow, and sends a
read request on a demand. The configuration meets every connection, port,
address, socket and flow rule of [TCP] 4.1-4.3 and accepts a new peer. -/
theorem modbus_satisfiable :
    ServerInitial demoServer ∧
      (∀ pdu, ServerStep demoServer pdu (serve demoServer pdu).1 (serve demoServer pdu).2) ∧
      (∀ a, ∃ s' rsp, ServerAduStep demoServer a s' rsp) ∧
      (serve demoServer demoRequestAdu.pdu).2 = .normal (.readHoldingRegisters [42]) ∧
      ClientInitial newClient ∧
      (∀ ev, (∀ tg rq op, ev = .demand tg rq op → DemandOk newClient tg rq op) →
        ClientStep newClient ev (act newClient ev).1 (act newClient ev).2) ∧
      (act newClient (.demand .direct (.readHoldingRegisters 0 1))).2 =
        [.send ⟨0, 0, 0xFF, encodeRequest (.readHoldingRegisters 0 1)⟩] ∧
      ListeningPortsOk defaultServerPort [502] ∧ TcpConnectionsOk [502] demoConnections ∧
      PoolsOk demoPolicy demoConnections ∧
      AcceptConnection demoPolicy [502] demoConnections ⟨3, 0x0A000004, 502, 40001, .server, 2, false⟩
        (demoConnections ++ [⟨3, 0x0A000004, 502, 40001, .server, 2, false⟩]) true ∧
      IpConfigurationOk 0x0A000001 0xFF000000 0x0A0000FE ∧
      SocketBuffersOk 4096 4096 65536 ∧ SocketOptionsRecommended true true true ∧
      SeparateFlows [(1, FlowRole.server), (2, FlowRole.client)]
        [(1, false, AduKind.request), (1, true, AduKind.response),
         (2, true, AduKind.request), (2, false, AduKind.response)] ∧
      OneAduPerSegment [encodeAdu demoRequestAdu] ∧
      ClientConnectionLifetime false false false ∧
      AutomaticManagementByDefault false true ∧
      ClientConnectionsMinimal (fun _ => 1) demoConnections ∧
      RebootSourcePortsFresh [1024] demoConnections := by
  refine ⟨demoServer_initial, fun pdu => serve_step _ pdu demoServer_initial.1,
    fun a => serverAdu_total _ a demoServer_initial.1, rfl, newClient_initial,
    fun ev hd => act_step _ ev (inv_initial newClient_initial) hd, rfl,
    by unfold ListeningPortsOk defaultServerPort; decide, demo_connections_ok, demo_pools_ok, ?_,
    by unfold IpConfigurationOk; decide, by unfold SocketBuffersOk; decide,
    by unfold SocketOptionsRecommended; decide, ?_, ?_, by unfold ClientConnectionLifetime; decide,
    by unfold AutomaticManagementByDefault; decide, ?_, ?_⟩
  · refine ⟨demo_connections_ok, demo_pools_ok, ?_, ?_, rfl, by simp, by decide, by decide, by decide,
      ?_, ?_⟩
    · refine ⟨⟨by simp [defaultServerPort], by simp, by simp⟩, by decide, by decide, ?_⟩
      intro c hc
      simp only [demoConnections, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff,
        or_false] at hc
      rcases hc with rfl | rfl | rfl <;> decide
    · refine ⟨demoPolicy_wf, by decide, by decide, by decide, ?_⟩
      intro peer hm
      simp [demoPolicy] at hm
    · intro c hc
      simp only [demoConnections, List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with rfl | rfl <;> decide
    · simp [ConnectionAuthorized, demoPolicy, poolConnections, demoConnections]
  · refine ⟨by decide, ?_⟩
    intro conn sent k hm
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨.server, by simp, rfl⟩
    · exact ⟨.server, by simp, rfl⟩
    · exact ⟨.client, by simp, rfl⟩
    · exact ⟨.client, by simp, rfl⟩
  · refine ⟨[demoRequestAdu], fun a ha => ?_, by simp, fun b hb => hb⟩
    simp only [List.mem_singleton] at ha
    subst ha
    decide
  · intro peer
    simp only [demoConnections, List.filter_cons, List.filter_nil]
    split <;> split <;> simp_all
  · intro c hc
    simp only [demoConnections, List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl <;> simp

end Modbus.Witness

end
