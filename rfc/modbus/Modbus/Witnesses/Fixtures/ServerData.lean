import Modbus.Facts.Server
import WirePrelude

section

namespace Modbus
scoped instance (n : Nat) : OfNat Byte n := ⟨Wire.byte n⟩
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


end Modbus.Witness

end
