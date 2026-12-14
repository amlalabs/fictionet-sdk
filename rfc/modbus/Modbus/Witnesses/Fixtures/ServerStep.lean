import Modbus.Witnesses.Fixtures.ServerData

section

set_option autoImplicit false

namespace Modbus.Witness
open Modbus Modbus.RoundTrip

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
