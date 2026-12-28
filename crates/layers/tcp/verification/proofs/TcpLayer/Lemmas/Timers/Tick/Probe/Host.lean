import TcpLayer.Lemmas.Timers.Tick.Probe.Step

/-! # A tick's host after its probe step

`probe_after_main`: a branch of the tick shows its main step on the host that holds the main
step's row (`written`); the probe step then takes that host to the one the tick leaves, and
the two steps' events are one suffix of the log. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTickRowForTake (raiseFlags)
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickHost

set_option autoImplicit false

namespace TcpLayerTopTimersTickProbe

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- The host with `row` written to the slot `back` came from, its flags raised. -/
abbrev written (s : Tcp M Bf Rn Rw Ow) (back : Option (conn.Conn Bf Rn) → Rw)
    (row : conn.Conn Bf Rn) : Tcp M Bf Rn Rw Ow :=
  raiseFlags row { s with rows := back (some row) }

/-- The probe step keeps a pending report and an owed advice. -/
theorem flags_kept {iR : core.convert.AsRef Bf (Slice U8)} {iM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {due : Prop} {main after : conn.Conn Bf Rn} {now : U64}
    (step : ProbeStep iR iM eR eM due main now after) :
    (main.reports.pending = true → after.reports.pending = true) ∧
    (main.incarnation.retrans.negative_advice_owed = true →
      after.incarnation.retrans.negative_advice_owed = true) := by
  have advice : main.incarnation.retrans.negative_advice_owed = true →
      TcpLayerRetransmitTimeout.adviceOwed main = true := fun owed => by
    unfold TcpLayerRetransmitTimeout.adviceOwed
    rw [owed, Bool.or_true]
  cases step with
  | none | early => exact ⟨id, id⟩
  | owed =>
    have counted : (main.reports.pending = true → (TcpEffect.timedOut main).reports.pending = true) ∧
        (main.incarnation.retrans.negative_advice_owed = true →
          (TcpEffect.timedOut main).incarnation.retrans.negative_advice_owed = true) := by
      rcases TcpEffect.timedOut_eq main with same | same <;> rw [same]
      · exact ⟨id, id⟩
      refine ⟨fun pending => ?_, advice⟩
      change (TcpLayerRetransmitTimeout.r1Reports main).pending = true
      unfold TcpLayerRetransmitTimeout.r1Reports
      split
      · rfl
      · exact pending
    exact counted
  | closed => exact ⟨fun _ => rfl, advice⟩

/-- The probe step keeps the state or closes the row. -/
theorem ProbeStep.state {iR : core.convert.AsRef Bf (Slice U8)}
    {iM : core.convert.AsMut Bf (Slice U8)} {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)} {due : Prop} {main after : conn.Conn Bf Rn}
    {now : U64} (step : ProbeStep iR iM eR eM due main now after) :
    after.state = main.state ∨ after.state = .Closed := by
  cases step with
  | none | early | owed => exact Or.inl rfl
  | closed => exact Or.inr rfl

/-- **The probe step after a branch's main step.** `es` are the main step's events. -/
theorem probe_after_main {s : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row main after : conn.Conn Bf Rn} {now : U64} {due : Prop}
    {back : Option (conn.Conn Bf Rn) → Rw} {cs : Nat → List (Inc Msg)}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ =
      ok (some row, back))
    (slot : SlotSome mem s at_ row) (clock : s.clock = now)
    (atNow : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val es)
    (own : ∀ e ∈ es,
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e)
    (timed : OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey))
      l es now.val now.val)
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu (written s back main) (l ++ es) h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu (written s back main) cs (l ++ es))
    (notBefore : NotBeforeInv deviceMtu mem laws (written s back main) cs (l ++ es))
    (dueInv : DueInv deviceMtu mem laws (written s back main) cs (l ++ es))
    (step : ProbeStep mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst due main now after)
    (ready : TcpEffect.probing main = true → due → ProbeReady main now)
    (timer : TcpEffect.probing main = true → due → ∀ inc, (cs (slotRecordId at_ main)).getLast? = some inc →
      ProbeTimer main inc.agreed (entries inc.log))
    (unexpired : TcpEffect.probing main = true → due → Unexpired (cs (slotRecordId at_ main)) now) :
    ∃ probes cs',
      TcpTopRel mem laws config key cookieKey deviceMtu (written s back after)
        (l ++ (es ++ probes)) h ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val
        (es ++ probes) ∧
      (∀ e ∈ es ++ probes,
        (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e) ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey))
        l (es ++ probes) now.val now.val ∧
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ (es ++ probes))) cs' (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu (written s back after) cs'
        (l ++ (es ++ probes)) ∧
      NotBeforeInv deviceMtu mem laws (written s back after) cs' (l ++ (es ++ probes)) ∧
      DueInv deviceMtu mem laws (written s back after) cs' (l ++ (es ++ probes)) ∧
      (∀ n, n ≠ slotRecordId at_ main → cs' n = cs n) ∧
      ProbeRecord laws (written s back after) main now after at_ cs cs' probes := by
  have first := slotUpdate_raise (laws := laws) (row1 := main) read
  have second := slotUpdate_raise (laws := laws) (row1 := after) read
  have kept := flags_kept step
  obtain ⟨probes, cs', rel', atNow', own', reads', rows', notBefore', due', off, timed', record⟩ :=
    rel_probe_step rel reads rows notBefore dueInv (first.clock.trans clock)
      ((slot_cases first slot at_ main).2 (Or.inl ⟨rfl, rfl⟩)) step ready timer unexpired
      (fun same => by rw [same]) (slotUpdate_again first second)
      (fun raised => by
        change (after.reports.pending || s.reports_owed) = true
        rcases Bool.or_eq_true _ _ ▸ raised with pending | before
        · rw [kept.1 pending, Bool.true_or]
        · rw [before, Bool.or_true])
      (fun raised => by
        change (after.incarnation.retrans.negative_advice_owed || s.advice_owed) = true
        rcases Bool.or_eq_true _ _ ▸ raised with owed | before
        · rw [kept.2 owed, Bool.true_or]
        · rw [before, Bool.or_true])
      (fun pending => by
        change (after.reports.pending || s.reports_owed) = true
        rw [pending, Bool.true_or])
      (fun owed => by
        change (after.incarnation.retrans.negative_advice_owed || s.advice_owed) = true
        rw [owed, Bool.true_or])
  have assoc : l ++ es ++ probes = l ++ (es ++ probes) := List.append_assoc l es probes
  rw [assoc] at rel' reads' rows' notBefore' due'
  refine ⟨probes, cs', rel', fun e found => ?_, fun e found => ?_, fun recoverable => ?_, reads',
    rows', notBefore', due', off, record⟩
  · exact (List.mem_append.mp found).elim (atNow e) (atNow' e)
  · exact (List.mem_append.mp found).elim (own e) (own' e)
  · rw [← assoc]
    exact timed' (timed recoverable)

end TcpLayerTopTimersTickProbe
