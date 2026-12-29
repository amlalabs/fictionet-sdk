import TcpLayer.Lemmas.Close.Abort.Steps
import TcpLayer.Lemmas.RowsInvPlus.Host.Steps
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.ClockFrame
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Close.Log
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Close.Spec.HostCloseSpec
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.RowsInvPlus.Kit
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Tcp.TcpErrorOf
import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Stream.NamedMut
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 3 (close): CLOSE and ABORT on a name that holds no connection

`call_close_stale_records` and `call_abort_stale_records` prove the `call_close` and
`call_abort` fields of `MeetsRfc` for every
configuration, in every state the invariant allows, for a name whose slot
holds no row, a row of another generation, or a row in CLOSED: the host
answers "connection does not exist" (or, for CLOSE on a CLOSED row with a
FIN still recorded, "connection closing"), logged as `hostRefused`, and
the invariant holds after (`TcpLayerTopCloseFrame.frame`). The `_records`
forms take the witness and give the records step (`CallOblRecords`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopCloseLog TcpLayerTopCloseFrame

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseStale

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- A row the rows store holds at `i` is in a slot below the count. -/
theorem slot_of_rows {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l) {i : Usize} {r : conn.Conn Bf Rn}
    (hr : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some r)) :
    SlotSome mem s i r := by
  obtain ⟨n, hn, -⟩ := hrows.count_ok
  refine ⟨n, hn, ?_, hr⟩
  by_contra hlt
  have h0 := laws.rows.2.2.1 s.rows n i hn (by omega)
  rw [hr] at h0
  exact absurd (Result.ok_injective h0) (by simp)

theorem slot_of_row {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {i : Usize} {r : conn.Conn Bf Rn}
    (hr : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some r)) :
    SlotSome mem s i r :=
  let ⟨_, _, rows, _⟩ := hrel.witness
  slot_of_rows rows hr

/-- A row that holds a report keeps `reports_owed` set: setting it again
changes nothing. -/
theorem reports_owed_of_slot {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    (queue : HostQueueInv mem laws s l) {i : Usize} {r : conn.Conn Bf Rn} (slot : SlotSome mem s i r) :
    (r.reports.pending || s.reports_owed) = s.reports_owed := by
  cases ho : s.reports_owed
  · rw [queue.reports_owed_sound ho i r slot, Bool.or_false]
  · exact Bool.or_true _

theorem reports_owed_keep {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {i : Usize} {r : conn.Conn Bf Rn}
    (hr : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some r)) :
    (r.reports.pending || s.reports_owed) = s.reports_owed :=
  reports_owed_of_slot hrel.host_queue (slot_of_row hrel hr)

/-- The host step of a call that moves the host clock to `now1` and leaves
every row as it was. -/
theorem step_same {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)}
    (clock : ClockInv mem laws config key cookieKey deviceMtu s l)
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) {now1 : U64} (hnow : s.clock.val ≤ now1.val) :
    Step mem s { s with clock := now1 } where
  key := rfl
  owed := rfl
  owed_len := rfl
  owed_start := rfl
  turn := rfl
  deferred_mask := rfl
  deferred_at := rfl
  reports_owed := rfl
  advice_owed := rfl
  clock_le := hnow
  count := rfl
  back := by
    intro j r' hj
    exact ⟨r', hj, rfl, Nat.le_refl _,
      Nat.le_trans (clock.row_now_le j r' (slot_of_rows rows hj)) hnow⟩
  fwd := by
    intro j r hj
    exact ⟨r, hj, rfl, Nat.le_refl _,
      Nat.le_trans (clock.row_now_le j r (slot_of_rows rows hj)) hnow⟩

/-- The host step of a call that moves the host clock to `now1` and the
clock of the row at slot `i` to `X`, writing it back (`RowSet`). -/
theorem step_rowset {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {now1 : U64} (hnow : s.clock.val ≤ now1.val)
    {t : Rw} {i : Usize} {r r1 : conn.Conn Bf Rn} {X : U64} {b : Bool}
    (hr : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some r))
    (hset : TcpLayerTopCloseSpec.RowSet mem s.rows t i r1)
    (hr1 : r1 = { r with now := X }) (hX1 : r.now.val ≤ X.val) (hX2 : X.val ≤ now1.val)
    (hb : b = s.reports_owed) :
    Step mem s { s with clock := now1, rows := t, reports_owed := b } where
  key := rfl
  owed := rfl
  owed_len := rfl
  owed_start := rfl
  turn := rfl
  deferred_mask := rfl
  deferred_at := rfl
  reports_owed := hb
  advice_owed := rfl
  clock_le := hnow
  count := hset.1
  back := by
    intro j r' hj
    rw [hset.2 j] at hj
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte] at hj
      obtain rfl := Option.some.inj (Result.ok_injective hj)
      exact ⟨r, hji ▸ hr, by rw [hr1], by rw [hr1]; exact hX1, by rw [hr1]; exact hX2⟩
    · simp only [hji, ↓reduceIte] at hj
      exact ⟨r', hj, rfl, Nat.le_refl _,
        Nat.le_trans (hrel.clock_inv.row_now_le j r' (slot_of_row hrel hj)) hnow⟩
  fwd := by
    intro j r0 hj
    by_cases hji : j = i
    · subst hji
      rw [hr] at hj
      obtain rfl := Option.some.inj (Result.ok_injective hj)
      refine ⟨r1, by rw [hset.2 j]; simp, by rw [hr1], by rw [hr1]; exact hX1,
        by rw [hr1]; exact hX2⟩
    · exact ⟨r0, by rw [hset.2 j]; simp only [hji, ↓reduceIte]; exact hj, rfl, Nat.le_refl _,
        Nat.le_trans (hrel.clock_inv.row_now_le j r0 (slot_of_row hrel hj)) hnow⟩

/-- A call refused for a name that holds no connection, logged as
`hostRefused` at the step's time: the `call` obligation, given the host's
answer and a state step that moves only clocks. -/
theorem callObl_refused_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {q : HostQ} (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer} {out' : List U8}
    {s' : Tcp M Bf Rn Rw Ow}
    (hcall : (tcpHostApi mem).call s now q = ok ((ans, out'), s'))
    (hstep : Step mem s s') (hclk : s'.clock.val = max s.clock.val (callTime now))
    (nm : Nat) (c : UserAsk) (why : CallError)
    (habove : ∀ done, tcpReading.above done (.call q) = .call nm c)
    (hup : tcpReading.up (.answer (ans, out')) (.user nm (.refused why)))
    {steps : Nat → HostA → List (CallsEv Msg)}
    (named : ∀ t, steps t (ans, out') = [.hostRefused t (.call nm c) why] := by intro t; rfl)
    (given : c = .receive → why = .connectionDoesNotExist := by nofun) :
    TcpLayerTopRowsInvPlus.CallStepsRecords mem laws config key cookieKey deviceMtu s cs l h now q steps := by
  have hltT : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l ≤
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := Nat.le_max_right _ _
  have hk := kept_refused config.receive_bytes key
    (t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) q (ans, out') nm c why habove hup
    hltT hrel.kept given
  have hne := neutral_hostRefused ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (.call nm c) why
  have hfr : TcpTopRel mem laws config key cookieKey deviceMtu s'
        (l ++ [.hostRefused ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (.call nm c) why])
        (h ++ [.above (.call q), .up (.answer (ans, out'))]) ∧
      HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (l ++ [.hostRefused ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (.call nm c) why]))
        cs (tcpCookieTags cookieKey) ∧
      RowsInv mem laws config key cookieKey deviceMtu s' cs
        (l ++ [.hostRefused ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (.call nm c) why]) ∧
      NotBeforeInv deviceMtu mem laws s' cs
        (l ++ [.hostRefused ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (.call nm c) why]) ∧
      DueInv deviceMtu mem laws s' cs
        (l ++ [.hostRefused ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (.call nm c) why]) := by
    have hh := toHostLog_neutral hne l []
    have ho := owedState_neutral hne l []
    have hp := pendingReports_neutral hne l []
    simp only [List.append_nil] at hh ho hp
    refine frame_with laws config hrel.hostInv hreads hrows hnb hdue hstep
      ⟨hh, ho, hp, fun _ _ hx => List.mem_append_left _ hx, hk.allowed.2.2.2.1, by owed_resets_kept,
        fun _ => (·.append)⟩ ?_
      (by rw [hclk]; exact hrel.clock_inv.max_call_lt_far now) hk
    rw [TcpLayerTopCloseLog.latest_append, latest_single]
    have h1 := hrel.clock_inv.clock_eq
    show s'.clock.val = max ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l)
      (max (callTime now) ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l))
    rw [hclk, h1]
    omega
  refine ⟨(ans, out'), s',
    [.hostRefused ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) (.call nm c) why],
    (named _).symm, hcall, hfr.1, ?_, ?_, cs, hfr.2.1, hfr.2.2.1, hfr.2.2.2.1, hfr.2.2.2.2,
    fun hrec => TcpLayerTopRowsInvPlusSteps.recordsInv_of_closeStep hrec hstep⟩
  · intro e he t' ht
    rw [List.mem_singleton] at he
    subst he
    cases ht
    rfl
  · exact TcpLayerTopDataKept.onTime_snoc_hostRefused now (.call nm c) why (by
      rintro _ ⟨⟩
      exact given rfl)

/-- `host_call` on CLOSE: the host clock steps, then `host_close`. -/
theorem api_close (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8) {now1 : U64}
    (hsc : Tcp.step_clock mem s now = ok (now1, { s with clock := now1 }))
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer} {s2 : Tcp M Bf Rn Rw Ow}
    (hcl : Tcp.host_close mem { s with clock := now1 } now1 nm = ok (ans, s2)) :
    (tcpHostApi mem).call s now (.Close nm, data) = ok ((ans, []), s2) := by
  simp [tcpHostApi, TcpProtoSpec.HostCalls.inPlaceCall, TcpEffect.Tcp.host_call_eq, hsc, hcl]

/-- `host_call` on ABORT: the host clock steps, then `host_abort`. -/
theorem api_abort (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8) {now1 : U64}
    (hsc : Tcp.step_clock mem s now = ok (now1, { s with clock := now1 }))
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer} {s2 : Tcp M Bf Rn Rw Ow}
    (hab : Tcp.host_abort mem { s with clock := now1 } now1 nm = ok (ans, s2)) :
    (tcpHostApi mem).call s now (.Abort nm, data) = ok ((ans, []), s2) := by
  simp [tcpHostApi, TcpProtoSpec.HostCalls.inPlaceCall, TcpEffect.Tcp.host_call_eq, hsc, hab]

/-- The public RELEASE call advances the host clock before releasing the named row. -/
theorem api_release (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8) {now1 : U64}
    (clock : Tcp.step_clock mem s now = ok (now1, { s with clock := now1 }))
    {answer : fictionet_interface_streams.tcp.TcpHostAnswer} {after : Tcp M Bf Rn Rw Ow}
    (release : Tcp.host_release mem { s with clock := now1 } now1 nm = ok (answer, after)) :
    (tcpHostApi mem).call s now (.Release nm, data) = ok ((answer, []), after) := by
  simp [tcpHostApi, TcpProtoSpec.HostCalls.inPlaceCall, TcpEffect.Tcp.host_call_eq, clock, release]

/-- Releasing an absent or stale name leaves the rows intact. -/
theorem call_release_stale_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    (stale : ∀ r, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some r) →
      ¬ TcpEffect.namesLiveRow nm r) :
    TcpLayerTopRowsInvPlus.CallStepsRecords mem laws config key cookieKey deviceMtu s cs l h now (.Release nm, data)
      (TcpLayerTopRowsInvPlus.releaseSteps mem s nm data) := by
  obtain ⟨now1, clock, time, _, _⟩ := TcpLayerStepClock.step_clock_spec mem s now
  have later : s.clock.val ≤ now1.val := by omega
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := now1 }
  obtain ⟨row, restore, lookup, mutation⟩ := laws.rows.1 s.rows nm.row
  have named : stream.Tcp.named_mut mem s1 nm =
      ok (none, fun _ => { s1 with rows := restore row }) := by
    apply (TcpEffect.named_mut_effect mem s1 nm _ _).mpr
    cases row with
    | none => exact .missing mutation
    | some r => exact .stale mutation (stale r lookup)
  have step : Step mem s { s1 with rows := restore row } := by
    cases row with
    | none =>
      rw [laws.rows.2.2.2 s1.rows nm.row restore mutation]
      exact step_same hrel.clock_inv hrows later
    | some r =>
      exact step_rowset hrel later lookup (laws.rows.2.1 s.rows nm.row r restore mutation r)
        (X := r.now) rfl (Nat.le_refl _)
        (Nat.le_trans (hrel.clock_inv.row_now_le _ r (slot_of_row hrel lookup)) later) rfl
  have call : (tcpHostApi mem).call s now (.Release nm, data) =
      ok ((.Refused .ConnectionDoesNotExist, []), { s1 with rows := restore row }) := by
    apply api_release s now nm data clock
    simp [TcpEffect.Tcp.host_release_eq, s1, named]
  exact callObl_refused_records hrel hreads hrows hnb hdue call step time (tcpNameId nm) .release
    .connectionDoesNotExist (fun _ => rfl) (Or.inr ⟨_, .connectionDoesNotExist, trivial, rfl⟩)

/-- The row's clock after a host call at `now1` moved it: `now1` if later. -/
theorem now_bump (r : conn.Conn Bf Rn) (now1 : U64) :
    r.now.val ≤ (if r.now.val < now1.val then now1 else r.now).val ∧
      (r.now.val ≤ now1.val → (if r.now.val < now1.val then now1 else r.now).val ≤ now1.val) := by
  by_cases h : r.now.val < now1.val
  · simp only [h, ↓reduceIte]; omega
  · simp only [h, ↓reduceIte]; omega

/-- **Phase 3, `call_close`, for a name that holds no connection**: no row
in its slot, ownership has ended, or the row is in CLOSED. -/
theorem call_close_stale_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    (hst : ∀ r, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some r) →
      TcpEffect.ownsName r nm.generation → r.state = conn.State.Closed) :
    TcpLayerTopRowsInvPlus.CallStepsRecords mem laws config key cookieKey deviceMtu s cs l h now (.Close nm, data)
      (TcpLayerTopRowsInvPlus.closeSteps mem s nm data) := by
  obtain ⟨now1, hsc, hnow1, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  have hle : s.clock.val ≤ now1.val := by omega
  have hclk : callTime now ≤ now1.val := by omega
  obtain ⟨ans, t, b, hcl, o, hrow, hnone, hmis, hmat⟩ :=
    TcpLayerTopCloseSpec.host_close_spec mem laws.rows { s with clock := now1 } now1 nm
  have hcall := api_close s now nm data hsc hcl
  cases o with
  | none =>
    obtain ⟨ha, ht, hb⟩ := hnone rfl
    subst ha ht hb
    exact callObl_refused_records hrel hreads hrows hnb hdue hcall (step_same hrel.clock_inv hrows hle) hnow1 (tcpNameId nm) .close
      .connectionDoesNotExist (fun _ => rfl) (Or.inr ⟨_, .connectionDoesNotExist, trivial, rfl⟩)
  | some r =>
    by_cases hg : TcpEffect.ownsName r nm.generation
    · obtain ⟨res, r1, hc, hset, hb, -, herr⟩ := hmat r rfl hg
      have hsta : r.state = conn.State.Closed := hst r hrow hg
      obtain ⟨X, hXdef⟩ : ∃ X : U64, X = if r.now.val < now1.val then now1 else r.now := ⟨_, rfl⟩
      rw [← hXdef] at hc
      obtain ⟨res', r1', hc', hfin, hnofin, -, -, -, -, -⟩ :=
        TcpLayerTopCloseSpec.close_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst { r with now := X }
      rw [hc] at hc'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc')
      have hX := now_bump r now1
      rw [← hXdef] at hX
      have hr1 : r1 = { r with now := X } := by
        by_cases hf : r.send.fin = conn.Fin.None
        · exact (hnofin hf hsta).2
        · exact (hfin hf).2
      have hb' : b = s.reports_owed := by
        rw [hb, hr1]
        show (r.reports.pending || s.reports_owed) = s.reports_owed
        exact reports_owed_keep hrel hrow
      have hstep := step_rowset hrel hle hrow hset hr1 hX.1 (hX.2 (Nat.le_trans
        (hrel.clock_inv.row_now_le _ r (slot_of_row hrel hrow)) hle)) hb'
      by_cases hf : r.send.fin = conn.Fin.None
      · have hres := (hnofin hf hsta).1
        obtain ⟨te, hte, hans⟩ := herr _ hres
        simp only [TcpEffect.tcp_error_of_eq, Result.ok.injEq] at hte
        subst hte hans
        exact callObl_refused_records hrel hreads hrows hnb hdue hcall hstep hnow1 (tcpNameId nm) .close
          .connectionDoesNotExist (fun _ => rfl) (Or.inr ⟨_, .connectionDoesNotExist, trivial, rfl⟩)
      · have hres := (hfin hf).1
        obtain ⟨te, hte, hans⟩ := herr _ hres
        simp only [TcpEffect.tcp_error_of_eq, Result.ok.injEq] at hte
        subst hte hans
        exact callObl_refused_records hrel hreads hrows hnb hdue hcall hstep hnow1 (tcpNameId nm) .close
          .connectionClosing (fun _ => rfl) (Or.inr ⟨_, .connectionClosing, trivial, rfl⟩)
    · obtain ⟨ha, hb, hset⟩ := hmis r rfl hg
      subst ha
      have hstep := step_rowset hrel hle hrow hset (X := r.now) rfl (Nat.le_refl _)
        (Nat.le_trans (hrel.clock_inv.row_now_le _ r (slot_of_row hrel hrow)) hle) hb
      exact callObl_refused_records hrel hreads hrows hnb hdue hcall hstep hnow1 (tcpNameId nm) .close
        .connectionDoesNotExist (fun _ => rfl) (Or.inr ⟨_, .connectionDoesNotExist, trivial, rfl⟩)

/-- **Phase 3, `call_abort`, for a name that holds no connection**: no row
in its slot, ownership has ended, or the row is in CLOSED. -/
theorem call_abort_stale_records {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data : Slice U8)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hnb : NotBeforeInv deviceMtu mem laws s cs l) (hdue : DueInv deviceMtu mem laws s cs l)
    (hst : ∀ r, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some r) →
      TcpEffect.ownsName r nm.generation → r.state = conn.State.Closed) :
    TcpLayerTopRowsInvPlus.CallStepsRecords mem laws config key cookieKey deviceMtu s cs l h now (.Abort nm, data)
      (TcpLayerTopRowsInvPlus.abortSteps mem s nm data) := by
  obtain ⟨now1, hsc, hnow1, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  have hle : s.clock.val ≤ now1.val := by omega
  have hclk : callTime now ≤ now1.val := by omega
  obtain ⟨ans, t, b, hab, o, hrow, hnone, hmis, hmat⟩ :=
    TcpLayerTopCloseSpec.host_abort_spec mem laws.rows { s with clock := now1 } now1 nm
  have hcall := api_abort s now nm data hsc hab
  cases o with
  | none =>
    obtain ⟨ha, ht, hb⟩ := hnone rfl
    subst ha ht hb
    exact callObl_refused_records hrel hreads hrows hnb hdue hcall (step_same hrel.clock_inv hrows hle) hnow1 (tcpNameId nm) .abort
      .connectionDoesNotExist (fun _ => rfl) (Or.inr ⟨_, .connectionDoesNotExist, trivial, rfl⟩)
        (named := fun _ => TcpLayerTopRowsInvPlus.abortSteps_stale (TcpLayerTopRowsInvPlus.liveRow_none hrow))
  | some r =>
    by_cases hg : TcpEffect.ownsName r nm.generation
    · have hsta : r.state = conn.State.Closed := hst r hrow hg
      obtain ⟨-, htw_false⟩ := hmat r rfl hg
      obtain ⟨res, r1, hc, hset, hb, -, herr⟩ := htw_false (by simp [TcpLayerTopCloseSpec.isTimeWaitDue, hsta])
      obtain ⟨X, hXdef⟩ : ∃ X : U64, X = if r.now.val < now1.val then now1 else r.now := ⟨_, rfl⟩
      rw [← hXdef] at hc
      obtain ⟨res', r1', hc', hclosed, -⟩ :=
        TcpLayerTopCloseSpec.abort_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst { r with now := X }
      rw [hc] at hc'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hc')
      have hX := now_bump r now1
      rw [← hXdef] at hX
      obtain ⟨hres, hr1⟩ := hclosed hsta
      have hb' : b = s.reports_owed := by
        rw [hb, hr1]
        show (r.reports.pending || s.reports_owed) = s.reports_owed
        exact reports_owed_keep hrel hrow
      have hstep := step_rowset hrel hle hrow hset hr1 hX.1 (hX.2 (Nat.le_trans
        (hrel.clock_inv.row_now_le _ r (slot_of_row hrel hrow)) hle)) hb'
      obtain ⟨te, hte, hans⟩ := herr _ hres
      simp only [TcpEffect.tcp_error_of_eq, Result.ok.injEq] at hte
      subst hte hans
      exact callObl_refused_records hrel hreads hrows hnb hdue hcall hstep hnow1 (tcpNameId nm) .abort
        .connectionDoesNotExist (fun _ => rfl) (Or.inr ⟨_, .connectionDoesNotExist, trivial, rfl⟩)
        (named := fun _ => TcpLayerTopRowsInvPlus.abortSteps_stale (TcpLayerTopRowsInvPlus.liveRow_closed hrow hsta))
    · obtain ⟨ha, hb, hset⟩ := hmis r rfl hg
      subst ha
      have hstep := step_rowset hrel hle hrow hset (X := r.now) rfl (Nat.le_refl _)
        (Nat.le_trans (hrel.clock_inv.row_now_le _ r (slot_of_row hrel hrow)) hle) hb
      exact callObl_refused_records hrel hreads hrows hnb hdue hcall hstep hnow1 (tcpNameId nm) .abort
        .connectionDoesNotExist (fun _ => rfl) (Or.inr ⟨_, .connectionDoesNotExist, trivial, rfl⟩)
        (named := fun _ => TcpLayerTopRowsInvPlus.abortSteps_stale (TcpLayerTopRowsInvPlus.liveRow_stale hrow hg))

theorem callObl_refused {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {q : HostQ} (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    {ans : fictionet_interface_streams.tcp.TcpHostAnswer} {out' : List U8}
    {s' : Tcp M Bf Rn Rw Ow}
    (hcall : (tcpHostApi mem).call s now q = ok ((ans, out'), s'))
    (hstep : Step mem s s') (hclk : s'.clock.val = max s.clock.val (callTime now))
    (nm : Nat) (c : UserAsk) (why : CallError)
    (habove : ∀ done, tcpReading.above done (.call q) = .call nm c)
    (hup : tcpReading.up (.answer (ans, out')) (.user nm (.refused why)))
    (given : c = .receive → why = .connectionDoesNotExist := by nofun) :
    CallObl mem laws config key cookieKey deviceMtu s l h now q := by
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hrel.witness
  exact (callObl_refused_records (steps := fun t _ => [.hostRefused t (.call nm c) why])
    hrel hreads hrows hnb hdue hcall hstep hclk nm c why habove hup (given := given)).toObl.toCallObl

end TcpLayerTopCloseStale

#print axioms TcpLayerTopCloseStale.call_close_stale_records
#print axioms TcpLayerTopCloseStale.call_abort_stale_records
#print axioms TcpLayerTopCloseStale.call_release_stale_records
