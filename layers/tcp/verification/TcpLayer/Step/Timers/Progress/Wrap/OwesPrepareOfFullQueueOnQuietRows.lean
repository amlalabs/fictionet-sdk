import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Progress.OfferAfterTickNoneFacts
import TcpLayer.Lemmas.Timers.Progress.OfferFreshRecords
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareFullDeferredOwedResetStep
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareMixedQuietResetRows
import TcpLayer.Lemmas.Timers.Progress.Wrap.PrepareOfRowOffersWhenEmpty
import TcpLayer.Lemmas.Timers.Reset.OfferResetRel
import TcpLayer.Lemmas.Timers.Reset.OweWithResetExact
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.ChooseLenSecondLoop
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (effNow step_clock_eq effNow_val)
open TcpLayerTopTimersProgress (choose_len_facts prepare_none_inv)
open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerTopDataGeneralDefs (TcpObsEq)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersProgressWrap

variable {cookieKey : Option TcpCookieKey}

section OwedPrepare

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- Whenever `0 < s.owed_len.val` in a `TcpTopRel` state and `DEFERRED_OWED` is not actively
blocking at `effNow s now`, `Layer.prepare` directly returns `some hd` (`OwesPrepare`) with
zero dependency on row planning or `choose_rows_cold`. -/
theorem owes_prepare_of_owed_pos_no_def_owed
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (hRel : TcpTopRel mem laws config key cookieKey s l h)
    (hpos : 0 < s.owed_len.val)
    (hno_block : (s.deferred_mask &&& DEFERRED_OWED) = 0#u8 ∨ s.deferred_at ≠ effNow s now) :
    Machines.Calls.OwesPrepare (tcpTakes mem) s now := by
  obtain ⟨_, _, _, -, -, -, -, -, -, -, -, hprep⟩ := prepare_owed_reset_spec mem now hRel hpos hno_block
  exact ⟨_, _, hprep⟩

/-- The native tail preserves the host history for a quiet row, or
records its reset when the queue has space. This applies to the row
written by a due tick as well as to a row that was already quiet. -/
theorem offer_tail_reset_or_quiet_records
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (now : U64) (rel : TcpTopRel mem laws config key cookieKey s l h) (slot : SlotSome mem s i row)
    (writer : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back))
    (quiet : row.owes = false ∨ row.reset ≠ .None)
    [noCookie : NoCookieKey cookieKey] :
    let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
    ∃ length after es, TcpLayerTopTimersProgress.offerTail mem s i (TcpLayerStepClock.clockAt now) row back = ok (length, after) ∧
      TcpTopRel mem laws config key cookieKey after (l ++ es) h ∧ r.At (r.clock l now) es ∧
      OnTime r l es (r.clock l now) (r.clock l now) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro r
  obtain ⟨count, counted, inside, read⟩ := slot
  let written : Tcp M Bf Rn Rw Ow := { s with rows := back (some row) }
  have observed := same_row_writeback_obs mem laws read writer
  have kept := TcpLayerTopDataGeneralDefs.tcpTopRel_of_obsEq observed rel
  have emptySuffix
      (run : TcpLayerTopTimersProgress.offerTail mem s i (TcpLayerStepClock.clockAt now) row back = ok (none, written)) :
      ∃ length after es, TcpLayerTopTimersProgress.offerTail mem s i (TcpLayerStepClock.clockAt now) row back = ok (length, after) ∧
        TcpTopRel mem laws config key none after (l ++ es) h ∧ r.At (r.clock l now) es ∧
        OnTime r l es (r.clock l now) (r.clock l now) := by
    refine ⟨none, written, [], run, by simpa only [List.append_nil] using kept, ?_, ?_⟩
    · intro e member
      exact (List.not_mem_nil member).elim
    · intro recoverable
      simpa only [List.append_nil] using recoverable
  cases owes : row.owes with
  | false =>
    apply emptySuffix
    simp only [TcpLayerTopTimersProgress.offerTail, owes, Bool.false_eq_true, ↓reduceIte]
    rfl
  | true =>
    have reset := quiet.resolve_left (by simp [owes])
    cases shape : row.reset with
    | None => exact (reset shape).elim
    | Owed ends sequence tos hop present value echo =>
      have native : TcpLayerTopTimersProgress.offerTail mem s i (TcpLayerStepClock.clockAt now) row back =
          Tcp.offer_reset mem written i (TcpLayerStepClock.clockAt now) := by
        unfold TcpLayerTopTimersProgress.offerTail
        simp only [owes, shape, ↓reduceIte, bind_ok, uncurry_apply_pair, Bool.false_eq_true]
        have restored : ({ row with owes := true, reset := .Owed ends sequence tos hop present value echo } :
            conn.Conn Bf Rn) = row := by rw [← shape, ← owes]
        rw [restored]
      by_cases room : s.owed_len.val < ((owedLaw laws).view s.owed).length
      · have presentSlot : SlotSome mem written i row :=
          ⟨count, observed.2.1.trans counted, inside, (observed.2.2 i).trans read⟩
        obtain ⟨after, events, run, _, _, _, _, _, related, atNow, timely, _⟩ :=
          TcpLayerTopTimersReset.offer_reset_rel now i row ends sequence tos hop present value echo
            kept presentSlot shape room
        exact ⟨some _, after, events, native.trans run, related, atNow, timely⟩
      · have capacity := rel.clock_inv.owed_len_le
        have full : written.owed_len = Slice.len ((owedLaw laws).view written.owed) := by
          apply UScalar.eq_of_val_eq
          rw [Slice.len_val]
          change s.owed_len.val = ((owedLaw laws).view s.owed).length
          omega
        exact emptySuffix (native.trans (offer_reset_full_spec mem laws written i now full))

#print axioms offer_tail_reset_or_quiet_records

/-- A successful first offer ends the ordinary scan without visiting another slot. -/
theorem choose_len_of_first_row_offer
    {s after : Tcp M Bf Rn Rw Ow} {now : U64} {i count len : Usize}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (nonempty : (0#usize : Usize) < count)
    (first : i = if s.turn < count then s.turn else 0#usize)
    (empty : s.owed_len = 0#usize) (clear : s.deferred_mask = 0#u8)
    (offered : Tcp.offer mem s i (TcpLayerStepClock.clockAt now) = ok (some len, after)) :
    Tcp.choose_len mem s now = ok (some len, after) := by
  have start : (if s.turn < count then ok s.turn else ok 0#usize) = ok i := by
    rw [first]
    split <;> rfl
  simp only [TcpEffect.Tcp.choose_len_eq]
  rw [TcpLayerStepClock.clock_at_eq, bind_ok]
  simp only [empty, clear, lt_irrefl, decide_false, bne_self_eq_false, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, counted, bind_ok, nonempty, start]
  rw [TcpEffect.Tcp.choose_len_loop1_eq]
  simp only [offered, bind_ok, uncurry_apply_pair]

#print axioms choose_len_of_first_row_offer

/-- A fresh output selected by the first native offer supplies the actual prepare header and preserves its event suffix. -/
theorem prepare_first_fresh_offer
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {i count : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (now : U64) (relation : TcpTopRel mem laws config key cookieKey s l h)
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (first : i = if s.turn < count then s.turn else 0#usize)
    (empty : s.owed_len = 0#usize) (clear : s.deferred_mask = 0#u8)
    (slot : SlotSome mem s i row)
    (mutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back))
    (notDue : TcpLayerTier1.offerWakeActive row = true → effNow s now < row.timers.wake)
    (owes : row.owes = true) (noReset : row.reset = .None)
    (seated : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false)
    (plan : output.Plan) (planned : TcpLayerTopTimersWake.planOf mem row = ok (.Segment plan))
    (noRestart : TcpLayerTopTimersProgress.NoIdlePlanRestart mem row (effNow s now) plan)
    (fresh : plan.seq < row.send.max →
      ((plan.text > 0#u64) || ((plan.flags &&& (arrive.SYN ||| arrive.FIN)) != 0#u8)) = false)
    (built : output.Built) (len : Usize)
    (encoded : output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := effNow s now } plan = ok (some built))
    (length : output.Built.length built = ok len)
    [noCookie : NoCookieKey cookieKey] :
    let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
    let es : List (CallsEv Msg) := if TcpLayerStepClock.clockAt now > s.clock then [.clockTick (TcpLayerStepClock.clockAt now).val] else []
    let nextRow : conn.Conn Bf Rn := { row with now := effNow s now }
    let after : Tcp M Bf Rn Rw Ow := { s with
      rows := back (some nextRow), prepared := .Row i, built := built, clock := effNow s now }
    ∃ hd, (tcpTakes mem).LayerInst.prepare s now = ok (some hd, after) ∧ hd.len = len ∧
      TcpTopRel mem laws config key cookieKey after (l ++ es) h ∧ SlotSome mem after i nextRow ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro r es nextRow after
  obtain ⟨offered, kept, nextSlot, atEvents, timed⟩ :=
    TcpLayerTopTimersProgress.offer_fresh_records mem now relation slot mutable notDue owes noReset
      seated plan planned noRestart fresh built len encoded length
  obtain ⟨size, observed, inside, _⟩ := slot
  have sameCount := TcpLayerScoreboard.ok_inj (observed.symm.trans counted)
  subst size
  have nonempty : (0#usize : Usize) < count := Nat.lt_of_le_of_lt (Nat.zero_le i.val) inside
  have selected := choose_len_of_first_row_offer mem counted nonempty first empty clear offered
  have readBack : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows i = ok (some nextRow) := by
    obtain ⟨_, _, _, read⟩ := nextSlot
    exact read
  obtain ⟨hd, run, size⟩ := prepare_selected_row mem selected rfl readBack
  exact ⟨hd, run, size, kept, nextSlot, atEvents, timed⟩

#print axioms prepare_first_fresh_offer

/-- The native empty-queue scan carries the actual host log up to its first
selection or to exhaustion. The selected length keeps the evidence for
completing the corresponding output continuation. -/
theorem prepare_records_of_empty_queue_offers
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key cookieKey s l h)
    (count : Usize) (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (empty : s.owed_len = 0#usize)
    (Selected : Usize → Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → Prop)
    (offer : let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
      ∀ current prior i, TcpTopRel mem laws config key cookieKey current (l ++ prior) h → i < count →
      ∃ length next events, Tcp.offer mem current i (TcpLayerStepClock.clockAt now) = ok (length, next) ∧
        TcpTopRel mem laws config key cookieKey next ((l ++ prior) ++ events) h ∧
        r.At (r.clock l now) events ∧
        OnTime r (l ++ prior) events (r.clock l now) (r.clock l now) ∧
        ∀ len, length = some len → Selected len next ((l ++ prior) ++ events))
    [noCookie : NoCookieKey cookieKey] :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
    ∃ header after events, m.LayerInst.prepare s now = ok (header, after) ∧
      TcpTopRel mem laws config key cookieKey after (l ++ events) h ∧
      r.At (r.clock l now) events ∧
      OnTime r l events (r.clock l now) (r.clock l now) ∧
      ∀ hd, header = some hd → Selected hd.len after (l ++ events) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  exact (prepare_records_of_empty_queue_offers_at_prior mem now rel count counted empty Selected
    (fun current prior i priorRel _ inside => offer current prior i priorRel inside))

#print axioms prepare_records_of_empty_queue_offers

/-- With an empty owed queue and no deferrals, the first visited reset row
supplies the public header and all three prepare continuations. -/
theorem prepare_first_pending_reset_step
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (i count : Usize) (row : conn.Conn Bf Rn)
    (ends : conn.Ends) (sequence : U32) (tos : U8) (hop : Option U8)
    (present : Bool) (value echo : U32)
    (rel : TcpTopRel mem laws config key cookieKey s l h)
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (first : i = if s.turn < count then s.turn else 0#usize)
    (slot : SlotSome mem s i row)
    (empty : s.owed_len = 0#usize) (clear : s.deferred_mask = 0#u8)
    (future : TcpLayerTier1.offerWakeActive row = true → effNow s now < row.timers.wake)
    (owes : row.owes = true) (reset : row.reset = .Owed ends sequence tos hop present value echo)
    [noCookie : NoCookieKey cookieKey] :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
    let Rel := TcpTopRel mem laws config key cookieKey
    ∃ hd after es, m.LayerInst.prepare s now = ok (some hd, after) ∧
      Rel after (l ++ es) h ∧ r.At (r.clock l now) es ∧
      hd.len.val ≤ TcpProtoSpec.maxIpPayload ∧
      OnTime r l es (r.clock l now) (r.clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ after' out' es', m.LayerInst.emit after now out = ok (after', out') ∧
            out'.length = hd.len.val ∧
            Rel after' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∀ f : Nr, ∃ after' es', m.LayerInst.unsent after now f = ok after' ∧
          Rel after' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∃ after' es', m.LayerInst.deferred after now = ok after' ∧
          Rel after' (l ++ es ++ es') h ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  intro m r Rel
  have room : s.owed_len.val < ((owedLaw laws).view s.owed).length := by
    rw [empty]
    exact rel.clock_inv.owed_cap_pos
  obtain ⟨len, after, es, offered, prepared, positive, _, mask, _, afterRel, atEvents, onTime, head, headAt, lenEq⟩ :=
    offer_pending_reset_rel mem now i row ends sequence tos hop present value echo
      rel slot future owes reset room
  obtain ⟨size, sizeRead, bound, _⟩ := slot
  rw [counted] at sizeRead
  obtain rfl := ok_inj sizeRead
  have nonempty : (0#usize : Usize) < count := Nat.lt_of_le_of_lt (Nat.zero_le i.val) bound
  have selected := choose_len_of_first_row_offer mem counted nonempty first empty clear offered
  have deferral : after.deferred_mask ≠ 0#u8 → after.deferred_at = effNow after now := by
    rw [mask, clear]
    exact fun differs => (differs rfl).elim
  obtain ⟨hd, run, limit, emit, unsent, deferred⟩ :=
    prepare_selected_reset mem now len selected afterRel prepared positive deferral head headAt lenEq
  exact ⟨hd, after, es, run, afterRel, atEvents, limit, onTime, emit, unsent, deferred⟩

#print axioms prepare_first_pending_reset_step

/-- The deferred owed head stays behind the cold row scan. The real
preparation keeps the events of that scan even when it falls back to the
reset queue. -/
theorem prepare_records_of_deferred_owed_offers
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key cookieKey s l h)
    (positive : 0 < s.owed_len.val)
    (mask : (s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8)
    (deferred : s.deferred_at = effNow s now)
    (count : Usize) (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (offer : let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
      ∀ current prior i, TcpTopRel mem laws config key cookieKey current (l ++ prior) h →
      i < count →
      ∃ length next events, Tcp.offer mem current i (effNow s now) = ok (length, next) ∧
        TcpTopRel mem laws config key cookieKey next ((l ++ prior) ++ events) h ∧
        r.At (r.clock l now) events ∧
        OnTime r (l ++ prior) events (r.clock l now) (r.clock l now))
    [noCookie : NoCookieKey cookieKey] :
    let r := tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)
    ∃ header after events, (tcpTakes mem).LayerInst.prepare s now = ok (some header, after) ∧
      TcpTopRel mem laws config key cookieKey after (l ++ events) h ∧
      r.At (r.clock l now) events ∧ OnTime r l events (r.clock l now) (r.clock l now) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  exact (prepare_records_of_deferred_owed_offers_at_prior mem now rel positive mask deferred count counted
    (fun current prior i priorRel _ inside => offer current prior i priorRel inside))

#print axioms prepare_records_of_deferred_owed_offers

/-- Successful offers at each visited slot discharge the prepare obligation
of a nonempty owed queue, including when its head is deferred. -/
theorem owes_prepare_of_owed_pos_of_row_offers
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (rel : TcpTopRel mem laws config key cookieKey s l h) (positive : 0 < s.owed_len.val)
    (count : Usize) (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (Ready : Tcp M Bf Rn Rw Ow → Prop)
    (start : Ready (TcpLayerStepClock.stepped s now))
    (offer : ∀ current i, Ready current → i < count →
      ∃ offered next, Tcp.offer mem current i (effNow s now) = ok (offered, next) ∧ Ready next) :
    OwesPrepare (tcpTakes mem) s now := by
  by_cases mask : (s.deferred_mask &&& DEFERRED_OWED) = 0#u8
  · exact owes_prepare_of_owed_pos_no_def_owed mem now rel positive (.inl mask)
  by_cases deferred : s.deferred_at = effNow s now
  · let clocked := TcpLayerStepClock.stepped s now
    have clockedRows : clocked.rows = s.rows := by
      unfold clocked TcpLayerStepClock.stepped
      split <;> rfl
    have clockedCount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count clocked.rows = ok count := by
      rw [clockedRows, counted]
    obtain ⟨_, _, walked, _⟩ := choose_rows_cold_of_offer mem clocked (effNow s now) count clockedCount
      Ready (fun _ => True) start trivial (by
        intro current i ready bound
        obtain ⟨offered, next, offeredEq, nextReady⟩ := offer current i ready bound
        exact ⟨offered, next, offeredEq, nextReady, fun _ _ _ _ => trivial⟩)
    exact owes_prepare_of_deferred_owed_of_cold_walk mem now rel positive mask deferred walked
  · exact owes_prepare_of_owed_pos_no_def_owed mem now rel positive (.inr deferred)

#print axioms owes_prepare_of_owed_pos_of_row_offers

/-- A full reset queue can prepare its head even if deferred at the current
clock, when every row is quiet and any pending row reset is blocked by the
full queue. The cold scan is executed before the native reset fallback. -/
theorem owes_prepare_of_full_queue_on_quiet_rows
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (rel : TcpTopRel mem laws config key cookieKey s l h)
    (full : s.owed_len = Slice.len ((owedLaw laws).view s.owed))
    (quiet : ∀ i row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) →
      (¬ (row.timers.wake ≤ effNow s now ∧ TcpLayerTier1.offerWakeActive row = true) ∧
        (row.owes = false ∨ row.reset ≠ conn.Reset.None)) ∨
      (row.timers.wake ≤ effNow s now ∧ TcpLayerTier1.offerWakeActive row = true ∧
        (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 ∧ row.owes = false)) :
    OwesPrepare (tcpTakes mem) s now := by
  have positive : 0 < s.owed_len.val := by
    rw [full, Slice.len_val]
    exact rel.clock_inv.owed_cap_pos
  by_cases unblocked : (s.deferred_mask &&& DEFERRED_OWED) = 0#u8 ∨ s.deferred_at ≠ effNow s now
  · exact owes_prepare_of_owed_pos_no_def_owed mem now rel positive unblocked
  have deferred : s.deferred_at = effNow s now := by
    by_contra different
    exact unblocked (Or.inr different)
  have mask : (s.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 := fun eq => unblocked (Or.inl eq)
  obtain ⟨_, walked, _⟩ := cold_scan_of_full_queue_on_quiet_rows mem now rel full quiet
  exact owes_prepare_of_deferred_owed_of_cold_walk mem now rel positive mask deferred walked

#print axioms owes_prepare_of_full_queue_on_quiet_rows

end OwedPrepare

#print axioms owes_prepare_of_owed_pos_no_def_owed
end TcpLayerTopTimersProgressWrap
