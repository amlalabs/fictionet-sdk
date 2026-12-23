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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Lemmas.Timers.Tick.Rto
import TcpLayer.Lemmas.Timers.Tick.Slot
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.Timers.Wake
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Tcp.PlanRow
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Effect.Tcp.OfferAfterTick
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerHostWalks (walk)
open TcpLayerTopTimersWake (Hot planOf MinIn earliest_loop_spec)
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersPlan (pull_ne_taken pull_clock_le)
open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerTopTimersTickSlot (ActiveAt SlotInv)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersProgress

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section WalkFacts

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- The step `Tcp.offer` and `Tcp.offer_after_tick` take on the row `row` read at `at_`
through `row_mut` (with write-back `back`): plan a segment when the row owes one,
offer a reset when it owes one of those, and otherwise write the row back. This is
the source text of that step, so a hypothesis about either function's tail is a
hypothesis about `offerTail` by unfolding. -/
def offerTail (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (row : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) : Result (Option Usize × Tcp M Bf Rn Rw Ow) :=
  if row.owes
  then do
    let (r, b) ←
      match row.reset with
      | conn.Reset.None => ok (conn.Reset.None, true)
      | conn.Reset.Owed _ _ _ _ _ _ _ => ok (row.reset, false)
    if b
    then
      let (i, eff) ←
        if now > s.clock
        then ok (now, now)
        else ok (s.clock, s.clock)
      let (res, c, b1) ←
        plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst
          { row with reset := r } s.key s.built eff
      let (built, selected, flags) ← offerReplan mem s eff c b1 res
      if flags != 1#u8
      then
        let t := back (some selected)
        ok (none, { s with rows := t, built := built, clock := i })
      else
        let i1 ← output.Built.length built
        let t := back (some selected)
        ok (some i1, { s with rows := t, prepared := .Row at_, built := built, clock := i })
    else
      let t := back (some { row with reset := r })
      Tcp.offer_reset mem { s with rows := t } at_ now
  else
    let t := back (some row)
    ok (none, { s with rows := t })

/-- The host state `Tcp.offer_after_tick` hands its planning tail: the ticked row `row1`
written back at the slot, the report and advice flags raised from the tick, and the clock at
`eff`. -/
def afterTick (s : Tcp M Bf Rn Rw Ow) (back : Option (conn.Conn Bf Rn) → Rw)
    (row1 : conn.Conn Bf Rn) (reported advised : Bool) (eff : U64) : Tcp M Bf Rn Rw Ow :=
  { s with
    rows := back (some row1)
    reports_owed := reported || s.reports_owed
    advice_owed := advised || s.advice_owed
    clock := eff }

/-- `Tcp.offer_after_tick` on a present row is `tick_if_not_deferred` followed by the
planning tail `offerTail` on `afterTick`. The one place the body of
`Tcp.offer_after_tick` is unfolded. -/
theorem offer_after_tick_tail
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now eff : U64) (row row1 : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (reported advised : Bool)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (htick : tick_if_not_deferred mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row eff = ok ((reported, advised), row1)) :
    Tcp.offer_after_tick mem s at_ now eff =
      (do
        let (o1, back1) ← mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
          (afterTick s back row1 reported advised eff).rows at_
        match o1 with
        | none => ok (none, { afterTick s back row1 reported advised eff with rows := back1 none })
        | some row2 => offerTail mem (afterTick s back row1 reported advised eff) at_ now row2 back1) := by
  simp only [TcpEffect.Tcp.offer_after_tick_eq]
  rw [hmut, bind_ok]
  simp only [uncurry_apply_pair, htick, bind_ok]
  cases reported <;> cases advised <;>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, afterTick,
      Bool.true_or, Bool.false_or]
  all_goals
    congr 1
    funext p
    rcases p with ⟨o1, back1⟩
    cases o1 with
    | none => rfl
    | some row2 =>
      unfold offerTail
      rfl

/-- The frame of `afterTick`: only the rows, the two flags and the clock change; the rows
keep their count and every row but the one at `at_`, which holds `row1`. -/
theorem afterTick_facts
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (eff : U64) (row row1 : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (reported advised : Bool)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back)) :
    let self1 := afterTick s back row1 reported advised eff
    self1.clock = eff ∧ self1.owed_len = s.owed_len ∧ self1.deferred_mask = s.deferred_mask ∧
    self1.deferred_at = s.deferred_at ∧ self1.turn = s.turn ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self1.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
    (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row self1.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row self1.rows at_ = ok (some row1) := by
  obtain ⟨hc1, hread1⟩ := hRows.2.1 s.rows at_ row back hmut row1
  refine ⟨rfl, rfl, rfl, rfl, rfl, hc1, fun j hj => ?_, ?_⟩
  · change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row1)) j = _
    rw [hread1 j]; simp [hj]
  · change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row1)) at_ = _
    rw [hread1 at_]; simp

/-- The actual offer reaches its planner without ticking a future or absent timer. -/
theorem offer_of_not_due
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} (now : U64)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back))
    (notDue : TcpLayerTier1.offerWakeActive row = true →
      effNow s now < row.timers.wake) :
    Tcp.offer mem s i (TcpLayerStepClock.clockAt now) = offerTail mem s i (TcpLayerStepClock.clockAt now) row back := by
  simp only [TcpEffect.Tcp.offer_eq]
  rw [read, bind_ok]
  simp only [uncurry_apply_pair]
  by_cases active : TcpLayerTier1.offerWakeActive row = true
  · simp only [active, ↓reduceIte]
    have future : ¬ (row.timers.wake ≤ effNow s now) := Nat.not_le_of_lt (notDue active)
    simp only [offer_effective_clock, bind_ok, future, ↓reduceIte]
    rfl
  · simp only [active, ↓reduceIte]
    rfl

#print axioms offer_of_not_due

/-- A row that owes no output is written back with the same observations and histories. -/
theorem offer_tail_not_owed_records
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {cs : Nat → List (Inc Msg)} {at_ : Usize} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (now : U64) (relation : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (notBefore : NotBeforeInv deviceMtu mem laws s cs l) (due : DueInv deviceMtu mem laws s cs l)
    (slot : SlotSome mem s at_ row)
    (mutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (quiet : row.owes = false) :
    let after := { s with rows := back (some row) }
    offerTail mem s at_ (TcpLayerStepClock.clockAt now) row back = ok (none, after) ∧
    TcpLayerTopTimersTickFrame.SlotUpdate mem s after at_ row ∧
    TcpTopRel mem laws config key cookieKey deviceMtu after l h ∧
    HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) ∧
    RowsInv mem laws config key cookieKey deviceMtu after cs l ∧
    NotBeforeInv deviceMtu mem laws after cs l ∧ DueInv deviceMtu mem laws after cs l ∧
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) [] ∧
    OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l []
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) := by
  dsimp only
  have update := offer_slot_update mem (laws := laws) (row := row) mutable
  obtain ⟨relation', rows', notBefore', due'⟩ :=
    TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records relation reads rows notBefore due slot update
      (fun yes => yes) (fun yes => yes) rfl rfl rfl rfl rfl rfl rfl rfl
      (fun _ matched => matched) (fun invariant => invariant)
  refine ⟨?_, update, relation', reads, rows', notBefore', due', ?_, ?_⟩
  · simp only [offerTail, quiet, Bool.false_eq_true, ↓reduceIte]
  · intro _ member
    cases member
  · intro recoverable
    simpa only [List.append_nil] using recoverable

#print axioms offer_tail_not_owed_records

theorem offer_tail_planned_nothing
    {s : Tcp M Bf Rn Rw Ow} {at_ : Usize} {row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} (now : U64)
    (owes : row.owes = true) (noReset : row.reset = conn.Reset.None)
    (atTime : row.now = effNow s now)
    (seated : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok false)
    (nothing : planOf mem row = ok output.Planned.Nothing) :
    offerTail mem s at_ (TcpLayerStepClock.clockAt now) row back =
      ok (none, { s with rows := back (some { row with owes := false }), clock := effNow s now }) := by
  obtain ⟨_, kept, planned⟩ := plan_row_nothing_spec mem row s.key s.built (effNow s now) seated nothing
  obtain rfl := kept atTime
  have sameRow : ({ row with owes := true, reset := conn.Reset.None } : conn.Conn Bf Rn) = row := by
    rw [← owes, ← noReset]
  unfold offerTail
  simp only [owes, noReset, ↓reduceIte, bind_ok, uncurry_apply_pair, sameRow]
  unfold effNow at planned ⊢
  by_cases advanced : TcpLayerStepClock.clockAt now > s.clock
  all_goals
    simp only [advanced, ↓reduceIte, bind_ok, uncurry_apply_pair] at planned ⊢
    rw [planned]
    simp [offerReplan, PLAN_AGAIN_eq, bind_ok, uncurry_apply_pair, ↓reduceIte, noReset]

/-- `offerTail` returning `none`: the clock moves forward to at most `max s.clock now`,
only the row at `at_` may change, and ordinary planning preserves its flight timer. -/
theorem offer_tail_none
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (row : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (h : offerTail mem s at_ (TcpLayerStepClock.clockAt now) row back = ok (none, s1)) :
    s.clock.val ≤ s1.clock.val ∧
    s1.clock.val ≤ max s.clock.val (callTime now) ∧
    s1.owed_len = s.owed_len ∧
    s1.deferred_mask = s.deferred_mask ∧
    s1.deferred_at = s.deferred_at ∧
    s1.turn = s.turn ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
    (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) ∧
    (row.reset = .None → ∃ after,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some after) ∧
      after.timers.retransmit = row.timers.retransmit) := by
  unfold offerTail at h
  cases howes : row.owes with
  | false =>
    simp only [howes, Bool.false_eq_true, ↓reduceIte] at h
    rcases Prod.mk.inj (ok_inj h) with ⟨_, hs⟩; subst hs
    obtain ⟨hc1, hread1⟩ := hRows.2.1 s.rows at_ row back hmut row
    exact ⟨le_refl _, Nat.le_max_left _ _, rfl, rfl, rfl, rfl, hc1,
      fun j hj => by rw [hread1 j]; simp [hj],
      fun _ => ⟨row, by rw [hread1 at_]; simp, rfl⟩⟩
  | true =>
    simp only [howes, ↓reduceIte] at h
    obtain ⟨⟨r, b1⟩, resetChoice, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    cases b1 with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨⟨i_clk, eff2⟩, hie, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hic_v : i_clk.val = max (callTime now) s.clock.val := by
        split at hie
        · rename_i hgt; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hie)
          have : s.clock.val < (TcpLayerStepClock.clockAt now).val := hgt; have := TcpLayerStepClock.clockAt_val now; omega
        · rename_i hgt; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hie)
          have : ¬ s.clock.val < (TcpLayerStepClock.clockAt now).val := hgt; have := TcpLayerStepClock.clockAt_val now; omega
      obtain ⟨⟨first, selected, firstBuilt⟩, planned, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨b3, c, res⟩, replanned, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      have timer : c.timers.retransmit = row.timers.retransmit :=
        (offer_replan_facts mem s eff2 { row with owes := true, reset := r } selected c
          firstBuilt b3 first res planned replanned).1
      by_cases ready : res = 1#u8
      case' neg =>
        have empty : (res != 1#u8) = true := bne_iff_ne.mpr ready
        simp only [empty, ↓reduceIte] at h
        rcases Prod.mk.inj (ok_inj h) with ⟨_, hs⟩; subst hs
        obtain ⟨hc1, hread1⟩ := hRows.2.1 s.rows at_ row back hmut c
        exact ⟨by change s.clock.val ≤ i_clk.val; omega,
          by change i_clk.val ≤ _; omega, rfl, rfl, rfl, rfl, hc1,
          fun j hj => by rw [hread1 j]; simp [hj],
          fun _ => ⟨c, by rw [hread1 at_]; simp, timer⟩⟩
      case' pos =>
        simp only [ready, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        cases (Prod.mk.inj (ok_inj h)).1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hc1, hread1⟩ := hRows.2.1 s.rows at_ row back hmut { row with owes := true, reset := r }
      obtain ⟨h1, h2, h3, _, h5⟩ := offer_reset_facts mem hRows _ s1 at_ now none h
      obtain ⟨h5_owed, h5_dm, h5_da, h5_turn, h5_rows⟩ := h5 rfl
      refine ⟨h1, by change s1.clock.val ≤ max (callTime now) s.clock.val at h2; omega,
        h5_owed, h5_dm, h5_da, h5_turn, by rw [h3]; exact hc1, ?_, ?_⟩
      · intro j hj
        rw [h5_rows j hj]
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
          (back (some { row with owes := true, reset := r })) j = _
        rw [hread1 j]; simp [hj]
      · intro noReset
        rw [noReset] at resetChoice
        cases (Prod.mk.inj (ok_inj resetChoice)).2

/-- `offerTail` returning `some len`: the clock does not go back, the count is kept, and
either a reset was prepared or the row at `at_` was. -/
theorem offer_tail_some
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (len : Usize) (row : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (h : offerTail mem s at_ now row back = ok (some len, s1)) :
    s.clock.val ≤ s1.clock.val ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
    (s1.prepared = Prepared.Reset ∨
      (s1.prepared = Prepared.Row at_ ∧
        ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some row))) := by
  unfold offerTail at h
  cases howes : row.owes with
  | false =>
    simp only [howes, Bool.false_eq_true, ↓reduceIte] at h
    cases (Prod.mk.inj (ok_inj h)).1
  | true =>
    simp only [howes, ↓reduceIte] at h
    obtain ⟨⟨r, b1⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    cases b1 with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨⟨i_clk, _⟩, hie, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hic_le : s.clock.val ≤ i_clk.val := by
        split at hie
        · rename_i hgt; obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hie)
          have : s.clock.val < now.val := hgt; omega
        · obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hie); exact le_refl _
      obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨_, c, res⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      by_cases ready : res = 1#u8
      · simp only [ready, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        obtain ⟨hc1, hread1⟩ := hRows.2.1 s.rows at_ row back hmut c
        refine ⟨hic_le, hc1, Or.inr ⟨rfl, c, ?_⟩⟩
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some c)) at_ = ok (some c)
        rw [hread1 at_]; simp
      · have empty : (res != 1#u8) = true := bne_iff_ne.mpr ready
        simp only [empty, ↓reduceIte] at h
        cases (Prod.mk.inj (ok_inj h)).1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hc1, _⟩ := hRows.2.1 s.rows at_ row back hmut { row with owes := true, reset := r }
      obtain ⟨h1, _, h3, h4, _⟩ := offer_reset_facts_at mem hRows _ s1 at_ now (some len) h
      exact ⟨h1, by rw [h3]; exact hc1, Or.inl (h4 len rfl)⟩

/-- A row offered for transmission has seen the prepare clock. This is also
the clock for a lower deferral in the same progress step. -/
theorem offer_tail_prepared_clock
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {s after : Tcp M Bf Rn Rw Ow} {at_ len : Usize} {now : U64}
    {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (slot : SlotSome mem s at_ row)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (owes : row.owes = true) (noReset : row.reset = .None)
    (run : offerTail mem s at_ (TcpLayerStepClock.clockAt now) row back = ok (some len, after)) :
    ∃ selected, SlotSome mem after at_ selected ∧
      after.prepared = .Row at_ ∧ after.clock = effNow s now ∧
      (effNow after now).val ≤ selected.now.val := by
  have unchanged : ({ row with owes := true, reset := conn.Reset.None } : conn.Conn Bf Rn) = row := by
    rw [← owes, ← noReset]
  have time : (if TcpLayerStepClock.clockAt now > s.clock then ok (TcpLayerStepClock.clockAt now, TcpLayerStepClock.clockAt now) else ok (s.clock, s.clock)) =
      ok (effNow s now, effNow s now) := by
    unfold effNow
    split <;> rfl
  unfold offerTail at run
  simp only [owes, noReset, ↓reduceIte, bind_ok, uncurry_apply_pair, unchanged, time] at run
  obtain ⟨⟨first, firstRow, firstBuilt⟩, planned, run⟩ := bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨built, selected, flags⟩, replanned, run⟩ := bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  by_cases ready : flags = 1#u8
  case' neg =>
    have empty : (flags != 1#u8) = true := bne_iff_ne.mpr ready
    simp only [empty, ↓reduceIte] at run
    cases (Prod.mk.inj (ok_inj run)).1
  case' pos =>
    simp only [ready, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at run
    have clock := (offer_replan_facts mem s (effNow s now) row firstRow selected firstBuilt built
      first flags planned replanned).2 ready
    obtain ⟨_, _, run⟩ := bind_ok_inv run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj run)
    obtain ⟨count, counted, bound, _⟩ := slot
    obtain ⟨sameCount, readBack⟩ := rows.2.1 s.rows at_ row back read selected
    refine ⟨selected, ⟨count, sameCount.trans counted, bound, ?_⟩, rfl, rfl, ?_⟩
    · change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some selected)) at_ =
        ok (some selected)
      rw [readBack at_]
      simp
    · rw [effNow_val]
      change max (callTime now) (effNow s now).val ≤ selected.now.val
      have prior : callTime now ≤ (effNow s now).val := by
        rw [effNow_val]
        exact Nat.le_max_left _ _
      simpa only [max_eq_right prior] using clock

#print axioms offer_tail_prepared_clock

theorem offer_tail_prepared_row
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64)
    (initial row : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw)
    (built : output.Built) (len : Usize)
    (owes : initial.owes = true) (noReset : initial.reset = .None)
    (planned : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst initial s.key s.built (effNow s now) =
        ok (1#u8, row, built))
    (length : output.Built.length built = ok len) :
    offerTail mem s at_ (TcpLayerStepClock.clockAt now) initial back = ok (some len, { s with
      rows := back (some row), prepared := .Row at_, built := built, clock := effNow s now }) := by
  have noRetry : (1#u8 : U8) ≠ PLAN_AGAIN := by rewrite [PLAN_AGAIN_eq]; decide
  have sameRow : ({ initial with owes := true, reset := conn.Reset.None } : conn.Conn Bf Rn) = initial := by
    rw [← owes, ← noReset]
  unfold offerTail
  simp only [owes, noReset, ↓reduceIte, bind_ok, uncurry_apply_pair, sameRow]
  unfold effNow at planned ⊢
  by_cases advanced : TcpLayerStepClock.clockAt now > s.clock
  all_goals
    simp only [advanced, ↓reduceIte, bind_ok, uncurry_apply_pair] at planned ⊢
    rw [planned]
    simp only [bind_ok, uncurry_apply_pair, offerReplan, noRetry, ↓reduceIte,
      bne_self_eq_false, Bool.false_eq_true, length]

#print axioms offer_tail_prepared_row

theorem offer_tail_unprepared_row
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64)
    (initial row : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw)
    (owes : initial.owes = true) (noReset : initial.reset = .None)
    (planned : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst initial s.key s.built (effNow s now) =
        ok (0#u8, row, s.built)) :
    offerTail mem s at_ (TcpLayerStepClock.clockAt now) initial back =
      ok (none, { s with rows := back (some row), clock := effNow s now }) := by
  have sameRow : ({ initial with owes := true, reset := conn.Reset.None } : conn.Conn Bf Rn) = initial := by
    rw [← owes, ← noReset]
  unfold offerTail
  simp only [owes, noReset, ↓reduceIte, bind_ok, uncurry_apply_pair, sameRow]
  unfold effNow at planned ⊢
  by_cases advanced : TcpLayerStepClock.clockAt now > s.clock
  all_goals
    simp only [advanced, ↓reduceIte, bind_ok, uncurry_apply_pair] at planned ⊢
    rw [planned]
    simp [offerReplan, PLAN_AGAIN_eq, bind_ok, uncurry_apply_pair, ↓reduceIte]

theorem offer_fresh_native
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row next : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw} {built : output.Built} {len : Usize}
    (now : U64)
    (mutable : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows i = ok (some row, back))
    (notDue : TcpLayerTier1.offerWakeActive row = true →
      effNow s now < row.timers.wake)
    (owes : row.owes = true) (noReset : row.reset = .None)
    (planRun : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key s.built (effNow s now) = ok (1#u8, next, built))
    (builtLen : output.Built.length built = ok len) :
    Tcp.offer mem s i (TcpLayerStepClock.clockAt now) = ok (some len, { s with
      rows := back (some next), prepared := .Row i, built := built, clock := effNow s now }) := by
  rw [offer_of_not_due mem now mutable notDue]
  exact offer_tail_prepared_row mem s i now row next back built len owes noReset planRun builtLen

#print axioms offer_fresh_native

/-- The actual held planner result is written back with no output, retaining the
builder and host report/advice state at the selected effective clock. -/
theorem offer_tail_held_spec
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64)
    (initial row : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (seats : Bool)
    (owes : initial.owes = true) (noReset : initial.reset = conn.Reset.None)
    (atTime : initial.now = effNow s now)
    (syn : user.Conn.syn_unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst initial = ok seats)
    (selected : (if seats then seat_syn_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst initial s.key (effNow s now) else ok initial) = ok row)
    (planned : output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok .Held)
    {heldRow : conn.Conn Bf Rn}
    (holding : output.Conn.hold mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with owes := false } (effNow s now) = ok heldRow) :
    offerTail mem s at_ (TcpLayerStepClock.clockAt now) initial back =
      ok (none, { s with rows := back (some heldRow), clock := effNow s now }) := by
  have planner : plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst initial s.key s.built (effNow s now) =
        ok (0#u8, heldRow, s.built) := by
    simp only [TcpEffect.plan_row_eq]
    rw [TcpEffect.plan_row_clock atTime, bind_ok, syn, bind_ok, selected, bind_ok, planned, bind_ok, holding, bind_ok]
  have sameRow : ({ initial with owes := true, reset := conn.Reset.None } : conn.Conn Bf Rn) = initial := by
    rw [← owes, ← noReset]
  unfold offerTail
  simp only [owes, noReset, ↓reduceIte, bind_ok, uncurry_apply_pair, sameRow]
  unfold effNow at planner ⊢
  by_cases advanced : TcpLayerStepClock.clockAt now > s.clock
  all_goals
    simp only [advanced, ↓reduceIte, bind_ok, uncurry_apply_pair] at planner ⊢
    rw [planner]
    simp [offerReplan, PLAN_AGAIN_eq, bind_ok, uncurry_apply_pair, ↓reduceIte]

#print axioms offer_tail_held_spec
/-- A due nondeferred row reaches the existing planner from the state
returned by the checked arrival tick. -/
theorem offer_after_tick_of_row_tick
    {s ticked : Tcp M Bf Rn Rw Ow} {at_ : Usize} {now eff : U64}
    {row row1 planned : conn.Conn Bf Rn} {closed : Bool}
    {back planBack : Option (conn.Conn Bf Rn) → Rw}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (wake : (row.timers.wake.val ≤ eff.val ∧ row.timers.wake.val < seq.FAR.val) ∨
      (eff = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (ready : TcpEffect.TickRuns row eff)
    (run : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row eff = ok row1)
    (tickedRun : Tcp.tick_row_for_take mem { s with clock := eff } at_ eff = ok (closed, ticked))
    (next : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut ticked.rows at_ =
      ok (some planned, planBack)) :
    Tcp.offer_after_tick mem s at_ (TcpLayerStepClock.clockAt now) eff = offerTail mem ticked at_ (TcpLayerStepClock.clockAt now) planned planBack := by
  have bumped : TcpLayerTickRowForTake.TickRun
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row eff row1 := by
    unfold TcpLayerTickRowForTake.TickRun
    rw [ite_eq_left wake]
    exact (TcpLayerTopTimersTickHost.output_tick_bumped
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row eff).trans run
  have taken := TcpLayerTickRowForTake.tick_row_for_take_spec
    mem { s with clock := eff } at_ eff row row1 back read bumped
  rw [tickedRun] at taken
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj taken)
  have spec := TcpLayerTopTimersTickRto.tick_if_not_deferred_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row eff (fun _ => ⟨row1, run⟩)
  obtain ⟨after, afterRun, deferredRun⟩ := spec.2 ready
  rw [run] at afterRun
  obtain rfl := ok_inj afterRun
  rw [offer_after_tick_tail mem s at_ _ eff row row1 back _ _ read deferredRun]
  have next' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
      (afterTick s back row1 row1.reports.pending row1.retrans.negative_advice_owed eff).rows at_ =
      ok (some planned, planBack) := next
  rw [next', bind_ok]
  rfl

#print axioms offer_after_tick_of_row_tick

/-- A due row that is not ticked (it waits below, its user timeout still to come) reaches the
planner at the effective clock with the same row and host flags, without a timer event or return
to LISTEN. -/
theorem offer_after_tick_of_deferred_row
    {s : Tcp M Bf Rn Rw Ow} {at_ : Usize} {now eff : U64} {row : conn.Conn Bf Rn}
    {back planBack : Option (conn.Conn Bf Rn) → Rw}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (deferred : ¬ TcpEffect.TickRuns row eff)
    (next : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut (back (some row)) at_ =
      ok (some row, planBack)) :
    Tcp.offer_after_tick mem s at_ (TcpLayerStepClock.clockAt now) eff =
      offerTail mem { s with rows := back (some row), clock := eff } at_ (TcpLayerStepClock.clockAt now) row planBack := by
  have skipped := (TcpLayerTopTimersTickRto.tick_if_not_deferred_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row eff (fun active => (deferred active).elim)).1 deferred
  simp only [TcpEffect.Tcp.offer_after_tick_eq]
  rw [read, bind_ok]
  simp only [uncurry_apply_pair, skipped, bind_ok, Bool.false_eq_true, ↓reduceIte, next]
  rfl

#print axioms offer_after_tick_of_deferred_row

/-- `Tcp.offer_after_tick` on a present row, returning `none`: the clock ends between
`eff` and `max eff now`, host metadata is untouched, and only the row at `at_` may change. -/
theorem offer_after_tick_none_facts
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now eff : U64)
    (hpres : ∃ r, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some r))
    (h : Tcp.offer_after_tick mem s at_ (TcpLayerStepClock.clockAt now) eff = ok (none, s1)) :
    eff.val ≤ s1.clock.val ∧
    s1.clock.val ≤ max eff.val (callTime now) ∧
    s1.owed_len = s.owed_len ∧
    s1.deferred_mask = s.deferred_mask ∧
    s1.deferred_at = s.deferred_at ∧
    s1.turn = s.turn ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
    (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) := by
  obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s.rows at_
  obtain ⟨r, hr⟩ := hpres
  rw [hr] at hrow0; obtain rfl := ok_inj hrow0
  have h0 := h
  simp only [TcpEffect.Tcp.offer_after_tick_eq] at h0
  rw [hmut0, bind_ok] at h0; simp only [uncurry_apply_pair] at h0
  obtain ⟨⟨⟨reported, advised⟩, row1⟩, htick, -⟩ := bind_ok_inv h0
  rw [offer_after_tick_tail mem s at_ _ eff r row1 back0 reported advised hmut0 htick] at h
  set self1 := afterTick s back0 row1 reported advised eff
  obtain ⟨hclk1, hown1, hdm1, hda1, hturn1, hc1, hrest1, hr1⟩ :=
    afterTick_facts mem hRows s at_ eff r row1 back0 reported advised hmut0
  obtain ⟨o1, back1, hrow1, hmut1⟩ := hRows.1 self1.rows at_
  rw [hmut1, bind_ok] at h; simp only [uncurry_apply_pair] at h
  rw [hr1] at hrow1; obtain rfl := ok_inj hrow1
  obtain ⟨hA, hB, hC, hD, hE, hF, hG, hH, _⟩ :=
    offer_tail_none mem hRows self1 s1 at_ now row1 back1 hmut1 h
  rw [hclk1] at hA hB
  exact ⟨hA, hB, hC.trans hown1, hD.trans hdm1, hE.trans hda1, hF.trans hturn1, hG.trans hc1,
    fun j hj => (hH j hj).trans (hrest1 j hj)⟩

/-- `Tcp.offer_after_tick` on a present row, returning `some len`. -/
theorem offer_after_tick_some_facts
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now eff : U64) (len : Usize)
    (hpres : ∃ r, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some r))
    (h : Tcp.offer_after_tick mem s at_ now eff = ok (some len, s1)) :
    eff.val ≤ s1.clock.val ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
    (s1.prepared = Prepared.Reset ∨
      (s1.prepared = Prepared.Row at_ ∧
        ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some row))) := by
  obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 s.rows at_
  obtain ⟨r, hr⟩ := hpres
  rw [hr] at hrow0; obtain rfl := ok_inj hrow0
  have h0 := h
  simp only [TcpEffect.Tcp.offer_after_tick_eq] at h0
  rw [hmut0, bind_ok] at h0; simp only [uncurry_apply_pair] at h0
  obtain ⟨⟨⟨reported, advised⟩, row1⟩, htick, -⟩ := bind_ok_inv h0
  rw [offer_after_tick_tail mem s at_ _ eff r row1 back0 reported advised hmut0 htick] at h
  set self1 := afterTick s back0 row1 reported advised eff
  obtain ⟨hclk1, -, -, -, -, hc1, -, hr1⟩ :=
    afterTick_facts mem hRows s at_ eff r row1 back0 reported advised hmut0
  obtain ⟨o1, back1, hrow1, hmut1⟩ := hRows.1 self1.rows at_
  rw [hmut1, bind_ok] at h; simp only [uncurry_apply_pair] at h
  rw [hr1] at hrow1; obtain rfl := ok_inj hrow1
  obtain ⟨hA, hB, hC⟩ := offer_tail_some mem hRows self1 s1 at_ now len row1 back1 hmut1 h
  rw [hclk1] at hA
  exact ⟨hA, hB.trans hc1, hC⟩

/-- Structural facts for `Tcp.offer` returning `some len`. -/
theorem offer_some_facts
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (len : Usize)
    (h : Tcp.offer mem s at_ now = ok (some len, s1)) :
    s.clock.val ≤ s1.clock.val ∧
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
    (s1.prepared = Prepared.Reset ∨
      (s1.prepared = Prepared.Row at_ ∧
        ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some row))) := by
  simp only [TcpEffect.Tcp.offer_eq] at h
  obtain ⟨o0, back0, _, hmut0⟩ := hRows.1 s.rows at_
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  cases o0 with
  | none =>
    cases (Prod.mk.inj (ok_inj h)).1
  | some row =>
    by_cases hwf : TcpLayerTier1.offerWakeActive row = true
    · simp only [hwf, ↓reduceIte] at h
      obtain ⟨eff, heff, h⟩ := bind_ok_inv h
      have heffv : s.clock.val ≤ eff.val := by
        split at heff
        · obtain rfl := ok_inj heff; exact le_refl _
        · rename_i hlt; obtain rfl := ok_inj heff; have : ¬ now.val < s.clock.val := hlt; omega
      by_cases hle : row.timers.wake <= eff
      · simp only [hle, ↓reduceIte] at h
        obtain ⟨hc0, hread0⟩ := hRows.2.1 s.rows at_ row back0 hmut0 row
        have hpres : ∃ r, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row
            (back0 (some row)) at_ = ok (some r) := ⟨row, by rw [hread0 at_]; simp⟩
        obtain ⟨hA, hB, hC⟩ := offer_after_tick_some_facts mem hRows _ s1 at_ now eff len hpres h
        exact ⟨by change eff.val ≤ s1.clock.val at hA; omega, hB.trans hc0, hC⟩
      · simp only [hle, ↓reduceIte] at h
        exact offer_tail_some mem hRows s s1 at_ now len row back0 hmut0 h
    · simp only [hwf, ↓reduceIte] at h
      exact offer_tail_some mem hRows s s1 at_ now len row back0 hmut0 h

end WalkFacts
end TcpLayerTopTimersProgress
