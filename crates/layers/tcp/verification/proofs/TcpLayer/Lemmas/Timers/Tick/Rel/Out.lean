import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Early
import TcpLayer.Lemmas.Timers.Tick.Frame
import TcpLayer.Lemmas.Timers.Tick.Host.TickLoopDone
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 4 (`TcpLayerTopTimersTickRelOut`): what a row tick promises, and the tick with nothing due

* `TickFrame mem s s' at_`: the host after a row tick differs from `s` only in slot `at_`
  and in the report and advice flags (clock, key, turn, owed queue, deferral, prepared and
  built segments, row count, every other slot unchanged).
* `TickRowOut`: the conclusion of `tick_row_rel_step`:
  the log grows by own events `es` at `now` with `TcpTopRel` kept,
  `TickFrame`, nothing logged when nothing is due, and the row left in slot `at_`.
* `tick_row_out_not_due`: when nothing is due (`¬ TickDue row now`), the arrival tick
  only moves the row clock, logs nothing, and gives `TickRowOut`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickFrame
open TcpLayerTickRowForTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickEarly
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickRelOut

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- The host `s'` after a tick of slot `at_` of `s`: only that slot and the report and
advice flags may differ. -/
structure TickFrame (mem : memory.Memory M Bf Rn Rw Ow) (s s' : Tcp M Bf Rn Rw Ow)
    (at_ : Usize) : Prop where
  clock : s'.clock = s.clock
  key_eq : s'.key = s.key
  turn : s'.turn = s.turn
  owed : s'.owed = s.owed
  owed_start : s'.owed_start = s.owed_start
  owed_len : s'.owed_len = s.owed_len
  deferred_mask : s'.deferred_mask = s.deferred_mask
  deferred_at : s'.deferred_at = s.deferred_at
  prepared : s'.prepared = s.prepared
  built : s'.built = s.built
  count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows
  other : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j

/-- An untouched slot has the same row when the public loop reaches it. -/
theorem TickFrame.slotSome_iff_of_ne {mem : memory.Memory M Bf Rn Rw Ow}
    {s s' : Tcp M Bf Rn Rw Ow} {at_ j : Usize} {row : conn.Conn Bf Rn}
    (frame : TickFrame mem s s' at_) (other : j ≠ at_) :
    SlotSome mem s' j row ↔ SlotSome mem s j row := by
  unfold SlotSome
  rw [frame.count, frame.other j other]

/-- A due tick that leaves the selected row listening logs its return. -/
def TickReturnLogged (mem : memory.Memory M Bf Rn Rw Ow) (after : Tcp M Bf Rn Rw Ow)
    (at_ : Usize) (nm : Nat) (now : U64) (es : List (CallsEv Msg)) : Prop :=
  ∀ current, SlotSome mem after at_ current → current.state = .Listen →
    ∃ tag, CallsEv.host (.conn nm tag) ∈ es ∧
      tag.ev = .entry (.wire (.closed now.val .toListenTimeout))

theorem TickReturnLogged.of_slot {mem : memory.Memory M Bf Rn Rw Ow} {after : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {current : conn.Conn Bf Rn} {nm : Nat} {now : U64} {es : List (CallsEv Msg)}
    (selected : SlotSome mem after at_ current)
    (event : current.state = .Listen →
      ∃ tag, CallsEv.host (.conn nm tag) ∈ es ∧
        tag.ev = .entry (.wire (.closed now.val .toListenTimeout))) :
    TickReturnLogged mem after at_ nm now es := by
  intro other there listening
  obtain ⟨_, _, _, got⟩ := selected
  obtain ⟨_, _, _, found⟩ := there
  obtain rfl := Option.some.inj (ok_inj (got.symm.trans found))
  exact event listening

theorem TickReturnLogged.of_stayed {mem : memory.Memory M Bf Rn Rw Ow} {after : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {row current : conn.Conn Bf Rn} {nm : Nat} {now : U64} {es : List (CallsEv Msg)}
    (selected : SlotSome mem after at_ current) (live : row.state ≠ .Listen)
    (state : current.state = row.state ∨ current.state = .Closed) :
    TickReturnLogged mem after at_ nm now es :=
  .of_slot selected fun listens =>
    (state.elim (fun same => live (same.symm.trans listens))
      (fun shut => by cases shut.symm.trans listens)).elim

/-- The conclusion of `tick_row_rel_step` for the arrival tick of the row `row` in slot
`at_` at the host clock `now`, which answered `(closed, s')`. -/
def TickRowOut (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv)
    (at_ : Usize) (row : conn.Conn Bf Rn) (now : U64) (closed : Bool)
    (s' : Tcp M Bf Rn Rw Ow) : Prop :=
  ∃ es,
    TcpTopRel mem laws config key cookieKey deviceMtu s' (l ++ es) h ∧
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val es ∧
    (∀ e ∈ es, (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e) ∧
    TickFrame mem s s' at_ ∧
    (¬ (row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) →
      ¬ (now = seq.FAR ∧ row.incarnation.tw_at_far = true) → es = []) ∧
    ∃ row', SlotSome mem s' at_ row' ∧
      (closed = true ↔ row'.state = .Closed) ∧
      (row'.state = row.state ∨ row'.state = .Closed ∨
        (row.state = .SynReceived ∧ row'.state = .Listen ∧
          ∃ tag, CallsEv.host (.conn (slotRecordId at_ row) tag) ∈ es ∧
            tag.ev = .entry (.wire (.closed now.val .toListenTimeout))))

theorem TickReturnLogged.of_closed {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {before after : Tcp M Bf Rn Rw Ow}
    {l : List (CallsEv Msg)} {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64}
    {closed : Bool} {es : List (CallsEv Msg)} {nm : Nat}
    (out : TickRowOut mem laws config key cookieKey deviceMtu before l h at_ row now closed after)
    (shut : closed = true) : TickReturnLogged mem after at_ nm now es := by
  obtain ⟨_, _, _, _, _, _, current, selected, ended, _⟩ := out
  exact .of_slot selected fun listens => by cases (ended.mp shut).symm.trans listens

theorem tickFrame_of_slotUpdate {mem : memory.Memory M Bf Rn Rw Ow}
    {s s' : Tcp M Bf Rn Rw Ow} {at_ : Usize} {row' : conn.Conn Bf Rn}
    (hup : SlotUpdate mem s s' at_ row') (hp : s'.prepared = s.prepared)
    (hb : s'.built = s.built) : TickFrame mem s s' at_ :=
  { clock := hup.clock, key_eq := hup.key_eq, turn := hup.turn, owed := hup.owed,
    owed_start := hup.owed_start, owed_len := hup.owed_len,
    deferred_mask := hup.deferred_mask, deferred_at := hup.deferred_at,
    prepared := hp, built := hb, count := hup.count, other := hup.other }

/-- A successful row tick preserves the host frame. -/
theorem tick_frame_of_run {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {s s' : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    {row row1 : conn.Conn Bf Rn} {now : U64} {closed : Bool}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hrun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now row1)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickFrame mem s s' at_ := by
  rw [tick_row_for_take_spec mem s at_ now row row1 back hmut hrun] at htick
  have hup := slotUpdate_raise (laws := laws) (row1 := row1) hmut
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htick)
  exact tickFrame_of_slotUpdate hup rfl rfl

theorem slotSome_of_slotUpdate {mem : memory.Memory M Bf Rn Rw Ow}
    {s s' : Tcp M Bf Rn Rw Ow} {at_ : Usize} {row row' : conn.Conn Bf Rn}
    (hup : SlotUpdate mem s s' at_ row') (hslot : SlotSome mem s at_ row) :
    SlotSome mem s' at_ row' :=
  (slot_cases hup hslot at_ row').2 (Or.inl ⟨rfl, rfl⟩)

theorem stateClosed_iff (st : conn.State) : stateClosed st = true ↔ st = .Closed := by
  cases st <;> simp [stateClosed]

variable {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- A due tick that keeps the state or closes the row writes it back directly. -/
theorem tick_row_out_of_due {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row row1 : conn.Conn Bf Rn} {now : U64} {closed : Bool}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (slot : SlotSome mem s at_ row)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (due : (row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) ∨
      (now = seq.FAR ∧ row.incarnation.tw_at_far = true))
    (run : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row now row1)
    (state : row1.state = row.state ∨ row1.state = .Closed)
    (events : ∃ es, TcpTopRel mem laws config key cookieKey deviceMtu (raiseFlags row1 { s with rows := back (some row1) })
      (l ++ es) h ∧ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).At now.val es ∧
      (∀ e ∈ es, (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Own e))
    (tick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key cookieKey deviceMtu s l h at_ row now closed s' := by
  rw [tick_row_for_take_spec mem s at_ now row row1 back read run] at tick
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj tick)
  obtain ⟨es, rel, atNow, own⟩ := events
  have update := slotUpdate_raise (laws := laws) (row1 := row1) read
  exact ⟨es, rel, atNow, own, tickFrame_of_slotUpdate update rfl rfl,
    fun notWake notTw => (due.elim notWake notTw).elim, row1, slotSome_of_slotUpdate update slot,
    stateClosed_iff _, state.elim Or.inl (fun isClosed => Or.inr (Or.inl isClosed))⟩

/-- **The arrival tick with nothing due.** Neither the wake is reached nor TIME-WAIT is
due: `Conn::tick` only moves the row clock, nothing is logged. -/
theorem tick_row_out_not_due {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64} {closed : Bool}
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hnd : ¬ TickDue row now)
    (htick : Tcp.tick_row_for_take mem s at_ now = ok (closed, s')) :
    TickRowOut mem laws config key cookieKey deviceMtu s l h at_ row now closed s' := by
  obtain ⟨o, back, hrd, hmut⟩ := laws.rows.1 s.rows at_
  have hmut' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ =
      ok (some row, back) := by
    obtain ⟨_, _, _, hr⟩ := hslot
    rw [hrd] at hr
    rw [hmut, ok_inj hr]
  set row0 : conn.Conn Bf Rn := { row with now := if now > row.now then now else row.now }
    with hrow0
  have hrun : TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row now row0 := by
    have h1 : output.Conn.tick mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row0 now = ok row0 :=
      (output_tick_bumped _ _ _ _ row now).trans (output_tick_early_spec _ _ _ _ row now hnd)
    unfold TickRun
    dsimp only
    by_cases hc : (row.timers.wake.val ≤ now.val ∧ row.timers.wake.val < seq.FAR.val) ∨
        (now = seq.FAR ∧ row.incarnation.tw_at_far = true)
    · simp only [hc, ↓reduceIte]; exact h1
    · simp only [hc, ↓reduceIte]; rfl
  rw [tick_row_for_take_spec mem s at_ now row row0 back hmut' hrun] at htick
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htick)
  have hup := slotUpdate_raise (laws := laws) (row1 := row0) hmut'
  refine ⟨[], ?_, fun e he => absurd he List.not_mem_nil, fun e he => absurd he List.not_mem_nil,
    tickFrame_of_slotUpdate hup rfl rfl, fun _ _ => rfl, row0, slotSome_of_slotUpdate hup hslot,
    stateClosed_iff _, Or.inl rfl⟩
  rw [List.append_nil]
  exact tick_row_quiet_rel hRel hnow hslot hmut'

end

end TcpLayerTopTimersTickRelOut
