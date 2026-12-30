import TcpLayer.Effect.Arrive.HandshakeWaiter
import TcpLayer.Effect.Conn.EndTimeWait
import TcpLayer.Effect.Cookie.CookieOverflow
import TcpLayer.Effect.Cookie.OpenCookieListener
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.QueueOwed
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.Cookie.NoKey
import TcpLayer.Top.Join.ArriveSteps
import TcpLayer.Top.Join.RowsKeptHost

/-! # The rows over the general receive path

A tick, the seat of a cookie's connection and the end of a TIME-WAIT go before the segment, and then one row takes it
(`TransportSteps`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTakeGeneral

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {alone : Prop} {key : Array U8 32#usize} {micros now : U64}
  {Ready Taken : conn.Conn Bf Rn → conn.Conn Bf Rn → Prop} {origin before after : Tcp M Bf Rn Rw Ow}

namespace TransportSteps

private theorem rows_of_owe_with_ts {ends : conn.Ends} {reply : arrive.Reply} {tos : U8} {hop : Option U8}
    {present : Bool} {value echo : U32}
    (run : Tcp.owe_with_ts mem before ends reply tos hop present value echo = ok after) : after.rows = before.rows := by
  obtain ⟨_, _, _, rfl⟩ := TcpEffect.owe_with_ts_frame mem run
  rfl

private theorem rows_of_cookie_overflow {network : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {mtu : U32} {out : Option Arrived}
    (run : cookie.Tcp.cookie_overflow mem before network decoded seg now mtu = ok (out, after)) :
    after.rows = before.rows := by
  cases (TcpEffect.Cookie.cookie_overflow_effect mem before network decoded seg now mtu _).mp run with
  | queued _ _ _ _ _ _ _ queue | full _ _ _ _ _ _ _ queue =>
    cases (TcpEffect.queue_owed_effect mem _ _ _).mp queue
    all_goals rfl
  | _ => rfl

private theorem tick_shows {at_ : Usize} {closed : Bool} (run : Tcp.tick_row_for_take mem before at_ now = ok (closed, after)) :
    (after.key, after.micros) = (before.key, before.micros) := by
  cases (TcpLayerTickRowForTake.tick_row_for_take_effect mem before at_ now closed after).mp run <;> rfl

private theorem confirm_shows {i : Usize} {network : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {syns : Syns} {mtu : U32}
    (run : cookie.Tcp.confirm_cookie mem before i network decoded seg syns now mtu = ok after) :
    (after.key, after.micros) = (before.key, before.micros) := by
  cases (TcpEffect.open_cookie_listener_effect mem before i network decoded seg syns now mtu after).mp run <;> rfl

private theorem hand_shows {i : Usize} {listener : Option Usize} {floor : Option U64}
    (run : HandOff mem before i listener after floor) : (after.key, after.micros) = (before.key, before.micros) := by
  cases run <;> rfl

private theorem confirm_cookie (steps : TransportSteps mem alone key micros now Ready Taken) (laws : TcpStorageLaws mem) {i : Usize}
    {network : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {syns : Syns} {mtu : U32} (key : alone → before.cookies = none)
    (held : RowsRel mem (fun _ => Ready) origin before)
    (run : cookie.Tcp.confirm_cookie mem before i network decoded seg syns now mtu = ok after) :
    RowsRel mem (fun _ => Ready) origin after := by
  cases (TcpEffect.open_cookie_listener_effect mem before i network decoded seg syns now mtu after).mp run with
  | vacant _ _ _ _ _ _ _ _ read => exact steps.rows held (laws.keep_vacant_row before.rows i _ read)
  | seated cookies _ slot state _ _ _ _ read accept _ seat _ =>
    obtain ⟨_, _, seen, edit⟩ := laws.rows.1 before.rows i
    obtain rfl := congrArg Prod.fst (Library.ok_inj (edit.symm.trans read))
    obtain rfl := Option.some.inj (Library.ok_inj (seen.symm.trans slot))
    have accepted := TcpEffect.accept_syn_with_mtu_waiter accept state
    obtain ⟨-, opening, -, -, due⟩ := TcpEffect.accept_syn_with_mtu_same_waiter accept
    have seated := TcpEffect.seat_iss_waiter seat due
    refine steps.toRowSteps.write laws held read rfl
      (steps.seated (fun one => nomatch (key one).symm.trans cookies) (.of_waiter (seated.trans (.trans ?_ accepted))) state ?_)
    · exact TcpEffect.Keeps.of_opening rfl rfl rfl (.inr opening)
    · cases (TcpEffect.seat_iss_effect _ _ _ _ _ _ _).mp seat <;> exact opening
  | _ => exact held

private theorem hand_off (steps : TransportSteps mem alone key micros now Ready Taken) (laws : TcpStorageLaws mem) {i : Usize}
    {listener : Option Usize} {floor : Option U64} (held : RowsRel mem (fun _ => Ready) origin before)
    (run : HandOff mem before i listener after floor) : RowsRel mem (fun _ => Ready) origin after := by
  cases run with
  | none => exact held
  | vacant _ read => exact steps.rows held (laws.keep_vacant_row before.rows i _ read)
  | @live _ row next _ _ read ended =>
    rw [TcpEffect.end_time_wait_eq] at ended
    have kept : SameHolder row next := .of_waiter (TcpEffect.close_row_of ended rfl rfl rfl)
    rw [TcpEffect.close_row_eq] at ended
    obtain rfl := Library.ok_inj ended
    exact steps.toRowSteps.write laws held read rfl (steps.ended kept rfl)

theorem tick_row (steps : TransportSteps mem alone key micros now Ready Taken) (laws : TcpStorageLaws mem) {at_ : Usize}
    {closed : Bool} (held : RowsRel mem (fun _ => Ready) origin before)
    (run : Tcp.tick_row_for_take mem before at_ now = ok (closed, after)) : RowsRel mem (fun _ => Ready) origin after := by
  cases (TcpLayerTickRowForTake.tick_row_for_take_effect mem before at_ now closed after).mp run with
  | vacant slot => exact steps.rows held (laws.rows.2.2.2 _ _ _ slot)
  | @live row _ _ slot tick =>
    have clocked : Ready row { row with now := if now > row.now then now else row.now } :=
      steps.clocked (by split <;> scalar_tac)
    refine steps.toRowSteps.write laws held slot rfl ?_
    dsimp only [TcpLayerTickRowForTake.TickRun] at tick
    split at tick
    · exact steps.trans clocked (steps.ticked tick)
    · exact tick ▸ clocked

private theorem arrive_at (steps : TransportSteps mem alone key micros now Ready Taken) (laws : TcpStorageLaws mem) {i : Usize}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {ce : Bool} {mtu : U32} {tw : Bool} {floor : Option U64} (ticked : alone → TickedAt mem before i now)
    (shown : (before.key, before.micros) = (key, micros))
    (held : RowsRel mem (fun _ => Ready) origin before)
    (run : Arrive mem before i network bytes decoded seg ce now mtu tw floor after) :
    RowsRel mem (fun _ => Taken) origin after := by
  cases run with
  | vacant read => exact taken_rows (steps.none_taken held) (laws.keep_vacant_row before.rows i _ read)
  | @live row _ last back _ _ _ _ _ read take settle _ owed =>
    have kept := TcpEffect.arrive_row_with_mtu_waiter_of_states
      (TcpEffect.arrive_syn_sent_waiter_of_text TcpEffect.arrive_text_waiter) TcpEffect.arrive_open_with_waiter take
    have first (one : alone) := ticked one row (read_of_select laws read)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj shown
    have written : RowsRel mem (fun _ => Taken) origin
        (if last.reports.pending then {before with rows := back (some last), reports_owed := true}
          else {before with rows := back (some last)}) := by
      split <;> exact steps.write laws held read rfl
        (steps.segment (.of_waiter ((TcpEffect.settle_taken_syn_waiter settle).trans kept)) first take settle)
    cases owed with
    | none => exact written
    | reset _ _ owe => exact taken_rows written (rows_of_owe_with_ts owe)

/-- A take that finds a row ticks it first. -/
theorem since_tick (steps : TransportSteps mem alone key micros now Ready Taken) (laws : TcpStorageLaws mem) {i : Usize}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {syns : Syns}
    {ce : Bool} {mtu : U32} {out : Arrived}
    (one : alone → Alone mem before network decoded.fields.source_port decoded.fields.destination_port (ok (some i)))
    (shown : (before.key, before.micros) = (key, micros))
    (run : Found mem before network bytes decoded seg syns ce now mtu (ok (some i)) out after) :
    ∃ closed ticked, Tcp.tick_row_for_take mem before i now = ok (closed, ticked) ∧
      RowsRel mem (fun _ => Taken) ticked after := by
  have start (at_ : Tcp M Bf Rn Rw Ow) : RowsRel mem (fun _ => Ready) at_ at_ := .of_rows (fun _ => steps.refl) rfl
  have reaches {ticked seated : Tcp M Bf Rn Rw Ow} {at_ : Usize} (bare : alone → ticked.cookies = none)
      (first : alone → TickedAt mem ticked at_ now) (shown : (ticked.key, ticked.micros) = (key, micros))
      (confirm : cookie.Tcp.confirm_cookie mem ticked at_ network decoded seg syns now mtu = ok seated)
      (arrival : AtRow mem seated at_ network bytes decoded seg ce now mtu out after) :
      RowsRel mem (fun _ => Taken) ticked after := by
    have ready := steps.confirm_cookie laws bare (start _) confirm
    have first (one : alone) : TickedAt mem seated at_ now :=
      Library.ok_inj ((TcpEffect.open_cookie_listener_no_key mem ticked at_ network decoded seg syns now mtu (bare one)).symm.trans
        confirm) ▸ first one
    have shown : (seated.key, seated.micros) = (key, micros) := (confirm_shows confirm).trans shown
    cases arrival with
    | refused | refusedSyn => exact steps.none_taken ready
    | taken handoff _ _ hand take =>
      exact steps.arrive_at laws (fun one => (first one).of_hand laws handoff hand) ((hand_shows hand).trans shown)
        (steps.hand_off laws ready hand) take
  cases run with
  | untaken find | cookie find | closed find => cases Library.ok_inj find
  | row find tick confirm arrival =>
    obtain rfl := Option.some.inj (Library.ok_inj find)
    exact ⟨_, _, tick, reaches (fun one' => (TcpLayerCookie.tick_row_for_take_cookies mem tick).trans (one one').key)
      (fun _ => .of_tick laws tick) ((tick_shows tick).trans shown) confirm arrival⟩
  | moved find tick again confirm arrival =>
    obtain rfl := Option.some.inj (Library.ok_inj find)
    exact ⟨_, _, tick, reaches (fun one' => (TcpLayerCookie.tick_row_for_take_cookies mem tick).trans (one one').key)
      (fun one' => .of_again laws (one one') tick again) ((tick_shows tick).trans shown) confirm arrival⟩
  | gone find tick _ overflow | goneCookie find tick _ overflow =>
    obtain rfl := Option.some.inj (Library.ok_inj find)
    exact ⟨_, _, tick, taken_rows (steps.none_taken (start _)) (rows_of_cookie_overflow overflow)⟩
  | goneClosed find tick _ overflow _ _ _ _ _ owe =>
    obtain rfl := Option.some.inj (Library.ok_inj find)
    exact ⟨_, _, tick, taken_rows (steps.none_taken (start _))
      ((rows_of_owe_with_ts owe).trans (rows_of_cookie_overflow overflow))⟩

private theorem found (steps : TransportSteps mem alone key micros now Ready Taken) (laws : TcpStorageLaws mem)
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {syns : Syns}
    {ce : Bool} {mtu : U32} {look : Result (Option Usize)} {out : Arrived}
    (one : alone → Alone mem before network decoded.fields.source_port decoded.fields.destination_port look)
    (shown : (before.key, before.micros) = (key, micros)) (held : RowsRel mem (fun _ => Ready) origin before)
    (run : Found mem before network bytes decoded seg syns ce now mtu look out after) :
    RowsRel mem (fun _ => Taken) origin after := by
  have whole := run
  cases run with
  | untaken _ overflow | cookie _ overflow => exact taken_rows (steps.none_taken held) (rows_of_cookie_overflow overflow)
  | closed _ overflow _ _ _ _ owe =>
    exact taken_rows (steps.none_taken held) ((rows_of_owe_with_ts owe).trans (rows_of_cookie_overflow overflow))
  | row find | moved find | gone find | goneCookie find | goneClosed find =>
    obtain ⟨_, _, tick, since⟩ := steps.since_tick laws (find ▸ one) shown (find ▸ whole)
    exact steps.then_taken (steps.tick_row laws held tick) since

theorem take_general_looked (steps : TransportSteps mem alone key micros now Ready Taken) (laws : TcpStorageLaws mem)
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {ce : Bool} {mtu : U32} {looked : Lookup} {out : Arrived}
    (one : alone → ∀ decoded, fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded) →
      Alone mem before network decoded.fields.source_port decoded.fields.destination_port
        (lookOf mem before network decoded.fields.source_port decoded.fields.destination_port looked))
    (shown : (before.key, before.micros) = (key, micros)) (held : RowsRel mem (fun _ => Ready) origin before)
    (run : Tcp.take_general_looked mem before network bytes syns ce now mtu looked = ok (out, after)) :
    RowsRel mem (fun _ => Taken) origin after := by
  cases looked_to_run mem run with
  | dropped _ | ignored _ _ _ => exact steps.none_taken held
  | kept decode _ _ found => exact steps.found laws (fun one' => one one' _ decode) shown held found

end TransportSteps

/-- Reads outside the selected slot of an arrival. -/
private def OtherSlots (mem : memory.Memory M Bf Rn Rw Ow) (slot : Usize)
    (before after : Tcp M Bf Rn Rw Ow) : Prop :=
  ∀ j, j ≠ slot → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows j =
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows j

private theorem other_slots_after_cookie (laws : TcpStorageLaws mem) {slot : Usize}
    {net : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {syns : Syns} {now : U64} {mtu : U32} {row : conn.Conn Bf Rn}
    (selected : SlotSome mem before slot row) (notTw : row.incarnation.state ≠ .TimeWait)
    (run : cookie.Tcp.confirm_cookie mem before slot net decoded seg syns now mtu = ok after) :
    OtherSlots mem slot before after ∧ ∃ next, SlotSome mem after slot next ∧ next.incarnation.state ≠ .TimeWait := by
  cases (TcpEffect.open_cookie_listener_effect mem before slot net decoded seg syns now mtu after).mp run with
  | vacant _ _ _ _ _ _ _ _ read =>
    have same := laws.keep_vacant_row _ _ _ read
    exact ⟨fun _ _ => by rw [same], row, by simpa only [SlotSome, same] using selected, notTw⟩
  | @seated _ initial listener accepted seated _ _ _ writeback _ sent _ _ read _ _ _ _ _ mutable accept _ seat _ =>
    obtain ⟨_, _, observed, actual⟩ := laws.rows.1 before.rows slot
    obtain rfl := congrArg Prod.fst (Library.ok_inj (actual.symm.trans mutable))
    obtain rfl := Option.some.inj (Library.ok_inj (observed.symm.trans read))
    let next := TcpEffect.cookieSynAckSent seated sent now
    obtain ⟨count, counted, inside, _⟩ := selected
    obtain ⟨sameCount, reads⟩ := laws.rows.2.1 _ _ _ _ mutable next
    have opened := (TcpEffect.accept_syn_with_mtu_same_waiter accept).2.1
    have placed : (TcpEffect.cookieSynAckSent seated sent now).incarnation.state = .SynReceived := by
      cases (TcpEffect.seat_iss_effect _ _ _ _ _ _ _).mp seat <;> exact opened
    exact ⟨fun j other => by rw [reads, ite_eq_right other],
      next, ⟨count, sameCount.trans counted, inside, by rw [reads, ite_eq_left rfl]⟩,
      fun went => conn.State.noConfusion (placed.symm.trans went)⟩
  | _ => exact ⟨fun _ _ => rfl, row, selected, notTw⟩

private theorem other_slots_of_take (laws : TcpStorageLaws mem) {slot : Usize}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {ce : Bool} {now : U64} {mtu : U32} {result : Arrived} {row : conn.Conn Bf Rn}
    (selected : SlotSome mem before slot row) (notTw : row.incarnation.state ≠ .TimeWait)
    (run : AtRow mem before slot net bytes decoded seg ce now mtu result after) :
    OtherSlots mem slot before after := by
  cases run with
  | refused | refusedSyn => exact fun _ _ => rfl
  | taken handoff _ _ hand take =>
    obtain ⟨_, none_⟩ := Prod.mk.inj (Library.ok_inj
      (handoff.symm.trans (TcpEffect.time_wait_handoff_non_tw_eq mem _ _ net _ _ seg _ mtu _
        (by obtain ⟨_, _, _, read⟩ := selected; exact read) notTw)))
    subst none_
    cases hand with
    | vacant moved _ | live moved _ _ => cases moved
    | none =>
      cases take with
      | vacant read =>
        intro j _
        rw [laws.keep_vacant_row _ _ _ read]
      | @live old _ written back _ _ _ _ _ read _ _ _ owe =>
        have otherRows : OtherSlots mem slot before
            (if written.reports.pending then { before with rows := back (some written), reports_owed := true }
             else { before with rows := back (some written) }) := by
          intro j other
          obtain ⟨_, stored⟩ := laws.rows.2.1 _ _ _ _ read written
          have outside : j ≠ handoffSlot none slot := other
          split <;> exact (stored j).trans (ite_eq_right outside)
        cases owe with
        | none => exact otherRows
        | reset _ _ queued =>
          intro j other
          rw [TransportSteps.rows_of_owe_with_ts queued]
          exact otherRows j other

/-- Lookup, cookie confirmation and arrival leave the other slots of a retained row alone. -/
theorem found_other_of_retained_tick (laws : TcpStorageLaws mem)
    {start ticked final : Tcp M Bf Rn Rw Ow} {slot : Usize}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {syns : Syns}
    {ce : Bool} {now : U64} {mtu : U32} {result : Arrived} {row : conn.Conn Bf Rn}
    (tick : Tcp.tick_row_for_take mem start slot now = ok (false, ticked))
    (selected : SlotSome mem ticked slot row) (notTw : row.incarnation.state ≠ .TimeWait)
    (found : Found mem start network bytes decoded seg syns ce now mtu (ok (some slot)) result final) :
    ∀ j, j ≠ slot → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row final.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row ticked.rows j := by
  cases found with
  | untaken no | closed no | cookie no => cases Library.ok_inj no
  | gone same tickRun | goneClosed same tickRun | goneCookie same tickRun | moved same tickRun =>
    obtain rfl := Option.some.inj (Library.ok_inj same)
    cases congrArg Prod.fst (Library.ok_inj (tickRun.symm.trans tick))
  | row same tickRun confirm arrival =>
    obtain rfl := Option.some.inj (Library.ok_inj same)
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj (tickRun.symm.trans tick))
    obtain ⟨beforeTake, row, selected, notTw⟩ := other_slots_after_cookie laws selected notTw confirm
    intro j other
    exact (other_slots_of_take laws selected notTw arrival j other).trans (beforeTake j other)

/-- When a tick retains the target and it is outside TIME-WAIT, confirmation and arrival write that slot alone. -/
theorem take_other_of_retained_tick (laws : TcpStorageLaws mem)
    {start clocked ticked final : Tcp M Bf Rn Rw Ow} {slot : Usize}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {syns : Syns} {ce : Bool} {now eff : U64} {mtu : U32} {result : Arrived} {row : conn.Conn Bf Rn}
    (clock : Tcp.step_clock mem start now = ok (eff, clocked))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (accepted : syn_ignored seg.flags syns net = ok false)
    (find : Tcp.find_for mem clocked net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (tick : Tcp.tick_row_for_take mem clocked slot eff = ok (false, ticked))
    (selected : SlotSome mem ticked slot row) (notTw : row.incarnation.state ≠ .TimeWait)
    (run : Tcp.take_general_with_mtu mem start net bytes syns ce now mtu = ok (result, final)) :
    ∀ j, j ≠ slot → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row final.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row ticked.rows j := by
  cases TcpLayerTakeGeneral.to_run_with_mtu mem run with
  | dropped _ rejected => cases Library.ok_inj (rejected.symm.trans decode)
  | ignored _ decodedRun segRun ignored =>
    obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (decodedRun.symm.trans decode))
    obtain rfl := Library.ok_inj (segRun.symm.trans segment)
    cases Library.ok_inj (ignored.symm.trans accepted)
  | kept clockRun decodedRun segRun _ found =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (clockRun.symm.trans clock))
    obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (decodedRun.symm.trans decode))
    obtain rfl := Library.ok_inj (segRun.symm.trans segment)
    rw [find] at found
    exact found_other_of_retained_tick laws tick selected notTw found

/-- The take after a completed tick keeps every row in the ticked host. -/
theorem rowsKept_after_take_tick (laws : TcpStorageLaws mem)
    {start clocked ticked final : Tcp M Bf Rn Rw Ow} {slot : Usize} {closed : Bool}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {syns : Syns} {ce : Bool} {now eff : U64} {mtu : U32} {result : Arrived}
    (clock : Tcp.step_clock mem start now = ok (eff, clocked))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (segment : arrive.seg_of decoded (Slice.len bytes) = ok seg)
    (admitted : syn_ignored seg.flags syns net = ok false)
    (find : Tcp.find_for mem clocked net decoded.fields.source_port decoded.fields.destination_port = ok (some slot))
    (tick : Tcp.tick_row_for_take mem clocked slot eff = ok (closed, ticked))
    (run : Tcp.take_general_with_mtu mem start net bytes syns ce now mtu = ok (result, final)) :
    RowsKept mem ticked final := by
  cases TcpLayerTakeGeneral.to_run_with_mtu mem run with
  | dropped _ rejected => cases Library.ok_inj (rejected.symm.trans decode)
  | ignored _ decodedRun segRun ignored =>
    obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (decodedRun.symm.trans decode))
    obtain rfl := Library.ok_inj (segRun.symm.trans segment)
    cases Library.ok_inj (ignored.symm.trans admitted)
  | kept clockRun decodedRun segRun _ found =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (clockRun.symm.trans clock))
    obtain rfl := core.result.Result.Ok.inj (Library.ok_inj (decodedRun.symm.trans decode))
    obtain rfl := Library.ok_inj (segRun.symm.trans segment)
    obtain ⟨_, _, tickRun, rows⟩ := (ArriveSteps.holders (mem := mem)).since_tick laws nofun rfl (find ▸ found)
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj (tickRun.symm.trans tick))
    exact rows

end TcpLayerTopJoin
