import LayerOnTime
import TcpLayer.Top.Calls.CallsRan
import TcpLayer.Top.Calls.LogSteps
import TcpLayer.Top.Calls.MemoryMut
import TcpLayer.Top.Calls.RefusedCall
import TcpLayer.Top.Join.InPlace.Receive
import TcpLayer.Top.Join.InPlace.Send
import TcpLayer.Top.Join.RowsHeldRel
import TcpLayer.Top.Ran.CloseStep
import TcpLayer.Top.Ran.ReadStep
import TcpLayer.Top.Ran.WriteStep
import TcpLayer.Top.Wake.TextStood

/-! # A run of calls, followed step by step

`CallsRan.walk` is the one place where a proof goes through the steps of a run. What holds of the host after a run is read
off the steps of its rows (`TcpRan.RowStep`), each with what it puts on record (`TcpRan.Onward`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Calls (OnTime)
open TcpLayerTopInv TcpLayerTopJoin TcpProtoSpec TcpProtoSpec.HostCalls
open TcpLayerTopRowsInvPlus (OnlyAborts)
open TcpLayerStepClock (effNow stepped_eq)
open TcpLayerTopFrameSendHeld (RowsHeld)
open TcpRan (RowStep)

set_option autoImplicit false

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {opens : Usize → Prop} {now : U64}
  {host next last : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {events : List LayerEvSettle}

local notation "Ran" => List (TcpSettleCall × TcpSettleAnswer)

namespace TcpRan

/-- The entries `es` that the calls `one`, made at `now`, add to the log. Text that waited through them counts its wait as
before. -/
structure Onward (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem) (config : TcpHostConfig)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : U32) (now : U64) (host : Tcp M Bf Rn Rw Ow)
    (log : List TcpSettleEv) (events : List LayerEvSettle) (one : Ran) (es : List TcpSettleEv) (next : Tcp M Bf Rn Rw Ow) :
    Prop where
  after : TcpTop.TcpRel mem laws config key cookieKey deviceMtu next (log ++ es) (events ++ TcpTop.callEvents one)
  timed : let r := TcpTop.tcpForm config key cookieKey deviceMtu
    r.At (r.clock log now) es ∧ OnTime r log es (r.clock log now) (r.clock log now)
  sends : OnlyAborts (project es)
  none_ : one = [] → es = []
  stood : TcpTop.TextStood mem laws config key cookieKey deviceMtu host log next (log ++ es)

theorem RowStep.onward {one : Ran} (step : RowStep mem laws deviceMtu opens now host one next)
    (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events) :
    ∃ es, Onward mem laws config key cookieKey deviceMtu now host log events one es next := by
  have held {host : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {rows : Rw} (held : RowsHeld mem laws host rows) :
      TcpTop.TextStood mem laws config key cookieKey deviceMtu host log { host with rows } log :=
    .of_call (fun _ timed => timed.of_rows_held held) fun _ _ from_ => from_.of_rows_held held
  cases step with
  | call admitted _ ran =>
    obtain ⟨after, at_, onTime⟩ := TcpTop.TcpRel.host_steps live admitted ran
    exact ⟨_, after, ⟨at_, onTime⟩, TcpTop.hostSteps_onlyAborts _ _, nofun,
      (TcpTop.TextStood.of_call (fun rel' timed => timed.of_host_call live ran rel')
        fun rel' waited from_ => from_.of_host_call live ran rel' waited).later _⟩
  | room same =>
    have after : TcpTop.TcpRel mem laws config key cookieKey deviceMtu _ log events := live.of_rowsHeld same
    exact ⟨[], by simpa [TcpTop.callEvents] using after, ⟨List.forall_mem_nil _, by simp [OnTime]⟩, .nil,
      fun _ => rfl, (held same).later []⟩
  | sent room place owned ran written same =>
    have lent := live.of_rowsHeld room
    obtain ⟨es, after, at_, onTime, sends⟩ := send_in_place_open now _ lent place owned ran written
    exact ⟨es, after.of_rowsHeld same, ⟨at_, onTime⟩, sends, nofun, ((held room).trans lent ((TcpTop.TextStood.of_call
      (fun rel' timed => timed.of_send_in_place lent place ran rfl (fun on => (Bool.or_eq_true ..).mpr (.inl on))
        (fun _ _ on => (Bool.or_eq_true ..).mpr (.inr on)) rel')
      fun rel' waited from_ => from_.of_send_in_place lent place ran rfl rel' waited).later es)).trans after (held same)⟩
  | received place owned some_ held consumed =>
    obtain ⟨es, after, at_, onTime, sends⟩ := consume_in_place_open now live _ place owned some_ held consumed
    exact ⟨es, after, ⟨at_, onTime⟩, sends, nofun, (TcpTop.TextStood.of_call
      (fun rel' timed => timed.of_consume_in_place live place consumed rfl (by exact id) rel')
      fun rel' waited from_ => from_.of_consume_in_place live place consumed rfl rel' waited).later es⟩
  | @refused call _ data _ asks _ same =>
    obtain ⟨_, _, asks, other, unread⟩ : ∃ who asked, (∀ us, tcpReading.above us (.call (call, data)) = .call who asked) ∧
        asked ≠ .receive ∧ ∀ nm count, call ≠ .ReceiveRead nm count := by
      rcases asks with rfl | rfl <;> exact ⟨_, _, fun _ => rfl, nofun, nofun⟩
    obtain ⟨es, after, at_, onTime, sends⟩ := TcpTop.TcpRel.refused_steps live now asks other unread
      (err := .ConnectionDoesNotExist) (why := .connectionDoesNotExist) trivial []
    rw [stepped_eq] at after
    have waits : TcpTop.TextStood mem laws config key cookieKey deviceMtu host log
        { host with clock := effNow host now } log := .of_call
      (fun rel' timed => timed.of_same live rel' rfl (.of_rows (fun _ _ => .refl _) rfl)) fun _ _ from_ => by exact from_
    exact ⟨es, after.of_rowsHeld same, ⟨at_, onTime⟩, sends, nofun, (waits.later es).trans after (held same)⟩

end TcpRan

namespace TcpTop

/-- What holds at the end of a run, and before each step where it holds after it, holds at the start. -/
theorem CallsRan.walk {P : Tcp M Bf Rn Rw Ow → List TcpSettleEv → List LayerEvSettle → Ran → Prop} {calls : Ran}
    (ran : CallsRan mem deviceMtu opens now host calls last)
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events)
    (nil : ∀ {log events}, TcpRel mem laws config key cookieKey deviceMtu last log events → P last log events [])
    (step : ∀ {host next log events one es more}, TcpRel mem laws config key cookieKey deviceMtu host log events →
      RowStep mem laws deviceMtu opens now host one next → CallsRan mem deviceMtu opens now host one next →
      TcpRan.Onward mem laws config key cookieKey deviceMtu now host log events one es next →
      CallsRan mem deviceMtu opens now next more last → P next (log ++ es) (events ++ callEvents one) more →
      P host log events (one ++ more)) : P host log events calls := by
  have on {host next log events one more} (live : TcpRel mem laws config key cookieKey deviceMtu host log events)
      (did : RowStep mem laws deviceMtu opens now host one next) (made : CallsRan mem deviceMtu opens now host one next)
      (rest : CallsRan mem deviceMtu opens now next more last)
      (ih : ∀ {log events}, TcpRel mem laws config key cookieKey deviceMtu next log events → P next log events more) :
      P host log events (one ++ more) :=
    let ⟨_, onward⟩ := did.onward live
    step live did made onward rest (ih onward.after)
  induction ran generalizing log events with
  | nil _ => exact nil live
  | call admitted within ran rest ih =>
    exact on live (.call admitted within ran) (.call admitted within ran (.nil _)) rest (ih · nil step on)
  | sent named ran some_ first rest ih =>
    exact on live (TcpRan.write_step live named ran some_ first) (.sent named ran some_ first (.nil _)) rest (ih · nil step on)
  | received ready here ran some_ rest ih =>
    exact on live (TcpRan.read_step live _ ready here ran some_) (.received ready here ran some_ (.nil _)) rest
      (ih · nil step on)
  | unsent ran none_ rest ih =>
    exact on live (TcpRan.unsent_step live ran none_) (.unsent ran none_ (.nil _)) rest (ih · nil step on)
  | unread ran none_ rest ih =>
    exact on live (TcpRan.unread_step live ran none_) (.unread ran none_ (.nil _)) rest (ih · nil step on)
  | closed ran named rest ih =>
    exact on live (TcpRan.close_step live ran named) (.closed ran named (.nil _)) rest (ih · nil step on)
  | aborted ran named rest ih =>
    exact on live (TcpRan.abort_step live ran named) (.aborted ran named (.nil _)) rest (ih · nil step on)
  | room ran sizes rest ih =>
    exact on live (TcpRan.room_step live ran sizes) (.room ran sizes (.nil _)) rest (ih · nil step on)
  | lent ran agree rest ih =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((memory_mut_eq mem _).symm.trans ran)
    exact on live (.room (.of_reads agree.count agree.row)) (.lent ran agree (.nil _)) rest (ih · nil step on)

/-- The relation after the calls, with the entries that they added. -/
theorem CallsRan.related {calls : Ran} (ran : CallsRan mem deviceMtu opens now host calls last)
    (live : TcpRel mem laws config key cookieKey deviceMtu host log events) :
    ∃ steps, TcpRel mem laws config key cookieKey deviceMtu last (log ++ steps) (events ++ callEvents calls) :=
  ran.walk live (P := fun _ log events calls => ∃ steps, TcpRel mem laws config key cookieKey deviceMtu last
      (log ++ steps) (events ++ callEvents calls))
    (fun live => ⟨[], by simpa [callEvents] using live⟩)
    fun {_ _ _ _ _ es _} _ _ _ _ _ ⟨steps, after⟩ =>
      ⟨es ++ steps, by simpa only [callEvents_append, List.append_assoc] using after⟩

end TcpTop
