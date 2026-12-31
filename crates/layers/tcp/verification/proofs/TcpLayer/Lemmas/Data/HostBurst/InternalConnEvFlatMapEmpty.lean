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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.LogOwes
import RfcFormTcpCalls.OwedResets
import TcpLayer.Inv.TopInv.OneWay
import TcpLayer.Inv.TopInv.OpenedLog
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataRfc

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataHostBurst

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {Message : Type}

theorem inc_ok_snoc_entry {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {last : Inc Message} {e : Entry Message}
    {offer : Nat → List (Option Bool)} {handed : Bool}
    (hok : last.Ok cfgOf secret tolPpm cfg offer handed)
    (hev_ok : ∀ net, network last.pair = some net → (Ev.entry e).Ok net)
    (htr' : ∀ net, network last.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg last.agreed
        (entries (last.carried ++ last.own) ++ [e]) last.start.isReopened offer handed
        (last.own.any Ev.isRebuilt)) :
    ({ last with own := last.own ++ [.entry e] } : Inc Message).Ok cfgOf secret tolPpm cfg offer handed := by
  rcases hok with ⟨net, hnet, hown, _⟩
  refine ⟨net, hnet, ?_, ?_⟩
  · intro ev hev
    simp only [List.mem_append, List.mem_singleton] at hev
    rcases hev with hev | rfl
    · exact hown ev hev
    · exact hev_ok net hnet
  · simp only [Inc.toConn, Conn.log, ← List.append_assoc, entries_snoc_entry]
    exact (htr' net hnet).cookie_eq (TcpLayerCookie.any_isRebuilt_snoc_entry _ _).symm

/-! ## `CallsEv` queue, report, timestamp, and `Kept` helpers for internal burst events -/

/-- A `CallsEv` is a pure internal connection event (empty `below`/`above`/`up`/`down`,
leaves `owedState` unchanged, does not add any new record name). -/
def IsInternalConnEv (nm : Nat) (t : Nat) (e : CallsEv Msg) : Prop :=
  (∃ en, e = .host (.conn nm ⟨none, none, .entry en⟩) ∧ en.time = t ∧
    ((∃ t0 c, en = .congestion t0 c) ∨
     (∃ t0 r, en = .rtt t0 r) ∨ (∃ t0 y, en = .lossDetected t0 y) ∨
     (∃ t0, en = .wire (.cwndReduced t0)) ∨ (∃ t0, en = .wire (.closed t0 .timeout)))) ∨
  (∃ r, e = .queueReport nm t r) ∨
  (∃ p, e = .negativeAdvice nm p t)

theorem internalConnEv_time {nm t : Nat} {e : CallsEv Msg} (he : IsInternalConnEv nm t e) :
    e.time = some t := by
  rcases he with ⟨en, rfl, ht, _⟩ | ⟨r, rfl⟩ | ⟨p, rfl⟩
  · simp [CallsEv.time, HostEv.time, Ev.time, ht]
  · rfl
  · rfl

theorem internalConnEvs_owe_nothing {nm t : Nat} {es : List (CallsEv Msg)} (internal : ∀ e ∈ es, IsInternalConnEv nm t e) :
    QueuesResets es :=
  ⟨fun e member => by rcases internal e member with ⟨_, rfl, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial,
    List.all_eq_true.mpr fun e member => by
      rcases internal e member with
        ⟨_, rfl, -, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl⟩

theorem internalConnEv_only_logged {nm t : Nat} {e : CallsEv Msg} (he : IsInternalConnEv nm t e) :
    OnlyLogged (toHostLog [e]) := by
  rcases he with ⟨en, rfl, _, kind⟩ | ⟨r, rfl⟩ | ⟨p, rfl⟩
  · rcases kind with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      exact OnlyLogged.entry rfl
  · exact OnlyLogged.entry rfl
  · exact OnlyLogged.entry rfl

theorem internalConnEvs_only_logged {nm t : Nat} {es : List (CallsEv Msg)}
    (events : ∀ e ∈ es, IsInternalConnEv nm t e) : OnlyLogged (toHostLog es) := by
  induction es with
  | nil => exact OnlyLogged.nil
  | cons event rest ih =>
    rw [show event :: rest = [event] ++ rest from rfl, toHostLog_append]
    exact (internalConnEv_only_logged (events event List.mem_cons_self)).append
      (ih (fun e member => events e (List.mem_cons_of_mem _ member)))

/-- Internal burst events send nothing. -/
theorem internalConnEvs_quiet {nm t : Nat} {es : List (CallsEv Msg)}
    (events : ∀ e ∈ es, IsInternalConnEv nm t e) :
    ((toHostLog es).flatMap hostEvents).any plainSend = false := by
  induction es with
  | nil => rfl
  | cons event rest ih =>
    rw [show event :: rest = [event] ++ rest from rfl, toHostLog_append, List.flatMap_append,
      List.any_append, ih (fun e member => events e (List.mem_cons_of_mem _ member)), Bool.or_false]
    rcases events event List.mem_cons_self with ⟨en, rfl, _, kind⟩ | ⟨report, rfl⟩ | ⟨advice, rfl⟩
    · rcases kind with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    · rfl
    · rfl

/-- Internal burst events may close with a timeout, but do not emit a handoff close. -/
theorem internalConnEvs_no_handoff {nm t : Nat} {es : List (CallsEv Msg)}
    (events : ∀ e ∈ es, IsInternalConnEv nm t e) :
    ∀ n tag time, HostEv.conn n tag ∈ toHostLog es →
      tag.ev ≠ .entry (.wire (.closed time .handOff)) := by
  induction es with
  | nil => intro _ _ _ member; cases member
  | cons event rest ih =>
    intro n tag time member closes
    rw [show event :: rest = [event] ++ rest from rfl, toHostLog_append] at member
    rcases List.mem_append.mp member with here | later
    · rcases events event List.mem_cons_self with ⟨en, rfl, _, kind⟩ | ⟨report, rfl⟩ | ⟨advice, rfl⟩
      · simp only [toHostLog, List.mem_singleton, HostEv.conn.injEq] at here
        rw [here.2] at closes
        rcases kind with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
          ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases closes
      · simp only [toHostLog, List.mem_singleton, HostEv.conn.injEq] at here
        rw [here.2] at closes
        cases closes
      · simp only [toHostLog, List.mem_singleton, HostEv.conn.injEq] at here
        rw [here.2] at closes
        cases closes
    · exact ih (fun e mem => events e (List.mem_cons_of_mem _ mem)) n tag time later closes

theorem internalConnEv_no_active_open {nm t : Nat} {e : CallsEv Msg} (he : IsInternalConnEv nm t e) :
    NoOpenOrTimer (toHostLog [e]) := by
  rcases he with ⟨en, rfl, _, kind⟩ | ⟨r, rfl⟩ | ⟨p, rfl⟩
  · rcases kind with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      exact NoOpenOrTimer.conn (fun _ _ _ _ equal => by cases equal)
  · exact NoOpenOrTimer.conn (fun _ _ _ _ equal => by cases equal)
  · exact NoOpenOrTimer.conn (fun _ _ _ _ equal => by cases equal)

theorem internalConnEvs_no_active_open {nm t : Nat} {es : List (CallsEv Msg)}
    (events : ∀ e ∈ es, IsInternalConnEv nm t e) : NoOpenOrTimer (toHostLog es) := by
  induction es with
  | nil => exact NoOpenOrTimer.nil
  | cons event rest ih =>
    rw [show event :: rest = [event] ++ rest from rfl, toHostLog_append]
    exact (internalConnEv_no_active_open (events event List.mem_cons_self)).append
      (ih (fun e member => events e (List.mem_cons_of_mem _ member)))

theorem internalConnEv_iface_empty {receiveBytes : Nat → Usize} {key : Std.Array U8 32#usize}
    {nm t : Nat} {e : CallsEv Msg} (he : IsInternalConnEv nm t e) :
    (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).below e = [] ∧
    (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).above e = [] ∧
    (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).up e = [] ∧
    (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).down e = [] := by
  rcases he with ⟨en, rfl, _, hkind⟩ | ⟨r, rfl⟩ | ⟨p, rfl⟩
  · rcases hkind with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [tcpHostForm, HostCalls.form, CallsEv.below, CallsEv.above, CallsEv.up, CallsEv.down,
        HostEv.below, HostEv.above, HostEv.up, HostEv.down, Tagged.below, Tagged.above, Tagged.up,
        Tagged.down, TcpProtoSpec.Ev.below, TcpProtoSpec.Ev.above, TcpProtoSpec.Ev.up,
        TcpProtoSpec.Ev.down, TcpProtoSpec.Ev.isOpen]
  · simp [tcpHostForm, HostCalls.form, CallsEv.below, CallsEv.above, CallsEv.up, CallsEv.down]
  · simp [tcpHostForm, HostCalls.form, CallsEv.below, CallsEv.above, CallsEv.up, CallsEv.down]

theorem internalConnEv_owedStep {nm t : Nat} {e : CallsEv Msg} (st : OwedState)
    (he : IsInternalConnEv nm t e) :
    owedStep st e = some st := by
  rcases he with ⟨en, rfl, _, _⟩ | ⟨r, rfl⟩ | ⟨p, rfl⟩ <;> rfl

theorem internalConnEv_flatMap_empty {receiveBytes : Nat → Usize} {key : Std.Array U8 32#usize}
    {nm t : Nat} {es : List (CallsEv Msg)}
    (hes : ∀ e ∈ es, IsInternalConnEv nm t e) :
    es.flatMap (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).below = [] ∧
    es.flatMap (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).above = [] ∧
    es.flatMap (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).up = [] ∧
    es.flatMap (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).down = [] := by
  induction es with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons a rest ih =>
    have ha := internalConnEv_iface_empty (receiveBytes := receiveBytes) (key := key) (cookieKey := cookieKey) (deviceMtu := deviceMtu)
      (hes a List.mem_cons_self)
    have hr := ih (fun e he => hes e (List.mem_cons_of_mem _ he))
    exact ⟨by simp [ha.1, hr.1], by simp [ha.2.1, hr.2.1],
      by simp [ha.2.2.1, hr.2.2.1], by simp [ha.2.2.2, hr.2.2.2]⟩

end TcpLayerTopDataHostBurst
