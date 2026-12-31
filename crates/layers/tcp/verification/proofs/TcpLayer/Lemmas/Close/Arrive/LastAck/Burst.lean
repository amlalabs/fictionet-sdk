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
import TcpLayer.Effect.Output.StartWait
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.Arrive.LastAck.Log
import TcpLayer.Lemmas.Close.Frame
import TcpLayer.Lemmas.Close.Log
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

/-! # Phase 3 (close): the closed row and the call-layer burst of a LAST-ACK close

Pieces of `TcpLayerTopCloseArriveLastAckFinish`:
* `LastAckCloseRel`: the row after LAST-ACK processed the ACK of our FIN and
  `close_row` ran (RFC 9293 §3.10.7.4: "delete the TCB, enter the CLOSED
  state, and return");
* call-layer facts of the burst `.received x m`, reaction entries,
  `.wire (.closed t .finished)`, `.queueReport nm t .closedNormally`: host
  log, pending resets and reports, times, and interface content.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopCloseLog TcpLayerTopCloseFrame
open TcpLayerTopCloseHelpers
open TcpLayerTopCloseArriveLastAckLog

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveLastAckBurst

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- The row after LAST-ACK processed the ACK of our FIN and `close_row` ran:
CLOSED, timers stopped, the Normal close report pending, and the closed
row's slot facts. -/
structure LastAckCloseRel {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (config : RowPlaces) (deviceMtu : Aeneas.Std.U32) (i : Usize)
    (row c' : conn.Conn Bf Rn) (now1 : U64) : Prop where
  state : c'.state = conn.State.Closed
  now_le : c'.now.val ≤ now1.val
  generation : c'.generation = row.generation
  reset : c'.reset = conn.Reset.None
  timers : c'.timers = conn.Timers.NONE
  cold_sound : ColdMaskSound c'
  keep_alive_at : c'.keep_alive_at = seq.FAR
  user_timeout_at : c'.user_timeout_at = seq.FAR
  keep_alive_owed : c'.keep_alive_owed = conn.KeepAlive.No
  reopen_tw_far : c'.tw_at_far = false
  rtt_config : c'.rtt_config = row.rtt_config
  next_rtt_config : c'.next_rtt_config = row.next_rtt_config
  r2_syn_ms : c'.retrans.r2_syn_ms = row.retrans.r2_syn_ms
  reports : c'.reports = { row.reports with close := conn.CloseReport.Normal, pending := true }
  advice : row.retrans.negative_advice_owed = false → c'.retrans.negative_advice_owed = false
  recv_storage : c'.recv_buffer.storage = row.recv_buffer.storage
  recv_buffer : c'.recv_buffer = row.recv_buffer
  recv_fin : c'.incarnation.recv.fin = row.incarnation.recv.fin
  orphaned : c'.orphaned = row.orphaned
  ended : row.incarnation.ended = none → c'.incarnation.ended = none
  recv_window : c'.recv.edge.val - c'.recv.next.val ≤ 1073741824
  send_fin : c'.send.fin = conn.Fin.None
  send_iss : c'.send.iss = row.send.iss
  send_empty : c'.send_buffer.len = 0#usize
  slot_wf : ∀ cs l, SlotWf laws config deviceMtu cs l i c'

/-- The closed row has nothing left to send, so no wait starts on it. -/
theorem LastAckCloseRel.waited {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : RowPlaces} {deviceMtu : Aeneas.Std.U32} {i : Usize} {row c' : conn.Conn Bf Rn}
    {now1 : U64} (close : LastAckCloseRel laws config deviceMtu i row c' now1) :
    TcpEffect.waitedRow c' = c' :=
  TcpEffect.waitedRow_idle close.send_empty (TcpEffect.finUnsent_none c' close.send_fin)

theorem nonDecreasing_append_at {l es : List (CallsEv Msg)} {t : Nat}
    (hnd : NonDecreasing l) (hl : ∀ x ∈ l, ∀ tx, x.time = some tx → tx ≤ t)
    (hes : ∀ e ∈ es, e.time = some t) :
    NonDecreasing (l ++ es) := by
  unfold NonDecreasing at *
  rw [List.pairwise_append]
  refine ⟨hnd, ?_, ?_⟩
  · have : ∀ (xs : List (CallsEv Msg)), (∀ e ∈ xs, e.time = some t) →
        List.Pairwise (fun a b => ∀ ta tb, a.time = some ta → b.time = some tb → ta ≤ tb) xs := by
      intro xs hxs
      induction xs with
      | nil => exact List.Pairwise.nil
      | cons y rest ih =>
        refine List.Pairwise.cons (fun b hb ta tb hta htb => ?_) (ih (fun e he => hxs e (List.mem_cons_of_mem _ he)))
        rw [hxs y List.mem_cons_self] at hta; rw [hxs b (List.mem_cons_of_mem _ hb)] at htb
        cases hta; cases htb; exact le_refl _
    exact this es hes
  · intro a ha b hb ta tb hta htb
    rw [hes b hb] at htb; cases htb
    exact hl a ha ta hta

theorem toHostLog_map_host (nm : Nat) (xs : List (Tagged Msg)) :
    toHostLog (xs.map fun x => CallsEv.host (HostEv.conn nm x)) = xs.map (HostEv.conn nm) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [toHostLog, ih]

theorem owedFrom_map_host (nm : Nat) (st : OwedState) (xs : List (Tagged Msg)) :
    owedFrom st (xs.map fun x => CallsEv.host (HostEv.conn nm x)) = some st := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [owedFrom, HostCalls.owedStep, noDeferredReply, ih]

theorem reportsFrom_map_host (nm : Nat) (prs : List (Nat × Report)) (xs : List (Tagged Msg)) :
    pendingReportsFrom prs (xs.map fun x => CallsEv.host (HostEv.conn nm x)) = some prs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [pendingReportsFrom, reportsStep, ih]

/-- A host event of record `nm` that is an own entry with no pair and no
interface content (`.rtt`, `.congestion`, `.wire (.closed ..)`). -/
def Quiet (e : Entry Msg) : Prop :=
  (∃ t r, e = .rtt t r) ∨ (∃ t c, e = .congestion t c) ∨ (∃ t c, e = .wire (.closed t c))

theorem quiet_iface (rb : Nat → Usize) (key : Std.Array U8 32#usize) (nm : Nat) {e : Entry Msg}
    (he : Quiet e) :
    (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).below (.host (.conn nm ⟨none, none, .entry e⟩)) = [] ∧
    (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).above (.host (.conn nm ⟨none, none, .entry e⟩)) = [] ∧
    (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).up (.host (.conn nm ⟨none, none, .entry e⟩)) = [] ∧
    (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).down (.host (.conn nm ⟨none, none, .entry e⟩)) = [] := by
  rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
    simp [tcpHostForm, HostCalls.form, CallsEv.below, CallsEv.above, CallsEv.up, CallsEv.down,
      HostEv.below, HostEv.above, HostEv.up, HostEv.down, Tagged.below, Tagged.above, Tagged.up,
      Tagged.down, TcpProtoSpec.Ev.below, TcpProtoSpec.Ev.above, TcpProtoSpec.Ev.up,
      TcpProtoSpec.Ev.down, TcpProtoSpec.Ev.isOpen]

theorem quiet_flatMap (rb : Nat → Usize) (key : Std.Array U8 32#usize) (nm : Nat)
    (es : List (Entry Msg)) (hes : ∀ e ∈ es, Quiet e) :
    ((es.map reactTag).map fun y => CallsEv.host (HostEv.conn nm y)).flatMap (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).below = [] ∧
    ((es.map reactTag).map fun y => CallsEv.host (HostEv.conn nm y)).flatMap (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).above = [] ∧
    ((es.map reactTag).map fun y => CallsEv.host (HostEv.conn nm y)).flatMap (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).up = [] ∧
    ((es.map reactTag).map fun y => CallsEv.host (HostEv.conn nm y)).flatMap (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).down = [] := by
  induction es with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons e rest ih =>
    have h0 := quiet_iface (cookieKey := cookieKey) (deviceMtu := deviceMtu) rb key nm (hes e List.mem_cons_self)
    have hr := ih (fun e' he' => hes e' (List.mem_cons_of_mem _ he'))
    simp only [List.map_cons, List.flatMap_cons] at hr ⊢
    exact ⟨by rw [show reactTag e = ⟨none, none, .entry e⟩ from rfl, h0.1, hr.1]; rfl,
      by rw [show reactTag e = ⟨none, none, .entry e⟩ from rfl, h0.2.1, hr.2.1]; rfl,
      by rw [show reactTag e = ⟨none, none, .entry e⟩ from rfl, h0.2.2.1, hr.2.2.1]; rfl,
      by rw [show reactTag e = ⟨none, none, .entry e⟩ from rfl, h0.2.2.2, hr.2.2.2]; rfl⟩

theorem mem_names_map_conn {nm n : Nat} {xs : List (Tagged Msg)}
    (h : n ∈ names (xs.map (HostEv.conn nm))) : n = nm := by
  induction xs with
  | nil => cases h
  | cons y rest ih =>
    simp only [List.map_cons, names, List.mem_cons] at h
    rcases h with h | h
    · exact h
    · exact ih h

theorem latest_all_at (rb : Nat → Usize) (key : Std.Array U8 32#usize) {t : Nat} :
    ∀ (es : List (CallsEv Msg)), es ≠ [] → (∀ e ∈ es, e.time = some t) →
      (tcpHostForm rb deviceMtu key (tcpCookieTags cookieKey)).latest es = t
  | [], hne, _ => absurd rfl hne
  | [e], _, hes => by
    rw [TcpLayerTopCloseLog.latest_single, hes e (by simp)]; rfl
  | e :: e' :: rest, _, hes => by
    have ih := latest_all_at rb key (e' :: rest) (List.cons_ne_nil _ _)
      (fun y hy => hes y (List.mem_cons_of_mem _ hy))
    simp only [Machines.Rfc.latest] at ih ⊢
    rw [ih, TcpLayerTopCloseLog.form_time, hes e List.mem_cons_self]
    simp

end TcpLayerTopCloseArriveLastAckBurst
