import TcpLayer.Lemmas.Data.Proc.Burst
import TcpLayer.Lemmas.Data.Kept
/-! # Pure `HostForm` / `HostCalls` multi-event burst lifting (`TcpLayerTopDataHostBurst`)

Composes `hostReads_snoc_conn_*`, `owedState`, `pendingReports`, `names`,
`NonDecreasing`, and `Kept` across every multi-event Phase 2 burst:
* `reopenOkUntimed_snoc_cwndReduced_opened`: preserves `ReopenOkUntimed` when
  a `.reopened` incarnation appends `.cwndReduced t`.
* `hostReads_snoc_conn_nonWireReact_of_trace`: uniform `HostReads` wrapper for
  `.rtt`, `.congestion`, and `.report`.
* `hostReads_snoc_conn_cwndReduced_of_open`: discharges `hreopen`/`hresumed`
  automatically on non-`resumed` open rows (`last.start ≠ .resumed`).
* `calls_burst_queues_and_kept`: universal `owedState`, `pendingReports`,
  `NonDecreasing`, `latest`, and `Kept` (empty interface) lifting for any
  internal tick/loss reaction `CallsEv` burst.

100% independent of Aeneas layer structs and `RowMatchesInc`.
-/

open Aeneas Aeneas.Std
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataKept
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataRfcReact TcpLayerTopDataRfcReactTrace
open TcpLayerTopDataRfcLoss TcpLayerTopDataRfcLossHost
open TcpLayerTopDataRfcTick TcpLayerTopDataRfcTickClose
open TcpLayerTopDataTickBurst TcpLayerTopDataProcBurst

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataHostBurst

variable {Message : Type}

/-! ## `ReopenOkUntimed` and uniform `HostReads` wrappers -/

theorem reopenOkUntimed_snoc_cwndReduced_opened {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {aOld aNew : Agreed} {old opened : List Event} {t : Nat}
    (hro : ReopenOkUntimed cfgOf secret net tolPpm aOld old aNew opened [])
    (hvu' : ValidTraceUntimed cfgOf secret net tolPpm aNew (opened ++ [.cwndReduced t])) :
    ReopenOkUntimed cfgOf secret net tolPpm aOld old aNew (opened ++ [.cwndReduced t]) [] := by
  rcases hro with ⟨hOld, _, ⟨x, y, tail, hlast, hact, hopen, ht, hb, ha⟩, hisn, _, hstamps⟩
  refine ⟨hOld, hvu',
    ⟨x, y, tail ++ [.cwndReduced t], hlast, hact, by rw [hopen]; simp, ht, hb, ha⟩,
    fun iss h => hisn iss (by rw [sndState_snoc_cwndReduced] at h; exact h),
    fun h => by rcases h with ⟨z, hz, _⟩ | ⟨t0, hz⟩ <;> simp at hz, hstamps⟩

theorem inc_ok_snoc_entry {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {last : Inc Message} {e : Entry Message}
    (hok : last.Ok cfgOf secret tolPpm cfg)
    (hev_ok : ∀ net, network last.pair = some net → (Ev.entry e).Ok net)
    (htr' : ∀ net, network last.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg last.agreed
        (entries (last.carried ++ last.own) ++ [e]) last.start.isReopened) :
    ({ last with own := last.own ++ [.entry e] } : Inc Message).Ok cfgOf secret tolPpm cfg := by
  rcases hok with ⟨net, hnet, hown, _⟩
  refine ⟨net, hnet, ?_, ?_⟩
  · intro ev hev
    simp only [List.mem_append, List.mem_singleton] at hev
    rcases hev with hev | rfl
    · exact hown ev hev
    · exact hev_ok net hnet
  · simp only [Inc.toConn, Conn.log, ← List.append_assoc, entries_snoc_entry]
    exact htr' net hnet

theorem hostReads_snoc_conn_nonWireReact_of_trace {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {nm : Nat} {init : List (Inc Message)} {last : Inc Message} {e : Entry Message}
    (he : IsNonWireReactEntry e)
    (hhr : HostReads cfgOf secret tolPpm cfg log cs)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [last])
    (htime : ∀ ev ∈ log, ∀ te, ev.time = some te → te ≤ e.time)
    (hlast_ok : ∀ net, network last.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg last.agreed
        (entries (last.carried ++ last.own) ++ [e]) last.start.isReopened)
    (hno_listen : nextStart last.toConn ≠ .listen) :
    let ev : HostEv Message := .conn nm ⟨none, none, .entry e⟩
    let cs' : Nat → List (Inc Message) := fun n =>
      if n = nm then init ++ [{ last with own := last.own ++ [.entry e] }] else cs n
    HostReads cfgOf secret tolPpm cfg (log ++ [ev]) cs' := by
  have hrec := hhr.1 nm hmem
  rw [hcs_nm] at hrec
  have hok_last : last.Ok cfgOf secret tolPpm cfg := hrec.2.2.2.2.2.2.2.2 last (by simp)
  have hev_ok : ∀ net, network last.pair = some net → (Ev.entry e).Ok net := fun _ _ => by
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  exact hostReads_snoc_conn_nonWireReact he hhr hmem hcs_nm htime
    (inc_ok_snoc_entry hok_last hev_ok hlast_ok) hno_listen

private theorem reopens_get_last_reopened {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {init : List (Inc Message)} {last prev : Inc Message}
    (hre : IncReopens cfgOf secret tolPpm (init ++ [last]))
    (hprev : init.getLast? = some prev)
    (hstart : last.start = .reopened)
    {net : Network} (hnet : network prev.pair = some net) :
    ReopenOkUntimed cfgOf secret net tolPpm prev.agreed prev.proto last.agreed last.proto [] := by
  induction init with
  | nil => simp at hprev
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hprev
      subst hprev
      simp only [List.cons_append, List.nil_append, IncReopens] at hre
      have h1 := hre.1 hstart net hnet
      simpa [resumedOwn, entries, proj] using h1
    | cons b rest' =>
      have hprev' : (b :: rest').getLast? = some prev := by
        simpa [List.getLast?_cons_cons] using hprev
      simp only [List.cons_append, IncReopens] at hre
      exact ih hre.2 hprev'

private theorem pairsLinked_get_last_reopened
    {init : List (Inc Message)} {last prev : Inc Message}
    (hpl : PairsLinked (init ++ [last]))
    (hprev : init.getLast? = some prev)
    (hstart : last.start = .reopened) :
    last.pair = prev.pair := by
  induction init with
  | nil => simp at hprev
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hprev
      subst hprev
      simp only [List.cons_append, List.nil_append, PairsLinked] at hpl
      rcases hpl.1 with heq | ⟨hbad, _⟩
      · exact heq
      · rw [hstart] at hbad; simp at hbad
    | cons b rest' =>
      have hprev' : (b :: rest').getLast? = some prev := by
        simpa [List.getLast?_cons_cons] using hprev
      simp only [List.cons_append, PairsLinked] at hpl
      exact ih hpl.2 hprev'

theorem hostReads_snoc_conn_cwndReduced_of_open {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {nm : Nat} {init : List (Inc Message)} {last : Inc Message} {t : Nat}
    (hhr : HostReads cfgOf secret tolPpm cfg log cs)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [last])
    (hend : ended last.proto = false)
    (hnot_resumed : last.start.isResumed = false)
    (htime : ∀ e0 ∈ log, ∀ te, e0.time = some te → te ≤ t)
    (hlast_ok : ∀ net, network last.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg last.agreed
        (entries (last.carried ++ last.own) ++ [.wire (.cwndReduced t)]) last.start.isReopened) :
    let ev : HostEv Message := .conn nm ⟨none, none, .entry (.wire (.cwndReduced t))⟩
    let cs' : Nat → List (Inc Message) := fun n =>
      if n = nm then init ++ [{ last with own := last.own ++ [.entry (.wire (.cwndReduced t))] }]
      else cs n
    HostReads cfgOf secret tolPpm cfg (log ++ [ev]) cs' := by
  have hrec := hhr.1 nm hmem
  rw [hcs_nm] at hrec
  refine hostReads_snoc_conn_cwndReduced hhr hmem hcs_nm hend htime ?_
    (fun _ _ _ _ hres => by rw [hnot_resumed] at hres; cases hres) hlast_ok
  intro prev hprev hstart net hnet
  have hro := reopens_get_last_reopened hrec.2.2.2.1 hprev hstart hnet
  have hpair_eq := pairsLinked_get_last_reopened hrec.2.2.1 hprev hstart
  have hnet_last : network last.pair = some net := by rw [hpair_eq]; exact hnet
  have htr' := hlast_ok net hnet_last
  have hvu' : ValidTraceUntimed cfgOf secret net tolPpm last.agreed (last.proto ++ [.cwndReduced t]) := by
    have hvu := htr'.2.2.2.2.1
    rw [proj_snoc_cwndReduced] at hvu
    exact hvu
  exact reopenOkUntimed_snoc_cwndReduced_opened hro hvu'

/-! ## `CallsEv` queue, report, timestamp, and `Kept` helpers for internal burst events -/

/-- A `CallsEv` is a pure internal connection event (empty `below`/`above`/`up`/`down`,
leaves `owedState` unchanged, does not add any new record name). -/
def IsInternalConnEv (nm : Nat) (t : Nat) (e : CallsEv Msg) : Prop :=
  (∃ en, e = .host (.conn nm ⟨none, none, .entry en⟩) ∧ en.time = t ∧
    ((∃ t0, en = .timerExpired t0) ∨ (∃ t0 c, en = .congestion t0 c) ∨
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

theorem internalConnEv_no_wire_close {nm t : Nat} {e : CallsEv Msg} (he : IsInternalConnEv nm t e) :
    NoWireClose (toHostLog [e]) := by
  rcases he with ⟨en, rfl, _, kind⟩ | ⟨r, rfl⟩ | ⟨p, rfl⟩
  · rcases kind with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      exact NoWireClose.conn (fun _ equal => by cases equal)
  · exact NoWireClose.conn (fun _ equal => by cases equal)
  · exact NoWireClose.conn (fun _ equal => by cases equal)

theorem internalConnEv_no_rtt_cleared {nm t : Nat} {e : CallsEv Msg} (he : IsInternalConnEv nm t e) :
    NoRttClearLog (toHostLog [e]) := by
  rcases he with ⟨en, rfl, _, kind⟩ | ⟨r, rfl⟩ | ⟨p, rfl⟩
  · rcases kind with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      exact NoRttClearLog.conn (fun _ equal => by cases equal)
  · exact NoRttClearLog.conn (fun _ equal => by cases equal)
  · exact NoRttClearLog.conn (fun _ equal => by cases equal)

theorem internalConnEvs_no_wire_close {nm t : Nat} {es : List (CallsEv Msg)}
    (events : ∀ e ∈ es, IsInternalConnEv nm t e) : NoWireClose (toHostLog es) := by
  induction es with
  | nil => exact NoWireClose.nil
  | cons event rest ih =>
    rw [show event :: rest = [event] ++ rest from rfl, toHostLog_append]
    exact (internalConnEv_no_wire_close (events event List.mem_cons_self)).append
      (ih (fun e member => events e (List.mem_cons_of_mem _ member)))

theorem internalConnEvs_no_rtt_cleared {nm t : Nat} {es : List (CallsEv Msg)}
    (events : ∀ e ∈ es, IsInternalConnEv nm t e) : NoRttClearLog (toHostLog es) := by
  induction es with
  | nil => exact NoRttClearLog.nil
  | cons event rest ih =>
    rw [show event :: rest = [event] ++ rest from rfl, toHostLog_append]
    exact (internalConnEv_no_rtt_cleared (events event List.mem_cons_self)).append
      (ih (fun e member => events e (List.mem_cons_of_mem _ member)))

theorem internalConnEv_no_active_open {nm t : Nat} {e : CallsEv Msg} (he : IsInternalConnEv nm t e) :
    NoActiveOpen (toHostLog [e]) := by
  rcases he with ⟨en, rfl, _, kind⟩ | ⟨r, rfl⟩ | ⟨p, rfl⟩
  · rcases kind with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      exact NoActiveOpen.conn (fun _ _ _ _ equal => by cases equal)
  · exact NoActiveOpen.conn (fun _ _ _ _ equal => by cases equal)
  · exact NoActiveOpen.conn (fun _ _ _ _ equal => by cases equal)

theorem internalConnEvs_no_active_open {nm t : Nat} {es : List (CallsEv Msg)}
    (events : ∀ e ∈ es, IsInternalConnEv nm t e) : NoActiveOpen (toHostLog es) := by
  induction es with
  | nil => exact NoActiveOpen.nil
  | cons event rest ih =>
    rw [show event :: rest = [event] ++ rest from rfl, toHostLog_append]
    exact (internalConnEv_no_active_open (events event List.mem_cons_self)).append
      (ih (fun e member => events e (List.mem_cons_of_mem _ member)))

theorem internalConnEv_iface_empty {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {nm t : Nat} {e : CallsEv Msg} (he : IsInternalConnEv nm t e) :
    (tcpHostForm receiveBytes key).below e = [] ∧
    (tcpHostForm receiveBytes key).above e = [] ∧
    (tcpHostForm receiveBytes key).up e = [] ∧
    (tcpHostForm receiveBytes key).down e = [] := by
  rcases he with ⟨en, rfl, _, hkind⟩ | ⟨r, rfl⟩ | ⟨p, rfl⟩
  · rcases hkind with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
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

theorem internalConnEv_flatMap_empty {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {nm t : Nat} {es : List (CallsEv Msg)}
    (hes : ∀ e ∈ es, IsInternalConnEv nm t e) :
    es.flatMap (tcpHostForm receiveBytes key).below = [] ∧
    es.flatMap (tcpHostForm receiveBytes key).above = [] ∧
    es.flatMap (tcpHostForm receiveBytes key).up = [] ∧
    es.flatMap (tcpHostForm receiveBytes key).down = [] := by
  induction es with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons a rest ih =>
    have ha := internalConnEv_iface_empty (receiveBytes := receiveBytes) (key := key)
      (hes a List.mem_cons_self)
    have hr := ih (fun e he => hes e (List.mem_cons_of_mem _ he))
    exact ⟨by simp [ha.1, hr.1], by simp [ha.2.1, hr.2.1],
      by simp [ha.2.2.1, hr.2.2.1], by simp [ha.2.2.2, hr.2.2.2]⟩

theorem internalConnEv_at {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {nm t : Nat} {es : List (CallsEv Msg)}
    (hes : ∀ e ∈ es, IsInternalConnEv nm t e) :
    (tcpHostForm receiveBytes key).At t es := by
  intro e he te hte
  have ht := internalConnEv_time (hes e he)
  simp only [tcpHostForm, HostCalls.form, ht, Option.some.injEq] at hte
  exact hte.symm

theorem kept_append_internal_burst {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {l es : List (CallsEv Msg)} {h : List LayerEv} {nm t : Nat}
    (hk : Kept (tcpHostForm receiveBytes key) tcpReading l h)
    (hes : ∀ e ∈ es, IsInternalConnEv nm t e)
    (hallowed : (tcpHostForm receiveBytes key).Allowed (l ++ es)) :
    Kept (tcpHostForm receiveBytes key) tcpReading (l ++ es) h := by
  obtain ⟨hb, ha, hu, hd⟩ := internalConnEv_flatMap_empty (receiveBytes := receiveBytes) (key := key) hes
  have hstep := kept_step (hs := []) hk hallowed
    (by rw [hb]; rfl) (by rw [ha]; rfl)
    (by rw [hu]; exact List.Forall₂.nil) (by rw [hd]; exact List.Forall₂.nil)
  simpa using hstep

theorem pendingReports_snoc_nonReport_internal {l : List (CallsEv Msg)}
    {prs : List (Nat × Report)} {nm t : Nat} {e : CallsEv Msg}
    (hp : pendingReports l = some prs)
    (he : IsInternalConnEv nm t e)
    (hno_rep : ∀ r, e ≠ .queueReport nm t r) :
    pendingReports (l ++ [e]) = some prs := by
  rcases he with ⟨en, rfl, _, _⟩ | ⟨r, rfl⟩ | ⟨p, rfl⟩
  · exact pendingReports_snoc_host hp
  · exact False.elim (hno_rep r rfl)
  · unfold pendingReports at hp ⊢
    rw [pendingReportsFrom_append, hp]
    rfl

theorem pendingReports_snoc_queueReport {l : List (CallsEv Msg)}
    {prs : List (Nat × Report)} (nm t : Nat) (r : Report)
    (hp : pendingReports l = some prs) :
    pendingReports (l ++ [.queueReport nm t r]) = some (upsertReport prs nm r) := by
  unfold pendingReports at hp ⊢
  rw [pendingReportsFrom_append, hp]
  rfl

#print axioms reopenOkUntimed_snoc_cwndReduced_opened
#print axioms hostReads_snoc_conn_nonWireReact_of_trace
#print axioms hostReads_snoc_conn_cwndReduced_of_open
#print axioms kept_append_internal_burst
#print axioms pendingReports_snoc_queueReport

end TcpLayerTopDataHostBurst
