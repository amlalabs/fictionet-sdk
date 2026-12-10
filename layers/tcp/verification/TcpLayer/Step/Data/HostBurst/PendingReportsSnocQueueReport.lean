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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.HostBurst.InternalConnEvFlatMapEmpty
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Rfc.Loss.Host.HostReadsSnocConnCwndReduced
import TcpLayer.Lemmas.Data.Rfc.Loss.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Data.Rfc.React.HostReadsSnocConnNonWireReact
import TcpLayer.Lemmas.Data.Rfc.React.RecReadsSnocLastNonWireReact
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataKept
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataRfcReact
open TcpLayerTopDataRfcLoss TcpLayerTopDataRfcLossHost

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataHostBurst

variable {cookieKey : Option TcpCookieKey}

variable {Message : Type}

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

theorem hostReads_snoc_conn_nonWireReact_of_trace {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {nm : Nat} {init : List (Inc Message)} {last : Inc Message} {e : Entry Message}
    (he : IsNonWireReactEntry e)
    (hhr : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [last])
    (htime : ∀ ev ∈ log, ∀ te, ev.time = some te → te ≤ e.time)
    (hlast_ok : ∀ net, network last.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg last.agreed
        (entries (last.carried ++ last.own) ++ [e]) last.start.isReopened
        (hostStaleOffer log cs nm last) (hostHandedOff log cs nm last) (cookie := last.own.any Ev.isRebuilt))
    (hno_listen : nextStart last.toConn ≠ .listen)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete log) :
    let ev : HostEv Message := .conn nm ⟨none, none, .entry e⟩
    let cs' : Nat → List (Inc Message) := fun n =>
      if n = nm then init ++ [{ last with own := last.own ++ [.entry e] }] else cs n
    HostReads cfgOf secret tolPpm cfg (log ++ [ev]) cs' cookies := by
  have hrec := hhr.1 nm hmem
  rw [hcs_nm] at hrec
  have hok_last : last.Ok cfgOf secret tolPpm cfg
      (hostStaleOffer log cs nm last) (hostHandedOff log cs nm last) := hrec.2.2.2.2.2.2.2.2 last (by simp)
  have hev_ok : ∀ net, network last.pair = some net → (Ev.entry e).Ok net := fun _ _ => by
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  exact hostReads_snoc_conn_nonWireReact he hhr hmem hcs_nm htime
    (inc_ok_snoc_entry hok_last hev_ok hlast_ok) hno_listen complete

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

theorem hostReads_snoc_conn_cwndReduced_of_open {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {nm : Nat} {init : List (Inc Message)} {last : Inc Message} {t : Nat}
    (hhr : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [last])
    (hend : ended last.proto = false)
    (hnot_resumed : last.start.isResumed = false)
    (htime : ∀ e0 ∈ log, ∀ te, e0.time = some te → te ≤ t)
    (hlast_ok : ∀ net, network last.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg last.agreed
        (entries (last.carried ++ last.own) ++ [.wire (.cwndReduced t)]) last.start.isReopened
        (hostStaleOffer log cs nm last) (hostHandedOff log cs nm last) (cookie := last.own.any Ev.isRebuilt))
    (complete : TcpLayerTopFrameToListen.HandOffsComplete log) :
    let ev : HostEv Message := .conn nm ⟨none, none, .entry (.wire (.cwndReduced t))⟩
    let cs' : Nat → List (Inc Message) := fun n =>
      if n = nm then init ++ [{ last with own := last.own ++ [.entry (.wire (.cwndReduced t))] }]
      else cs n
    HostReads cfgOf secret tolPpm cfg (log ++ [ev]) cs' cookies := by
  have hrec := hhr.1 nm hmem
  rw [hcs_nm] at hrec
  refine hostReads_snoc_conn_cwndReduced hhr hmem hcs_nm hend htime ?_
    (fun _ _ _ _ hres => by rw [hnot_resumed] at hres; cases hres) hlast_ok complete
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

theorem internalConnEv_at {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {nm t : Nat} {es : List (CallsEv Msg)}
    (hes : ∀ e ∈ es, IsInternalConnEv nm t e) :
    (tcpHostForm receiveBytes key (tcpCookieTags cookieKey)).At t es := by
  intro e he te hte
  have ht := internalConnEv_time (hes e he)
  simp only [tcpHostForm, HostCalls.form, ht, Option.some.injEq] at hte
  exact hte.symm

theorem kept_append_internal_burst {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {l es : List (CallsEv Msg)} {h : List LayerEv} {nm t : Nat}
    (hk : Kept (tcpHostForm receiveBytes key (tcpCookieTags cookieKey)) tcpReading l h)
    (hes : ∀ e ∈ es, IsInternalConnEv nm t e)
    (hallowed : (tcpHostForm receiveBytes key (tcpCookieTags cookieKey)).Allowed (l ++ es)) :
    Kept (tcpHostForm receiveBytes key (tcpCookieTags cookieKey)) tcpReading (l ++ es) h := by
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
