import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Tick.CongestionNowSnocTimerOrAdvice
import TcpLayer.Lemmas.Data.Rfc.Tick.EndpointTraceUntimedSnocTimerOrAdvice
import TcpLayer.Lemmas.Data.Rfc.Tick.RecReadsSnocLastTimerOrAdvice
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Frame.ToListen
import TcpLayer.Lemmas.Timers.Tick.Reads.QuietTags
import TcpLayer.Lemmas.Cookie.NoRebuilt

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerUser (prefixes_snoc forall_snoc)
open TcpLayerTopDataRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRfcTick

variable {Message : Type}

theorem endpointTraceUntimed_snoc_timerExpired {cookie : Bool}{Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {t : Nat}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened (cookie := cookie))
    (hnp : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (htime : ∀ x ∈ tr, x.time ≤ t)
    (hEce_new :
      ∀ i x m, i < tr.length → tr[i]? = some (.received x m) → x.d.action = .process →
        x.seg.header.flags.ece = true → ecnMayMark (proj (tr.take i)) = true →
        ∀ c, congestionNow (tr.take i) = some c → c.cwnd ≤ c.smss →
        (∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
          e'.ecnHoldExpiry? = none) →
        (x.t : Rat) + rtoAtReaction cfg.rto a tr i ≤ (t : Rat)) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.timerExpired t]) reopened (cookie := cookie) :=
  endpointTraceUntimed_snoc_timerOrAdvice (Or.inl ⟨t, rfl⟩) htr hnp htime (fun t0 ht0 => by
    simp only [Entry.ecnHoldExpiry?, Option.some.injEq] at ht0
    subst t0
    intro i x m lt received processed ece mayMark _ c recorded oneSmss noExpiry
    exact hEce_new i x m lt received processed ece mayMark c recorded oneSmss noExpiry)

theorem endpointTraceUntimed_snoc_negativeAdvice {cookie : Bool}{Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {t : Nat}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened (cookie := cookie))
    (hnp : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (htime : ∀ x ∈ tr, x.time ≤ t) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.negativeAdvice t]) reopened (cookie := cookie) :=
  endpointTraceUntimed_snoc_timerOrAdvice (Or.inr (Or.inl ⟨t, rfl⟩)) htr hnp htime
    (fun _ h => by simp [Entry.ecnHoldExpiry?] at h)

theorem hostReads_snoc_conn_timerOrAdvice {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {nm : Nat} {init : List (Inc Message)} {last : Inc Message}
    {e : Entry Message} (he : IsTimerOrAdvice e)
    (hhr : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [last])
    (htime : ∀ e0 ∈ log, ∀ te, e0.time = some te → te ≤ e.time)
    (hnext : ended last.proto = true → nextStart last.toConn = .fresh)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete log)
    (hlast_ok : ∀ net, network last.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg last.agreed
        (entries (last.carried ++ last.own) ++ [e]) last.start.isReopened
        (hostStaleOffer log cs nm last) (hostHandedOff log cs nm last) (cookie := last.own.any Ev.isRebuilt)) :
    let tagPair : Option (Lookup.Pair Address) :=
      if (Ev.entry e).addressed then some last.pair else none
    let ev : HostEv Message := .conn nm ⟨tagPair, none, .entry e⟩
    let cs' : Nat → List (Inc Message) := fun n =>
      if n = nm then init ++ [{ last with own := last.own ++ [.entry e] }]
      else cs n
    HostReads cfgOf secret tolPpm cfg (log ++ [ev]) cs' cookies := by
  intro tagPair ev cs'
  let tag : Tagged Message := ⟨tagPair, none, .entry e⟩
  have member : last ∈ cs nm := by rw [hcs_nm]; simp
  obtain ⟨net, hn, events, _⟩ := (hhr.1 nm hmem).incOk last member
  have ok : (TcpLayerTopTimersTickReads.extendMany last [Ev.entry e]).Ok cfgOf secret tolPpm cfg
      (hostStaleOffer log cs nm last) (hostHandedOff log cs nm last) := by
    refine ⟨net, hn, ?_, ?_⟩
    · intro x hx
      simp only [TcpLayerTopTimersTickReads.extendMany, List.mem_append, List.mem_singleton] at hx
      rcases hx with old | rfl
      · exact events x old
      · rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial
    · change EndpointTraceUntimed cfgOf secret net tolPpm cfg last.agreed
        (entries (last.carried ++ (last.own ++ [.entry e]))) last.start.isReopened
        (hostStaleOffer log cs nm last) (hostHandedOff log cs nm last)
        ((last.own ++ [Ev.entry e]).any Ev.isRebuilt)
      rw [← List.append_assoc, entries_snoc_entry]
      exact (hlast_ok net hn).cookie_eq (TcpLayerCookie.any_isRebuilt_snoc_entry _ _).symm
  have proto : (TcpLayerTopTimersTickReads.extendMany last [Ev.entry e]).proto = last.proto := by
    show proj (entries (last.carried ++ (last.own ++ [.entry e]))) = _
    rw [← List.append_assoc, entries_snoc_entry]
    exact proj_snoc_none _ _ (isTimerOrAdvice_event?_none he)
  have result := TcpLayerTopTimersTickReads.hostReads_append_quiet_tags hhr hmem hcs_nm
    (t := e.time) [tag] [e] rfl htime
    (by intro d hd; obtain rfl := List.mem_singleton.mp hd; rfl)
    (by intro d hd; obtain rfl := List.mem_singleton.mp hd
        rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial)
    (by intro u h; have := List.mem_singleton.mp h
        rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases this)
    (by intro x hx; obtain rfl := List.mem_singleton.mp hx
        rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          simp [tag, tagPair, TagOk, Fits, Ev.addressed, Ev.ends, OpensOk, Ev.openCall])
    (by intro x hx records prior; obtain rfl := List.mem_singleton.mp hx
        rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial)
    (by intro ended'
        change ended (TcpLayerTopTimersTickReads.extendMany last [Ev.entry e]).proto = true at ended'
        rw [proto] at ended'
        have same : (TcpLayerTopTimersTickReads.extendMany last ([e].map Ev.entry)).toConn.proto =
            last.toConn.proto := proto
        simpa only [nextStart, same] using hnext ended')
    complete
    (by intro u h; have := List.mem_singleton.mp h
        rcases he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases this)
    ok
  exact result

theorem hostReads_snoc_conn_timerExpired {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {nm : Nat} {init : List (Inc Message)} {last : Inc Message} {t : Nat}
    (hhr : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [last])
    (htime : ∀ e0 ∈ log, ∀ te, e0.time = some te → te ≤ t)
    (hnext : ended last.proto = true → nextStart last.toConn = .fresh)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete log)
    (hlast_ok : ∀ net, network last.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg last.agreed
        (entries (last.carried ++ last.own) ++ [.timerExpired t]) last.start.isReopened
        (hostStaleOffer log cs nm last) (hostHandedOff log cs nm last) (cookie := last.own.any Ev.isRebuilt)) :
    let ev : HostEv Message := .conn nm ⟨none, none, .entry (.timerExpired t)⟩
    let cs' : Nat → List (Inc Message) := fun n =>
      if n = nm then init ++ [{ last with own := last.own ++ [.entry (.timerExpired t)] }]
      else cs n
    HostReads cfgOf secret tolPpm cfg (log ++ [ev]) cs' cookies :=
  hostReads_snoc_conn_timerOrAdvice (Or.inl ⟨t, rfl⟩) hhr hmem hcs_nm htime hnext complete hlast_ok

theorem hostReads_snoc_conn_negativeAdvice {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {nm : Nat} {init : List (Inc Message)} {last : Inc Message} {t : Nat}
    (hhr : HostReads cfgOf secret tolPpm cfg log cs cookies)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [last])
    (htime : ∀ e0 ∈ log, ∀ te, e0.time = some te → te ≤ t)
    (hnext : ended last.proto = true → nextStart last.toConn = .fresh)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete log)
    (hlast_ok : ∀ net, network last.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg last.agreed
        (entries (last.carried ++ last.own) ++ [.negativeAdvice t]) last.start.isReopened
        (hostStaleOffer log cs nm last) (hostHandedOff log cs nm last) (cookie := last.own.any Ev.isRebuilt)) :
    let ev : HostEv Message := .conn nm ⟨some last.pair, none, .entry (.negativeAdvice t)⟩
    let cs' : Nat → List (Inc Message) := fun n =>
      if n = nm then init ++ [{ last with own := last.own ++ [.entry (.negativeAdvice t)] }]
      else cs n
    HostReads cfgOf secret tolPpm cfg (log ++ [ev]) cs' cookies :=
  hostReads_snoc_conn_timerOrAdvice (Or.inr (Or.inl ⟨t, rfl⟩)) hhr hmem hcs_nm htime hnext complete hlast_ok

#print axioms endpointTraceUntimed_snoc_timerExpired
#print axioms endpointTraceUntimed_snoc_negativeAdvice
#print axioms hostReads_snoc_conn_timerExpired
#print axioms hostReads_snoc_conn_negativeAdvice
end TcpLayerTopDataRfcTick
