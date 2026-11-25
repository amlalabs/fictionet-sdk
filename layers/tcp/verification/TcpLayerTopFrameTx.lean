import TcpLayerTopFrameRx
import TcpLayerTopDataRfc

/-! # Event classes: a reset sent, and quiet call-log events (`TcpLayerTopFrameTx`)

`TxQuiet a p x`: the sent segment `x` is a bare `<RST>` (`QuietRst`: no SYN,
FIN, ACK, data or ECT mark) that holds every queued position, sent when no
RST close is awaited, and that answers a reset owed (so no abort is pending
after it: RFC 9293 §3.10.7.4, "form a reset segment ... and send it").

`txQuiet_kept`: appending `.sent x m` keeps every group in `txKept`. Not
kept, in general: the owed replies (the owed reset is sent), the endpoint
obligations, ECN, and the LISTEN facts.

`hostQuiet_kept`: call-log events whose host events are non-OPEN events of
the record (`NonOpenOf`) keep the record names and the record's awaited bound.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeSynRecvRstObs (QuietRst)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopFrame

/-- A bare `<RST>` sent that answers a reset owed. -/
structure TxQuiet (a : Agreed) (p : List Event) (x : Tx) : Prop where
  quiet : QuietRst x
  held : ∀ q, receiveState a p = some q → ∀ y ∈ q.queued, x.loc.held y = true ∨ q.fin = some y
  noAwait : awaitingRstClose p = false
  answers : pendingAbort a (p ++ [.sent x]) = false

/-- The groups a reset of `TxQuiet` keeps. -/
def txKept : List Obs :=
  [.live, .bytesSent, .phase, .calls, .syns, .stateFlags, .snd, .streams, .rcv, .sentAcks,
    .ts, .rxProc, .alive, .rto, .stall, .pfx, .pathRoom, .ackAllowance]

/-- A reset of `TxQuiet` keeps every group in `txKept`. -/
theorem txQuiet_kept {nm : Nat} {l l' : List (CallsEv Msg)} {inc : Inc Msg} {x : Tx}
    {m : SendMore} (hx : TxQuiet inc.agreed inc.proto x) :
    ∀ o ∈ txKept, o.Kept nm l inc l' [.entry (.sent x m)] := by
  have hq := hx.quiet
  have hp : (Inc.appendOwn inc [.entry (.sent x m)]).proto = inc.proto ++ [.sent x] := by
    show proj (entries (Inc.appendOwn inc [.entry (.sent x m)]).log) = _
    rw [appendOwn_log, TcpLayerTopDataRfc.entries_snoc_entry]
    exact TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent _ x m
  have hrs : receiveState inc.agreed (inc.proto ++ [.sent x]) = receiveState inc.agreed inc.proto :=
    TcpLayerTopHandshakeSynRecvRstObs.receiveState_snoc_quiet inc.agreed inc.proto x hx.held
  have hset := TcpLayerTopHandshakeSynRecvRstObsEnd.settings_observers_snoc_quiet
    (tr := entries inc.log) (x := x) (m := m) (hq := hq) (cfg := tcpEndpointConfig)
    (hnar := hx.noAwait)
  have hrr := TcpLayerTopHandshakeSynRecvRstObsEnd.retrans_rto_snoc_quiet (a := inc.agreed)
    (tr := entries inc.log) (x := x) (m := m) (hq := hq) (p := tcpEndpointConfig.rto)
  intro o ho
  cases o <;> simp [txKept] at ho <;>
    simp only [Obs.Kept, keptOf, hp, appendOwn_log, TcpLayerTopDataRfc.entries_snoc_entry]
  case live =>
    refine ⟨fun e => ?_, fun _ => TcpLayerTopHandshakeSynRecvRstTrace.awaitingRstClose_snoc_sent _ _,
      fun _ => hx.answers, fun e => by rw [hset.2.2.2.2.2.2.2.2.2.2.2]; exact e, fun e => ?_⟩
    · rw [TcpLayerTopTimersSendRfc.ended_snoc_sent, e, hx.noAwait]; rfl
    · rw [TcpLayerTopHandshakeSynRecvRstObsEnd.connectionLive_snoc_quiet (a := inc.agreed)
        (tr := entries inc.log) (x := x) (m := m) (hq := hq) (reopened := inc.start.isReopened)
        (hnar := hx.noAwait)]
      exact e
  case bytesSent =>
    exact fun t => TcpLayerTopHandshakeSynRecvRstObs.bytesSent_snoc_quiet (p := inc.proto) (x := x)
      (hq := hq) t
  case phase => exact TcpLayerTopHandshakeSynRecvRstObs.phase_snoc_quiet inc.agreed inc.proto x hq
  case calls =>
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, -⟩ := hset
    exact ⟨s10, TcpLayerTopHandshakeSynRecvRstObsEnd.listens_snoc_sent (x := x) (m := m) inc.log,
      s11, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩
  case syns =>
    exact ⟨TcpLayerTopHandshakeSynRecvRstObs.ourSyns_snoc_quiet inc.proto x hq,
      TcpLayerTopTimersSendRfc.peerSyns_snoc_sent _ _, TcpLayerTopTimersSendRfc.peerSyn_snoc_sent _ _,
      TcpLayerTopHandshakeSynRecvRstObs.passiveOpen_snoc_quiet inc.proto x hq,
      TcpLayerTopHandshakeSynRecvRstObs.crossingSyns_snoc_quiet inc.proto x hq,
      TcpLayerTopHandshakeSynRecvRstObs.crossingOptionsSettled_snoc_quiet inc.proto x hq,
      TcpLayerTopHandshakeSynRecvRstObs.established_snoc_quiet inc.agreed inc.proto x hq⟩
  case stateFlags =>
    exact TcpLayerTopHandshakeSynRecvRstObs.state_flags_snoc_quiet inc.agreed inc.proto x hq hrs
  case snd =>
    exact ⟨TcpLayerTopHandshakeSynRecvRstObs.sndState_snoc_quiet inc.agreed inc.proto x hq,
      TcpLayerTopHandshakeSynRecvRstObs.ourFinSeq_snoc_quiet inc.proto x hq,
      fun y => TcpLayerTopHandshakeSynRecvRstObs.sentBefore_snoc_quiet inc.agreed inc.proto x hq y,
      TcpLayerTopHandshakeSynRecvRstObs.ackedStreamOffset_snoc_quiet inc.agreed inc.proto x hq⟩
  case streams =>
    obtain ⟨a1, a2, a3, a4⟩ := TcpLayerTopHandshakeSynRecvRstObsEnd.stream_calls_snoc_quiet
      (a := inc.agreed) (tr := entries inc.log) (x := x) (m := m) (hq := hq)
    exact ⟨a1, a2, a3, a4,
      TcpLayerTopHandshakeSynRecvRstObsEnd.urgentEndOffset_snoc_sent (tr := entries inc.log)
        (x := x) (m := m)⟩
  case rcv =>
    exact ⟨hrs, TcpLayerTopHandshakeSynRecvRstObs.peerFinSeq_snoc_quiet inc.agreed inc.proto x hrs,
      TcpLayerTopHandshakeSynRecvRstObs.rcvUpOffset_snoc_quiet inc.agreed inc.proto x,
      TcpLayerTopHandshakeSynRecvRstObs.rcvdData_snoc_quiet inc.agreed inc.proto x,
      TcpLayerTopHandshakeSynRecvRstObs.peerOctets_snoc_quiet inc.agreed inc.proto x hrs,
      TcpLayerTopHandshakeSynRecvRstObs.acceptedBytes_snoc_quiet inc.agreed inc.proto x,
      TcpLayerTopHandshakeSynRecvRstObs.recvOctets_snoc_quiet inc.agreed inc.proto x hrs⟩
  case sentAcks =>
    refine ⟨hrs, fun n e _ hok => ?_⟩
    unfold SentAcksOk at hok ⊢
    rw [TcpLayerTopHandshakeSynRecvRstObs.sentAcks_snoc_quiet inc.agreed inc.proto x hq]
    exact hok
  case ts =>
    rw [TcpLayerTopHandshakeSynRecvRstObs.tsState_snoc_quiet inc.agreed inc.proto x hq]
    refine ⟨fun h => by rw [Option.isSome_map]; exact h, fun tc' htc' => ?_⟩
    obtain ⟨tc, htc, rfl⟩ := Option.map_eq_some_iff.mp htc'
    exact ⟨tc, htc, rfl, rfl, rfl, rfl⟩
  case rxProc =>
    rw [TcpLayerTopTimersSendRfc.rxs_snoc_sent]
    exact ⟨rfl, rfl⟩
  case alive =>
    obtain ⟨k1, k2⟩ :=
      TcpLayerTopHandshakeSynRecvRstObs.keepAlive_observers_snoc_quiet inc.agreed inc.proto x hq
    exact ⟨k1, k2, TcpLayerTopHandshakeSynRecvRstObs.probesAnswered_snoc_quiet _ _ _ hq⟩
  case rto =>
    obtain ⟨-, -, -, -, r5, r6⟩ := hrr
    exact ⟨r5, r6⟩
  case stall =>
    obtain ⟨r1, r2, -, r4, -, -⟩ := hrr
    refine ⟨?_, fun y hy => ⟨r1 y hy, r2 y hy, fun k hk => r4 y k hy hk⟩⟩
    rw [TcpLayerTopHandshakeSynRecvRstObsEnd.proj_snoc_sent]
    exact TcpLayerTopHandshakeSynRecvRstObs.sndState_snoc_quiet inc.agreed _ x hq
  case pfx => exact ⟨[.sent x m], rfl⟩
  case pathRoom =>
    intro hpr e he t n hpm
    rcases List.mem_append.mp he with he | he
    · exact hpr e he t n hpm
    · simp only [List.mem_singleton] at he
      subst he
      rcases hpm with h | h <;> cases h
  case ackAllowance =>
    exact TcpLayerTopHandshakeSynRecvRstObs.ackAllowance_snoc_quiet inc.agreed inc.proto x hq

/-- A host event of record `nm` that is not an OPEN. -/
def NonOpenOf (nm : Nat) (he : HostEv Msg) : Prop :=
  ∃ tg : Tagged Msg, he = .conn nm tg ∧ tg.ev.isOpen = false

theorem awaitsAt_append_nonOpen {nm n : Nat} {L L2 : List (HostEv Msg)}
    (h : ∀ h0 ∈ L2, NonOpenOf nm h0) : awaitsAt n (L ++ L2) = awaitsAt n L := by
  induction L2 generalizing L with
  | nil => simp
  | cons a L2 ih =>
    obtain ⟨tg, rfl, hno⟩ := h a List.mem_cons_self
    rw [show L ++ HostEv.conn nm tg :: L2 = (L ++ [HostEv.conn nm tg]) ++ L2 by simp,
      ih (fun h0 hh0 => h h0 (List.mem_cons_of_mem _ hh0))]
    exact TcpLayerTopDataRfc.awaitsAt_snoc_nonOpen n nm L tg hno

/-- Call-log events whose host events are non-OPEN events of record `nm`
keep the record names and `nm`'s awaited bound. -/
theorem hostQuiet_kept {nm : Nat} {l evs : List (CallsEv Msg)} {inc : Inc Msg}
    {sfx : List (Ev Msg)} (hq : ∀ h0 ∈ toHostLog evs, NonOpenOf nm h0) :
    ∀ o ∈ [Obs.names, Obs.awaits], o.Kept nm l inc (l ++ evs) sfx := by
  intro o ho
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
  rcases ho with rfl | rfl
  · simp only [Obs.Kept, keptOf]
    intro n hn
    rw [toHostLog_append, TcpLayerTopDataRfc.names_append]
    exact List.mem_append_left _ hn
  · simp only [Obs.Kept, keptOf]
    rw [toHostLog_append]
    exact awaitsAt_append_nonOpen hq

/-- A record's arrival of `RxQuiet` and the reset of `TxQuiet` that answers
it, logged by call-log events that are non-OPEN events of the record, keep
`rxKept`, the record names and the awaited bound. -/
theorem rxTx_kept {nm : Nat} {l evs : List (CallsEv Msg)} {inc : Inc Msg} {x : Rx}
    {mx : RecvMore} {tx : Tx} {mt : SendMore}
    (hrx : RxQuiet inc.agreed inc.proto x)
    (htx : TxQuiet inc.agreed (inc.proto ++ [.received x]) tx)
    (hq : ∀ h0 ∈ toHostLog evs, NonOpenOf nm h0) :
    ∀ o ∈ Obs.names :: Obs.awaits :: rxKept,
      o.Kept nm l inc (l ++ evs) [.entry (.received x mx), .entry (.sent tx mt)] := by
  have hp : (Inc.appendOwn inc [.entry (.received x mx)]).proto = inc.proto ++ [.received x] := by
    show proj (entries (Inc.appendOwn inc [.entry (.received x mx)]).log) = _
    rw [appendOwn_log, TcpLayerTopDataRfc.entries_snoc_entry]
    exact TcpLayerTopCloseArriveOpenFinRfc.proj_snoc_received _ x mx
  have htx' : TxQuiet (Inc.appendOwn inc [.entry (.received x mx)]).agreed
      (Inc.appendOwn inc [.entry (.received x mx)]).proto tx := by
    rw [appendOwn_agreed, hp]; exact htx
  intro o ho
  rcases List.mem_cons.mp ho with rfl | ho
  · exact hostQuiet_kept hq _ (by simp)
  rcases List.mem_cons.mp ho with rfl | ho
  · exact hostQuiet_kept hq _ (by simp)
  have h1 := rxQuiet_kept (nm := nm) (l := l) (l' := l) (m := mx) hrx o ho
  have h2 := txQuiet_kept (nm := nm) (l := l) (l' := l ++ evs) (m := mt) htx' o (by
    simp only [rxKept, List.mem_cons, List.mem_nil_iff, or_false] at ho
    simp only [txKept, List.mem_cons, List.mem_nil_iff, or_false]
    rcases ho with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp)
  exact Obs.Kept.trans o h1 h2

end TcpLayerTopFrame
