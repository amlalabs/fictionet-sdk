import TcpLayer.Lemmas.Frame.Events
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Frame.WindowProbesNonTxRx
import TcpLayer.Lemmas.Log.KeepAliveNoSegment
import TcpLayer.Lemmas.Data.Rfc.Tick.RecReadsSnocLastTimerOrAdvice
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log.SameR1StallAppendStallQuiet
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Row.Recovery.CongQuiet
import TcpLayer.Lemmas.Row.Recovery.R1.Log
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Stream.Closed.IdleExpiry
import TcpLayer.Lemmas.Log.ReleasedIn
import TcpLayer.Lemmas.Log.ReleasedKept
import TcpLayer.Lemmas.Cookie.NoRebuilt

/-! # The log observers across a negative-advice entry

A negative-advice entry (`.negativeAdvice t`, RFC 9293 section 3.8.3 (b)) is no protocol event,
no call, no send and no setting. `advice_log_kept` keeps every group of `adviceKept` across it:
all groups but the ECN field and the LISTEN log, which the step proves
(`TcpLayerTopAdviceEntry.rmi_snoc_advice`). The call-log event is `.negativeAdvice nm pair t`,
the record's host event `.conn nm ⟨some pair, none, .entry (.negativeAdvice t)⟩`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame (Obs)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopAdviceEntry

/-- The advice entry is a timer-or-advice record. -/
theorem isTimerOrAdvice (t : Nat) :
    TcpLayerTopDataRfcTick.IsTimerOrAdvice (.negativeAdvice t : Entry Msg) :=
  Or.inr (Or.inl ⟨t, rfl⟩)

/-- The advice entry is quiet. -/
theorem quiet (t : Nat) : TcpLayerTopRowRecovery.Quiet (.negativeAdvice t : Entry Msg) :=
  by
    unfold TcpLayerTopRowRecovery.Quiet
    refine ⟨Or.inl rfl, ?_, ?_, ?_⟩ <;> intros <;> simp

/-- The advice entry keeps the stall. -/
theorem stallQuiet (t : Nat) :
    TcpLayerTopTimersTickRtoRmiLog.StallQuiet (.negativeAdvice t : Entry Msg) :=
  by
    unfold TcpLayerTopTimersTickRtoRmiLog.StallQuiet TcpLayerTopTimersUserTimeout.IsNonWireTxRx
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> intros <;> simp

/-- The advice entry projects to no protocol event. -/
theorem proj_snoc (tr : List (Entry Msg)) (t : Nat) :
    proj (tr ++ [.negativeAdvice t]) = proj tr :=
  TcpLayerTopDataRfcTick.proj_snoc_timerOrAdvice tr _ (isTimerOrAdvice t)

/-- The advice entry leaves the RTO state as it was. -/
theorem rtoAfter_snoc (p : RtoProfile) (a : Agreed) (tr : List (Entry Msg)) (t : Nat) :
    rtoAfter p a (tr ++ [.negativeAdvice t]) = rtoAfter p a tr := by
  unfold rtoAfter
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold rtoStep; dsimp only
  rw [proj_snoc]
  simp

/-- The host log of the call-log advice event. -/
theorem toHostLog_advice (l : List (CallsEv Msg)) (nm : Nat)
    (pair : Lookup.Pair AddressesRoutes.Address) (t : Nat) :
    toHostLog (l ++ [.negativeAdvice nm pair t]) =
      toHostLog l ++ [.conn nm ⟨some pair, none, .entry (.negativeAdvice t)⟩] := by
  rw [toHostLog_append]
  rfl

/-- An index of `tr ++ [e]` holding an entry other than `e` is an index of `tr`. -/
theorem lt_of_snoc_ne {α : Type} {tr : List α} {e x : α} {i : Nat}
    (hi : (tr ++ [e])[i]? = some x) (hne : x ≠ e) : i < tr.length := by
  by_contra hge
  rw [List.getElem?_append_right (Nat.not_lt.mp hge)] at hi
  have hm := List.mem_of_getElem? hi
  rw [List.mem_singleton] at hm
  exact hne hm

/-- A negative-advice entry opens no closure: every trigger of `StreamClosed` is an arrival,
a congestion record, a path-MTU reduction or an expiry. -/
theorem streamClosed_snoc_advice {net? : Option Network} {a : Agreed} {tr : List (Entry Msg)}
    {t : Nat} (h : StreamClosed deviceMtu net? a tr) : StreamClosed deviceMtu net? a (tr ++ [.negativeAdvice t]) := by
  have hlen : (tr ++ [Entry.negativeAdvice t]).length = tr.length + 1 := by simp
  have keep {k : Nat} {e : Entry Msg} (hk : tr[k]? = some e) :
      k < (tr ++ [Entry.negativeAdvice t]).length ∧ (tr ++ [Entry.negativeAdvice t])[k]? = some e := by
    have hkl := (List.getElem?_eq_some_iff.mp hk).1
    exact ⟨by rw [hlen]; omega, by rw [List.getElem?_append_left hkl]; exact hk⟩
  have hproj : proj (tr ++ [Entry.negativeAdvice t]) = proj tr := proj_snoc tr t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i r m' hi hacks hrec hlep pc hpc
    have hlt := lt_of_snoc_ne hi (by intro h0; cases h0)
    rw [List.getElem?_append_left hlt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hacks hrec hlep hpc
    obtain ⟨k, t', c, hik, hkl, hk, hle⟩ := h.ack i r m' hi hacks hrec hlep pc hpc
    exact ⟨k, t', c, hik, (keep hk).1, (keep hk).2, hle⟩
  · intro i t0 n hi pc hpc net rb key hnet hcap
    have hlt := lt_of_snoc_ne hi (by intro h0; cases h0)
    rw [List.getElem?_append_left hlt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hpc
    rw [List.take_append_of_le_length (by omega : i + 1 ≤ tr.length)] at hcap
    obtain ⟨k, t', c, hik, hkl, hk⟩ := h.pmtu i t0 n hi pc hpc net rb key hnet hcap
    exact ⟨k, t', c, hik, (keep hk).1, (keep hk).2⟩
  · intro i r m' pc hi hact hece hest htw0 hmay hpc hred
    have hlt := lt_of_snoc_ne hi (by intro h0; cases h0)
    rw [List.getElem?_append_left hlt] at hi
    rw [hproj] at htw0
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hest hmay hpc hred ⊢
    obtain ⟨k, t', c, hik, hkl, hk, h1, h2⟩ := h.ecn i r m' pc hi hact hece hest htw0 hmay hpc hred
    exact ⟨k, t', c, hik, (keep hk).1, (keep hk).2, h1, h2⟩
  · intro i t0 c pc hi hpc hlt' hdef hect
    have hlt := lt_of_snoc_ne hi (by intro h0; cases h0)
    rw [List.getElem?_append_left hlt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hpc hdef hect
    obtain ⟨k, t', hik, hkl, hk⟩ := h.cwndCong i t0 c pc hi hpc hlt' hdef hect
    exact ⟨k, t', hik, (keep hk).1, (keep hk).2⟩
  · intro i r m' pc hi hact hece hest htw0 hmay hect hpc hcw hred
    have hlt := lt_of_snoc_ne hi (by intro h0; cases h0)
    rw [List.getElem?_append_left hlt] at hi
    rw [hproj] at htw0
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hest hmay hect hpc hred
    obtain ⟨k, t', hik, hkl, hk⟩ := h.cwndEce i r m' pc hi hact hece hest htw0 hmay hect hpc hcw hred
    exact ⟨k, t', hik, (keep hk).1, (keep hk).2⟩
  · intro i t0 hi hest hcs heo
    have hlt := lt_of_snoc_ne hi (by intro h0; cases h0)
    rw [List.getElem?_append_left hlt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hest hcs heo ⊢
    obtain ⟨k, t', c, hik, hkl, hk, h1, h2⟩ := h.tim i t0 hi hest hcs heo
    exact ⟨k, t', c, hik, (keep hk).1, (keep hk).2, h1, h2⟩
  · intro i t0 hi hest hect heo
    have hlt := lt_of_snoc_ne hi (by intro h0; cases h0)
    rw [List.getElem?_append_left hlt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hest hect heo
    obtain ⟨k, t', hik, hkl, hk⟩ := h.cwndTim i t0 hi hest hect heo
    exact ⟨k, t', hik, (keep hk).1, (keep hk).2⟩

/-- The log observers a negative-advice entry keeps. Not kept: the ECN field and the LISTEN log;
the step proves the fields reading them. -/
def adviceKept : List Obs :=
  [.names, .awaits, .live, .owed, .obl, .bytesSent, .phase, .calls, .released, .syns, .stateFlags, .snd,
   .streams, .rcv, .sentAcks, .ts, .rxProc, .alive, .rto, .stall, .pfx, .pathRoom, .ackAllowance,
   .settingsRead, .ackSince, .windowProbes, .newest, .invalidAckAt, .karnF, .listenCarried,
   .closures, .congF, .cubicCa]

theorem advice_log_kept (nm : Nat) (l : List (CallsEv Msg)) (inc : Inc Msg) (t : Nat)
    (pair : Lookup.Pair AddressesRoutes.Address)
    (started : phase inc.agreed inc.proto ≠ .start)
    (obligations : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ [.negativeAdvice t]) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt)) :
    ∀ o ∈ adviceKept, o.Kept deviceMtu nm l inc (l ++ [.negativeAdvice nm pair t])
      [Ev.entry (.negativeAdvice t)] := by
  have htr : entries (TcpLayerTopFrame.Inc.appendOwn inc [Ev.entry (.negativeAdvice t)]).log =
      entries inc.log ++ [.negativeAdvice t] := by
    rw [TcpLayerTopFrame.appendOwn_entries]; rfl
  have hproj : proj (entries inc.log ++ [.negativeAdvice t]) = proj (entries inc.log) :=
    proj_snoc (entries inc.log) t
  have hproto : (TcpLayerTopFrame.Inc.appendOwn inc [Ev.entry (.negativeAdvice t)]).proto =
      inc.proto := by
    show proj (entries (TcpLayerTopFrame.Inc.appendOwn inc [Ev.entry (.negativeAdvice t)]).log) =
      inc.proto
    rw [htr, hproj]; rfl
  have hlc_call : ∀ {α : Type} (f : UserCall → Option α),
      lastCall (entries inc.log ++ [.negativeAdvice t]) f = lastCall (entries inc.log) f :=
    fun f => by unfold lastCall; rw [List.reverse_append]; rfl
  have hsendS : sendStream (entries inc.log ++ [.negativeAdvice t]) =
      sendStream (entries inc.log) := by
    unfold sendStream; rw [List.filterMap_append]; simp
  intro o ho
  cases o
  case ackSince =>
    exact TcpLayerTopFrame.Obs.ackSince_kept (fun e he => by
      rw [show entries [Ev.entry (Entry.negativeAdvice t : Entry Msg)] = [.negativeAdvice t] from rfl,
        List.mem_singleton] at he
      subst he; simp [AckSend])
  case karnF => exact TcpLayerTopFrame.karn_kept_snoc (fun _ _ h => by cases h)
  case congF =>
    exact TcpLayerTopRowRecovery.cong_kept_snoc (quiet t) rfl (fun _ _ => nofun) (fun _ _ => nofun)
  all_goals first
    | exact False.elim ((by decide : _ ∉ adviceKept) ho)
    | simp only [TcpLayerTopFrame.Obs.Kept, TcpLayerTopFrame.keptOf, htr, hproto]
  case newest => exact fun _ h => h
  case cubicCa =>
    rw [cubicCaBounds_snoc_quiet _ _ (.negativeAdvice t) (fun _ _ eq => by cases eq)
      (fun _ _ eq => by cases eq) (fun _ eq => by cases eq)]
  case names =>
    rw [toHostLog_advice, TcpLayerTopRecoverable.names_append]
    exact fun _ member => List.mem_append_left _ member
  case awaits =>
    rw [toHostLog_advice]
    exact TcpLayerTopRecoverable.awaitsAt_snoc nm nm
      ⟨some pair, none, .entry (.negativeAdvice t)⟩ (toHostLog l) rfl
  case live =>
    refine ⟨id, id, id, ?_, ?_⟩
    · intro h
      simpa [List.any_append, Entry.abortCall] using h
    · rw [TcpLayerTopDataRfcTick.connectionLive_snoc_timerOrAdvice _ _ _ _ (isTimerOrAdvice t)]
      exact id
  case obl => exact fun _ => (by exact_flag obligations)
  case bytesSent => exact fun _ => trivial
  case calls =>
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ :=
      TcpLayerTopDataRfcTick.settings_snoc_timerOrAdvice tcpEndpointConfig (entries inc.log) _
        (isTimerOrAdvice t)
    refine ⟨n10, ?_, ?_, n1, n2, n3, n4, n5, n6, n7, n8, n9⟩
    · unfold listens
      rw [htr, hlc_call]
    · rw [List.any_append]; simp [Entry.closeCall]
  case released => released_kept
  case syns => simp
  case stateFlags => simp
  case snd => simp
  case streams =>
    refine ⟨hsendS, ?_, ?_, ?_, ?_⟩
    · exact TcpLayerTopDataRfcTick.written_snoc_timerOrAdvice _ _ (isTimerOrAdvice t)
    · exact TcpLayerTopDataRfcTick.sentNew_snoc_timerOrAdvice _ _ _ (isTimerOrAdvice t)
    · exact TcpLayerTopDataRfcTick.receivedStream_snoc_timerOrAdvice _ _ (isTimerOrAdvice t)
    · unfold urgentEndOffset
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  case rcv => simp
  case sentAcks => exact ⟨trivial, fun _ _ _ h => h, fun _ h => h⟩
  case ts => exact ⟨id, fun state hstate => ⟨state, hstate, rfl, rfl, rfl, rfl⟩⟩
  case rxProc => simp
  case alive =>
    have none : TcpLayerTopLogKeepAlive.NoSegment (Entry.negativeAdvice t : Entry Msg) :=
      ⟨fun _ _ => nofun, fun _ _ => nofun⟩
    simp [TcpLayerTopLogKeepAlive.keepAlivesUnanswered_snoc_noSegment _ _ _ none,
      TcpLayerTopLogKeepAlive.lastKeepAliveTime_snoc_noSegment _ _ _ none]
  case windowProbes =>
    intro _ _ _ _ _ _ _ _ row old
    dsimp only [TcpLayerTopFrame.Fld.holds] at old ⊢
    simp only [TcpLayerTopFrame.appendOwn_agreed, htr]
    exact TcpLayerTopFrame.windowProbes_snoc_nonTxRx ⟨fun _ _ => nofun, fun _ _ => nofun, fun _ => nofun, fun _ => nofun⟩
      trivial (by simp only [reportsOn, hlc_call]) old
  case rto =>
    refine ⟨?_, ?_, fun y => ?_⟩
    · exact rtoAfter_snoc _ _ _ t
    · exact TcpLayerRtoWhole.wholeRto_same (rtoAfter_snoc _ _ _ t) (by simp [Entry.isRtt])
    · conv_lhs => unfold lastSend
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
  case stall =>
    refine ⟨by rw [hproj], fun y outstandingY => ?_⟩
    have quietAll : ∀ e ∈ [Entry.negativeAdvice t], TcpLayerTopTimersTickRtoRmiLog.StallQuiet e :=
      fun e he => by rw [List.mem_singleton] at he; subst he; exact stallQuiet t
    obtain ⟨_, stall, _, _⟩ :=
      TcpLayerTopTimersTickRtoRmiLog.stall_append tcpEndpointConfig inc.agreed y t
        [Entry.negativeAdvice t] (entries inc.log) quietAll outstandingY
    exact ⟨stall, TcpLayerTopTimersTickRtoRmiLog.rtoProbeSince_append_quiet inc.agreed y
        [Entry.negativeAdvice t] (entries inc.log) quietAll outstandingY, fun k same =>
      TcpLayerTopRowRecovery.sameR1Stall_append_calm
        (TcpLayerTopRowRecovery.Calm.of_quiet (fun e he => by
          rw [List.mem_singleton] at he; subst he; exact quiet t)) same⟩
  case pfx => exact ⟨_, rfl⟩
  case pathRoom => exact fun old e hmem t0 n0 hkind => old e hmem t0 n0 hkind
  case settingsRead =>
    apply settingsReads_append_noSettings inc.agreed inc.agreed
      inc.start.isReopened inc.start.isReopened (entries inc.log) [.negativeAdvice t]
    simp [Entry.setting]
  case invalidAckAt => exact fun _ _ => trivial
  case closures => exact fun closed => streamClosed_snoc_advice closed
  case listenCarried =>
    rw [TcpLayerTopFrame.appendOwn_log]
    exact TcpLayerTopTimersTickShared.listenCarried_snoc_nonUser_nonStart inc.agreed inc.log
      (.negativeAdvice t) started (fun _ _ h => by cases h) (fun _ h => by simp [Entry.event?] at h)

#print axioms streamClosed_snoc_advice
#print axioms advice_log_kept

end TcpLayerTopAdviceEntry
