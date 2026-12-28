import TcpLayer.Lemmas.Frame.CongestionHistory
import TcpLayer.Lemmas.Frame.Proto
import TcpLayer.Lemmas.Frame.Events
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Advice.LogKept
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Timers.AuxRfc.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Timers.IdleRestart.RestartAfterIdleFullFrame
import TcpLayer.Lemmas.Timers.Tick.Close.Log
import TcpLayer.Lemmas.Timers.Tick.LogParts
import TcpLayer.Lemmas.Timers.Tick.Probe.ExpiredReads

/-! # The log observers across a timeout of the probes' timer

`probeEntries` holds no protocol event, no call, no segment and no congestion record, so every
group of log observers stays but the open obligations and the closed window's own observers,
which `probe_expired_ok` and `WindowProbeSync.timed_out` give. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame (Obs Inc.appendOwn appendOwn_entries appendOwn_log)
open TcpLayerTopTimersTickCloseLog (closeEv toHostLog_closeEvs)
open TcpLayerTopTimersTickReads (tickTag)
open TcpLayerTopTimersTickLogParts (awaitsAt_append_conns names_subset_append)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersTickProbe

/-- An entry a timeout of the probes' timer logs. -/
def ProbeEntry (e : Entry Msg) : Prop :=
  ∃ t, e = .probeExpired t ∨ e = .negativeAdvice t ∨ e = .report t .excessiveRetransmission

theorem probeEntry_of_mem {t : Nat} {advice report : Bool} {e : Entry Msg}
    (member : e ∈ probeEntries t advice report) : ProbeEntry e := by
  refine ⟨t, ?_⟩
  cases advice <;> cases report <;> simp [expiryEntries] at member <;> tauto

/-- An entry that keeps the RTO keeps it at every reaction before it. -/
theorem rtoAtReaction_snoc_same (p : RtoProfile) (a : Agreed) (tr : List (Entry Msg))
    (e : Entry Msg) (same : rtoAfter p a (tr ++ [e]) = rtoAfter p a tr) {j : Nat}
    (before : j < tr.length) : rtoAtReaction p a (tr ++ [e]) j = rtoAtReaction p a tr j := by
  cases reaction : e.isReaction with
  | false =>
    exact TcpLayerTopHandshakeTickTrace.rtoAtReaction_append_nonReaction p a tr e [] reaction before
  | true =>
    rcases TcpLayerTopTimersIdleRestart.reactionEnd_snoc_reaction_cases tr e reaction before with
      ⟨ended, _⟩ | ⟨atEnd, later⟩
    · exact TcpLayerTopTimersAuxRfc.rtoAtReaction_snoc_of_lt p a tr e ended
    · unfold rtoAtReaction
      rw [later, atEnd, show tr.length + 1 = (tr ++ [e]).length by simp, List.take_length,
        List.take_length, same]

/-- The groups of log observers an entry of the probes' timer keeps. -/
def probeKept : List Obs :=
  [.names, .awaits, .live, .owed, .bytesSent, .phase, .calls, .released, .syns, .stateFlags, .snd,
   .streams, .rcv, .sentAcks, .ts, .rxProc, .alive, .rto, .stall, .pfx, .congF, .cubicCa, .ecnF,
   .karnF, .pathRoom, .ackAllowance, .settingsRead, .ackSince, .newest, .invalidAckAt,
   .listenCarried, .closures]

theorem probeEntry_kept (nm : Nat) (l : List (CallsEv Msg)) (inc : Inc Msg) {e : Entry Msg}
    (pair : Lookup.Pair AddressesRoutes.Address) (entry : ProbeEntry e)
    (started : phase inc.agreed inc.proto ≠ .start) :
    ∀ o ∈ probeKept, o.Kept deviceMtu nm l inc (l ++ [closeEv nm pair e]) [Ev.entry e] := by
  have noEvent : e.event? = none := by obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> rfl
  have projNil : proj (entries [Ev.entry e]) = [] := by
    change proj [e] = []
    simp [proj, noEvent]
  have htr : entries (Inc.appendOwn inc [Ev.entry e]).log = entries inc.log ++ [e] := by
    rw [appendOwn_entries]; rfl
  have hproj : proj (entries inc.log ++ [e]) = proj (entries inc.log) :=
    TcpLayerTopRowRecovery.proj_snoc_none _ _ noEvent
  have hproto : (Inc.appendOwn inc [Ev.entry e]).proto = inc.proto := by
    show proj (entries (Inc.appendOwn inc [Ev.entry e]).log) = inc.proto
    rw [htr, hproj]; rfl
  have host : toHostLog [closeEv nm pair e] = [tickTag pair e].map (HostEv.conn nm) :=
    toHostLog_closeEvs nm pair [e]
  have quiet : TcpLayerTopRowRecovery.Quiet e := by
    obtain ⟨t, rfl | rfl | rfl⟩ := entry <;>
      exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  have stallQuiet : TcpLayerTopTimersTickRtoRmiLog.StallQuiet e := by
    obtain ⟨t, rfl | rfl | rfl⟩ := entry <;>
      exact ⟨⟨fun _ _ => nofun, fun _ _ => nofun, fun _ => nofun, fun _ => nofun⟩,
        fun _ _ => nofun, fun _ _ => nofun, fun _ _ _ => nofun⟩
  have sameLoss : lossEpisode inc.agreed (entries inc.log ++ [e]) =
      lossEpisode inc.agreed (entries inc.log) := by
    unfold lossEpisode
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
    obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> rfl
  have sameReduction : lastReductionOffset inc.agreed (entries inc.log ++ [e]) =
      lastReductionOffset inc.agreed (entries inc.log) := by
    unfold lastReductionOffset
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
    obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> rfl
  have sameSent : sentNew inc.agreed (entries inc.log ++ [e]) =
      sentNew inc.agreed (entries inc.log) := by
    unfold sentNew
    rw [TcpLayerUser.prefixes_snoc, List.map_append, List.sum_append]
    obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> simp
  have sameSettings (defaults : Settings) :
      Settings.read defaults (entries inc.log ++ [e]) = Settings.read defaults (entries inc.log) := by
    rw [Settings.read_append]
    obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> rfl
  have sameCall : ∀ {α : Type} (f : UserCall → Option α),
      lastCall (entries inc.log ++ [e]) f = lastCall (entries inc.log) f := fun f => by
    unfold lastCall
    rw [List.reverse_append]
    obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> rfl
  have sameRto : rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log ++ [e]) =
      rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) := by
    apply TcpLayerTopHandshakeTickTrace.rtoAfter_snoc_neutral _ _ _ _ noEvent <;>
      obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> intros <;> nofun
  intro o member
  by_cases ofProto : o ∈ TcpLayerTopFrame.protoKept
  · exact TcpLayerTopFrame.protoKept_kept projNil o ofProto
  cases o
  case congF =>
    intro B E bR bM eR eM lwB lwE row before four established'
    rw [hproto] at established'
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, history⟩ := before four established'
    have sameCong : congestionNow (entries inc.log ++ [e]) = congestionNow (entries inc.log) := by
      obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> simp [congestionNow]
    have sameDup : dupAcks inc.agreed (entries inc.log ++ [e]) = dupAcks inc.agreed (entries inc.log) := by
      unfold dupAcks
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
      obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> rfl
    have sameRecovery : inRecovery inc.agreed (entries inc.log ++ [e]) =
        inRecovery inc.agreed (entries inc.log) := by
      unfold inRecovery
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
      obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> rfl
    have samePoint : rtoRecoveryPoint inc.agreed (entries inc.log ++ [e]) =
        rtoRecoveryPoint inc.agreed (entries inc.log) := by
      unfold rtoRecoveryPoint
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
      obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> rfl
    have noSend : ∀ x m, e ≠ .sent x m := by
      obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> exact fun _ _ => nofun
    rw [htr, hproto, TcpLayerTopFrame.appendOwn_agreed, sameCong, sameDup, sameRecovery, sameLoss, samePoint]
    refine ⟨c1, c2, c3, c4, c5, c6, c7, ?_, c9, c10, c11,
      TcpLayerTopFrame.congestion_history_snoc inc e sameLoss noSend
        (by obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> exact fun _ _ => nofun)
        (by obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> exact fun _ _ => nofun) history⟩
    intro episode found
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := c8 episode found
    exact ⟨e1, e2, e3, e4, e5, round_part_append (es := [e])
      (fun e' he x m => by rw [List.mem_singleton.mp he]; exact noSend x m)
      e6 e7 (Nat.le_refl _) rfl rfl (Nat.le_refl _)⟩
  case ecnF =>
    intro B E bR bM eR eM lwB lwE row before four
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := before four
    have sameWindow : reducedThisWindow inc.agreed (entries inc.log ++ [e]) =
        reducedThisWindow inc.agreed (entries inc.log) := by
      unfold reducedThisWindow
      rw [sameReduction, sameSent, hproj]
    rw [hproto, htr, TcpLayerTopFrame.appendOwn_agreed, sameWindow]
    refine ⟨e1, e2, e3, e4, e5, e6, e7, ?_,
      reductionWindow_keep e9 sameReduction sameSent rfl rfl rfl rfl rfl id rfl⟩
    intro notTw
    dsimp only
    intro i x m found process echo eligible reduced cwnd recorded marked noExpiry
    have beforeEnd := TcpLayerTopHandshakeUserTrace.lt_of_getElem?_snoc_ne found
      (by obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> nofun)
    rw [List.getElem?_append_left beforeEnd] at found
    rw [List.take_append_of_le_length (Nat.le_of_lt beforeEnd)] at eligible reduced recorded
    rw [rtoAtReaction_snoc_same _ _ _ e sameRto beforeEnd]
    exact e8 notTw i x m found process echo eligible reduced cwnd recorded marked
      (fun j after earlier entry' atEntry =>
        noExpiry j after (by simp; omega) entry' (by rwa [List.getElem?_append_left earlier]))
  case karnF =>
    exact TcpLayerTopFrame.karn_kept_snoc
      (by obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> exact fun _ _ => nofun)
  case ackSince =>
    exact Obs.ackSince_kept fun e' he => by
      rw [show entries [Ev.entry e] = [e] from rfl, List.mem_singleton] at he
      subst he
      obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> simp [AckSend]
  all_goals first
    | exact False.elim ((by decide : _ ∉ probeKept) member)
    | exact False.elim (ofProto (by decide))
    | simp only [Obs.Kept, TcpLayerTopFrame.keptOf, htr, hproto]
  case names =>
    rw [toHostLog_append]
    exact fun _ => names_subset_append _ _
  case awaits =>
    rw [toHostLog_append, host]
    apply awaitsAt_append_conns
    intro x found
    obtain rfl := List.mem_singleton.mp found
    obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> rfl
  case live =>
    refine ⟨id, id, id, fun h => ?_, fun h => ?_⟩
    · rw [List.any_append, h]
      obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> rfl
    · unfold connectionLive at h ⊢
      rw [hproj, List.any_append]
      have noOpen : List.any [e] Entry.openCall = false := by
        obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> rfl
      rw [noOpen, Bool.or_false]
      exact h
  case calls =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold listening; rw [sameCall, hproj]
    · unfold listens; rw [htr, sameCall]
    · rw [List.any_append]
      have noClose : List.any [e] Entry.closeCall = false := by
        obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> rfl
      rw [noClose, Bool.or_false]
    · unfold nagleOn settingsNow; rw [sameSettings]
    · unfold cubicOn; rw [sameSettings]
    · unfold r2Now settingsNow; rw [sameSettings]
    · unfold userTimeoutNow; rw [sameSettings]
    · unfold keepAliveNow settingsNow; rw [sameSettings]
    · unfold reportsOn settingsNow; rw [sameSettings]
    · unfold diffservNow settingsNow; rw [sameSettings]
    · unfold ttlNow settingsNow; rw [sameSettings]
    · unfold openedPassively; rw [sameCall]
  case released =>
    obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> released_kept
  case streams =>
    have sameStream : sendStream (entries inc.log ++ [e]) = sendStream (entries inc.log) := by
      unfold sendStream
      rw [List.filterMap_append]
      obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> simp
    refine ⟨sameStream, by unfold written; rw [sameStream], sameSent, ?_, ?_⟩
    · unfold receivedStream
      rw [List.filterMap_append]
      obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> simp
    · unfold urgentEndOffset
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
      obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> rfl
  case rto =>
    refine ⟨sameRto, TcpLayerRtoWhole.wholeRto_same sameRto (by
      obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> simp [Entry.isRtt]), fun y => ?_⟩
    unfold lastSend
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> rfl
  case stall =>
    have all : ∀ e' ∈ [e], TcpLayerTopTimersTickRtoRmiLog.StallQuiet e' := fun e' he => by
      rw [List.mem_singleton.mp he]; exact stallQuiet
    refine ⟨by rw [hproj], fun y out => ?_⟩
    obtain ⟨-, stall, -, -⟩ := TcpLayerTopTimersTickRtoRmiLog.stall_append tcpEndpointConfig
      inc.agreed y 0 [e] (entries inc.log) all out
    exact ⟨stall, TcpLayerTopTimersTickRtoRmiLog.rtoProbeSince_append_quiet inc.agreed y [e]
        (entries inc.log) all out, fun k same =>
      TcpLayerTopRowRecovery.sameR1Stall_append_calm
        (TcpLayerTopRowRecovery.Calm.of_quiet fun e' he => by
          rw [List.mem_singleton.mp he]; exact quiet) same⟩
  case pfx => exact ⟨_, rfl⟩
  case cubicCa =>
    rw [cubicCaBounds_snoc_quiet _ _ e
      (by obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> exact fun _ _ => nofun)
      (by obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> exact fun _ _ => nofun)
      (by obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> exact fun _ => nofun)]
  case settingsRead =>
    apply settingsReads_append_noSettings
    intro e' he
    rw [List.mem_singleton.mp he]
    obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> rfl
  case closures =>
    exact fun closed => closed.append_eq rfl rfl fun e' he => by
      rw [List.mem_singleton.mp he]
      obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> trivial
  case listenCarried =>
    rw [appendOwn_log]
    exact TcpLayerTopTimersTickShared.listenCarried_snoc_nonUser_nonStart inc.agreed inc.log e
      started (by obtain ⟨t, rfl | rfl | rfl⟩ := entry <;> exact fun _ _ => nofun)
      (fun _ h => by rw [noEvent] at h; cases h)

/-- A timeout of the probes' timer keeps every group of `probeKept`. -/
theorem probeEntries_kept (nm : Nat) (pair : Lookup.Pair AddressesRoutes.Address) :
    ∀ (es : List (Entry Msg)) (l : List (CallsEv Msg)) (inc : Inc Msg),
      (∀ e ∈ es, ProbeEntry e) → phase inc.agreed inc.proto ≠ .start →
      ∀ o ∈ probeKept, es ≠ [] →
        o.Kept deviceMtu nm l inc (l ++ es.map (closeEv nm pair)) (es.map Ev.entry)
  | [], _, _, _, _, _, _, some_ => absurd rfl some_
  | [e], l, inc, all, started, o, member, _ =>
    probeEntry_kept nm l inc pair (all e (by simp)) started o member
  | e :: e' :: rest, l, inc, all, started, o, member, _ => by
    have first := probeEntry_kept (deviceMtu := deviceMtu) nm l inc pair (all e (by simp)) started
    have started' : phase (Inc.appendOwn inc [Ev.entry e]).agreed
        (Inc.appendOwn inc [Ev.entry e]).proto ≠ .start := by
      have kept := first .phase (by decide)
      change phase inc.agreed (Inc.appendOwn inc [Ev.entry e]).proto = _ at kept
      change phase inc.agreed (Inc.appendOwn inc [Ev.entry e]).proto ≠ _
      rw [kept]
      exact started
    have after := probeEntries_kept nm pair (e' :: rest) (l ++ [closeEv nm pair e])
      (Inc.appendOwn inc [Ev.entry e]) (fun x hx => all x (by simp [hx])) started' o member
      (by simp)
    have both := Obs.Kept.trans o (first o member) after
    simpa only [List.map_cons, List.append_assoc, List.singleton_append] using both

end TcpLayerTopTimersTickProbe
