import TcpLayer.Lemmas.Handshake.Cookie.Seated.Match.Ctx
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Helpers
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin
import TcpLayer.Lemmas.Log.ReleasedIn

/-!
# The seated log's reads of the record's calls

The two rebuilt entries a seat appends to the record's log in LISTEN are a
received segment and a sent one (RFC 4987 §3.6): they are no user call, no
setting, no OPEN, no RELEASE. So every read of the log that looks only at
calls (`lastCall`, `listens`, `releasedIn`, the settings in force,
`awaitsAt`, `listenCarried`) reads the seated log as the LISTEN log, and the
calls log's two rebuilt events add the record's name and open nothing.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerCookieSeatedPremises

variable {Message : Type}

theorem lastCall_append_rs {α : Type} (tr : List (Entry Message)) (r : Rx) (rm : RecvMore)
    (s : Tx) (sm : SendMore) (f : UserCall → Option α) :
    lastCall (tr ++ [.received r rm, .sent s sm]) f = lastCall tr f := by
  rw [lastCall_append]
  rfl

theorem settingsRead_append_rs (defaults : Settings) (tr : List (Entry Message)) (r : Rx)
    (rm : RecvMore) (s : Tx) (sm : SendMore) :
    Settings.read defaults (tr ++ [.received r rm, .sent s sm]) = Settings.read defaults tr := by
  rw [show tr ++ [Entry.received r rm, .sent s sm] = (tr ++ [.received r rm]) ++ [.sent s sm] by simp,
    TcpLayerTopHandshakeTickTrace.settings_read_snoc_nonUser _ _ _ (fun _ _ h => by cases h),
    TcpLayerTopHandshakeTickTrace.settings_read_snoc_nonUser _ _ _ (fun _ _ h => by cases h)]

/-- The settings in force are the LISTEN log's. -/
theorem settings_append_rs (cfg : EndpointConfig) (tr : List (Entry Message)) (r : Rx)
    (rm : RecvMore) (s : Tx) (sm : SendMore) :
    let tr' := tr ++ [.received r rm, .sent s sm]
    nagleOn cfg tr' = nagleOn cfg tr ∧
    cubicOn tr' = cubicOn tr ∧
    r2Now cfg tr' = r2Now cfg tr ∧
    userTimeoutNow tr' = userTimeoutNow tr ∧
    keepAliveNow cfg tr' = keepAliveNow cfg tr ∧
    reportsOn cfg tr' = reportsOn cfg tr ∧
    diffservNow cfg tr' = diffservNow cfg tr ∧
    ttlNow cfg tr' = ttlNow cfg tr ∧
    openedPassively tr' = openedPassively tr := by
  intro tr'
  have settings (defaults : Settings) := settingsRead_append_rs defaults tr r rm s sm
  exact ⟨by simp only [tr', nagleOn, settingsNow, settings, lastCall_append_rs],
    by simp only [tr', cubicOn, settings, lastCall_append_rs],
    by simp only [tr', r2Now, settingsNow, settings, lastCall_append_rs],
    by simp only [tr', userTimeoutNow, settings, lastCall_append_rs],
    by simp only [tr', keepAliveNow, settingsNow, settings, lastCall_append_rs],
    by simp only [tr', reportsOn, settingsNow, settings, lastCall_append_rs],
    by simp only [tr', diffservNow, settingsNow, settings, lastCall_append_rs],
    by simp only [tr', ttlNow, settingsNow, settings, lastCall_append_rs],
    by rw [openedPassively, openedPassively, lastCall_append_rs]⟩

/-- The seated log's entries in terms of the Ev list. -/
theorem entries_rebuilt_rs (log : List (Ev Message)) (r : Rx) (rm : RecvMore) (s : Tx) (sm : SendMore) :
    entries (log ++ [.rebuilt (.received r rm), .rebuilt (.sent s sm)]) =
      entries log ++ [.received r rm, .sent s sm] := by
  rw [HostCalls.Uniq.entries_append]
  rfl

theorem listens_rebuilt_rs (log : List (Ev Message)) (r : Rx) (rm : RecvMore) (s : Tx) (sm : SendMore) :
    listens (log ++ [.rebuilt (.received r rm), .rebuilt (.sent s sm)]) = listens log := by
  unfold listens
  rw [entries_rebuilt_rs, lastCall_append_rs]

theorem releasedIn_rebuilt_rs (log : List (Ev Message)) (r : Rx) (rm : RecvMore) (s : Tx) (sm : SendMore) :
    releasedIn (log ++ [.rebuilt (.received r rm), .rebuilt (.sent s sm)]) = releasedIn log := by
  unfold releasedIn
  rw [entries_rebuilt_rs, List.any_append]
  simp

/-- The calls log's two rebuilt events add the record's name and open nothing. -/
theorem toHostLog_seatCalls (l : List (CallsEv Msg)) (nm : Nat) (p : Pair Address) (r : Rx)
    (rm : RecvMore) (s : Tx) (sm : SendMore) :
    toHostLog (l ++ [TcpLayerCookieShape.rebuiltRxEv nm p r rm, TcpLayerCookieShape.rebuiltTxEv nm p s sm]) =
      toHostLog l ++ [.conn nm ⟨some p, none, .rebuilt (.received r rm)⟩,
        .conn nm ⟨some p, none, .rebuilt (.sent s sm)⟩] := by
  rw [toHostLog_append]
  rfl

theorem awaitsAt_seatCalls (l : List (CallsEv Msg)) (nm : Nat) (p : Pair Address) (r : Rx)
    (rm : RecvMore) (s : Tx) (sm : SendMore) :
    awaitsAt nm (toHostLog (l ++ [TcpLayerCookieShape.rebuiltRxEv nm p r rm,
      TcpLayerCookieShape.rebuiltTxEv nm p s sm])) = awaitsAt nm (toHostLog l) := by
  rw [toHostLog_seatCalls,
    show toHostLog l ++ [HostEv.conn nm ⟨some p, none, .rebuilt (.received r rm)⟩,
        .conn nm ⟨some p, none, .rebuilt (.sent s sm)⟩] =
      (toHostLog l ++ [.conn nm ⟨some p, none, .rebuilt (.received r rm)⟩]) ++
        [.conn nm ⟨some p, none, .rebuilt (.sent s sm)⟩] by simp,
    TcpLayerTopHandshakeHostLog.awaitsAt_snoc_non_open nm _ _ rfl,
    TcpLayerTopHandshakeHostLog.awaitsAt_snoc_non_open nm _ _ rfl]

theorem names_seatCalls (l : List (CallsEv Msg)) (nm : Nat) (p : Pair Address) (r : Rx)
    (rm : RecvMore) (s : Tx) (sm : SendMore) (n : Nat) (h : n ∈ names (toHostLog l)) :
    n ∈ names (toHostLog (l ++ [TcpLayerCookieShape.rebuiltRxEv nm p r rm,
      TcpLayerCookieShape.rebuiltTxEv nm p s sm])) := by
  rw [toHostLog_append, TcpLayerTopHandshakeHostLog.names_append]
  exact List.mem_append_left _ h

/-- The listener's carried log is the LISTEN log: the seat's two entries are
past LISTEN and carry no setting. -/
theorem listenCarried_rebuilt_rs (a : Agreed) (log : List (Ev Message)) (r : Rx) (rm : RecvMore)
    (s : Tx) (sm : SendMore) (empty : proj (entries log) = [])
    (synR : phase a [.received r] ≠ .start) (synRS : phase a [.received r, .sent s] ≠ .start) :
    listenCarried a (log ++ [.rebuilt (.received r rm), .rebuilt (.sent s sm)]) = log := by
  have h1 : phase a (proj (entries (log ++ [Ev.rebuilt (.received r rm)]))) ≠ .start := by
    rw [HostCalls.Uniq.entries_append, TcpLayerCookieTrace.proj_append', empty]
    exact synR
  have h2 : phase a (proj (entries ((log ++ [Ev.rebuilt (.received r rm)]) ++
      [Ev.rebuilt (.sent s sm)]))) ≠ .start := by
    rw [HostCalls.Uniq.entries_append, HostCalls.Uniq.entries_append, TcpLayerCookieTrace.proj_append',
      TcpLayerCookieTrace.proj_append', empty]
    exact synRS
  have hsp : startPrefix a (log ++ [.rebuilt (.received r rm), .rebuilt (.sent s sm)]) = log := by
    rw [show log ++ [Ev.rebuilt (.received r rm), Ev.rebuilt (.sent s sm)] =
        (log ++ [Ev.rebuilt (.received r rm)]) ++ [Ev.rebuilt (.sent s sm)] by simp,
      HostCalls.Uniq.startPrefix_snoc a _ _ h2, HostCalls.Uniq.startPrefix_snoc a _ _ h1,
      HostCalls.Uniq.startPrefix_of_phase_start a log (by rw [empty]; rfl)]
  unfold listenCarried
  dsimp only
  rw [hsp, List.drop_append_of_le_length (le_refl _), List.drop_length]
  simp

/-- A log in LISTEN has called OPEN. -/
theorem openCall_any_of_listening {tr : List (Entry Message)} (h : listening tr = true) :
    tr.any Entry.openCall = true := by
  unfold listening lastCall at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨tail, htail⟩ := List.head?_eq_some_iff.mp h.1.1.1
  have hmem_fm := htail ▸ (List.mem_cons_self (a := true) (l := tail))
  obtain ⟨e, he_mem, he_f⟩ := List.mem_filterMap.mp hmem_fm
  rw [List.any_eq_true]
  refine ⟨e, List.mem_reverse.mp he_mem, ?_⟩
  cases e with
  | user _ c => cases c <;> simp [Entry.openCall] at he_f ⊢
  | _ => simp at he_f

/-- A log in LISTEN was opened passively. -/
theorem openedPassively_of_listening {tr : List (Entry Message)} (h : listening tr = true) :
    openedPassively tr = true := by
  unfold listening at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  unfold openedPassively
  exact beq_iff_eq.mpr h.1.1.1

end TcpLayerCookieSeatedPremises
