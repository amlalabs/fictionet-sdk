import RfcFormTcpR3Traces
import RfcFormTcpUniqProtoRel

/-! # Witnesses: the reopened flag (RFC 9293 3.10.7.1, 3.6.1 MAY-2) -/

namespace TcpProtoSpec
namespace R3Witnesses

open Lookup
open HostForm

/-! ## RFC 9293 §3.10.7.1 / §3.6.1 MAY-2 `(c.start == .reopened)` wiring -/

private def peerSynSeg : Segment :=
  { header :=
      { srcPort := 80
        dstPort := 12345
        seq := 5000
        ack := 0
        dataOffset := 5
        reserved := 0
        flags := Flags.ofNat 2
        window := 65535
        checksum := 0
        urgent := 0 }
    options := []
    data := [] }

private def peerSynRx : Rx :=
  { t := 10
    bytes := []
    arrival := { segment := peerSynSeg }
    d :=
      { rcvNxt := 0
        rcvWnd := 65535
        inWindow := true
        tsVal := none
        invalidate := false
        verdict := .accept
        action := .process
        ceHonored := false
        queued := []
        reopen := true } }

def peerSynEv : Ev Unit := .entry (.received peerSynRx recvMore1)

private def customizedSettingsLog : List (Ev Unit) :=
  ([.setNagle false, .setCubic true, .setTimestampOffer false, .setTimestampOffer true,
    .setEcnOffer true, .setR2 none, .setUserTimeout (some 17000), .setKeepAlive true 41000,
    .setReports false, .setDiffserv 10, .setTtl 51, .setAckDelay 310,
    .setChallengeLimit 7, .setChallengeInterval 0] : List UserCall).map
      (fun call => .entry (.user 2 call))

private def customizedSettings : Settings :=
  { nagle := false, cubic := true, timestamps := true, ecn := true, r2 := none,
    userTimeout := some 17000, keepAlive := (true, 41000), reports := false,
    diffserv := 10, ttl := 51, ackDelayMs := 200, challengeLimit := 7,
    challengeIntervalMs := 1 }

theorem settings_survive_reopen :
    settingsNow ecfg (entries (reopenCarried (customizedSettingsLog ++ [peerSynEv])
      peerSynRx recvMore1)) = customizedSettings := by
  decide +kernel

theorem settings_survive_restore_and_relisten :
    let later : List (Ev Unit) :=
      [.entry (.user 11 (.setTimestampOffer false)), .entry (.user 12 (.setChallengeLimit 11)),
       .entry (.refused 13 (.setChallengeLimit 17) .connectionDoesNotExist)]
    let expected := { customizedSettings with timestamps := false, challengeLimit := 11 }
    settingsNow ecfg (entries (resumeCarried (customizedSettingsLog ++ [peerSynEv]) later)) =
      expected ∧
    settingsNow ecfg (entries (listenCarried exWireAgreed
      ([.entry (.user 1 (.openPassive (some addr1)))] ++
        customizedSettingsLog ++ [peerSynEv] ++ later))) = expected := by
  decide +kernel

/-- A received FIN stays in the restored history when it was last before
the reopening SYN. A fresh reopen may not use that FIN as a clean SYN. -/
theorem restored_fin_keeps_time_wait_history :
    let fin := { peerSynRx with arrival.segment.header.flags :=
      { peerSynSeg.header.flags with syn := false, fin := true } }
    let event : Ev Unit := .entry (.received fin recvMore1)
    let resumed : Inc Unit :=
      { start := .resumed false, agreed := exWireAgreed, pair := p1,
        carried := resumeCarried [event, peerSynEv] [], own := [] }
    resumed.carried.getLast? = some event ∧
      HostCalls.Uniq.AllReopenClean [resumed] ∧
      ¬ HostCalls.Uniq.AllReopenClean [{ resumed with start := .reopened }] := by
  intro fin event resumed
  refine ⟨rfl, ?_, ?_⟩
  · intro c member x m h
    rw [List.mem_singleton] at member
    subst c
    cases h.1
  · intro clean
    have h := clean { resumed with start := .reopened } List.mem_cons_self fin recvMore1 ⟨rfl, rfl⟩
    have finSet : fin.seg.header.flags.fin = true := rfl
    rw [finSet] at h
    cases h.2

/-- `M3` negative witness: in `RfcFormTcp.form`, a fresh log `[peerSynEv]` that
processes an incoming `<SYN>` with NO prior `OPEN` is rejected for EVERY `cs` and
EVERY configuration because `Reads` passes `(c.start == .reopened) = false` to
`EndpointTrace` (triggering `SynRequiresOpenOk`). -/
theorem m3_neg_fresh_syn_without_open_not_allowed {Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network)
    (tolPpm : Nat) (cfg : EndpointConfig) :
    ¬ (TcpProtoSpec.form Unit cfgOf secret net tolPpm cfg).Allowed [peerSynEv] := by
  rintro ⟨_, ⟨c, rest, rfl, hfresh, hcar⟩, hlink, -, -, hlog, -, -, htrs⟩
  have hown : c.own = [peerSynEv] := by
    simp only [List.map_cons, List.flatten_cons] at hlog
    cases hcown : c.own with
    | nil =>
      cases rest with
      | nil => simp [hcown] at hlog
      | cons _ _ =>
        have hend : ended c.proto = true := hlink.1.1
        have hp : c.proto = [] := by simp [Conn.proto, Conn.log, hcar, hcown, entries, proj]
        rw [hp, ended_nil] at hend; cases hend
    | cons _ l =>
      rw [hcown] at hlog
      simp only [List.cons_append, List.cons.injEq] at hlog
      rcases hlog with ⟨rfl, htail⟩
      cases l with
      | nil => rfl
      | cons _ _ => simp at htail
  have htr := htrs c List.mem_cons_self
  have hsynReq : SynRequiresOpenOk c.agreed (entries c.log) c.start.isReopened :=
    htr.syn_requires_open
  have hlogc : entries c.log = [.received peerSynRx recvMore1] := by
    simp [Conn.log, hcar, hown, peerSynEv, entries]
  rw [hlogc, hfresh] at hsynReq
  have hbad := (hsynReq ([], .received peerSynRx recvMore1)
    (by simp [prefixes, prefixesAux])).1
    (phase_nil c.agreed)
    rfl
  rcases hbad with hlist | ⟨hreop, _⟩ | hact
  · simp [listening, lastCall] at hlist
  · cases hreop
  · simp [activeOpening, openedActively, lastCall] at hact

/-- `M3` positive & contrast witness: passing `c.start.isReopened` distinguishes
a `.reopened` incarnation (carrying the TIME-WAIT SYN) from a `.fresh` incarnation:
for `.reopened`, `SynRequiresOpenOk`, `connectionLive = true`, and `UserCallsStateOk`
for a subsequent `SEND` all HOLD; for `.fresh`, all three FAIL. -/
theorem m3_pos_reopened_flag_allows_syn_and_live :
    let cReopen : Conn Unit := ⟨.reopened, exWireAgreed, [peerSynEv], []⟩
    let cFresh : Conn Unit := ⟨.fresh, exWireAgreed, [], [peerSynEv]⟩
    (SynRequiresOpenOk cReopen.agreed (entries cReopen.log) cReopen.start.isReopened ∧
     connectionLive cReopen.agreed (entries cReopen.log) cReopen.start.isReopened = true ∧
     UserCallsStateOk cReopen.agreed
       (entries cReopen.log ++ [.user 20 (.send [1] false true)]) cReopen.start.isReopened) ∧
    (¬ SynRequiresOpenOk cFresh.agreed (entries cFresh.log) cFresh.start.isReopened ∧
     connectionLive cFresh.agreed (entries cFresh.log) cFresh.start.isReopened = false ∧
     ¬ UserCallsStateOk cFresh.agreed
       (entries cFresh.log ++ [.user 20 (.send [1] false true)]) cFresh.start.isReopened) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro pe hp
    simp only [Conn.log, peerSynEv, entries, prefixes, prefixesAux, List.append_nil,
      List.mem_singleton] at hp
    subst hp
    exact ⟨fun _ _ => Or.inr (Or.inl ⟨rfl, rfl⟩), fun _ _ _ => ⟨rfl, rfl⟩⟩
  · decide +kernel
  · intro pe hp
    simp only [Conn.log, peerSynEv, entries, List.append_nil, List.cons_append, List.nil_append,
      prefixes, prefixesAux, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · trivial
    · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro h
    have hbad := (h ([], .received peerSynRx recvMore1)
      (by simp [Conn.log, peerSynEv, entries, prefixes, prefixesAux])).1
      (by decide +kernel) rfl
    rcases hbad with h1 | ⟨h2, _⟩ | h3
    · simp [listening, lastCall] at h1
    · cases h2
    · simp [activeOpening, openedActively, lastCall] at h3
  · decide +kernel
  · intro h
    have hbad := h ([.received peerSynRx recvMore1], .user 20 (.send [1] false true))
      (by simp [Conn.log, peerSynEv, entries, prefixes, prefixesAux])
    dsimp only at hbad
    have hlive : connectionLive exWireAgreed ([.received peerSynRx recvMore1] : List (Entry Unit))
        Start.fresh.isReopened = false := by
      decide +kernel
    rw [hlive] at hbad
    exact Bool.false_ne_true hbad.1

/-- **`Start.resumed` retired / return to `LISTEN` Positive & Negative:** When `c`
(`.reopened`) aborts back via `.toListenTimeout`, `Follows (some b) c d` accepts
`d.start = .listen` with `listenCarried c.agreed c.log`, whereas `Follows`
rejects `.resumed _` and `.resumed false` also fails `SynRequiresOpenOk`. -/
theorem v21_resumed_reopened_pos_neg :
    let bReop : Conn Unit := ⟨.reopened, exWireAgreed, [peerSynEv], [peerSynEv]⟩
    let cAborted : Conn Unit := ⟨.reopened, exWireAgreed, [peerSynEv], [.entry (.wire (.closed 50 .toListenTimeout))]⟩
    let dListen : Conn Unit := ⟨.listen, exWireAgreed, listenCarried exWireAgreed cAborted.log, []⟩
    let dResTrue : Conn Unit := ⟨.resumed true, exWireAgreed, [peerSynEv], []⟩
    let dResFalse : Conn Unit := ⟨.resumed false, exWireAgreed, [peerSynEv], []⟩
    Follows (some bReop) cAborted dListen ∧
     (¬ Follows (some bReop) cAborted dResTrue) ∧
     (¬ Follows (some bReop) cAborted dResFalse ∧
      dResFalse.start.isReopened = false ∧
      ¬ SynRequiresOpenOk dResFalse.agreed (entries dResFalse.log) dResFalse.start.isReopened) := by
  refine ⟨⟨by decide +kernel, Or.inl rfl, rfl⟩,
    (fun h => h.2.2),
    ⟨(fun h => h.2.2), rfl, ?_⟩⟩
  intro h
  have hbad := (h ([], .received peerSynRx recvMore1)
    (by simp [Conn.log, peerSynEv, entries, prefixes, prefixesAux])).1
    (by decide +kernel) rfl
  rcases hbad with h1 | ⟨h2, _⟩ | h3
  · simp [listening, lastCall] at h1
  · cases h2
  · simp [activeOpening, openedActively, lastCall] at h3


/-- **Option A Positive & Negative:** An active OPEN record (`activeOpen = true`)
owns its 4-tuple `[p1]` in `stateOf` immediately upon `.openActive` (even while
`phase = .start` before `<SYN>` is emitted), whereas a passive OPEN record
(`listens = true`, `activeOpen = false`) holds `tcbs = []` and `listening = [aw]`
and an empty record (`k = 0`) holds `⟨[], []⟩`. -/
theorem s2_stateOf_active_open_pos_neg :
    let aw : Awaits AddressesRoutes.Address := ⟨some addr1, 12345, none⟩
    let csActive : List (Inc Unit) := [⟨⟨.fresh, exWireAgreed, [], [(evOpenActive p1 1).ev]⟩, p1⟩]
    let csPassive : List (Inc Unit) := [⟨⟨.fresh, exWireAgreed, [], [evOpenPassive 1]⟩, p1⟩]
    (stateOf csActive 1 none).tcbs = [p1] ∧
    (stateOf csActive 1 none).listening = [] ∧
    (stateOf csPassive 1 (some aw)).tcbs = [] ∧
    (stateOf csPassive 1 (some aw)).listening = [aw] ∧
    (stateOf csActive 0 none).tcbs = [] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

end R3Witnesses
end TcpProtoSpec
