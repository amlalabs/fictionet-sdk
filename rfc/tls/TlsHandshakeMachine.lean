import TlsProtoSpec

/-!
# The handshake machine never sticks, and the handshake completes

`HandshakeProgress.Next` is the RFC 8446 2 and 4 handshake message order
(Figure 1 to 4 flows: ClientHello, HelloRetryRequest at most once,
ServerHello, EncryptedExtensions, the server's authentication messages,
EndOfEarlyData, the client's authentication messages, Finished) and the
post-handshake messages of 4.6.

* `next_never_stuck`: in every state some message is allowed (in the
  connected state the post-handshake messages: NewSessionTicket,
  KeyUpdate).
* `stageChange_decreases`: every step that changes the handshake stage
  strictly decreases `measure` (the stage moves forward; the one
  HelloRetryRequest moves it back once and sets `retried`); the steps that
  keep the stage are exactly the post-handshake ones (4.6).
* `steps_measure_le`: so along any sequence of allowed messages at most
  `measure s` of them change the stage (at most 23 from the start).
* `completes`: from every state the handshake can reach the connected
  stage; `handshake_completes_from_start` gives a full handshake, so the
  liveness premise is met.
* `owes_of_started`, `owed_moves`, `owed_stays`: once the client has sent
  its first ClientHello, in every state short of connected one side owes
  the next message (`HandshakeProgress.Owes`, the duty `RuntimeStopOk`
  states); a message from that side changes the stage, and messages from
  the other side leave the duty in place.
* `fair_run_completes`: liveness under the fairness RFC 8446 assumes (an
  endpoint that owes a message sends one after a finite time, and the
  network delivers it): every such run reaches the connected stage.
  `TlsRuntimeStop.fairRun_fair` gives a fair run, so the premise can hold.
-/

namespace Tls
namespace Machine

/-- The position of a stage in the RFC 8446 2 message order. -/
def stageRank : HandshakeStage → Nat
  | .clientHello => 0
  | .serverHello => 1
  | .encryptedExtensions => 2
  | .certificateOrRequest => 3
  | .serverCertificate => 4
  | .serverVerify => 5
  | .serverFinished => 6
  | .endOfEarlyData => 7
  | .clientCertificate => 8
  | .clientVerify => 9
  | .clientFinished => 10
  | .connected => 11

/-- Distance to the connected stage; a HelloRetryRequest is possible only
while `retried` is false, so it adds one more pass. -/
def measure (s : HandshakeProgress) : Nat :=
  (if s.retried then 0 else 12) + (11 - stageRank s.stage)

theorem stageRank_le (st : HandshakeStage) : stageRank st ≤ 11 := by cases st <;> simp [stageRank]

theorem stageRank_inj {a b : HandshakeStage} (h : stageRank a = stageRank b) : a = b := by
  cases a <;> cases b <;> simp_all [stageRank]

theorem afterServerFinished_rank (s : HandshakeProgress) : 6 < stageRank s.afterServerFinished := by
  unfold HandshakeProgress.afterServerFinished
  split
  · simp [stageRank]
  · split <;> simp [stageRank]

/-- Each step keeps the stage, moves it forward without touching
`retried`, or is the one HelloRetryRequest. -/
theorem step_shape {s s' : HandshakeProgress} {e : HandshakeEvent} (h : HandshakeProgress.Next s e s') :
    s'.stage = s.stage ∨ (stageRank s.stage < stageRank s'.stage ∧ s'.retried = s.retried) ∨
      (s.retried = false ∧ s'.retried = true) := by
  cases h
  case retry hs hr _ => exact Or.inr (Or.inr ⟨hr, rfl⟩)
  case serverFinished hs =>
    right; left
    refine ⟨?_, rfl⟩
    have := afterServerFinished_rank s
    simpa [hs, stageRank] using this
  case clientCertificate c hs =>
    right; left
    refine ⟨?_, rfl⟩
    simp only [hs, stageRank]
    cases c.certificateList.isEmpty <;> simp
  case serverCertificate hs =>
    right; left
    refine ⟨?_, rfl⟩
    rcases hs with hs | hs <;> simp [hs, stageRank]
  case encryptedExtensions hs _ _ =>
    right; left
    refine ⟨?_, rfl⟩
    simp only [hs, stageRank]
    cases s.psk <;> simp
  case endOfEarlyData hs =>
    right; left
    refine ⟨?_, rfl⟩
    simp only [hs, stageRank]
    cases s.certRequested <;> simp
  case clientHello hs _ => exact Or.inr (Or.inl ⟨by simp [hs, stageRank], rfl⟩)
  case serverHello hs _ _ => exact Or.inr (Or.inl ⟨by simp [hs, stageRank], rfl⟩)
  case request hs => exact Or.inr (Or.inl ⟨by simp [hs, stageRank], rfl⟩)
  case serverVerify hs => exact Or.inr (Or.inl ⟨by simp [hs, stageRank], rfl⟩)
  case clientVerify hs => exact Or.inr (Or.inl ⟨by simp [hs, stageRank], rfl⟩)
  case clientFinished hs => exact Or.inr (Or.inl ⟨by simp [hs, stageRank], rfl⟩)
  all_goals exact Or.inl rfl

/-- Every step that changes the stage strictly decreases `measure`. -/
theorem stageChange_decreases {s s' : HandshakeProgress} {e : HandshakeEvent}
    (h : HandshakeProgress.Next s e s') (hc : s'.stage ≠ s.stage) : measure s' < measure s := by
  have h1 := stageRank_le s.stage
  have h2 := stageRank_le s'.stage
  rcases step_shape h with h | ⟨hr, he⟩ | ⟨hr, he⟩
  · exact absurd h hc
  · simp only [measure, he]; split <;> omega
  · simp only [measure, hr, he]; simp; omega

/-- A sequence of allowed messages. -/
inductive Steps : HandshakeProgress → List HandshakeEvent → HandshakeProgress → Prop where
  | nil (s : HandshakeProgress) : Steps s [] s
  | cons {s s' s'' : HandshakeProgress} {e : HandshakeEvent} {es : List HandshakeEvent} :
      HandshakeProgress.Next s e s' → Steps s' es s'' → Steps s (e :: es) s''

theorem keep_measure {s s' : HandshakeProgress} {e : HandshakeEvent} (h : HandshakeProgress.Next s e s')
    (hk : s'.stage = s.stage) : measure s' = measure s := by
  simp only [measure, hk]
  cases h <;> simp_all

/-- Along any sequence of allowed messages the measure never grows, and it
drops at each stage change (`stageChange_decreases`), so at most
`measure s` messages of the sequence change the stage. -/
theorem steps_measure_le {s s' : HandshakeProgress} {es : List HandshakeEvent} (h : Steps s es s') :
    measure s' ≤ measure s := by
  induction h with
  | nil => exact Nat.le_refl _
  | @cons s t _ e _ hn _ ih =>
    by_cases hc : t.stage = s.stage
    · rw [keep_measure hn hc] at ih; exact ih
    · have := stageChange_decreases hn hc; omega

/-! ## Never stuck -/

/-- A ServerHello that is not a HelloRetryRequest (4.1.3). -/
def plainServerHello : ServerHello := ⟨0x0303, [], [], 0x1301, 0, none⟩

theorem plainServerHello_not_retry : ¬ plainServerHello.IsRetry := by
  simp [ServerHello.IsRetry, plainServerHello, helloRetryRequestRandom]

/-- A ClientHello (4.1.2). -/
def someClientHello : ClientHello := ⟨0x0303, [], [], [], [0], none⟩

theorem noExt (t : UInt16) : ¬ HasExt [] t := by simp [HasExt]

theorem hasExt_none_sh (t : UInt16) : ¬ HasExt plainServerHello.exts t := by
  simp [HasExt, ServerHello.exts, plainServerHello]

theorem hasExt_none_ch (t : UInt16) : ¬ HasExt someClientHello.exts t := by
  simp [HasExt, ClientHello.exts, someClientHello]

/-- The empty Certificate message (4.4.2). -/
def emptyCertificate : Certificate := ⟨[], []⟩

/-- RFC 8446 2, 4, 4.6: in every state some message is allowed. -/
theorem next_never_stuck (s : HandshakeProgress) : ∃ e s', HandshakeProgress.Next s e s' := by
  obtain ⟨st, r, p, ea, q, cr, pa, po⟩ := s
  cases st
  · exact ⟨_, _, .clientHello _ someClientHello false rfl (by simp [hasExt_none_ch])⟩
  · exact ⟨_, _, .serverHello _ plainServerHello false rfl plainServerHello_not_retry
      (by simp [hasExt_none_sh])⟩
  · exact ⟨_, _, .encryptedExtensions _ [] false false rfl (by simp [noExt]) (by simp [noExt])⟩
  · exact ⟨_, _, .serverCertificate _ emptyCertificate (Or.inl rfl)⟩
  · exact ⟨_, _, .serverCertificate _ emptyCertificate (Or.inr rfl)⟩
  · exact ⟨_, _, .serverVerify _ ⟨0, []⟩ rfl⟩
  · exact ⟨_, _, .serverFinished _ [] rfl⟩
  · exact ⟨_, _, .endOfEarlyData _ rfl⟩
  · exact ⟨_, _, .clientCertificate _ emptyCertificate rfl⟩
  · exact ⟨_, _, .clientVerify _ ⟨0, []⟩ rfl⟩
  · exact ⟨_, _, .clientFinished _ [] rfl⟩
  · exact ⟨_, _, .ticket _ ⟨0, 0, [], [0], []⟩ (Or.inl rfl)⟩

/-! ## Completion -/

/-- Before the connected stage, some message changes the stage. -/
theorem stage_step (s : HandshakeProgress) (hc : s.stage ≠ .connected) :
    ∃ e s', HandshakeProgress.Next s e s' ∧ s'.stage ≠ s.stage := by
    obtain ⟨st, r, p, ea, q, cr, pa, po⟩ := s
    cases st
    · exact ⟨_, _, .clientHello _ someClientHello false rfl (by simp [hasExt_none_ch]), by simp⟩
    · exact ⟨_, _, .serverHello _ plainServerHello false rfl plainServerHello_not_retry
        (by simp [hasExt_none_sh]), by simp⟩
    · refine ⟨_, _, .encryptedExtensions _ [] false false rfl (by simp [noExt]) (by simp [noExt]), ?_⟩
      simp only; split <;> simp
    · exact ⟨_, _, .serverCertificate _ emptyCertificate (Or.inl rfl), by simp⟩
    · exact ⟨_, _, .serverCertificate _ emptyCertificate (Or.inr rfl), by simp⟩
    · exact ⟨_, _, .serverVerify _ ⟨0, []⟩ rfl, by simp⟩
    · refine ⟨_, _, .serverFinished _ [] rfl, ?_⟩
      intro h
      have := afterServerFinished_rank ⟨.serverFinished, r, p, ea, q, cr, pa, po⟩
      simp only at h
      rw [h] at this
      simp [stageRank] at this
    · refine ⟨_, _, .endOfEarlyData _ rfl, ?_⟩
      simp only; split <;> simp
    · refine ⟨_, _, .clientCertificate _ emptyCertificate rfl, ?_⟩
      simp [emptyCertificate]
    · exact ⟨_, _, .clientVerify _ ⟨0, []⟩ rfl, by simp⟩
    · exact ⟨_, _, .clientFinished _ [] rfl, by simp⟩
    · exact absurd rfl hc

/-- From every state, the stage-changing messages lead to the connected
stage. -/
theorem completes (s : HandshakeProgress) : ∃ es s', Steps s es s' ∧ s'.stage = .connected := by
  -- induction on the measure: take a stage-changing step until connected
  induction hm : measure s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hc : s.stage = .connected
    · exact ⟨[], s, .nil s, hc⟩
    · -- a stage-changing step exists before the connected stage
      have step := stage_step s hc
      obtain ⟨e, s', hn, hne⟩ := step
      obtain ⟨es, s'', hs, hfin⟩ := ih (measure s') (hm ▸ stageChange_decreases hn hne) s' rfl
      exact ⟨e :: es, s'', .cons hn hs, hfin⟩

/-- A full handshake from the initial state exists: the liveness premise
can hold. -/
theorem handshake_completes_from_start :
    ∃ es s', Steps {} es s' ∧ s'.stage = .connected := completes {}

/-- A run: an infinite sequence of allowed messages. -/
structure Run where
  state : Nat → HandshakeProgress
  event : Nat → HandshakeEvent
  step : ∀ n, HandshakeProgress.Next (state n) (event n) (state (n + 1))

/-- The client has sent its first ClientHello: the state is past the
initial one, where RFC 8446 leaves the start to the application. -/
def Started (s : HandshakeProgress) : Prop := s.stage ≠ .clientHello ∨ s.retried = true

/-- Every message leads to a started state. -/
theorem started_of_next {s s' : HandshakeProgress} {e : HandshakeEvent}
    (h : HandshakeProgress.Next s e s') : Started s' := by
  unfold Started
  cases h <;> simp_all [HandshakeProgress.serverFinished, HandshakeProgress.afterServerFinished]
  all_goals first
    | (left; intro hc; split at hc <;> (try split at hc) <;> simp at hc)
    | (left; intro hc; simp_all)

/-- In a started state that is not connected, one side owes the next
message (`HandshakeProgress.Owes`). -/
theorem owes_of_started {s : HandshakeProgress} (hs : Started s) (hc : s.stage ≠ .connected) :
    ∃ side, s.Owes side := by
  unfold Started at hs
  unfold HandshakeProgress.Owes
  cases h : s.stage <;> simp_all

/-- A message from the side that owes one changes the stage. -/
theorem owed_moves {s s' : HandshakeProgress} {e : HandshakeEvent} {side : Bool}
    (ho : s.Owes side) (hc : s.stage ≠ .connected) (h : HandshakeProgress.Next s e s')
    (he : e.fromServer = side) : s'.stage ≠ s.stage := by
  unfold HandshakeProgress.Owes at ho
  cases h <;> simp_all [HandshakeProgress.serverFinished, HandshakeProgress.afterServerFinished]
  case encryptedExtensions => split <;> simp
  case serverCertificate h => rcases h with h | h <;> simp [h]
  case serverFinished => split <;> (try split) <;> simp
  case endOfEarlyData => split <;> simp
  case clientCertificate => split <;> simp
  case ticket h => obtain ⟨h, _⟩ := h; rcases h with h | h | h | h <;> simp [h] at ho
  case serverKeyUpdate h => rcases h with h | h | h | h <;> simp [h] at ho

/-- A message from the other side keeps the stage and `retried`, so the
duty stays. -/
theorem owed_stays {s s' : HandshakeProgress} {e : HandshakeEvent} {side : Bool}
    (ho : s.Owes side) (hc : s.stage ≠ .connected) (h : HandshakeProgress.Next s e s')
    (he : e.fromServer ≠ side) : s'.stage = s.stage ∧ s'.retried = s.retried := by
  unfold HandshakeProgress.Owes at ho
  cases h <;> simp_all [HandshakeProgress.serverFinished]
  case serverCertificate h => rcases h with h | h <;> simp [h] at ho

theorem owes_congr {s s' : HandshakeProgress} {side : Bool} (hs : s'.stage = s.stage)
    (hr : s'.retried = s.retried) (hc : s.stage ≠ .connected) (ho : s.Owes side) : s'.Owes side := by
  unfold HandshakeProgress.Owes at ho ⊢
  rw [hs, hr]
  cases h : s.stage <;> simp_all

/-- The fairness RFC 8446 assumes of a handshake: an endpoint that owes the
next message (`HandshakeProgress.Owes`; `RuntimeStopOk` forbids it to stop
there) sends a message after a finite time, and the network delivers it. -/
def Run.Fair (r : Run) : Prop :=
  ∀ n side, (r.state n).Owes side → ∃ k, n ≤ k ∧ (r.event k).fromServer = side

theorem run_measure_mono (r : Run) (n : Nat) : ∀ d, measure (r.state (n + d)) ≤ measure (r.state n)
  | 0 => Nat.le_refl _
  | d + 1 => by
    have ih := run_measure_mono r n d
    rw [show n + (d + 1) = n + d + 1 by omega]
    by_cases hc : (r.state (n + d + 1)).stage = (r.state (n + d)).stage
    · have := keep_measure (r.step (n + d)) hc
      omega
    · have := stageChange_decreases (r.step (n + d)) hc
      omega

/-- While one side owes a message and the run is not connected, the measure
drops by the time that side's next message is sent. -/
theorem drops_by (r : Run) (side : Bool) :
    ∀ d n, (r.state n).Owes side → (r.state n).stage ≠ .connected →
      (r.event (n + d)).fromServer = side →
      ∃ m, n < m ∧ measure (r.state m) < measure (r.state n)
  | 0, n, ho, hc, he =>
    ⟨n + 1, by omega, stageChange_decreases (r.step n) (owed_moves ho hc (r.step n) he)⟩
  | d + 1, n, ho, hc, he => by
    by_cases hs : (r.event n).fromServer = side
    · exact ⟨n + 1, by omega, stageChange_decreases (r.step n) (owed_moves ho hc (r.step n) hs)⟩
    · obtain ⟨hst, hre⟩ := owed_stays ho hc (r.step n) hs
      have ho' := owes_congr hst hre hc ho
      have hc' : (r.state (n + 1)).stage ≠ .connected := hst ▸ hc
      obtain ⟨m, hm, hlt⟩ := drops_by r side d (n + 1) ho' hc'
        (by rw [show n + 1 + d = n + (d + 1) by omega]; exact he)
      exact ⟨m, by omega, by rw [keep_measure (r.step n) hst] at hlt; exact hlt⟩

/-- RFC 8446 2: under the fairness above (each endpoint sends what it owes;
the network delivers it), every run reaches the connected stage. -/
theorem fair_run_completes (r : Run) (fair : r.Fair) : ∃ n, (r.state n).stage = .connected := by
  by_contra hno
  simp only [not_exists] at hno
  have key : ∀ m n, 0 < n → measure (r.state n) ≤ m → False := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro n hn hle
      have hs : Started (r.state n) := by
        obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt hn
        have := started_of_next (r.step p)
        rwa [show p + 1 = 0 + p + 1 by omega] at this
      obtain ⟨side, ho⟩ := owes_of_started hs (hno n)
      obtain ⟨k, hk, he⟩ := fair n side ho
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      obtain ⟨m', hm', hlt⟩ := drops_by r side d n ho (hno n) he
      exact ih (measure (r.state m')) (by omega) m' (by omega) (Nat.le_refl _)
  exact key _ 1 (by omega) (Nat.le_refl _)

end Machine
end Tls
