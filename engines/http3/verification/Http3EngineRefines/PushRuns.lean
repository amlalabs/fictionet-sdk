import Http3EngineRefines.FrameRuns
import Http3EngineRefines.DecoderRuns

/-! # Witness run: MAX_PUSH_ID sent, and the pushes a CANCEL_PUSH names

From the engine `new` returns, through `handle`, each state related to a
named spec state, and the spec's `Run` from `initial` (RFC 9114 sections
4.6, 7.2.3 and 7.2.7). `push_run` continues `client_frames_run` (the
server's SETTINGS and GOAWAY 0 on control stream `3`):

- `IncreasePush 0`: the client queues MAX_PUSH_ID 0 on its control stream
  `2` (`lower = [.frame 2 (.maxPushId 0)]`) and holds the permission for
  push 0 (`pushPermissions = [0]`).
- The server's CANCEL_PUSH 0: push 0 is remembered as cancelled
  (`pushIds = [0]`, `pushes 0 = some { cancelled := true }`).
- `IncreasePush 1` is refused `Invalid` with the engine unchanged: a client
  that may remember one push cannot grant a second (`CanIncreasePush`).
- The server's CANCEL_PUSH 1, beyond the maximum sent, closes the
  connection with H3_ID_ERROR. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_http3 (Http3)
open Http3Engine.Interface

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Http3EngineRefines

variable {ROWS LOWER UPPER : Usize}

/-- The client after MAX_PUSH_ID 0. -/
def clientAllowed (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  Http3Engine.increasePush (clientGoaway c n) 0

/-- Then after the server's CANCEL_PUSH 0: push 0 remembered as cancelled. -/
def clientCancelled (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  Http3Engine.putPush (clientAllowed c n) 0 { cancelled := true }

/-- Then the server's CANCEL_PUSH 1, beyond the maximum: H3_ID_ERROR. -/
def clientPushError (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  Http3Engine.connectionError (clientCancelled c n) .id

theorem client_goaway_state (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    (clientGoaway c n).localControl = some 2 ∧ (clientGoaway c n).sentMaximumPush = none ∧
    (clientGoaway c n).pushPermissions = [] ∧ (clientGoaway c n).now = 0 ∧
    (clientGoaway c n).restartPending = none ∧ (clientGoaway c n).streams 3 =
      some { peerControlRow with settingsSeen := true } := by
  simp [clientGoaway, clientSettings, clientTyped, clientPeer, Http3Engine.putStream, controlSent,
    controlOpened, Http3Engine.initial, Http3Engine.emit]

/-- The state MAX_PUSH_ID 0 is queued on: the maximum and the one
permission it grants. -/
def clientGranted (c : Http3Engine.Config) (n : Http3Engine.Negotiated) : Http3Engine.Connection :=
  { clientGoaway c n with sentMaximumPush := some 0, pushPermissions := [0] }

theorem client_allowed_eq (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    clientAllowed c n = Http3Engine.emit (clientGranted c n) [.frame 2 (.maxPushId 0)] [] := by
  obtain ⟨hl, hs, hp, -⟩ := client_goaway_state c n
  simp [clientAllowed, clientGranted, Http3Engine.increasePush, hl, hs, hp, Http3Engine.grantedPushes]

theorem client_allowed_facts (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    (clientAllowed c n).lower = [.frame 2 (.maxPushId 0)] ∧ (clientAllowed c n).upper = [.goaway 0] ∧
    (clientAllowed c n).closed = false ∧ (clientAllowed c n).sentMaximumPush = some 0 ∧
    (clientAllowed c n).pushPermissions = [0] ∧ (clientAllowed c n).pushes 0 = none ∧
    (clientAllowed c n).pushIds = [] ∧ (clientAllowed c n).now = 0 ∧
    (clientAllowed c n).restartPending = none ∧
    (clientAllowed c n).streams 3 = some { peerControlRow with settingsSeen := true } := by
  have q := quiet_client_settings c n
  obtain ⟨gu, -, gc, gl⟩ := client_goaway_facts c n
  obtain ⟨-, -, -, hn, hr, hs3⟩ := client_goaway_state c n
  rw [client_allowed_eq]
  refine ⟨?_, ?_, gc, rfl, rfl, ?_, ?_, hn, hr, hs3⟩
  · simp [Http3Engine.emit, clientGranted, gl]
  · simp [Http3Engine.emit, clientGranted, gu]
  · simp [Http3Engine.emit, clientGranted, clientGoaway, q.pushes]
  · simp [Http3Engine.emit, clientGranted, clientGoaway, clientSettings, clientTyped, clientPeer,
      Http3Engine.putStream, controlSent, controlOpened, Http3Engine.initial]

/-- The client's queues after MAX_PUSH_ID: one mandatory command of charge
2 and the GOAWAY notice. -/
theorem client_allowed_bounded {c : Http3Engine.Config} (n : Http3Engine.Negotiated) {cap : Output.Capacity}
    (floor : Output.Floor c cap) : Output.Bounded cap (clientAllowed c n) := by
  have q := quiet_client_settings c n
  obtain ⟨hl, hu, -⟩ := client_allowed_facts c n
  have hd : Output.deferred (clientAllowed c n) = 0 := by
    rw [client_allowed_eq]
    simp [Output.deferred, clientGranted, clientGoaway, Http3Engine.emit, q.deferred, q.feedback]
  have ho : (clientAllowed c n).qpack.outstanding = [] := by
    rw [client_allowed_eq]
    simp [clientGranted, clientGoaway, Http3Engine.emit, q.outstanding]
  have m : Output.mandatoryCharge [Http3Engine.Lower.frame 2 (.maxPushId 0)] = 2 := rfl
  have ap : Output.applicationCharge [Http3Engine.Lower.frame 2 (.maxPushId 0)] = 0 := rfl
  have up : ([Http3Engine.Upper.goaway 0].map Output.upper).sum = 1 := rfl
  have fl := floor.1
  have fu := floor.2.1
  have fi := floor.2.2.1
  unfold Output.startupCharge at fl
  unfold Output.receiveCharge at fu
  unfold Output.receiveItems at fi
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hl, ap]; exact Nat.zero_le _
  · rw [hl, m, hd]; omega
  · rw [hu, up]; omega
  · refine ⟨by rw [ho]; simp [Http3Engine.outstandingStorage], ?_, ?_⟩
    · rw [hl]; simp [Output.applicationItems, Output.Mandatory]
    · rw [hu]; simp; omega

theorem cancel_zero : FrameRel (.CancelPush 0#u64) (.cancelPush 0) :=
  ⟨by simp, by simp [Http3Engine.VarInt]⟩

theorem cancel_one : FrameRel (.CancelPush 1#u64) (.cancelPush 1) :=
  ⟨by simp, by simp [Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max]⟩

theorem client_cancelled_facts (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    (clientCancelled c n).pushIds = [0] ∧ (clientCancelled c n).pushes 0 = some { cancelled := true } ∧
    (clientCancelled c n).lower = (clientAllowed c n).lower ∧
    (clientCancelled c n).upper = (clientAllowed c n).upper ∧
    (clientCancelled c n).closed = false ∧ (clientCancelled c n).sentMaximumPush = some 0 ∧
    (clientCancelled c n).restartPending = none ∧
    (clientCancelled c n).streams 3 = some { peerControlRow with settingsSeen := true } := by
  obtain ⟨-, -, gc, gm, -, -, gi, -, gr, gs⟩ := client_allowed_facts c n
  simp [clientCancelled, Http3Engine.putPush, gi, gc, gm, gr, gs]

theorem client_cancelled_bounded {c : Http3Engine.Config} (n : Http3Engine.Negotiated) {cap : Output.Capacity}
    (floor : Output.Floor c cap) : Output.Bounded cap (clientCancelled c n) := by
  have b := client_allowed_bounded n floor (cap := cap)
  have e1 : (clientCancelled c n).lower = (clientAllowed c n).lower := rfl
  have e2 : (clientCancelled c n).upper = (clientAllowed c n).upper := rfl
  have e3 : Output.deferred (clientCancelled c n) = Output.deferred (clientAllowed c n) := rfl
  have e4 : (clientCancelled c n).qpack = (clientAllowed c n).qpack := rfl
  unfold Output.Bounded at b ⊢
  rw [e1, e2, e3, e4]
  exact b

theorem client_push_error_facts (c : Http3Engine.Config) (n : Http3Engine.Negotiated) :
    (clientPushError c n).closed = true ∧
    (clientPushError c n).lower = [.frame 2 (.maxPushId 0), .close .id] ∧
    (clientPushError c n).upper = [.goaway 0, .closed (.application Http3Engine.Error.id.code)] ∧
    (clientPushError c n).streams = (clientCancelled c n).streams ∧
    (clientPushError c n).pushIds = [0] := by
  obtain ⟨hl, hu, -⟩ := client_allowed_facts c n
  obtain ⟨hi, -, cl, cu, -⟩ := client_cancelled_facts c n
  simp [clientPushError, Http3Engine.connectionError, Http3Engine.emit, cl, cu, hl, hu, hi]

theorem client_push_error_bounded {c : Http3Engine.Config} (n : Http3Engine.Negotiated) {cap : Output.Capacity}
    (floor : Output.Floor c cap) : Output.Bounded cap (clientPushError c n) := by
  have q := quiet_client_settings c n
  obtain ⟨-, hl, hu, -⟩ := client_push_error_facts c n
  have hd : Output.deferred (clientPushError c n) = 0 := by
    simp [Output.deferred, clientPushError, Http3Engine.connectionError, Http3Engine.emit, clientCancelled,
      Http3Engine.putPush, client_allowed_eq, clientGranted, clientGoaway, q.deferred, q.feedback]
  have ho : (clientPushError c n).qpack.outstanding = [] := by
    simp [clientPushError, Http3Engine.connectionError, Http3Engine.emit, clientCancelled,
      Http3Engine.putPush, client_allowed_eq, clientGranted, clientGoaway, q.outstanding]
  have m : Output.mandatoryCharge [Http3Engine.Lower.frame 2 (.maxPushId 0), .close .id] = 3 := rfl
  have ap : Output.applicationCharge [Http3Engine.Lower.frame 2 (.maxPushId 0), .close .id] = 0 := rfl
  have up : ([Http3Engine.Upper.goaway 0, .closed (.application Http3Engine.Error.id.code)].map
    Output.upper).sum = 2 := rfl
  have fl := floor.1
  have fu := floor.2.1
  have fi := floor.2.2.1
  unfold Output.startupCharge at fl
  unfold Output.receiveCharge at fu
  unfold Output.receiveItems at fi
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hl, ap]; exact Nat.zero_le _
  · rw [hl, m, hd]; omega
  · rw [hu, up]; omega
  · refine ⟨by rw [ho]; simp [Http3Engine.outstandingStorage], ?_, ?_⟩
    · rw [hl]; simp [Output.applicationItems, Output.Mandatory]
    · rw [hu]; simp; omega

/-- A client allows push 0, the server cancels it, a second permission is
refused, and a CANCEL_PUSH beyond the maximum closes the connection. -/
theorem push_run {cfg : fictionet_engine_http3.Config} {c : Http3Engine.Config} (hc : ConfigRel cfg c)
    (n : Http3Engine.Negotiated) (setup : fictionet_engine_http3.Setup)
    (attempted : n.earlyAttempted = setup.early_attempted) (accepted : n.earlyAccepted = setup.early_accepted)
    (remembered : n.remembered.getD {} = settings setup.remembered)
    (client : c.role = .client) (early : n.earlyAttempted = false) (acc : n.earlyAccepted = false)
    (one : c.maximumRememberedPushes = 1)
    (s : Engine ROWS LOWER UPPER) (started : Http3.new ROWS LOWER UPPER cfg setup = ok (some s)) :
    ∃ s8 s9 s10 s11 : Engine ROWS LOWER UPPER, Rel c s8 (clientGoaway c n) ∧
      Http3.handle s8 (.IncreasePush 0#u64) = ok (.Ok (), s9) ∧ Rel c s9 (clientAllowed c n) ∧
      (clientAllowed c n).lower = [.frame 2 (.maxPushId 0)] ∧
      (clientAllowed c n).sentMaximumPush = some 0 ∧ (clientAllowed c n).pushPermissions = [0] ∧
      Http3.handle s9 (.Frame 3#u64 (.CancelPush 0#u64) true) = ok (.Ok (), s10) ∧
      Rel c s10 (clientCancelled c n) ∧
      (clientCancelled c n).pushIds = [0] ∧ (clientCancelled c n).pushes 0 = some { cancelled := true } ∧
      Http3.handle s10 (.IncreasePush 1#u64) = ok (.Err .Invalid, s10) ∧
      Http3.handle s10 (.Frame 3#u64 (.CancelPush 1#u64) true) = ok (.Ok (), s11) ∧
      Rel c s11 (clientPushError c n) ∧ (clientPushError c n).closed = true ∧
      (clientPushError c n).lower = [.frame 2 (.maxPushId 0), .close .id] ∧
      Http3Engine.Run c (Http3Engine.initial c n)
        [.sendOpportunity, .drain 1 0, .opened ⟨0, 0, .uni⟩ 2, .drain 2 0, .peerOpen 3, .prefix 3 0 false,
          .frame 3 (.settings exampleEntries) true false false, .frame 3 (.goaway 0) true false false,
          .increasePush 0, .frame 3 (.cancelPush 0) true false false,
          .frame 3 (.cancelPush 1) true false false]
        (clientPushError c n) := by
  obtain ⟨_, _, s8, _, _, _, _, _, _, _, _, rel8, _, _, gc, run8⟩ :=
    client_frames_run hc n setup attempted accepted remembered client early acc s started
  obtain ⟨gl, gs, gp, gn, gr, g3⟩ := client_goaway_state c n
  have pending : (clientGoaway c n).earlyPending = false := by
    simp [clientGoaway, clientSettings, clientTyped, clientPeer, Http3Engine.putStream, controlSent,
      controlOpened, Http3Engine.initial, Http3Engine.emit, early]
  -- MAX_PUSH_ID 0
  have ready8 : Http3Engine.InputReady c (clientGoaway c n) (.increasePush (0#u64).val) := by
    simp [Http3Engine.InputReady, gr, pending]
  have valid8 : Http3Engine.CanIncreasePush c (clientGoaway c n) 0 := by
    refine ⟨client, by rw [gl]; simp, by simp [Http3Engine.VarInt], ?_, by simp [gs]⟩
    rw [gp, one]; simp [Http3Engine.grantedPushes, gs]
  have st9 := step_core rel8.toCore gc ready8 (.increasePush _ 0 valid8)
    (Or.inl (client_allowed_facts c n).2.2.1)
  obtain ⟨o9, ho9, hp9, hto9⟩ := live_increase_push rel8 gc 0#u64 ready8
  obtain ⟨s9, h9, rel9⟩ : ∃ s9, Http3.handle s8 (.IncreasePush 0#u64) = ok (.Ok (), s9) ∧
      Rel c s9 (clientAllowed c n) := by
    cases o9 with
    | none => exact absurd ⟨_, st9⟩ hp9
    | some p =>
      obtain ⟨t, ch⟩ := p
      obtain ⟨_, charge, commit⟩ := hto9 _ rfl
      exact handle_taken rel8 gc rfl trivial ready8 ho9 charge commit (client_allowed_bounded n rel8.floor)
  obtain ⟨al, -, ac, am, ap, ap0, ai, an, ar, a3⟩ := client_allowed_facts c n
  have pending9 : (clientAllowed c n).earlyPending = false := by
    rw [client_allowed_eq]; simpa [Http3Engine.emit, clientGranted] using pending
  -- CANCEL_PUSH 0
  have ready9 : Http3Engine.InputReady c (clientAllowed c n) (.frame (3#u64).val (.cancelPush 0) true false false) := by
    simp [Http3Engine.InputReady, ar, pending9]
  have seen : ({ peerControlRow with settingsSeen := true } : Http3Engine.Stream).settingsSeen = true := rfl
  have e10 : Http3Engine.receiveFrame c (clientAllowed c n) 3 (.cancelPush 0) true false false =
      clientCancelled c n := by
    rw [receive_control true false false cancel_zero a3 rfl rfl,
      client_cancel_push rel9.toCore client seen (by simp [Http3Engine.VarInt]) am (Nat.le_refl 0)]
    simp [clientCancelled, ap0, an]
  obtain ⟨s10, h10, rel10, st10⟩ := frame_taken rel9 ac 3#u64 (.CancelPush 0#u64) true
    (x := false) (rp := false) cancel_zero a3 ⟨rfl, Or.inl rfl⟩ ready9
    (by rw [u3, e10]; exact Or.inl (client_cancelled_facts c n).2.2.2.2.1)
    (by rw [u3, e10]; exact client_cancelled_bounded n rel9.floor)
  rw [u3, e10] at rel10 st10
  obtain ⟨ci, cp, -, -, cc, cm, cr, c3⟩ := client_cancelled_facts c n
  -- a second permission: no step, the engine unchanged
  have nostep : ¬ ∃ a', Http3Engine.Step c (clientCancelled c n) (.increasePush 1) a' := by
    refine no_step (fun a' hcs => ?_) (by simp) (by simp)
    cases hcs with
    | increasePush _ valid =>
      obtain ⟨-, -, -, hlt, -⟩ := (canIncrease_iff rel10.toCore 1).mp valid
      omega
  have refused := refused_no_step rel10 (ev := .IncreasePush 1#u64) (e := .increasePush 1) rfl nostep
  have hw : Output.world (.increasePush 1) = true := rfl
  simp only [hw, ↓reduceIte] at refused
  -- CANCEL_PUSH 1: beyond the maximum sent
  have pending10 : (clientCancelled c n).earlyPending = false := by
    simpa [clientCancelled, Http3Engine.putPush] using pending9
  have ready10 : Http3Engine.InputReady c (clientCancelled c n)
      (.frame (3#u64).val (.cancelPush 1) true false false) := by
    simp [Http3Engine.InputReady, cr, pending10]
  have e11 : Http3Engine.receiveFrame c (clientCancelled c n) 3 (.cancelPush 1) true false false =
      clientPushError c n := by
    rw [receive_control true false false cancel_one c3 rfl rfl]
    unfold Http3Engine.controlFrame
    simp [clientPushError, client, cm, Http3Engine.VarInt, Http3Spec.varintMax, Wire.Varint.max]
  obtain ⟨s11, h11, rel11, st11⟩ := frame_taken rel10 cc 3#u64 (.CancelPush 1#u64) true
    (x := false) (rp := false) cancel_one c3 ⟨rfl, Or.inl rfl⟩ ready10
    (by rw [u3, e11]; exact Or.inr (client_push_error_facts c n).2.2.2.1)
    (by rw [u3, e11]; exact client_push_error_bounded n rel10.floor)
  rw [u3, e11] at rel11 st11
  obtain ⟨ec, el, -, -, -⟩ := client_push_error_facts c n
  refine ⟨s8, s9, s10, s11, rel8, h9, rel9, al, am, ap, h10, rel10, ci, cp, refused, h11, rel11, ec, el, ?_⟩
  exact run_append run8 (.cons _ _ _ _ _ st9 (.cons _ _ _ _ _ st10 (.cons _ _ _ _ _ st11 (.nil _))))

/-- The push run on the supported example client, which may remember one
push. -/
theorem example_push_run : ∃ (s s8 s9 s10 s11 : Engine 1030#usize 12#usize 16#usize),
    Http3.new 1030#usize 12#usize 16#usize exampleConfig noSetup = ok (some s) ∧
    Rel Http3Engine.Examples.config s8 (clientGoaway Http3Engine.Examples.config Http3Engine.Examples.negotiated) ∧
    Http3.handle s8 (.IncreasePush 0#u64) = ok (.Ok (), s9) ∧
    Http3.handle s9 (.Frame 3#u64 (.CancelPush 0#u64) true) = ok (.Ok (), s10) ∧
    Rel Http3Engine.Examples.config s10
      (clientCancelled Http3Engine.Examples.config Http3Engine.Examples.negotiated) ∧
    Http3.handle s10 (.IncreasePush 1#u64) = ok (.Err .Invalid, s10) ∧
    Http3.handle s10 (.Frame 3#u64 (.CancelPush 1#u64) true) = ok (.Ok (), s11) ∧
    Rel Http3Engine.Examples.config s11
      (clientPushError Http3Engine.Examples.config Http3Engine.Examples.negotiated) := by
  obtain ⟨s, hs⟩ := example_new
  obtain ⟨s8, s9, s10, s11, rel8, h9, _, _, _, _, h10, rel10, _, _, refused, h11, rel11, _⟩ :=
    push_run exampleConfig_rel Http3Engine.Examples.negotiated noSetup rfl rfl examples_remembered rfl rfl rfl
      rfl s hs
  exact ⟨s, s8, s9, s10, s11, hs, rel8, h9, h10, rel10, refused, h11, rel11⟩

#print axioms push_run
#print axioms example_push_run

end Http3EngineRefines
