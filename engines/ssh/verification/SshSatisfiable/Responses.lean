import SshSatisfiable.ConnectionFacts
import SshSatisfiable.RequestCapacity
import SshSatisfiable.OutgoingRun

namespace SshSpec.Satisfiable.Session

open Ssh SshSpec SshSpec.Interface SshSpec.Satisfiable SshSpec.Satisfiable.Runs

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem channel_open_at (i : Nat) (lower : 13 < i) (upper : i < 21) :
    ChanOpenAt events sessionInfo i :=
  ⟨(channel_shape _).mpr rfl, lower, by rw [channel_life]; exact upper⟩

theorem dh_response : (dhReplyObligation .server).owed events 2 ∧
    (dhReplyObligation .server).met events 2 := by
  constructor
  · exact ⟨rfl, 0, (1, 5), clientE, peer_window 0, by decide +kernel⟩
  · exact ⟨0, (1, 5), clientE, (0, 4), peer_window 0,
      by decide +kernel, own_window 0, by decide +kernel⟩

theorem dh_done : dhDoneAt .server events 3 0 := by
  obtain ⟨ks, f, sig, reply⟩ := reply_shape
  refine ⟨(0, 4), (3, ks, f, sig), own_window 0, ?_, rfl⟩
  simp [sentRepliesIn, sentIn, events, indexed, indexedFrom, reply]

theorem newkeys_response : (newkeysObligation .server).owed events 3 ∧
    (newkeysObligation .server).met events 3 := by
  refine ⟨⟨0, dh_done⟩, ?_⟩
  intro k done
  obtain ⟨w, r, window, _member, _position⟩ := done
  rw [own_window] at window
  rcases k with _ | k
  · decide +kernel
  · simp at window

theorem service_response : (serviceObligation .server).owed events 6 ∧
    (serviceObligation .server).met events 6 := by
  constructor
  · exact ⟨rfl, serviceUserauth, by rw [service_requests]; simp⟩
  · exact ⟨0, serviceUserauth, by rw [service_requests]; rfl, by decide +kernel⟩

theorem authentication_response : (authObligation .server prims authPolicy).owed events 8 ∧
    (authObligation .server prims authPolicy).met events 8 := by
  constructor
  · exact ⟨rfl, alice, serviceConnection, .password (nm "secret"), by rw [auth_requests]; simp⟩
  · exact ⟨[], [.reply 9 .userauthSuccess], 0, alice, serviceConnection,
      .password (nm "secret"), auth_with_requests events [] auth_requests auth_finals,
      by rw [auth_requests]; rfl, by decide⟩

theorem global_response : globalObligation.owed events 10 ∧ globalObligation.met events 10 :=
  ⟨⟨5, global, rfl⟩, by dsimp only [globalObligation]; decide +kernel⟩

theorem open_response : openObligation.owed events 12 ∧ openObligation.met events 12 :=
  ⟨⟨6, 7, 65536, 32768, .session, rfl⟩,
    ⟨6, 7, 65536, 32768, .session, 13, .channelOpenConfirmation 7 0 65536 32755 [],
      rfl, by decide, rfl, rfl, rfl⟩⟩

theorem request_response : chanRequestObligation.owed events 14 ∧
    chanRequestObligation.met events 14 := by
  constructor
  · exact ⟨sessionInfo, 7, .shell, channel_open_at 14 (by decide) (by decide), rfl⟩
  · intro ci opened
    have same := (channel_shape ci).mp opened.1
    subst ci
    exact Or.inr (by decide +kernel)

theorem close_response : closeObligation.owed events 20 ∧ closeObligation.met events 20 := by
  constructor
  · exact ⟨sessionInfo, 10, channel_open_at 20 (by decide) (by decide), rfl⟩
  · intro ci opened
    have same := (channel_shape ci).mp opened.1
    subst ci
    exact ⟨19, by decide, by rw [channel_life]; decide, rfl⟩

theorem exit_response : exitStatusObligation.owed events 18 ∧
    exitStatusObligation.met events 18 := by
  constructor
  · exact ⟨sessionInfo, 0, channel_open_at 18 (by decide) (by decide), rfl, rfl⟩
  · intro ci _status opened _sent
    have same := (channel_shape ci).mp opened.1
    subst ci
    exact ⟨19, by decide, by rw [channel_life]; decide, rfl⟩

theorem retained_requests (st : Config × State) (reachable : Engine.Reachable impl config st) :
    Capacity.Requests.Bounded config st.2 := by
  induction reachable with
  | start => intro id; exact Nat.zero_le _
  | step hr hs ih =>
    exact Capacity.Requests.transition_bound config _ _ _ _
      (obligations_prims.step config_valid _ _ _ _ hr hs) ih

theorem retained_outgoing (st : Config × State) (reachable : Engine.Reachable impl config st) :
    pendingGlobalReplies st.2 ≤ config.globalLimit := by
  induction reachable with
  | start => exact Nat.zero_le _
  | step hr hs ih =>
    exact Capacity.Outgoing.transition_bound config _ _ _ _
      (obligations_prims.step config_valid _ _ _ _ hr hs) ih

/-- The general interface contracts and retained decision bounds, together
with the complete protocol safety contract for this engine's selected
successful session. This does not assert a party contract for all runs. -/
theorem session_contracts_with_connection :
    config.Valid ∧ Obligations prims identMode ownLimits defaultPeerLimits config impl ∧
    Ssh.Interface.CodecObligations prims codecImpl ∧
    (∀ st, Engine.Reachable impl config st → st.2.globalIn.length ≤ config.globalLimit) ∧
    (∀ st, Engine.Reachable impl config st → Capacity.Requests.Bounded config st.2) ∧
    (∀ st, Engine.Reachable impl config st → pendingGlobalReplies st.2 ≤ config.globalLimit) ∧
    ConformingRun config scheduleStates scheduleInputs scheduleObservations ∧
    (∀ n, impl.step (config, scheduleStates n) (scheduleInputs n) =
      some (scheduleObservations n, (config, scheduleStates (n + 1)))) ∧
    ConnOk environment connection (impl.write closed.output) (identLine clientIdent ++ receiveWire) ∧
    (List.range 59).flatMap stepEvents = events ∧
    receivePayloads <+: impl.payloads s12.receiveMaterial.toList [] receiveWire ∧
    (∀ n ∈ [5, 6, 11, 12, 16, 20, 25, 30, 35, 38, 47],
      impl.deliver (scheduleStates n) (inputPayload (scheduleInputs n)) = scheduleInputs n) :=
  ⟨config_valid, obligations_prims, codec_prims, retained_globals, retained_requests, retained_outgoing, conforming_session,
    schedule_engine_steps, session_connection, session_trace, session_reader, session_delivery⟩

#print axioms service_response
#print axioms dh_response
#print axioms newkeys_response
#print axioms authentication_response
#print axioms global_response
#print axioms open_response
#print axioms request_response
#print axioms close_response
#print axioms exit_response
#print axioms session_contracts_with_connection
#print axioms retained_requests
#print axioms retained_outgoing

end SshSpec.Satisfiable.Session
