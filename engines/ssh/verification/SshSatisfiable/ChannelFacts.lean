import SshSatisfiable.Protocol

namespace SshSpec.Satisfiable.Session

open Ssh SshSpec SshSpec.Interface SshSpec.Satisfiable

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem channel_life : lifeEnd events sessionInfo = 21 := by rfl

theorem no_local_open (j : Nat) (c w mp : UInt32) (ty : ChanType) :
    events[j]? ≠ some (.send (.channelOpen c w mp ty)) := by
  simp only [ne_eq, event_lookup]
  simp [events, reply_value, indexed, indexedFrom]

theorem channel_send_cases (j : Nat) (m : Msg) (r : UInt32)
    (sent : events[j]? = some (.send m)) (recipient : chanRecipient m = some r)
    (notOpen : isOpenReply m = false) :
    (j = 15 ∧ m = .channelSuccess 7 ∧ r = 7) ∨
    (j = 18 ∧ m = .channelRequest 7 false (.exitStatus 0) ∧ r = 7) ∨
    (j = 19 ∧ m = .channelClose 7 ∧ r = 7) := by
  simp only [event_lookup] at sent
  simp [events, reply_value, indexed, indexedFrom] at sent
  rcases sent with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals simp_all [chanRecipient, isOpenReply]

theorem session_control (j : Nat) (m : Msg) (within : 13 < j ∧ j < 21)
    (notData : isDataMsg m = false) (notAdjust : ∀ k, m ≠ .channelWindowAdjust 7 k) :
    ∃ ci, ChanOpenAt events ci j ∧ ci.pc = 7 ∧
      (isDataMsg m = true →
        (dataLen m : Int) ≤ sendWindowAt events ci j ∧ dataLen m ≤ ci.peerMax.toNat ∧
        ∀ e ∈ lifeBefore events ci j, e ≠ Ev.send (.channelEof ci.pc) ∧ e ≠ Ev.send (.channelClose ci.pc)) ∧
      (∀ k, m = .channelWindowAdjust 7 k → recvWindowAt events ci j + k.toNat ≤ 2 ^ 32 - 1) := by
  refine ⟨sessionInfo, ⟨(channel_shape _).mpr rfl, within.1, ?_⟩, rfl, ?_, ?_⟩
  · rw [channel_life]
    exact within.2
  · intro h
    rw [notData] at h
    cases h
  · intro k eq
    exact False.elim (notAdjust k eq)

theorem channel_sends : ChanSendOk events := by
  intro j m r sent recipient notOpen
  rcases channel_send_cases j m r sent recipient notOpen with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals exact session_control _ _ ⟨by decide, by decide⟩ rfl (by intro k eq; cases eq)

theorem channel_numbers : ChanNumberOk events := by
  intro j m c sent number
  have allocation : j = 13 ∧ m = .channelOpenConfirmation 7 0 65536 32755 [] ∧ c = 0 := by
    simp only [event_lookup] at sent
    simp [events, reply_value, indexed, indexedFrom] at sent
    rcases sent with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals simp_all [localNumberOf]
  obtain ⟨rfl, rfl, rfl⟩ := allocation
  constructor
  · intro ci opened
    have eq := (channel_shape ci).mp opened.1
    subst ci
    have lower : 13 < 13 := opened.2.1
    omega
  · rintro ⟨i, w, mp, ty, _, sent, _⟩
    exact no_local_open i 0 w mp ty sent

theorem empty_channel_replies : ChanRepliesOk environment.chanSupported [] [] := by
  simp [ChanRepliesOk, chanReplies, wantReplyChanReqs]

theorem pending_channel_reply : ChanRepliesOk environment.chanSupported
    [.channelRequest 0 true .shell] [] := by
  simp [ChanRepliesOk, chanReplies, wantReplyChanReqs]

theorem matched_channel_reply : ChanRepliesOk environment.chanSupported
    [.channelRequest 0 true .shell] [.channelSuccess 7] := by
  constructor
  · decide +kernel
  · intro i q m request reply r success
    cases i with
    | succ i => simp [wantReplyChanReqs] at request
    | zero =>
      cases request
      cases reply
      rfl

theorem channel_replies : ChanRepliesTraceOk environment.chanSupported events := by
  intro ci channel n lower upper
  have eq := (channel_shape ci).mp channel
  subst ci
  change 13 < n at lower
  change n ≤ 22 at upper
  have positions : n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 := by omega
  rcases positions with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact empty_channel_replies | exact pending_channel_reply | exact matched_channel_reply

theorem channel_outcomes : ChannelOutcomesOk environment.chanSupported environment.commandAuthorized
    events connection.chanOutcomes := by
  constructor
  · rfl
  · intro i ok member
    change (i, ok) ∈ [(14, true)] at member
    simp only [List.mem_singleton, Prod.mk.injEq] at member
    obtain ⟨rfl, rfl⟩ := member
    intro s c w q received
    change some (Ev.recv 7 (.channelRequest 0 true .shell) .processed) =
      some (Ev.recv s (.channelRequest c w q) .processed) at received
    cases received
    refine ⟨fun _ => ⟨rfl, fun _ => rfl⟩, ?_⟩
    intro ci opened _
    have eq := (channel_shape ci).mp opened.1
    subst ci
    intro j reply atJ index _
    change j = 0 at index
    subst j
    change some (.channelSuccess 7) = some reply at atJ
    cases atJ
    simp [sessionInfo]

theorem open_reply_case (j : Nat) (m : Msg) (r : UInt32)
    (sent : events[j]? = some (.send m)) (isOpen : isOpenReply m = true)
    (recipient : chanRecipient m = some r) :
    j = 13 ∧ m = .channelOpenConfirmation 7 0 65536 32755 [] ∧ r = 7 := by
  simp only [event_lookup] at sent
  simp [events, reply_value, indexed, indexedFrom] at sent
  rcases sent with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals simp_all [chanRecipient, isOpenReply]

theorem open_replies : OpenRepliesTraceOk environment.knownChanType events := by
  intro j m r sent isOpen recipient
  obtain ⟨rfl, rfl, rfl⟩ := open_reply_case j m r sent isOpen recipient
  refine ⟨12, 6, 65536, 32768, .session, by decide, rfl, ?_, ?_⟩
  · intro k m' lower upper _ _
    omega
  · exact ⟨rfl, rfl, trivial⟩

theorem program_outcomes : ProgramOutcomesOk events connection.chanOutcomes := by
  intro ci channel
  exact (List.length_filter_le _ _).trans (by decide)

theorem terminal_trace : TerminalTraceOk events connection.chanOutcomes connection.terminalSizes := by
  intro ci channel i lower upper
  have eq := (channel_shape ci).mp channel
  subst ci
  change 13 < i at lower
  rw [channel_life] at upper
  have positions : i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by omega
  rcases positions with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem forwarding_sends : ForwardSendOk environment.resolveHost events connection.globalOutcomes := by
  intro j c w mp a p oa op sent
  exact False.elim (no_local_open j c w mp (.forwardedTcpip a p oa op) sent)

theorem x11_sends : X11SendOk events connection.chanOutcomes connection.x11Origins := by
  obtain ⟨ks, f, sig, reply⟩ := reply_shape
  simp [X11SendOk, connection, events, reply, indexed, indexedFrom]

#print axioms channel_sends
#print axioms channel_numbers
#print axioms channel_replies
#print axioms channel_outcomes
#print axioms open_replies
#print axioms program_outcomes
#print axioms terminal_trace
#print axioms forwarding_sends
#print axioms x11_sends

end SshSpec.Satisfiable.Session
