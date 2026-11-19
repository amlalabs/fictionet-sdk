import SshMemory.Kex

/-! How much one helper can add to each queue.

`Grow s t r tr n`: from `s` to `t` the service queue gains at most `r`
messages, the transport queue at most `tr` messages that are not key
exchange packets, the notices at most `n`, the inbox nothing, and the
output nothing unless the connection closes, when it gains at most the
farewell packet and the close. -/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace SshSpec.Memory

open Ssh SshSpec

structure Grow (s t : State) (r tr n : Nat) : Prop where
  ready : t.ready.length ≤ s.ready.length + r
  transport : t.transportReady.countP nonKex ≤ s.transportReady.countP nonKex + tr
  notices : t.notices.length ≤ s.notices.length + n
  inbox : t.inbox.length ≤ s.inbox.length
  out : t.output = s.output ∨ (t.closed = true ∧ t.output.length ≤ s.output.length + 2)

theorem Grow.refl (s : State) : Grow s s 0 0 0 :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Or.inl rfl⟩

theorem Grow.mono {s t : State} {r tr n r' tr' n' : Nat} (h : Grow s t r tr n)
    (hr : r ≤ r') (ht : tr ≤ tr') (hn : n ≤ n') : Grow s t r' tr' n' :=
  ⟨by have := h.ready; omega, by have := h.transport; omega, by have := h.notices; omega,
    h.inbox, h.out⟩

/-- A change that leaves the output alone, then a helper. -/
theorem Grow.trans {s t u : State} {r tr n r' tr' n' : Nat} (a : Grow s t r tr n)
    (pure : t.output = s.output) (b : Grow t u r' tr' n') :
    Grow s u (r + r') (tr + tr') (n + n') := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := a.ready; have := b.ready; omega
  · have := a.transport; have := b.transport; omega
  · have := a.notices; have := b.notices; omega
  · have := a.inbox; have := b.inbox; omega
  · rcases b.out with same | ⟨closed, bound⟩
    · exact Or.inl (same.trans pure)
    · exact Or.inr ⟨closed, by rw [← pure]; exact bound⟩

/-- Field updates that add nothing, then a helper. -/
theorem Grow.after {s t u : State} {r tr n : Nat} (b : Grow t u r tr n) (a : Grow s t 0 0 0)
    (pure : t.output = s.output) : Grow s u r tr n := by
  simpa using a.trans pure b

theorem grow_disconnect (s : State) (r : UInt32) : Grow s (disconnect s r) 0 0 1 := by
  refine ⟨?_, ?_, ?_, ?_, Or.inr ⟨disconnect_closed s r, disconnect_output s r⟩⟩ <;> simp

theorem grow_stop (s : State) (r : UInt32) : Grow s (stop s r) 0 0 1 := by
  refine ⟨?_, ?_, ?_, ?_, Or.inr ⟨rfl, ?_⟩⟩ <;> simp

theorem grow_ite {s a b : State} {r tr n : Nat} {p : Prop} [Decidable p] (ha : Grow s a r tr n)
    (hb : Grow s b r tr n) : Grow s (if p then a else b) r tr n := by
  split <;> assumption

/-- Proves `Grow` for a state written as field updates of the first. -/
macro "grow_fields" : tactic => `(tactic| (refine ⟨?_, ?_, ?_, ?_, Or.inl rfl⟩ <;> first | exact Nat.le_refl _ | exact Nat.le_add_right _ _ | omega | (simp +zetaDelta [List.countP_append, List.countP_cons, nonKex, isKex, isKexinit, isReply, isNewkeys]; first | done | omega)))

theorem requestReply_length (peer : UInt32) (reply accepted : Bool) :
    (requestReply peer reply accepted).length ≤ 1 := by
  cases reply <;> cases accepted <;> simp [requestReply]

theorem requestReplies_length (peer : UInt32) (qs : List PendingRequest) :
    ((qs.map (fun q => requestReply peer q.wantReply false)).flatten).length ≤ qs.length := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have := requestReply_length peer q.wantReply false
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    omega

theorem grow_applyRequest (c : Config) (s : State) (ch : Channel) (r : ChanReq) :
    Grow s (applyRequest c s ch r) 0 0 1 := by
  cases r <;> dsimp only [applyRequest] <;> grow_fields

theorem grow_putChannel (s : State) (ch : Channel) : Grow s (putChannel s ch) 0 0 0 :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Or.inl rfl⟩

theorem grow_closeChannel (s : State) (ch : Channel) :
    Grow s (closeChannel s ch) ((s.requestsIn ch.localId).length + 1) 0 0 := by
  have replies := requestReplies_length ch.peer (s.requestsIn ch.localId)
  refine ⟨?_, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Or.inl rfl⟩
  simp only [closeChannel, putChannel_ready, putChannel_requestsIn, List.length_append]
  split <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

theorem grow_receiveClose (s : State) (ch : Channel) :
    Grow s (receiveClose s ch) ((s.requestsIn ch.localId).length + 1) 0 0 := by
  unfold receiveClose
  extract_lets ready s1
  have first : Grow s (putChannel s1 { ch with receivedClose := true, x11 := none }) 0 0 0 := by
    refine ⟨?_, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Or.inl rfl⟩
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_add_right _ _)
  have second := grow_closeChannel (putChannel s1 { ch with receivedClose := true, x11 := none })
    { ch with receivedClose := true, x11 := none }
  simpa using first.trans rfl second

theorem grow_receiveData (s : State) (ch : Channel) (kind : Option UInt32) (data : Bytes) :
    Grow s (receiveData s ch kind data) 0 0 1 := by
  unfold receiveData
  split
  · exact grow_disconnect _ _
  · grow_fields

theorem grow_queueChannelRequest (c : Config) (s : State) (ch : Channel) (reply : Bool)
    (request : ChanReq) : Grow s (queueChannelRequest c s ch reply request) 1 0 1 := by
  have replies := requestReply_length ch.peer
  unfold queueChannelRequest
  extract_lets pending
  repeat' split
  all_goals
    refine ⟨?_, ?_, ?_, ?_, Or.inl rfl⟩ <;> first
      | exact Nat.le_refl _
      | exact Nat.le_add_right _ _
      | omega
      | (simp only [List.length_append, List.length_cons, List.length_nil]
         first
           | exact Nat.add_le_add_left (replies _ _) _
           | omega)

theorem grow_receiveRequestReply (c : Config) (s : State) (ch : Channel) (accepted : Bool) :
    Grow s (receiveRequestReply c s ch accepted) 0 0 2 := by
  unfold receiveRequestReply
  split
  · exact (grow_disconnect _ _).mono (Nat.le_refl _) (Nat.le_refl _) (by omega)
  · split
    · exact (grow_disconnect _ _).mono (Nat.le_refl _) (Nat.le_refl _) (by omega)
    · extract_lets s1
      have first : Grow s s1 0 0 1 := by grow_fields
      split
      · split
        · exact first.mono (Nat.le_refl _) (Nat.le_refl _) (by omega)
        · exact (first.trans rfl (grow_putChannel s1 _)).mono
            (Nat.le_refl _) (Nat.le_refl _) (by omega)
      · split
        · exact first.trans rfl (grow_applyRequest _ _ _ _)
        · exact first.mono (Nat.le_refl _) (Nat.le_refl _) (by omega)

theorem grow_receiveChannel (c : Config) (s : State) (ch : Channel) (m : Message) {k : Nat}
    (requests : (s.requestsIn ch.localId).length ≤ k) :
    Grow s (receiveChannel c s ch m) (k + 1) 0 2 := by
  have small {t : State} {r n : Nat} (h : Grow s t r 0 n) (hr : r ≤ k + 1) (hn : n ≤ 2) :
      Grow s t (k + 1) 0 2 := h.mono hr (Nat.le_refl _) hn
  unfold receiveChannel
  split
  · exact small (grow_disconnect _ _) (by omega) (by omega)
  · split
    · exact small (grow_receiveData _ _ _ _) (by omega) (by omega)
    · exact small (grow_receiveData _ _ _ _) (by omega) (by omega)
    · split
      · exact small (grow_disconnect _ _) (by omega) (by omega)
      · exact small (grow_putChannel s _) (by omega) (by omega)
    · split
      · exact small (grow_disconnect _ _) (by omega) (by omega)
      · exact small (grow_putChannel s _) (by omega) (by omega)
    · exact small (grow_receiveClose _ _) (by omega) (by omega)
    · split
      · exact small (Grow.refl s) (by omega) (by omega)
      · split
        · split
          · exact small (grow_disconnect _ _) (by omega) (by omega)
          · split
            · extract_lets s1
              have first : Grow s s1 0 0 1 := by grow_fields
              exact grow_ite (small first (by omega) (by omega))
                (small (first.trans rfl (grow_applyRequest _ _ _ _)) (by omega) (by omega))
            · exact small (Grow.refl s) (by omega) (by omega)
        · exact small (grow_queueChannelRequest _ _ _ _ _) (by omega) (by omega)
    · exact small (grow_receiveRequestReply _ _ _ _) (by omega) (by omega)
    · exact small (grow_receiveRequestReply _ _ _ _) (by omega) (by omega)
    · exact small (grow_disconnect _ _) (by omega) (by omega)

theorem grow_queueGlobal (c : Config) (s : State) (reply : Bool) (request : GlobalReq) :
    Grow s (queueGlobal c s reply request) 1 0 1 := by
  unfold queueGlobal
  extract_lets q
  repeat' split
  all_goals grow_fields

theorem grow_receiveGlobalReply (c : Config) (s : State) (success : Bool) (data : Bytes) :
    Grow s (receiveGlobalReply c s success data) 0 0 2 := by
  unfold receiveGlobalReply
  split
  · exact (grow_disconnect _ _).mono (Nat.le_refl _) (Nat.le_refl _) (by omega)
  · extract_lets s1
    have first : Grow s s1 0 0 1 := by grow_fields
    repeat' split
    all_goals first
      | exact first.trans rfl (grow_disconnect _ _)
      | exact (first.trans rfl (by grow_fields : Grow s1 _ 0 0 0)).mono (Nat.le_refl _)
          (Nat.le_refl _) (by omega)
      | exact first.mono (Nat.le_refl _) (Nat.le_refl _) (by omega)

theorem grow_receiveOpen (c : Config) (s : State) (peer window maxPacket : UInt32)
    (kind : ChanType) : Grow s (receiveOpen c s peer window maxPacket kind) 1 0 1 := by
  unfold receiveOpen
  repeat' split
  all_goals first
    | exact (grow_disconnect _ _).mono (by omega) (Nat.le_refl _) (Nat.le_refl _)
    | grow_fields

theorem grow_receiveConfirmation (c : Config) (s : State) (localId peer window maxPacket : UInt32)
    (data : Bytes) : Grow s (receiveConfirmation c s localId peer window maxPacket data) 0 0 1 := by
  unfold receiveConfirmation
  repeat' split
  all_goals first
    | exact grow_disconnect _ _
    | grow_fields

theorem grow_receiveOpenFailure (s : State) (localId reason : UInt32) :
    Grow s (receiveOpenFailure s localId reason) 0 0 1 := by
  unfold receiveOpenFailure
  split
  · grow_fields
  · exact grow_disconnect _ _

theorem grow_connectionMessage (c : Config) (s : State) (m : Message) {k : Nat}
    (requests : ∀ id, (s.requestsIn id).length ≤ k) :
    Grow s (connectionMessage c s m) (k + 1) 0 2 := by
  have small {t : State} {r n : Nat} (h : Grow s t r 0 n) (hr : r ≤ k + 1) (hn : n ≤ 2) :
      Grow s t (k + 1) 0 2 := h.mono hr (Nat.le_refl _) hn
  unfold connectionMessage
  repeat' split
  all_goals first
    | exact small (grow_queueGlobal _ _ _ _) (by omega) (by omega)
    | exact small (grow_receiveGlobalReply _ _ _ _) (by omega) (by omega)
    | exact small (grow_receiveOpen _ _ _ _ _ _) (by omega) (by omega)
    | exact small (grow_receiveConfirmation _ _ _ _ _ _ _) (by omega) (by omega)
    | exact small (grow_receiveOpenFailure _ _ _) (by omega) (by omega)
    | exact grow_receiveChannel _ _ _ _ (requests _)
    | exact small (grow_disconnect _ _) (by omega) (by omega)

theorem grow_authReply (s : State) (m : Message) (continuation : Bool) :
    Grow s (authReply s m continuation) 1 0 0 := by
  unfold authReply
  grow_fields

theorem grow_authResult (c : Config) (s : State) (method : Bytes) (ok : Bool) :
    Grow s (authResult c s method ok) 1 0 0 := by
  unfold authResult
  dsimp only
  repeat' split
  all_goals
    refine Grow.after (grow_authReply _ _ _) ?_ rfl
    first
      | exact Grow.refl s
      | grow_fields

theorem grow_authenticate (c : Config) (s : State) (user service : Bytes) (m : AuthMethod) :
    Grow s (authenticate c s user service m) 1 0 0 := by
  unfold authenticate
  dsimp only
  repeat' split
  all_goals first
    | (refine Grow.after (grow_authResult _ _ _ _) ?_ rfl; grow_fields)
    | (refine Grow.after (grow_authReply _ _ _) ?_ rfl; grow_fields)

/-- RFC 4253 section 11.4, RFC 4254 sections 4, 5.3, 5.4: one processed packet
adds at most a CLOSE and one reply per undecided request of its channel,
one UNIMPLEMENTED and two notices. -/
theorem grow_process (c : Config) (s : State) {k : Nat}
    (requests : ∀ id, (s.requestsIn id).length ≤ k) :
    Grow s (process c s) (k + 1) 1 2 := by
  have small {t : State} {r tr n : Nat} (h : Grow s t r tr n) (hr : r ≤ k + 1) (ht : tr ≤ 1)
      (hn : n ≤ 2) : Grow s t (k + 1) 1 2 := h.mono hr ht hn
  unfold process
  split
  · exact small (Grow.refl s) (by omega) (by omega) (by omega)
  · rename_i p tail hin
    dsimp only
    have first : Grow s { s with inbox := tail } 0 0 0 := by
      refine ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, ?_, Or.inl rfl⟩
      simp [hin]
    repeat' split
    all_goals first
      | exact small (Grow.after (grow_disconnect _ _) first rfl) (by omega) (by omega) (by omega)
      | exact small (Grow.after (grow_authenticate _ _ _ _ _) first rfl) (by omega) (by omega)
          (by omega)
      | exact small (Grow.after (grow_connectionMessage _ _ _ requests) first rfl) (by omega)
          (by omega) (by omega)
      | exact small first (by omega) (by omega) (by omega)
      | (refine small (Grow.after (r := 1) (tr := 1) (n := 1) ?_ first rfl) (by omega) (by omega)
          (by omega)
         grow_fields)

#print axioms grow_process

end SshSpec.Memory
