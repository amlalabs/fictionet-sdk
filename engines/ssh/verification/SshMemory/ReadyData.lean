import SshMemory.Kinds

/-! Data in the service queue may always be sent, whole or cut.

RFC 4254 section 5.2, RFC 4253 section 6.1 (owner decision 7): data enters
the service queue only by `EngineStep.sendData`, which requires the codec to
allow the message, and `EngineStep.splitData` keeps the rest of cut data at
the head. `reachable_data`: in every reachable state every data message in
the service queue is one the codec allows (`Config.DataBounds`: the rest of
an allowed message is allowed). `data_head_moves`: so when the head of the
service queue is data and the send conditions hold, `flushService` sends it
whole or `splitData` sends its cut prefix. A data head never stalls the
queue. -/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace SshSpec.Memory

open Ssh SshSpec

/-- Every data message in the service queue may be sent. -/
def DataOk (c : Config) (s : State) : Prop :=
  ∀ m ∈ s.ready, isData m = true → c.codec.messageSendValid m = true

theorem data_same {c : Config} {s t : State} (hr : t.ready = s.ready) (h : DataOk c s) :
    DataOk c t := by
  unfold DataOk; rw [hr]; exact h

theorem data_from {c : Config} {s t : State} (from_ : ReadyFrom s t) (h : DataOk c s) :
    DataOk c t := fun m hm hd => by
  rcases from_ m hm with h' | h'
  · exact h m h' hd
  · simp [fresh, hd] at h'

theorem Svc.data {c : Config} {s t : State} (step : Svc s t) (h : DataOk c s) : DataOk c t :=
  data_from step.2.2.2.2.1 h

theorem data_stop (c : Config) (s : State) (r : UInt32) : DataOk c (stop s r) := by
  simp [DataOk, stop]

theorem data_disconnect (c : Config) (s : State) (r : UInt32) : DataOk c (disconnect s r) := by
  unfold disconnect; exact data_stop c _ r

theorem data_isData {m : Message} (h : isData m = true) :
    ∃ peer kind bytes, m = dataMsg peer kind bytes := by
  cases m <;> simp [isData] at h
  case channelData r d => exact ⟨r, none, d, rfl⟩
  case channelExtendedData r k d => exact ⟨r, some k, d, rfl⟩

theorem data_receiveKexinit {c : Config} {s : State} (h : DataOk c s) (k : KexInit)
    (payload : Bytes) : DataOk c (receiveKexinit c s k payload) := by
  have started : DataOk c (if s.exchange.isNone then beginExchange c s else s) := by
    split
    · exact data_same rfl h
    · exact h
  unfold receiveKexinit
  dsimp only
  generalize (if s.exchange.isNone then beginExchange c s else s) = u at started ⊢
  repeat' split
  all_goals first
    | exact data_disconnect _ _ _
    | exact data_same rfl started
    | (refine data_same ?_ started; simp)

theorem data_receiveDh {c : Config} {s : State} (h : DataOk c s) (e : Int) :
    DataOk c (receiveDh c s e) := by
  unfold receiveDh
  repeat' (split <;> try dsimp only)
  all_goals first
    | exact data_disconnect _ _ _
    | exact data_same rfl h

theorem data_finishExchange {c : Config} {s : State} (h : DataOk c s) :
    DataOk c (finishExchange s) := by
  unfold finishExchange
  repeat' split
  all_goals exact data_same rfl h

theorem data_receiveNewkeys {c : Config} {s : State} (h : DataOk c s) :
    DataOk c (receiveNewkeys s) := by
  unfold receiveNewkeys
  repeat' split
  all_goals first
    | exact data_disconnect _ _ _
    | exact data_finishExchange (data_same rfl h)

section
attribute [local irreducible] SshSpec.receiveKexinit SshSpec.receiveDh SshSpec.receiveNewkeys
  SshSpec.stop

theorem data_receiveMessage {c : Config} {s : State} (h : DataOk c s) (p : Received)
    (seq : UInt32) (e : ExtInfo) : DataOk c (receiveMessage c s p seq e) := by
  rcases p with ⟨m, payload⟩
  cases m
  all_goals simp only [receiveMessage]
  all_goals first
    | exact h
    | exact data_stop _ _ _
    | exact data_receiveKexinit h _ _
    | exact data_receiveDh h _
    | exact data_receiveNewkeys h
    | exact data_same rfl h
    | (split <;> first | exact h | exact data_same rfl h)

theorem data_receive {c : Config} {s : State} (h : DataOk c s) (p : Received) :
    DataOk c (SshSpec.receive c s p) := by
  have packet : DataOk c (receivePacket c s p) := by
    apply receivePacket_cases c s p (DataOk c)
    · exact data_disconnect _ _ _
    · intro _ _ _; exact data_same rfl h
    · exact data_receiveMessage (s := { s with receiveSequence := s.receiveSequence + 1, extInfo := extInfoAfter s.extInfo }) (data_same rfl h) _ _ _
  unfold SshSpec.receive rekeyOnReceipt
  split
  · exact data_same rfl packet
  · exact packet

end

theorem data_sentEffects (c : Config) (s : State) (m : Message) (h : DataOk c s) :
    DataOk c (sentEffects c s m) := by
  unfold sentEffects
  split
  all_goals try dsimp only
  all_goals repeat' split
  all_goals first
    | exact data_disconnect _ _ _
    | exact data_stop _ _ _
    | (refine data_receiveDh ?_ _; exact data_same (s := s) rfl h)
    | (refine data_finishExchange ?_; exact data_same (s := s) rfl h)
    | exact data_same (s := s) rfl h
    | exact Svc.data (s := s) (by svc_fields) h

theorem data_flushTransport {c : Config} {s : State} (h : DataOk c s) :
    DataOk c (flushTransport c s) := by
  unfold flushTransport
  split
  · exact h
  · exact data_sentEffects c _ _ (data_same rfl h)

theorem data_flushService {c : Config} {s : State} (h : DataOk c s) :
    DataOk c (flushService c s) := by
  unfold flushService
  split
  · exact h
  · rename_i m tail head
    refine data_sentEffects c _ m (data_same (s := { s with ready := tail }) rfl ?_)
    intro x hx hd
    exact h x (by rw [head]; exact List.mem_cons_of_mem _ hx) hd

theorem data_begin {c : Config} {s : State} (h : DataOk c s) : DataOk c (beginExchange c s) :=
  data_same rfl h

theorem data_tick {c : Config} {s : State} (h : DataOk c s) (elapsed : Nat) :
    DataOk c (tick c s elapsed) := by
  unfold tick
  dsimp only
  repeat' split
  all_goals first
    | exact data_disconnect _ _ _
    | exact data_begin (data_same rfl h)
    | exact data_same rfl h

theorem data_transmitted {c : Config} {s : State} (h : DataOk c s) (epoch bytes : Nat) :
    DataOk c (transmitted c s epoch bytes) := by
  unfold transmitted
  dsimp only
  repeat' split
  all_goals first
    | exact data_begin (data_same rfl h)
    | exact data_same rfl h

/-- RFC 4254 section 5.2: data enters the service queue sendable. -/
theorem data_sendData {c : Config} {s : State} (h : DataOk c s) (ch : Channel)
    (kind : Option UInt32) (bytes : Bytes)
    (valid : c.codec.messageSendValid (match kind with
      | none => .channelData ch.peer bytes | some k => .channelExtendedData ch.peer k bytes) = true) :
    DataOk c (sendData s ch kind bytes) := by
  intro m hm hd
  simp only [sendData, putChannel_ready, List.mem_append, List.mem_singleton] at hm
  rcases hm with hm | rfl
  · exact h m hm hd
  · exact valid

/-- Owner decision 7: the rest of cut data stays sendable. -/
theorem data_split {c : Config} (valid : c.Valid) {s : State} (h : DataOk c s)
    {peer : UInt32} {kind : Option UInt32} {bytes : Bytes} {tail : List Message}
    (head : s.ready = dataMsg peer kind bytes :: tail) (n : Nat) (pos : 0 < n)
    (inside : n < bytes.length) (m : Message) :
    DataOk c (emit { s with ready := dataMsg peer kind (bytes.drop n) :: tail } m) := by
  have whole : c.codec.messageSendValid (dataMsg peer kind bytes) = true :=
    h _ (by rw [head]; exact List.mem_cons_self) (by cases kind <;> rfl)
  intro x hx hd
  simp only [emit, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact (valid.cut_valid whole n pos inside).2
  · exact h x (by rw [head]; exact List.mem_cons_of_mem _ hx) hd

theorem step_data {c : Config} (valid : c.Valid) {s t : State} {i : Input}
    (step : EngineStep c s i t) (h : DataOk c s) : DataOk c t := by
  cases step
  case transportLost => exact data_stop _ _ _
  case receive => exact data_receive h _
  case process => exact (svc_process _ _).data h
  case rekey => exact data_begin h
  case flushTransport => exact data_flushTransport h
  case flushService => exact data_flushService h
  case transmitted => exact data_transmitted h _ _
  case tick => exact data_tick h _
  case answerOpen => exact (svc_answerOpen _ _ _ _ _).data h
  case answerGlobal => exact (svc_answerGlobal _ _ _ _).data h
  case answerRequest => exact (svc_answerRequest _ _ _ _).data h
  case openLocal => exact (svc_openLocal _ _ _ _).data h
  case channelRequest => exact (svc_localRequest _ _ _ _ _).data h
  case sendData valid' _ => exact data_sendData h _ _ _ valid'
  case closeChannel => exact (svc_closeChannel _ _).data h
  case closeAfterExit => exact (svc_closeChannel _ _).data h
  case read => exact (svc_readData _ _ _).data h
  case programExit => exact (svc_reportExit _ _ _).data h
  case splitData head _ _ _ cut _ _ =>
    exact data_split valid h head _
      (Nat.lt_of_lt_of_le (by decide) (valid.split_fits _ 0 none []).2) cut _
  all_goals first
    | exact data_disconnect _ _ _
    | exact data_same rfl h
    | exact Svc.data (s := s) (by svc_fields) h

theorem transition_data {c : Config} {s t : State} {i : Input} {o : Observation}
    (step : Transition c s i o t) (h : DataOk c s) : DataOk c t := by
  cases step with
  | step _ _ valid hs => exact step_data valid hs h
  | refused => exact h
  | emptyTransport => exact h
  | emptyNotice => exact h
  | silentFailure _ _ _ _ _ _ valid hs =>
    have base := step_data valid hs h
    exact data_same rfl base

theorem initial_data (c : Config) : DataOk c (initial c) := by
  simp [DataOk, initial]

/-- In every reachable state every data message in the service queue may be
sent. -/
theorem reachable_data {c : Config} {s : State}
    (reachable : Capacity.Steps c (initial c) s) : DataOk c s := by
  induction reachable with
  | refl => exact initial_data c
  | tail _ edge ih =>
    obtain ⟨i, o, step⟩ := edge
    exact transition_data step ih

/-- RFC 4254 section 5.2, RFC 4253 section 6.1 (owner decision 7): in a
reachable state whose service queue starts with data, when the send
conditions hold, `flushService` is enabled: the data is sent whole
(`EngineStep.flushService`) or its `splitCut` prefix is (`splitData`), or,
with only the last sequence number under the current keys left, the
connection ends (`serviceKeysSpent`). -/
theorem data_head_moves {c : Config} (valid : c.Valid) {s : State}
    (reachable : Capacity.Steps c (initial c) s) {peer : UInt32} {kind : Option UInt32}
    {bytes : Bytes} {tail : List Message} (head : s.ready = dataMsg peer kind bytes :: tail)
    (live : s.closed = false) (room : outputRoom c s) (notices : noticeRoom c s)
    (accounted : s.unaccounted = none) (allowed : maySendService s = true) :
    ∃ t, EngineStep c s .flushService t := by
  have ok : c.codec.messageSendValid (dataMsg peer kind bytes) = true :=
    reachable_data reachable _ (by rw [head]; exact List.mem_cons_self) (by cases kind <;> rfl)
  cases fresh : keysSpent s
  case true => exact ⟨_, .serviceKeysSpent s _ tail live head fresh⟩
  cases fits : c.codec.sendFits s.sendMaterial (dataMsg peer kind bytes)
  · exact ⟨_, .splitData s peer bytes tail kind live room notices accounted head fresh allowed
      (.inr fits) (valid.cut_lt _ _ _ _ fits)
      (valid.cut_valid ok _ (Nat.lt_of_lt_of_le (by decide) (valid.split_fits _ 0 none []).2)
        (valid.cut_lt _ _ _ _ fits)).1
      (valid.split_fits _ _ _ _).1⟩
  · exact ⟨_, .flushService s _ tail live room notices accounted head fresh allowed ok fits⟩

end SshSpec.Memory

#print axioms SshSpec.Memory.reachable_data
#print axioms SshSpec.Memory.data_head_moves
