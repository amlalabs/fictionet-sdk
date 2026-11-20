import SshChannelCapacity

/-! # A wait on a full buffer ends in every conforming run

RFC 4254 sections 5.2 and 6.6. `EngineStep.process` waits while the oldest
packet is data for a channel that already holds `bufferLimit` segments
(`bufferFull`). `ConformingRun` makes reading buffered data mandatory work
(`Work.read`), discharged only by a read that is not refused.

`full_wait_ends`: from any state of a conforming run where `process` waits
on a full buffer, the run reaches a state where the buffer is no longer full
or the connection is closed, provided the application keeps draining its
notices (`NoticesDrain`: notice room recurs). A read needs room for its
`.data` notice, so without draining no read is possible; draining outputs is
the environment's duty, as `ConformingRun`'s comment states.

The proof: while the wait lasts, no packet is processed, so the head of the
inbox and its channel number stay fixed. The largest number of buffered
octets held by a channel with that number never grows (only `process`
appends data), and every read of that channel shrinks it. Fairness gives a
read of that channel after any point, so it would shrink forever. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace SshSpec.ReadRelease

open Ssh SshSpec SshSpec.Memory SshSpec.Channels SshSpec.Capacity.Channels

/-! ## Buffered octets per channel number -/

/-- Octets held in a channel's received segments. -/
def octets (ch : Channel) : Nat := (ch.buffered.map (fun seg => seg.2.length)).sum

/-- The most octets any channel numbered `id` holds. -/
def most (l : List Channel) (id : UInt32) : Nat :=
  l.foldr (fun x acc => if x.localId = id then max (octets x) acc else acc) 0

theorem le_most {l : List Channel} {id : UInt32} {x : Channel} (mem : x ∈ l)
    (hid : x.localId = id) : octets x ≤ most l id := by
  induction l with
  | nil => cases mem
  | cons y rest ih =>
    simp only [most, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp mem with rfl | tail
    · simp only [hid, ↓reduceIte]; exact Nat.le_max_left _ _
    · have := ih tail
      split <;> omega

theorem most_le {l : List Channel} {id : UInt32} {bound : Nat}
    (h : ∀ x ∈ l, x.localId = id → octets x ≤ bound) : most l id ≤ bound := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons y rest ih =>
    simp only [most, List.foldr_cons] at ih ⊢
    have rest' := ih (fun x mem => h x (List.mem_cons_of_mem _ mem))
    split
    · rename_i hid
      have := h y List.mem_cons_self hid
      omega
    · exact rest'

/-- Every channel of `l'` holds nothing, or holds exactly what a channel of
`l` with the same number holds. -/
def Covered (l l' : List Channel) : Prop :=
  ∀ x ∈ l', x.buffered = [] ∨ ∃ y ∈ l, y.localId = x.localId ∧ y.buffered = x.buffered

theorem Covered.refl (l : List Channel) : Covered l l :=
  fun x mem => Or.inr ⟨x, mem, rfl, rfl⟩

theorem Covered.trans {l₁ l₂ l₃ : List Channel} (a : Covered l₁ l₂) (b : Covered l₂ l₃) :
    Covered l₁ l₃ := by
  intro x mem
  rcases b x mem with empty | ⟨y, ymem, yid, ybuf⟩
  · exact Or.inl empty
  · rcases a y ymem with empty | ⟨z, zmem, zid, zbuf⟩
    · exact Or.inl (ybuf ▸ empty)
    · exact Or.inr ⟨z, zmem, zid.trans yid, zbuf.trans ybuf⟩

theorem Covered.most {l l' : List Channel} (h : Covered l l') (id : UInt32) :
    SshSpec.ReadRelease.most l' id ≤ SshSpec.ReadRelease.most l id := by
  apply most_le
  intro x mem hid
  rcases h x mem with empty | ⟨y, ymem, yid, ybuf⟩
  · simp [octets, empty]
  · have := le_most ymem (yid.trans hid)
    simp only [octets] at this ⊢
    rw [← ybuf]; exact this

theorem covered_put {s : State} {ch ch' : Channel} (mem : ch ∈ s.channels)
    (same : ch'.localId = ch.localId) (buf : ch'.buffered = ch.buffered) :
    Covered s.channels (putChannel s ch').channels := by
  intro x xmem
  rcases mem_putChannel xmem with rfl | old
  · exact Or.inr ⟨ch, mem, same.symm, buf.symm⟩
  · exact Or.inr ⟨x, old, rfl, rfl⟩

/-- The same, for a state whose channels are those of `s`. -/
theorem put_from {s u : State} {ch ch' : Channel} (mem : ch ∈ s.channels)
    (channels : u.channels = s.channels) (same : ch'.localId = ch.localId)
    (buf : ch'.buffered = ch.buffered) : Covered s.channels (putChannel u ch').channels := by
  have := covered_put (s := u) (channels ▸ mem) same buf
  rw [channels] at this
  exact this

theorem mem_put_self {s : State} {ch ch' : Channel} (mem : ch ∈ s.channels)
    (same : ch'.localId = ch.localId) : ch' ∈ (putChannel s ch').channels := by
  simp only [putChannel, List.mem_map]
  exact ⟨ch, mem, by simp only [same.symm, ↓reduceIte]⟩

theorem covered_append {l : List Channel} {n : Channel} (empty : n.buffered = []) :
    Covered l (l ++ [n]) := by
  intro x mem
  rcases List.mem_append.mp mem with old | new
  · exact Or.inr ⟨x, old, rfl, rfl⟩
  · simp only [List.mem_singleton] at new
    subst new
    exact Or.inl empty

theorem covered_filter (l : List Channel) (p : Channel → Bool) : Covered l (l.filter p) :=
  fun x mem => Or.inr ⟨x, List.mem_of_mem_filter mem, rfl, rfl⟩

/-! ## Steps that neither process nor read

`Steady s t`: `t` is closed, or its inbox extends that of `s` and its
channels are covered by those of `s`. -/

def Steady (s t : State) : Prop :=
  t.closed = true ∨ ((∃ more, t.inbox = s.inbox ++ more) ∧ Covered s.channels t.channels)

theorem Steady.of_same {s t : State} (inbox : t.inbox = s.inbox) (channels : t.channels = s.channels) :
    Steady s t :=
  Or.inr ⟨⟨[], by simp [inbox]⟩, channels ▸ Covered.refl _⟩

theorem Steady.of_cover {s t : State} (inbox : t.inbox = s.inbox)
    (channels : Covered s.channels t.channels) : Steady s t :=
  Or.inr ⟨⟨[], by simp [inbox]⟩, channels⟩

theorem Steady.closed {s t : State} (h : t.closed = true) : Steady s t := Or.inl h

/-- A prefix update that keeps the inbox and the channels, then a steady step. -/
theorem Steady.after {s u t : State} (inbox : u.inbox = s.inbox) (channels : u.channels = s.channels)
    (h : Steady u t) : Steady s t := by
  rw [Steady, ← inbox, ← channels]; exact h

/-- Proves `Steady s (f ..)` for a function built from record updates and the
closing helpers: split each branch, then close it as closed or unchanged. -/
macro "steady_same" : tactic => `(tactic| (unfold Steady; repeat' first
  | (left; simp; done)
  | (right; refine ⟨⟨[], ?_⟩, ?_⟩ <;> (first | (simp [beginExchange]; done) | exact Covered.refl _ | (simp only [finishExchange_channels, beginExchange_channels]; exact Covered.refl _)))
  | split
  | dsimp only))

theorem receiveDh_steady (c : Config) (s : State) (e : Int) : Steady s (receiveDh c s e) := by
  unfold receiveDh; steady_same

theorem beginExchange_steady (c : Config) (s : State) : Steady s (beginExchange c s) :=
  Steady.of_same rfl rfl

theorem receiveKexinit_steady (c : Config) (s : State) (k : KexInit) (payload : Bytes) :
    Steady s (receiveKexinit c s k payload) := by
  have same : (if s.exchange.isNone then beginExchange c s else s).inbox = s.inbox ∧
      (if s.exchange.isNone then beginExchange c s else s).channels = s.channels := by
    split <;> exact ⟨rfl, rfl⟩
  unfold receiveKexinit
  dsimp only
  generalize (if s.exchange.isNone then beginExchange c s else s) = u at same ⊢
  have second : (firstKexinitRefused u k).2.inbox = u.inbox ∧
      (firstKexinitRefused u k).2.channels = u.channels := ⟨by simp, by simp⟩
  generalize firstKexinitRefused u k = f at second ⊢
  obtain ⟨r, v⟩ := f
  apply Steady.after (second.1.trans same.1) (second.2.trans same.2)
  steady_same

theorem receiveNewkeys_steady (s : State) : Steady s (receiveNewkeys s) := by
  unfold receiveNewkeys; steady_same

theorem receiveMessage_steady (c : Config) (s : State) (p : Received) (seq : UInt32)
    (e : ExtInfo) : Steady s (receiveMessage c s p seq e) := by
  rcases p with ⟨m, payload⟩
  cases m <;> simp only [receiveMessage]
  all_goals first
    | exact receiveKexinit_steady c s _ payload
    | exact receiveDh_steady c s _
    | exact receiveNewkeys_steady s
    | exact Steady.closed rfl
    | exact Steady.of_same rfl rfl
    | (split <;> exact Steady.of_same rfl rfl)
    | exact Or.inr ⟨⟨_, rfl⟩, Covered.refl _⟩

/-- RFC 4253 sections 6-7, 11: receiving appends to the inbox or not at all. -/
theorem receive_steady (c : Config) (s : State) (p : Received) :
    Steady s (SshSpec.receive c s p) := by
  have packet : Steady s (receivePacket c s p) := by
    apply receivePacket_cases c s p (Steady s)
    · exact Steady.closed (by unfold disconnect; split <;> rfl)
    · intro _ _ _; exact Steady.of_same rfl rfl
    · exact Steady.after rfl rfl (receiveMessage_steady _ _ _ _ _)
  rw [SshSpec.receive]
  rcases packet with closed | ⟨⟨more, hin⟩, cov⟩
  · exact Steady.closed (by simpa using closed)
  · exact Or.inr ⟨⟨more, by simpa using hin⟩, by simpa using cov⟩

/-- Sending keeps the inbox; it marks channels (CLOSE sent, confirmation,
X11 grants) without touching their buffers. -/
theorem sentEffects_steady (c : Config) (s : State) (m : Message) :
    Steady s (sentEffects c s m) := by
  cases m
  case kexinit k =>
    simp only [sentEffects]
    split
    · exact Steady.of_same rfl rfl
    · exact Steady.after rfl rfl (receiveDh_steady _ _ _)
  case channelRequest peer reply r =>
    simp only [sentEffects]
    split
    · exact Steady.of_same rfl rfl
    · rename_i ch found
      have mem := List.mem_of_find?_eq_some found
      repeat' first
        | exact Steady.of_cover rfl (put_from mem rfl rfl rfl)
        | exact Steady.of_same rfl rfl
        | split
  case channelClose peer =>
    simp only [sentEffects]
    split
    · exact Steady.of_same rfl rfl
    · rename_i ch found
      exact Steady.of_cover rfl (covered_put (List.mem_of_find?_eq_some found) rfl rfl)
  case channelOpenConfirmation peer id window maxPacket data =>
    simp only [sentEffects]
    split
    · exact Steady.of_same rfl rfl
    · rename_i ch found
      split
      · exact Steady.of_cover rfl (covered_put (channel_mem found) rfl rfl)
      · exact Steady.of_same rfl rfl
  all_goals simp only [sentEffects]
  all_goals steady_same

theorem flushTransport_steady (c : Config) (s : State) : Steady s (flushTransport c s) := by
  unfold flushTransport
  split
  · exact Steady.of_same rfl rfl
  · exact Steady.after rfl rfl (sentEffects_steady _ _ _)

theorem flushService_steady (c : Config) (s : State) : Steady s (flushService c s) := by
  unfold flushService
  split
  · exact Steady.of_same rfl rfl
  · exact Steady.after rfl rfl (sentEffects_steady _ _ _)

theorem tick_steady (c : Config) (s : State) (elapsed : Nat) : Steady s (tick c s elapsed) := by
  unfold tick; steady_same

theorem transmitted_steady (c : Config) (s : State) (epoch bytes : Nat) :
    Steady s (transmitted c s epoch bytes) := by
  unfold transmitted; steady_same

theorem answerOpen_steady (c : Config) (s : State) (o : Opening) (accepted : Bool) (reason : UInt32) :
    Steady s (answerOpen c s o accepted reason) := by
  unfold answerOpen
  split
  · exact Steady.of_same rfl rfl
  · dsimp only
    split
    · exact Steady.of_cover rfl (covered_append rfl)
    · exact Steady.of_same rfl rfl

theorem answerGlobal_steady (c : Config) (s : State) (accepted : Bool) (allocated : UInt32) :
    Steady s (answerGlobal c s accepted allocated) := by
  unfold answerGlobal
  split
  · exact Steady.of_same rfl rfl
  · rename_i q tail _
    dsimp only
    have same := (forwardResult_same c { s with globalIn := tail } q accepted allocated).1
    have inbox : (forwardResult c { s with globalIn := tail } q accepted allocated).1.inbox = s.inbox := by
      unfold forwardResult; repeat' first | rfl | split | dsimp only
    generalize forwardResult c { s with globalIn := tail } q accepted allocated = result at same inbox ⊢
    obtain ⟨u, ok, data⟩ := result
    exact Steady.of_same inbox same

theorem applyRequest_covered (c : Config) {s u : State} (ch : Channel) (r : ChanReq)
    (mem : ch ∈ s.channels) (inbox : u.inbox = s.inbox) (channels : u.channels = s.channels) :
    (applyRequest c u ch r).inbox = s.inbox ∧ Covered s.channels (applyRequest c u ch r).channels := by
  have mem' : ch ∈ u.channels := channels ▸ mem
  have first := covered_put (ch' := { ch with started := ch.started || Ssh.isProgramReq r }) mem' rfl rfl
  have self := mem_put_self (ch' := { ch with started := ch.started || Ssh.isProgramReq r }) mem' rfl
  rw [channels] at first
  cases r
  all_goals simp only [applyRequest]
  all_goals first
    | exact ⟨inbox, first⟩
    | exact ⟨inbox, first.trans (covered_put self rfl rfl)⟩

theorem applyRequest_ready (c : Config) {s : State} (ch : Channel) (r : ChanReq)
    (mem : ch ∈ s.channels) (u : State) (inbox : u.inbox = s.inbox)
    (channels : u.channels = s.channels) (ready : List Message) :
    Steady s { applyRequest c u ch r with ready := ready } :=
  Steady.of_cover (applyRequest_covered c ch r mem inbox channels).1
    (applyRequest_covered c ch r mem inbox channels).2

theorem answerRequest_steady (c : Config) (s : State) (ch : Channel) (accepted : Bool)
    (mem : ch ∈ s.channels) : Steady s (answerRequest c s ch accepted) := by
  unfold answerRequest
  split
  · exact Steady.of_same rfl rfl
  · rename_i q tail _
    dsimp only
    split
    · exact applyRequest_ready c ch q.request mem
        ({ s with requestsIn := fun x => if x = ch.localId then tail else s.requestsIn x } : State)
        rfl rfl _
    · exact Steady.of_same rfl rfl

theorem openLocal_steady (c : Config) (s : State) (id : UInt32) (kind : ChanType) :
    Steady s (openLocal c s id kind) := by
  unfold openLocal
  dsimp only
  split
  · rename_i ch found
    exact Steady.of_cover rfl (covered_put (x11Grant_mem found) rfl rfl)
  · exact Steady.of_same rfl rfl

theorem closeChannel_steady (s : State) (ch : Channel) (mem : ch ∈ s.channels) :
    Steady s (closeChannel s ch) :=
  Steady.of_cover rfl (covered_put mem rfl rfl)

theorem localRequest_steady (c : Config) (s : State) (ch : Channel) (reply : Bool) (r : ChanReq) :
    Steady s (localRequest c s ch reply r) := by
  unfold localRequest; dsimp only; split <;> exact Steady.of_same rfl rfl

/-- Every step other than processing a packet and reading is steady. -/
theorem step_steady {c : Config} {s t : State} {i : Input} (step : EngineStep c s i t)
    (full : bufferFull c s = true) (notRead : ∀ id n, i ≠ .read id n) : Steady s t := by
  cases step
  case process buffers _ => rw [buffers] at full; cases full
  case read => exact absurd rfl (notRead _ _)
  case receive => exact receive_steady _ _ _
  case flushTransport => exact flushTransport_steady _ _
  case flushService => exact flushService_steady _ _
  case transmitted => exact transmitted_steady _ _ _ _
  case tick => exact tick_steady _ _ _
  case rekey => exact beginExchange_steady _ _
  case answerOpen => exact answerOpen_steady _ _ _ _ _
  case answerGlobal => exact answerGlobal_steady _ _ _ _
  case answerRequest known _ _ => exact answerRequest_steady _ _ _ _ (channel_mem known)
  case openLocal => exact openLocal_steady _ _ _ _
  case channelRequest => exact localRequest_steady _ _ _ _ _
  case closeChannel known _ => exact closeChannel_steady _ _ (channel_mem known)
  case closeAfterExit known _ _ => exact closeChannel_steady _ _ (channel_mem known)
  case sendData known _ _ _ _ _ _ =>
    exact Steady.of_cover rfl (covered_put (channel_mem known) rfl rfl)
  case endOutput known _ =>
    exact Steady.of_cover rfl (covered_put (channel_mem known) rfl rfl)
  case grantWindow known _ _ =>
    exact Steady.of_cover rfl (covered_put (channel_mem known) rfl rfl)
  case deliverEof known _ _ _ =>
    exact Steady.of_cover rfl (covered_put (channel_mem known) rfl rfl)
  case programExit known _ _ _ _ _ _ =>
    exact Steady.of_cover rfl (covered_put (channel_mem known) rfl rfl)
  case retire => exact Steady.of_cover rfl (covered_filter _ _)
  case transportLostClosed closed => exact Steady.closed closed
  all_goals first
    | (apply Steady.closed; simp; done)
    | exact Steady.of_same rfl rfl

/-! ## Reads -/

/-- A read of channel `id` takes `n > 0` octets from every channel numbered
`id`, and changes no other channel. -/
theorem read_most {c : Config} {s t : State} {id : UInt32} {n : Nat}
    (step : EngineStep c s (.read id n) t) :
    t.inbox = s.inbox ∧ t.closed = s.closed ∧ most t.channels id + 1 ≤ most s.channels id := by
  cases step with
  | read ch _ kind bytes tail _ known head length =>
    have mem := channel_mem known
    have before := le_most mem rfl
    have total : octets ch = bytes.length + octets { ch with buffered := tail } := by
      simp [octets, head]
    refine ⟨by unfold readData; rw [head]; rfl, by unfold readData; rw [head]; rfl, ?_⟩
    have after : most (readData s ch n).channels ch.localId + n ≤ octets ch := by
      have bound : ∀ x ∈ (readData s ch n).channels, x.localId = ch.localId →
          octets x + n ≤ octets ch := by
        intro x xmem hid
        unfold readData at xmem
        rw [head] at xmem
        simp only [putChannel, List.mem_map] at xmem
        obtain ⟨old, _, eq⟩ := xmem
        split at eq
        · subst eq
          split
          · rw [total]; simp [octets]; omega
          · rename_i part
            rw [total]
            simp only [octets, List.map_cons, List.sum_cons, List.length_drop]
            simp only [octets] at total
            omega
        · rename_i ne
          subst eq
          exact absurd hid ne
      have := most_le (l := (readData s ch n).channels) (id := ch.localId)
        (bound := octets ch - n) (fun x xmem hid => by have := bound x xmem hid; omega)
      have pos : n ≤ octets ch := by rw [total]; omega
      omega
    omega

/-! ## The wait ends -/

/-- The application keeps draining its notices: room for a notice recurs. -/
def NoticesDrain (c : Config) (states : Nat → State) : Prop :=
  ∀ after, ∃ n, after ≤ n ∧ noticeRoom c (states n)

theorem run_steps {c : Config} {states : Nat → State} {inputs : Nat → Input}
    {observations : Nat → Observation} (run : Run c states inputs observations) (n : Nat) :
    Capacity.Steps c (initial c) (states n) := by
  induction n with
  | zero => rw [run.1]; exact Relation.ReflTransGen.refl
  | succ k ih => exact ih.tail ⟨_, _, run.2 k⟩

/-- One transition while the wait lasts: a read of `id` shrinks `most id`,
any other transition keeps the inbox head and does not grow `most`. -/
theorem waiting_transition {c : Config} {s t : State} {i : Input} {o : Observation}
    (tr : Transition c s i o t) (full : bufferFull c s = true) (live : t.closed = false) :
    (∃ more, t.inbox = s.inbox ++ more) ∧ (∀ id, most t.channels id ≤ most s.channels id) ∧
      (∀ id n, i = .read id n → o ≠ .refused → most t.channels id + 1 ≤ most s.channels id) := by
  cases tr with
  | refused => exact ⟨⟨[], by simp⟩, fun _ => Nat.le_refl _, fun _ _ _ ne => absurd rfl ne⟩
  | emptyTransport => exact ⟨⟨[], by simp⟩, fun _ => Nat.le_refl _, fun _ _ h => by cases h⟩
  | emptyNotice => exact ⟨⟨[], by simp⟩, fun _ => Nat.le_refl _, fun _ _ h => by cases h⟩
  | silentFailure _ _ _ _ _ _ _ _ _ closed =>
    simp [closed] at live
  | step _ _ _ st =>
    by_cases isRead : ∃ id n, i = .read id n
    · obtain ⟨id, n, rfl⟩ := isRead
      obtain ⟨inbox, _, shrink⟩ := read_most st
      refine ⟨⟨[], by simp [inbox]⟩, fun other => ?_, fun id' n' eq _ => ?_⟩
      · by_cases same : other = id
        · subst same; omega
        · cases st with
          | read ch _ kind bytes tail _ known head length =>
            apply most_le
            intro x xmem hid
            unfold readData at xmem
            rw [head] at xmem
            simp only [putChannel, List.mem_map] at xmem
            obtain ⟨old, oldmem, eq⟩ := xmem
            split at eq
            · subst eq; exact (same hid.symm).elim
            · subst eq; exact le_most oldmem hid
      · cases eq; exact shrink
    · have notRead : ∀ id n, i ≠ .read id n := fun id n h => isRead ⟨id, n, h⟩
      rcases step_steady st full notRead with closed | ⟨inbox, cover⟩
      · rw [closed] at live; cases live
      · exact ⟨inbox, fun id => cover.most id, fun id n h => absurd h (notRead id n)⟩

/-- The channel a data message is for. -/
def dataChannel : Message → Option UInt32
  | .channelData id _ => some id
  | .channelExtendedData id _ _ => some id
  | _ => none

/-- A full buffer names the head packet's channel, which holds at least
`bufferLimit` segments. -/
theorem full_head {c : Config} {s : State} {p : Inbound} {tail : List Inbound}
    (full : bufferFull c s = true) (head : s.inbox = p :: tail) :
    ∃ id, dataChannel p.packet.message = some id ∧ ∃ ch, channel s id = some ch ∧
      c.bufferLimit ≤ ch.buffered.length := by
  unfold bufferFull at full
  rw [head] at full
  simp only [Bool.and_eq_true] at full
  obtain ⟨_, kind⟩ := full
  cases hm : p.packet.message with
  | channelData id data =>
    rw [hm] at kind
    cases hc : channel s id with
    | none => simp [hc] at kind
    | some ch =>
      simp only [hc, Bool.and_eq_true, decide_eq_true_eq] at kind
      exact ⟨id, by simp [dataChannel], ch, hc, kind.2⟩
  | channelExtendedData id code data =>
    rw [hm] at kind
    cases hc : channel s id with
    | none => simp [hc] at kind
    | some ch =>
      simp only [hc, Bool.and_eq_true, decide_eq_true_eq] at kind
      exact ⟨id, by simp [dataChannel], ch, hc, kind.2⟩
  | _ => rw [hm] at kind; simp at kind

/-- RFC 4254 sections 5.2 and 6.6: in a conforming run whose application
drains its notices, a wait of `process` on a full buffer ends: some later
state has `bufferFull` false or is closed. -/
theorem full_wait_ends {c : Config} {states : Nat → State} {inputs : Nat → Input}
    {observations : Nat → Observation} (valid : c.Valid)
    (run : ConformingRun c states inputs observations) (drain : NoticesDrain c states)
    (start : Nat) (full : bufferFull c (states start) = true) :
    ∃ n, start ≤ n ∧ (bufferFull c (states n) = false ∨ (states n).closed = true) := by
  apply Classical.byContradiction
  intro never
  have waiting : ∀ n, start ≤ n → bufferFull c (states n) = true ∧ (states n).closed = false := by
    intro n le
    refine ⟨?_, ?_⟩
    · cases h : bufferFull c (states n)
      · exact absurd ⟨n, le, Or.inl h⟩ never
      · rfl
    · cases h : (states n).closed
      · rfl
      · exact absurd ⟨n, le, Or.inr h⟩ never
  -- the head of the inbox at `start`
  obtain ⟨p, tail, head⟩ : ∃ p tail, (states start).inbox = p :: tail := by
    cases h : (states start).inbox with
    | nil => simp [bufferFull, h] at full
    | cons p tail => exact ⟨p, tail, rfl⟩
  have keeps : ∀ k, ∃ more, (states (start + k)).inbox = (states start).inbox ++ more := by
    intro k
    induction k with
    | zero => exact ⟨[], by simp⟩
    | succ k ih =>
      obtain ⟨more, hm⟩ := ih
      have w := waiting (start + k) (by omega)
      have w' := waiting (start + k + 1) (by omega)
      obtain ⟨⟨more', hm'⟩, _, _⟩ := waiting_transition (run.1.2 (start + k)) w.1 w'.2
      exact ⟨more ++ more', by rw [show start + (k + 1) = start + k + 1 by omega, hm', hm,
        List.append_assoc]⟩
  -- the channel the head packet is for
  obtain ⟨id, hid, _⟩ := full_head full head
  have headId : ∀ n, start ≤ n → ∃ ch, channel (states n) id = some ch ∧
      c.bufferLimit ≤ ch.buffered.length := by
    intro n le
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
    obtain ⟨more, hm⟩ := keeps k
    rw [head, List.cons_append] at hm
    obtain ⟨id', hid', found⟩ := full_head (waiting (start + k) le).1 hm
    rw [hid] at hid'
    cases hid'
    exact found
  have positive : 0 < c.bufferLimit := valid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- read `id` is enabled whenever there is notice room
  have enabled : ∀ n, start ≤ n → noticeRoom c (states n) →
      workEnabled c (states n) (.read id) := by
    intro n le room
    obtain ⟨ch, known, len⟩ := headId n le
    have inv := reachable_inv (run_steps run.1 n)
    have seg := seg_of_channel inv known
    obtain ⟨⟨kind, bytes⟩, rest, hb⟩ : ∃ x rest, ch.buffered = x :: rest := by
      cases h : ch.buffered with
      | nil => rw [h] at len; simp at len; omega
      | cons x rest => exact ⟨x, rest, rfl⟩
    have nonempty : bytes ≠ [] := seg.2 (kind, bytes) (by rw [hb]; exact List.mem_cons_self)
    have hidc : ch.localId = id := by simpa using List.find?_some known
    unfold workEnabled
    refine ⟨fun h => (by cases h), Input.read id bytes.length, readData (states n) ch bytes.length, rfl, ?_⟩
    have known' : channel (states n) ch.localId = some ch := by rw [hidc]; exact known
    have := EngineStep.read (c := c) (states n) ch bytes.length kind bytes rest room known' hb
      ⟨List.length_pos_iff.mpr nonempty, Nat.le_refl _⟩
    rw [hidc] at this
    exact this
  -- `most id` never grows from `start` on
  have mono : ∀ a b, start ≤ a → a ≤ b →
      most (states b).channels id ≤ most (states a).channels id := by
    intro a b sa ab
    induction ab with
    | refl => exact Nat.le_refl _
    | @step k ak ih =>
      have hk : a ≤ k := ak
      have w := waiting k (by omega)
      have w' := waiting (k + 1) (by omega)
      obtain ⟨_, grows, _⟩ := waiting_transition (run.1.2 k) w.1 w'.2
      exact (grows id).trans ih
  -- after any point a read of `id` happens and shrinks `most id`
  have shrinks : ∀ a, start ≤ a → ∃ b, a < b ∧
      most (states b).channels id + 1 ≤ most (states a).channels id := by
    intro a sa
    obtain ⟨m, am, work, accepted⟩ := run.2 (.read id) a (fun after => by
      obtain ⟨n, le, room⟩ := drain (max after a)
      exact ⟨n, by omega, by omega, enabled n (by omega) room⟩)
    obtain ⟨k, isRead⟩ : ∃ k, inputs m = Input.read id k := by
      cases h : inputs m <;> rw [h] at work <;> simp [workOf] at work
      exact ⟨_, by rw [work]⟩
    have w := waiting m (by omega)
    have w' := waiting (m + 1) (by omega)
    obtain ⟨_, _, read⟩ := waiting_transition (run.1.2 m) w.1 w'.2
    have shrink := read id k isRead accepted
    have before := mono a m sa am
    exact ⟨m + 1, by omega, by omega⟩
  -- so `most id` would shrink below zero
  have descend : ∀ j, ∃ b, start ≤ b ∧ most (states b).channels id + j ≤
      most (states start).channels id := by
    intro j
    induction j with
    | zero => exact ⟨start, Nat.le_refl _, by omega⟩
    | succ j ih =>
      obtain ⟨b, sb, hb⟩ := ih
      obtain ⟨b', bb, hb'⟩ := shrinks b sb
      exact ⟨b', by omega, by omega⟩
  obtain ⟨b, _, hb⟩ := descend (most (states start).channels id + 1)
  omega

end SshSpec.ReadRelease

#print axioms SshSpec.ReadRelease.full_wait_ends
