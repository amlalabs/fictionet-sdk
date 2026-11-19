import QuicConnEngineSpec
import QuicConnProtocol
import TlsQuicInterface
import TlsQuicServiceExample
import TlsGrammarPrefix
import TlsHandshakeFraming

/-! # TLS inside the QUIC connection (RFC 9001)

The TLS engine states what it provides to QUIC in
engines/tls/verification/TlsQuicInterface.lean: four encryption levels, the
level of every handshake message, the secrets of each level, and the
obligations of a QUIC mode (`TlsEngine.QuicTlsService`). This file states
and proves the connection's side of that interface over its runs, and the
agreement of the two sides (spec done check 3).

| RFC 9001 | Requirement | Theorem |
| --- | --- | --- |
| 4 | Three packet number spaces carry the four levels; CRYPTO is never at 0-RTT | `levelOf`, `space?`, `space?_levelOf`, `levelOf_ne_zeroRtt` |
| 4.1.3 | TLS bytes go out in CRYPTO frames of their own level, at their own offsets | `run_send_stream`, `crypto_frames_carry_tls` |
| 4.1.3 | Received CRYPTO bytes reach TLS once, in order, at the level of the packet that carried them | `run_receive_stream`, `deliveries_in_order`, `delivered_from_peer` |
| 4.1.3 | Data past the end at an old level, or left unread at a key change, is PROTOCOL_VIOLATION; a TLS alert closes | `readSecret_unread_closes`, `writeSecret_unread_closes`, `alert_closes` |
| 4.1.4 | Handshake and 1-RTT keys come only from TLS, per level and direction | `step_readKeys_from_tls`, `step_writeKeys_from_tls` |
| 4.9, 4.9.1, 4.9.2 | Discarded keys never return; Initial is discarded on Handshake use; Handshake on confirmation | `run_discarded_keys`, `client_handshake_send_discards_initial`, `server_handshake_receive_discards_initial`, `run_confirmed_discards_handshake` |
| 8.2 | Transport parameters go to TLS once; completion needs the peer's; their absence closes with 0x16d | `configure_hands_parameters`, `established_has_parameters`, `missing_parameters_closes` |
| 8.1 | Completion carries the application protocol a completed TLS state selected, not any name the configuration accepts | `CompletesFrom`, `service_protocol`, `established_protocol`, `other_protocol_unfit` |
| 8.2; 9000 18 | The peer parameters the connection takes are the reading of the quic_transport_parameters extension data of a peer message TLS took | `ParametersFrom`, `PeerExtensions`, `service_credit`, `changed_credit_unfit`, `sample_decodes`, `sample_values`, `sample_not_double`, `UnreadableFrom`, `UnreadableOn`, `unreadable_closes`, `unreadable_parameters_unfit`, `truncated_unreadable`, `padded_unreadable`, `unreadable_step` |
| 4.1.2 | Handshake confirmed only after completion: at once at a server, on HANDSHAKE_DONE (or an acknowledged 1-RTT packet) at a client | `confirmed_after_established`, `step_confirms` |
| 8.4 | No compatibility mode: QUIC carries only handshake messages; a client's ClientHello has an empty legacy_session_id | `service_stream_splits`, `contract_no_compatibility` |
| check 3 | Every TLS output is a connection input it handles, and every connection output to TLS is a TLS input | `service_sent_space`, `service_secret_initial`, `delivered_level`, `service_sends_ok` |
-/

namespace QuicConnSpec.TlsFit

open QuicSpec

/-! ## Levels and packet number spaces -/

/-- RFC 9001 section 4 and Table 1: the encryption level of each packet
number space. 0-RTT shares the application space with 1-RTT; this
connection uses no 0-RTT (see the INTERFACE of QuicConnEngineSpec.lean). -/
def levelOf : Space → TlsEngine.Level
  | .initial => .initial
  | .handshake => .handshake
  | .application => .oneRtt

/-- RFC 9001 section 4.1.3: the packet number space that carries a level's
CRYPTO frames. "CRYPTO frames are carried in just three of these levels,
omitting the 0-RTT level." -/
def space? : TlsEngine.Level → Option Space
  | .initial => some .initial
  | .zeroRtt => none
  | .handshake => some .handshake
  | .oneRtt => some .application

theorem space?_levelOf (space : Space) : space? (levelOf space) = some space := by
  cases space <;> rfl

theorem levelOf_ne_zeroRtt (space : Space) : levelOf space ≠ .zeroRtt := by
  cases space <;> simp [levelOf]

theorem levelOf_injective {a b : Space} (h : levelOf a = levelOf b) : a = b := by
  have := congrArg space? h
  rwa [space?_levelOf, space?_levelOf, Option.some.injEq] at this

theorem levelOf_of_space? {l : TlsEngine.Level} {space : Space} (h : space? l = some space) :
    levelOf space = l := by
  cases l <;> cases space <;> simp_all [space?, levelOf]

/-! ## Closure is absorbing -/

/-- RFC 9000 section 10: a closed connection stays closed. -/
theorem run_closed_stays (run : Run) {n : Nat} (closed : (run.state n).phase = .closed) :
    (run.state (n + 1)).phase = .closed := by
  rcases run.valid n with step | ⟨_, same, _empty⟩
  · exact (closed_no_step step closed).elim
  · rw [same]; exact closed

theorem run_open_before (run : Run) {n m : Nat} (order : m ≤ n)
    (open_ : (run.state n).phase ≠ .closed) : (run.state m).phase ≠ .closed := by
  induction n, order using Nat.le_induction with
  | base => exact open_
  | succ n _ ih => exact ih (fun closed => open_ (run_closed_stays run closed))

/-- A state that is not closed takes a real step. -/
theorem run_step (run : Run) {n : Nat} (open_ : (run.state n).phase ≠ .closed) :
    Step (run.state n) (run.event n) (run.output n) (run.state (n + 1)) := by
  rcases run.valid n with step | ⟨closed, _same, _empty⟩
  · exact step
  · exact (open_ closed).elim

/-! ## The sending stream: TLS bytes in CRYPTO frames (RFC 9001 section 4.1.3) -/

theorem frame_send_stream (h : FrameStep s p f out t) :
    t.sendData = s.sendData ∧ t.sendOffset = s.sendOffset := by
  cases h <;> exact ⟨rfl, rfl⟩

theorem frames_send_stream (h : Frames s p fs (.ok out t)) :
    t.sendData = s.sendData ∧ t.sendOffset = s.sendOffset := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; exact ⟨rfl, rfl⟩
  | stop => cases result; exact ⟨rfl, rfl⟩
  | cons _ frame _ ih =>
      cases result
      obtain ⟨a, b⟩ := ih rfl
      obtain ⟨c, d⟩ := frame_send_stream frame
      exact ⟨a.trans c, b.trans d⟩
  | later => cases result
  | fail => cases result

theorem acknowledge_send_stream (s : Machine) (space : Space) (frames : List Frame) :
    (acknowledge s space frames).sendData = s.sendData ∧
    (acknowledge s space frames).sendOffset = s.sendOffset := by
  induction frames generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons frame frames ih =>
      have h := ih (acknowledgeFrame s space frame)
      cases frame <;> simpa [acknowledge, List.foldl_cons, acknowledgeFrame] using h

theorem lose_send_stream (s : Machine) (record : Sent) :
    (lose s record).sendData = s.sendData ∧ (lose s record).sendOffset = s.sendOffset := by
  unfold lose
  generalize record.frames = frames
  induction frames generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons frame frames ih =>
      have h := ih (loseFrame s frame)
      cases frame <;> simpa [List.foldl_cons, loseFrame] using h

theorem send_frames_send_stream (address : Address) (s : Machine) (frames : List Frame) :
    (frames.foldl (sendFrameState address) s).sendData = s.sendData ∧
    (frames.foldl (sendFrameState address) s).sendOffset = s.sendOffset := by
  induction frames generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons frame frames ih =>
      have h := ih (sendFrameState address s frame)
      cases frame <;> simpa [List.foldl_cons, sendFrameState] using h

theorem record_send_send_stream :
    (recordSend s space number bytes header frames).sendData = s.sendData ∧
    (recordSend s space number bytes header frames).sendOffset = s.sendOffset := by
  have base := send_frames_send_stream header.address s frames
  simp only [recordSend]
  split <;> exact base

theorem apply_generation_send_stream (s : Machine) (p : Packet) :
    (applyGeneration s p).sendData = s.sendData ∧
    (applyGeneration s p).sendOffset = s.sendOffset := by
  unfold applyGeneration
  split
  · exact ⟨rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl⟩

/-- RFC 9001 section 4.1.3: only bytes TLS hands over (`Event.write`) join a
level's sending stream. -/
theorem step_send_stream (h : Step s event out t) (notWrite : ∀ space data, event ≠ .write space data) :
    t.sendData = s.sendData ∧ t.sendOffset = s.sendOffset := by
  cases h <;> try exact ⟨rfl, rfl⟩
  case receive frames _ _ =>
    obtain ⟨a, b⟩ := frames_send_stream frames
    rw [(apply_generation_send_stream _ _).1] at a
    rw [(apply_generation_send_stream _ _).2] at b
    simp only [creditNew, observePath]
    split <;> simp [discard, recordReceive, a, b]
  case send => exact record_send_send_stream
  case acked => exact acknowledge_send_stream _ _ _
  case lost => exact lose_send_stream _ _
  case write => exact (notWrite _ _ rfl).elim

/-- The only step on bytes from TLS appends them to the level's stream. -/
theorem write_inv (h : Step s (.write level data) out t) :
    t = { s with
      sendOffset := setAt s.sendOffset level (s.sendOffset level + data.length),
      sendData := setAt s.sendData level (fun n =>
        if s.sendOffset level ≤ n then data[n - s.sendOffset level]? else s.sendData level n) } := by
  cases h; rfl

/-- The only step on a delivery to TLS moves the level's cursor. -/
theorem deliver_inv (h : Step s (.deliver space data) out t) :
    out = [.crypto space (s.crypto space).delivered data] ∧ space = s.tlsReadLevel ∧
    ∃ target, Deliver (s.crypto space) data target ∧
      t = { s with
        crypto := setAt s.crypto space target,
        readCredit := setAt s.readCredit space (s.readCredit space - data.length) } := by
  cases h with
  | deliver _ _ level delivery => exact ⟨rfl, level, _, delivery, rfl⟩

/-- RFC 9001 section 4.1.3: "When TLS provides handshake bytes to be sent,
they are appended to the handshake bytes for the current encryption level."
In every state of a run that is not closed, a space's sending stream is
exactly the bytes TLS gave the connection at that level, in order: its
length is the next offset, and the byte at each offset is the TLS byte
there (nothing beyond). -/
theorem run_send_stream (run : Run) (space : Space) :
    ∀ n, (run.state n).phase ≠ .closed →
      (run.state n).sendOffset space = (TlsSent run space n).length ∧
      ∀ i, (run.state n).sendData space i = (TlsSent run space n)[i]? := by
  intro n
  induction n with
  | zero =>
      intro _
      obtain ⟨role, aead, config, localId, original, peer, token, address, validated, _, start⟩ :=
        run.start
      rw [start]
      exact ⟨rfl, fun _ => rfl⟩
  | succ n ih =>
      intro open_
      have before := run_open_before run (Nat.le_succ n) open_
      obtain ⟨offset, data⟩ := ih before
      have step := run_step run before
      by_cases write : ∃ level bytes, run.event n = .write level bytes
      · obtain ⟨level, bytes, event⟩ := write
        rw [event] at step
        have after := write_inv step
        have sent : TlsSent run space (n + 1) =
            TlsSent run space n ++ if level = space then bytes else [] := by
          simp [TlsSent, event]
        rw [sent, after]
        by_cases same : level = space
        · subst same
          simp only [ite_true, setAt_same, List.length_append]
          refine ⟨by rw [offset], fun i => ?_⟩
          rw [List.getElem?_append]
          by_cases small : i < (TlsSent run level n).length
          · have : ¬ (run.state n).sendOffset level ≤ i := by omega
            simp [this, small, data i]
          · have : (run.state n).sendOffset level ≤ i := by omega
            simp [small, offset]
        · simp only [same, ite_false, List.append_nil]
          exact ⟨by simp [setAt_other _ _ _ _ (Ne.symm same), offset],
            fun i => by simp [setAt_other _ _ _ _ (Ne.symm same), data i]⟩
      · have notWrite : ∀ space data, run.event n ≠ .write space data :=
          fun sp d h => write ⟨sp, d, h⟩
        obtain ⟨sameData, sameOffset⟩ := step_send_stream step notWrite
        have sent : TlsSent run space (n + 1) = TlsSent run space n := by
          cases hev : run.event n <;> simp_all [TlsSent]
        rw [sent, sameData, sameOffset]
        exact ⟨offset, data⟩

/-! ## Which steps transmit and which deliver to TLS -/

/-- An effect that hands a packet to the protocol layer. -/
def Effect.IsTransmit : Effect → Prop
  | .transmit .. => True
  | _ => False

/-- An effect that hands CRYPTO bytes to TLS. -/
def Effect.IsCrypto : Effect → Prop
  | .crypto .. => True
  | _ => False

theorem frame_effects (h : FrameStep s p f out t) :
    ∀ e ∈ out, ¬ Effect.IsTransmit e ∧ ¬ Effect.IsCrypto e := by
  cases h with
  | retireConnectionId =>
      intro e mem
      split at mem
      · simp at mem
      · simp only [List.mem_singleton] at mem
        subst mem
        simp [Effect.IsTransmit, Effect.IsCrypto]
  | pathValidated =>
      intro e mem
      rw [List.mem_append] at mem
      rcases mem with mem | mem
      all_goals
        split at mem
        · simp only [List.mem_singleton] at mem
          subst mem
          simp [Effect.IsTransmit, Effect.IsCrypto]
        · simp at mem
  | _ => simp [Effect.IsTransmit, Effect.IsCrypto]

theorem frames_effects (h : Frames s p fs (.ok out t)) :
    ∀ e ∈ out, ¬ Effect.IsTransmit e ∧ ¬ Effect.IsCrypto e := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; simp
  | stop => cases result; simp
  | cons _ frame _ ih =>
      cases result
      intro e mem
      rcases List.mem_append.mp mem with here | there
      · exact frame_effects frame e here
      · exact ih rfl e there
  | later => cases result
  | fail => cases result

set_option hygiene false in
/-- Closes a goal whose hypothesis `mem` places an effect in an output list
that cannot contain it. -/
local macro "absent_effect" : tactic => `(tactic| first
  | (simp at mem; done)
  | (split at mem <;> simp at mem; done)
  | (simp only [List.mem_append, authenticationEffect] at mem
     rcases mem with m | m <;> (try split at m) <;> simp at m; done))

/-- RFC 9000 section 12.4 and RFC 9001 section 4.1.3: a packet reaches the
protocol layer only through `Step.send`, and every frame in it is one the
connection may send (`SendFrame`). -/
theorem step_transmit (h : Step s event out t)
    (mem : Effect.transmit space number bytes header frames ∈ out) :
    event = .send space number bytes header frames ∧
      ∀ f ∈ frames, SendFrame s space header.address f := by
  cases h with
  | send _ _ _ _ _ _ _ _ _ _ framesValid =>
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with (eq | eq) | bad
      · cases eq; exact ⟨rfl, framesValid⟩
      · cases eq
      · split at bad <;> simp at bad
  | receive _ _ _ _ _ _ _ _ _ _ _ _ _ frames =>
      have quiet := frames_effects frames
      simp only [List.mem_append, authenticationEffect] at mem
      rcases mem with ((first | middle) | reset) | discardEffect
      · split at first <;> simp at first
      · exact absurd trivial (quiet _ middle).1
      · split at reset <;> simp at reset
      · split at discardEffect <;> simp at discardEffect
  | _ => absent_effect

/-- RFC 9001 section 4.1.3: CRYPTO bytes reach TLS only through
`Step.deliver`, at the current TLS receiving level and at the offset TLS has
read up to. -/
theorem step_crypto_effect (h : Step s event out t)
    (mem : Effect.crypto space offset data ∈ out) :
    event = .deliver space data ∧ space = s.tlsReadLevel ∧ offset = (s.crypto space).delivered := by
  cases h with
  | deliver _ _ level =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      cases mem
      exact ⟨rfl, level, rfl⟩
  | receive _ _ _ _ _ _ _ _ _ _ _ _ _ frames =>
      have quiet := frames_effects frames
      simp only [List.mem_append, authenticationEffect] at mem
      rcases mem with ((first | middle) | reset) | discardEffect
      · split at first <;> simp at first
      · exact absurd trivial (quiet _ middle).2
      · split at reset <;> simp at reset
      · split at discardEffect <;> simp at discardEffect
  | send =>
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with (eq | eq) | bad
      · cases eq
      · cases eq
      · split at bad <;> simp at bad
  | _ => absent_effect

theorem run_output_open (run : Run) {n : Nat} {e : Effect} (mem : e ∈ run.output n) :
    (run.state n).phase ≠ .closed := by
  intro closed
  rcases run.valid n with step | ⟨_, _same, empty⟩
  · exact closed_no_step step closed
  · rw [empty] at mem; simp at mem

/-- RFC 9001 section 4.1.3: "When TLS provides handshake bytes to be sent,
they are appended to the handshake bytes for the current encryption level.
The encryption level then determines the type of packet that the resulting
CRYPTO frame is carried in." Every CRYPTO frame the connection transmits in a
packet of `space` carries, at each of its offsets, the byte TLS gave the
connection at that offset of the level of `space`. -/
theorem crypto_frames_carry_tls (run : Run) {n : Nat}
    (mem : Effect.transmit space number bytes header frames ∈ run.output n)
    (frame : Frame.crypto offset data ∈ frames) :
    ∀ i b, data[i]? = some b → (TlsSent run space n)[offset + i]? = some b := by
  have open_ := run_output_open run mem
  obtain ⟨_, valid⟩ := step_transmit (run_step run open_) mem
  have carried := valid _ frame
  obtain ⟨_, _, _, bytes⟩ := carried
  intro i b hb
  rw [← (run_send_stream run space n open_).2]
  exact bytes i b hb

/-! ## The receiving stream: CRYPTO bytes to TLS (RFC 9001 section 4.1.3) -/

/-- Where a received CRYPTO byte at offset `i` came from: a CRYPTO frame of
packet `p`, of number space `space`, that covers offset `i` with byte `b`. -/
def CarriedBy (p : Packet) (space : Space) (i : Nat) (b : UInt8) : Prop :=
  p.space = space ∧ ∃ offset data, Frame.crypto offset data ∈ p.frames ∧ offset ≤ i ∧
    data[i - offset]? = some b

theorem frame_crypto (h : FrameStep s p f out t) (sp : Space) :
    (t.crypto sp).delivered = (s.crypto sp).delivered ∧
    (∀ i b, (s.crypto sp).bytes i = some b → (t.crypto sp).bytes i = some b) ∧
    ∀ i b, (t.crypto sp).bytes i = some b → (s.crypto sp).bytes i = some b ∨
      (sp = p.space ∧ ∃ offset data, f = .crypto offset data ∧ offset ≤ i ∧
        data[i - offset]? = some b) := by
  have key : t.crypto = s.crypto ∨ ∃ offset data target, f = .crypto offset data ∧
      Insert (s.crypto p.space) offset data target ∧ t.crypto = setAt s.crypto p.space target := by
    cases h with
    | crypto _ insert => exact .inr ⟨_, _, _, rfl, insert, rfl⟩
    | _ => exact .inl rfl
  rcases key with same | ⟨offset, data, target, rfl, ⟨_, delivered, bytes⟩, crypto⟩
  · rw [same]
    exact ⟨rfl, fun _ _ hb => hb, fun _ _ hb => .inl hb⟩
  · rw [crypto]
    by_cases same : sp = p.space
    · subst same
      rw [setAt_same]
      refine ⟨delivered, fun i b hb => ?_, fun i b hb => ?_⟩
      · rw [bytes i, hb]
      · rw [bytes i] at hb
        cases held : (s.crypto p.space).bytes i with
        | some c =>
            rw [held] at hb
            simp only at hb
            exact .inl hb
        | none =>
            rw [held] at hb
            simp only at hb
            split at hb
            · exact .inr ⟨rfl, _, _, rfl, ‹_›, hb⟩
            · cases hb
    · rw [setAt_other _ _ _ _ same]
      exact ⟨rfl, fun _ _ hb => hb, fun _ _ hb => .inl hb⟩

theorem frames_crypto (h : Frames s p fs (.ok out t)) (sp : Space) :
    (t.crypto sp).delivered = (s.crypto sp).delivered ∧
    (∀ i b, (s.crypto sp).bytes i = some b → (t.crypto sp).bytes i = some b) ∧
    ∀ i b, (t.crypto sp).bytes i = some b → (s.crypto sp).bytes i = some b ∨
      (sp = p.space ∧ ∃ offset data, Frame.crypto offset data ∈ fs ∧ offset ≤ i ∧
        data[i - offset]? = some b) := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; exact ⟨rfl, fun _ _ hb => hb, fun _ _ hb => .inl hb⟩
  | stop => cases result; exact ⟨rfl, fun _ _ hb => hb, fun _ _ hb => .inl hb⟩
  | cons _ frame _ ih =>
      cases result
      obtain ⟨d1, k1, b1⟩ := ih rfl
      obtain ⟨d2, k2, b2⟩ := frame_crypto frame sp
      refine ⟨d1.trans d2, fun i b hb => k1 i b (k2 i b hb), fun i b hb => ?_⟩
      rcases b1 i b hb with mid | ⟨eq, offset, data, mem, le, at_⟩
      · rcases b2 i b mid with old | ⟨eq, offset, data, rfl, le, at_⟩
        · exact .inl old
        · exact .inr ⟨eq, offset, data, by simp, le, at_⟩
      · exact .inr ⟨eq, offset, data, by simp [mem], le, at_⟩
  | later => cases result
  | fail => cases result

theorem apply_generation_crypto (s : Machine) (p : Packet) :
    (applyGeneration s p).crypto = s.crypto := by
  unfold applyGeneration
  split
  · rfl
  · split <;> rfl

theorem acknowledge_crypto (s : Machine) (space : Space) (frames : List Frame) :
    (acknowledge s space frames).crypto = s.crypto := by
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      have h := ih (acknowledgeFrame s space frame)
      cases frame <;> simpa [acknowledge, List.foldl_cons, acknowledgeFrame] using h

theorem lose_crypto (s : Machine) (record : Sent) : (lose s record).crypto = s.crypto := by
  unfold lose
  generalize record.frames = frames
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      have h := ih (loseFrame s frame)
      cases frame <;> simpa [List.foldl_cons, loseFrame] using h

theorem send_frames_crypto (address : Address) (s : Machine) (frames : List Frame) :
    (frames.foldl (sendFrameState address) s).crypto = s.crypto := by
  induction frames generalizing s with
  | nil => rfl
  | cons frame frames ih =>
      have h := ih (sendFrameState address s frame)
      cases frame <;> simpa [List.foldl_cons, sendFrameState] using h

theorem record_send_crypto :
    (recordSend s space number bytes header frames).crypto = s.crypto := by
  have base := send_frames_crypto header.address s frames
  simp only [recordSend]
  split <;> exact base

/-- RFC 9001 section 4.1.3 and RFC 9000 section 12.3: outside delivery to
TLS, received CRYPTO bytes change only by a fresh, routable, authenticated
packet of that number space whose CRYPTO frames carry them; none is lost. -/
theorem step_crypto (h : Step s event out t) (notDeliver : ∀ space data, event ≠ .deliver space data)
    (sp : Space) :
    (t.crypto sp).delivered = (s.crypto sp).delivered ∧
    (∀ i b, (s.crypto sp).bytes i = some b → (t.crypto sp).bytes i = some b) ∧
    ∀ i b, (t.crypto sp).bytes i = some b → (s.crypto sp).bytes i = some b ∨
      ∃ p, event = .packet p ∧ Routable s p ∧ p.authenticated = true ∧ Fresh s p ∧
        CarriedBy p sp i b := by
  cases h with
  | receive _ routable authentic fresh _ _ _ _ _ _ _ _ _ frames =>
      obtain ⟨d, k, b⟩ := frames_crypto frames sp
      rw [apply_generation_crypto] at d k b
      simp only [creditNew, observePath]
      split
      all_goals
        refine ⟨d, k, fun i c hc => ?_⟩
        rcases b i c hc with old | ⟨eq, offset, data, mem, le, at_⟩
        · exact .inl old
        · exact .inr ⟨_, rfl, routable, authentic, fresh, eq.symm, offset, data, mem, le, at_⟩
  | send => rw [record_send_crypto]; exact ⟨rfl, fun _ _ hb => hb, fun _ _ hb => .inl hb⟩
  | acked => rw [acknowledge_crypto]; exact ⟨rfl, fun _ _ hb => hb, fun _ _ hb => .inl hb⟩
  | lost => rw [lose_crypto]; exact ⟨rfl, fun _ _ hb => hb, fun _ _ hb => .inl hb⟩
  | deliver => exact (notDeliver _ _ rfl).elim
  | _ => exact ⟨rfl, fun _ _ hb => hb, fun _ _ hb => .inl hb⟩

theorem delivered_data_nil (sp : Space) :
    ∀ out : List Effect, (∀ e ∈ out, ¬ Effect.IsCrypto e) → DeliveredData sp out = []
  | [], _ => rfl
  | e :: rest, quiet => by
      have tail := delivered_data_nil sp rest (fun x mem => quiet x (by simp [mem]))
      cases e <;> simp_all [DeliveredData, Effect.IsCrypto]

/-- RFC 9001 section 4.1.3: "If the result of this process is that new data
is available, then it is delivered to TLS in order." In every state of a run
that is not closed, the bytes the connection gave TLS at a level are exactly
the received CRYPTO bytes of that number space from offset zero up to the
delivery cursor, and every received byte came from a CRYPTO frame of a
fresh, routable, authenticated packet of that number space, at its offset. -/
theorem run_receive_stream (run : Run) (sp : Space) :
    ∀ n, (run.state n).phase ≠ .closed →
      ((run.state n).crypto sp).delivered = (TlsReceived run sp n).length ∧
      (∀ i b, (TlsReceived run sp n)[i]? = some b → ((run.state n).crypto sp).bytes i = some b) ∧
      ∀ i b, ((run.state n).crypto sp).bytes i = some b →
        ∃ k p, k < n ∧ run.event k = .packet p ∧ Routable (run.state k) p ∧
          p.authenticated = true ∧ Fresh (run.state k) p ∧ CarriedBy p sp i b := by
  intro n
  induction n with
  | zero =>
      intro _
      obtain ⟨role, aead, config, localId, original, peer, token, address, validated, _, start⟩ :=
        run.start
      rw [start]
      refine ⟨rfl, fun i b hb => ?_, fun i b hb => ?_⟩
      · simp [TlsReceived] at hb
      · simp [initial] at hb
  | succ n ih =>
      intro open_
      have before := run_open_before run (Nat.le_succ n) open_
      obtain ⟨delivered, prefix_, origin⟩ := ih before
      have step := run_step run before
      have received : TlsReceived run sp (n + 1) =
          TlsReceived run sp n ++ DeliveredData sp (run.output n) := rfl
      by_cases isDeliver : ∃ space data, run.event n = .deliver space data
      · obtain ⟨space, data, event⟩ := isDeliver
        rw [event] at step
        obtain ⟨output, _, target, ⟨sameBytes, advanced, fromHeld⟩, after⟩ := deliver_inv step
        rw [received, output, after]
        by_cases same : space = sp
        · subst same
          simp only [DeliveredData, ite_true, List.append_nil, setAt_same]
          refine ⟨by rw [advanced, delivered, List.length_append], fun i b hb => ?_,
            fun i b hb => ?_⟩
          · rw [sameBytes]
            rw [List.getElem?_append] at hb
            split at hb
            · exact prefix_ i b (by rw [List.getElem?_eq_getElem ‹_›] at hb ⊢; exact hb)
            · rename_i large
              have := fromHeld (i - (TlsReceived run space n).length) b hb
              rwa [delivered, Nat.add_sub_cancel' (by omega)] at this
          · rw [sameBytes] at hb
            obtain ⟨k, p, order, rest⟩ := origin i b hb
            exact ⟨k, p, by omega, rest⟩
        · simp only [DeliveredData, same, ite_false, List.append_nil,
            setAt_other _ _ _ _ (Ne.symm same)]
          exact ⟨delivered, prefix_, fun i b hb => by
            obtain ⟨k, p, order, rest⟩ := origin i b hb
            exact ⟨k, p, by omega, rest⟩⟩
      · have notDeliver : ∀ space data, run.event n ≠ .deliver space data :=
          fun sp d h => isDeliver ⟨sp, d, h⟩
        obtain ⟨d, keep, grow⟩ := step_crypto step notDeliver sp
        have quiet : ∀ e ∈ run.output n, ¬ Effect.IsCrypto e := by
          intro e mem bad
          cases e <;> simp [Effect.IsCrypto] at bad
          exact notDeliver _ _ (step_crypto_effect step mem).1
        rw [received, delivered_data_nil sp _ quiet, List.append_nil]
        refine ⟨d.trans delivered, fun i b hb => keep i b (prefix_ i b hb), fun i b hb => ?_⟩
        rcases grow i b hb with old | ⟨p, event, routable, authentic, fresh, carried⟩
        · obtain ⟨k, p, order, rest⟩ := origin i b old
          exact ⟨k, p, by omega, rest⟩
        · exact ⟨n, p, Nat.lt_succ_self n, event, routable, authentic, fresh, carried⟩

/-- RFC 9001 section 4.1.3: every delivery to TLS continues the level's
stream at the offset TLS has read up to, and only at TLS's current receiving
level. -/
theorem deliveries_in_order (run : Run) {n : Nat} (mem : Effect.crypto sp offset data ∈ run.output n) :
    offset = (TlsReceived run sp n).length ∧ sp = (run.state n).tlsReadLevel := by
  have open_ := run_output_open run mem
  obtain ⟨_, level, at_⟩ := step_crypto_effect (run_step run open_) mem
  exact ⟨at_.trans (run_receive_stream run sp n open_).1, level⟩

/-- RFC 9001 section 4.1.3: a byte TLS received at the level of `sp` is the
byte a fresh, routable, authenticated packet of number space `sp` carried at
that offset in a CRYPTO frame: TLS sees each level's bytes only from packets
of that level, which is what lets it reject a message at the wrong level. -/
theorem delivered_from_peer (run : Run) {n : Nat} (open_ : (run.state n).phase ≠ .closed)
    (h : (TlsReceived run sp n)[i]? = some b) :
    ∃ k p, k < n ∧ run.event k = .packet p ∧ Routable (run.state k) p ∧
      p.authenticated = true ∧ Fresh (run.state k) p ∧ CarriedBy p sp i b := by
  obtain ⟨_, prefix_, origin⟩ := run_receive_stream run sp n open_
  exact origin i b (prefix_ i b h)

/-! ## Keys per level (RFC 9001 sections 4.1.4 and 4.9) -/

/-- Between two states keys only go away, discarded levels stay discarded,
and a level newly marked discarded holds no keys. -/
def KeysKept (s t : Machine) : Prop :=
  ∀ x, (t.readKeys x = true → s.readKeys x = true) ∧ (t.writeKeys x = true → s.writeKeys x = true) ∧
    (s.discarded x = true → t.discarded x = true) ∧
    (t.discarded x = true → s.discarded x = true ∨ (t.readKeys x = false ∧ t.writeKeys x = false))

theorem KeysKept.same {s t : Machine} (r : t.readKeys = s.readKeys) (w : t.writeKeys = s.writeKeys)
    (d : t.discarded = s.discarded) : KeysKept s t := by
  intro x
  rw [r, w, d]
  exact ⟨id, id, id, .inl⟩

theorem KeysKept.trans {s t u : Machine} (a : KeysKept s t) (b : KeysKept t u) : KeysKept s u := by
  intro x
  obtain ⟨ar, aw, ad, an⟩ := a x
  obtain ⟨br, bw, bd, bn⟩ := b x
  refine ⟨fun h => ar (br h), fun h => aw (bw h), fun h => bd (ad h), fun h => ?_⟩
  rcases bn h with old | gone
  · rcases an old with older | ⟨r, w⟩
    · exact .inl older
    · refine .inr ⟨?_, ?_⟩
      · cases hr : u.readKeys x
        · rfl
        · rw [br hr] at r; cases r
      · cases hw : u.writeKeys x
        · rfl
        · rw [bw hw] at w; cases w
  · exact .inr gone

theorem discard_kept (s : Machine) (space : Space) : KeysKept s (discard s space) := by
  intro x
  by_cases same : x = space
  · subst same
    simp [discard]
  · simp only [discard, setAt_other _ _ _ _ same]
    exact ⟨id, id, id, .inl⟩

theorem silence_kept (s : Machine) : KeysKept s (silence s) := by
  intro x
  simp [silence]

theorem acknowledge_keys (s : Machine) (space : Space) (frames : List Frame) :
    KeysKept s (acknowledge s space frames) := by
  apply KeysKept.same <;>
  · induction frames generalizing s with
    | nil => rfl
    | cons frame frames ih =>
        have h := ih (acknowledgeFrame s space frame)
        cases frame <;> simpa [acknowledge, List.foldl_cons, acknowledgeFrame] using h

theorem lose_keys (s : Machine) (record : Sent) : KeysKept s (lose s record) := by
  apply KeysKept.same <;>
  · unfold lose
    generalize record.frames = frames
    induction frames generalizing s with
    | nil => rfl
    | cons frame frames ih =>
        have h := ih (loseFrame s frame)
        cases frame <;> simpa [List.foldl_cons, loseFrame] using h

theorem send_frames_keys (address : Address) (s : Machine) (frames : List Frame) :
    KeysKept s (frames.foldl (sendFrameState address) s) := by
  apply KeysKept.same <;>
  · induction frames generalizing s with
    | nil => rfl
    | cons frame frames ih =>
        have h := ih (sendFrameState address s frame)
        cases frame <;> simpa [List.foldl_cons, sendFrameState] using h

theorem record_send_keys : KeysKept s (recordSend s space number bytes header frames) := by
  have base := send_frames_keys header.address s frames
  simp only [recordSend]
  split
  · exact KeysKept.trans (KeysKept.trans base (KeysKept.same rfl rfl rfl)) (discard_kept _ _)
  · exact KeysKept.trans base (KeysKept.same rfl rfl rfl)

theorem apply_generation_keys (s : Machine) (p : Packet) : KeysKept s (applyGeneration s p) := by
  unfold applyGeneration
  split
  · exact KeysKept.same rfl rfl rfl
  · split
    · exact KeysKept.same rfl rfl rfl
    · exact KeysKept.same rfl rfl rfl

theorem frame_keys (h : FrameStep s p f out t) : KeysKept s t := by
  cases h with
  | ackConfirms => exact KeysKept.trans (KeysKept.same rfl rfl rfl) (discard_kept _ _)
  | handshakeDone => exact KeysKept.trans (KeysKept.same rfl rfl rfl) (discard_kept _ _)
  | _ => exact KeysKept.same rfl rfl rfl

theorem frames_keys (h : Frames s p fs (.ok out t)) : KeysKept s t := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; exact KeysKept.same rfl rfl rfl
  | stop => cases result; exact KeysKept.same rfl rfl rfl
  | cons _ frame _ ih =>
      cases result
      exact KeysKept.trans (frame_keys frame) (ih rfl)
  | later => cases result
  | fail => cases result

/-- RFC 9001 sections 4.1.4 and 4.9: what one step may do to keys. Discarded
levels stay discarded and newly discarded ones hold no keys; a level's keys
appear only when TLS hands over that level's secret for a level not yet
discarded, or, for Initial, when a Retry derives new Initial keys before
Initial was discarded. -/
def KeyStep (s : Machine) (event : Event) (t : Machine) : Prop :=
  (∀ x, s.discarded x = true → t.discarded x = true) ∧
  (∀ x, t.discarded x = true → s.discarded x = true ∨ (t.readKeys x = false ∧ t.writeKeys x = false)) ∧
  (∀ x, t.readKeys x = true → s.readKeys x = true ∨ (event = .readSecret x ∧ s.discarded x = false) ∨
    (x = .initial ∧ s.discarded .initial = false ∧ ∃ peer token, event = .retry peer token)) ∧
  (∀ x, t.writeKeys x = true → s.writeKeys x = true ∨ (event = .writeSecret x ∧ s.discarded x = false) ∨
    (x = .initial ∧ s.discarded .initial = false ∧ ∃ peer token, event = .retry peer token))

theorem KeysKept.step {s t : Machine} {event : Event} (kept : KeysKept s t) : KeyStep s event t :=
  ⟨fun x => (kept x).2.2.1, fun x => (kept x).2.2.2,
    fun x hx => .inl ((kept x).1 hx), fun x hx => .inl ((kept x).2.1 hx)⟩

theorem setAt_true_cases {f : Space → Bool} {key x : Space} (h : setAt f key true x = true) :
    f x = true ∨ x = key := by
  by_cases same : x = key
  · exact .inr same
  · rw [setAt_other _ _ _ _ same] at h; exact .inl h

theorem step_keys (h : Step s event out t) : KeyStep s event t := by
  have ofKept : KeysKept s t → KeyStep s event t := KeysKept.step
  cases h with
  | readSecret _ _ _ fresh =>
      refine ⟨fun _ hx => hx, fun _ hx => .inl hx, fun x hx => ?_, fun _ hx => .inl hx⟩
      rcases setAt_true_cases hx with old | rfl
      · exact .inl old
      · exact .inr (.inl ⟨rfl, fresh.1⟩)
  | writeSecret _ _ _ fresh =>
      refine ⟨fun _ hx => hx, fun _ hx => .inl hx, fun _ hx => .inl hx, fun x hx => ?_⟩
      rcases setAt_true_cases hx with old | rfl
      · exact .inl old
      · exact .inr (.inl ⟨rfl, fresh.1⟩)
  | retry _ _ _ _ _ _ _ _ kept =>
      refine ⟨fun _ hx => hx, fun _ hx => .inl hx, fun x hx => ?_, fun x hx => ?_⟩
      · rcases setAt_true_cases hx with old | rfl
        · exact .inl old
        · exact .inr (.inr ⟨rfl, kept, _, _, rfl⟩)
      · rcases setAt_true_cases hx with old | rfl
        · exact .inl old
        · exact .inr (.inr ⟨rfl, kept, _, _, rfl⟩)
  | receive _ _ _ _ _ _ _ _ _ _ _ _ _ frames =>
      apply ofKept
      have inner := KeysKept.trans (apply_generation_keys _ _) (frames_keys frames)
      simp only [creditNew, observePath]
      split
      · exact KeysKept.trans (KeysKept.trans inner (KeysKept.same rfl rfl rfl))
          (KeysKept.trans (discard_kept _ _) (KeysKept.same rfl rfl rfl))
      · exact KeysKept.trans inner (KeysKept.same rfl rfl rfl)
  | completeServer =>
      exact ofKept (KeysKept.trans (KeysKept.same rfl rfl rfl) (discard_kept _ _))
  | send => exact ofKept record_send_keys
  | acked => exact ofKept (KeysKept.trans (KeysKept.same rfl rfl rfl) (acknowledge_keys _ _ _))
  | lost => exact ofKept (KeysKept.trans (KeysKept.same rfl rfl rfl) (lose_keys _ _))
  | expire => exact ofKept (KeysKept.trans (silence_kept _) (KeysKept.same rfl rfl rfl))
  | idle => exact ofKept (KeysKept.trans (silence_kept _) (KeysKept.same rfl rfl rfl))
  | incompatible => exact ofKept (silence_kept _)
  | versionAbandon => exact ofKept (silence_kept _)
  | exhaust => exact ofKept (silence_kept _)
  | keysExhausted => exact ofKept (silence_kept _)
  | socketClosed => exact ofKept (silence_kept _)
  | _ => exact ofKept (KeysKept.same rfl rfl rfl)

/-- RFC 9001 section 4.1.4: "As keys at a given encryption level become
available to TLS, TLS indicates to QUIC that reading or writing keys at that
encryption level are available." Handshake and 1-RTT read keys appear only
when TLS hands over that level's read secret. -/
theorem step_readKeys_from_tls (h : Step s event out t) (later : x ≠ .initial)
    (before : s.readKeys x = false) (now : t.readKeys x = true) : event = .readSecret x := by
  rcases (step_keys h).2.2.1 x now with old | ⟨tls, _⟩ | ⟨initial, _⟩
  · rw [before] at old; cases old
  · exact tls
  · exact (later initial).elim

/-- The same for write keys. -/
theorem step_writeKeys_from_tls (h : Step s event out t) (later : x ≠ .initial)
    (before : s.writeKeys x = false) (now : t.writeKeys x = true) : event = .writeSecret x := by
  rcases (step_keys h).2.2.2 x now with old | ⟨tls, _⟩ | ⟨initial, _⟩
  · rw [before] at old; cases old
  · exact tls
  · exact (later initial).elim

/-- RFC 9001 section 4.9: "Keys are discarded when an endpoint has started
using the next encryption level"; once discarded, a level is never used
again. In a run, a level discarded at step `n` stays discarded, with no read
or write keys, at every later step. -/
theorem run_discarded_keys (run : Run) {n : Nat} {x : Space} (h : (run.state n).discarded x = true) :
    ∀ m, n ≤ m → (run.state m).discarded x = true ∧ (run.state m).readKeys x = false ∧
      (run.state m).writeKeys x = false := by
  have none : ∀ k, (run.state k).discarded x = true →
      (run.state k).readKeys x = false ∧ (run.state k).writeKeys x = false := by
    intro k
    induction k with
    | zero =>
        intro hd
        obtain ⟨role, aead, config, localId, original, peer, token, address, validated, _, start⟩ :=
          run.start
        rw [start] at hd
        simp [initial] at hd
    | succ k ih =>
        intro hd
        rcases run.valid k with step | ⟨_, same, _empty⟩
        · obtain ⟨_, newly, reads, writes⟩ := step_keys step
          rcases newly x hd with old | fresh
          · obtain ⟨r, w⟩ := ih old
            refine ⟨?_, ?_⟩
            · cases hr : (run.state (k + 1)).readKeys x
              · rfl
              · rcases reads x hr with o | ⟨_, d⟩ | ⟨rfl, d, _⟩
                · rw [r] at o; cases o
                · rw [old] at d; cases d
                · rw [old] at d; cases d
            · cases hw : (run.state (k + 1)).writeKeys x
              · rfl
              · rcases writes x hw with o | ⟨_, d⟩ | ⟨rfl, d, _⟩
                · rw [w] at o; cases o
                · rw [old] at d; cases d
                · rw [old] at d; cases d
          · exact fresh
        · rw [same] at hd ⊢; exact ih hd
  intro m order
  induction m, order using Nat.le_induction with
  | base => exact ⟨h, none n h⟩
  | succ m _ ih =>
      have kept : (run.state (m + 1)).discarded x = true := by
        rcases run.valid m with step | ⟨_, same, _empty⟩
        · exact (step_keys step).1 x ih.1
        · rw [same]; exact ih.1
      exact ⟨kept, none (m + 1) kept⟩

/-- RFC 9001 section 4.9.1: "a client MUST discard Initial keys when it
first sends a Handshake packet". After any step on a client's send of a
Handshake packet, it holds no Initial keys. -/
theorem client_handshake_send_discards_initial
    (h : Step s (.send .handshake number bytes header frames) out t) (client : s.role = .client) :
    t.readKeys .initial = false ∧ t.writeKeys .initial = false := by
  cases h with
  | send => simp [recordSend, client, discard]
  | exhaust => simp [silence]
  | keysExhausted => simp [silence]

/-- RFC 9001 section 4.9.1: "a server MUST discard Initial keys when it
first successfully processes a Handshake packet". A server step that
records a Handshake packet as processed leaves the Initial level discarded,
with no keys. -/
theorem server_handshake_receive_discards_initial (h : Step s (.packet p) out t)
    (server : s.role = .server) (level : p.space = .handshake)
    (before : s.received .handshake p.number = false) (now : t.received .handshake p.number = true) :
    t.discarded .initial = true ∧ t.readKeys .initial = false ∧ t.writeKeys .initial = false := by
  cases h with
  | receive => simp [creditNew, observePath, server, level, discard]
  | integrityLimit => simp [closing, recordFailure, before] at now
  | badPacket => simp [closing, before] at now
  | closingPeer => simp [draining, before] at now
  | forged => simp [recordFailure, before] at now
  | closingPacket => simp [before] at now
  | _ => simp_all


/-! ## Outputs of frame processing -/

/-- The effects processing a frame can produce. -/
def Effect.FromFrames : Effect → Prop
  | .recoveryAck .. | .recoveryConfirmed | .recoveryDiscard _ | .token _ | .requestConnectionId
  | .recoveryReset | .requestToken _ | .closed _ | .streamClosed | .stream _ => True
  | _ => False

theorem frame_outputs (h : FrameStep s p f out t) : ∀ e ∈ out, Effect.FromFrames e := by
  cases h with
  | retireConnectionId =>
      intro e mem
      split at mem
      · simp at mem
      · simp only [List.mem_singleton] at mem
        subst mem
        simp [Effect.FromFrames]
  | pathValidated =>
      intro e mem
      rw [List.mem_append] at mem
      rcases mem with mem | mem
      all_goals
        split at mem
        · simp only [List.mem_singleton] at mem
          subst mem
          simp [Effect.FromFrames]
        · simp at mem
  | _ => simp [Effect.FromFrames]

theorem frames_outputs (h : Frames s p fs (.ok out t)) : ∀ e ∈ out, Effect.FromFrames e := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; simp
  | stop => cases result; simp
  | cons _ frame _ ih =>
      cases result
      intro e mem
      rcases List.mem_append.mp mem with here | there
      · exact frame_outputs frame e here
      · exact ih rfl e there
  | later => cases result
  | fail => cases result

/-! ## Transport parameters (RFC 9001 section 8.2) -/

/-- Fields the TLS-facing parameter exchange reads. -/
def ParametersKept (s t : Machine) : Prop :=
  t.localParameters = s.localParameters ∧ t.parameters = s.parameters ∧ t.role = s.role ∧
    t.config = s.config

theorem ParametersKept.trans {s t u : Machine} (a : ParametersKept s t) (b : ParametersKept t u) :
    ParametersKept s u :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.trans a.2.2.2⟩

theorem ParametersKept.rfl' {s t : Machine} (a : t.localParameters = s.localParameters)
    (b : t.parameters = s.parameters) (c : t.role = s.role) (d : t.config = s.config) :
    ParametersKept s t := ⟨a, b, c, d⟩

theorem acknowledge_parameters (s : Machine) (space : Space) (frames : List Frame) :
    ParametersKept s (acknowledge s space frames) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · induction frames generalizing s with
    | nil => rfl
    | cons frame frames ih =>
        have h := ih (acknowledgeFrame s space frame)
        cases frame <;> simpa [acknowledge, List.foldl_cons, acknowledgeFrame] using h

theorem lose_parameters (s : Machine) (record : Sent) : ParametersKept s (lose s record) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · unfold lose
    generalize record.frames = frames
    induction frames generalizing s with
    | nil => rfl
    | cons frame frames ih =>
        have h := ih (loseFrame s frame)
        cases frame <;> simpa [List.foldl_cons, loseFrame] using h

theorem send_frames_parameters (address : Address) (s : Machine) (frames : List Frame) :
    ParametersKept s (frames.foldl (sendFrameState address) s) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · induction frames generalizing s with
    | nil => rfl
    | cons frame frames ih =>
        have h := ih (sendFrameState address s frame)
        cases frame <;> simpa [List.foldl_cons, sendFrameState] using h

theorem record_send_parameters : ParametersKept s (recordSend s space number bytes header frames) := by
  have base := send_frames_parameters header.address s frames
  simp only [recordSend]
  split
  · exact base.trans ⟨rfl, rfl, rfl, rfl⟩
  · exact base.trans ⟨rfl, rfl, rfl, rfl⟩

theorem apply_generation_parameters (s : Machine) (p : Packet) :
    ParametersKept s (applyGeneration s p) := by
  unfold applyGeneration
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩

theorem frame_parameters (h : FrameStep s p f out t) : ParametersKept s t := by
  cases h <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem frames_parameters (h : Frames s p fs (.ok out t)) : ParametersKept s t := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; exact ⟨rfl, rfl, rfl, rfl⟩
  | stop => cases result; exact ⟨rfl, rfl, rfl, rfl⟩
  | cons _ frame _ ih =>
      cases result
      exact (frame_parameters frame).trans (ih rfl)
  | later => cases result
  | fail => cases result

/-- RFC 9001 section 8.2 and RFC 9000 section 7.4: the parameters this
endpoint advertises are set once, and never change afterwards. -/
theorem step_localParameters (h : Step s event out t) (set : s.localParameters = some q) :
    t.localParameters = some q := by
  cases h with
  | configure _ once => rw [set] at once; cases once
  | receive _ _ _ _ _ _ _ _ _ _ _ _ _ frames =>
      have inner := (apply_generation_parameters _ _).trans (frames_parameters frames)
      simp only [creditNew, observePath]
      split
      · exact inner.1.trans set
      · exact inner.1.trans set
  | send => exact record_send_parameters.1.trans set
  | acked => exact (acknowledge_parameters _ _ _).1.trans set
  | lost => exact (lose_parameters _ _).1.trans set
  | _ => exact set

/-- RFC 9001 section 8.2: "QUIC ... carries [transport parameters] in a TLS
extension". The connection hands TLS exactly its own advertised transport
parameters, once, while handshaking: valid as a peer would check them, and
naming its own connection ID as initial_source_connection_id. -/
theorem configure_hands_parameters (h : Step s (.configure p) out t) :
    out = [.tlsParameters p] ∧ s.localParameters = none ∧ t.localParameters = some p ∧
      s.phase = .handshaking ∧ ParameterValues s.role.peer p ∧ p.sourceId = some s.localId := by
  cases h with
  | configure phase once _ _ valid source => exact ⟨rfl, once, rfl, phase, valid, source⟩

/-- RFC 9001 sections 4.1.1 and 8.2: the handshake completes only with the
peer's transport parameters, delivered by TLS from its extension, and an
application protocol this endpoint offered or accepts (section 8.1). -/
theorem established_has_parameters (h : Step s event out t) (mem : Effect.established ∈ out) :
    (∃ q, s.parameters = some q) ∧ s.phase = .handshaking ∧
      ∃ protocol alpn, event = .complete true true protocol ∧ protocol = some alpn ∧
        alpn ∈ s.config.protocols := by
  cases h with
  | completeClient _ phase _ parameters alpn =>
      obtain ⟨alpn, rfl, offered⟩ := alpn
      exact ⟨parameters, phase, _, alpn, rfl, rfl, offered⟩
  | completeServer _ phase _ parameters alpn =>
      obtain ⟨alpn, rfl, offered⟩ := alpn
      exact ⟨parameters, phase, _, alpn, rfl, rfl, offered⟩
  | receive _ _ _ _ _ _ _ _ _ _ _ _ _ frames =>
      have quiet := frames_outputs frames
      simp only [List.mem_append, authenticationEffect] at mem
      rcases mem with ((first | middle) | reset) | discardEffect
      · split at first <;> simp at first
      · exact absurd (quiet _ middle) (by simp [Effect.FromFrames])
      · split at reset <;> simp at reset
      · split at discardEffect <;> simp at discardEffect
  | send =>
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with (eq | eq) | bad
      · cases eq
      · cases eq
      · split at bad <;> simp at bad
  | _ => absent_effect

/-- RFC 9001 section 8.2: "endpoints that receive ClientHello or
EncryptedExtensions messages without the quic_transport_parameters extension
MUST close the connection with an error of type 0x016d (equivalent to a fatal
TLS missing_extension alert)". When TLS completes with an application
protocol this endpoint accepts but no peer parameters arrived, the only step
closes with CRYPTO_ERROR 0x016d. -/
theorem missing_parameters_closes (h : Step s (.complete true true protocol) out t)
    (absent : s.parameters = none) (offered : ∃ alpn, protocol = some alpn ∧ alpn ∈ s.config.protocols) :
    out = [.closed (.crypto 109), .streamClosed] ∧ t.phase = .closing ∧ t.closeError = .crypto 109 ∧
      (Error.crypto 109).code = 0x016d := by
  obtain ⟨alpn, rfl, mem⟩ := offered
  cases h with
  | completeClient _ _ _ parameters =>
      obtain ⟨q, hq⟩ := parameters; rw [absent] at hq; cases hq
  | completeServer _ _ _ parameters =>
      obtain ⟨q, hq⟩ := parameters; rw [absent] at hq; cases hq
  | missingParameters => exact ⟨rfl, rfl, rfl, rfl⟩
  | noProtocol _ failed =>
      rcases failed with none | ⟨other, same, absentName⟩
      · cases none
      · cases same; exact (absentName mem).elim

/-! ## Handshake confirmed (RFC 9001 section 4.1.2) -/

/-- The connection is complete: active or confirmed. -/
def Completed (phase : State) : Prop := phase = .active ∨ phase = .confirmed

theorem frame_completed_from (h : FrameStep s p f out t) (now : Completed t.phase) :
    Completed s.phase := by
  cases h with
  | transportClose => simp [Completed, draining] at now
  | applicationClose => simp [Completed, draining] at now
  | ackConfirms _ _ _ _ active => exact .inl active
  | handshakeDone _ complete => exact complete
  | _ => exact now

theorem frames_completed_from (h : Frames s p fs (.ok out t)) (now : Completed t.phase) :
    Completed s.phase := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; exact now
  | stop => cases result; exact now
  | cons _ frame _ ih =>
      cases result
      exact frame_completed_from frame (ih now rfl)
  | later => cases result
  | fail => cases result

/-- RFC 9001 sections 4.1.1 and 4.1.2: a step that leaves the connection
complete (active or confirmed) starts from a complete connection or reports
the handshake complete (`Effect.established`). -/
theorem step_completed_from (h : Step s event out t) (now : Completed t.phase) :
    Completed s.phase ∨ Effect.established ∈ out := by
  cases h with
  | receive _ _ _ _ _ _ _ _ _ _ _ _ _ frames =>
      left
      have inner := frames_completed_from frames
      rw [(apply_generation_stable _ _).2.1] at inner
      simp only [creditNew, observePath] at now
      split at now
      · exact inner now
      · exact inner now
  | completeClient => exact .inr (by simp)
  | completeServer => exact .inr (by simp)
  | send => left; rw [record_send_stable.1] at now; exact now
  | acked => left; rw [(acknowledge_stable _ _ _).1] at now; exact now
  | lost => left; rw [(lose_stable _ _).1] at now; exact now
  | _ => first
    | (left; exact now)
    | (simp [Completed, closing, draining, silence] at now)

/-- RFC 9001 section 4.1.2: "the TLS handshake is considered confirmed at
the server when the handshake completes", and at a client "when it receives
a HANDSHAKE_DONE frame", or optionally on an acknowledgment of a 1-RTT
packet. A frame that confirms the connection is one of those, at a client,
and it discards the Handshake level (section 4.9.2). -/
theorem frame_confirms (h : FrameStep s p f out t) (before : s.phase ≠ .confirmed)
    (now : t.phase = .confirmed) :
    s.role = .client ∧ (f = .handshakeDone ∨ p.space = .application ∧
      ∃ largest delay first ranges ecn, f = .ack largest delay first ranges ecn) ∧
      t.discarded .handshake = true := by
  cases h with
  | ackConfirms _ _ _ client _ level => exact ⟨client, .inr ⟨level, _, _, _, _, _, rfl⟩, by simp [discard]⟩
  | handshakeDone client => exact ⟨client, .inl rfl, by simp [discard]⟩
  | transportClose => simp [draining] at now
  | applicationClose => simp [draining] at now
  | _ => exact (before now).elim

theorem frames_confirms (h : Frames s p fs (.ok out t)) (before : s.phase ≠ .confirmed)
    (now : t.phase = .confirmed) :
    s.role = .client ∧ (∃ f ∈ fs, f = .handshakeDone ∨ p.space = .application ∧
      ∃ largest delay first ranges ecn, f = .ack largest delay first ranges ecn) ∧
      t.discarded .handshake = true := by
  generalize result : Outcome.ok out t = outcome at h
  induction h generalizing out t with
  | nil => cases result; exact (before now).elim
  | stop => cases result; exact (before now).elim
  | @cons _ _ f _ middle _ _ _ _ frame rest ih =>
      cases result
      by_cases mid : middle.phase = .confirmed
      · obtain ⟨client, kind, gone⟩ := frame_confirms frame before mid
        exact ⟨client, ⟨f, by simp, kind⟩, ((frames_keys rest) .handshake).2.2.1 gone⟩
      · obtain ⟨client, ⟨g, mem, kind⟩, gone⟩ := ih mid now rfl
        refine ⟨?_, ⟨g, by simp [mem], kind⟩, gone⟩
        rw [← (frame_parameters frame).2.2.1]
        exact client
  | later => cases result
  | fail => cases result

/-- RFC 9001 sections 4.1.2 and 4.9.2: a step that confirms the handshake is
the server's completion (which reports `established`), or a client's
processing of a 1-RTT packet that carries HANDSHAKE_DONE or acknowledges a
1-RTT packet. Either way the Handshake level is discarded. -/
theorem step_confirms (h : Step s event out t) (before : s.phase ≠ .confirmed)
    (now : t.phase = .confirmed) :
    t.discarded .handshake = true ∧
    ((s.role = .server ∧ (∃ protocol, event = .complete true true protocol) ∧
        Effect.established ∈ out) ∨
      (s.role = .client ∧ ∃ p, event = .packet p ∧ p.space = .application ∧
        ∃ f ∈ p.frames, f = .handshakeDone ∨
          ∃ largest delay first ranges ecn, f = .ack largest delay first ranges ecn)) := by
  cases h with
  | @receive _ p _ _ _ _ _ _ _ _ _ _ allowed _ _ _ _ _ _ frames =>
      have result := frames_confirms frames
        (by rw [(apply_generation_stable s p).2.1]; exact before)
      have role := (apply_generation_parameters s p).2.2.1
      simp only [creditNew, observePath] at now ⊢
      split at now
      · rename_i which
        obtain ⟨client, _, _⟩ := result now
        rw [role] at client
        exact absurd which.1 (by simp [client])
      · obtain ⟨client, ⟨f, mem, kind⟩, gone⟩ := result now
        rw [role] at client
        rename_i which
        simp only [which, ite_false]
        refine ⟨gone, .inr ⟨client, _, rfl, ?_, f, mem, ?_⟩⟩
        · rcases kind with rfl | ⟨level, _⟩
          · have := allowed _ mem
            simp only [FrameAllowed] at this
            exact this.1
          · exact level
        · rcases kind with rfl | ⟨_, rest⟩
          · exact .inl rfl
          · exact .inr rest
  | completeServer server =>
      exact ⟨by simp [discard], .inl ⟨server, ⟨_, rfl⟩, by simp⟩⟩
  | send => rw [record_send_stable.1] at now; exact (before now).elim
  | acked => rw [(acknowledge_stable _ _ _).1] at now; exact (before now).elim
  | lost => rw [(lose_stable _ _).1] at now; exact (before now).elim
  | _ => first
    | exact (before now).elim
    | (simp [closing, draining, silence] at now)

/-- RFC 9001 sections 4.1.2 and 4.9.2: "An endpoint MUST discard its
Handshake keys when the TLS handshake is confirmed". In every state of a run
in which the handshake is confirmed, the Handshake level is discarded and
holds no keys. -/
theorem run_confirmed_discards_handshake (run : Run) :
    ∀ n, (run.state n).phase = .confirmed →
      (run.state n).discarded .handshake = true ∧ (run.state n).readKeys .handshake = false ∧
        (run.state n).writeKeys .handshake = false := by
  have gone : ∀ n, (run.state n).phase = .confirmed → (run.state n).discarded .handshake = true := by
    intro n
    induction n with
    | zero =>
        intro hc
        obtain ⟨role, aead, config, localId, original, peer, token, address, validated, _, start⟩ :=
          run.start
        rw [start] at hc
        simp [initial] at hc
    | succ n ih =>
        intro hc
        rcases run.valid n with step | ⟨_, same, _empty⟩
        · by_cases was : (run.state n).phase = .confirmed
          · exact (step_keys step).1 _ (ih was)
          · exact (step_confirms step was hc).1
        · rw [same] at hc ⊢; exact ih hc
  intro n hc
  exact (run_discarded_keys run (gone n hc) n (Nat.le_refl n))

/-- RFC 9001 sections 4.1.1 and 4.1.2: a connection is complete (active or
confirmed) only after a step reported the handshake complete. In particular
the handshake is confirmed only after it completed. -/
theorem confirmed_after_established (run : Run) :
    ∀ n, Completed (run.state n).phase → ∃ k, k < n ∧ Effect.established ∈ run.output k := by
  intro n
  induction n with
  | zero =>
      intro hc
      obtain ⟨role, aead, config, localId, original, peer, token, address, validated, _, start⟩ :=
        run.start
      rw [start] at hc
      simp [Completed, initial] at hc
  | succ n ih =>
      intro hc
      rcases run.valid n with step | ⟨_, same, _empty⟩
      · rcases step_completed_from step hc with was | reported
        · obtain ⟨k, order, mem⟩ := ih was
          exact ⟨k, by omega, mem⟩
        · exact ⟨n, Nat.lt_succ_self n, reported⟩
      · rw [same] at hc
        obtain ⟨k, order, mem⟩ := ih hc
        exact ⟨k, by omega, mem⟩

/-! ## TLS alerts and unread data (RFC 9001 sections 4.1.3 and 4.8) -/

/-- RFC 9001 section 4.8: "If TLS experiences an error, it generates an
appropriate alert ... QUIC translates the alert into a connection error";
every alert is fatal. Any step on a TLS alert closes the connection with
CRYPTO_ERROR (0x0100 plus an alert code). -/
theorem alert_closes (h : Step s (.alert alert) out t) :
    t.phase = .closing ∧ t.now = s.now ∧ ∃ sent, sent < 256 ∧ out = [.closed (.crypto sent), .streamClosed] ∧
      (Error.crypto sent).code = 0x100 + sent := by
  cases h with
  | alert _ valid generic =>
    refine ⟨rfl, rfl, _, ?_, rfl, rfl⟩
    rcases generic with rfl | ⟨rfl, _⟩
    · exact valid
    · decide

/-- RFC 9001 section 4.8: the close carries the alert TLS raised or the
generic handshake_failure (40), the one generic alert the RFC names. -/
theorem alert_code (h : Step s (.alert a) out t) :
    ∃ sent, (sent = a ∨ sent = 40) ∧ out = [.closed (.crypto sent), .streamClosed] ∧
      t.closeError = .crypto sent := by
  cases h with
  | alert _ _ generic =>
    exact ⟨_, generic.imp id (fun g => g.1), rfl, rfl⟩

/-- RFC 9001 section 8.2: missing_extension is never replaced; the
connection closes with CRYPTO_ERROR 0x016d. -/
theorem missing_extension_close (h : Step s (.alert 109) out t) :
    out = [.closed (.crypto 109), .streamClosed] ∧ t.closeError = .crypto 109 := by
  cases h with
  | alert _ _ generic =>
    rcases generic with rfl | ⟨_, ne, _⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd rfl ne

/-- RFC 9001 section 8.2: every CONNECTION_CLOSE frame that carries that
close has error code 0x016d. -/
theorem missing_extension_frame (f : CloseFrame space (.crypto 109) reason frame) :
    ∃ ft phrase, frame = .connectionCloseQuic 0x016d ft phrase := by
  cases frame with
  | connectionCloseQuic code ft phrase =>
    refine ⟨ft, phrase, ?_⟩
    rcases f with ⟨_, codeOk, _⟩ | ⟨app, e, _⟩
    · rcases codeOk with e | ⟨_, ne, _⟩
      · rw [e]; rfl
      · exact absurd rfl ne
    · cases e
  | connectionCloseApp code phrase => exact absurd f.2.1 (by simp)
  | _ => exact f.elim

/-- RFC 9001 section 4.1.3: "When TLS provides keys for a higher encryption
level, if there is data from a previous encryption level that TLS has not
consumed, this MUST be treated as a connection error of type
PROTOCOL_VIOLATION." -/
theorem readSecret_unread_closes (h : Step s (.readSecret space) out t)
    (old : older.rank < space.rank) (unread : (s.crypto older).delivered < s.receiveHigh older) :
    t.phase = .closing ∧ out = [.closed .protocolViolation, .streamClosed] := by
  cases h with
  | readSecret _ _ _ _ consumed => have := consumed older old; omega
  | unreadRead => exact ⟨rfl, rfl⟩

/-- The same for write keys. -/
theorem writeSecret_unread_closes (h : Step s (.writeSecret space) out t)
    (old : older.rank < space.rank) (unread : (s.crypto older).delivered < s.receiveHigh older) :
    t.phase = .closing ∧ out = [.closed .protocolViolation, .streamClosed] := by
  cases h with
  | writeSecret _ _ _ _ _ consumed => have := consumed older old; omega
  | unreadWrite => exact ⟨rfl, rfl⟩

/-- RFC 9001 section 4.1.3: TLS bytes join the current sending level only. -/
theorem write_level (h : Step s (.write space data) out t) : space = s.tlsWriteLevel := by
  cases h with
  | write _ level => exact level

/-- RFC 9001 sections 4.1.3 and 4.1.4 (review S10): once the 1-RTT write
secret is installed, no handshake bytes can be written. A client's Finished
must be written at the Handshake level before `.writeSecret .application`. -/
theorem handshake_write_after_application (h : Step s (.writeSecret .application) out t) :
    ¬ ∃ out' u, Step t (.write .handshake data) out' u := by
  rintro ⟨out', u, w⟩
  have level := write_level w
  cases w with
  | write live =>
    cases h with
    | writeSecret => cases level
    | unreadWrite => simp [closing, Live] at live

/-- RFC 9001 section 4.1.3: "If the packet is from a previously installed
encryption level, it MUST NOT contain data that extends past the end of
previously received data in that flow." A CRYPTO frame that does so cannot be
processed by any frame step: the frame fails (`FrameFail.oldLevel`). -/
theorem old_level_extension_rejected (h : FrameStep s p (.crypto offset data) out t)
    (old : p.space.rank < s.tlsReadLevel.rank)
    (extension : s.receiveHigh p.space < offset + data.length) : False := by
  cases h with
  | crypto _ _ _ oldLevel => have := oldLevel old; omega
  | cryptoDiscard _ _ oldLevel => have := oldLevel old; omega
  | stream kind => exact kind.elim

/-! ## Agreement with TLS's side of the interface (spec done check 3)

`TlsEngine.QuicTlsService` (engines/tls/verification/TlsQuicInterface.lean)
is what a QUIC mode of the TLS engine provides. Its `sent` list is the
handshake bytes TLS hands QUIC with their level, its `received` list the
bytes QUIC delivered with the level of their packet, and `levelSecret` the
secrets per level. The theorems below show that every TLS output is a
connection input of the same type that the connection handles, and every
connection output to TLS is a TLS input. -/

section Agreement

open TlsEngine (Codec QuicTlsService messageLevel levelSecret)

/-- RFC 9001 section 4.1.3: TLS gives no handshake message the 0-RTT level. -/
theorem messageLevel_ne_zeroRtt (connected : Bool) (m : TlsEngine.Body) :
    messageLevel connected m ≠ some .zeroRtt := by
  cases m <;> cases connected <;> simp [messageLevel]

/-- Check 3, TLS to the connection: every handshake byte string TLS hands
QUIC has a level that one of the connection's packet number spaces carries,
so it is an `Event.write` of that space. -/
theorem service_sent_space {w : Codec} (svc : QuicTlsService w) (mem : (l, bytes) ∈ svc.sent) :
    ∃ space, space? l = some space ∧ levelOf space = l := by
  obtain ⟨connected, m, _, level, _⟩ := svc.sendLevel l bytes mem
  cases l with
  | zeroRtt => exact (messageLevel_ne_zeroRtt connected m level).elim
  | initial => exact ⟨.initial, rfl, rfl⟩
  | handshake => exact ⟨.handshake, rfl, rfl⟩
  | oneRtt => exact ⟨.application, rfl, rfl⟩

/-- Check 3, secrets: TLS never provides Initial secrets (RFC 9001 section
5.2: "Initial packets apply the packet protection process, but use a secret
derived from the Destination Connection ID field"). -/
theorem service_secret_initial (c : TlsEngine.State) (fromClient : Bool) :
    levelSecret c .initial fromClient = none := rfl

/-- The connection has no step on an Initial read secret: it derives
Initial keys itself. -/
theorem no_initial_read_secret (h : Step s (.readSecret .initial) out t) : False := by
  cases h with
  | readSecret _ notInitial => exact notInitial rfl
  | unreadRead _ old => simp [Space.rank] at old

/-- The same for an Initial write secret. -/
theorem no_initial_write_secret (h : Step s (.writeSecret .initial) out t) : False := by
  cases h with
  | writeSecret _ notInitial => exact notInitial rfl
  | unreadWrite _ old => simp [Space.rank] at old

/-- Check 3, 0-RTT: this connection has no 0-RTT keys or space (see the
INTERFACE of QuicConnEngineSpec.lean), so a TLS stack in QUIC mode must hold
no early traffic keys. Then it reports no 0-RTT secret. -/
theorem service_secret_zeroRtt (c : TlsEngine.State) (fromClient : Bool)
    (noEarly : c.earlyWrite = none ∧ c.earlyRead = none) :
    levelSecret c .zeroRtt fromClient = none := by
  simp [levelSecret, noEarly.1, noEarly.2]

/-- Check 3, secrets: with no early keys, every secret TLS reports is for a
Handshake or 1-RTT level, which is an `Event.readSecret` or
`Event.writeSecret` of a non-Initial space. -/
theorem service_secret_space (c : TlsEngine.State) (fromClient : Bool) (secret : TlsEngine.Bytes)
    (h : levelSecret c l fromClient = some secret) (noEarly : c.earlyWrite = none ∧ c.earlyRead = none) :
    ∃ space, space? l = some space ∧ space ≠ .initial := by
  cases l with
  | initial => cases h
  | zeroRtt => rw [service_secret_zeroRtt c fromClient noEarly] at h; cases h
  | handshake => exact ⟨.handshake, rfl, by decide⟩
  | oneRtt => exact ⟨.application, rfl, by decide⟩

/-- Check 3, secrets: every secret a QUIC-mode TLS hands the connection
(`QuicTlsService.secrets`) is for a Handshake or 1-RTT level, so it is an
`Event.readSecret` or `Event.writeSecret` of a non-Initial space. The TLS
side holds no early keys (`QuicTlsService.noEarlyKeys`) since its mode offers
no 0-RTT (`zeroRtt = false`; the connection has no 0-RTT space). -/
theorem service_secrets_space {w : Codec} (svc : QuicTlsService w) (off : svc.zeroRtt = false)
    (mem : (l, fromClient, secret) ∈ svc.secrets) :
    ∃ space, space? l = some space ∧ space ≠ .initial := by
  obtain ⟨c, held, agree⟩ := svc.secretsAgree l fromClient secret mem
  exact service_secret_space c fromClient secret agree (svc.noEarlyKeys off c held)

/-- Check 3, secrets: while live, the connection takes every Handshake or
1-RTT read secret TLS reports for a level it has not yet installed or
discarded: it installs the keys, or closes with PROTOCOL_VIOLATION if an
older level still has unread data (RFC 9001 section 4.1.3). -/
theorem read_secret_taken (live : Live s.phase) (later : space ≠ .initial)
    (negotiated : s.role = .server → s.versionKnown = true)
    (fresh : s.discarded space = false ∧ s.readKeys space = false)
    (sane : ∀ older, (s.crypto older).delivered ≤ s.receiveHigh older) :
    ∃ out t, Step s (.readSecret space) out t := by
  classical
  by_cases consumed : ∀ older : Space, older.rank < space.rank →
      (s.crypto older).delivered = s.receiveHigh older
  · exact ⟨_, _, .readSecret live later negotiated fresh consumed⟩
  · have unread : ∃ older : Space, older.rank < space.rank ∧
        (s.crypto older).delivered < s.receiveHigh older := by
      apply Classical.byContradiction
      intro none_
      apply consumed
      intro older old
      apply Classical.byContradiction
      intro differ
      exact none_ ⟨older, old, Nat.lt_of_le_of_ne (sane older) differ⟩
    obtain ⟨older, old, lt⟩ := unread
    exact ⟨_, _, .unreadRead live old lt (Nat.le_refl (3 * s.pto))⟩

/-- Check 3, connection to TLS: the deliveries a run makes to TLS, as the
pairs of level and bytes TLS's `QuicTlsService.received` lists. -/
def deliveryOf : Effect → Option (TlsEngine.Level × List UInt8)
  | .crypto space _ data => some (levelOf space, data)
  | _ => none

/-- The deliveries of the steps before `n`, in order. -/
def Deliveries (run : Run) : Nat → List (TlsEngine.Level × List UInt8)
  | 0 => []
  | n + 1 => Deliveries run n ++ (run.output n).filterMap deliveryOf

/-- The bytes of the deliveries at level `l`, in order. -/
def LevelBytes (l : TlsEngine.Level) (xs : List (TlsEngine.Level × List UInt8)) : List UInt8 :=
  (xs.filter (fun x => decide (x.1 = l))).flatMap (·.2)

theorem levelBytes_output (sp : Space) :
    ∀ out : List Effect, LevelBytes (levelOf sp) (out.filterMap deliveryOf) = DeliveredData sp out
  | [] => rfl
  | e :: rest => by
      have ih := levelBytes_output sp rest
      cases e with
      | crypto space offset data =>
          by_cases same : space = sp
          · subst same
            simp_all [LevelBytes, deliveryOf, DeliveredData]
          · have : levelOf space ≠ levelOf sp := fun h => same (levelOf_injective h)
            simp_all [LevelBytes, deliveryOf, DeliveredData]
      | _ => exact ih

/-- Check 3, connection to TLS: the deliveries at each level are exactly the
in-order byte stream the connection received at that level
(`run_receive_stream`, `delivered_from_peer`), and no delivery is at 0-RTT. -/
theorem deliveries_levels (run : Run) (sp : Space) :
    ∀ n, LevelBytes (levelOf sp) (Deliveries run n) = TlsReceived run sp n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [Deliveries, TlsReceived]
      rw [← ih, ← levelBytes_output sp (run.output n)]
      simp [LevelBytes, List.filter_append, List.flatMap_append]

theorem deliveries_not_zeroRtt (run : Run) :
    ∀ n l bytes, (l, bytes) ∈ Deliveries run n → l ≠ .zeroRtt := by
  intro n
  induction n with
  | zero => intro _ _ mem; cases mem
  | succ n ih =>
      intro l bytes mem
      simp only [Deliveries, List.mem_append, List.mem_filterMap] at mem
      rcases mem with old | ⟨e, _, he⟩
      · exact ih l bytes old
      · cases e <;> simp [deliveryOf] at he
        obtain ⟨rfl, -⟩ := he
        exact levelOf_ne_zeroRtt _

/-- The connection's TLS writes are TLS's output: every `Event.write` of a
run is an entry of `QuicTlsService.sent` at the level of its space. -/
def WritesFrom {w : Codec} (svc : QuicTlsService w) (run : Run) : Prop :=
  ∀ n space data, run.event n = .write space data → (levelOf space, data) ∈ svc.sent

/-- A byte stream of whole handshake messages splits into exactly those
messages, with nothing pending (RFC 8446 section 5.1, by the prefix-free
handshake grammar). -/
theorem splits_whole :
    ∀ {xs msgs : List Tls.Handshake} {pending : List UInt8},
      (∀ x ∈ xs, Tls.handshakeG.syn x) →
      Tls.StreamSplits (xs.flatMap Tls.handshakeG.enc) msgs pending → msgs = xs ∧ pending = []
  | xs, [], pending, _, ⟨_, eq, whole⟩ => by
      cases xs with
      | nil => simp at eq; exact ⟨rfl, by simp [eq]⟩
      | cons x rest =>
          exfalso
          apply whole
          refine ⟨x, rest.flatMap Tls.handshakeG.enc, ‹∀ x ∈ _, _› x (by simp), ?_⟩
          simpa using eq.symm
  | xs, m :: ms, pending, syn, ⟨msyn, eq, whole⟩ => by
      cases xs with
      | nil =>
          exfalso
          simp [Tls.handshakeG, Tls.u8] at eq
      | cons x rest =>
          simp only [List.flatMap_cons, List.append_assoc] at eq
          obtain ⟨same, tail⟩ := Tls.handshakeG_prefixFree x m _ _ (syn x (by simp))
            (msyn m (by simp)) eq
          subst same
          obtain ⟨msgs, rest'⟩ := splits_whole (xs := rest) (msgs := ms) (pending := pending)
            (fun y hy => syn y (by simp [hy]))
            ⟨fun y hy => msyn y (by simp [hy]), tail, whole⟩
          exact ⟨by rw [msgs], rest'⟩

/-- RFC 9001 section 4.1.3: under the fit, the bytes TLS handed the
connection at each space are whole handshake messages, each one TLS sent at
the level of that space. -/
theorem sent_messages {w : Codec} (svc : QuicTlsService w) (run : Run) (fit : WritesFrom svc run)
    (space : Space) :
    ∀ n, ∃ xs : List Tls.Handshake,
      (∀ x ∈ xs, Tls.handshakeG.syn x ∧ ∃ m connected, x = ⟨m.msgType, m.enc⟩ ∧
        messageLevel connected m = some (levelOf space) ∧ (levelOf space, w.encode m) ∈ svc.sent) ∧
      TlsSent run space n = xs.flatMap Tls.handshakeG.enc := by
  intro n
  induction n with
  | zero => exact ⟨[], by simp, rfl⟩
  | succ n ih =>
      obtain ⟨xs, good, eq⟩ := ih
      cases hev : run.event n with
      | write level data =>
          by_cases same : level = space
          · subst same
            have entry := fit n level data hev
            obtain ⟨connected, m, encoded, levelOk, short⟩ := svc.sendLevel _ data entry
            refine ⟨xs ++ [⟨m.msgType, m.enc⟩], fun x hx => ?_, ?_⟩
            · rcases List.mem_append.mp hx with old | new
              · exact good x old
              · simp only [List.mem_singleton] at new
                subst new
                exact ⟨by simpa [Tls.handshakeG] using short, m, connected, rfl, levelOk,
                  encoded ▸ entry⟩
            · simp [TlsSent, hev, eq, encoded, TlsEngine.Codec.encode, List.flatMap_append]
          · exact ⟨xs, good, by simp [TlsSent, hev, same, eq]⟩
      | _ => exact ⟨xs, good, by simp [TlsSent, hev, eq]⟩

/-- RFC 9001 sections 4.1.3 and 8.4: QUIC carries only handshake messages.
Under the fit, each level's sending stream splits into whole messages TLS
sent at that level, with nothing left over: there is no TLS record layer,
so no ChangeCipherSpec or other content type can be carried. -/
theorem service_stream_splits {w : Codec} (svc : QuicTlsService w) (run : Run)
    (fit : WritesFrom svc run) (space : Space) (n : Nat) :
    ∃ xs, Tls.StreamSplits (TlsSent run space n) xs [] ∧
      ∀ x ∈ xs, ∃ m connected, x = ⟨m.msgType, m.enc⟩ ∧ messageLevel connected m = some (levelOf space) := by
  obtain ⟨xs, good, eq⟩ := sent_messages svc run fit space n
  refine ⟨xs, ⟨fun x hx => (good x hx).1, by simp [eq], ?_⟩, fun x hx => ?_⟩
  · rintro ⟨m, rest, _, bad⟩
    simp [Tls.handshakeG, Tls.u8] at bad
  · obtain ⟨m, connected, same, level, _⟩ := (good x hx).2
    exact ⟨m, connected, same, level⟩

/-- RFC 9001 section 4.1.3: under the fit, every message in a sending
stream of the connection is one TLS sent, at the level of that stream's
packet number space. -/
theorem service_messages {w : Codec} (svc : QuicTlsService w) (run : Run) (fit : WritesFrom svc run)
    (msg : TlsMessageAt (TlsSent run space n) k m) :
    ∃ b connected, m = ⟨b.msgType, b.enc⟩ ∧ messageLevel connected b = some (levelOf space) ∧
      (levelOf space, w.encode b) ∈ svc.sent := by
  obtain ⟨xs, good, eq⟩ := sent_messages svc run fit space n
  obtain ⟨msgs, pending, splits, at_⟩ := msg
  rw [eq] at splits
  obtain ⟨rfl, -⟩ := splits_whole (fun x hx => (good x hx).1) splits
  exact (good m (List.mem_of_getElem? at_)).2

/-- Check 3, TLS's `sendLevel` meets the connection's TLS contract: under the
fit, no message the connection carries is a TLS KeyUpdate (RFC 9001 section
6: "Endpoints MUST NOT send a TLS KeyUpdate message") or an EndOfEarlyData
(section 8.3: "Clients MUST NOT send the EndOfEarlyData message"). These are
the KeyUpdate and EndOfEarlyData clauses of `TlsSendOk`, which
`TlsContract.sends` requires. -/
theorem service_sends_ok {w : Codec} (svc : QuicTlsService w) (run : Run) (fit : WritesFrom svc run)
    (msg : TlsMessageAt (TlsSent run space n) k m) :
    m.msgType ≠ Tls.HsType.keyUpdate ∧ m.msgType ≠ Tls.HsType.endOfEarlyData := by
  obtain ⟨b, connected, rfl, level, _⟩ := service_messages svc run fit msg
  cases b <;> cases connected <;>
    simp_all [messageLevel, Tls.Body.msgType, Tls.HsType.keyUpdate, Tls.HsType.endOfEarlyData,
      Tls.HsType.clientHello, Tls.HsType.serverHello, Tls.HsType.encryptedExtensions,
      Tls.HsType.certificateRequest, Tls.HsType.certificate, Tls.HsType.certificateVerify,
      Tls.HsType.finished, Tls.HsType.newSessionTicket]

/-- RFC 9001 section 8.4: "A client MUST NOT request the use of the TLS 1.3
compatibility mode." With TLS's `QuicTlsService.noCompatibility`, every
ClientHello the connection carries, however it is parsed, has an empty
legacy_session_id: the compatibility clause of `TlsSendOk`, which
`TlsContract.sends` requires. -/
theorem service_no_compatibility {w : Codec} (svc : QuicTlsService w) (run : Run)
    (fit : WritesFrom svc run)
    (msg : TlsMessageAt (TlsSent run space n) k m) (hello : m.msgType = Tls.HsType.clientHello)
    (parsed : Tls.clientHelloG.Parses m.body ch) : ch.legacySessionId = [] := by
  obtain ⟨b, connected, rfl, level, entry⟩ := service_messages svc run fit msg
  cases b with
  | clientHello sent =>
      apply svc.noCompatibility _ _ ch entry _ parsed.1
      have body : Tls.clientHelloG.enc ch = Tls.clientHelloG.enc sent := parsed.2
      simp [TlsEngine.Codec.encode, Tls.Body.enc, Tls.Body.msgType, body]
  | _ => simp [Tls.Body.msgType, Tls.HsType.clientHello, Tls.HsType.serverHello,
      Tls.HsType.endOfEarlyData, Tls.HsType.encryptedExtensions, Tls.HsType.certificateRequest,
      Tls.HsType.certificate, Tls.HsType.certificateVerify, Tls.HsType.finished,
      Tls.HsType.newSessionTicket, Tls.HsType.keyUpdate] at hello

/-- RFC 9001 section 4.6.1: "Servers MUST NOT send the early_data extension
with a max_early_data_size field set to any value other than 0xffffffff".
With TLS's `QuicTlsService.ticketEarlyData`, every NewSessionTicket the
connection carries, however it is parsed, has early_data absent or set to
the sentinel: the ticket clause of `TlsSendOk`, which `TlsContract.sends`
requires. -/
theorem service_ticket_ok {w : Codec} (svc : QuicTlsService w) (run : Run)
    (writes : WritesFrom svc run) (at_ : TlsMessageAt (TlsSent run space n) k m)
    (ticket : m.msgType = Tls.HsType.newSessionTicket) :
    ∀ t, Tls.newSessionTicketG.Parses m.body t → ∀ limit,
      Tls.ExtIs t.extensions Tls.ExtType.earlyData Tls.earlyDataNST limit → limit = 0xffffffff := by
  intro t parsed limit ext
  obtain ⟨b, connected, rfl, level, entry⟩ := service_messages svc run writes at_
  cases b with
  | newSessionTicket sent =>
      refine (svc.ticketEarlyData _ _ t entry ?_ parsed.1).2 limit ext
      have body : Tls.newSessionTicketG.enc t = Tls.newSessionTicketG.enc sent := parsed.2
      simp [TlsEngine.Codec.encode, Tls.Body.enc, Tls.Body.msgType, body]
  | _ => simp [Tls.Body.msgType, Tls.HsType.clientHello, Tls.HsType.serverHello,
      Tls.HsType.endOfEarlyData, Tls.HsType.encryptedExtensions, Tls.HsType.certificateRequest,
      Tls.HsType.certificate, Tls.HsType.certificateVerify, Tls.HsType.finished,
      Tls.HsType.newSessionTicket, Tls.HsType.keyUpdate] at ticket

/-- RFC 9001 section 4.4: "A server MUST NOT use post-handshake client
authentication". With TLS's `QuicTlsService.noPostHandshakeAuth`, no message
the connection carries in its Application space is a CertificateRequest: the
CertificateRequest clause of `TlsSendOk`, which `TlsContract.sends` requires. -/
theorem service_no_post_handshake_auth {w : Codec} (svc : QuicTlsService w) (run : Run)
    (fit : WritesFrom svc run) (msg : TlsMessageAt (TlsSent run .application n) k m) :
    m.msgType ≠ Tls.HsType.certificateRequest := by
  obtain ⟨b, connected, rfl, level, entry⟩ := service_messages svc run fit msg
  cases b with
  | certificateRequest cr =>
      exact fun _ => svc.noPostHandshakeAuth _ _ cr entry rfl rfl
  | _ =>
      cases connected <;> simp [Tls.Body.msgType, Tls.HsType.clientHello, Tls.HsType.serverHello,
        Tls.HsType.endOfEarlyData, Tls.HsType.encryptedExtensions, Tls.HsType.certificateRequest,
        Tls.HsType.certificate, Tls.HsType.certificateVerify, Tls.HsType.finished,
        Tls.HsType.newSessionTicket, Tls.HsType.keyUpdate]

/-- RFC 9001 section 4.1.3, on the connection's run: a well-formed handshake
message the connection delivered at a level, which TLS's walk did not take at
that level, ends the connection by a TLS alert at the same clock value.
The connection frames handshake messages (`Tls.StreamSplits`: type and
24-bit length) and parses nothing inside them, so a delivery says nothing
about the body's well-formedness; that is a premise on the message
(`Tls.Body.syn`), as in TLS's `QuicTlsService.receiveLevel`. A malformed
body is TLS's decode_error, which `QuicTlsService` does not state. -/
def ReceiveLevelOk {w : Codec} (svc : QuicTlsService w) (run : Run) : Prop :=
  ∀ space n k (b : TlsEngine.Body), (∃ h, Tls.Body.syn h b) →
    TlsDelivered run space n k ⟨b.msgType, b.enc⟩ →
    TlsEngine.QuicEvent.took (levelOf space) b ∉ svc.events →
    EndsNow run (n + 1) (fun e => ∃ alert, e = .alert alert)

/-- RFC 9001 section 4.1.3: a message no handshake state allows at a level
is never taken at that level by a walk of the engine. -/
theorem not_taken_of_level {w : Codec} (svc : QuicTlsService w) {b : TlsEngine.Body}
    {level : TlsEngine.Level} (wrong : ∀ connected, messageLevel connected b ≠ some level) :
    TlsEngine.QuicEvent.took level b ∉ svc.events := by
  intro mem
  obtain ⟨i, hi, at_⟩ := List.getElem_of_mem mem
  obtain ⟨c, _, lvl⟩ := svc.walk_level_took (i := i) (by rw [List.getElem?_eq_getElem hi, at_])
  exact wrong _ lvl

/-- The receive half of the fit: every handshake message the connection's
deliveries complete at a space is an entry of `QuicTlsService.received` at
the level of that space. -/
def ReadsInto {w : Codec} (svc : QuicTlsService w) (run : Run) : Prop :=
  ∀ space n k (b : TlsEngine.Body), TlsDelivered run space n k ⟨b.msgType, b.enc⟩ →
    (levelOf space, w.encode b) ∈ svc.received

/-- The stack's wiring of TLS rejections: when TLS rejects a message the
connection's deliveries of step `n` completed with alert `a`
(`QuicTlsService.rejects`), the stack hands the connection that alert
before any further TLS progress and at the same clock value. RFC 9001
section 4.8: every alert is fatal, and the connection error is the
AlertDescription added to 0x0100, so the alert value must reach it. This is
about the rejections TLS reports, not about levels. -/
def AlertsOn {w : Codec} (svc : QuicTlsService w) (run : Run) : Prop :=
  ∀ space n k (b : TlsEngine.Body) (a : UInt8), TlsDelivered run space n k ⟨b.msgType, b.enc⟩ →
    svc.rejects (levelOf space) (w.encode b) = some a →
    EndsNow run (n + 1) (fun e => e = .alert a.toNat)

theorem EndsNow.weaken {run : Run} {n : Nat} {ends ends' : Event → Prop}
    (h : EndsNow run n ends) (sub : ∀ e, ends e → ends' e) : EndsNow run n ends' := by
  obtain ⟨k, order, now, ending, quiet⟩ := h
  exact ⟨k, order, now, ending.imp_left (sub _), quiet⟩

/-- RFC 9001 section 4.1.3: `ReceiveLevelOk` follows from TLS's
`QuicTlsService.receiveLevel` (a message received at a level no handshake
state allows is rejected), given that the connection's deliveries reach
that TLS (`ReadsInto`) and that the stack turns its rejections into alerts
(`AlertsOn`). -/
theorem service_receive_level {w : Codec} (svc : QuicTlsService w) (run : Run)
    (reads : ReadsInto svc run) (alerts : AlertsOn svc run) : ReceiveLevelOk svc run := by
  intro space n k b syn delivered wrong
  have rejected := svc.receiveLevel _ b syn (reads space n k b delivered) wrong
  obtain ⟨a, some_⟩ := Option.isSome_iff_exists.mp rejected
  exact EndsNow.weaken (alerts space n k b a delivered some_) (fun e same => ⟨_, same⟩)

/-- RFC 9001 section 8.2: "endpoints that receive ClientHello or
EncryptedExtensions messages without the quic_transport_parameters extension
MUST close the connection with an error of type 0x016d (equivalent to a
fatal TLS missing_extension alert". A delivered ClientHello without it ends
the connection by an alert at the clock value of its delivery, by TLS's
`QuicTlsService.transportParameters`. The alert is 109 when the extension is
the hello's only fault (TLS's `missingTransport_fault`); when the hello also
fails an earlier check, for example supported_versions (RFC 8446 section
4.2.1, also a MUST), the alert is that check's. -/
theorem service_missing_parameters {w : Codec} (svc : QuicTlsService w) (run : Run)
    (reads : ReadsInto svc run) (alerts : AlertsOn svc run)
    (delivered : TlsDelivered run space n k
      ⟨(Tls.Body.clientHello ch).msgType, (Tls.Body.clientHello ch).enc⟩)
    (syn : Tls.clientHelloG.syn ch)
    (missing : ¬ TlsEngine.Has ch.exts TlsEngine.transportParametersType) :
    ∃ a, EndsNow run (n + 1) (fun e => e = .alert a) := by
  obtain ⟨a, refused⟩ :=
    svc.transportParameters.2.2.1 _ ch (reads space n k _ delivered) syn missing
  exact ⟨a.toNat, alerts space n k _ a delivered refused⟩

/-- The same for EncryptedExtensions (RFC 9001 section 8.2). -/
theorem service_missing_parameters_ee {w : Codec} (svc : QuicTlsService w) (run : Run)
    (reads : ReadsInto svc run) (alerts : AlertsOn svc run)
    (delivered : TlsDelivered run space n k
      ⟨(Tls.Body.encryptedExtensions ee).msgType, (Tls.Body.encryptedExtensions ee).enc⟩)
    (syn : Tls.encryptedExtensionsG.syn ee)
    (missing : ¬ TlsEngine.Has ee TlsEngine.transportParametersType) :
    EndsNow run (n + 1) (fun e => e = .alert 109) :=
  alerts space n k _ 109 delivered
    (svc.transportParameters.2.2.2 _ ee (reads space n k _ delivered) syn missing)

/-- The completion half of the fit: the connection takes a handshake
completion only from a TLS state with both Finished messages done, and the
application protocol it carries is the one that state selected
(`TlsEngine.State.selectedAlpn`, read from the EncryptedExtensions; `none`
when TLS negotiated no protocol). RFC 9001 sections 4.1.1 and 8.1: the
application protocol is negotiated by the TLS handshake, so QUIC reports the
one TLS selected, not any name its own configuration accepts. -/
def CompletesFrom {w : Codec} (svc : QuicTlsService w) (run : Run) : Prop :=
  ∀ n protocol, run.event n = .complete true true protocol →
    ∃ c ∈ svc.states, c.serverFinished = true ∧ c.clientFinished = true ∧
      c.selectedAlpn = protocol

/-- RFC 9001 section 4.1.1: "the TLS handshake is considered complete when
the TLS stack has reported that the handshake is complete. This happens when
the TLS stack has both sent a Finished message and verified the peer's
Finished message." Under the fit, every completion the connection takes is
backed by a TLS state with both Finished flags, and TLS reported the
handshake complete. -/
theorem service_completes {w : Codec} (svc : QuicTlsService w) (run : Run)
    (completes : CompletesFrom svc run) (event : run.event n = .complete true true protocol) :
    (∃ c ∈ svc.states, c.serverFinished = true ∧ c.clientFinished = true) ∧
      svc.completed = true := by
  obtain ⟨c, mem, server, client, _⟩ := completes n protocol event
  exact ⟨⟨c, mem, server, client⟩, svc.complete.mpr ⟨c, mem, server, client⟩⟩

/-- RFC 9001 section 8.1: under the fit, the application protocol of every
completion is the one a completed TLS state selected. -/
theorem service_protocol {w : Codec} (svc : QuicTlsService w) (run : Run)
    (completes : CompletesFrom svc run) (event : run.event n = .complete true true protocol) :
    ∃ c ∈ svc.states, c.serverFinished = true ∧ c.clientFinished = true ∧
      c.selectedAlpn = protocol :=
  completes n protocol event

/-- RFC 9001 section 8.1: when every completed TLS state selected `chosen`,
a completion carrying another protocol breaks the fit, even when the
connection's own configuration accepts that protocol (the old fit only
asked that TLS reported completion). -/
theorem other_protocol_unfit {w : Codec} (svc : QuicTlsService w) (run : Run)
    (selected : ∀ c ∈ svc.states, c.serverFinished = true → c.clientFinished = true →
      c.selectedAlpn = some chosen)
    (differs : other ≠ chosen) (event : run.event n = .complete true true (some other)) :
    ¬ CompletesFrom svc run := by
  intro completes
  obtain ⟨c, mem, server, client, same⟩ := completes n _ event
  rw [selected c mem server client] at same
  exact differs (Option.some.inj same).symm

/-- RFC 9001 section 8.1: the connection establishes with the protocol TLS
selected. A completion step that establishes (`Step.completeClient`,
`Step.completeServer`) names a protocol this endpoint accepts, and under the
fit it is the selection of a completed TLS state. -/
theorem established_protocol {w : Codec} (svc : QuicTlsService w) (run : Run)
    (completes : CompletesFrom svc run) (event : run.event n = .complete true true protocol)
    (step : Step s (.complete true true protocol) out t) (mem : Effect.established ∈ out) :
    ∃ chosen, protocol = some chosen ∧ chosen ∈ s.config.protocols ∧
      ∃ c ∈ svc.states, c.serverFinished = true ∧ c.clientFinished = true ∧
        c.selectedAlpn = some chosen := by
  obtain ⟨c, cmem, server, client, same⟩ := completes n protocol event
  have accepted : ∃ chosen, protocol = some chosen ∧ chosen ∈ s.config.protocols := by
    cases step with
    | completeClient _ _ _ _ alpn => exact alpn
    | completeServer _ _ _ _ alpn => exact alpn
    | missingParameters => simp at mem
    | noProtocol => simp at mem
  obtain ⟨chosen, rfl, offered⟩ := accepted
  exact ⟨chosen, rfl, offered, c, cmem, server, client, same⟩

/-- RFC 9001 section 8.2: the extensions of the peer's handshake message that
carries quic_transport_parameters: the ClientHello a server takes, the
EncryptedExtensions a client takes. -/
def PeerExtensions (receiver : Role) : TlsEngine.Body → Option (List Tls.Extension)
  | .clientHello ch => if receiver = .server then some ch.exts else none
  | .encryptedExtensions ee => if receiver = .client then some ee else none
  | _ => none

/-- The parameters half of the fit: every peer parameter record the
connection takes is the reading (`ParametersDecode`, from the peer's role) of
the extension_data of quic_transport_parameters in a peer handshake message
TLS took. RFC 9001 section 8.2: the transport parameters are carried in that
extension and authenticated by the handshake; RFC 9000 section 18 gives
their encoding. -/
def ParametersFrom {w : Codec} (svc : QuicTlsService w) (run : Run) : Prop :=
  ∀ n p, run.event n = .parameters p →
    ∃ level m exts body ps, TlsEngine.QuicEvent.took level m ∈ svc.events ∧
      PeerExtensions (run.state n).role m = some exts ∧
      Tls.findExt exts TlsEngine.transportParametersType = some body ∧
      TransportParametersEnc ps body ∧ ParametersDecode (run.state n).role.peer ps p

/-- RFC 9000 sections 18 and 18.2; RFC 9001 section 8.2: when every peer
message TLS took carries the same extension_data, whose initial_max_data
reads `credit`, a parameter record with any other initial_max_data breaks
the fit. The reading is unique (`transport_parameters_unique`,
`integer_parameter_unique`), so the connection cannot take a credit the peer
did not send. -/
theorem changed_credit_unfit {w : Codec} (svc : QuicTlsService w) (run : Run)
    {ps0 : List (Nat × List UInt8)} {body0 : List UInt8} {credit : Nat}
    (encoded : TransportParametersEnc ps0 body0)
    (reads : IntegerParameter ps0 0x04 credit 0)
    (alone : ∀ level m exts body, TlsEngine.QuicEvent.took level m ∈ svc.events →
      PeerExtensions (run.state n).role m = some exts →
      Tls.findExt exts TlsEngine.transportParametersType = some body → body = body0)
    (event : run.event n = .parameters p) (changed : p.initialMaxData ≠ credit) :
    ¬ ParametersFrom svc run := by
  intro fits
  obtain ⟨level, m, exts, body, ps, took, peer, found, enc, decode⟩ := fits n p event
  have same := alone level m exts body took peer found
  subst same
  have lists := transport_parameters_unique enc encoded
  subst lists
  exact changed (integer_parameter_unique decode.2.2.2.2.2.1 reads)

/-- RFC 9001 section 8.2; RFC 9000 section 18.2: under the fit, the
initial_max_data the connection takes is the one a peer handshake message
TLS took carries. -/
theorem service_credit {w : Codec} (svc : QuicTlsService w) (run : Run)
    (fits : ParametersFrom svc run) (event : run.event n = .parameters p) :
    ∃ level m exts body ps, TlsEngine.QuicEvent.took level m ∈ svc.events ∧
      PeerExtensions (run.state n).role m = some exts ∧
      Tls.findExt exts TlsEngine.transportParametersType = some body ∧
      TransportParametersEnc ps body ∧ IntegerParameter ps 0x04 p.initialMaxData 0 := by
  obtain ⟨level, m, exts, body, ps, took, peer, found, enc, decode⟩ := fits n p event
  exact ⟨level, m, exts, body, ps, took, peer, found, enc, decode.2.2.2.2.2.1⟩

/-! RFC 9000 section 18: a client's parameters, initial_max_data 1000 and
initial_source_connection_id `01 02`, as a server reads them. The record
passes the server's checks (`ParameterValues .server`). The same bytes never
read as initial_max_data 2000. -/

/-- The sequence of the protocol spec's example. -/
def sampleParameters : List (Nat × List UInt8) := [(0x04, ofHex "43e8"), (0x0f, ofHex "0102")]

/-- Its bytes. -/
def sampleBody : List UInt8 := ofHex "040243e80f020102"

/-- The record a server reads from it. -/
def sampleRecord : Parameters :=
  { identifiers := [0x04, 0x0f], sourceId := some (ofHex "0102"), originalId := none,
    retryId := none, resetToken := none, preferredAddress := none, preferredAddresses := [],
    disableActiveMigration := false, maxIdleTimeout := 0, maxUdpPayload := 65527,
    ackDelayExponent := 3, maxAckDelay := 25, activeIdLimit := 2, bidiStreams := 0,
    uniStreams := 0, initialMaxData := 1000, initialMaxStreamDataBidiLocal := 0,
    initialMaxStreamDataBidiRemote := 0, initialMaxStreamDataUni := 0 }

theorem sample_encoded : TransportParametersEnc sampleParameters sampleBody := by
  have split : sampleBody = (ofHex "0402" ++ ofHex "43e8") ++
      ((ofHex "0f02" ++ ofHex "0102") ++ []) := by decide
  rw [split]
  exact .cons ⟨ofHex "0402", .cons (b := ofHex "04") ⟨0, by decide⟩
      (.cons (b := ofHex "02") ⟨0, by decide⟩ .nil), rfl⟩
    (.cons ⟨ofHex "0f02", .cons (b := ofHex "0f") ⟨0, by decide⟩
      (.cons (b := ofHex "02") ⟨0, by decide⟩ .nil), rfl⟩ .nil)

theorem sample_decodes : ParametersDecode .client sampleParameters sampleRecord := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ⟨1, by decide⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨rfl, ?_⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  intro value found
  simp [parameterValue, sampleParameters] at found

theorem sample_values : ParameterValues .server sampleRecord := by
  simp [ParameterValues, sampleRecord]
  decide

theorem sample_credit : IntegerParameter sampleParameters 0x04 1000 0 := ⟨1, by decide⟩

/-- RFC 9000 section 18.2: the sample bytes never read as initial_max_data
2000, the credit a fit-breaking record would carry. -/
theorem sample_not_double (decode : ParametersDecode .client ps p)
    (encoded : TransportParametersEnc ps sampleBody) : p.initialMaxData ≠ 2000 := by
  have lists := transport_parameters_unique encoded sample_encoded
  subst lists
  have := integer_parameter_unique decode.2.2.2.2.2.1 sample_credit
  omega

/-- The other half of the parameters fit: the connection takes
`.unreadableParameters` only for the quic_transport_parameters
extension_data of a peer handshake message TLS took, when those bytes have
no reading. -/
def UnreadableFrom {w : Codec} (svc : QuicTlsService w) (run : Run) : Prop :=
  ∀ n, run.event n = .unreadableParameters →
    ∃ level m exts body, TlsEngine.QuicEvent.took level m ∈ svc.events ∧
      PeerExtensions (run.state n).role m = some exts ∧
      Tls.findExt exts TlsEngine.transportParametersType = some body ∧
      Unreadable (run.state n).role.peer body

/-- The stack's wiring of an unreadable body, in the shape of `AlertsOn`:
when TLS took a peer message the deliveries of step `n` completed, and its
quic_transport_parameters extension_data has no reading, the stack hands
the connection `.unreadableParameters` before any further TLS progress and
at the same clock value. RFC 9000 section 7.4. -/
def UnreadableOn {w : Codec} (svc : QuicTlsService w) (run : Run) : Prop :=
  ∀ space n k (b : TlsEngine.Body) exts body,
    TlsDelivered run space n k ⟨b.msgType, b.enc⟩ →
    TlsEngine.QuicEvent.took (levelOf space) b ∈ svc.events →
    PeerExtensions (run.state n).role b = some exts →
    Tls.findExt exts TlsEngine.transportParametersType = some body →
    Unreadable (run.state n).role.peer body →
    EndsNow run (n + 1) (fun e => e = .unreadableParameters)

/-- RFC 9000 sections 7.4 and 20.1: the step closes with
TRANSPORT_PARAMETER_ERROR and nothing else. -/
theorem unreadable_closes {s t : Machine} {out : List Effect}
    (h : Step s .unreadableParameters out t) :
    ∃ period, out = [.closed .transportParameter, .streamClosed] ∧
      t = closing s .transportParameter [] period := by
  cases h with
  | unreadableParameters _ _ => exact ⟨_, rfl, rfl⟩

/-- RFC 9000 section 7.4: when every quic_transport_parameters body TLS took
has no reading, a run that takes any `.parameters p` breaks the fit. The
connection cannot make up a record for bytes that have none. -/
theorem unreadable_parameters_unfit {w : Codec} (svc : QuicTlsService w) (run : Run)
    (alone : ∀ level m exts body, TlsEngine.QuicEvent.took level m ∈ svc.events →
      PeerExtensions (run.state n).role m = some exts →
      Tls.findExt exts TlsEngine.transportParametersType = some body →
      Unreadable (run.state n).role.peer body)
    (event : run.event n = .parameters p) : ¬ ParametersFrom svc run := by
  intro fits
  obtain ⟨level, m, exts, body, ps, took, peer, found, enc, decode⟩ := fits n p event
  exact alone level m exts body took peer found ⟨ps, p, enc, decode⟩

/-- initial_max_data (0x04) with Length 2 and one byte of value. -/
def truncatedBody : List UInt8 := ofHex "040243"

/-- RFC 9000 section 18, Figure 21: the Length field promises two bytes and
one follows, so the bytes are no parameter sequence. -/
theorem truncated_no_sequence : ¬ ∃ ps, TransportParametersEnc ps truncatedBody := by
  intro ⟨ps, enc⟩
  generalize e : truncatedBody = x at enc
  cases enc with
  | nil => exact absurd e (by decide)
  | @cons id value b ps bs first rest =>
    obtain ⟨hd, henc, rfl⟩ := first
    cases henc with
    | cons idEnc more =>
      cases more with
      | cons lengthEnc done =>
        cases done
        have four : VarintEnc 4 (ofHex "04") := ⟨0, by decide⟩
        have two : VarintEnc 2 (ofHex "02") := ⟨0, by decide⟩
        have split : truncatedBody = ofHex "04" ++ (ofHex "02" ++ ofHex "43") := by decide
        rw [split] at e
        simp only [List.append_nil, List.append_assoc] at e
        obtain ⟨-, -, afterId⟩ := varint_front four idEnc e
        obtain ⟨length, -, afterLength⟩ := varint_front two lengthEnc afterId
        have := congrArg List.length afterLength
        simp only [List.length_append] at this
        have one : (ofHex "43").length = 1 := by decide
        omega

theorem truncated_unreadable (sender : Role) : Unreadable sender truncatedBody :=
  fun ⟨ps, _, enc, _⟩ => truncated_no_sequence ⟨ps, enc⟩

/-- initial_max_data (0x04) with Length 3: the varint 1000 and one more byte. -/
def paddedBody : List UInt8 := ofHex "040343e800"

theorem padded_sequence : TransportParametersEnc [(0x04, ofHex "43e800")] paddedBody := by
  have split : paddedBody = (ofHex "0403" ++ ofHex "43e800") ++ [] := by decide
  rw [split]
  exact .cons ⟨ofHex "0403", .cons (b := ofHex "04") ⟨0, by decide⟩
      (.cons (b := ofHex "03") ⟨0, by decide⟩ .nil), rfl⟩ .nil

/-- RFC 9000 section 18.2: the bytes are a parameter sequence, and its
initial_max_data is no integer value, so no `Parameters` is their reading. -/
theorem padded_unreadable (sender : Role) : Unreadable sender paddedBody := by
  intro ⟨ps, p, enc, decode⟩
  have lists := transport_parameters_unique enc padded_sequence
  subst lists
  have credit : IntegerParameter [(0x04, ofHex "43e800")] 0x04 p.initialMaxData 0 :=
    decode.2.2.2.2.2.1
  obtain ⟨k, length, _⟩ : IntegerValue p.initialMaxData (ofHex "43e800") := credit
  have widths : ∀ k : Fin 4, (ofHex "43e800").length ≠ 2 ^ k.val := by decide
  exact widths k length

/-- The secrets half of the fit: every read secret the connection installs is
one TLS handed QUIC for that level in the direction from the peer, and every
write secret one for that level from this endpoint (RFC 9001 section 4.1.4).
`fromClient` is true for secrets protecting what the client sends. -/
def SecretsFrom {w : Codec} (svc : QuicTlsService w) (run : Run) : Prop :=
  ∀ n, (∀ space, run.event n = .readSecret space →
      ∃ secret, (levelOf space, decide ((run.state n).role = .server), secret) ∈ svc.secrets) ∧
    (∀ space, run.event n = .writeSecret space →
      ∃ secret, (levelOf space, decide ((run.state n).role = .client), secret) ∈ svc.secrets)

/-- RFC 9001 sections 4.1.4 and 5.2: under the fit, every secret event names
a non-Initial space, and a state of TLS's QUIC mode holds the secret for
that level and direction. -/
theorem service_secret_events {w : Codec} (svc : QuicTlsService w) (run : Run)
    (secrets : SecretsFrom svc run) (n : Nat) :
    (∀ space, run.event n = .readSecret space → space ≠ .initial ∧
      ∃ secret, ∃ c ∈ svc.states,
        levelSecret c (levelOf space) (decide ((run.state n).role = .server)) = some secret) ∧
    (∀ space, run.event n = .writeSecret space → space ≠ .initial ∧
      ∃ secret, ∃ c ∈ svc.states,
        levelSecret c (levelOf space) (decide ((run.state n).role = .client)) = some secret) := by
  constructor
  · intro space event
    obtain ⟨secret, mem⟩ := (secrets n).1 space event
    obtain ⟨c, held, agree⟩ := svc.secretsAgree _ _ _ mem
    refine ⟨fun initial_ => ?_, secret, c, held, agree⟩
    subst initial_
    exact absurd agree (by simp [levelOf, service_secret_initial])
  · intro space event
    obtain ⟨secret, mem⟩ := (secrets n).2 space event
    obtain ⟨c, held, agree⟩ := svc.secretsAgree _ _ _ mem
    refine ⟨fun initial_ => ?_, secret, c, held, agree⟩
    subst initial_
    exact absurd agree (by simp [levelOf, service_secret_initial])

/-- RFC 9001 sections 4.1.3 and 4.8: under `ReceiveLevelOk`, a message
delivered at the wrong level ends the connection at that clock value: the
TLS alert closes it with CRYPTO_ERROR (`alert_closes`), unless it had already
stopped being live. -/
theorem wrong_level_ends {w : Codec} (svc : QuicTlsService w) (run : Run)
    (ok : ReceiveLevelOk svc run) (syn : ∃ h, Tls.Body.syn h b)
    (delivered : TlsDelivered run space n k ⟨b.msgType, b.enc⟩)
    (wrong : ∀ connected, messageLevel connected b ≠ some (levelOf space)) :
    ∃ j, n < j ∧ (run.state j).now = (run.state (n + 1)).now ∧ ¬ Live (run.state j).phase := by
  obtain ⟨k, order, now, ends, _⟩ :=
    ok space n _ b syn delivered (not_taken_of_level svc wrong)
  rcases ends with ⟨alert, event⟩ | dead
  · by_cases live : Live (run.state k).phase
    · have open_ : (run.state k).phase ≠ .closed := by
        intro closed; simp [Live, closed] at live
      have step := run_step run open_
      rw [event] at step
      obtain ⟨closing, sameNow, _⟩ := alert_closes step
      refine ⟨k + 1, by omega, by rw [sameNow, now], ?_⟩
      simp [Live, closing]
    · exact ⟨k, by omega, now, live⟩
  · exact ⟨k, by omega, now, dead⟩

end Agreement

/-! ## The fit's hypotheses are met (satisfiability)

A concrete client run whose TLS hands the connection one ClientHello at the
Initial level, and TLS's concrete `QuicTlsService` that sent it
(`TlsEngine.QuicExample.clientService`, a walk of the engine), meet
`WritesFrom`, and the run carries that ClientHello as a message of its
Initial sending stream, so `service_no_compatibility` and
`service_sends_ok` apply to a real message. -/

section Example

open TlsEngine (Codec QuicTlsService)

/-- TLS's example codec; the handshake encoding does not depend on its fields. -/
abbrev exampleCodec : Codec := TlsEngine.HandshakeExample.retryCodec

/-- TLS's shared QUIC ClientHello (`HandshakeExample.quicHello`, the one
encoding used on both sides): supported_versions [TLS 1.3],
signature_algorithms, supported_groups, key_share, server_certificate_type
and quic_transport_parameters (57), with an empty legacy_session_id. -/
abbrev exampleHello : Tls.ClientHello := TlsEngine.HandshakeExample.quicHello

theorem exampleHello_syn : Tls.clientHelloG.syn exampleHello := TlsEngine.QuicExample.quicHello_syn

/-- The bytes of that ClientHello. -/
def exampleBytes : List UInt8 := exampleCodec.encode (.clientHello exampleHello)

/-- TLS's example QUIC-mode service; it sent `exampleBytes` at the Initial
level. -/
noncomputable abbrev exampleService : QuicTlsService exampleCodec := TlsEngine.QuicExample.clientService

theorem exampleService_sent : (TlsEngine.Level.initial, exampleBytes) ∈ exampleService.sent :=
  by simp [exampleBytes, TlsEngine.QuicExample.service_nonvacuous.1]

/-- A TLS service that sent one ClientHello at the Initial level. The opaque
`Prop` fields are the ones this file replaces by concrete statements; the
example sets them to those statements' content for this service. -/
def exampleConfig : Local where
  maxIdleTimeout := 30000
  maxAckDelay := 25
  activeIdLimit := 2
  protocols := [[104, 51]]
  largeConfidentiality := false
  smallPackets := false

def exampleAddress : Address := ⟨[192, 0, 2, 1], 443⟩

def exampleStart : Machine :=
  initial .client .aes128Gcm exampleConfig [1] (List.replicate 8 7) (List.replicate 8 7) []
    exampleAddress false

/-- RFC 9000 sections 7.4 and 20.1: a client whose peer's extension_data has
no reading closes with TRANSPORT_PARAMETER_ERROR (0x08) and enters closing. -/
theorem unreadable_step :
    Step exampleStart .unreadableParameters [.closed .transportParameter, .streamClosed]
        (closing exampleStart .transportParameter [] (3 * exampleStart.pto)) ∧
      (closing exampleStart .transportParameter [] (3 * exampleStart.pto)).phase = .closing ∧
      (closing exampleStart .transportParameter [] (3 * exampleStart.pto)).closeError =
        .transportParameter :=
  ⟨.unreadableParameters (by simp [Live, exampleStart, initial]) (Nat.le_refl _), rfl, rfl⟩

/-- The state after TLS hands the connection the ClientHello. -/
def exampleWritten : Machine :=
  { exampleStart with
    sendOffset := setAt exampleStart.sendOffset .initial
      (exampleStart.sendOffset .initial + exampleBytes.length)
    sendData := setAt exampleStart.sendData .initial (fun n =>
      if exampleStart.sendOffset .initial ≤ n then exampleBytes[n - exampleStart.sendOffset .initial]?
      else exampleStart.sendData .initial n) }

theorem exampleBytes_length : exampleBytes.length < 2 ^ 62 := by
  have := exampleService.sentFits _ _ exampleService_sent
  omega

/-- The client run: TLS writes the ClientHello, then nothing else happens. -/
def exampleRun : Run where
  state := fun n => if n = 0 then exampleStart else exampleWritten
  event := fun n => if n = 0 then .write .initial exampleBytes else .buffer
  output := fun _ => []
  start := ⟨.client, .aes128Gcm, exampleConfig, [1], List.replicate 8 7, List.replicate 8 7, [],
    exampleAddress, false,
    ⟨by simp [InitialChoice], by simp [LocalValid, KnownVersion, exampleConfig],
      fun _ => by simp [exampleConfig]⟩, rfl⟩
  valid := fun n => by
    left
    cases n with
    | zero =>
        simp only [ite_true]
        exact .write (by simp [Live, exampleStart, initial]) rfl (by simp [exampleStart, initial])
          (by simp [exampleStart, initial]) (by simp [exampleStart, initial]; exact exampleBytes_length)
    | succ n =>
        simp only [Nat.add_one_ne_zero, ite_false]
        exact .buffer (by simp [exampleWritten, exampleStart, initial])

theorem example_writes : WritesFrom exampleService exampleRun := by
  intro n space data event
  cases n with
  | zero =>
      simp only [exampleRun, ite_true, Event.write.injEq] at event
      obtain ⟨rfl, rfl⟩ := event
      exact exampleService_sent
  | succ n => simp [exampleRun] at event

/-- The example service's entries fit the 24-bit length (TLS's
`QuicTlsService.sentFits`). -/
theorem example_fits :
    ∀ l bytes, (l, bytes) ∈ exampleService.sent → bytes.length < 2 ^ 24 + 4 :=
  exampleService.sentFits

theorem exampleHello_short : (Tls.clientHelloG.enc exampleHello).length < 2 ^ 24 :=
  TlsEngine.QuicExample.quicHello_short

/-- The example service sends no compatibility-mode ClientHello (TLS's
`QuicTlsService.noCompatibility`). -/
theorem example_no_compatibility : TlsEngine.NoCompatibilitySent exampleCodec exampleService.sent :=
  exampleService.noCompatibility

/-- The run's Initial sending stream after the write holds exactly one
message, the ClientHello: the fit theorems apply to a real message. -/
theorem example_message :
    TlsMessageAt (TlsSent exampleRun .initial 1) 0
      ⟨Tls.HsType.clientHello, Tls.clientHelloG.enc exampleHello⟩ := by
  refine ⟨[⟨Tls.HsType.clientHello, Tls.clientHelloG.enc exampleHello⟩], [], ⟨?_, ?_, ?_⟩, rfl⟩
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact exampleHello_short
  · simp [TlsSent, exampleRun, exampleBytes, TlsEngine.Codec.encode, Tls.Body.enc, Tls.Body.msgType]
  · rintro ⟨m, rest, _, bad⟩
    simp [Tls.handshakeG, Tls.u8] at bad

/-- `service_no_compatibility` and `service_sends_ok` at the example's
ClientHello. -/
example : exampleHello.legacySessionId = [] ∧
    Tls.HsType.clientHello ≠ Tls.HsType.keyUpdate ∧ Tls.HsType.clientHello ≠ Tls.HsType.endOfEarlyData :=
  ⟨service_no_compatibility exampleService exampleRun example_writes example_message rfl
      ⟨exampleHello_syn, rfl⟩,
    service_sends_ok exampleService exampleRun example_writes example_message⟩

/-- RFC 9001 sections 4.2 and 8.4 (TLS S2): the shared ClientHello meets the
connection's `TlsSendOk` for a client at the Initial level: however its body
parses, it offers TLS 1.3 and nothing older through supported_versions, and
its legacy_session_id is empty. -/
theorem example_send_ok :
    TlsSendOk .client .initial ⟨Tls.HsType.clientHello, Tls.clientHelloG.enc exampleHello⟩ := by
  refine ⟨?_, fun server => absurd server (by decide), fun server => absurd server (by decide),
    by decide, fun _ => by decide⟩
  intro _ _ ch parsed
  have same : ch = exampleHello := TlsEngine.QuicExample.quicHello_unique parsed.1 (by
    have body : Tls.clientHelloG.enc ch = Tls.clientHelloG.enc exampleHello := parsed.2
    simp [TlsEngine.Codec.encode, Tls.Body.enc, Tls.Body.msgType, body])
  subst same
  refine ⟨⟨[0x0304], ⟨[2, 3, 4], ?_, ?_⟩, ?_⟩, rfl⟩
  · simp [TlsEngine.HandshakeExample.quicHello, TlsEngine.HandshakeExample.clientHello,
      Tls.ClientHello.exts, Tls.findExt, Tls.ExtType.supportedVersions]
  · simp [Tls.Grammar.Parses, Tls.supportedVersionsCH, Tls.u16Vec, Tls.Bound.Holds, Tls.u16,
      Tls.be, Tls.vec, Tls.lenWidth, List.range_succ]
  · intro v mem
    simp only [List.mem_singleton] at mem
    subst mem
    simp [OlderTls, Tls.Version.tls13]

/-- `ReceiveLevelOk` holds for the example run, which delivers nothing to
TLS. -/
theorem example_receive_level : ReceiveLevelOk exampleService exampleRun := by
  intro space n k b _ delivered _
  exfalso
  obtain ⟨⟨msgs, pending, ⟨_, stream, _⟩, at_⟩, _⟩ := delivered
  have none_ : ∀ j, TlsReceived exampleRun space j = [] := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
        show TlsReceived exampleRun space j ++ DeliveredData space (exampleRun.output j) = []
        rw [ih]
        rfl
  rw [none_] at stream
  have : msgs = [] := by
    cases msgs with
    | nil => rfl
    | cons x xs => simp [Tls.handshakeG, Tls.u8] at stream
  subst this
  simp at at_

end Example

/-! ## Setup evidence for HTTP/3 (RFC 9114 sections 3.1 to 3.3)

The "Required QUIC fit" of the HTTP/3 lane asks the connection to supply,
at establishment, the negotiated application protocol, the TLS version and
the authenticated server. `setup_evidence` gathers them for every
`Effect.established` of a run whose TLS meets `TlsContract`. -/

/-- RFC 9001 sections 4.2, 4.4 and 8.1 with RFC 9114 section 3.1: when a run
reports the handshake complete, the connection had the peer's transport
parameters, TLS had negotiated an application protocol this endpoint offers
or accepts, a ServerHello earlier in the run negotiated TLS 1.3 or later,
and, at a client, TLS had received the server's certificate and
CertificateVerify or accepted a pre-shared key. -/
theorem setup_evidence (run : Run) (tls : TlsContract run) {n : Nat}
    (established : Effect.established ∈ run.output n) :
    (∃ q, (run.state n).parameters = some q) ∧
    (∃ protocol alpn, run.event n = .complete true true protocol ∧ protocol = some alpn ∧
      alpn ∈ (run.state 0).config.protocols) ∧
    (∃ j sh v, j < n ∧ ServerHelloAt run j sh ∧ TlsNegotiates sh v ∧ Tls.Version.tls13 ≤ v) ∧
    ((run.state 0).role = .client →
      (∃ j k m cert, j < n ∧ TlsDelivered run .handshake j k m ∧
          m.msgType = Tls.HsType.certificate ∧ Tls.certificateG.Parses m.body cert ∧
          cert.certificateList ≠ [] ∧
        ∃ j' k' m', j' < n ∧ TlsDelivered run .handshake j' k' m' ∧
          m'.msgType = Tls.HsType.certificateVerify) ∨
      ∃ j sh, j < n ∧ ServerHelloAt run j sh ∧ Tls.HasExt sh.exts Tls.ExtType.preSharedKey) := by
  have open_ := run_output_open run established
  obtain ⟨parameters, _, protocol, alpn, event, some_, offered⟩ :=
    established_has_parameters (run_step run open_) established
  refine ⟨parameters, ⟨protocol, alpn, event, some_, ?_⟩, tls.completeVersion n established,
    fun client => tls.serverAuthenticated client n established⟩
  rw [← run_config run n]
  exact offered
#print axioms run_send_stream
#print axioms crypto_frames_carry_tls
#print axioms run_receive_stream
#print axioms deliveries_in_order
#print axioms delivered_from_peer
#print axioms step_readKeys_from_tls
#print axioms step_writeKeys_from_tls
#print axioms run_discarded_keys
#print axioms client_handshake_send_discards_initial
#print axioms server_handshake_receive_discards_initial
#print axioms configure_hands_parameters
#print axioms step_localParameters
#print axioms established_has_parameters
#print axioms missing_parameters_closes
#print axioms run_confirmed_discards_handshake
#print axioms confirmed_after_established
#print axioms step_confirms
#print axioms alert_closes
#print axioms alert_code
#print axioms write_level
#print axioms handshake_write_after_application
#print axioms missing_extension_close
#print axioms missing_extension_frame
#print axioms readSecret_unread_closes
#print axioms writeSecret_unread_closes
#print axioms old_level_extension_rejected
#print axioms service_sent_space
#print axioms no_initial_read_secret
#print axioms no_initial_write_secret
#print axioms service_secret_zeroRtt
#print axioms service_secret_space
#print axioms read_secret_taken
#print axioms deliveries_levels
#print axioms deliveries_not_zeroRtt
#print axioms splits_whole
#print axioms service_stream_splits
#print axioms service_messages
#print axioms service_sends_ok
#print axioms service_no_compatibility
#print axioms service_no_post_handshake_auth
#print axioms service_secrets_space
#print axioms service_receive_level
#print axioms service_missing_parameters
#print axioms service_missing_parameters_ee
#print axioms service_completes
#print axioms service_protocol
#print axioms other_protocol_unfit
#print axioms established_protocol
#print axioms service_secret_events
#print axioms wrong_level_ends
#print axioms example_writes
#print axioms example_send_ok
#print axioms service_ticket_ok
#print axioms not_taken_of_level
#print axioms example_fits
#print axioms example_no_compatibility
#print axioms example_message
#print axioms example_receive_level
#print axioms setup_evidence
#print axioms changed_credit_unfit
#print axioms service_credit
#print axioms sample_encoded
#print axioms sample_decodes
#print axioms sample_values
#print axioms sample_not_double
#print axioms unreadable_closes
#print axioms unreadable_parameters_unfit
#print axioms truncated_unreadable
#print axioms padded_unreadable
#print axioms unreadable_step

end QuicConnSpec.TlsFit
