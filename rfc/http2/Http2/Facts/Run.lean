import Http2.Facts.Connection
import Http2.Spec.Run

section

set_option autoImplicit false
namespace Http2.Properties.RunWitness
open Http2
/-! ## Counting replies -/

theorem sumBelow_mono (g : Nat → Nat) : ∀ {i j : Nat}, i ≤ j → sumBelow g i ≤ sumBelow g j
  | i, 0, h => by rw [Nat.le_zero.mp h]; exact Nat.le_refl _
  | i, j + 1, h => by
    rcases Nat.lt_or_eq_of_le h with h | h
    · have := sumBelow_mono g (Nat.le_of_lt_succ h)
      simp only [sumBelow]
      omega
    · rw [h]; exact Nat.le_refl _

theorem sumBelow_const (g : Nat → Nat) (n : Nat) (hz : ∀ k, n ≤ k → g k = 0) :
    ∀ i, sumBelow g i ≤ sumBelow g n := by
  intro i
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    by_cases hi : n ≤ i
    · simp only [sumBelow, hz i hi, Nat.add_zero]
      exact ih
    · exact sumBelow_mono g (by omega)

theorem event_late (k : Nat) (hk : 6 ≤ k) : event k = .peerSaw 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 6 := ⟨k - 6, by omega⟩
  rfl

theorem received_le (q : Frame → Bool) (i : Nat) : run.received q i ≤ run.received q 6 := by
  apply sumBelow_const
  intro k hk
  show (match (event k).accepted with | some f => if q f then 1 else 0 | none => 0) = 0
  rw [event_late k hk]
  rfl

theorem received_settings : run.received Frame.owesSettingsAck 6 = 1 := by decide +kernel
theorem sent_settingsAck : run.sent Frame.isSettingsAck 6 = 1 := by decide +kernel

theorem ping_counts (payload : Bytes) :
    run.received (fun f => f == .ping false payload) 6 =
      run.sent (fun f => f == .ping true payload) 6 := by
  by_cases hp : pingData = payload
  · subst hp
    decide +kernel
  · simp only [Conn.Run.received, Conn.Run.sent, sumBelow, run, event, Event.accepted,
      Event.sentFrames, fSettings, fAck, fPing, fPong]
    simp [hp]

/-- §6.5.3, §6.7: every owed reply is sent. -/
theorem run_repliesSent : run.RepliesSent := by
  refine ⟨fun i => ⟨6, ?_⟩, fun payload i => ⟨6, ?_⟩⟩
  · have := received_le Frame.owesSettingsAck i
    rw [received_settings] at this
    rw [sent_settingsAck]
    exact this
  · have := received_le (fun f => f == .ping false payload) i
    rw [ping_counts] at this
    exact this

theorem state_late (k : Nat) (hk : 6 ≤ k) : state k = s6 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 6 := ⟨k - 6, by omega⟩
  rfl

/-- §4.3: the run never has a field block in progress. -/
theorem run_noBlock (i : Nat) : (run.state i).sendBlock = none := by
  show (state i).sendBlock = none
  match i with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel
  | 4 => decide +kernel
  | 5 => decide +kernel
  | n + 6 => show s6.sendBlock = none; decide +kernel

/-- Satisfiable: the run conforms. -/
theorem run_conforms : run.Conforms :=
  ⟨run_repliesSent, fun i h => absurd (run_noBlock i) (by rw [Option.isSome_iff_ne_none] at h; exact h)⟩

/-- §5.2.2: whenever a frame is available the run reads it at once. -/
theorem run_readsPromptly : run.ReadsPromptly buffer := by
  intro i hav
  refine ⟨i, Nat.le_refl _, ?_⟩
  intro hr
  have hu : buffer.unread i = [] := by
    show (run.readBefore (i + 1)).drop (run.readBefore i).length = []
    simp [Conn.Run.readBefore, hr]
  rcases hav with ⟨-, h⟩ | ⟨-, h⟩
  · rw [hu] at h
    exact absurd h (by decide)
  · rw [hu] at h
    exact absurd h (by decide)

theorem silent_sent_zero (j : Nat) : silentRun.sent (fun f => f == .ping true pingData) j = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show silentRun.sent _ j + ((silentEvent j).sentFrames.filter _).length = 0
    rw [ih]
    match j with
    | 0 => decide +kernel
    | 1 => decide +kernel
    | 2 => decide +kernel
    | 3 => decide +kernel
    | n + 4 => rfl

/-- §6.7: a receiver that accepts a PING and never answers it does not meet
the spec. -/
theorem silentRun_fails : ¬ silentRun.RepliesSent := by
  rintro ⟨-, h⟩
  obtain ⟨j, hj⟩ := h pingData 4
  rw [silent_sent_zero] at hj
  have : silentRun.received (fun f => f == .ping false pingData) 4 = 1 := by decide +kernel
  omega

/-! ## Writing: the octets of a sent frame -/

/-- §3.4, §4.1: the run's first frame, its preface SETTINGS, is emitted as the
client magic followed by the frame's encoding. -/
theorem s0_emits : Emits s0 (clientMagic ++ encode fSettings) :=
  ⟨fSettings, ⟨by decide +kernel, by simp [SendCompressionValid, fSettings, Frame.fragment]⟩,
    by decide +kernel⟩

/-- §4.1, §6.7: the PING answer, sent after the preface, is emitted as its
encoding alone. -/
theorem s4_emits : Emits s4 (encode fPong) :=
  ⟨fPong, ⟨by decide +kernel, by simp [SendCompressionValid, fPong, Frame.fragment]⟩,
    by decide +kernel⟩

/-- §4.1: every frame starts with its 9-octet header, so writing no octets
emits no frame: a writer that writes nothing for a frame it sends does not
meet `Emits`. -/
theorem silentWrite_refused (c : Conn) : ¬ Emits c [] := by
  rintro ⟨f, -, h⟩
  have := congrArg List.length h
  simp only [encode, encodeHeader, List.length_append, List.length_cons, List.length_nil] at this
  omega

end Http2.Properties.RunWitness

end
