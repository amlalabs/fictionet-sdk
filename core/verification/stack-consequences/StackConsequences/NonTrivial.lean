import StackConsequences.Consequences

/-! # No consequence follows from the safety half

For each consequence, a course of its scenario on which the stack that gives
nothing (`silent`) fails it: every hypothesis of the scenario holds (the
caller polls when asked, the clock moves on, B sends only what it may and
repeats what it must, the user makes only the calls the scenario names), and
the conclusion asks for a frame or an answer the silent stack never gives.
`silent_allowed` shows the silent stack meets the safety half of every
joined spec that takes its inputs (`Receptive`). So no `Dk` holds when
`Meets` is the safety half alone (`D1_needs_required` and the others): each
needs the required half of the headline theorem. -/

namespace StackConsequences

open Box

/-! ## The silent stack in every scenario -/

theorem silent_received (c : Course) (n : Nat) : received silent c n = [] := by
  simp [received, silent_answersAt]

theorem silent_datagrams (c : Course) (n : Nat) : datagrams silent c n = [] := by
  simp [datagrams, silent_answersAt]

theorem silent_udpFramesAt (c : Course) (n : Nat) : udpFramesAt silent c n = [] := by
  simp [udpFramesAt, silent_framesAt]

theorem silent_answered (c : Course) : Answered silent c :=
  ⟨fun n f h _ => absurd h (silent_not_sent c n f), fun n f h _ => absurd h (silent_not_sent c n f)⟩

theorem silent_env (c : Course) (h : Timely c) : Env silent c :=
  ⟨h, silent_driven c, silent_answered c⟩

theorem silent_synAcked (c : Course) : SynAcked silent c :=
  fun n f _ h _ => absurd h (silent_not_sent c n f)

theorem silent_segsAcked (c : Course) : SegsAcked silent c :=
  fun n f _ h _ _ _ _ => absurd h (silent_not_sent c n f)

theorem not_silent_synAckSoFar (c : Course) (m : Nat) (g : Bytes) : ¬ SynAckSoFar silent c m g := by
  rintro ⟨n, f, _, _, h, _⟩; exact silent_not_sent c n f h

/-! ## Courses -/

/-- `i` at input 0, then `tail n` at input `n + 1`. -/
def after1 (i : In) (tail : Nat → In) : Course
  | 0 => i
  | n + 1 => tail n

/-- `i` and `j` at inputs 0 and 1, then `tail n` at input `n + 2`. -/
def after2 (i j : In) (tail : Nat → In) : Course
  | 0 => i
  | 1 => j
  | n + 2 => tail n

/-- `i`, `j` and `k` at inputs 0 to 2, then `tail n` at input `n + 3`. -/
def after3 (i j k : In) (tail : Nat → In) : Course
  | 0 => i
  | 1 => j
  | 2 => k
  | n + 3 => tail n

theorem timely_after1 (q : Call) (mk : Nat → In) (hmk : ∀ n, (mk n).now = n + 1) :
    Timely (after1 (.call 0 q) mk) := by
  refine ⟨fun n => ?_, fun T => ⟨T + 1, ?_⟩⟩
  · rcases n with _ | n
    · show (In.call 0 q).now ≤ (mk 0).now
      rw [hmk]; simp [In.now]
    · show (mk n).now ≤ (mk (n + 1)).now
      rw [hmk, hmk]; omega
  · show T ≤ (mk T).now
    rw [hmk]; omega

theorem timely_after2 (i j : In) (hi : i.now = 0) (hj : j.now = 0) (mk : Nat → In)
    (hmk : ∀ n, (mk n).now = n + 2) : Timely (after2 i j mk) := by
  refine ⟨fun n => ?_, fun T => ⟨T + 2, ?_⟩⟩
  · rcases n with _ | _ | n
    · show i.now ≤ j.now
      rw [hi, hj]
    · show j.now ≤ (mk 0).now
      rw [hj, hmk]; omega
    · show (mk n).now ≤ (mk (n + 1)).now
      rw [hmk, hmk]; omega
  · show T ≤ (mk T).now
    rw [hmk]; omega

theorem timely_after3 (i j k : In) (hi : i.now = 0) (hj : j.now = 0) (hk : k.now = 0) (mk : Nat → In)
    (hmk : ∀ n, (mk n).now = n + 3) : Timely (after3 i j k mk) := by
  refine ⟨fun n => ?_, fun T => ⟨T + 3, ?_⟩⟩
  · rcases n with _ | _ | _ | n
    · show i.now ≤ j.now
      rw [hi, hj]
    · show j.now ≤ k.now
      rw [hj, hk]
    · show k.now ≤ (mk 0).now
      rw [hk, hmk]; omega
    · show (mk n).now ≤ (mk (n + 1)).now
      rw [hmk, hmk]; omega
  · show T ≤ (mk T).now
    rw [hmk]; omega

/-- `f` at every input, at reading `n + d`. -/
def every (f : Bytes) (d : Nat) : Course := fun n => .frame (n + d) f

theorem timely_every (f : Bytes) (d : Nat) : Timely (every f d) :=
  ⟨fun n => by simp [every, In.now], fun T => ⟨T, by simp [every, In.now]⟩⟩

theorem sendsOften_every (f : Bytes) (d : Nat) : SendsOften (every f d) f :=
  fun n => ⟨n, le_refl n, n + d, rfl⟩

theorem callsIn_every (f : Bytes) (d : Nat) (P : Nat → Call → Prop) : CallsIn (every f d) P := by
  intro m τ q h; cases h

theorem peerSends_every (f : Bytes) (d : Nat) (P : Nat → Bytes → Prop) (hP : ∀ m, P m f) :
    PeerSends (every f d) P := by
  intro m τ g h
  simp only [every, In.frame.injEq] at h
  exact Or.inr (Or.inr (h.2 ▸ hP m))

/-- The user's call `q` at reading `n + d`. -/
def callAt (q : Call) (d : Nat) (n : Nat) : In := .call (n + d) q

/-! ## D1 -/

/-- Open, then ask STATUS at every later input. -/
def openThenStatus : Course := after1 (.call 0 connect) (callAt (.tcpStatus 0) 1)

theorem openThenStatus_timely : Timely openThenStatus :=
  timely_after1 _ _ fun n => by simp [callAt, In.now]

theorem openThenStatus_frames (P : Nat → Bytes → Prop) : PeerSends openThenStatus P := by
  intro m τ f h; rcases m with _ | m <;> simp [openThenStatus, after1, callAt] at h

theorem openThenStatus_calls :
    CallsIn openThenStatus (fun m q => (m = 0 ∧ q = connect) ∨ q = .tcpStatus 0) := by
  intro m τ q h
  rcases m with _ | m <;> simp only [openThenStatus, after1, callAt, In.call.injEq] at h
  · exact Or.inl ⟨rfl, h.2.symm⟩
  · exact Or.inr h.2.symm

theorem silent_not_C1 : ¬ C1 silent := by
  intro h
  obtain ⟨_, ⟨n, f, hs, _⟩, _⟩ := h openThenStatus (silent_env _ openThenStatus_timely) rfl
    (openThenStatus_frames _) openThenStatus_calls
  exact silent_not_sent _ n f hs

/-! ## D2 -/

theorem silent_not_C2 : ¬ C2 silent := by
  intro h
  obtain ⟨_, n, f, _, hs, _⟩ := h openThenStatus (silent_env _ openThenStatus_timely)
    (silent_synAcked _) rfl (openThenStatus_frames _) openThenStatus_calls
  exact silent_not_sent _ n f hs

/-! ## D3 -/

/-- Listen, then B's SYN at every later input. -/
def listenThenSyn : Course := after1 (.call 0 listen80) fun n => .frame (n + 1) synB

theorem silent_not_C3 : ¬ C3 silent := by
  intro h
  have ht : Timely listenThenSyn := timely_after1 _ _ fun n => by simp [In.now]
  have hp : PeerSends listenThenSyn (fun _ f => f = synB) := by
    intro m τ f hf
    rcases m with _ | m <;> simp only [listenThenSyn, after1, reduceCtorEq, In.frame.injEq] at hf
    exact Or.inr (Or.inr hf.2.symm)
  have ho : SendsOften listenThenSyn synB := fun n => ⟨n + 1, by omega, n + 1, rfl⟩
  have hc : CallsIn listenThenSyn (fun m q => (m = 0 ∧ q = listen80) ∨ q = .tcpStatus 1) := by
    intro m τ q hq
    rcases m with _ | m <;> simp only [listenThenSyn, after1, reduceCtorEq, In.call.injEq] at hq
    exact Or.inl ⟨rfl, hq.2.symm⟩
  obtain ⟨n, pre, f, post, _, hfr, _⟩ := h listenThenSyn (silent_env _ ht) rfl hp ho hc
  rw [silent_framesAt] at hfr
  cases pre <;> cases hfr

/-! ## D4 -/

/-- Open, send "hello, world", then ask STATUS at every later input. -/
def openSendThenStatus : Course :=
  after2 (.call 0 connect) (.call 0 (.tcpSend 0 hello)) (callAt (.tcpStatus 0) 2)

theorem openSendThenStatus_timely : Timely openSendThenStatus :=
  timely_after2 _ _ rfl rfl _ fun n => by simp [callAt, In.now]

theorem openSendThenStatus_frames (P : Nat → Bytes → Prop) : PeerSends openSendThenStatus P := by
  intro m τ f h; rcases m with _ | _ | m <;> simp [openSendThenStatus, after2, callAt] at h

theorem openSendThenStatus_calls :
    CallsIn openSendThenStatus (fun m q => (m = 0 ∧ q = connect) ∨ (m = 1 ∧ q = .tcpSend 0 hello) ∨
      q = .tcpStatus 0) := by
  intro m τ q h
  rcases m with _ | _ | m <;> simp only [openSendThenStatus, after2, callAt, In.call.injEq] at h
  · exact Or.inl ⟨rfl, h.2.symm⟩
  · exact Or.inr (Or.inl ⟨rfl, h.2.symm⟩)
  · exact Or.inr (Or.inr h.2.symm)

theorem silent_not_C4send : ¬ C4send silent := by
  intro h
  obtain ⟨_, ⟨n, f, hs, _⟩, _⟩ := h openSendThenStatus (silent_env _ openSendThenStatus_timely)
    (silent_synAcked _) (silent_segsAcked _) rfl rfl (openSendThenStatus_frames _)
    openSendThenStatus_calls
  exact silent_not_sent _ n f hs

/-- Open, then RECEIVE at every later input. -/
def openThenReceive : Course := after1 (.call 0 connect) (callAt (.tcpReceive 0) 1)

theorem silent_not_C4recv : ¬ C4recv silent := by
  intro h
  have ht : Timely openThenReceive := timely_after1 _ _ fun n => by simp [callAt, In.now]
  have hp : PeerSends openThenReceive (fun m f => SynAckSoFar silent openThenReceive m f ∨
      DataBSoFar silent openThenReceive m f) := by
    intro m τ f hf; rcases m with _ | m <;> simp [openThenReceive, after1, callAt] at hf
  have hd : ∀ n iss, (∃ k f, k < n ∧ silent.Sent openThenReceive k f ∧ SynOut iss f) →
      (∀ k f, k < n → silent.Sent openThenReceive k f → ¬ AcksB 5010 f) →
      ∃ m τ g, n ≤ m ∧ openThenReceive m = .frame τ g ∧ DataB iss g := by
    rintro n iss ⟨k, f, _, hs, _⟩; exact absurd hs (silent_not_sent _ k f)
  have ho : CallsOften openThenReceive (.tcpReceive 0) := fun n => ⟨n + 1, by omega, n + 1, rfl⟩
  have hc : CallsIn openThenReceive (fun m q => (m = 0 ∧ q = connect) ∨ q = .tcpReceive 0 ∨
      q = .tcpStatus 0) := by
    intro m τ q hq
    rcases m with _ | m <;> simp only [openThenReceive, after1, callAt, In.call.injEq] at hq
    · exact Or.inl ⟨rfl, hq.2.symm⟩
    · exact Or.inr (Or.inl hq.2.symm)
  obtain ⟨_, n, hn⟩ := h openThenReceive (silent_env _ ht) (silent_synAcked _) rfl hp hd ho hc
  rw [silent_received] at hn
  cases hn

/-! ## D5 -/

theorem silent_not_C5 : ¬ C5 silent := by
  intro h
  obtain ⟨_, ⟨n, f, hs, _⟩, _⟩ := h openSendThenStatus (silent_env _ openSendThenStatus_timely)
    (silent_synAcked _) rfl rfl (openSendThenStatus_frames _) openSendThenStatus_calls
  exact silent_not_sent _ n f hs

/-! ## D6 -/

theorem silent_not_C6 : ¬ C6 silent := by
  intro h
  have hfe : ∀ k, FirstEstablished silent openThenStatus k →
      (∃ τ, openThenStatus (k + 1) = .call τ (.tcpSend 0 bye)) ∧
        ∃ τ, openThenStatus (k + 2) = .call τ (.tcpClose 0) := by
    rintro k ⟨hk, _⟩; rw [silent_answersAt] at hk; cases hk
  have hfin : ∀ n s, (∃ k f, k < n ∧ silent.Sent openThenStatus k f ∧ FinOut s f) →
      (∀ k f, k < n → silent.Sent openThenStatus k f → ¬ AcksB 5002 f) →
      ∃ m τ g, n ≤ m ∧ openThenStatus m = .frame τ g ∧ FinB (s + 1) g := by
    rintro n s ⟨k, f, _, hs, _⟩; exact absurd hs (silent_not_sent _ k f)
  have ho : CallsOften openThenStatus (.tcpStatus 0) := fun n => ⟨n + 1, by omega, n + 1, rfl⟩
  have hc : CallsIn openThenStatus (fun m q => (m = 0 ∧ q = connect) ∨ q = .tcpStatus 0 ∨
      (q = .tcpSend 0 bye ∧ ∃ k, FirstEstablished silent openThenStatus k ∧ m = k + 1) ∨
      (q = .tcpClose 0 ∧ ∃ k, FirstEstablished silent openThenStatus k ∧ m = k + 2)) := by
    intro m τ q hq
    rcases openThenStatus_calls m τ q hq with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
  obtain ⟨_, ⟨n, f, hs, _⟩, _⟩ := h openThenStatus (silent_env _ openThenStatus_timely)
    (silent_synAcked _) (silent_segsAcked _) rfl hfe hfin (openThenStatus_frames _) ho hc
  exact silent_not_sent _ n f hs

/-! ## D7 -/

theorem silent_not_C7none : ¬ C7none silent := by
  intro h
  obtain ⟨n, f, _, hs, _⟩ := h (every ackNoConnB 0) (silent_env _ (timely_every _ _))
    (peerSends_every _ _ _ fun _ => rfl) (sendsOften_every _ _) (callsIn_every _ _ _)
  exact silent_not_sent _ n f hs

theorem silent_not_C7reset : ¬ C7reset silent := by
  intro h
  have hp : PeerSends openThenStatus (fun m f => SynAckSoFar silent openThenStatus m f ∨
      (f = rstB ∧ HandshakeDone silent openThenStatus m)) := openThenStatus_frames _
  have hr : ∀ n, HandshakeDone silent openThenStatus n →
      ∃ m τ, n ≤ m ∧ openThenStatus m = .frame τ rstB := by
    rintro n ⟨k, f, _, _, hs, _⟩; exact absurd hs (silent_not_sent _ k f)
  have ho : CallsOften openThenStatus (.tcpStatus 0) := fun n => ⟨n + 1, by omega, n + 1, rfl⟩
  obtain ⟨n, hn⟩ := h openThenStatus (silent_env _ openThenStatus_timely) (silent_synAcked _) rfl
    hp hr ho openThenStatus_calls
  have := hn (n + 1) (n + 1) (by omega) rfl
  rw [silent_answersAt] at this
  cases this

theorem silent_not_C7 : ¬ C7 silent := fun h => silent_not_C7none h.1

/-! ## D8 -/

theorem silent_not_C8send : ¬ C8send silent := by
  intro h
  let c : Course := after2 (.call 0 bind7000) (.call 0 (.udpSend 2 (.v4 ipB) 7001 ping)) fun n => .poll (n + 2)
  have ht : Timely c := timely_after2 _ _ rfl rfl _ fun n => by simp [In.now]
  have hp : PeerSends c (fun _ _ => False) := by
    intro m τ f hf; rcases m with _ | _ | m <;> simp [c, after2] at hf
  have hc : CallsIn c (fun m q => (m = 0 ∧ q = bind7000) ∨ (m = 1 ∧ q = .udpSend 2 (.v4 ipB) 7001 ping)) := by
    intro m τ q hq
    rcases m with _ | _ | m <;> simp only [c, after2, reduceCtorEq, In.call.injEq] at hq
    · exact Or.inl ⟨rfl, hq.2.symm⟩
    · exact Or.inr ⟨rfl, hq.2.symm⟩
  obtain ⟨n, f, _, hn, _⟩ := h c (silent_env _ ht) rfl rfl hp hc
  rw [silent_udpFramesAt] at hn
  cases hn

theorem silent_not_C8recv : ¬ C8recv silent := by
  intro h
  let c : Course := after2 (.call 0 bind7000) (.frame 0 udpToA) (callAt (.udpReceive 2) 2)
  have ht : Timely c := timely_after2 _ _ rfl rfl _ fun n => by simp [callAt, In.now]
  have hp : PeerSends c (fun m f => m = 1 ∧ f = udpToA) := by
    intro m τ f hf
    rcases m with _ | _ | m <;> simp only [c, after2, callAt, reduceCtorEq, In.frame.injEq] at hf
    exact Or.inr (Or.inr ⟨rfl, hf.2.symm⟩)
  have ho : CallsOften c (.udpReceive 2) := fun n => ⟨n + 2, by omega, n + 2, rfl⟩
  have hc : CallsIn c (fun m q => (m = 0 ∧ q = bind7000) ∨ q = .udpReceive 2) := by
    intro m τ q hq
    rcases m with _ | _ | m <;> simp only [c, after2, callAt, reduceCtorEq, In.call.injEq] at hq
    · exact Or.inl ⟨rfl, hq.2.symm⟩
    · exact Or.inr hq.2.symm
  obtain ⟨_, n, hn⟩ := h c (silent_env _ ht) rfl rfl hp ho hc
  rw [silent_datagrams] at hn
  cases hn

theorem silent_not_C8noPort : ¬ C8noPort silent := by
  intro h
  obtain ⟨n, f, _, _, hs, _⟩ := h (every udpNoPortB 0) (silent_env _ (timely_every _ _))
    (peerSends_every _ _ _ fun _ => rfl) (sendsOften_every _ _) (callsIn_every _ _ _)
  exact silent_not_sent _ n f hs

theorem silent_not_C8 : ¬ C8 silent := fun h => silent_not_C8send h.1

/-! ## D9 -/

theorem silent_not_C9v4 : ¬ C9v4 silent := by
  intro h
  let c : Course := after3 (.call 0 bind7000) (.frame 0 frag4a) (.frame 0 frag4b) (callAt (.udpReceive 2) 3)
  have ht : Timely c := timely_after3 _ _ _ rfl rfl rfl _ fun n => by simp [callAt, In.now]
  have hp : PeerSends c (fun m f => (m = 1 ∧ f = frag4a) ∨ (m = 2 ∧ f = frag4b)) := by
    intro m τ f hf
    rcases m with _ | _ | _ | m <;> simp only [c, after3, callAt, reduceCtorEq, In.frame.injEq] at hf
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hf.2.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, hf.2.symm⟩))
  have ho : CallsOften c (.udpReceive 2) := fun n => ⟨n + 3, by omega, n + 3, rfl⟩
  have hc : CallsIn c (fun m q => (m = 0 ∧ q = bind7000) ∨ q = .udpReceive 2) := by
    intro m τ q hq
    rcases m with _ | _ | _ | m <;> simp only [c, after3, callAt, reduceCtorEq, In.call.injEq] at hq
    · exact Or.inl ⟨rfl, hq.2.symm⟩
    · exact Or.inr hq.2.symm
  obtain ⟨_, n, hn⟩ := h c (silent_env _ ht) rfl rfl rfl hp ho hc
  rw [silent_datagrams] at hn
  cases hn

/-- Bind at 0; B's fragments at 10 s (inputs 1 to 3) and the late one at
70.001 s (input 4); then receive at every input. -/
def fragments6 : Course
  | 0 => .call 0 bind7000
  | 1 => .frame 10000 frag6a
  | 2 => .frame 10000 frag6b
  | 3 => .frame 10000 frag6lateA
  | 4 => .frame 70001 frag6lateB
  | n + 5 => .call (70001 + n) (.udpReceive 2)

theorem silent_not_C9v6 : ¬ C9v6 silent := by
  intro h
  have ht : Timely fragments6 := by
    refine ⟨fun n => ?_, fun T => ⟨T + 5, ?_⟩⟩
    · rcases n with _ | _ | _ | _ | _ | n <;> simp [fragments6, In.now]
    · simp [fragments6, In.now]
  have hp : PeerSends fragments6 (fun m f => (m = 1 ∧ f = frag6a) ∨ (m = 1 + 1 ∧ f = frag6b) ∨
      (m = 1 + 2 ∧ f = frag6lateA) ∨ (m = 4 ∧ f = frag6lateB)) := by
    intro m τ f hf
    rcases m with _ | _ | _ | _ | _ | m <;>
      simp only [fragments6, reduceCtorEq, In.frame.injEq] at hf
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hf.2.symm⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hf.2.symm⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hf.2.symm⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hf.2.symm⟩))))
  have ho : CallsOften fragments6 (.udpReceive 2) := fun n => ⟨n + 5, by omega, 70001 + n, rfl⟩
  have hc : CallsIn fragments6 (fun m q => (m = 0 ∧ q = bind7000) ∨ q = .udpReceive 2) := by
    intro m τ q hq
    rcases m with _ | _ | _ | _ | _ | m <;> simp only [fragments6, reduceCtorEq, In.call.injEq] at hq
    · exact Or.inl ⟨rfl, hq.2.symm⟩
    · exact Or.inr hq.2.symm
  obtain ⟨_, n, hn⟩ := h fragments6 1 4 10000 70001 (silent_env _ ht) rfl (le_refl _) rfl rfl rfl
    (by omega) (by omega) rfl hp ho hc
  rw [silent_datagrams] at hn
  cases hn

theorem silent_not_C9 : ¬ C9 silent := fun h => silent_not_C9v4 h.1

/-! ## D10 -/

theorem silent_not_C10 : ¬ C10 silent := by
  intro h
  obtain ⟨n, f, _, hs, _⟩ := h (every echoRequestB 0) (silent_env _ (timely_every _ _))
    (peerSends_every _ _ _ fun _ => rfl) (sendsOften_every _ _) (callsIn_every _ _ _)
  exact silent_not_sent _ n f hs

/-! ## D11 -/

theorem silent_not_C11arp : ¬ C11arp silent := by
  intro h
  obtain ⟨n, f, _, _, hs, _⟩ := h (every arpRequestB 0) (silent_env _ (timely_every _ _))
    (peerSends_every _ _ _ fun _ => rfl) (sendsOften_every _ _) (callsIn_every _ _ _)
  exact silent_not_sent _ n f hs

theorem silent_not_C11nd : ¬ C11nd silent := by
  intro h
  have hp : PeerSends (every nsB 10000) (fun m f => f = nsB ∧ 10000 ≤ (every nsB 10000 m).now) :=
    peerSends_every _ _ _ fun m => ⟨rfl, by simp [every, In.now]⟩
  obtain ⟨n, f, _, hs, _⟩ := h (every nsB 10000) (silent_env _ (timely_every _ _)) hp
    (sendsOften_every _ _) (callsIn_every _ _ _)
  exact silent_not_sent _ n f hs

theorem silent_not_C11resolve : ¬ C11resolve silent := by
  intro h
  have hr : ∀ m τ, openThenStatus m = .frame τ arpReplyB →
      ∃ n f, n < m ∧ silent.Sent openThenStatus n f ∧ ArpAsked f := by
    intro m τ hm; rcases m with _ | m <;> simp [openThenStatus, after1, callAt] at hm
  obtain ⟨⟨n, f, _, _, hs, _⟩, _⟩ := h openThenStatus (silent_env _ openThenStatus_timely) rfl
    (openThenStatus_frames _) hr openThenStatus_calls
  exact silent_not_sent _ n f hs

theorem silent_not_C11 : ¬ C11 silent := fun h => silent_not_C11arp h.1

/-! ## D12 -/

theorem silent_twoOut (s : Sched) (n : Nat) : twoOut silent silent s n = [] := by
  unfold twoOut; split <;> rfl

theorem silent_receivedB (s : Sched) (n : Nat) : receivedB silent silent s n = [] := by
  simp [receivedB, silent_twoOut]

theorem not_silent_twoSent (s : Sched) (x : Side) (n : Nat) (f : Bytes) :
    ¬ TwoSent silent silent s x n f := by
  rintro ⟨_, h⟩; rw [silent_twoOut] at h; cases h

/-- B listens, A opens and sends, then B's RECEIVE at every input. -/
def twoCourse : Sched
  | 0 => (.b, .call 0 (.tcpOpenPassive 0 80))
  | 1 => (.a, .call 0 connect)
  | 2 => (.a, .call 0 (.tcpSend 0 hello))
  | n + 3 => (.b, .call (n + 3) (.tcpReceive 0))

theorem silent_not_C12 : ¬ C12 silent silent := by
  intro h
  have hd : TwoDriven silent silent twoCourse := by
    refine ⟨fun x n t ht => ?_, fun n => ?_, fun T => ⟨T + 3, ?_⟩⟩
    · cases x <;> cases ht
    · rcases n with _ | _ | _ | n <;> simp [twoCourse, In.now]
    · simp [twoCourse, In.now]
  have hl : FairLink silent silent twoCourse := by
    refine ⟨fun n x τ f hn => ?_, fun x f ho => ?_, fun x src dst sp dp p ho => ?_⟩
    · rcases n with _ | _ | _ | n <;> simp [twoCourse] at hn
    · obtain ⟨m, _, hm⟩ := ho 0; exact absurd hm (not_silent_twoSent _ _ _ _)
    · obtain ⟨m, _, f, hm, _⟩ := ho 0; exact absurd hm (not_silent_twoSent _ _ _ _)
  have ho : Often fun m => ∃ τ, twoCourse m = (.b, .call τ (.tcpReceive 0)) :=
    fun n => ⟨n + 3, by omega, n + 3, rfl⟩
  have hc : ∀ m x τ q, twoCourse m = (x, .call τ q) → m ≤ 2 ∨ (x = .b ∧ q = .tcpReceive 0) ∨
      q = .tcpStatus 0 := by
    intro m x τ q hq
    rcases m with _ | _ | _ | m
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · simp only [twoCourse, Prod.mk.injEq, In.call.injEq] at hq
      exact Or.inr (Or.inl ⟨hq.1.symm, hq.2.2.symm⟩)
  obtain ⟨_, ⟨n, hn⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, m, _, _, hm⟩⟩ :=
    h twoCourse hd hl rfl rfl rfl ho hc
  · rw [silent_receivedB] at hn
    cases hn
  · rw [silent_twoOut] at hm
    cases hm

/-! ## D12: a stack that gives up at once

The R2 end of D12 is not met by giving up early. `quitter` reports to its
user that connection 0 was aborted at the input that opens it, at clock 0,
long before R2 (180 s, `hostA`) could elapse. With a silent B it fails D12 on
`twoCourse`: B's user receives nothing, and no correct endpoint log of what
crossed A's sides deletes the connection for R2 by then, since R2 reached at
an expiry means a first transmission at least 180 s before it. -/

/-- A stack that gives up on a connection as soon as its user opens it: it
answers the OPEN and at once reports connection 0 aborted. It sends no frame
and never asks to be polled. -/
def quitter : Box where
  S := Unit
  start := ()
  step _ i := ((), match i with
    | .call _ (.tcpOpenActive 0 _ _ _) => [.answer .ok, .answer (.report 0 .aborted)]
    | _ => [])
  wake _ := none

theorem quitter_no_frame (st : Unit) (i : In) (f : Bytes) : Out.frame f ∉ (quitter.step st i).2 := by
  intro h
  simp only [quitter] at h
  split at h <;> simp at h

theorem quitter_twoOut_b (s : Sched) (n : Nat) (hb : (s n).1 = .b) : twoOut quitter silent s n = [] := by
  unfold twoOut; split
  · rename_i i heq; rw [heq] at hb; cases hb
  · rfl

theorem not_quitter_twoSent (s : Sched) (x : Side) (n : Nat) (f : Bytes) :
    ¬ TwoSent quitter silent s x n f := by
  rintro ⟨_, h⟩
  unfold twoOut at h; split at h
  · exact quitter_no_frame _ _ _ h
  · cases h

theorem quitter_receivedB (s : Sched) (n : Nat) : receivedB quitter silent s n = [] := by
  simp only [receivedB, List.flatMap_eq_nil_iff]
  intro m _
  split
  · rename_i hb; rw [quitter_twoOut_b s m hb]; rfl
  · rfl

/-- The quitter does give up: on `twoCourse` it reports connection 0
aborted at input 1, the OPEN, at clock 0. -/
theorem quitter_reports : Out.answer (.report 0 .aborted) ∈ twoOut quitter silent twoCourse 1 := by
  simp [twoOut, twoCourse, quitter, connect]

theorem forall₂_mem {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ x ∈ l₁, ∃ y ∈ l₂, R x y
  | _, _, .nil, _, hx => by cases hx
  | _, _, .cons h t, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, by simp, h⟩
    · obtain ⟨y, hy, r⟩ := forall₂_mem t x hx
      exact ⟨y, by simp [hy], r⟩

/-- No user call of the scenario is the setting of R2. -/
theorem not_callShown_setR2 (q : Call) (r : Option TcpProtoSpec.Threshold) :
    ¬ CallShown q (.setR2 r) := by
  intro h
  unfold CallShown at h
  split at h <;> simp_all

/-- A's log of the connection has no R2 setting in it: every application call
it records is one the user made, and the user never sets R2. -/
theorem logOfA_no_setR2 {bA bB : Box} {s : Sched} {n : Nat} {Message : Type}
    {tr : List (TcpProtoSpec.Entry Message)} (h : LogOfA bA bB s n tr) :
    ∀ e ∈ tr, ∀ t r, e ≠ .user t (.setR2 r) := by
  intro e he t r heq
  subst heq
  have hf : TcpProtoSpec.Entry.user t (.setR2 r) ∈ tr.filter entryCrosses :=
    List.mem_filter.2 ⟨he, rfl⟩
  obtain ⟨o, _, ho⟩ := forall₂_mem h.1 _ hf
  cases o with
  | call t' q => exact not_callShown_setR2 q r ho.2
  | sent => exact ho
  | taken => exact ho

/-- With no R2 setting in the log, R2 for data is the configuration's. -/
theorem r2Now_of_no_setR2 {Message : Type} (cfg : TcpProtoSpec.EndpointConfig)
    (q : List (TcpProtoSpec.Entry Message)) (h : ∀ e ∈ q, ∀ t r, e ≠ .user t (.setR2 r)) :
    TcpProtoSpec.r2Now cfg q = cfg.r2 := by
  unfold TcpProtoSpec.r2Now TcpProtoSpec.lastCall
  rw [List.filterMap_eq_nil_iff.2]
  · rfl
  · intro e he
    have he' : e ∈ q := List.mem_reverse.1 he
    cases e with
    | user t c =>
      cases c with
      | setR2 r => exact absurd rfl (h _ he' t r)
      | _ => rfl
    | _ => rfl

/-- In a log of A's connection with R2 at 180 s, a deletion for R2 comes at
least 180 s after time 0: R2 is reached at the timer's expiry only 180 s
after a first transmission, and the deletion is no earlier than the expiry. -/
theorem r2Closed_late {bA bB : Box} {s : Sched} {n : Nat} {Message : Type}
    {tr : List (TcpProtoSpec.Entry Message)} {cfg : TcpProtoSpec.EndpointConfig}
    {a : TcpProtoSpec.Agreed} {i t : Nat}
    (hr2 : cfg.r2 = some (.elapsed hostA.r2Ms)) (hr2s : cfg.r2Syn = some (.elapsed hostA.r2Ms))
    (times : TcpProtoSpec.EntryTimesOk tr) (hlog : LogOfA bA bB s n tr) (hc : R2Closed cfg a tr i t) :
    180000 ≤ t := by
  obtain ⟨hi, j, te, y, r2, hresp, hj, _, _, hth, hreach, _⟩ := hc
  have hnone : ∀ e ∈ tr.take (j + 1), ∀ t r, e ≠ .user t (.setR2 r) :=
    fun e he => logOfA_no_setR2 hlog e (List.mem_of_mem_take he)
  have hr2v : ∃ m, r2 = .elapsed m ∧ 180000 ≤ m := by
    unfold TcpProtoSpec.thresholds at hth
    dsimp only at hth
    split at hth
    · rw [hr2s] at hth
      cases h1 : cfg.r1Syn <;> simp only [h1, TcpProtoSpec.r2AboveR1, Option.some.injEq] at hth
      · exact ⟨hostA.r2Ms, hth.symm, Nat.le_refl _⟩
      · exact ⟨_, hth.symm, Nat.le_max_left _ _⟩
    · rw [r2Now_of_no_setR2 cfg _ hnone, hr2] at hth
      cases h1 : cfg.r1 <;> simp only [h1, TcpProtoSpec.r2AboveR1, Option.some.injEq] at hth
      · exact ⟨hostA.r2Ms, hth.symm, Nat.le_refl _⟩
      · exact ⟨_, hth.symm, Nat.le_max_left _ _⟩
  obtain ⟨m, rfl, hm⟩ := hr2v
  simp only [TcpProtoSpec.reached] at hreach
  split at hreach <;>
    (simp only [Option.any_eq_true, decide_eq_true_eq] at hreach
     obtain ⟨f, _, hf⟩ := hreach
     have hji : j < i := TcpProtoSpec.lt_of_inResponse hresp
     have := times j i hji _ _ hj hi
     simp only [TcpProtoSpec.Entry.time, TcpProtoSpec.Event.time] at this
     omega)

theorem quitter_not_C12 : ¬ C12 quitter silent := by
  intro h
  have hd : TwoDriven quitter silent twoCourse := by
    refine ⟨fun x n t ht => ?_, fun n => ?_, fun T => ⟨T + 3, ?_⟩⟩
    · cases x <;> cases ht
    · rcases n with _ | _ | _ | n <;> simp [twoCourse, In.now]
    · simp [twoCourse, In.now]
  have hl : FairLink quitter silent twoCourse := by
    refine ⟨fun n x τ f hn => ?_, fun x f ho => ?_, fun x src dst sp dp p ho => ?_⟩
    · rcases n with _ | _ | _ | n <;> simp [twoCourse] at hn
    · obtain ⟨m, _, hm⟩ := ho 0; exact absurd hm (not_quitter_twoSent _ _ _ _)
    · obtain ⟨m, _, f, hm, _⟩ := ho 0; exact absurd hm (not_quitter_twoSent _ _ _ _)
  have ho : Often fun m => ∃ τ, twoCourse m = (.b, .call τ (.tcpReceive 0)) :=
    fun n => ⟨n + 3, by omega, n + 3, rfl⟩
  have hc : ∀ m x τ q, twoCourse m = (x, .call τ q) → m ≤ 2 ∨ (x = .b ∧ q = .tcpReceive 0) ∨
      q = .tcpStatus 0 := by
    intro m x τ q hq
    rcases m with _ | _ | _ | m
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · simp only [twoCourse, Prod.mk.injEq, In.call.injEq] at hq
      exact Or.inr (Or.inl ⟨hq.1.symm, hq.2.2.symm⟩)
  obtain ⟨_, ⟨n, hn⟩ | ⟨n, _, tr, cfg, a, _, _, _, _, _, i, t, hr2, hr2s, htr, hlog, hcl, m, hnm, hma, _⟩⟩ :=
    h twoCourse hd hl rfl rfl rfl ho hc
  · rw [quitter_receivedB] at hn
    cases hn
  · have hlate := r2Closed_late hr2 hr2s htr.2.1 hlog hcl
    obtain ⟨hi, _⟩ := hcl
    have htn : t ≤ (twoCourse n).2.now := hlog.2 _ (List.mem_of_getElem? hi)
    -- A takes inputs 1 and 2 only, both at clock 0; every later input is B's.
    have hn0 : n ≤ 2 → (twoCourse n).2.now = 0 := by
      intro hn
      rcases n with _ | _ | _ | n
      · rfl
      · rfl
      · rfl
      · omega
    rcases m with _ | _ | _ | m
    · simp [twoCourse] at hma
    · have := hn0 (by omega); omega
    · have := hn0 (by omega); omega
    · simp [twoCourse] at hma

/-! ## No consequence follows from the safety half -/

section Safety

variable {E : Type} (r : Host → Machines.Rfc E Bytes Answer Call Bytes)

/-- The safety half of the joined spec, as `Meets`. -/
def safetyHalf : Meets := fun h b => StackAllowed (r h) b

theorem D1_needs_required (hr : Receptive (r hostA)) : ¬ D1 (safetyHalf r) :=
  fun hD => silent_not_C1 (hD silent (silent_allowed hr))

theorem D2_needs_required (hr : Receptive (r hostA)) : ¬ D2 (safetyHalf r) :=
  fun hD => silent_not_C2 (hD silent (silent_allowed hr))

theorem D3_needs_required (hr : Receptive (r hostA)) : ¬ D3 (safetyHalf r) :=
  fun hD => silent_not_C3 (hD silent (silent_allowed hr))

theorem D4_needs_required (hr : Receptive (r hostA)) : ¬ D4 (safetyHalf r) :=
  fun hD => silent_not_C4send (hD silent (silent_allowed hr)).1

theorem D5_needs_required (hr : Receptive (r hostA)) : ¬ D5 (safetyHalf r) :=
  fun hD => silent_not_C5 (hD silent (silent_allowed hr))

theorem D6_needs_required (hr : Receptive (r hostA)) : ¬ D6 (safetyHalf r) :=
  fun hD => silent_not_C6 (hD silent (silent_allowed hr))

theorem D7_needs_required (hr : Receptive (r hostA)) : ¬ D7 (safetyHalf r) :=
  fun hD => silent_not_C7 (hD silent (silent_allowed hr))

theorem D8_needs_required (hr : Receptive (r hostA)) : ¬ D8 (safetyHalf r) :=
  fun hD => silent_not_C8 (hD silent (silent_allowed hr))

theorem D9_needs_required (hr : Receptive (r hostA)) : ¬ D9 (safetyHalf r) :=
  fun hD => silent_not_C9 (hD silent (silent_allowed hr))

theorem D10_needs_required (hr : Receptive (r hostA)) : ¬ D10 (safetyHalf r) :=
  fun hD => silent_not_C10 (hD silent (silent_allowed hr))

theorem D11_needs_required (hr : Receptive (r hostA)) : ¬ D11 (safetyHalf r) :=
  fun hD => silent_not_C11 (hD silent (silent_allowed hr))

theorem D12_needs_required (hrA : Receptive (r hostA)) (hrB : Receptive (r hostB)) :
    ¬ D12 (safetyHalf r) :=
  fun hD => silent_not_C12 (hD silent silent (silent_allowed hrA) (silent_allowed hrB))

/-- A `Meets` that holds of the quitter as A (with a silent B) does not give
D12: giving up at once is not the R2 end. -/
theorem D12_not_by_quitting (M : Meets) (hA : M hostA quitter) (hB : M hostB silent) : ¬ D12 M :=
  fun hD => quitter_not_C12 (hD quitter silent hA hB)

end Safety

end StackConsequences
