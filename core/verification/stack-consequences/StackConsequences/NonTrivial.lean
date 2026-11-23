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
  obtain ⟨_, n, hn⟩ := h twoCourse hd hl rfl rfl rfl ho hc
  rw [silent_receivedB] at hn
  cases hn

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

end Safety

end StackConsequences
