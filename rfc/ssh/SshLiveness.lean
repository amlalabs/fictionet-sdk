import SshSatisfiableServer

/-! # Liveness: two parties over one connection

The spec describes each party by itself (`Party`, `PartyLive`). Here a client
and a server run together over one connection, and the theorems say what
they get done under the fairness the RFCs assume.

The connection. RFC 4253 §4: "SSH works over any 8-bit clean,
binary-transparent transport"; §4.1 names TCP/IP. Each direction is one
ordered stream, so what a party has received is, in order, a prefix of what
the other party has sent (`Exec`).

Fairness (`Exec.Fair`): a party that is not waiting for input and has not
closed the connection takes its next step after a finite time (`Acts`), and a
message sent is received after a finite time unless the receiver has closed
the connection (`Delivers`). Nothing more is assumed: a party may still close
the connection at any point, as RFC 4253 §11.1 allows ("This message causes
immediate termination of the connection"), so every conclusion ends with
the alternative that the connection is closed.

What is proved:
* `Behaviour.discharges`: for each party and each of its obligations
  (`PartyLive`), either the party stops for good at a trace where the
  connection is closed or where it waits owing nothing, or it runs forever
  and every obligation owed along the run is met later or the connection
  closes.
* `Behaviour.discharged`: for an obligation that stays owed once owed, it is
  met after a finite time or the connection closes. Applied to RFC 4253
  §4.2/§7.1 (each side sends its KEXINIT, `kexinit_sent`), §7.1 (a guessed
  packet follows, `guess_sent`), RFC 4254 §5.1 (a processed CHANNEL_OPEN is
  answered, `open_replied`), §4 (a want-reply global request is answered,
  `global_replied`), RFC 4252 §6 (`auth_gate_closes`) and strict KEX §3.2
  (`strict_closes`).
* Across the connection: `kexinits_cross` (key exchange starts: each side
  sends its KEXINIT and receives the other's) and `open_answered` (the opener
  receives the answer to a CHANNEL_OPEN the peer processed).
* `Witness.fair_exec`: the premise can hold. The two witness parties of
  `SshSatisfiable` and `SshSatisfiableServer` run together in a fair
  execution, and their KEXINITs cross while the connection is open
  (`Witness.kexinits_cross_open`). -/

namespace Ssh
namespace Liveness

/-! ## One party's side of an execution -/

/-- A party's trace at each moment of an execution: empty at the start, a
trace of the party at every moment, and one event longer or unchanged at each
step. -/
structure Behaviour (T : Party) where
  tr : Nat → Trace
  zero : tr 0 = []
  mem : ∀ n, T.traces (tr n)
  step : ∀ n, tr (n + 1) = tr n ∨ ∃ e, tr (n + 1) = tr n ++ [e]

/-- RFC fairness for one party: when it is not waiting for input and the
connection is open, it takes another step after a finite time. -/
def Behaviour.Acts {T : Party} (b : Behaviour T) : Prop :=
  ∀ n, NoDisconnect (b.tr n) → ¬ T.blocks (b.tr n) → ∃ k, n < k ∧ b.tr k ≠ b.tr n

namespace Behaviour

variable {T : Party} (b : Behaviour T)

theorem prefix_of_le {n m : Nat} (h : n ≤ m) : b.tr n <+: b.tr m := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih =>
    rcases b.step _ with h | ⟨e, h⟩
    · rw [h]; exact ih
    · rw [h]; exact ih.trans (List.prefix_append _ _)

theorem length_succ_le (n : Nat) : (b.tr (n + 1)).length ≤ (b.tr n).length + 1 := by
  rcases b.step n with h | ⟨e, h⟩ <;> simp [h]

theorem length_mono {n m : Nat} (h : n ≤ m) : (b.tr n).length ≤ (b.tr m).length :=
  (b.prefix_of_le h).length_le

/-- Lengths grow by at most one per step, so every length in between is
reached. -/
theorem attain (n d k : Nat) (hk1 : (b.tr n).length ≤ k) (hk2 : k ≤ (b.tr (n + d)).length) :
    ∃ j, n ≤ j ∧ j ≤ n + d ∧ (b.tr j).length = k := by
  induction d with
  | zero => exact ⟨n, le_rfl, le_rfl, by simp at hk2; omega⟩
  | succ d ih =>
    have e : n + (d + 1) = n + d + 1 := rfl
    rw [e] at hk2
    by_cases hk : k ≤ (b.tr (n + d)).length
    · obtain ⟨j, h1, h2, h3⟩ := ih hk
      exact ⟨j, h1, by omega, h3⟩
    · have := b.length_succ_le (n + d)
      exact ⟨n + d + 1, by omega, by omega, by omega⟩

/-- Two moments of one behaviour see the same event at a position both
traces have. -/
theorem get_agree {n n' i : Nat} (h : i < (b.tr n).length) (h' : i < (b.tr n').length) :
    (b.tr n)[i]? = (b.tr n')[i]? := by
  rcases le_total n n' with hle | hle
  · obtain ⟨u, hu⟩ := b.prefix_of_le hle
    rw [← hu, List.getElem?_append_left h]
  · obtain ⟨u, hu⟩ := b.prefix_of_le hle
    rw [← hu, List.getElem?_append_left h']

/-- Either the trace stops changing, or it grows without bound. -/
theorem stops_or_grows :
    (∃ N, ∀ m, N ≤ m → b.tr m = b.tr N) ∨ (∀ k, ∃ n, k ≤ (b.tr n).length) := by
  by_cases h : ∀ k, ∃ n, k ≤ (b.tr n).length
  · exact Or.inr h
  · left
    simp only [not_forall, not_exists, not_le] at h
    obtain ⟨B, hB⟩ := h
    have hmax : ∃ N, ∀ m, (b.tr m).length ≤ (b.tr N).length := by
      by_contra hc
      simp only [not_exists, not_forall, not_le] at hc
      have hall : ∀ k, ∃ n, k ≤ (b.tr n).length := by
        intro k
        induction k with
        | zero => exact ⟨0, Nat.zero_le _⟩
        | succ k ih =>
          obtain ⟨n, hn⟩ := ih
          obtain ⟨m, hm⟩ := hc n
          exact ⟨m, by omega⟩
      obtain ⟨n, hn⟩ := hall B
      have := hB n
      omega
    obtain ⟨N, hN⟩ := hmax
    refine ⟨N, fun m hm => ?_⟩
    have hp := b.prefix_of_le hm
    exact (hp.eq_of_length (le_antisymm hp.length_le (hN m))).symm

/-- The infinite run of a behaviour that grows without bound. -/
noncomputable def runOf (h : ∀ k, ∃ n, k ≤ (b.tr n).length) : Nat → Ev :=
  fun i => ((b.tr (Classical.choose (h (i + 1))))[i]?).getD .closed

theorem runOf_get (h : ∀ k, ∃ n, k ≤ (b.tr n).length) (n i : Nat) (hi : i < (b.tr n).length) :
    (b.tr n)[i]? = some (b.runOf h i) := by
  have hc := Classical.choose_spec (h (i + 1))
  have hi' : i < (b.tr (Classical.choose (h (i + 1)))).length := by omega
  unfold runOf
  rw [b.get_agree hi hi']
  rw [List.getElem?_eq_getElem hi']
  rfl

theorem runPrefix_runOf (h : ∀ k, ∃ n, k ≤ (b.tr n).length) (n k : Nat)
    (hk : k ≤ (b.tr n).length) : runPrefix (b.runOf h) k = (b.tr n).take k := by
  induction k with
  | zero => simp [runPrefix]
  | succ k ih =>
    have hk' : k < (b.tr n).length := by omega
    rw [List.take_add_one, ← ih (by omega), b.runOf_get h n k hk']
    simp [runPrefix, List.range_succ]

theorem run_of_grows (h : ∀ k, ∃ n, k ≤ (b.tr n).length) : Run T (b.runOf h) := by
  intro k
  obtain ⟨n, hn⟩ := h k
  obtain ⟨j, -, -, hj⟩ := b.attain 0 n k (by rw [b.zero]; simp) (by simpa using hn)
  rw [b.runPrefix_runOf h j k (by omega), ← hj, List.take_length]
  exact b.mem j

/-- In a behaviour that grows without bound, any length from moment `n` on
is reached at a moment after `n`. -/
theorem attain_after (h : ∀ k, ∃ n, k ≤ (b.tr n).length) (n k : Nat)
    (hk : (b.tr n).length ≤ k) : ∃ m, n ≤ m ∧ (b.tr m).length = k := by
  obtain ⟨n', hn'⟩ := h k
  have hmono := b.length_mono (Nat.le_max_left n n')
  have hmono' := b.length_mono (Nat.le_max_right n n')
  obtain ⟨j, h1, -, h3⟩ := b.attain n (max n n' - n) k hk (by
    rw [Nat.add_sub_cancel' (Nat.le_max_left n n')]; omega)
  exact ⟨j, h1, h3⟩

/-- Every obligation of a fair party is discharged: either the party stops
for good at a trace where the connection is closed or where it waits owing
nothing, or it runs forever and every obligation owed along the run is met
later or the connection closes. -/
theorem discharges (o : Obligation) (hO : Obliged T o) (fair : b.Acts) :
    (∃ N, (∀ m, N ≤ m → b.tr m = b.tr N) ∧
      (¬ NoDisconnect (b.tr N) ∨ (Idle T (b.tr N) ∧ ∀ i, o.owed (b.tr N) i → o.met (b.tr N) i))) ∨
    (∀ n i, o.owed (b.tr n) i → ∃ m, n ≤ m ∧ (o.met (b.tr m) i ∨ ¬ NoDisconnect (b.tr m))) := by
  rcases b.stops_or_grows with ⟨N, hN⟩ | h
  · left
    refine ⟨N, hN, ?_⟩
    by_cases hc : NoDisconnect (b.tr N)
    · by_cases hbl : T.blocks (b.tr N)
      · exact Or.inr ⟨⟨hbl, hc⟩, fun i ho => hO.1 _ ⟨hbl, hc⟩ i ho⟩
      · obtain ⟨k, hk, hne⟩ := fair N hc hbl
        exact absurd (hN k (by omega)) hne
    · exact Or.inl hc
  · right
    intro n i ho
    have hr := b.run_of_grows h
    have hL := b.runPrefix_runOf h n (b.tr n).length le_rfl
    rw [List.take_length] at hL
    obtain ⟨k, hk, hmet⟩ := hO.2 _ hr (b.tr n).length i (by rw [hL]; exact ho)
    obtain ⟨m, hm, hlen⟩ := b.attain_after h n k hk
    have hP := b.runPrefix_runOf h m k (by omega)
    rw [← hlen, List.take_length] at hP
    rw [hlen] at hP
    exact ⟨m, hm, by rw [← hP]; exact hmet⟩

/-- An obligation that stays owed once it is owed is met after a finite
time, or the connection closes. -/
theorem discharged (o : Obligation) (hO : Obliged T o) (fair : b.Acts)
    (stable : ∀ t t' i, t <+: t' → o.owed t i → o.owed t' i) :
    ∀ n i, o.owed (b.tr n) i → ∃ m, n ≤ m ∧ (o.met (b.tr m) i ∨ ¬ NoDisconnect (b.tr m)) := by
  rcases b.discharges o hO fair with ⟨N, hN, hfin⟩ | h
  · intro n i ho
    have hM := hN (max n N) (Nat.le_max_right n N)
    have ho' : o.owed (b.tr N) i := by
      rw [← hM]; exact stable _ _ i (b.prefix_of_le (Nat.le_max_left n N)) ho
    refine ⟨max n N, Nat.le_max_left n N, ?_⟩
    rw [hM]
    rcases hfin with hc | ⟨_, hmet⟩
    · exact Or.inr hc
    · exact Or.inl (hmet i ho')
  · exact h

end Behaviour

/-! ## Facts about traces -/

theorem noDisconnect_of_prefix {t t' : Trace} (hp : t <+: t') (h : NoDisconnect t') :
    NoDisconnect t := fun e he => h e (hp.subset he)

theorem sentMsgs_prefix {t t' : Trace} (hp : t <+: t') : sentMsgs t <+: sentMsgs t' := by
  obtain ⟨u, rfl⟩ := hp
  simp only [sentMsgs, List.filterMap_append]
  exact List.prefix_append _ _

theorem mem_sentMsgs {t : Trace} {m : Msg} : m ∈ sentMsgs t ↔ Ev.send m ∈ t := by
  simp only [sentMsgs, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hm⟩
    cases e <;> simp at hm
    subst hm; exact he
  · intro h; exact ⟨_, h, rfl⟩

theorem mem_recvMsgs {t : Trace} {m : Msg} : m ∈ recvMsgs t ↔ ∃ s h, Ev.recv s m h ∈ t := by
  simp only [recvMsgs, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hm⟩
    cases e <;> simp at hm
    subst hm; exact ⟨_, _, he⟩
  · rintro ⟨s, h, he⟩; exact ⟨_, he, rfl⟩

theorem mem_of_getElem? {t : Trace} {i : Nat} {e : Ev} (h : t[i]? = some e) : e ∈ t :=
  List.mem_of_getElem? h

theorem prefix_getElem? {t t' : Trace} (hp : t <+: t') {i : Nat} {e : Ev} (h : t[i]? = some e) :
    t'[i]? = some e := by
  obtain ⟨u, rfl⟩ := hp
  have hi : i < t.length := by
    rcases Nat.lt_or_ge i t.length with hi | hi
    · exact hi
    · rw [List.getElem?_eq_none hi] at h; cases h
  rw [List.getElem?_append_left hi]
  exact h

/-- A KEXINIT position exists exactly when a KEXINIT was sent. -/
theorem sendPositions_ne_nil (p : Msg → Bool) :
    ∀ (k : Nat) (t : Trace),
      ((indexedFrom k t).filterMap (fun (i, e) => match e with
        | .send m => if p m then some i else none
        | _ => none)) ≠ [] → ∃ m, Ev.send m ∈ t ∧ p m = true
  | _, [] => by simp [indexedFrom]
  | k, e :: t => by
    intro h
    cases e with
    | send m =>
      by_cases hp : p m = true
      · exact ⟨m, List.mem_cons_self .., hp⟩
      · simp only [indexedFrom, List.filterMap_cons, hp] at h
        obtain ⟨m', hm', hp'⟩ := sendPositions_ne_nil p (k + 1) t (by simpa using h)
        exact ⟨m', List.mem_cons_of_mem _ hm', hp'⟩
    | recv s m h' =>
      simp only [indexedFrom, List.filterMap_cons] at h
      obtain ⟨m', hm', hp'⟩ := sendPositions_ne_nil p (k + 1) t h
      exact ⟨m', List.mem_cons_of_mem _ hm', hp'⟩
    | closed =>
      simp only [indexedFrom, List.filterMap_cons] at h
      obtain ⟨m', hm', hp'⟩ := sendPositions_ne_nil p (k + 1) t h
      exact ⟨m', List.mem_cons_of_mem _ hm', hp'⟩

theorem kexinit_of_sendPositions {t : Trace} (h : sendPositions t isKexinitMsg ≠ []) :
    ∃ ki, Ev.send (.kexinit ki) ∈ t := by
  obtain ⟨m, hm, hp⟩ := sendPositions_ne_nil isKexinitMsg 0 t h
  cases m <;> simp [isKexinitMsg] at hp
  exact ⟨_, hm⟩

/-! ## Executions -/

/-- One direction of the connection: what `b` has received is, in order, a
prefix of what `a` has sent (RFC 4253 §4: a binary-transparent transport;
§4.1: TCP/IP). -/
def Stream {A B : Party} (a : Behaviour A) (b : Behaviour B) : Prop :=
  ∀ n, recvMsgs (b.tr n) <+: sentMsgs (a.tr n)

/-- The network's fairness for one direction: a message `a` sent is received
by `b` after a finite time, unless `b` has closed the connection. -/
def Delivers {A B : Party} (a : Behaviour A) (b : Behaviour B) : Prop :=
  ∀ n j, j < (sentMsgs (a.tr n)).length →
    ∃ k, n ≤ k ∧ (j < (recvMsgs (b.tr k)).length ∨ ¬ NoDisconnect (b.tr k))

/-- A client and a server running over one connection. -/
structure Exec (C S : Party) where
  client : Behaviour C
  server : Behaviour S
  toServer : Stream client server
  toClient : Stream server client

/-- The fairness the RFCs assume: both parties act and the network
delivers. -/
structure Exec.Fair {C S : Party} (x : Exec C S) : Prop where
  clientActs : x.client.Acts
  serverActs : x.server.Acts
  deliversToServer : Delivers x.client x.server
  deliversToClient : Delivers x.server x.client

/-- A message one side sent is received by the other after a finite time,
unless the receiver has closed the connection. -/
theorem delivered {A B : Party} (a : Behaviour A) (b : Behaviour B) (hs : Stream a b)
    (hd : Delivers a b) (n : Nat) (m : Msg) (hm : m ∈ sentMsgs (a.tr n)) :
    ∃ k, n ≤ k ∧ (m ∈ recvMsgs (b.tr k) ∨ ¬ NoDisconnect (b.tr k)) := by
  obtain ⟨j, hj, hjm⟩ := List.getElem_of_mem hm
  obtain ⟨k, hk, hr⟩ := hd n j hj
  refine ⟨k, hk, ?_⟩
  rcases hr with hr | hr
  · left
    have h1 : (recvMsgs (b.tr k))[j]? = (sentMsgs (a.tr k))[j]? := by
      obtain ⟨u, hu⟩ := hs k
      rw [← hu, List.getElem?_append_left hr]
    have h2 : (sentMsgs (a.tr k))[j]? = some m := by
      obtain ⟨u, hu⟩ := sentMsgs_prefix (a.prefix_of_le hk)
      rw [← hu, List.getElem?_append_left hj, List.getElem?_eq_getElem hj, hjm]
    rw [h2] at h1
    exact List.mem_of_getElem? h1
  · exact Or.inr hr

/-- Closing is for good: a closed connection stays closed. -/
theorem closed_later {T : Party} (b : Behaviour T) {n m : Nat} (h : n ≤ m)
    (hc : ¬ NoDisconnect (b.tr n)) : ¬ NoDisconnect (b.tr m) :=
  fun ho => hc (noDisconnect_of_prefix (b.prefix_of_le h) ho)

/-! ## What each party gets done -/

section
variable {P : Prims} {A : AuthPolicy} {T : Party} {side : Side} (b : Behaviour T)

/-- RFC 4253 §4.2 and §7.1: each side sends its KEXINIT after a finite time,
or the connection closes. -/
theorem kexinit_sent (hT : PartyLive side P A T) (fair : b.Acts) :
    ∃ m, (∃ ki, Ev.send (.kexinit ki) ∈ b.tr m) ∨ ¬ NoDisconnect (b.tr m) := by
  obtain ⟨m, -, h⟩ := b.discharged initialKexinitObligation (by obtain ⟨-, -, hO, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hT; exact hO) fair
    (fun _ _ _ _ h => h) 0 0 rfl
  rcases h with h | h
  · exact ⟨m, Or.inl (kexinit_of_sendPositions h)⟩
  · exact ⟨m, Or.inr h⟩

/-- RFC 4253 §7.1: a KEXINIT sent with first_kex_packet_follows is followed
by the guessed packet after a finite time, or the connection closes. -/
theorem guess_sent (hT : PartyLive side P A T) (fair : b.Acts) (n i : Nat)
    (h : guessedPacketObligation.owed (b.tr n) i) :
    ∃ m, n ≤ m ∧ ((nextSend (b.tr m) i).isSome = true ∨ ¬ NoDisconnect (b.tr m)) :=
  b.discharged guessedPacketObligation (by obtain ⟨-, -, -, -, -, hO, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hT; exact hO) fair
    (fun _ _ _ hp ⟨ki, h1, h2⟩ => ⟨ki, prefix_getElem? hp h1, h2⟩) n i h

/-- RFC 4254 §5.1: a processed CHANNEL_OPEN is answered with
OPEN_CONFIRMATION or OPEN_FAILURE after a finite time, or the connection
closes. -/
theorem open_replied (hT : PartyLive side P A T) (fair : b.Acts) (n i : Nat)
    (h : openObligation.owed (b.tr n) i) :
    ∃ m, n ≤ m ∧ (openObligation.met (b.tr m) i ∨ ¬ NoDisconnect (b.tr m)) :=
  b.discharged openObligation (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hO, -, -, -⟩ := hT; exact hO) fair
    (fun _ _ _ hp ⟨s, r, w, mp, ty, h1⟩ => ⟨s, r, w, mp, ty, prefix_getElem? hp h1⟩) n i h

/-- RFC 4254 §4: a processed want-reply global request is answered after a
finite time, or the connection closes. -/
theorem global_replied (hT : PartyLive side P A T) (fair : b.Acts) (n i : Nat)
    (h : globalObligation.owed (b.tr n) i) :
    ∃ m, n ≤ m ∧ (globalObligation.met (b.tr m) i ∨ ¬ NoDisconnect (b.tr m)) :=
  b.discharged globalObligation (by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hO, -, -, -, -⟩ := hT; exact hO) fair
    (fun _ _ _ hp ⟨s, r, h1⟩ => ⟨s, r, prefix_getElem? hp h1⟩) n i h

/-- RFC 4252 §6: a server that refused a connection-layer message received
before authentication closes the connection after a finite time. -/
theorem auth_gate_closes (hT : PartyLive side P A T) (fair : b.Acts) (n i : Nat)
    (h : (authGateObligation side).owed (b.tr n) i) :
    ∃ m, n ≤ m ∧ ((authGateObligation side).met (b.tr m) i ∨ ¬ NoDisconnect (b.tr m)) :=
  b.discharged (authGateObligation side) (by obtain ⟨-, -, -, -, -, -, -, -, hO, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hT; exact hO) fair
    (fun _ _ _ hp ⟨hs, s, m, h1⟩ => ⟨hs, s, m, prefix_getElem? hp h1⟩) n i h

/-- Strict KEX §3.2: a party that refused a message for breaking strict KEX
closes the connection after a finite time. -/
theorem strict_closes (hT : PartyLive side P A T) (fair : b.Acts) (n i : Nat)
    (h : strictKexObligation.owed (b.tr n) i) :
    ∃ m, n ≤ m ∧ (strictKexObligation.met (b.tr m) i ∨ ¬ NoDisconnect (b.tr m)) :=
  b.discharged strictKexObligation (by obtain ⟨-, -, -, -, -, -, -, -, -, hO, -, -, -, -, -, -, -, -, -, -, -⟩ := hT; exact hO) fair
    (fun _ _ _ hp ⟨s, m, h1⟩ => ⟨s, m, prefix_getElem? hp h1⟩) n i h

end

/-! ## Across the connection -/

section
variable {P : Prims} {A A' : AuthPolicy} {C S : Party}

/-- One side's KEXINIT reaches the other: after a finite time `a` has sent a
KEXINIT that `b` has received, or one of them has closed the connection. -/
theorem kexinit_crosses {side : Side} {TA TB : Party} (a : Behaviour TA) (b : Behaviour TB)
    (hA : PartyLive side P A TA) (fairA : a.Acts) (hs : Stream a b) (hd : Delivers a b) :
    ∃ m, (∃ ki, Ev.send (.kexinit ki) ∈ a.tr m ∧ ∃ sq h, Ev.recv sq (.kexinit ki) h ∈ b.tr m) ∨
      ¬ NoDisconnect (a.tr m) ∨ ¬ NoDisconnect (b.tr m) := by
  obtain ⟨n, hn⟩ := kexinit_sent a hA fairA
  rcases hn with ⟨ki, hki⟩ | hc
  · obtain ⟨k, hk, hr⟩ := delivered a b hs hd n (.kexinit ki) (mem_sentMsgs.mpr hki)
    rcases hr with hr | hr
    · exact ⟨k, Or.inl ⟨ki, (a.prefix_of_le hk).subset hki, mem_recvMsgs.mp hr⟩⟩
    · exact ⟨k, Or.inr (Or.inr hr)⟩
  · exact ⟨n, Or.inr (Or.inl hc)⟩

/-- RFC 4253 §4.2 and §7.1, key exchange begins: in every fair execution of a
conforming client and a conforming server, after a finite time each side has
sent its KEXINIT and received the other side's, or the connection is
closed. -/
theorem kexinits_cross (x : Exec C S) (hf : x.Fair) (hC : PartyLive .client P A C)
    (hS : PartyLive .server P A' S) :
    ∃ m, ((∃ ki, Ev.send (.kexinit ki) ∈ x.client.tr m ∧ ∃ sq h, Ev.recv sq (.kexinit ki) h ∈ x.server.tr m) ∧
      (∃ ki, Ev.send (.kexinit ki) ∈ x.server.tr m ∧ ∃ sq h, Ev.recv sq (.kexinit ki) h ∈ x.client.tr m)) ∨
      ¬ NoDisconnect (x.client.tr m) ∨ ¬ NoDisconnect (x.server.tr m) := by
  obtain ⟨m1, h1⟩ := kexinit_crosses x.client x.server hC hf.clientActs x.toServer hf.deliversToServer
  obtain ⟨m2, h2⟩ := kexinit_crosses x.server x.client hS hf.serverActs x.toClient hf.deliversToClient
  refine ⟨max m1 m2, ?_⟩
  have l1 := Nat.le_max_left m1 m2
  have l2 := Nat.le_max_right m1 m2
  rcases h1 with ⟨ki, hs1, sq, hh, hr1⟩ | hc | hc
  · rcases h2 with ⟨ki', hs2, sq', hh', hr2⟩ | hc | hc
    · exact Or.inl ⟨⟨ki, (x.client.prefix_of_le l1).subset hs1, sq, hh, (x.server.prefix_of_le l1).subset hr1⟩,
        ⟨ki', (x.server.prefix_of_le l2).subset hs2, sq', hh', (x.client.prefix_of_le l2).subset hr2⟩⟩
    · exact Or.inr (Or.inr (closed_later x.server l2 hc))
    · exact Or.inr (Or.inl (closed_later x.client l2 hc))
  · exact Or.inr (Or.inl (closed_later x.client l1 hc))
  · exact Or.inr (Or.inr (closed_later x.server l1 hc))

/-- RFC 4254 §5.1, across the connection: when `b` has processed a
CHANNEL_OPEN for the sender's channel `r`, the sender `a` receives an
OPEN_CONFIRMATION or OPEN_FAILURE for channel `r` after a finite time, or
the connection is closed. -/
theorem open_answered {side : Side} {TA TB : Party} (a : Behaviour TA) (b : Behaviour TB)
    (hB : PartyLive side P A TB) (fairB : b.Acts) (hs : Stream b a) (hd : Delivers b a)
    (n i : Nat) (sq : Nat) (r w mp : UInt32) (ty : ChanType)
    (hopen : (b.tr n)[i]? = some (Ev.recv sq (.channelOpen r w mp ty) .processed)) :
    ∃ m, n ≤ m ∧ ((∃ msg sq' h, Ev.recv sq' msg h ∈ a.tr m ∧ isOpenReply msg = true ∧
      chanRecipient msg = some r) ∨ ¬ NoDisconnect (a.tr m) ∨ ¬ NoDisconnect (b.tr m)) := by
  obtain ⟨k, hk, hmet⟩ := open_replied b hB fairB n i ⟨sq, r, w, mp, ty, hopen⟩
  rcases hmet with ⟨sq2, r2, w2, mp2, ty2, j, msg, h1, -, hj, hrep, hrec⟩ | hc
  · have hk' := prefix_getElem? (b.prefix_of_le hk) hopen
    rw [h1] at hk'
    simp only [Option.some.injEq, Ev.recv.injEq, Msg.channelOpen.injEq] at hk'
    obtain ⟨-, ⟨rfl, -, -, -⟩, -⟩ := hk'
    obtain ⟨k2, hk2, hr⟩ := delivered b a hs hd k msg (mem_sentMsgs.mpr (mem_of_getElem? hj))
    refine ⟨k2, hk.trans hk2, ?_⟩
    rcases hr with hr | hr
    · obtain ⟨sq', h, hm⟩ := mem_recvMsgs.mp hr
      exact Or.inl ⟨msg, sq', h, hm, hrep, hrec⟩
    · exact Or.inr (Or.inl hr)
  · exact ⟨k, hk, Or.inr (Or.inr hc)⟩

end

/-! ## The premise can hold: the witness session as a fair execution -/

namespace Witness

open Ssh.Witness Ssh.WitnessServer

/-- Who takes each step of the session of `Ssh.Witness.run` and
`Ssh.WitnessServer.srun`, in order: the server sends its KEXINIT, the client
sends its own and receives the server's, and so on to the end, where the
client and then the server close the connection. Each receive comes after
the matching send. -/
def sched : List Side :=
  [.server, .client, .client, .server, .client, .server, .server, .server, .client, .client,
   .client, .server, .client, .server, .server, .client, .client, .server, .server, .client,
   .client, .server, .server, .client, .client, .server, .server, .client, .client, .server,
   .server, .client, .client, .server]

/-- How many events `side` has taken after `n` steps. -/
def cnt (side : Side) (n : Nat) : Nat := ((sched.take n).filter (· == side)).length

theorem cnt_step (side : Side) (n : Nat) : cnt side (n + 1) = cnt side n ∨ cnt side (n + 1) = cnt side n + 1 := by
  unfold cnt
  rw [List.take_add_one, List.filter_append, List.length_append]
  cases sched[n]? with
  | none => simp
  | some x =>
    by_cases hx : (x == side) = true
    · right; simp [hx]
    · left; simp [hx]

theorem cnt_ge (side : Side) {n : Nat} (h : 34 ≤ n) : cnt side n = cnt side 34 := by
  unfold cnt
  rw [List.take_of_length_le (by simpa [sched] using h), List.take_of_length_le (by simp [sched])]

/-- One party's side of the session after `n` steps. -/
def beh (T : Party) (l : Trace) (side : Side) (hT : ∀ t, t <+: l → T.traces t) : Behaviour T where
  tr n := l.take (cnt side n)
  zero := rfl
  mem n := hT _ (List.take_prefix _ _)
  step n := by
    rcases cnt_step side n with h | h
    · exact Or.inl (by rw [h])
    · rw [h, List.take_add_one]
      cases l[cnt side n]? with
      | none => exact Or.inl (by simp)
      | some e => exact Or.inr ⟨e, by simp⟩

variable (P : Prims) (sign : Bytes → Bytes)

/-- The client's side of the session. -/
def client : Behaviour (clientParty P sign) := beh _ (run P sign) .client (fun _ h => Or.inl h)

/-- The server's side of the session. -/
def server : Behaviour (serverParty P sign) := beh _ (srun P sign) .server (fun _ h => Or.inl h)

theorem recvMsgs_prefix {t t' : Trace} (hp : t <+: t') : recvMsgs t <+: recvMsgs t' := by
  obtain ⟨u, rfl⟩ := hp
  simp only [recvMsgs, List.filterMap_append]
  exact List.prefix_append _ _

theorem client_full {n : Nat} (h : 34 ≤ n) : (client P sign).tr n = run P sign := by
  change (run P sign).take (cnt .client n) = _
  rw [cnt_ge .client h]
  rfl

theorem server_full {n : Nat} (h : 34 ≤ n) : (server P sign).tr n = srun P sign := by
  change (srun P sign).take (cnt .server n) = _
  rw [cnt_ge .server h]
  rfl

theorem run_closed : ¬ NoDisconnect (run P sign) := fun h => h .closed (by simp [run])

theorem srun_closed : ¬ NoDisconnect (srun P sign) := fun h => h .closed (by simp [srun])

theorem toServer : Stream (client P sign) (server P sign) := by
  intro n
  rcases Nat.lt_or_ge n 34 with h | h
  · refine List.prefix_of_prefix_length_le
      (recvMsgs_prefix (List.take_prefix _ (srun P sign)))
      (sentMsgs_prefix (List.take_prefix _ (run P sign))) ?_
    iterate 34 (rcases n with _ | n; exact Nat.le_of_ble_eq_true rfl)
    omega
  · rw [client_full P sign h, server_full P sign h]
    exact List.prefix_refl _

theorem toClient : Stream (server P sign) (client P sign) := by
  intro n
  rcases Nat.lt_or_ge n 34 with h | h
  · refine List.prefix_of_prefix_length_le
      (recvMsgs_prefix (List.take_prefix _ (run P sign)))
      (sentMsgs_prefix (List.take_prefix _ (srun P sign))) ?_
    iterate 34 (rcases n with _ | n; exact Nat.le_of_ble_eq_true rfl)
    omega
  · rw [client_full P sign h, server_full P sign h]
    exact List.prefix_refl _

/-- The witness session as an execution over one connection. -/
def exec : Exec (clientParty P sign) (serverParty P sign) where
  client := client P sign
  server := server P sign
  toServer := toServer P sign
  toClient := toClient P sign

theorem acts {T : Party} (b : Behaviour T) (full : Trace) (hfull : ∀ n, 34 ≤ n → b.tr n = full)
    (hclosed : ¬ NoDisconnect full) : b.Acts := by
  intro n hn _
  rcases Nat.lt_or_ge n 34 with h | h
  · refine ⟨34, h, fun heq => ?_⟩
    rw [hfull 34 le_rfl] at heq
    exact hclosed (heq ▸ hn)
  · exact absurd (hfull n h ▸ hn) hclosed

theorem delivers {A B : Party} (a : Behaviour A) (b : Behaviour B) (full : Trace)
    (hfull : ∀ n, 34 ≤ n → b.tr n = full) (hclosed : ¬ NoDisconnect full) : Delivers a b := by
  intro n _ _
  exact ⟨max n 34, Nat.le_max_left _ _, Or.inr (by rw [hfull _ (Nat.le_max_right _ _)]; exact hclosed)⟩

/-- The premise of the liveness theorems can hold: the two witness parties
meet `PartyLive` and run the whole session as a fair execution. -/
theorem fair_exec :
    PartyLive .client P Ssh.Witness.policy (clientParty P sign) ∧
    PartyLive .server P Ssh.Witness.policy (serverParty P sign) ∧ (exec P sign).Fair :=
  ⟨clientParty_live P sign _, serverParty_live P sign,
    ⟨acts _ _ (fun _ h => client_full P sign h) (run_closed P sign),
     acts _ _ (fun _ h => server_full P sign h) (srun_closed P sign),
     delivers _ _ _ (fun _ h => server_full P sign h) (srun_closed P sign),
     delivers _ _ _ (fun _ h => client_full P sign h) (run_closed P sign)⟩⟩

/-- In that execution the KEXINITs cross while the connection is open: the
conclusion of `kexinits_cross` holds by its first case, not by a close. -/
theorem kexinits_cross_open :
    (∃ ki, Ev.send (.kexinit ki) ∈ (exec P sign).client.tr 4 ∧
      ∃ sq h, Ev.recv sq (.kexinit ki) h ∈ (exec P sign).server.tr 4) ∧
    (∃ ki, Ev.send (.kexinit ki) ∈ (exec P sign).server.tr 4 ∧
      ∃ sq h, Ev.recv sq (.kexinit ki) h ∈ (exec P sign).client.tr 4) ∧
    NoDisconnect ((exec P sign).client.tr 4) ∧ NoDisconnect ((exec P sign).server.tr 4) := by
  have hc : (exec P sign).client.tr 4 =
      [.send (.kexinit (kiC P)), .recv 0 (.kexinit (kiS P)) .processed] := rfl
  have hs : (exec P sign).server.tr 4 =
      [.send (.kexinit (kiS P)), .recv 0 (.kexinit (kiC P)) .processed] := rfl
  rw [hc, hs]
  refine ⟨⟨kiC P, by simp, 0, .processed, by simp⟩, ⟨kiS P, by simp, 0, .processed, by simp⟩, ?_, ?_⟩ <;>
    intro e he <;> simp at he <;> rcases he with rfl | rfl <;> rfl

/-- In that execution the server processes the client's CHANNEL_OPEN for
channel 0 and the client receives its OPEN_CONFIRMATION while the connection
is open: the conclusion of `open_answered` holds by its first case. -/
theorem open_answered_open :
    ((exec P sign).server.tr 22)[10]? =
      some (Ev.recv 5 (.channelOpen 0 win maxPkt .session) .processed) ∧
    Ev.recv 5 (.channelOpenConfirmation 0 7 win maxPkt []) .processed ∈ (exec P sign).client.tr 24 ∧
    NoDisconnect ((exec P sign).client.tr 24) ∧ NoDisconnect ((exec P sign).server.tr 24) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change _ ∈ (run P sign).take 12
    simp [run]
  · intro e he
    change e ∈ (run P sign).take 12 at he
    simp [run] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro e he
    change e ∈ (srun P sign).take 12 at he
    simp [srun] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Witness

end Liveness
end Ssh
