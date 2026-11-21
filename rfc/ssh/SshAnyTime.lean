import SshConnection

/-! # RFC 4253 §11: parties that read its messages at any time

`AnyTimeOk` asks that wherever a party reads its next packet on an open
connection, it can read a DISCONNECT, IGNORE, UNIMPLEMENTED, DEBUG or
unrecognized message there instead (RFC 4253 §11: "Either party may send any
of the following messages at any time"). `withNoise side B` is party `B`
together with that: at each point where `B` reads, it may read such a message
instead, handle it as §11 says (it processes a DISCONNECT or an
UNIMPLEMENTED, and ignores an IGNORE, a DEBUG or an unrecognized message,
answering the last with UNIMPLEMENTED, §11.4), and then close the connection,
which a party may do at any point. The witness parties of `SshSatisfiable`
and `SshSatisfiableServer` and the do-nothing party of `SshDoNothing` are
built this way.

What is proved, for a party `B` whose traces are closed under prefixes:
`withNoise_wf` (well formed when `B` is), `withNoise_obliged` (every
obligation `B` meets), `withNoise_anyTime` (`AnyTimeOk`) and
`withNoise_inFlight` (`InFlightOk`, when `B` never sends a second KEXINIT). -/

namespace Ssh

/-! ## Positions of sends -/

theorem sentMsgs_append (a b : Trace) : sentMsgs (a ++ b) = sentMsgs a ++ sentMsgs b := by
  simp [sentMsgs, List.filterMap_append]

theorem indexedFrom_snoc {α : Type} (k : Nat) (l : List α) (x : α) :
    indexedFrom k (l ++ [x]) = indexedFrom k l ++ [(k + l.length, x)] := by
  induction l generalizing k with
  | nil => simp [indexedFrom]
  | cons y l ih => simp [indexedFrom, ih]; omega

theorem indexed_snoc {α : Type} (l : List α) (x : α) :
    indexed (l ++ [x]) = indexed l ++ [(l.length, x)] := by
  simp [indexed, indexedFrom_snoc]

theorem sendPositions_snoc (t : Trace) (e : Ev) (p : Msg → Bool) :
    sendPositions (t ++ [e]) p = sendPositions t p ++
      (match e with | .send m => if p m then [t.length] else [] | _ => []) := by
  unfold sendPositions
  rw [indexed_snoc, List.filterMap_append]
  congr 1
  cases e with
  | send m => by_cases h : p m = true <;> simp [h]
  | recv => simp
  | closed => simp

theorem sentMsgs_snoc (t : Trace) (e : Ev) :
    sentMsgs (t ++ [e]) = sentMsgs t ++ (match e with | .send m => [m] | _ => []) := by
  rw [sentMsgs_append]; cases e <;> rfl

theorem sendPositions_length (t : Trace) (p : Msg → Bool) :
    (sendPositions t p).length = ((sentMsgs t).filter p).length := by
  induction t using List.reverseRecOn with
  | nil => rfl
  | append_singleton t e ih =>
    rw [sendPositions_snoc, sentMsgs_snoc]
    cases e with
    | send m => by_cases h : p m = true <;> simp [h, ih, List.filter_append]
    | recv => simp [ih]
    | closed => simp [ih]

namespace AnyTime

/-! ## The party -/

/-- What the party does after reading the §11 message `m` where its trace is
`p`: it reads `m` with the next sequence number, handles it as RFC 4253 §11
says, and closes the connection. A DISCONNECT ends the connection by itself
(§11.1: "This message causes immediate termination of the connection"). An
unrecognized message is ignored and answered with UNIMPLEMENTED carrying its
packet sequence number (§11.4, `recvSeqNo`). An UNIMPLEMENTED is processed;
an IGNORE (§11.2) and a DEBUG (§11.3: "allowed to ignore it") are ignored. -/
def answer (side : Side) (p : Trace) (m : Msg) : List Ev :=
  match m with
  | .disconnect .. => [.recv (p.filter isRecvEv).length m .processed]
  | .unimplemented _ => [.recv (p.filter isRecvEv).length m .processed, .closed]
  | .unrecognized .. =>
    [.recv (p.filter isRecvEv).length m .ignored,
     .send (.unimplemented (UInt32.ofNat (recvSeqNo side (p ++ [.recv (p.filter isRecvEv).length m .ignored])
       p.length (p.filter isRecvEv).length))),
     .closed]
  | _ => [.recv (p.filter isRecvEv).length m .ignored, .closed]

/-- Party `B`, and at each point where `B` reads its next packet, a message
of RFC 4253 §11 read there instead, handled, and the connection closed
(`answer`). It waits for input where `B` does. -/
def withNoise (side : Side) (B : Party) : Party where
  traces t := B.traces t ∨ ∃ p s m' h m, B.traces (p ++ [.recv s m' h]) ∧
    ((1 ≤ msgNum m ∧ msgNum m ≤ 4) ∨ isUnrec m = true) ∧ m.SendValid ∧ t <+: p ++ answer side p m
  blocks := B.blocks

/-- The traces of a party are closed under prefixes. -/
def PrefixClosed (B : Party) : Prop := ∀ t u, B.traces (t ++ u) → B.traces t

/-! ## Facts about the answer -/

theorem closed_not_open {t : Trace} (h : Ev.closed ∈ t) : ¬ NoDisconnect t := fun ho => ho _ h

theorem answer_shape (side : Side) (p : Trace) (m : Msg) :
    ∃ h0 rest, answer side p m = .recv (p.filter isRecvEv).length m h0 :: rest ∧
      (∀ e ∈ rest, isRecvEv e = false) ∧ ¬ NoDisconnect (answer side p m) ∧
      (sentMsgs (answer side p m)).filter isKexinitMsg = [] ∧ (answer side p m).length ≤ 3 := by
  cases m
  case disconnect r d l =>
    refine ⟨.processed, [], rfl, by simp, fun ho => ?_, rfl, by simp [answer]⟩
    have := ho _ (List.mem_singleton_self _)
    simp [isDisconnectMsg] at this
  case unimplemented q =>
    exact ⟨.processed, [.closed], rfl, by simp [isRecvEv],
      closed_not_open (by simp [answer]), rfl, by simp [answer]⟩
  case unrecognized n b =>
    exact ⟨.ignored, _, rfl, by simp [isRecvEv], closed_not_open (by simp [answer]),
      by simp [answer, sentMsgs, isKexinitMsg], by simp [answer]⟩
  all_goals
    exact ⟨.ignored, [.closed], rfl, by simp [isRecvEv], closed_not_open (by simp [answer]), rfl,
      by simp [answer]⟩

/-! ## Prefixes -/

theorem prefix_split {t p q : Trace} (h : t <+: p ++ q) :
    t <+: p ∨ ∃ j, 0 < j ∧ t = p ++ q.take j := by
  have ht := List.prefix_iff_eq_take.mp h
  generalize t.length = n at ht
  subst ht
  rcases Nat.lt_or_ge p.length n with hl | hl
  · right
    refine ⟨n - p.length, by omega, ?_⟩
    rw [List.take_append, List.take_of_length_le (by omega)]
  · left
    rw [List.take_append, show n - p.length = 0 by omega, List.take_zero, List.append_nil]
    exact List.take_prefix _ _

theorem PrefixClosed.of_prefix {B : Party} (hpc : PrefixClosed B) {t t' : Trace} (hp : t <+: t')
    (h : B.traces t') : B.traces t := by
  obtain ⟨u, rfl⟩ := hp
  exact hpc t u h

/-- A noise trace no longer than the point where the noise was read is a
trace of `B`. -/
theorem base_of_short {B : Party} (hpc : PrefixClosed B) {t p : Trace} {s : Nat} {m' : Msg}
    {h : Handling} (hp : B.traces (p ++ [.recv s m' h])) (ht : t <+: p) : B.traces t :=
  hpc.of_prefix ht (hpc p _ hp)

theorem noDisconnect_append_right {a b : Trace} (h : NoDisconnect (a ++ b)) : NoDisconnect b :=
  fun e he => h e (List.mem_append_right _ he)

/-! ## Well formed -/

theorem withNoise_wf {side : Side} {B : Party} (hpc : PrefixClosed B) (hB : B.Wf) :
    (withNoise side B).Wf := by
  constructor
  · intro t hb
    obtain ⟨ht, s, m, h, hr⟩ := hB.1 t hb
    exact ⟨Or.inl ht, s, m, h, Or.inl hr⟩
  · have base : ∀ t, B.traces t → NoDisconnect t →
        (withNoise side B).blocks t ∨ (∃ m, (withNoise side B).traces (t ++ [.send m])) ∨
          (withNoise side B).traces (t ++ [.closed]) := by
      intro t ht hopen
      rcases hB.2 t ht hopen with hb | ⟨m, hm⟩ | hc
      · exact Or.inl hb
      · exact Or.inr (Or.inl ⟨m, Or.inl hm⟩)
      · exact Or.inr (Or.inr (Or.inl hc))
    intro t ht hopen
    rcases ht with ht | ⟨p, s, m', h, m, hp, hm, hv, hpre⟩
    · exact base t ht hopen
    rcases prefix_split hpre with hle | ⟨j, hj, rfl⟩
    · exact base t (base_of_short hpc hp hle) hopen
    obtain ⟨h0, rest, ha, hrest, hnot, -, -⟩ := answer_shape side p m
    rcases Nat.lt_or_ge j (answer side p m).length with hj2 | hj2
    · -- the next event of the answer is a send or the close
      have hnext : p ++ (answer side p m).take j ++ [(answer side p m)[j]] =
          p ++ (answer side p m).take (j + 1) := by
        rw [List.append_assoc, List.take_concat_get']
      have hin : (withNoise side B).traces (p ++ (answer side p m).take (j + 1)) :=
        Or.inr ⟨p, s, m', h, m, hp, hm, hv, (List.prefix_append_right_inj p).mpr (List.take_prefix _ _)⟩
      have hmem : (answer side p m)[j] ∈ rest := by
        have hj' : j - 1 < rest.length := by
          have := congrArg List.length ha; simp at this; omega
        have : (answer side p m)[j] = rest[j - 1] := by
          simp only [ha]
          obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
          rfl
        rw [this]; exact List.getElem_mem _
      have hnr := hrest _ hmem
      revert hnext hnr
      generalize (answer side p m)[j] = e
      intro hnext hnr
      cases e with
      | send m'' => exact Or.inr (Or.inl ⟨m'', by rw [hnext]; exact hin⟩)
      | closed => exact Or.inr (Or.inr (by rw [hnext]; exact hin))
      | recv => simp [isRecvEv] at hnr
    · rw [List.take_of_length_le hj2] at hopen
      exact absurd (noDisconnect_append_right hopen) hnot

/-! ## Obligations -/

theorem runPrefix_prefix (r : Nat → Ev) {n m : Nat} (h : n ≤ m) : runPrefix r n <+: runPrefix r m := by
  rw [List.prefix_iff_eq_take]
  simp only [runPrefix, List.length_map, List.length_range, ← List.map_take, List.take_range]
  rw [Nat.min_eq_left h]

theorem withNoise_run {side : Side} {B : Party} (hpc : PrefixClosed B) (r : Nat → Ev)
    (hr : Run (withNoise side B) r) : Run B r := by
  intro n
  have hpn := runPrefix_prefix r (show n ≤ n + 3 by omega)
  rcases hr (n + 3) with h | ⟨p, s, m', hh, m, hp, -, -, hpre⟩
  · exact hpc.of_prefix hpn h
  · obtain ⟨-, -, -, -, -, hlen⟩ := answer_shape side p m
    have hl := hpre.length_le
    simp only [runPrefix, List.length_map, List.length_range, List.length_append] at hl
    rcases prefix_split (hpn.trans hpre) with hle | ⟨j, hj, he⟩
    · exact base_of_short hpc hp hle
    · have := congrArg List.length he
      simp only [runPrefix, List.length_map, List.length_range, List.length_append, List.length_take] at this
      omega

/-- Every obligation `B` meets, `withNoise side B` meets: it waits only where
`B` waits, and its infinite runs are runs of `B`. -/
theorem withNoise_obliged {side : Side} {B : Party} (hpc : PrefixClosed B) (o : Obligation)
    (hO : Obliged B o) : Obliged (withNoise side B) o :=
  ⟨fun t hi i ho => hO.1 t hi i ho, fun r hr => hO.2 r (withNoise_run hpc r hr)⟩

/-! ## RFC 4253 §11 at any time -/

/-- A point where the noise party reads is a point where `B` reads. -/
theorem reads_base {side : Side} {B : Party} (hpc : PrefixClosed B) {t : Trace} {s : Nat} {m' : Msg}
    {h : Handling} (hr : (withNoise side B).traces (t ++ [.recv s m' h])) :
    ∃ s m' h, B.traces (t ++ [.recv s m' h]) := by
  rcases hr with hr | ⟨p, s0, m0, h0, mm, hp, -, -, hpre⟩
  · exact ⟨_, _, _, hr⟩
  rcases prefix_split hpre with hle | ⟨j, hj, he⟩
  · exact ⟨s, m', h, base_of_short hpc hp hle⟩
  obtain ⟨h1, rest, ha, hrest, -, -, -⟩ := answer_shape side p mm
  rw [ha] at he
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [List.take_succ_cons] at he
  by_cases hk : rest.take k = []
  · -- the read is the noise message itself: t is p
    rw [hk] at he
    obtain ⟨rfl, -⟩ := List.append_inj' he rfl
    exact ⟨s0, m0, h0, hp⟩
  · -- otherwise the read is a later event of the answer, never a read
    exfalso
    have hpos : 0 < (rest.take k).length := List.length_pos_iff.mpr hk
    have hl : t.length = p.length + (rest.take k).length := by
      have := congrArg List.length he
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      omega
    have hget : (t ++ [Ev.recv s m' h])[t.length]? = (p ++ Ev.recv (p.filter isRecvEv).length mm h1 :: rest.take k)[t.length]? := by
      rw [he]
    have e1 : t.length - p.length = ((rest.take k).length - 1) + 1 := by omega
    rw [List.getElem?_concat_length, List.getElem?_append_right (by omega), e1,
      List.getElem?_cons_succ] at hget
    have hm := List.mem_of_getElem? hget.symm
    have := hrest _ (List.mem_of_mem_take hm)
    simp [isRecvEv] at this

theorem withNoise_anyTime {side : Side} {B : Party} (hpc : PrefixClosed B) : AnyTimeOk (withNoise side B) := by
  intro t m _ _ ⟨s, m', h, hr⟩ hm hv
  obtain ⟨s1, m1, h1, hB1⟩ := reads_base hpc hr
  obtain ⟨h0, rest, ha, -⟩ := answer_shape side t m
  refine ⟨h0, Or.inr ⟨t, s1, m1, h1, m, hB1, hm, hv, ?_⟩⟩
  rw [ha]
  exact ⟨rest, by simp⟩

/-! ## RFC 4253 §7.1 in flight -/

/-- `InFlightOk` asks for something only in a key re-exchange, after this
party's second KEXINIT; a party `B` that never sends two KEXINITs never gets
there, and the noise adds no KEXINIT. -/
theorem withNoise_inFlight {side : Side} {B : Party} (hpc : PrefixClosed B)
    (h1 : ∀ t, B.traces t → (sendPositions t isKexinitMsg).length ≤ 1) :
    InFlightOk side (withNoise side B) := by
  intro t m ht _ _ h2
  exfalso
  have : (sendPositions t isKexinitMsg).length ≤ 1 := by
    rcases ht with ht | ⟨p, s, m', hh, mm, hp, -, -, hpre⟩
    · exact h1 t ht
    · obtain ⟨-, -, -, -, -, hk, -⟩ := answer_shape side p mm
      have hp1 := h1 p (hpc p _ hp)
      rw [sendPositions_length] at hp1 ⊢
      obtain ⟨u, hu⟩ := hpre
      have hs : ((sentMsgs t).filter isKexinitMsg).length ≤
          ((sentMsgs (p ++ answer side p mm)).filter isKexinitMsg).length := by
        rw [← hu, sentMsgs_append, List.filter_append, List.length_append]; omega
      rw [sentMsgs_append, List.filter_append, hk, List.append_nil] at hs
      omega
  omega

end AnyTime
end Ssh
