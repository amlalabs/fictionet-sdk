import TcpEngineSpec.Guarded
import TcpEngineSpec.Invariant
import TcpEngineSpec.Window

/-!
# Short segments, sent from at least `2^32`

The integrator's item 4 of 02:47 (for T2's `FinalizeFacts`): every segment
among the effects of the guarded core, the released deferred segments
included, carries at most 65535 octets of text, and one that is not a reset
and occupies sequence space leaves SND.NXT at least `2^32`, where the
engine's 64-bit sending positions are (`Event.IssInCycle`).

Three facts carried between events make it so (`Tcb.SendOut`), each kept by
every step (`step_sendOut`) and true at the start (`initial_sendOut`):

- `Tcb.MssWord`: the send MSS and the peer's MSS fit the 16-bit MSS option
  (RFC 9293 section 3.7.1: SendMSS is the option received, or the default;
  Eff.snd.MSS is at most SendMSS);
- `Tcb.TextShort`: every retransmission queue entry and every deferred
  segment carries at most 65535 octets (each was cut to Eff.snd.MSS,
  section 3.7.1, MUST-16, or is a one-octet probe);
- `Tcb.SendHigh`: while the connection holds sequence space, or anything
  is outstanding or deferred, SND.NXT is at least `2^32` (the ISS is in the
  engine's cycle and SND.NXT never moves back but at a new SYN).
-/

namespace TcpSpec

set_option autoImplicit false
set_option pp.structureInstances false

/-- RFC 9293 section 3.7.1: the send MSS and the peer's MSS fit the
16-bit MSS option. -/
def Tcb.MssWord (t : Tcb) : Prop :=
  t.congestion.mss ≤ 65535 ∧ ∀ m, t.peerMss = some m → m ≤ 65535

/-- Every queue entry and every deferred segment carries at most 65535
octets of text. -/
def Tcb.TextShort (t : Tcb) : Prop :=
  (∀ s ∈ t.outstanding, s.data.length ≤ 65535) ∧
    ∀ p ∈ t.deferredSegments, p.data.length ≤ 65535

/-- While the connection holds sequence space, or has anything outstanding
or deferred, SND.NXT is at least `2^32`. -/
def Tcb.SendHigh (t : Tcb) : Prop :=
  (holdsSequence t.state = true ∨ t.outstanding ≠ [] ∨ t.deferredSegments ≠ []) →
    2 ^ 32 ≤ t.sndNext

/-- The three facts together. -/
def Tcb.SendOut (t : Tcb) : Prop := t.MssWord ∧ t.TextShort ∧ t.SendHigh

namespace SendShort

/-- SND.NXT is at least `2^32`. -/
abbrev High (t : Tcb) : Prop := 2 ^ 32 ≤ t.sndNext

/-- Every segment among `fx` is short, and `B` holds if one that is not a
reset occupies sequence space. -/
def Sends (B : Prop) (fx : List Effect) : Prop :=
  ∀ p, Effect.segment p ∈ fx → p.data.length ≤ 65535 ∧
    (p.rst = false → 0 < segmentLength p → B)

/-- Every segment among `fx` carries no text, SYN or FIN. -/
def Quiet (fx : List Effect) : Prop :=
  ∀ p, Effect.segment p ∈ fx → p.data = [] ∧ p.syn = false ∧ p.fin = false

/-- A sub-function's result keeps the facts, keeps SND.NXT at least `2^32`
once it is, and its segments are short and sent from there. -/
def Good (t : Tcb) (r : Tcb × List Effect) : Prop :=
  r.1.SendOut ∧ (High t → High r.1) ∧ Sends (High r.1) r.2

theorem Sends.nil (B : Prop) : Sends B [] := fun _ h => absurd h List.not_mem_nil

theorem Sends.append {B : Prop} {a b : List Effect} (ha : Sends B a) (hb : Sends B b) :
    Sends B (a ++ b) := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact ha p h
  · exact hb p h

theorem Sends.mono {B B' : Prop} {fx : List Effect} (h : Sends B fx) (f : B → B') :
    Sends B' fx := fun p hp => ⟨(h p hp).1, fun r l => f ((h p hp).2 r l)⟩

theorem Sends.sub {B : Prop} {fx gx : List Effect} (h : Sends B fx)
    (sub : ∀ p, Effect.segment p ∈ gx → Effect.segment p ∈ fx) : Sends B gx :=
  fun p hp => h p (sub p hp)

theorem Sends.single {B : Prop} {q : Segment} (len : q.data.length ≤ 65535)
    (b : q.rst = false → 0 < segmentLength q → B) : Sends B [.segment q] := by
  intro p hp
  rw [List.mem_singleton, Effect.segment.injEq] at hp
  subst hp
  exact ⟨len, b⟩

theorem Quiet.sends {fx : List Effect} (h : Quiet fx) (B : Prop) : Sends B fx := by
  intro p hp
  obtain ⟨d, s, f⟩ := h p hp
  refine ⟨by rw [d]; decide, fun _ l => ?_⟩
  simp [segmentLength, d, s, f] at l

theorem Quiet.nil : Quiet [] := fun _ h => absurd h List.not_mem_nil

theorem Quiet.append {a b : List Effect} (ha : Quiet a) (hb : Quiet b) : Quiet (a ++ b) := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact ha p h
  · exact hb p h

/-- A list with no segment. -/
theorem Quiet.none {fx : List Effect} (h : ∀ p, Effect.segment p ∉ fx) : Quiet fx :=
  fun p hp => absurd hp (h p)

theorem quiet_message (seq : Seq) (ack : Option Seq) (rst : Bool) (urgent : Option Nat)
    (window : Nat) (options : List TcpOption) :
    Quiet [.segment (message (seq := seq) (ack := ack) (rst := rst) (urgent := urgent)
      (window := window) (options := options))] := by
  intro p hp
  rw [List.mem_singleton, Effect.segment.injEq] at hp
  subst hp
  exact ⟨rfl, rfl, rfl⟩

theorem quiet_acknowledgment (t : Tcb) : Quiet [acknowledgment t] := quiet_message _ _ _ _ _ _

theorem quiet_resetReply (p : Segment) : Quiet (resetReply p) := by
  unfold resetReply
  split
  · exact Quiet.nil
  · split
    · exact quiet_message _ _ _ _ _ _
    · exact quiet_message _ _ _ _ _ _

theorem quiet_flatMap_resetReply (l : List Segment) : Quiet (l.flatMap resetReply) := by
  intro p hp
  obtain ⟨q, -, h⟩ := List.mem_flatMap.mp hp
  exact quiet_resetReply q p h

theorem Good.refl {t : Tcb} (h : t.SendOut) : Good t (t, []) := ⟨h, id, Sends.nil _⟩

theorem Good.comp {t : Tcb} {u v : Tcb} {fx gx : List Effect} (a : Good t (u, fx))
    (b : Good u (v, gx)) : Good t (v, fx ++ gx) :=
  ⟨b.1, fun h => b.2.1 (a.2.1 h), (a.2.2.mono b.2.1).append b.2.2⟩

theorem Good.out {t : Tcb} {r : Tcb × List Effect} (g : Good t r) : r.1.SendOut := g.1

theorem Good.congr {t : Tcb} {r r' : Tcb × List Effect} (g : Good t r) (e : r = r') :
    Good t r' := e ▸ g

theorem Good.effects {t : Tcb} {u : Tcb} {fx gx : List Effect} (g : Good t (u, fx))
    (q : Quiet gx) : Good t (u, fx ++ gx) :=
  ⟨g.1, g.2.1, g.2.2.append (q.sends _)⟩

theorem Good.pre {t : Tcb} {u : Tcb} {fx gx : List Effect} (g : Good t (u, fx))
    (q : Quiet gx) : Good t (u, gx ++ fx) :=
  ⟨g.1, g.2.1, (q.sends _).append g.2.2⟩

/-- A result that keeps SND.NXT, holds sequence space or a queue only if
`t` did, and keeps the MSS words and the queues short, with quiet effects. -/
theorem Good.of_parts {t u : Tcb} {fx : List Effect} (h : t.SendOut)
    (next : u.sndNext = t.sndNext)
    (lift : (holdsSequence u.state = true ∨ u.outstanding ≠ [] ∨ u.deferredSegments ≠ []) →
      (holdsSequence t.state = true ∨ t.outstanding ≠ [] ∨ t.deferredSegments ≠ []))
    (mss : u.MssWord) (short : u.TextShort) (q : Quiet fx) : Good t (u, fx) := by
  refine ⟨⟨mss, short, fun hu => ?_⟩, fun ht => ?_, q.sends _⟩
  · show 2 ^ 32 ≤ u.sndNext
    rw [next]
    exact h.2.2 (lift hu)
  · show 2 ^ 32 ≤ u.sndNext
    rw [next]
    exact ht

/-- The fields the three facts read. -/
structure Same (t u : Tcb) : Prop where
  next : u.sndNext = t.sndNext
  sent : u.outstanding = t.outstanding ∨ u.outstanding = []
  deferred : u.deferredSegments = t.deferredSegments ∨ u.deferredSegments = []
  mss : u.congestion.mss = t.congestion.mss
  peer : u.peerMss = t.peerMss
  holds : holdsSequence u.state = true → holdsSequence t.state = true

theorem Same.good {t u : Tcb} {fx : List Effect} (h : t.SendOut) (s : Same t u)
    (q : Quiet fx) : Good t (u, fx) := by
  refine Good.of_parts h s.next ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩ q
  · rintro (a | a | a)
    · exact Or.inl (s.holds a)
    · rcases s.sent with e | e
      · exact Or.inr (Or.inl (e ▸ a))
      · exact absurd e a
    · rcases s.deferred with e | e
      · exact Or.inr (Or.inr (e ▸ a))
      · exact absurd e a
  · rw [s.mss]; exact h.1.1
  · rw [s.peer]; exact h.1.2
  · rcases s.sent with e | e
    · rw [e]; exact h.2.1.1
    · rw [e]; intro _ m; exact absurd m List.not_mem_nil
  · rcases s.deferred with e | e
    · rw [e]; exact h.2.1.2
    · rw [e]; intro _ m; exact absurd m List.not_mem_nil

/-- A field write that touches none of the fields. -/
theorem Same.rfl' {t u : Tcb} (next : u.sndNext = t.sndNext) (sent : u.outstanding = t.outstanding)
    (deferred : u.deferredSegments = t.deferredSegments) (mss : u.congestion.mss = t.congestion.mss)
    (peer : u.peerMss = t.peerMss) (state : u.state = t.state) : Same t u :=
  ⟨next, Or.inl sent, Or.inl deferred, mss, peer, fun h => state ▸ h⟩

theorem Same.refl (t : Tcb) : Same t t := Same.rfl' rfl rfl rfl rfl rfl rfl

theorem Same.trans {t u v : Tcb} (a : Same t u) (b : Same u v) : Same t v := by
  refine ⟨b.next.trans a.next, ?_, ?_, b.mss.trans a.mss, b.peer.trans a.peer,
    fun h => a.holds (b.holds h)⟩
  · rcases b.sent with e | e
    · rw [e]; exact a.sent
    · exact Or.inr e
  · rcases b.deferred with e | e
    · rw [e]; exact a.deferred
    · exact Or.inr e

/-- A field write into a state that holds no sequence space. -/
theorem Same.opened {t u : Tcb} (next : u.sndNext = t.sndNext) (sent : u.outstanding = t.outstanding)
    (deferred : u.deferredSegments = t.deferredSegments) (mss : u.congestion.mss = t.congestion.mss)
    (peer : u.peerMss = t.peerMss) (hs : holdsSequence u.state = false) : Same t u :=
  ⟨next, Or.inl sent, Or.inl deferred, mss, peer, fun h => by rw [hs] at h; cases h⟩

/-- A field write from a state that holds sequence space. -/
theorem Same.held {t u : Tcb} (next : u.sndNext = t.sndNext) (sent : u.outstanding = t.outstanding)
    (deferred : u.deferredSegments = t.deferredSegments) (mss : u.congestion.mss = t.congestion.mss)
    (peer : u.peerMss = t.peerMss) (hs : holdsSequence t.state = true) : Same t u :=
  ⟨next, Or.inl sent, Or.inl deferred, mss, peer, fun _ => hs⟩

/-! ## The MSS -/

theorem effectiveMss_le (peer : Option Nat) (ipv6 : Bool) (mtu a b : Nat) :
    effectiveMss peer ipv6 mtu a b ≤ peer.getD (if ipv6 then 1220 else 536) := by
  unfold effectiveMss
  have := Nat.min_le_left (peer.getD (if ipv6 then 1220 else 536))
    (mtu - (if ipv6 then 60 else 40))
  omega

theorem findSome_mss_le (l : List TcpOption) (m : Nat)
    (h : l.findSome? (fun
      | .mss n => some n.toNat
      | _ => none) = some m) : m ≤ 65535 := by
  induction l with
  | nil => simp at h
  | cons o rest ih =>
    rw [List.findSome?_cons] at h
    cases o with
    | mss n =>
      simp only [Option.some.injEq] at h
      have := n.toNat_lt
      omega
    | _ => exact ih h

theorem Segment.mss_le (p : Segment) (m : Nat) (h : p.mss = some m) : m ≤ 65535 := by
  unfold Segment.mss at h
  split at h
  · exact findSome_mss_le _ m h
  · cases h

theorem mss_of_peer (peer : Option Nat) (ipv6 : Bool) (mtu a b : Nat)
    (h : ∀ m, peer = some m → m ≤ 65535) : effectiveMss peer ipv6 mtu a b ≤ 65535 := by
  have e := effectiveMss_le peer ipv6 mtu a b
  cases hp : peer with
  | none =>
    rw [hp] at e
    simp only [Option.getD_none] at e
    split at e <;> omega
  | some m =>
    rw [hp] at e
    simp only [Option.getD_some] at e
    have := h m hp
    omega

theorem newAck_mss (c : Congestion) (choice : Choice) (b : Bool) (bytes : Nat) :
    (newAck c choice b bytes).mss = c.mss := by
  unfold newAck
  repeat' (first | rfl | split)

theorem duplicateAck_mss (c : Congestion) (choice : Choice) (flight : Nat) (a : Bool) :
    (duplicateAck c choice flight a).mss = c.mss := by
  unfold duplicateAck
  dsimp only
  repeat' (first | rfl | split)

theorem congestionTimeout_mss (c : Congestion) (choice : Choice) (flight : Nat) :
    (congestionTimeout c choice flight).mss = c.mss := rfl

theorem idleRestart_mss (c : Congestion) (choice : Choice) (idle rto : Tick) :
    (idleRestart c choice idle rto).mss = c.mss := by
  unfold idleRestart
  split <;> rfl

theorem payloadLimit_le (t : Tcb) : payloadLimit t ≤ t.congestion.mss := by
  unfold payloadLimit
  exact Nat.sub_le _ _

/-! ## The leaves -/

theorem flush_same (t : Tcb) (state : State) (hs : holdsSequence state = false) :
    Same t (flush t state) :=
  ⟨rfl, Or.inr rfl, Or.inr rfl, rfl, rfl, fun h => by simp [flush, hs] at h⟩

theorem returnToListen_same (t : Tcb) : Same t (returnToListen t) :=
  ⟨rfl, Or.inr rfl, Or.inr rfl, rfl, rfl, fun h => by simp [returnToListen, holdsSequence] at h⟩

theorem enterTimeWait_same (t : Tcb) (hs : holdsSequence t.state = true) :
    Same t (enterTimeWait t) :=
  ⟨rfl, Or.inl rfl, Or.inl rfl, rfl, rfl, fun _ => hs⟩

theorem updateRecent_same (t : Tcb) (p : Segment) : Same t (updateRecent t p) := by
  unfold updateRecent
  repeat' (first | exact Same.refl t | exact Same.rfl' rfl rfl rfl rfl rfl rfl | split)

theorem finishHandshake_same (t : Tcb) (c : Choice) : Same t (finishHandshake t c) := by
  unfold finishHandshake
  split
  · exact Same.rfl' rfl rfl rfl rfl rfl rfl
  · exact Same.refl t

theorem receiveText_same (t : Tcb) (p : Segment) : Same t (receiveText t p).1 := by
  unfold receiveText
  repeat' (first | exact Same.refl t | exact Same.rfl' rfl rfl rfl rfl rfl rfl | split)

theorem settleFin_same {t u : Tcb} (s : Same t u) : Same t (settleFin u) := by
  unfold settleFin
  split
  · rename_i hw
    exact s.trans (enterTimeWait_same u (by rw [hw]; rfl))
  · exact s

theorem takeFin_same (t : Tcb) : Same t (takeFin t) := by
  unfold takeFin
  apply settleFin_same
  refine ⟨rfl, Or.inl rfl, Or.inl rfl, rfl, rfl, fun h => ?_⟩
  revert h
  cases t.state <;> simp [holdsSequence]

theorem receiveFin_same (t : Tcb) (p : Segment) : Same t (receiveFin t p).1 := by
  unfold receiveFin
  dsimp only
  repeat' (first
    | exact Same.refl t
    | exact takeFin_same t
    | exact (takeFin_same t).trans (by exact Same.rfl' rfl rfl rfl rfl rfl rfl)
    | exact Same.rfl' rfl rfl rfl rfl rfl rfl
    | exact enterTimeWait_same t (by simp_all [holdsSequence])
    | split)

theorem quiet_receiveFin (t : Tcb) (p : Segment) : Quiet (receiveFin t p).2.1 := by
  unfold receiveFin
  dsimp only
  apply Quiet.none
  intro q
  repeat' (first | simp | split)

theorem receiveUrgent_same (t : Tcb) (p : Segment) : Same t (receiveUrgent t p).1 := by
  obtain ⟨up, hu⟩ := receiveUrgent_shape t p
  rw [hu]
  exact Same.rfl' rfl rfl rfl rfl rfl rfl

theorem quiet_receiveUrgent (t : Tcb) (p : Segment) : Quiet (receiveUrgent t p).2 := by
  unfold receiveUrgent
  apply Quiet.none
  intro q
  repeat' (first | simp | split)

theorem receiveData_same (t : Tcb) (p : Segment) : Same t (receiveData t p).1 := by
  unfold receiveData
  dsimp only
  refine Same.trans ?_ (receiveFin_same _ p)
  refine Same.trans ?_ (receiveText_same _ p)
  repeat' (first
    | exact receiveUrgent_same t p
    | exact (receiveUrgent_same t p).trans (by exact Same.rfl' rfl rfl rfl rfl rfl rfl)
    | split)

theorem quiet_receiveData (t : Tcb) (p : Segment) : Quiet (receiveData t p).2.1 := by
  unfold receiveData
  dsimp only
  exact (quiet_receiveUrgent t p).append (quiet_receiveFin _ p)

theorem acknowledge_same (t : Tcb) (c : Choice) (need : AckNeed) :
    Same t (acknowledge t c need).1 := by
  unfold acknowledge
  repeat' (first | exact Same.refl t | exact Same.rfl' rfl rfl rfl rfl rfl rfl | split)

theorem quiet_acknowledge (t : Tcb) (c : Choice) (need : AckNeed) :
    Quiet (acknowledge t c need).2 := by
  unfold acknowledge
  repeat' (first | exact Quiet.nil | exact quiet_acknowledgment t | split)

theorem challenge_same (t : Tcb) : Same t (challenge t).1 := by
  unfold challenge
  dsimp only
  repeat' (first | exact Same.refl t | exact Same.rfl' rfl rfl rfl rfl rfl rfl | split)

theorem quiet_challenge (t : Tcb) : Quiet (challenge t).2 := by
  unfold challenge
  dsimp only
  repeat' (first | exact Quiet.nil | exact quiet_acknowledgment t | split)

theorem takeTimestampSample_same (t : Tcb) (p : Segment) (ack : Int) :
    Same t (takeTimestampSample t p ack) := by
  rw [(takeTimestampSample_shape t p ack).choose_spec.choose_spec]
  exact Same.rfl' rfl rfl rfl rfl rfl rfl

theorem updatePath_mss (t : Tcb) (mtu : Nat) (h : t.MssWord) : (updatePath t mtu).MssWord :=
  ⟨mss_of_peer _ _ _ _ _ h.2, h.2⟩

theorem negotiate_mss (t : Tcb) (c : Choice) (p : Segment) : (negotiate t c p).MssWord :=
  ⟨mss_of_peer _ _ _ _ _ (Segment.mss_le p), Segment.mss_le p⟩

/-- A TCB whose MSS words are set afresh but otherwise `Same`. -/
theorem Same.good_mss {t u : Tcb} {fx : List Effect} (h : t.SendOut)
    (next : u.sndNext = t.sndNext) (sent : u.outstanding = t.outstanding)
    (deferred : u.deferredSegments = t.deferredSegments)
    (holds : holdsSequence u.state = true → holdsSequence t.state = true)
    (mss : u.MssWord) (q : Quiet fx) : Good t (u, fx) := by
  refine Good.of_parts h next ?_ mss ?_ q
  · rintro (a | a | a)
    · exact Or.inl (holds a)
    · exact Or.inr (Or.inl (sent ▸ a))
    · exact Or.inr (Or.inr (deferred ▸ a))
  · rw [Tcb.TextShort, sent, deferred]; exact h.2.1

theorem updatePath_good (t : Tcb) (mtu : Nat) (h : t.SendOut) : Good t (updatePath t mtu, []) :=
  Same.good_mss h rfl rfl rfl id (updatePath_mss t mtu h.1) Quiet.nil

theorem negotiate_good (t : Tcb) (c : Choice) (p : Segment) (h : t.SendOut) :
    Good t (negotiate t c p, []) :=
  Same.good_mss h rfl rfl rfl id (negotiate_mss t c p) Quiet.nil

/-- `Sent.after` keeps an entry's text short. -/
theorem after_data (s : Sent) (ack : Int) : (s.after ack).data.length ≤ s.data.length := by
  unfold Sent.after
  simp only [List.length_drop]
  omega

theorem mem_short {k : Sent} {tail rest : List Sent} (hk : k.data.length ≤ 65535)
    (ht : ∀ y ∈ tail, y.data.length ≤ 65535) (hr : ∀ y ∈ rest, y.data.length ≤ 65535) :
    ∀ x ∈ k :: (tail ++ rest), x.data.length ≤ 65535 := by
  intro x hx
  rcases List.mem_cons.mp hx with e | e
  · rw [e]; exact hk
  · rcases List.mem_append.mp e with e | e
    · exact ht x e
    · exact hr x e

/-- RFC 9293 section 3.3.1: the retransmission, from the head entry. -/
theorem retransmitHead_good (t : Tcb) (h : t.SendOut) : Good t (retransmitHead t) := by
  unfold retransmitHead
  split
  · exact Good.refl h
  · rename_i s rest hs
    have high : (2 : Int) ^ 32 ≤ t.sndNext :=
      h.2.2 (Or.inr (Or.inl (by rw [hs]; exact List.cons_ne_nil _ _)))
    have hsd : s.data.length ≤ 65535 := h.2.1.1 s (by rw [hs]; exact List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x.data.length ≤ 65535 :=
      fun x m => h.2.1.1 x (by rw [hs]; exact List.mem_cons_of_mem _ m)
    have take : ∀ n, (s.data.take n).length ≤ 65535 := fun n => by
      simp only [List.length_take]; omega
    dsimp only
    repeat' (first
      | exact Good.refl h
      | (refine ⟨⟨h.1, ⟨mem_short ?_ ?_ hrest, h.2.1.2⟩, fun _ => high⟩, fun _ => high,
            Sends.single (take _) fun _ _ => high⟩
         · repeat' (first | exact hsd | exact take _ | split)
         · repeat' (first
             | (intro y hy; exact absurd hy List.not_mem_nil)
             | (intro y hy; rw [List.mem_singleton] at hy; rw [hy]; exact (after_data _ _).trans hsd)
             | split))
      | split)

theorem ackAdvance_good (t : Tcb) (c : Choice) (p : Segment) (ack : Int) (h : t.SendOut) :
    Good t (ackAdvance t c p ack, []) := by
  have mss : ∀ cg : Congestion, cg.mss = t.congestion.mss →
      cg.mss ≤ 65535 := fun cg e => e ▸ h.1.1
  unfold ackAdvance
  dsimp only
  split
  · rw [(takeTimestampSample_shape t p ack).choose_spec.choose_spec]
    refine Good.of_parts h rfl ?_ ⟨mss _ ?_, h.1.2⟩ ⟨?_, h.2.1.2⟩ Quiet.nil
    · rintro (a | a | a)
      · exact Or.inl a
      · refine Or.inr (Or.inl fun e => a ?_)
        show List.map _ (List.filter _ t.outstanding) = []
        rw [e]; rfl
      · exact Or.inr (Or.inr a)
    · exact newAck_mss _ _ _ _
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact (after_data _ _).trans (h.2.1.1 y (List.mem_filter.mp hy).1)
  · refine Same.good_mss h rfl rfl rfl id ⟨mss _ ?_, h.1.2⟩ Quiet.nil
    repeat' (first | exact duplicateAck_mss _ _ _ _ | rfl | split)

theorem ackWindow_same (t : Tcb) (p : Segment) (ack : Int) (u : Tcb) :
    Same u (ackWindow t p ack u) := by
  unfold ackWindow
  split
  · exact Same.rfl' rfl rfl rfl rfl rfl rfl
  · exact Same.refl u

theorem ackFin_same (t : Tcb) (ack : Int) (u : Tcb) (state : u.state = t.state) :
    Same u (ackFin t ack u) := by
  unfold ackFin
  split
  · split
    · rename_i hw
      refine ⟨rfl, Or.inl rfl, Or.inl rfl, rfl, rfl, fun _ => ?_⟩
      rw [state, hw]; rfl
    · rename_i hw
      exact enterTimeWait_same u (by rw [state, hw]; rfl)
    · exact flush_same u .closed rfl
    · exact Same.refl u
  · exact Same.refl u

theorem reactEcn_same (before after : Tcb) (p : Segment) : Same after (reactEcn before after p) := by
  unfold reactEcn
  repeat' (first | exact Same.refl after | exact Same.rfl' rfl rfl rfl rfl rfl rfl | split)

/-- RFC 9293 section 3.10.4: the FIN. -/
theorem sendFin_good (t : Tcb) (h : t.SendOut) : Good t (sendFin t) := by
  unfold sendFin
  split
  · rename_i ready
    have hs : holdsSequence t.state = true := by
      simp only [finReady, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
        beq_iff_eq] at ready
      rcases ready.1.2 with ((((a | a) | a) | a) | a) | a <;> rw [a] <;> rfl
    have high : High t := h.2.2 (Or.inl hs)
    have high' : 2 ^ 32 ≤ t.sndNext + 1 := by omega
    refine ⟨⟨h.1, ⟨?_, h.2.1.2⟩, fun _ => high'⟩, fun _ => high', Sends.single ?_ fun _ _ => high'⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h.2.1.1 x hx
      · rw [List.mem_singleton] at hx
        subst hx
        simp
    · show ([] : List UInt8).length ≤ 65535
      decide
  · exact Good.refl h


/-! ## Combinators for composites -/

theorem Good.then_fin {t u : Tcb} {e : Effect} (a : Good t (u, [e])) :
    Good t ((sendFin u).1, e :: (sendFin u).2) :=
  Good.comp a (sendFin_good u a.1)

theorem Good.seq {t u v : Tcb} {fx gx : List Effect} (a : Good t (u, fx))
    (b : u.SendOut → Good u (v, gx)) : Good t (v, fx ++ gx) :=
  Good.comp a (b a.1)

theorem Good.then {t u : Tcb} {r : Tcb × List Effect} (a : Good t (u, []))
    (b : u.SendOut → Good u r) : Good t r :=
  Good.comp a (b a.1)

theorem Good.last {t u v : Tcb} {fx : List Effect} (a : Good t (u, fx))
    (b : u.SendOut → Good u (v, [])) : Good t (v, fx) := by
  have := Good.comp a (b a.1)
  rwa [List.append_nil] at this


theorem Same.good' {t u : Tcb} {fx : List Effect} (h : t.SendOut) (s : Same t u)
    (sd : Sends (High u) fx) : Good t (u, fx) :=
  ⟨(s.good h Quiet.nil).1, (s.good h Quiet.nil).2.1, sd⟩

theorem Quiet.cons_seg {q : Segment} {l : List Effect} (hq : q.data = [] ∧ q.syn = false ∧ q.fin = false)
    (hl : Quiet l) : Quiet (.segment q :: l) := by
  intro p hp
  rcases List.mem_cons.mp hp with e | e
  · rw [Effect.segment.injEq] at e
    subst e
    exact hq
  · exact hl p e

theorem textShort_empty (u : Tcb) (a : u.outstanding = []) (b : u.deferredSegments = []) :
    u.TextShort := by
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · rw [a] at hs; exact absurd hs List.not_mem_nil
  · rw [b] at hs; exact absurd hs List.not_mem_nil

theorem sending_holds (t : Tcb) (h : sending t = true) : holdsSequence t.state = true := by
  revert h
  unfold sending
  cases t.state <;> simp [holdsSequence]

theorem finReady_holds (t : Tcb) (h : finReady t = true) : holdsSequence t.state = true := by
  revert h
  unfold finReady
  cases t.state <;> simp [holdsSequence]

theorem keepAliveEligible_holds (t : Tcb) (h : keepAliveEligible t = true) :
    holdsSequence t.state = true := by
  revert h
  unfold keepAliveEligible
  cases t.state <;> simp [holdsSequence]

theorem persisting_holds (t : Tcb) (h : persisting t = true) : holdsSequence t.state = true := by
  unfold persisting at h
  simp only [Bool.and_eq_true] at h
  exact sending_holds t h.1.1.1

macro "quiet_none" : tactic =>
  `(tactic| (apply Quiet.none; intro q; repeat' (first | simp | split)))

/-- RFC 9293 section 3.8.6.2.1: new text, cut to the send MSS. -/
theorem dispatch_good (t : Tcb) (c : Choice) (count : Nat) (h : t.SendOut) :
    Good t (dispatch t c count) := by
  unfold dispatch
  dsimp only
  split
  · rename_i go
    obtain ⟨sending, may⟩ := go
    have hs : holdsSequence t.state = true := by
      have := sending_holds _ sending
      exact this
    have high : (2 : Int) ^ 32 ≤ t.sndNext := h.2.2 (Or.inl hs)
    have hm : (idleRestart t.congestion c (t.now - t.lastSentAt) t.rtt.rto).mss ≤ 65535 := by
      rw [idleRestart_mss]; exact h.1.1
    have short : count ≤ 65535 := by
      have hp := may.2.2.1
      have hl := payloadLimit_le
        { t with congestion := idleRestart t.congestion c (t.now - t.lastSentAt) t.rtt.rto }
      have : count ≤ (idleRestart t.congestion c (t.now - t.lastSentAt) t.rtt.rto).mss :=
        hp.trans hl
      omega
    have take : (List.take count t.unsent).length ≤ 65535 := by
      simp only [List.length_take]; omega
    refine Good.then_fin ⟨⟨⟨hm, h.1.2⟩, ⟨?_, h.2.1.2⟩, fun _ => ?_⟩, fun _ => ?_,
      Sends.single take fun _ _ => ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h.2.1.1 x hx
      · rw [List.mem_singleton] at hx
        subst hx
        exact take
    all_goals show (2 : Int) ^ 32 ≤ t.sndNext + (count : Int); omega
  · exact sendFin_good t h

/-! ## Acknowledgments -/

theorem ackAdvance_state (t : Tcb) (c : Choice) (p : Segment) (ack : Int) :
    (ackAdvance t c p ack).state = t.state := by
  unfold ackAdvance
  dsimp only
  split
  · rw [(takeTimestampSample_shape t p ack).choose_spec.choose_spec]
  · rfl

theorem reactEcn_state (before after : Tcb) (p : Segment) :
    (reactEcn before after p).state = after.state := by
  unfold reactEcn
  repeat' (first | rfl | split)

theorem ackWindow_state (t : Tcb) (p : Segment) (ack : Int) (u : Tcb) :
    (ackWindow t p ack u).state = u.state := by
  unfold ackWindow
  split <;> rfl

theorem quiet_receiveAck_effects (ack : Int) (u : Tcb) :
    Quiet ([Effect.pathAck (wireSeq ack)] ++ (if u.state = .closed then [Effect.closed] else [])) := by
  quiet_none

/-- RFC 9293 section 3.10.7.4, fifth step. -/
theorem receiveAck_good (t : Tcb) (c : Choice) (p : Segment) (ack : Int) (h : t.SendOut) :
    Good t (receiveAck t c p ack) := by
  have g1 := ackAdvance_good t c p ack h
  have st : (ackWindow t p ack (reactEcn t (ackAdvance t c p ack) p)).state = t.state := by
    rw [ackWindow_state, reactEcn_state, ackAdvance_state]
  have gU : Good t (ackFin t ack (ackWindow t p ack (reactEcn t (ackAdvance t c p ack) p)), []) :=
    Good.comp g1 (((reactEcn_same t _ p).trans ((ackWindow_same t p ack _).trans
      (ackFin_same t ack _ st))).good g1.1 Quiet.nil)
  have gE := gU.effects (quiet_receiveAck_effects ack
    (ackFin t ack (ackWindow t p ack (reactEcn t (ackAdvance t c p ack) p))))
  have after : ∀ r : Tcb × List Effect, Good t r → ∀ n,
      Good t ((dispatch r.1 c n).1, r.2 ++ (dispatch r.1 c n).2) :=
    fun r g n => Good.comp g (dispatch_good r.1 c n g.1)
  unfold receiveAck
  dsimp only
  split
  · apply after
    split
    · exact Good.comp gE (retransmitHead_good _ gE.1)
    · exact gE
  · split
    · exact Good.comp gE (retransmitHead_good _ gE.1)
    · exact gE

theorem receiveReset_good (t : Tcb) (h : t.SendOut) :
    Good t ((receiveReset t).1, (receiveReset t).2) := by
  unfold receiveReset
  repeat' (first
    | exact (returnToListen_same t).good h Quiet.nil
    | exact (flush_same t .closed rfl).good h (by quiet_none)
    | split)

theorem ackStart_same (t : Tcb) (c : Choice) (ack : Int) : Same t (ackStart t c ack) := by
  have s0 : Same t (if t.state = .synReceived then
      { t with state := if t.closeQueued then .finWaitOne else .established } else t) := by
    split
    · rename_i hs
      exact ⟨rfl, Or.inl rfl, Or.inl rfl, rfl, rfl, fun _ => by rw [hs]; rfl⟩
    · exact Same.refl t
  unfold ackStart
  dsimp only
  split
  · exact s0.trans (finishHandshake_same _ c)
  · exact s0

theorem retainedData_good (t : Tcb) (ack : Int) (u : Tcb) (h : u.SendOut) :
    Good u ((retainedData t ack u).1, (retainedData t ack u).2.1) := by
  unfold retainedData
  split
  · split
    · exact Good.refl h
    · exact Same.good h (Same.trans (by exact Same.rfl' rfl rfl rfl rfl rfl rfl) (receiveData_same _ _))
        (quiet_receiveData _ _)
  · exact Good.refl h

/-- RFC 9293 section 3.10.7.4, fifth to eighth steps. -/
theorem completeAck_good (t : Tcb) (c : Choice) (p : Segment) (ack : Int) (h : t.SendOut) :
    Good t ((completeAck t c p ack).1, (completeAck t c p ack).2.1) := by
  have s0 : ∀ v : Tcb, Same t v → Same t (if t.state = .synReceived then
      { v with
        sndWindow := offeredWindow t p, maxWindow := max t.maxWindow (offeredWindow t p),
        sndWl1 := liftSeq t.rcvNext p.seq, sndWl2 := ack } else v) := by
    intro v s
    split
    · exact s.trans (by exact Same.rfl' rfl rfl rfl rfl rfl rfl)
    · exact s
  unfold completeAck
  dsimp only
  refine Good.seq ?_ fun hv => (acknowledge_same _ c _).good hv (quiet_acknowledge _ c _)
  refine Good.seq ?_ fun hr => (receiveData_same _ p).good hr (quiet_receiveData _ p)
  refine Good.seq ?_ fun hu => retainedData_good t ack _ hu
  refine Good.seq ?_ fun hS => receiveAck_good _ c p ack hS
  exact Same.good h (s0 _ (ackStart_same t c ack)) (by quiet_none)

theorem receiveAccepted_good (t : Tcb) (c : Choice) (p : Segment) (h : t.SendOut) :
    Good t ((receiveAccepted t c p).1, (receiveAccepted t c p).2.1) := by
  unfold receiveAccepted
  repeat' (first
    | exact Good.refl h
    | exact (Same.refl t).good h (quiet_acknowledgment t)
    | exact (Same.refl t).good h (quiet_resetReply p)
    | exact completeAck_good t c p _ h
    | split)

theorem updateRecent_state (t : Tcb) (p : Segment) : (updateRecent t p).state = t.state := by
  unfold updateRecent
  repeat' (first | rfl | split)

/-- RFC 9293 section 3.10.7.4 in a synchronized state. -/
theorem receiveSynchronized_good (t : Tcb) (c : Choice) (p : Segment) (ce : Bool)
    (h : t.SendOut) :
    Good t ((receiveSynchronized t c p ce).1, (receiveSynchronized t c p ce).2.1) := by
  unfold receiveSynchronized
  dsimp only [quiet]
  repeat' (first
    | exact Good.refl h
    | exact (Same.refl t).good h (quiet_acknowledgment t)
    | exact receiveReset_good t h
    | exact (challenge_same t).good h (quiet_challenge t)
    | exact (returnToListen_same t).good h Quiet.nil
    | exact ((updateRecent_same t p).trans (enterTimeWait_same _
        (by rename_i hw; rw [updateRecent_state, hw.1]; rfl))).good h (quiet_acknowledgment _)
    | exact Good.then ((updateRecent_same t p).good h Quiet.nil) fun hu =>
        receiveAccepted_good _ c _ hu
    | split)

theorem reject_good (t : Tcb) (h : t.SendOut) : Good t (reject t) :=
  (flush_same t .closed rfl).good h ((quiet_flatMap_resetReply _).append (by quiet_none))

theorem abort_good (t : Tcb) (h : t.SendOut) : Good t (abort t) := by
  unfold abort
  repeat' (first
    | exact (flush_same t .closed rfl).good h (Quiet.cons_seg ⟨rfl, rfl, rfl⟩ (by quiet_none))
    | exact reject_good t h
    | exact (Same.refl t).good h (by quiet_none)
    | exact (flush_same t .closed rfl).good h (by quiet_none)
    | split)

/-! ## Opening -/

/-- RFC 9293 sections 3.10.1 and 3.10.7.2: the SYN, from an ISS in the cycle. -/
theorem startSyn_good (t : Tcb) (iss : Int) (passive : Bool) (cycle : 2 ^ 32 ≤ iss)
    (h : t.SendOut) : Good t (startSyn t iss passive) := by
  have high : (2 : Int) ^ 32 ≤ iss + 1 := by omega
  refine ⟨⟨⟨h.1.1, ?_⟩, ⟨?_, h.2.1.2⟩, fun _ => high⟩, fun _ => high, ?_⟩
  · show ∀ m, (if passive then t.peerMss else none) = some m → m ≤ 65535
    intro m hm
    split at hm
    · exact h.1.2 m hm
    · cases hm
  · show ∀ s ∈ [({ start := iss, syn := true, firstSentAt := t.now, sentAt := t.now } : Sent)],
      s.data.length ≤ 65535
    intro s hs
    rw [List.mem_singleton] at hs
    subst hs
    simp
  · intro q hq
    refine ⟨?_, fun _ _ => high⟩
    simp only [startSyn, List.mem_cons, Effect.segment.injEq, reduceCtorEq, false_or,
      List.not_mem_nil, or_false] at hq
    subst hq
    simp [render, message]

theorem lift_empty (u : Tcb) (t : Tcb) (hs : holdsSequence u.state = false)
    (a : u.outstanding = []) (b : u.deferredSegments = []) :
    (holdsSequence u.state = true ∨ u.outstanding ≠ [] ∨ u.deferredSegments ≠ []) →
      (holdsSequence t.state = true ∨ t.outstanding ≠ [] ∨ t.deferredSegments ≠ []) := by
  rintro (x | x | x)
  · rw [hs] at x; cases x
  · exact absurd a x
  · exact absurd b x

/-- RFC 9293 section 3.10.7: an arriving segment, from an ISS in the cycle. -/
theorem receiveSegment_good (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool)
    (cycle : 2 ^ 32 ≤ iss) (h : t.SendOut) :
    Good t ((receiveSegment t c p iss ce).1, (receiveSegment t c p iss ce).2.1) := by
  unfold receiveSegment
  dsimp only [quiet]
  split
  · split
    · refine Good.then ?_ fun hu => startSyn_good _ iss true cycle hu
      exact Good.of_parts h rfl (lift_empty _ t rfl rfl rfl)
        (negotiate_mss _ c p) (textShort_empty _ rfl rfl) Quiet.nil
    · exact Good.refl h
  split
  · exact (Same.refl t).good h (quiet_resetReply p)
  · exact Good.refl h
  · split
    · exact Good.refl h
    · split
      · exact (Same.refl t).good h (quiet_resetReply p)
      · split
        · refine Good.then ?_ fun hu => startSyn_good _ iss true cycle hu
          exact Same.good_mss h rfl rfl rfl id (negotiate_mss t c p) Quiet.nil
        · exact Good.refl h
  · rename_i hst
    have hs : holdsSequence t.state = true := by rw [hst]; rfl
    split
    · exact (Same.refl t).good h (quiet_resetReply p)
    split
    · split
      · exact (flush_same t .closed rfl).good h (by quiet_none)
      · exact Good.refl h
    split
    · split
      · refine Good.then ?_ fun hu => retransmitHead_good _ hu
        exact Same.good_mss h rfl rfl rfl (fun _ => hs) (negotiate_mss t c p) Quiet.nil
      · split
        · refine Good.effects ?_ (quiet_acknowledgment _)
          refine Good.pre ?_ (by quiet_none)
          refine Good.then ?_ fun hv => (receiveData_same _ p).good hv (quiet_receiveData _ p)
          refine Good.then ?_ fun hx => (finishHandshake_same _ c).good hx Quiet.nil
          rw [(takeTimestampSample_shape _ p _).choose_spec.choose_spec]
          refine Good.of_parts h rfl (fun _ => Or.inl hs) (negotiate_mss t c p) ⟨?_, h.2.1.2⟩
            Quiet.nil
          intro x hx
          exact h.2.1.1 x (List.mem_filter.mp hx).1
        · exact Good.refl h
    · exact Good.refl h
  · exact receiveSynchronized_good t c p ce h

/-! ## Delivery, timers and probes -/

theorem deliver_good (t : Tcb) (h : t.SendOut) : Good t (deliver t) := by
  unfold deliver
  dsimp only
  split
  · split
    · exact Same.good h (by exact Same.rfl' rfl rfl rfl rfl rfl rfl) (by quiet_none)
    · exact Good.refl h
  · refine Same.good h (by exact Same.rfl' rfl rfl rfl rfl rfl rfl) (Quiet.append (by quiet_none) ?_)
    split
    · exact quiet_acknowledgment _
    · exact Quiet.nil

/-- RFC 9293 section 3.8.6.1: one octet past SND.NXT, at least `2^32`. -/
theorem zeroWindowProbe_good (t : Tcb) (h : t.SendOut) (high : High t) :
    Good t (zeroWindowProbe t) := by
  unfold zeroWindowProbe
  split
  · exact Same.good h (by exact Same.rfl' rfl rfl rfl rfl rfl rfl) (quiet_message _ _ _ _ _ _)
  · dsimp only
    have high' : (2 : Int) ^ 32 ≤ t.sndNext + ((t.unsent.take 1).length : Int) := by
      have : (2 : Int) ^ 32 ≤ t.sndNext := high
      omega
    have one : (t.unsent.take 1).length ≤ 65535 := by
      simp only [List.length_take]; omega
    refine ⟨⟨h.1, ⟨?_, h.2.1.2⟩, fun _ => high'⟩, fun _ => high', Sends.single one fun _ _ => high'⟩
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.2.1.1 x hx
    · rw [List.mem_singleton] at hx
      subst hx
      exact one

/-- RFC 9293 section 3.8.4: a keep-alive, in a state that holds sequence space. -/
theorem sendKeepAlive_good (t : Tcb) (c : Choice) (h : t.SendOut)
    (hs : holdsSequence t.state = true) : Good t (sendKeepAlive t c) := by
  unfold sendKeepAlive
  split
  · exact (flush_same t .closed rfl).good h (by quiet_none)
  · refine Same.good' h (by exact Same.rfl' rfl rfl rfl rfl rfl rfl) (Sends.single ?_ fun _ _ => h.2.2 (Or.inl hs))
    show c.keepAliveByte.toList.length ≤ 65535
    cases c.keepAliveByte <;> simp

theorem timeoutSent_good (u : Tcb) (h : u.SendOut) :
    Good u ({ u with outstanding := match u.outstanding with
      | [] => []
      | s :: rest => { s with timeoutSent := true } :: rest }, []) := by
  refine Good.of_parts h rfl ?_ h.1 ⟨?_, h.2.1.2⟩ Quiet.nil
  · rintro (a | a | a)
    · exact Or.inl a
    · refine Or.inr (Or.inl fun e => a ?_)
      show (match u.outstanding with
        | [] => []
        | s :: rest => { s with timeoutSent := true } :: rest) = []
      rw [e]
    · exact Or.inr (Or.inr a)
  · show ∀ x ∈ (match u.outstanding with
      | [] => []
      | s :: rest => { s with timeoutSent := true } :: rest), x.data.length ≤ 65535
    have := h.2.1.1
    revert this
    cases u.outstanding with
    | nil => intro _ x hx; exact absurd hx List.not_mem_nil
    | cons s rest =>
      intro hl x hx
      rcases List.mem_cons.mp hx with e | e
      · subst e; exact hl s (List.mem_cons_self ..)
      · exact hl x (List.mem_cons_of_mem _ e)

theorem retransmit_timeout_good {t v : Tcb} (g : Good t (v, [])) :
    Good t ({ (retransmitHead v).1 with outstanding := match (retransmitHead v).1.outstanding with
      | [] => []
      | s :: rest => { s with timeoutSent := true } :: rest }, (retransmitHead v).2) :=
  Good.last (Good.then g fun hv => retransmitHead_good v hv) fun hs => timeoutSent_good _ hs

theorem dispatch_override_good {t u : Tcb} {c : Choice} {n : Nat} (g : Good t (u, [])) :
    Good t ({ (dispatch u c n).1 with overrideAt := none }, (dispatch u c n).2) :=
  Good.last (Good.then g fun hu => dispatch_good u c n hu) fun hs =>
    Same.good hs (by exact Same.rfl' rfl rfl rfl rfl rfl rfl) Quiet.nil

/-- RFC 9293 sections 3.8.3 and 3.10.8 and RFC 6298 section 5: the timers. -/
theorem poll_good (t : Tcb) (c : Choice) (h : t.SendOut) : Good t (poll t c) := by
  unfold poll
  by_cases h0 : t.state = .pending ∧ due t.now t.pendingUntil = true
  · simp only [h0, and_self, ↓reduceIte]
    exact (flush_same t .closed rfl).good h (by quiet_none)
  simp only [h0, ↓reduceIte]
  by_cases h1 : due t.now t.applicationDeadline = true
  · simp only [h1, ↓reduceIte]
    exact (flush_same t .closed rfl).good h (by quiet_none)
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : failureReady t = true ∧ due t.now t.userDeadline = true
  · simp only [h2, and_self, ↓reduceIte]
    exact (flush_same t .closed rfl).good h (by quiet_none)
  simp only [h2, ↓reduceIte]
  by_cases h3 : t.state = .timeWait ∧ due t.now t.timeWaitUntil = true
  · simp only [h3, and_self, ↓reduceIte]
    exact (flush_same t .closed rfl).good h (by quiet_none)
  simp only [h3, ↓reduceIte]
  by_cases h4 : due t.now t.retransmitAt = true ∧ t.sndUna < t.sndNext
  · simp only [h4, and_self, ↓reduceIte]
    apply retransmit_timeout_good
    exact Same.good h (by exact Same.rfl' rfl rfl rfl rfl rfl rfl) Quiet.nil
  simp only [h4, ↓reduceIte]
  split
  · exact (Same.refl t).good h (quiet_acknowledgment t)
  split
  · rename_i hp
    exact zeroWindowProbe_good t h (h.2.2 (Or.inl (persisting_holds t hp.1)))
  split
  · apply dispatch_override_good
    exact Same.good h (by exact Same.rfl' rfl rfl rfl (idleRestart_mss _ _ _ _) rfl rfl) Quiet.nil
  split
  · rename_i hk
    exact sendKeepAlive_good t c h (keepAliveEligible_holds t hk.1)
  · exact Good.refl h

theorem receiveIcmp_good (t : Tcb) (e : IcmpError) (h : t.SendOut) : Good t (receiveIcmp t e) := by
  unfold receiveIcmp
  dsimp only
  repeat' (first
    | exact (Same.refl t).good h (by quiet_none)
    | exact (flush_same t .closed rfl).good h (by quiet_none)
    | split)

/-! ## Holding ACKs and the arrival -/

theorem bare_length (s : Segment) (ack : s.ack.isSome = true) (rst : s.rst = false)
    (bare : bareAck (.segment s) = false) : 0 < segmentLength s := by
  unfold segmentLength
  cases hs : s.syn <;> cases hf : s.fin <;> simp only [↓reduceIte, Bool.false_eq_true] <;> try omega
  apply List.length_pos_of_ne_nil
  intro e
  simp [bareAck, ack, rst, hs, hf, e] at bare

/-- RFC 9293 section 3.10.7.4: held ACKs, deferred segments and their release. -/
theorem holdAcks_good (t : Tcb) (more : Bool) (r : Tcb × List Effect × Bool)
    (g : Good t (r.1, r.2.1)) : Good t ((holdAcks more r).1, (holdAcks more r).2.1) := by
  obtain ⟨⟨mss, ⟨sent, deferred⟩, high⟩, mono, sends⟩ := g
  cases more
  · rw [holdAcks_false]
    refine ⟨⟨mss, ⟨sent, fun _ m => absurd m List.not_mem_nil⟩, fun hu => high ?_⟩, mono,
      Sends.append ?_ sends⟩
    · rcases hu with a | a | a
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · exact absurd rfl a
    · intro p hp
      obtain ⟨s, hs, e⟩ := List.mem_map.mp hp
      rw [Effect.segment.injEq] at e
      subst e
      refine ⟨deferred s hs, fun _ _ => high (Or.inr (Or.inr ?_))⟩
      intro z
      rw [z] at hs
      exact absurd hs List.not_mem_nil
  · have newDef : ∀ s ∈ r.2.1.filterMap (fun
        | .segment s => if s.ack.isSome && !s.rst && !bareAck (.segment s) then some s else none
        | _ => none), s.data.length ≤ 65535 ∧ 2 ^ 32 ≤ r.1.sndNext := by
      intro s hs
      obtain ⟨e, he, hm⟩ := List.mem_filterMap.mp hs
      cases e with
      | segment q =>
        simp only at hm
        split at hm
        · rename_i hc
          cases hm
          simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
          obtain ⟨⟨a, b⟩, c⟩ := hc
          exact ⟨(sends s he).1, (sends s he).2 b (bare_length s a b c)⟩
        · cases hm
      | _ => cases hm
    simp only [holdAcks, ↓reduceIte]
    refine ⟨⟨mss, ⟨sent, ?_⟩, fun hu => ?_⟩, mono, Sends.sub sends fun p hp => (List.mem_filter.mp hp).1⟩
    · intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · exact deferred s hs
      · exact (newDef s hs).1
    · show 2 ^ 32 ≤ r.1.sndNext
      rcases hu with a | a | a
      · exact high (Or.inl a)
      · exact high (Or.inr (Or.inl a))
      · show 2 ^ 32 ≤ r.1.sndNext
        obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ a
        rcases List.mem_append.mp hs with hs | hs
        · exact high (Or.inr (Or.inr (List.ne_nil_of_mem hs)))
        · exact (newDef s hs).2

theorem updatePath_self_good (t : Tcb) (h : t.SendOut) : Good t (updatePath t t.pathMtu, []) :=
  updatePath_good t t.pathMtu h

theorem arrival_tail {t u : Tcb} (c : Choice) (p : Segment) (iss : Int) (ce : Bool)
    (cycle : 2 ^ 32 ≤ iss) (g : Good t (u, [])) (now : Tick) :
    Good t ({ (receiveSegment u c p iss ce).1 with lastReceived := now, keepProbes := 0, keepAt := none },
      (receiveSegment u c p iss ce).2.1) :=
  Good.last (Good.then g fun hu => receiveSegment_good u c p iss ce cycle hu) fun hs =>
    Same.good hs (by exact Same.rfl' rfl rfl rfl rfl rfl rfl) Quiet.nil

theorem arrivalHold_good (t : Tcb) (c : Choice) (a : Arrival) (iss : Int) (cycle : 2 ^ 32 ≤ iss)
    (h : t.SendOut) : Good t ((arrivalHold t c a iss).1, (arrivalHold t c a iss).2.1) := by
  have route : ∀ r, Same t (if !t.routeFromUser && (a.returnRoute.isSome || t.state == .listen) then
      { t with sourceRoute := r } else t) := by
    intro r
    split
    · exact Same.rfl' rfl rfl rfl rfl rfl rfl
    · exact Same.refl t
  unfold arrivalHold
  split
  · dsimp only
    refine Good.pre ?_ (by quiet_none)
    refine arrival_tail c a.segment iss a.ce cycle ?_ t.now
    exact Good.then ((route a.returnRoute).good h Quiet.nil) fun hr => updatePath_self_good _ hr
  · exact Good.refl h

theorem probe_tail {t u : Tcb} (mtu n : Nat) (c : Choice) (h : t.SendOut) (g : Good t (u, [])) :
    Good t ({ (dispatch u c n).1 with
      pathMtu := t.pathMtu,
      outstanding := (dispatch u c n).1.outstanding.map (fun s =>
        if t.sndNext = s.start ∧ ¬s.data.isEmpty then { s with probeMtu := some mtu } else s),
      congestion := { (dispatch u c n).1.congestion with
        mss := t.congestion.mss,
        cwnd := min t.congestion.cwnd (dispatch u c n).1.congestion.cwnd } },
      (dispatch u c n).2) := by
  refine Good.last (Good.then g fun hu => dispatch_good u c n hu) fun hs => ?_
  refine Good.of_parts hs rfl ?_ ⟨h.1.1, hs.1.2⟩ ⟨?_, hs.2.1.2⟩ Quiet.nil
  · rintro (x | x | x)
    · exact Or.inl x
    · refine Or.inr (Or.inl fun e => x ?_)
      exact List.map_eq_nil_iff.mpr e
    · exact Or.inr (Or.inr x)
  · intro x hx
    obtain ⟨y, hy, e⟩ := List.mem_map.mp hx
    subst e
    have := hs.2.1.1 y hy
    split <;> exact this

/-! ## The core -/

/-- The ISS an event carries is at least `2^32` (the lower half of `Event.IssInCycle`). -/
def _root_.TcpSpec.Event.IssFloor : Event → Prop
  | .activeOpen iss _ | .accept iss | .segment _ iss => 2 ^ 32 ≤ iss
  | _ => True

theorem _root_.TcpSpec.Event.IssInCycle.floor {ev : Event} (h : ev.IssInCycle) : ev.IssFloor := by
  cases ev <;> first | exact h.1 | trivial

theorem stepCore_good (t : Tcb) (c : Choice) (ev : Event) (cycle : ev.IssFloor)
    (h : t.SendOut) : Good t ((stepCore t c ev).1, (stepCore t c ev).2.1) := by
  cases ev with
  | segment a iss =>
    rw [stepCore_segment]
    exact holdAcks_good t a.more _ (arrivalHold_good t c a iss cycle h)
  | finishBatch =>
    exact holdAcks_good t false (t, [], false) (Good.refl h)
  | activeOpen iss b =>
    simp only [stepCore, quiet]
    split
    · exact (Same.refl t).good h (by quiet_none)
    split
    · exact startSyn_good t iss false cycle h
    · exact (Same.refl t).good h (by quiet_none)
  | accept iss =>
    simp only [stepCore]
    split
    · split
      · refine Good.then ?_ fun hu => receiveSegment_good _ c _ iss _ cycle hu
        exact Same.good h (by exact Same.opened rfl rfl rfl rfl rfl rfl) Quiet.nil
      · exact (flush_same t .closed rfl).good h (by quiet_none)
    · exact (Same.refl t).good h (by quiet_none)
  | close =>
    cases hst : t.state <;> simp only [stepCore, hst, quiet]
    all_goals repeat' (first
      | exact reject_good t h
      | exact (flush_same t .closed rfl).good h (by quiet_none)
      | exact Good.then (Same.good h (by exact Same.held rfl rfl rfl rfl rfl (by rw [hst]; rfl))
          Quiet.nil) fun hu => sendFin_good _ hu
      | exact (Same.refl t).good h (by quiet_none)
      | split)
  | probePath mtu =>
    simp only [stepCore]
    repeat' (first
      | exact probe_tail mtu _ c h (updatePath_good t mtu h)
      | exact (Same.refl t).good h (by quiet_none)
      | split)
  | passiveOpen =>
    simp only [stepCore]
    split
    · exact Same.good h (by exact Same.opened rfl rfl rfl rfl rfl rfl) (by quiet_none)
    · exact (Same.refl t).good h (by quiet_none)
  | request syn wait =>
    simp only [stepCore]
    split
    · exact Same.good h (by exact Same.opened rfl rfl rfl rfl rfl rfl) (by quiet_none)
    · exact (Same.refl t).good h (by quiet_none)
  | recover =>
    simp only [stepCore]
    exact ((flush_same t .closed rfl).trans (by exact Same.rfl' rfl rfl rfl rfl rfl rfl)).good h
      (by quiet_none)
  | _ =>
    simp only [stepCore, quiet]
    repeat' (first
      | exact Good.refl h
      | exact (Same.refl t).good h (by quiet_none)
      | exact Same.good h (by exact Same.rfl' rfl rfl rfl rfl rfl rfl) (Quiet.append (by quiet_none)
          (by split <;> first | exact quiet_acknowledgment _ | exact Quiet.nil))
      | exact Same.good h (by exact Same.rfl' rfl rfl rfl rfl rfl rfl) (by quiet_none)
      | exact reject_good t h
      | exact abort_good t h
      | exact deliver_good t h
      | exact dispatch_good t c _ h
      | exact poll_good t c h
      | exact receiveIcmp_good t _ h
      | exact updatePath_good t _ h
      | split)

theorem guardedCore_good (t : Tcb) (c : Choice) (ev : Event) (cycle : ev.IssFloor)
    (h : t.SendOut) : Good t ((guardedCore t c ev).1, (guardedCore t c ev).2.1) := by
  unfold guardedCore
  split
  · exact Good.refl h
  · exact stepCore_good t c ev cycle h


/-! ## An ISS below the cycle

With an ISS below `2^32` (no `Event.IssFloor`), the core either keeps the
facts as above, or it started a SYN from that ISS: then its TCB holds
sequence space with the ISS below `2^32`, which `Tcb.IssBelow` of the
core's TCB rules out. -/

/-- The core started a SYN from an ISS below `2^32`, and its segments are short. -/
def Low (r : Tcb × List Effect) : Prop :=
  r.1.MssWord ∧ r.1.TextShort ∧ holdsSequence r.1.state = true ∧ r.1.iss < 2 ^ 32 ∧
    ∀ p, Effect.segment p ∈ r.2 → p.data.length ≤ 65535

theorem startSyn_low (t : Tcb) (iss : Int) (passive : Bool) (low : iss < 2 ^ 32)
    (m : t.MssWord) (ts : t.TextShort) : Low (startSyn t iss passive) := by
  refine ⟨⟨m.1, ?_⟩, ⟨?_, ts.2⟩, ?_, low, ?_⟩
  · show ∀ k, (if passive then t.peerMss else none) = some k → k ≤ 65535
    intro k hk
    split at hk
    · exact m.2 k hk
    · cases hk
  · show ∀ s ∈ [({ start := iss, syn := true, firstSentAt := t.now, sentAt := t.now } : Sent)],
      s.data.length ≤ 65535
    intro s hs
    rw [List.mem_singleton] at hs
    subst hs
    simp
  · show holdsSequence (if passive then State.synReceived else State.synSent) = true
    cases passive <;> rfl
  · intro q hq
    simp only [startSyn, List.mem_cons, Effect.segment.injEq, reduceCtorEq, false_or,
      List.not_mem_nil, or_false] at hq
    subst hq
    simp [render, message]

theorem Low.of_same {r r' : Tcb × List Effect} (l : Low r) (mss : r'.1.MssWord)
    (short : r'.1.TextShort) (state : r'.1.state = r.1.state) (iss : r'.1.iss = r.1.iss)
    (fx : ∀ p, Effect.segment p ∈ r'.2 → p.data.length ≤ 65535) : Low r' :=
  ⟨mss, short, state ▸ l.2.2.1, iss ▸ l.2.2.2.1, fx⟩

/-- `receiveSegment` from an ISS below the cycle. -/
theorem receiveSegment_low (t : Tcb) (c : Choice) (p : Segment) (iss : Int) (ce : Bool)
    (low : iss < 2 ^ 32) (h : t.SendOut) :
    Good t ((receiveSegment t c p iss ce).1, (receiveSegment t c p iss ce).2.1) ∨
      Low ((receiveSegment t c p iss ce).1, (receiveSegment t c p iss ce).2.1) := by
  unfold receiveSegment
  dsimp only [quiet]
  split
  · split
    · exact Or.inr (startSyn_low _ iss true low (negotiate_mss _ c p) (textShort_empty _ rfl rfl))
    · exact Or.inl (Good.refl h)
  split
  · exact Or.inl ((Same.refl t).good h (quiet_resetReply p))
  · exact Or.inl (Good.refl h)
  · split
    · exact Or.inl (Good.refl h)
    · split
      · exact Or.inl ((Same.refl t).good h (quiet_resetReply p))
      · split
        · exact Or.inr (startSyn_low _ iss true low (negotiate_mss t c p) h.2.1)
        · exact Or.inl (Good.refl h)
  · rename_i hst
    have hs : holdsSequence t.state = true := by rw [hst]; rfl
    left
    split
    · exact (Same.refl t).good h (quiet_resetReply p)
    split
    · split
      · exact (flush_same t .closed rfl).good h (by quiet_none)
      · exact Good.refl h
    split
    · split
      · refine Good.then ?_ fun hu => retransmitHead_good _ hu
        exact Same.good_mss h rfl rfl rfl (fun _ => hs) (negotiate_mss t c p) Quiet.nil
      · split
        · refine Good.effects ?_ (quiet_acknowledgment _)
          refine Good.pre ?_ (by quiet_none)
          refine Good.then ?_ fun hv => (receiveData_same _ p).good hv (quiet_receiveData _ p)
          refine Good.then ?_ fun hx => (finishHandshake_same _ c).good hx Quiet.nil
          rw [(takeTimestampSample_shape _ p _).choose_spec.choose_spec]
          refine Good.of_parts h rfl (fun _ => Or.inl hs) (negotiate_mss t c p) ⟨?_, h.2.1.2⟩
            Quiet.nil
          intro x hx
          exact h.2.1.1 x (List.mem_filter.mp hx).1
        · exact Good.refl h
    · exact Good.refl h
  · exact Or.inl (receiveSynchronized_good t c p ce h)

theorem arrivalHold_low (t : Tcb) (c : Choice) (a : Arrival) (iss : Int) (low : iss < 2 ^ 32)
    (h : t.SendOut) :
    Good t ((arrivalHold t c a iss).1, (arrivalHold t c a iss).2.1) ∨
      Low ((arrivalHold t c a iss).1, (arrivalHold t c a iss).2.1) := by
  have route : ∀ r, Same t (if !t.routeFromUser && (a.returnRoute.isSome || t.state == .listen) then
      { t with sourceRoute := r } else t) := by
    intro r
    split
    · exact Same.rfl' rfl rfl rfl rfl rfl rfl
    · exact Same.refl t
  have g := Good.then ((route a.returnRoute).good h Quiet.nil) fun hr => updatePath_self_good _ hr
  have hu := g.1
  unfold arrivalHold
  split
  · dsimp only
    rcases receiveSegment_low _ c a.segment iss a.ce low hu with r | r
    · left
      refine Good.pre ?_ (by quiet_none)
      exact Good.last (Good.then g fun _ => r) fun hs =>
        Same.good hs (by exact Same.rfl' rfl rfl rfl rfl rfl rfl) Quiet.nil
    · right
      refine Low.of_same r r.1 r.2.1 rfl rfl ?_
      intro q hq
      rcases List.mem_append.mp hq with e | e
      · exact absurd e (by split <;> simp)
      · exact r.2.2.2.2 q e
  · exact Or.inl (Good.refl h)

theorem holdAcks_low (more : Bool) (r : Tcb × List Effect × Bool) (l : Low (r.1, r.2.1)) :
    Low ((holdAcks more r).1, (holdAcks more r).2.1) := by
  obtain ⟨mss, ⟨sent, deferred⟩, hs, low, fx⟩ := l
  cases more
  · rw [holdAcks_false]
    refine ⟨mss, ⟨sent, fun _ m => absurd m List.not_mem_nil⟩, hs, low, ?_⟩
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨s, hs', e⟩ := List.mem_map.mp hp
      rw [Effect.segment.injEq] at e
      subst e
      exact deferred s hs'
    · exact fx p hp
  · simp only [holdAcks, ↓reduceIte]
    refine ⟨mss, ⟨sent, ?_⟩, hs, low, fun p hp => fx p (List.mem_filter.mp hp).1⟩
    intro s hs'
    rcases List.mem_append.mp hs' with hs' | hs'
    · exact deferred s hs'
    · obtain ⟨e, he, hm⟩ := List.mem_filterMap.mp hs'
      cases e with
      | segment q =>
        simp only at hm
        split at hm
        · cases hm
          exact fx s he
        · cases hm
      | _ => cases hm

/-- The core from any ISS: it keeps the facts, or it started a SYN below the cycle. -/
theorem guardedCore_low (t : Tcb) (c : Choice) (ev : Event) (h : t.SendOut) :
    Good t ((guardedCore t c ev).1, (guardedCore t c ev).2.1) ∨
      Low ((guardedCore t c ev).1, (guardedCore t c ev).2.1) := by
  by_cases f : ev.IssFloor
  · exact Or.inl (guardedCore_good t c ev f h)
  unfold guardedCore
  split
  · exact Or.inl (Good.refl h)
  cases ev with
  | segment a iss =>
    have low : iss < 2 ^ 32 := lt_of_not_ge f
    rw [stepCore_segment]
    rcases arrivalHold_low t c a iss low h with r | r
    · exact Or.inl (holdAcks_good t a.more _ r)
    · exact Or.inr (holdAcks_low a.more _ r)
  | activeOpen iss b =>
    have low : iss < 2 ^ 32 := lt_of_not_ge f
    simp only [stepCore, quiet]
    split
    · exact Or.inl ((Same.refl t).good h (by quiet_none))
    split
    · exact Or.inr (startSyn_low t iss false low h.1 h.2.1)
    · exact Or.inl ((Same.refl t).good h (by quiet_none))
  | accept iss =>
    have low : iss < 2 ^ 32 := lt_of_not_ge f
    simp only [stepCore]
    split
    · split
      · rename_i syn _
        have g : Good t ({ t with state := .listen, passive := true, pendingUntil := none }, []) :=
          Same.good h (Same.opened rfl rfl rfl rfl rfl rfl) Quiet.nil
        rcases receiveSegment_low _ c syn iss false low g.1 with r | r
        · exact Or.inl (Good.then g fun _ => r)
        · exact Or.inr r
      · exact Or.inl ((flush_same t .closed rfl).good h (by quiet_none))
    · exact Or.inl ((Same.refl t).good h (by quiet_none))
  | _ => exact absurd trivial f

end SendShort

open SendShort in
/-- `finishEffects` writes none of the fields the facts read. -/
theorem finishEffects_sendOut (before t : Tcb) (effects : List Effect) (h : t.SendOut) :
    (finishEffects before t effects).1.SendOut := by
  unfold finishEffects
  dsimp only
  apply foldl_keeps (fun acc : Tcb × List Effect => acc.1.SendOut)
  · intro acc effect kept
    cases effect <;> exact kept
  · exact h

theorem finalize_sendOut (before : Tcb) (c : Choice) (refresh : Bool) (after : Tcb)
    (effects : List Effect) (h : after.SendOut) :
    (finalize before c refresh after effects).1.SendOut :=
  finishEffects_sendOut before _ _ h

/-- Every step whose ISS lies in the cycle keeps the three facts. -/
theorem step_sendOut (t : Tcb) (c : Choice) (time : Tick) (ev : Event) (h : t.SendOut)
    (cycle : ev.IssInCycle) : (step t c time ev).1.SendOut := by
  rw [step_guarded]
  exact finalize_sendOut _ _ _ _ _ (SendShort.guardedCore_good (advance t time) c ev cycle.floor h).1

/-- Moving the clock keeps them. -/
theorem advance_sendOut (t : Tcb) (time : Tick) (h : t.SendOut) : (advance t time).SendOut := h

/-- The start has them. -/
theorem initial_sendOut (config : Tcb) (recovery : Bool) : (initial config recovery).SendOut := by
  refine ⟨⟨by simp [initial], fun m hm => ?_⟩, ⟨fun s hs => ?_, fun s hs => ?_⟩, fun hh => ?_⟩
  · cases hm
  · cases hs
  · cases hs
  · rcases hh with a | a | a
    · cases a
    · exact absurd rfl a
    · exact absurd rfl a

/-- T0 02:47 item 4, for T2's `FinalizeFacts`: every segment of the guarded
core's effects, the released deferred segments included, carries fewer than
`2^33` octets, and one that is not a reset and occupies sequence space leaves
SND.NXT of the core's TCB at least `2^32`. -/
theorem guardedCore_short_sent (t : Tcb) (c : Choice) (ev : Event) (h : t.SendOut)
    (cycle : ev.IssInCycle) (p : Segment)
    (hp : Effect.segment p ∈ (guardedCore t c ev).2.1) :
    p.data.length < 2 ^ 33 ∧
      (p.rst = false → 0 < segmentLength p → 2 ^ 32 ≤ (guardedCore t c ev).1.sndNext) := by
  obtain ⟨len, sent⟩ := (SendShort.guardedCore_good t c ev cycle.floor h).2.2 p hp
  exact ⟨by omega, sent⟩


/-- T0 04:51, for T2b's `ShortSent`, with no ISS premise: every segment of
the guarded core's effects, the released deferred segments included,
carries fewer than `2^33` octets, and one that is not a reset and occupies
sequence space leaves SND.NXT of the core's TCB at least `2^32`, given the
facts at the start and `Tcb.IssBelow` of the core's TCB (in `Settled`): a SYN started
from an ISS below `2^32` would leave that TCB holding sequence space below it. -/
theorem guardedCore_short_sent_of (t : Tcb) (c : Choice) (ev : Event) (h : t.SendOut)
    (below : (guardedCore t c ev).1.IssBelow) (p : Segment)
    (hp : Effect.segment p ∈ (guardedCore t c ev).2.1) :
    p.data.length < 2 ^ 33 ∧
      (p.rst = false → 0 < segmentLength p → 2 ^ 32 ≤ (guardedCore t c ev).1.sndNext) := by
  rcases SendShort.guardedCore_low t c ev h with g | l
  · obtain ⟨len, sent⟩ := g.2.2 p hp
    exact ⟨by omega, sent⟩
  · exfalso
    have a : (2 : Int) ^ 32 ≤ (guardedCore t c ev).1.iss := (below l.2.2.1).1
    have b : (guardedCore t c ev).1.iss < 2 ^ 32 := l.2.2.2.1
    omega

#print axioms guardedCore_short_sent_of

#print axioms step_sendOut
#print axioms initial_sendOut
#print axioms guardedCore_short_sent

end TcpSpec
