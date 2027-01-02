import RfcFormIpHost

/-! The host rules with the IPv4 Identification rule left out: the step of
`HostStep` taken from the state with no IPv4 datagram sent, and the list put
back after it (`HostStepAnyIds4`). `hostStep_iff_anyIds4` reads that it is
exactly `HostStep` without `Ipv4IdentificationUniqueEach`: every other rule
is the same, and the state after carries the whole list. -/

namespace FictionetSpec.Ip.Host.Whole

/-- The events whose rule in `Step` reads the IPv4 datagrams sent
(`State.sent4`): each one asks `Ipv4IdentificationUniqueEach` of the list. They
are a SEND over IPv4 (`send4`, `send4Refused`) and an owed IPv4 message leaving
(`out` of a frame `Step` does not read as IPv6). -/
def Ev.readsIds4 : Ev → Bool
  | .send4 .. | .send4Refused .. => true
  | .out _ f => !decide (f.bytes.length ≥ 40 ∧ FictionetSpec.Ip.byteAt f.bytes 0 / 16 = 6)
  | _ => false

/-- A step of `HostStep` without its IPv4 Identification rule
(`Ipv4IdentificationUniqueEach`, RFC 6864 4.3 and RFC 791 3.2). The one rule
of `Step` that reads the list of IPv4 datagrams sent (`State.sent4`) is that
one: it asks that no two datagrams on the list share an Identification while
the first is still alive. So the step is taken from the state with the list
emptied, where that rule sees only the datagram this step sends, and the list
is put back after it, with what this step sent added at its end. Every other
rule reads the same state as in `HostStep` (`hostStep_iff_anyIds4`). A theorem
that departs from RFC 6864 4.3 states its own rule for the Identification over
these steps, in place of the one left out here. -/
def HostStepAnyIds4 (H : Hosts) (ch : Choices) (q : State) (e : Ev) (q' : State) : Prop :=
  ∃ q₁, HostStep H ch { q with sent4 := [] } e q₁ ∧ q' = { q₁ with sent4 := q.sent4 ++ q₁.sent4 }

theorem uniqueEach_of_append {xs ys : List (Nat × Nat × Ipv4Datagram)}
    (h : Ipv4IdentificationUniqueEach (xs ++ ys)) : Ipv4IdentificationUniqueEach ys := by
  obtain ⟨pos, each⟩ := h
  refine ⟨fun t l d m => pos t l d (List.mem_append_right _ m), ?_⟩
  intro i j t1 t2 l1 l2 d1 d2 ne hi hj
  exact each (xs.length + i) (xs.length + j) t1 t2 l1 l2 d1 d2 (by omega)
    (by simpa [List.getElem?_append_right] using hi)
    (by simpa [List.getElem?_append_right] using hj)

theorem uniqueEach_nil : Ipv4IdentificationUniqueEach [] :=
  ⟨fun _ _ _ m => by simp at m, fun i j _ _ _ _ _ _ _ hi => by simp at hi⟩

theorem uniqueEach_single (t l : Nat) (d : Ipv4Datagram) :
    Ipv4IdentificationUniqueEach [(t, l, d)] ↔ 0 < l := by
  constructor
  · exact fun h => h.1 t l d (by simp)
  · intro hl
    refine ⟨fun t' l' d' m => by simp at m; omega, ?_⟩
    intro i j _ _ _ _ _ _ ne hi hj
    have : i = 0 := by
      cases i with
      | zero => rfl
      | succ n => simp at hi
    have : j = 0 := by
      cases j with
      | zero => rfl
      | succ n => simp at hj
    omega

/-- `HostStepAnyIds4` read with the list after the step named: the step from the
emptied list ends with the list `s`, and the list after it is the old one with `s`
added. -/
theorem hostStepAnyIds4_iff {H : Hosts} {ch : Choices} {q : State} {e : Ev} {q' : State} :
    HostStepAnyIds4 H ch q e q' ↔
      ∃ s, HostStep H ch { q with sent4 := [] } e { q' with sent4 := s } ∧
        q'.sent4 = q.sent4 ++ s := by
  constructor
  · rintro ⟨q₁, step, rfl⟩
    exact ⟨q₁.sent4, by cases q₁; exact step, rfl⟩
  · rintro ⟨s, step, eq⟩
    refine ⟨{ q' with sent4 := s }, step, ?_⟩
    cases q'
    simp_all

/-- What `hostStep_iff_anyIds4` reads for one event, with `HostStepAnyIds4` in
the form of `hostStepAnyIds4_iff`. -/
def AnyIds4Reads (H : Hosts) (ch : Choices) (q : State) (e : Ev) (q' : State) : Prop :=
  HostStep H ch q e q' ↔
    (∃ s, HostStep H ch { q with sent4 := [] } e { q' with sent4 := s } ∧
        q'.sent4 = q.sent4 ++ s) ∧
      (e.readsIds4 = true → Ipv4IdentificationUniqueEach q'.sent4)

/-- An event whose rule does not read the list of IPv4 datagrams sent: its step
keeps the list (`keeps`), and with the list kept it is the same step from any
list, the empty one among them (`swap`). -/
theorem anyIds4_of_keeps {H : Hosts} {ch : Choices} {e : Ev} {q q' : State}
    (keeps : ∀ q q', HostStep H ch q e q' → q'.sent4 = q.sent4)
    (swap : ∀ q q', q'.sent4 = q.sent4 →
      (HostStep H ch q e q' ↔ HostStep H ch { q with sent4 := [] } e { q' with sent4 := [] }))
    (reads : e.readsIds4 = false) : AnyIds4Reads H ch q e q' := by
  unfold AnyIds4Reads
  constructor
  · intro h
    have hs := keeps q q' h
    exact ⟨⟨[], (swap q q' hs).1 h, by simp [hs]⟩, by simp [reads]⟩
  · rintro ⟨⟨s, h, eq⟩, -⟩
    have hs := keeps _ _ h
    simp only at hs
    subst hs
    simp only [List.append_nil] at eq
    exact (swap q q' eq).2 h

theorem anyIds4_send4 (H : Hosts) (ch : Choices) (q q' : State) (now clockMs : Nat) (req : Send)
    (r : Ipv4SendResult) (frames : List StackBoundary.Frame) (u : StackBoundary.SendResult) :
    AnyIds4Reads H ch q (.send4 now clockMs req r frames u) q' := by
  unfold AnyIds4Reads
  simp only [HostStep, Step]
  constructor
  · rintro ⟨hr, paths, h1, h2, h3, hU, rfl⟩
    refine ⟨⟨_, ⟨hr, paths, h1, h2, h3, ?_, rfl⟩, rfl⟩, fun _ => hU⟩
    simpa [Hosts.now] using uniqueEach_of_append hU
  · rintro ⟨⟨s, ⟨hr, paths, h1, h2, h3, -, h4⟩, eq⟩, hU⟩
    refine ⟨hr, paths, h1, h2, h3, ?_⟩
    cases q
    cases q'
    simp_all [Ev.readsIds4, Hosts.now]

theorem anyIds4_send4Refused (H : Hosts) (ch : Choices) (q q' : State) (now clockMs : Nat)
    (req : SendRequest) (why : StackBoundary.SendRefusal) :
    AnyIds4Reads H ch q (.send4Refused now clockMs req why) q' := by
  unfold AnyIds4Reads
  simp only [HostStep, Step]
  constructor
  · rintro ⟨hA, hU, rfl⟩
    exact ⟨⟨[], ⟨hA, uniqueEach_nil, rfl⟩, by simp⟩, fun _ => hU⟩
  · rintro ⟨⟨s, ⟨hA, -, h3⟩, eq⟩, hU⟩
    have hq : q' = q := by
      cases q
      cases q'
      simp_all
    subst hq
    exact ⟨hA, hU rfl, rfl⟩

theorem anyIds4_out (H : Hosts) (ch : Choices) (q q' : State) (now : Nat)
    (f : StackBoundary.Frame) : AnyIds4Reads H ch q (.out now f) q' := by
  unfold AnyIds4Reads
  simp only [HostStep, Step]
  constructor
  · rintro ⟨rest, paths, ho, l1, l2, hop, way, ca, hif⟩
    split at hif
    · subst hif
      refine ⟨⟨[], ⟨rest, paths, ho, l1, l2, hop, way, ca, ?_⟩, by simp⟩, fun h => ?_⟩
      · split
        · rfl
        · contradiction
      · simp_all [Ev.readsIds4]
    · obtain ⟨d, hd, hU, rfl⟩ := hif
      refine ⟨⟨_, ⟨rest, paths, ho, l1, l2, hop, way, ca, ?_⟩, rfl⟩, fun _ => hU⟩
      split
      · contradiction
      · exact ⟨d, hd, by simpa [Hosts.now] using uniqueEach_of_append hU, rfl⟩
  · rintro ⟨⟨s, ⟨rest, paths, ho, l1, l2, hop, way, ca, hif⟩, eq⟩, hU⟩
    refine ⟨rest, paths, ho, l1, l2, hop, way, ca, ?_⟩
    split at hif
    · split
      · cases q
        cases q'
        simp_all
      · contradiction
    · rename_i h6
      have h6' : decide (f.bytes.length ≥ 40 ∧ FictionetSpec.Ip.byteAt f.bytes 0 / 16 = 6) = false := by
        simpa using h6
      have hU' := hU (by simp [Ev.readsIds4, h6'])
      split
      · contradiction
      · obtain ⟨d, hd, -, hq⟩ := hif
        refine ⟨d, hd, ?_⟩
        cases q
        cases q'
        simp_all [Hosts.now]

theorem keeps_recv4 (H : Hosts) (ch : Choices) (q q' : State) (p : List UInt8) (link : StackBoundary.LinkCast) (out : Upward)
    (h : HostStep H ch q (.recv4 p link out) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now, FragDrop4, Unplaced, State.taken, State.waiting, State.messages] at h
  grind

theorem swap_recv4 (H : Hosts) (ch : Choices) (q q' : State) (p : List UInt8) (link : StackBoundary.LinkCast) (out : Upward)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.recv4 p link out) q' ↔ HostStep H ch { q with sent4 := [] } (.recv4 p link out) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Hosts.now, FragDrop4, Unplaced, State.taken, State.waiting, State.messages]

theorem keeps_recv6 (H : Hosts) (ch : Choices) (q q' : State) (p : List UInt8) (group : Bool) (out : Upward)
    (h : HostStep H ch q (.recv6 p group out) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now] at h
  grind

theorem swap_recv6 (H : Hosts) (ch : Choices) (q q' : State) (p : List UInt8) (group : Bool) (out : Upward)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.recv6 p group out) q' ↔ HostStep H ch { q with sent4 := [] } (.recv6 p group out) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Hosts.now, FragDrop6, Unplaced, State.taken, State.waiting, State.messages]

theorem keeps_reject6 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (p : List UInt8) (group : Bool) (e : Ipv6Error) (owe : Option StackBoundary.Frame)
    (h : HostStep H ch q (.reject6 now p group e owe) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now, State.owe] at h
  grind

theorem swap_reject6 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (p : List UInt8) (group : Bool) (e : Ipv6Error) (owe : Option StackBoundary.Frame)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.reject6 now p group e owe) q' ↔ HostStep H ch { q with sent4 := [] } (.reject6 now p group e owe) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Hosts.now, State.owe]

theorem keeps_icmp4 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (p : List UInt8) (link : StackBoundary.LinkCast) (out : Upward) (act : Icmp4Action) (owe : List StackBoundary.Frame)
    (h : HostStep H ch q (.icmp4 now p link out act owe) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now] at h
  grind

theorem swap_icmp4 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (p : List UInt8) (link : StackBoundary.LinkCast) (out : Upward) (act : Icmp4Action) (owe : List StackBoundary.Frame)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.icmp4 now p link out act owe) q' ↔ HostStep H ch { q with sent4 := [] } (.icmp4 now p link out act owe) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Hosts.now]

theorem keeps_icmp6 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (p : List UInt8) (group : Bool) (out : Upward) (act : Icmp6Action) (owe : List StackBoundary.Frame)
    (h : HostStep H ch q (.icmp6 now p group out act owe) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now, State.cfg6] at h
  grind

theorem swap_icmp6 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (p : List UInt8) (group : Bool) (out : Upward) (act : Icmp6Action) (owe : List StackBoundary.Frame)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.icmp6 now p group out act owe) q' ↔ HostStep H ch { q with sent4 := [] } (.icmp6 now p group out act owe) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Hosts.now, State.cfg6, room6]

theorem keeps_handBack4 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (p : List UInt8) (link : StackBoundary.LinkCast) (why : HandBack) (owe : List StackBoundary.Frame)
    (h : HostStep H ch q (.handBack4 now p link why owe) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now] at h
  grind

theorem swap_handBack4 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (p : List UInt8) (link : StackBoundary.LinkCast) (why : HandBack) (owe : List StackBoundary.Frame)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.handBack4 now p link why owe) q' ↔ HostStep H ch { q with sent4 := [] } (.handBack4 now p link why owe) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Hosts.now]

theorem keeps_handBack6 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (p : List UInt8) (link : StackBoundary.LinkCast) (why : HandBack) (owe : Option StackBoundary.Frame)
    (h : HostStep H ch q (.handBack6 now p link why owe) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now, State.owe] at h
  grind

theorem swap_handBack6 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (p : List UInt8) (link : StackBoundary.LinkCast) (why : HandBack) (owe : Option StackBoundary.Frame)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.handBack6 now p link why owe) q' ↔ HostStep H ch { q with sent4 := [] } (.handBack6 now p link why owe) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Hosts.now, State.owe]

theorem keeps_send4Unsent (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (clockMs : Nat) (req : SendRequest) (why : StackBoundary.SendRefusal) (nextHop : List UInt8) (bytes : Nat) (tos : Nat)
    (h : HostStep H ch q (.send4Unsent now clockMs req why nextHop bytes tos) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now] at h
  grind

theorem swap_send4Unsent (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (clockMs : Nat) (req : SendRequest) (why : StackBoundary.SendRefusal) (nextHop : List UInt8) (bytes : Nat) (tos : Nat)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.send4Unsent now clockMs req why nextHop bytes tos) q' ↔ HostStep H ch { q with sent4 := [] } (.send4Unsent now clockMs req why nextHop bytes tos) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Hosts.now]

theorem keeps_send6 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (req : Send) (frames : List StackBoundary.Frame) (u : StackBoundary.SendResult)
    (h : HostStep H ch q (.send6 now req frames u) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now, State.cfg6] at h
  grind

theorem swap_send6 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (req : Send) (frames : List StackBoundary.Frame) (u : StackBoundary.SendResult)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.send6 now req frames u) q' ↔ HostStep H ch { q with sent4 := [] } (.send6 now req frames u) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Hosts.now, State.cfg6]

theorem keeps_send6Unsent (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (req : SendRequest) (why : StackBoundary.SendRefusal) (nextHop : List UInt8) (bytes : Nat) (tos : Nat)
    (h : HostStep H ch q (.send6Unsent now req why nextHop bytes tos) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now, State.cfg6] at h
  grind

theorem swap_send6Unsent (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (req : SendRequest) (why : StackBoundary.SendRefusal) (nextHop : List UInt8) (bytes : Nat) (tos : Nat)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.send6Unsent now req why nextHop bytes tos) q' ↔ HostStep H ch { q with sent4 := [] } (.send6Unsent now req why nextHop bytes tos) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Hosts.now, State.cfg6]

theorem keeps_send6Refused (H : Hosts) (ch : Choices) (q q' : State) (req : SendRequest) (why : StackBoundary.SendRefusal)
    (h : HostStep H ch q (.send6Refused req why) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now, State.cfg6] at h
  grind

theorem swap_send6Refused (H : Hosts) (ch : Choices) (q q' : State) (req : SendRequest) (why : StackBoundary.SendRefusal)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.send6Refused req why) q' ↔ HostStep H ch { q with sent4 := [] } (.send6Refused req why) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Hosts.now, State.cfg6]

theorem keeps_errorBack (H : Hosts) (ch : Choices) (q q' : State) (protocol : Nat) (e : Error)
    (h : HostStep H ch q (.errorBack protocol e) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step] at h
  grind

theorem swap_errorBack (H : Hosts) (ch : Choices) (q q' : State) (protocol : Nat) (e : Error)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.errorBack protocol e) q' ↔ HostStep H ch { q with sent4 := [] } (.errorBack protocol e) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step]

theorem keeps_outUnsent (H : Hosts) (ch : Choices) (q q' : State) (f : StackBoundary.Frame) (why : StackBoundary.SendRefusal)
    (h : HostStep H ch q (.outUnsent f why) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now] at h
  grind

theorem swap_outUnsent (H : Hosts) (ch : Choices) (q q' : State) (f : StackBoundary.Frame) (why : StackBoundary.SendRefusal)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.outUnsent f why) q' ↔ HostStep H ch { q with sent4 := [] } (.outUnsent f why) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Hosts.now]

theorem keeps_outTooBig (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (f : StackBoundary.Frame)
    (h : HostStep H ch q (.outTooBig now f) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now, State.cfg6] at h
  grind

theorem swap_outTooBig (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (f : StackBoundary.Frame)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.outTooBig now f) q' ↔ HostStep H ch { q with sent4 := [] } (.outTooBig now f) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Hosts.now, State.cfg6]

theorem keeps_frag4 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (p : List UInt8) (link : StackBoundary.LinkCast)
    (h : HostStep H ch q (.frag4 now p link) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now] at h
  grind

theorem swap_frag4 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (p : List UInt8) (link : StackBoundary.LinkCast)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.frag4 now p link) q' ↔ HostStep H ch { q with sent4 := [] } (.frag4 now p link) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Hosts.now, State.keep, State.taken, State.waiting, State.messages]

theorem keeps_discardOverlap4 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (p : List UInt8) (link : StackBoundary.LinkCast)
    (h : HostStep H ch q (.discardOverlap4 now p link) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now] at h
  grind

theorem swap_discardOverlap4 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (p : List UInt8) (link : StackBoundary.LinkCast)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.discardOverlap4 now p link) q' ↔ HostStep H ch { q with sent4 := [] } (.discardOverlap4 now p link) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Hosts.now]

theorem keeps_completeReasm4 (H : Hosts) (ch : Choices) (q q' : State) (k : Key) (full : List UInt8) (link : StackBoundary.LinkCast) (out : Upward)
    (h : HostStep H ch q (.completeReasm4 k full link out) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now] at h
  grind

theorem swap_completeReasm4 (H : Hosts) (ch : Choices) (q q' : State) (k : Key) (full : List UInt8) (link : StackBoundary.LinkCast) (out : Upward)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.completeReasm4 k full link out) q' ↔ HostStep H ch { q with sent4 := [] } (.completeReasm4 k full link out) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Hosts.now]

theorem keeps_completeReasmIcmp4 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (k : Key) (full : List UInt8) (link : StackBoundary.LinkCast) (out : Upward) (act : Icmp4Action) (owe : List StackBoundary.Frame)
    (h : HostStep H ch q (.completeReasmIcmp4 now k full link out act owe) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now] at h
  grind

theorem swap_completeReasmIcmp4 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (k : Key) (full : List UInt8) (link : StackBoundary.LinkCast) (out : Upward) (act : Icmp4Action) (owe : List StackBoundary.Frame)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.completeReasmIcmp4 now k full link out act owe) q' ↔ HostStep H ch { q with sent4 := [] } (.completeReasmIcmp4 now k full link out act owe) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Hosts.now]

theorem keeps_dropReasm4 (H : Hosts) (ch : Choices) (q q' : State) (k : Key)
    (h : HostStep H ch q (.dropReasm4 k) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now] at h
  grind

theorem swap_dropReasm4 (H : Hosts) (ch : Choices) (q q' : State) (k : Key)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.dropReasm4 k) q' ↔ HostStep H ch { q with sent4 := [] } (.dropReasm4 k) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Hosts.now, State.messages]

theorem keeps_expireReasm4 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (k : Key) (owe : List StackBoundary.Frame)
    (h : HostStep H ch q (.expireReasm4 now k owe) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now] at h
  grind

theorem swap_expireReasm4 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (k : Key) (owe : List StackBoundary.Frame)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.expireReasm4 now k owe) q' ↔ HostStep H ch { q with sent4 := [] } (.expireReasm4 now k owe) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Hosts.now]

theorem keeps_frag6 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (p : List UInt8) (group : Bool) (position : Nat) (field : Nat)
    (h : HostStep H ch q (.frag6 now p group position field) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now, Queued6] at h
  grind

theorem swap_frag6 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (p : List UInt8) (group : Bool) (position : Nat) (field : Nat)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.frag6 now p group position field) q' ↔ HostStep H ch { q with sent4 := [] } (.frag6 now p group position field) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Hosts.now, Queued6, State.keep, State.taken, State.waiting, State.messages]

theorem keeps_completeReasm6 (H : Hosts) (ch : Choices) (q q' : State) (k : Key) (full : List UInt8) (group : Bool) (out : Upward)
    (h : HostStep H ch q (.completeReasm6 k full group out) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now] at h
  grind

theorem swap_completeReasm6 (H : Hosts) (ch : Choices) (q q' : State) (k : Key) (full : List UInt8) (group : Bool) (out : Upward)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.completeReasm6 k full group out) q' ↔ HostStep H ch { q with sent4 := [] } (.completeReasm6 k full group out) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Hosts.now, FragDrop6, Unplaced, State.taken, State.waiting, State.messages]

theorem keeps_completeReasmIcmp6 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (k : Key) (full : List UInt8) (group : Bool) (out : Upward) (act : Icmp6Action) (owe : List StackBoundary.Frame)
    (h : HostStep H ch q (.completeReasmIcmp6 now k full group out act owe) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now, State.cfg6] at h
  grind

theorem swap_completeReasmIcmp6 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (k : Key) (full : List UInt8) (group : Bool) (out : Upward) (act : Icmp6Action) (owe : List StackBoundary.Frame)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.completeReasmIcmp6 now k full group out act owe) q' ↔ HostStep H ch { q with sent4 := [] } (.completeReasmIcmp6 now k full group out act owe) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Hosts.now, State.cfg6, room6]

theorem keeps_completeReasmFrag6 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (k : Key) (full : List UInt8) (group : Bool) (position : Nat) (field : Nat)
    (h : HostStep H ch q (.completeReasmFrag6 now k full group position field) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now, Queued6] at h
  grind

theorem swap_completeReasmFrag6 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (k : Key) (full : List UInt8) (group : Bool) (position : Nat) (field : Nat)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.completeReasmFrag6 now k full group position field) q' ↔ HostStep H ch { q with sent4 := [] } (.completeReasmFrag6 now k full group position field) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Hosts.now, Queued6, State.keep, State.taken, State.waiting, State.messages]

theorem keeps_completeReasmReject6 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (k : Key) (full : List UInt8) (group : Bool) (e : Ipv6Error) (owe : Option StackBoundary.Frame)
    (h : HostStep H ch q (.completeReasmReject6 now k full group e owe) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now, State.owe] at h
  grind

theorem swap_completeReasmReject6 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (k : Key) (full : List UInt8) (group : Bool) (e : Ipv6Error) (owe : Option StackBoundary.Frame)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.completeReasmReject6 now k full group e owe) q' ↔ HostStep H ch { q with sent4 := [] } (.completeReasmReject6 now k full group e owe) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Hosts.now, State.owe]

theorem keeps_dropReasm6 (H : Hosts) (ch : Choices) (q q' : State) (k : Key)
    (h : HostStep H ch q (.dropReasm6 k) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now] at h
  grind

theorem swap_dropReasm6 (H : Hosts) (ch : Choices) (q q' : State) (k : Key)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.dropReasm6 k) q' ↔ HostStep H ch { q with sent4 := [] } (.dropReasm6 k) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Hosts.now, State.messages]

theorem keeps_releaseHeld (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (k : Key) (packet4 : Option (List UInt8 × StackBoundary.LinkCast))
    (h : HostStep H ch q (.releaseHeld now k packet4) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now, State.cfg6, HeldReleased, HeldReleasedCache4] at h
  grind

theorem swap_releaseHeld (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (k : Key) (packet4 : Option (List UInt8 × StackBoundary.LinkCast))
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.releaseHeld now k packet4) q' ↔ HostStep H ch { q with sent4 := [] } (.releaseHeld now k packet4) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Hosts.now, State.cfg6, HeldReleased, HeldReleasedCache4]

theorem keeps_expireReasm6 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (k : Key) (owe : Option StackBoundary.Frame)
    (h : HostStep H ch q (.expireReasm6 now k owe) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now, State.owe] at h
  grind

theorem swap_expireReasm6 (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (k : Key) (owe : Option StackBoundary.Frame)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.expireReasm6 now k owe) q' ↔ HostStep H ch { q with sent4 := [] } (.expireReasm6 now k owe) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Hosts.now, State.owe]

theorem keeps_advice (H : Hosts) (ch : Choices) (q q' : State) (sense : Advice) (k : PathKey)
    (h : HostStep H ch q (.advice sense k) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now] at h
  grind

theorem swap_advice (H : Hosts) (ch : Choices) (q q' : State) (sense : Advice) (k : PathKey)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.advice sense k) q' ↔ HostStep H ch { q with sent4 := [] } (.advice sense k) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Hosts.now]

theorem keeps_linkFailure (H : Hosts) (ch : Choices) (q q' : State) (f : StackBoundary.LinkFailure)
    (h : HostStep H ch q (.linkFailure f) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step] at h
  grind

theorem swap_linkFailure (H : Hosts) (ch : Choices) (q q' : State) (f : StackBoundary.LinkFailure)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.linkFailure f) q' ↔ HostStep H ch { q with sent4 := [] } (.linkFailure f) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step]

theorem keeps_linkUnreachable (H : Hosts) (ch : Choices) (q q' : State) (nextHop : List UInt8) (silent : Bool)
    (h : HostStep H ch q (.linkUnreachable nextHop silent) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step] at h
  grind

theorem swap_linkUnreachable (H : Hosts) (ch : Choices) (q q' : State) (nextHop : List UInt8) (silent : Bool)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.linkUnreachable nextHop silent) q' ↔ HostStep H ch { q with sent4 := [] } (.linkUnreachable nextHop silent) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step]

theorem keeps_raise (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (k : PathKey) (pmtu : Nat)
    (h : HostStep H ch q (.raise now k pmtu) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now, State.cfg6] at h
  grind

theorem swap_raise (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (k : PathKey) (pmtu : Nat)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.raise now k pmtu) q' ↔ HostStep H ch { q with sent4 := [] } (.raise now k pmtu) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Hosts.now, State.cfg6]

theorem keeps_forget (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (k : PathKey)
    (h : HostStep H ch q (.forget now k) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now] at h
  grind

theorem swap_forget (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (k : PathKey)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.forget now k) q' ↔ HostStep H ch { q with sent4 := [] } (.forget now k) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Hosts.now]

theorem keeps_maxSizes (H : Hosts) (ch : Choices) (q q' : State) (k : PathKey) (mmsR : Nat) (mmsS : Nat)
    (h : HostStep H ch q (.maxSizes k mmsR mmsS) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now] at h
  grind

theorem swap_maxSizes (H : Hosts) (ch : Choices) (q q' : State) (k : PathKey) (mmsR : Nat) (mmsS : Nat)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.maxSizes k mmsR mmsS) q' ↔ HostStep H ch { q with sent4 := [] } (.maxSizes k mmsR mmsS) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Hosts.now]

theorem keeps_linkMtu (H : Hosts) (ch : Choices) (q q' : State) (l : StackBoundary.LinkParameters)
    (h : HostStep H ch q (.linkMtu l) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Reconfigured, Hosts.now] at h
  grind

theorem swap_linkMtu (H : Hosts) (ch : Choices) (q q' : State) (l : StackBoundary.LinkParameters)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.linkMtu l) q' ↔ HostStep H ch { q with sent4 := [] } (.linkMtu l) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Reconfigured, Hosts.now]

theorem keeps_linkAddress (H : Hosts) (ch : Choices) (q q' : State) (r : StackBoundary.AddressReport)
    (h : HostStep H ch q (.linkAddress r) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Reconfigured, Hosts.now] at h
  grind

theorem swap_linkAddress (H : Hosts) (ch : Choices) (q q' : State) (r : StackBoundary.AddressReport)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.linkAddress r) q' ↔ HostStep H ch { q with sent4 := [] } (.linkAddress r) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Reconfigured, Hosts.now]

theorem keeps_setAcquiring4 (H : Hosts) (ch : Choices) (q q' : State) (acquiring : Bool)
    (h : HostStep H ch q (.setAcquiring4 acquiring) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step] at h
  grind

theorem swap_setAcquiring4 (H : Hosts) (ch : Choices) (q q' : State) (acquiring : Bool)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.setAcquiring4 acquiring) q' ↔ HostStep H ch { q with sent4 := [] } (.setAcquiring4 acquiring) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step]

theorem keeps_setLoopback (H : Hosts) (ch : Choices) (q q' : State) (loopback : Bool)
    (h : HostStep H ch q (.setLoopback loopback) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step] at h
  grind

theorem swap_setLoopback (H : Hosts) (ch : Choices) (q q' : State) (loopback : Bool)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.setLoopback loopback) q' ↔ HostStep H ch { q with sent4 := [] } (.setLoopback loopback) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step]

theorem keeps_setReassemblyTimeout (H : Hosts) (ch : Choices) (q q' : State) (ms : Nat) (ok : Bool)
    (h : HostStep H ch q (.setReassemblyTimeout ms ok) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now] at h
  grind

theorem swap_setReassemblyTimeout (H : Hosts) (ch : Choices) (q q' : State) (ms : Nat) (ok : Bool)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.setReassemblyTimeout ms ok) q' ↔ HostStep H ch { q with sent4 := [] } (.setReassemblyTimeout ms ok) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Hosts.now]

theorem keeps_setAnyIp (H : Hosts) (ch : Choices) (q q' : State) (on : Bool)
    (h : HostStep H ch q (.setAnyIp on) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step] at h
  grind

theorem swap_setAnyIp (H : Hosts) (ch : Choices) (q q' : State) (on : Bool)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.setAnyIp on) q' ↔ HostStep H ch { q with sent4 := [] } (.setAnyIp on) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step]

theorem keeps_setGateway4 (H : Hosts) (ch : Choices) (q q' : State) (gateway : Option (List UInt8)) (learned : Option TakenRedirect)
    (h : HostStep H ch q (.setGateway4 gateway learned) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, GatewaySet4, Hosts.now, RoutesSet4] at h
  grind

theorem swap_setGateway4 (H : Hosts) (ch : Choices) (q q' : State) (gateway : Option (List UInt8)) (learned : Option TakenRedirect)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.setGateway4 gateway learned) q' ↔ HostStep H ch { q with sent4 := [] } (.setGateway4 gateway learned) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, GatewaySet4, Hosts.now, RoutesSet4]

theorem keeps_pathTooBig (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (r : PathReport)
    (h : HostStep H ch q (.pathTooBig now r) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Hosts.now, PathReported] at h
  grind

theorem swap_pathTooBig (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (r : PathReport)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.pathTooBig now r) q' ↔ HostStep H ch { q with sent4 := [] } (.pathTooBig now r) { q' with sent4 := [] } := by
  simp only [HostStep, Step]
  constructor
  · rintro ⟨paths, cache, h, rfl⟩
    exact ⟨paths, cache, h, rfl⟩
  · rintro ⟨paths, cache, h, h'⟩
    refine ⟨paths, cache, h, ?_⟩
    cases q
    cases q'
    simp_all

theorem keeps_age (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (keep4 : Nat → Bool) (keep6 : PathEntry → Bool)
    (h : HostStep H ch q (.age now keep4 keep6) q') : q'.sent4 = q.sent4 := by
  cases q
  cases q'
  simp [HostStep, Step, Aged] at h
  grind

theorem swap_age (H : Hosts) (ch : Choices) (q q' : State) (now : Nat) (keep4 : Nat → Bool) (keep6 : PathEntry → Bool)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.age now keep4 keep6) q' ↔ HostStep H ch { q with sent4 := [] } (.age now keep4 keep6) { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  simp [HostStep, Step, Aged]

theorem keeps_refused (H : Hosts) (ch : Choices) (q q' : State) (lost : Lost) (no : Machines.Storage.Refusal)
    (h : HostStep H ch q (.refused lost no) q') :
    q'.sent4 = q.sent4 := by
  cases q
  cases q'
  cases lost <;> simp_all [HostStep, Loses, Step, State.full]
  grind

theorem loses_swap (cfg : HostConfig) (ch : Choices) (q q' : State) (no : Machines.Storage.Refusal) (lost : Lost)
    (hs : q'.sent4 = q.sent4) : Loses cfg ch q no lost q' ↔ Loses cfg ch { q with sent4 := [] } no lost { q' with sent4 := [] } := by
  cases q
  cases q'
  simp only at hs
  subst hs
  cases lost <;> simp [Loses, Step, State.Asks, State.MayAsk, State.kept, State.longest, State.full, State.messages]
  all_goals (intros; exact Iff.rfl)

theorem swap_refused (H : Hosts) (ch : Choices) (q q' : State) (lost : Lost) (no : Machines.Storage.Refusal)
    (hs : q'.sent4 = q.sent4) :
    HostStep H ch q (.refused lost no) q' ↔ HostStep H ch { q with sent4 := [] } (.refused lost no) { q' with sent4 := [] } :=
  and_congr_right fun _ => loses_swap (H.now q) ch q q' no lost hs

/-- A step of `HostStep` is exactly a step without the IPv4 Identification rule
(`HostStepAnyIds4`) where, for an event that reads the list of IPv4 datagrams
sent (`Ev.readsIds4`), `Ipv4IdentificationUniqueEach` holds of the list after it. -/
theorem hostStep_iff_anyIds4 (H : Hosts) (ch : Choices) (q : State) (e : Ev) (q' : State) :
    HostStep H ch q e q' ↔
      HostStepAnyIds4 H ch q e q' ∧
        (e.readsIds4 = true → Ipv4IdentificationUniqueEach q'.sent4) := by
  rw [hostStepAnyIds4_iff]
  show AnyIds4Reads H ch q e q'
  cases e with
  | refused lost no => exact anyIds4_of_keeps (keeps_refused H ch · · lost no) (swap_refused H ch · · lost no) rfl
  | recv4 p link out => exact anyIds4_of_keeps (keeps_recv4 H ch · · p link out) (swap_recv4 H ch · · p link out) rfl
  | recv6 p group out => exact anyIds4_of_keeps (keeps_recv6 H ch · · p group out) (swap_recv6 H ch · · p group out) rfl
  | reject6 now p group e owe => exact anyIds4_of_keeps (keeps_reject6 H ch · · now p group e owe) (swap_reject6 H ch · · now p group e owe) rfl
  | icmp4 now p link out act owe => exact anyIds4_of_keeps (keeps_icmp4 H ch · · now p link out act owe) (swap_icmp4 H ch · · now p link out act owe) rfl
  | icmp6 now p group out act owe => exact anyIds4_of_keeps (keeps_icmp6 H ch · · now p group out act owe) (swap_icmp6 H ch · · now p group out act owe) rfl
  | handBack4 now p link why owe => exact anyIds4_of_keeps (keeps_handBack4 H ch · · now p link why owe) (swap_handBack4 H ch · · now p link why owe) rfl
  | handBack6 now p link why owe => exact anyIds4_of_keeps (keeps_handBack6 H ch · · now p link why owe) (swap_handBack6 H ch · · now p link why owe) rfl
  | send4 now clockMs req r frames u => exact anyIds4_send4 H ch q q' now clockMs req r frames u
  | send4Unsent now clockMs req why nextHop bytes tos => exact anyIds4_of_keeps (keeps_send4Unsent H ch · · now clockMs req why nextHop bytes tos) (swap_send4Unsent H ch · · now clockMs req why nextHop bytes tos) rfl
  | send4Refused now clockMs req why => exact anyIds4_send4Refused H ch q q' now clockMs req why
  | send6 now req frames u => exact anyIds4_of_keeps (keeps_send6 H ch · · now req frames u) (swap_send6 H ch · · now req frames u) rfl
  | send6Unsent now req why nextHop bytes tos => exact anyIds4_of_keeps (keeps_send6Unsent H ch · · now req why nextHop bytes tos) (swap_send6Unsent H ch · · now req why nextHop bytes tos) rfl
  | send6Refused req why => exact anyIds4_of_keeps (keeps_send6Refused H ch · · req why) (swap_send6Refused H ch · · req why) rfl
  | errorBack protocol e => exact anyIds4_of_keeps (keeps_errorBack H ch · · protocol e) (swap_errorBack H ch · · protocol e) rfl
  | out now f => exact anyIds4_out H ch q q' now f
  | outUnsent f why => exact anyIds4_of_keeps (keeps_outUnsent H ch · · f why) (swap_outUnsent H ch · · f why) rfl
  | outTooBig now f => exact anyIds4_of_keeps (keeps_outTooBig H ch · · now f) (swap_outTooBig H ch · · now f) rfl
  | frag4 now p link => exact anyIds4_of_keeps (keeps_frag4 H ch · · now p link) (swap_frag4 H ch · · now p link) rfl
  | discardOverlap4 now p link => exact anyIds4_of_keeps (keeps_discardOverlap4 H ch · · now p link) (swap_discardOverlap4 H ch · · now p link) rfl
  | completeReasm4 k full link out => exact anyIds4_of_keeps (keeps_completeReasm4 H ch · · k full link out) (swap_completeReasm4 H ch · · k full link out) rfl
  | completeReasmIcmp4 now k full link out act owe => exact anyIds4_of_keeps (keeps_completeReasmIcmp4 H ch · · now k full link out act owe) (swap_completeReasmIcmp4 H ch · · now k full link out act owe) rfl
  | dropReasm4 k => exact anyIds4_of_keeps (keeps_dropReasm4 H ch · · k) (swap_dropReasm4 H ch · · k) rfl
  | expireReasm4 now k owe => exact anyIds4_of_keeps (keeps_expireReasm4 H ch · · now k owe) (swap_expireReasm4 H ch · · now k owe) rfl
  | frag6 now p group position field => exact anyIds4_of_keeps (keeps_frag6 H ch · · now p group position field) (swap_frag6 H ch · · now p group position field) rfl
  | completeReasm6 k full group out => exact anyIds4_of_keeps (keeps_completeReasm6 H ch · · k full group out) (swap_completeReasm6 H ch · · k full group out) rfl
  | completeReasmIcmp6 now k full group out act owe => exact anyIds4_of_keeps (keeps_completeReasmIcmp6 H ch · · now k full group out act owe) (swap_completeReasmIcmp6 H ch · · now k full group out act owe) rfl
  | completeReasmFrag6 now k full group position field => exact anyIds4_of_keeps (keeps_completeReasmFrag6 H ch · · now k full group position field) (swap_completeReasmFrag6 H ch · · now k full group position field) rfl
  | completeReasmReject6 now k full group e owe => exact anyIds4_of_keeps (keeps_completeReasmReject6 H ch · · now k full group e owe) (swap_completeReasmReject6 H ch · · now k full group e owe) rfl
  | dropReasm6 k => exact anyIds4_of_keeps (keeps_dropReasm6 H ch · · k) (swap_dropReasm6 H ch · · k) rfl
  | releaseHeld now k packet4 => exact anyIds4_of_keeps (keeps_releaseHeld H ch · · now k packet4) (swap_releaseHeld H ch · · now k packet4) rfl
  | expireReasm6 now k owe => exact anyIds4_of_keeps (keeps_expireReasm6 H ch · · now k owe) (swap_expireReasm6 H ch · · now k owe) rfl
  | advice sense k => exact anyIds4_of_keeps (keeps_advice H ch · · sense k) (swap_advice H ch · · sense k) rfl
  | linkFailure f => exact anyIds4_of_keeps (keeps_linkFailure H ch · · f) (swap_linkFailure H ch · · f) rfl
  | linkUnreachable nextHop silent => exact anyIds4_of_keeps (keeps_linkUnreachable H ch · · nextHop silent) (swap_linkUnreachable H ch · · nextHop silent) rfl
  | raise now k pmtu => exact anyIds4_of_keeps (keeps_raise H ch · · now k pmtu) (swap_raise H ch · · now k pmtu) rfl
  | forget now k => exact anyIds4_of_keeps (keeps_forget H ch · · now k) (swap_forget H ch · · now k) rfl
  | maxSizes k mmsR mmsS => exact anyIds4_of_keeps (keeps_maxSizes H ch · · k mmsR mmsS) (swap_maxSizes H ch · · k mmsR mmsS) rfl
  | linkMtu l => exact anyIds4_of_keeps (keeps_linkMtu H ch · · l) (swap_linkMtu H ch · · l) rfl
  | linkAddress r => exact anyIds4_of_keeps (keeps_linkAddress H ch · · r) (swap_linkAddress H ch · · r) rfl
  | setAcquiring4 acquiring => exact anyIds4_of_keeps (keeps_setAcquiring4 H ch · · acquiring) (swap_setAcquiring4 H ch · · acquiring) rfl
  | setLoopback loopback => exact anyIds4_of_keeps (keeps_setLoopback H ch · · loopback) (swap_setLoopback H ch · · loopback) rfl
  | setReassemblyTimeout ms ok => exact anyIds4_of_keeps (keeps_setReassemblyTimeout H ch · · ms ok) (swap_setReassemblyTimeout H ch · · ms ok) rfl
  | setAnyIp on => exact anyIds4_of_keeps (keeps_setAnyIp H ch · · on) (swap_setAnyIp H ch · · on) rfl
  | setGateway4 gateway learned => exact anyIds4_of_keeps (keeps_setGateway4 H ch · · gateway learned) (swap_setGateway4 H ch · · gateway learned) rfl
  | pathTooBig now r => exact anyIds4_of_keeps (keeps_pathTooBig H ch · · now r) (swap_pathTooBig H ch · · now r) rfl
  | age now keep4 keep6 => exact anyIds4_of_keeps (keeps_age H ch · · now keep4 keep6) (swap_age H ch · · now keep4 keep6) rfl

end FictionetSpec.Ip.Host.Whole
