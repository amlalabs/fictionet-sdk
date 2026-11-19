import IpTrace.Relation

/-!
A decision procedure for `PacketOk` on IPv4 packets whose header has no
options (IHL 5), which is every packet Linux sends without socket options and
every packet the captures received. For those packets the option rules of
`Ipv4HasError` cannot fire, so validity is the seven fixed-header rules. Other
packets get the verdict `unchecked`: they are reported, never counted as
conforming or as violations.
-/

namespace IpTrace
open FictionetSpec.Ip

instance (b : Bytes) : Decidable (ChecksumVerifies b) :=
  inferInstanceAs (Decidable (Wire.onesSum (toWire b) = 65535))

instance (b : Bytes) : Decidable (V4HeaderTrusted b) :=
  inferInstanceAs (Decidable (b.length ≥ 20 ∧ v4Version b = 4 ∧ v4Ihl b ≥ 5 ∧
    b.length ≥ v4HeaderLen b ∧ ChecksumVerifies (b.take (v4HeaderLen b))))

/-- The rules of `Ipv4HasError` that do not read the options area, in the
order of its constructors: truncated, bad version, bad IHL, bad checksum, bad
total length, reserved flag, misaligned fragment. -/
def FixedOk (b : Bytes) : Prop :=
  ¬ (b.length < 20 ∨ (v4Ihl b ≥ 5 ∧ b.length < v4HeaderLen b) ∨
      (b.length ≥ 20 ∧ b.length < v4TotalLength b)) ∧
  ¬ (b.length ≥ 1 ∧ v4Version b ≠ 4) ∧
  ¬ (b.length ≥ 1 ∧ v4Ihl b < 5) ∧
  ¬ (b.length ≥ 20 ∧ v4Ihl b ≥ 5 ∧ b.length ≥ v4HeaderLen b ∧
      ¬ ChecksumVerifies (b.take (v4HeaderLen b))) ∧
  ¬ (V4HeaderTrusted b ∧ v4TotalLength b < v4HeaderLen b) ∧
  ¬ (V4HeaderTrusted b ∧ v4ReservedFlag b = true) ∧
  ¬ (V4HeaderTrusted b ∧ v4TotalLength b ≥ v4HeaderLen b ∧ v4MF b = true ∧
      (v4TotalLength b - v4HeaderLen b) % 8 ≠ 0)

instance (b : Bytes) : Decidable (FixedOk b) := by
  unfold FixedOk
  infer_instance

theorem no_option_errors (b : Bytes) (h5 : v4Ihl b = 5) (e : Ipv4Error) (s : Bool) :
    ¬ Ipv4OptionsError (slice b 20 (v4HeaderLen b - 20)) e s := by
  have area : slice b 20 (v4HeaderLen b - 20) = [] := by
    simp [slice, v4HeaderLen, h5]
  rw [area]
  simp [Ipv4OptionsError, frameIpv4Options]

/-- Without options, validity is exactly the fixed-header rules, for the
receive and the send interpretation alike. -/
theorem valid_iff (b : Bytes) (s : Bool) (h5 : v4Ihl b = 5) : Ipv4Valid b s ↔ FixedOk b := by
  constructor
  · intro h
    exact ⟨h .truncated, h .badVersion, h .badIhl, h .badChecksum, h .badTotalLength,
      h .reservedFlag, h .fragmentMisaligned⟩
  · rintro ⟨h1, h2, h3, h4, h5', h6, h7⟩ e
    cases e <;>
      first
      | exact h1 | exact h2 | exact h3 | exact h4 | exact h5' | exact h6 | exact h7
      | exact fun h => no_option_errors b h5 _ s (And.right h)

/-- The option rule of `Ipv4Encodes`. -/
def OptAllowed (o : Ipv4Option) : Prop :=
  match o with
  | .security s _ _ _ => Ipv4SecurityLevel s
  | .other 130 _ => False
  | _ => True

instance (o : Ipv4Option) : Decidable (OptAllowed o) := by
  unfold OptAllowed Ipv4SecurityLevel
  split <;> infer_instance

instance (c : Capture) (d : Ipv4Datagram) :
    Decidable (Ipv4HostMaySend (hostConfig c) false true false d) := by
  dsimp only [Ipv4HostMaySend, hostConfig, v4IsThisNetwork, v4IsLimitedBroadcast,
    v4IsMulticast, v4IsLoopback]
  infer_instance

instance (c : Capture) (d : Ipv4Datagram) :
    Decidable (Ipv4HostAccepts (hostConfig c) true d) := by
  dsimp only [Ipv4HostAccepts, Ipv4DestinedForHost, Ipv4SourceInvalid,
    Ipv4IncompleteSourceRoute, hostConfig, v4IsLoopback, v4IsLimitedBroadcast,
    v4IsZeroBroadcast, v4IsMulticast, v4IsClassE]
  infer_instance

/-- `PacketOk` for a sent packet, with the datagram computed. -/
def SentCore (c : Capture) (b : Bytes) : Prop :=
  FixedOk b ∧ b.length = v4TotalLength b ∧
  b.take (v4HeaderLen b) = withChecksum (b.take (v4HeaderLen b)) 10 ∧
  match ipv4Meaning b true with
  | some d => (∀ o ∈ d.header.options, OptAllowed o) ∧
      Ipv4HostMaySend (hostConfig c) false true false d
  | none => False

/-- `PacketOk` for a received packet, with the datagram computed. -/
def RecvCore (c : Capture) (b : Bytes) : Prop :=
  FixedOk b ∧
  match ipv4Meaning b with
  | some d => Ipv4HostAccepts (hostConfig c) true d
  | none => False

instance (c : Capture) (b : Bytes) : Decidable (SentCore c b) := by
  unfold SentCore
  split <;> infer_instance

instance (c : Capture) (b : Bytes) : Decidable (RecvCore c b) := by
  unfold RecvCore
  split <;> infer_instance

theorem sent_iff (c : Capture) (b : Bytes) (h5 : v4Ihl b = 5) :
    (∃ d, Ipv4Encodes d b ∧ Ipv4HostMaySend (hostConfig c) false true false d) ↔
      SentCore c b := by
  unfold SentCore Ipv4Encodes
  rw [← valid_iff b true h5]
  constructor
  · rintro ⟨d, ⟨hv, hl, hc, ho, hm⟩, hs⟩
    refine ⟨hv, hl, hc, ?_⟩
    rw [hm]
    exact ⟨ho, hs⟩
  · rintro ⟨hv, hl, hc, h⟩
    revert h
    cases hm : ipv4Meaning b true with
    | none => intro h; exact h.elim
    | some d => intro h; exact ⟨d, ⟨hv, hl, hc, h.1, rfl⟩, h.2⟩

theorem recv_iff (c : Capture) (b : Bytes) (h5 : v4Ihl b = 5) :
    (Ipv4Valid b ∧ ∃ d, ipv4Meaning b = some d ∧ Ipv4HostAccepts (hostConfig c) true d) ↔
      RecvCore c b := by
  unfold RecvCore
  rw [← valid_iff b false h5]
  constructor
  · rintro ⟨hv, d, hm, ha⟩
    refine ⟨hv, ?_⟩
    rw [hm]
    exact ha
  · rintro ⟨hv, h⟩
    refine ⟨hv, ?_⟩
    revert h
    cases hm : ipv4Meaning b with
    | none => intro h; exact h.elim
    | some d => intro h; exact ⟨d, rfl, h⟩

/-- The packets the procedure decides. -/
def InScope (b : Bytes) : Prop := b.length ≥ 20 ∧ v4Version b = 4 ∧ v4Ihl b = 5

instance (b : Bytes) : Decidable (InScope b) := by
  unfold InScope
  infer_instance

def Core (c : Capture) (p : Packet) : Prop :=
  if p.outgoing then SentCore c p.bytes else RecvCore c p.bytes

instance (c : Capture) (p : Packet) : Decidable (Core c p) := by
  unfold Core
  split <;> infer_instance

theorem packetOk_iff (c : Capture) (p : Packet) (h5 : v4Ihl p.bytes = 5) :
    PacketOk c p ↔ Core c p := by
  unfold PacketOk Core
  split
  · exact sent_iff c p.bytes h5
  · exact recv_iff c p.bytes h5

inductive Verdict where
  | conforms
  | violates
  /-- Outside the decision procedure: not IPv4, or a header with options. -/
  | unchecked
deriving DecidableEq, Repr

def verdict (c : Capture) (p : Packet) : Verdict :=
  if InScope p.bytes then (if Core c p then .conforms else .violates) else .unchecked

theorem verdict_conforms {c : Capture} {p : Packet} (h : verdict c p = .conforms) :
    PacketOk c p := by
  unfold verdict at h
  by_cases hs : InScope p.bytes
  · by_cases hc : Core c p
    · exact (packetOk_iff c p hs.2.2).2 hc
    · simp [hs, hc] at h
  · simp [hs] at h

theorem verdict_violates {c : Capture} {p : Packet} (h : verdict c p = .violates) :
    ¬ PacketOk c p := by
  unfold verdict at h
  by_cases hs : InScope p.bytes
  · by_cases hc : Core c p
    · simp [hs, hc] at h
    · exact fun ok => hc ((packetOk_iff c p hs.2.2).1 ok)
  · simp [hs] at h

/-- Every packet that is not decided conforming, with its zero-based index. -/
def problemsFrom (c : Capture) : Nat → List Packet → List (Nat × Verdict)
  | _, [] => []
  | i, p :: ps =>
    if verdict c p = .conforms then problemsFrom c (i + 1) ps
    else (i, verdict c p) :: problemsFrom c (i + 1) ps

def problems (c : Capture) : List (Nat × Verdict) := problemsFrom c 0 c.packets

theorem all_conform (c : Capture) :
    ∀ (ps : List Packet) (i : Nat), problemsFrom c i ps = [] →
      ∀ p ∈ ps, verdict c p = .conforms
  | [], _, _, p, hp => by simp at hp
  | q :: qs, i, h, p, hp => by
    by_cases hv : verdict c q = .conforms
    · simp only [problemsFrom, ite_eq_left hv] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hv
      · exact all_conform c qs (i + 1) h p hp
    · simp [problemsFrom, hv] at h

theorem violation_in (c : Capture) :
    ∀ (ps : List Packet) (i j : Nat), (j, Verdict.violates) ∈ problemsFrom c i ps →
      ∃ p ∈ ps, verdict c p = .violates
  | [], _, _, h => by simp [problemsFrom] at h
  | q :: qs, i, j, h => by
    by_cases hv : verdict c q = .conforms
    · simp only [problemsFrom, ite_eq_left hv] at h
      obtain ⟨p, hp, hpv⟩ := violation_in c qs (i + 1) j h
      exact ⟨p, List.mem_cons_of_mem _ hp, hpv⟩
    · simp only [problemsFrom, ite_eq_right hv] at h
      rcases List.mem_cons.mp h with he | h
      · exact ⟨q, by simp, (Prod.mk.inj he).2.symm⟩
      · obtain ⟨p, hp, hpv⟩ := violation_in c qs (i + 1) j h
        exact ⟨p, List.mem_cons_of_mem _ hp, hpv⟩

theorem conforms_of_problems {c : Capture} (h : problems c = []) : Conforms c :=
  fun p hp => verdict_conforms (all_conform c c.packets 0 h p hp)

theorem not_conforms_of_problems {c : Capture} {j : Nat}
    (h : (j, Verdict.violates) ∈ problems c) : ¬ Conforms c := fun ok =>
  let ⟨p, hp, hv⟩ := violation_in c c.packets 0 j h
  verdict_violates hv (ok p hp)

end IpTrace
