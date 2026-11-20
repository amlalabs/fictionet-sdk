import MptcpEngineSpec

namespace MptcpRustProofs.Capacity

open MptcpEngine MptcpEngine.Interface MptcpSpec

private def flow : Tuple :=
  ⟨⟨.v4 [192, 0, 2, 1], 443⟩, ⟨.v4 [192, 0, 2, 2], 1234⟩⟩

private def joinSyn : TcpSpec.Segment :=
  { header := { seq := 1000, flags := { syn := true } },
    options := [.unknown 30 [0x10, 1, 0, 0, 0, 7, 0, 0, 0, 99]] }

private def incoming : TcpSpec.Event := .segment { segment := joinSyn } 100

private theorem notIgnored : ¬ SegmentIgnored (tcpFlags joinSyn) (rawOptions joinSyn) := by
  rintro ⟨bytes, present, error, decoded, _⟩
  have same : bytes = [30, 12, 0x10, 1, 0, 0, 0, 7, 0, 0, 0, 99] := by
    simpa [rawOptions, joinSyn, optionBytes, mptcpKind] using present
  have parsed : decode (tcpFlags joinSyn) [30, 12, 0x10, 1, 0, 0, 0, 7, 0, 0, 0, 99] =
      .ok (.joinSyn false 1 7 99) := rfl
  rw [same, parsed] at decoded
  cases decoded

private theorem eventNotIgnored : ¬ EventIgnored incoming := by
  rintro ⟨p, present, ignored⟩
  change some joinSyn = some p at present
  cases present
  exact notIgnored ignored

private theorem accepted : acceptedArrival (socketTcb {} true 0) {} 0 incoming = some joinSyn := by
  have ready : TcpAccepts (socketTcb {} true 0) {} 0 incoming := by
    refine ⟨rfl, by decide +kernel, ?_⟩
    unfold SegmentAccepts
    rw [ite_eq_right (by rintro ⟨state, -⟩; exact absurd state (by decide +kernel))]
    exact ⟨rfl, rfl, rfl⟩
  unfold acceptedArrival
  rw [ite_eq_left ready]
  rfl

private def peerRun {σ τ ε η Seed : Type} (impl : Impl σ τ ε η Seed) : Nat → η
  | 0 => impl.host impl.empty 0 (.socket flow {} true)
  | n + 1 => impl.host (peerRun impl n) 0 (.tcp 0 {} incoming false)

private theorem peerRun_reachable {σ τ ε η Seed : Type}
    (impl : Impl σ τ ε η Seed) (c : Config) (n : Nat) :
    impl.HostReachable c (peerRun impl n) := by
  induction n with
  | zero => exact .step .empty (by rintro _ _ h; cases h)
  | succ _ ih => exact .step ih (by rintro _ _ h; cases h)

private theorem peerRun_fields {σ τ ε η Seed : Type}
    {impl : Impl σ τ ε η Seed} {c : Config} {draws : Nat}
    (laws : Obligations c draws impl) (n : Nat) :
    let h := impl.hostView (peerRun impl n)
    h.conns = [] ∧ h.sockets = [⟨flow, impl.openSocket {} true 0, none⟩] ∧
      h.tcpEffects.length = n := by
  induction n with
  | zero =>
    simp [peerRun, laws.host, laws.empty, Parts.hostOf]
  | succ n ih =>
    let h := impl.hostView (peerRun impl n)
    let sock : Socket τ := ⟨flow, impl.openSocket {} true 0, none⟩
    have first : h.sockets[0]? = some sock := by rw [ih.2.1]; rfl
    have tcb : impl.tcpView sock.tcb = socketTcb {} true 0 := laws.openSocket _ _ _
    let arrival := acceptedArrival (impl.tcpView sock.tcb) {} 0 incoming
    let sub := sock.subflow impl.tcpView (irsAfter (impl.tcpView sock.tcb) sock.irs arrival)
    have hasArrival : arrival = some joinSyn := by simpa only [arrival, tcb] using accepted
    have rejects : impl.joinRefused h sub arrival = some joinSyn := by
      rw [hasArrival]
      change (if impl.unknownJoin h sub joinSyn then some joinSyn else none) = _
      rw [ite_eq_left]
      apply (laws.unknownJoin_iff h sub joinSyn).2
      obtain ⟨r, projected⟩ := Option.isSome_iff_exists.mp
        (laws.receiveComplete { sub with path := 0 } joinSyn notIgnored)
      have read := laws.receiveSound _ _ _ projected
      refine ⟨r, false, 1, 7, 99, projected, ?_, ?_, ?_, ?_⟩
      · rw [read]; rfl
      · rw [read]; rfl
      · rw [read]; rfl
      · simp [h, ih.1, keyed]
    obtain ⟨opts, _, outcome⟩ := laws.host_refuse (peerRun impl n) 0 0 {} incoming false
      sock first eventNotIgnored joinSyn rejects
    change let next := impl.hostView (impl.host (peerRun impl n) 0 (.tcp 0 {} incoming false))
      next.conns = [] ∧ next.sockets = [sock] ∧ next.tcpEffects.length = n + 1
    rw [outcome]
    have one : (refusalEffects sock.tuple opts joinSyn).length = 1 := rfl
    exact ⟨ih.1, ih.2.1, by simp only [List.length_append, ih.2.2, one]⟩

/-- One passive socket and repeated copies of one well-formed MP_JOIN SYN
force every implementation meeting the host obligations to retain arbitrarily
many resets when the driver keeps supplying arrivals before a drain. -/
theorem no_host_effect_bound {σ τ ε η Seed : Type}
    {impl : Impl σ τ ε η Seed} {c : Config} {draws : Nat}
    (laws : Obligations c draws impl) (bound : Nat) :
    ∃ h, impl.HostReachable c h ∧ bound < (impl.hostView h).tcpEffects.length := by
  refine ⟨peerRun impl (bound + 1), peerRun_reachable impl c _, ?_⟩
  rw [(peerRun_fields laws _).2.2]
  omega

/-- Starting an incarnation always appends a slot. One seed belonging to the
entropy service suffices, and draining leaves the number of slots unchanged. -/
theorem no_incarnation_slot_bound {σ τ ε η Seed : Type}
    {impl : Impl σ τ ε η Seed} {c : Config} {draws : Nat}
    (laws : Obligations c draws impl) (seed : Seed) (member : seed ∈ impl.seeds) (n : Nat) :
    ∃ h, impl.HostReachable c h ∧ (impl.hostView h).conns.length = n ∧
      (impl.hostView h).toTcp = [] ∧ (impl.hostView h).tcpEffects = [] ∧
      (impl.hostView h).toApp = [] := by
  induction n with
  | zero => exact ⟨impl.empty, .empty, by simp [laws.empty]⟩
  | succ n ih =>
    obtain ⟨h, reachable, count, _, _, _⟩ := ih
    let added := impl.host h 0 (.start c seed)
    refine ⟨impl.host added 0 .drain,
      .step (.start reachable member) (by intro _ _ h; cases h), ?_⟩
    have appended := (laws.host_start h 0 seed).1
    rw [laws.host]
    simp [Parts.hostOf, added, appended, count]

/-- No finite enumeration contains all reachable hosts under the current
obligations, even if the implementation encodes its slots indirectly. -/
theorem no_finite_host_state_set {σ τ ε η Seed : Type}
    {impl : Impl σ τ ε η Seed} {c : Config} {draws : Nat}
    (laws : Obligations c draws impl) (seed : Seed) (member : seed ∈ impl.seeds) (states : List η) :
    ∃ h, impl.HostReachable c h ∧ h ∉ states := by
  let counts := states.map fun h => (impl.hostView h).conns.length
  obtain ⟨h, reachable, count, _⟩ :=
    no_incarnation_slot_bound laws seed member (counts.max?.getD 0 + 1)
  refine ⟨h, reachable, fun inStates => ?_⟩
  have inCounts : (impl.hostView h).conns.length ∈ counts := List.mem_map_of_mem inStates
  have bound : (impl.hostView h).conns.length ≤ counts.max?.getD 0 :=
    List.le_max?_getD_of_mem inCounts
  omega

#print axioms no_host_effect_bound
#print axioms no_incarnation_slot_bound
#print axioms no_finite_host_state_set

end MptcpRustProofs.Capacity
