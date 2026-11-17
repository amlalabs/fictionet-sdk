import DhcpEngineSpec.Satisfiable

/-! RFC 2131 section 3.3 and RFC 2132 section 9.2: mathematical Nat
durations do not all have four-octet wire representations. Trusted client
configuration must not require an unencodable requested lease. -/

namespace DhcpEngineSpec.DurationRange

open Satisfiable

theorem word_duration_valid (word : UInt32) : wireDuration (Dhcp.Duration.ofWord word) = true := by
  unfold Dhcp.Duration.ofWord
  split
  · rfl
  · rename_i different
    have limit := word.toNat_lt
    have notSentinel : word.toNat ≠ 4294967295 := by
      intro equal
      apply different
      exact UInt32.toNat_inj.1 equal
    simp only [wireDuration, decide_eq_true_eq]
    omega

theorem lease_option_valid {wire : Dhcp.Message} {duration : Dhcp.Duration}
    (present : wire.durationOpt 51 = some duration) : wireDuration duration = true := by
  cases bytes : wire.opts 51 with
  | none => simp [Dhcp.Message.durationOpt, Dhcp.Message.value, bytes] at present
  | some payload =>
    cases length : Dhcp.Kind.duration.lengthOk payload.length with
    | false =>
      simp [Dhcp.Message.durationOpt, Dhcp.Message.value, bytes,
        show Dhcp.kindOf 51 = some .duration from rfl, Dhcp.Kind.decode, length] at present
    | true =>
      have parsed : Dhcp.Duration.ofWord (Dhcp.word32 payload 0) = duration := by
        simpa [Dhcp.Message.durationOpt, Dhcp.Message.value, bytes,
          show Dhcp.kindOf 51 = some .duration from rfl, Dhcp.Kind.decode, length] using present
      rw [← parsed]
      exact word_duration_valid _

/-- Freeze the former setup predicate, which never inspected the
requested duration even though the client puts it in option 51. -/
def FormerClientSound (c : ClientConfig) : Prop :=
  c.hwAddr.length ≤ 16 ∧ (c.hwAddr = [] → c.clientId.isSome = true) ∧
  (c.hwAddr = [] → c.canReceiveUnconfiguredUnicast = false) ∧
  576 ≤ c.maximumSize.toNat ∧ 0 < c.requestAttempts ∧ BackoffSound c.retry ∧
  BackoffRecommended c.initialRetryMilliseconds c.retry ∧
  c.transactionIdentifiers ≠ .reuse ∧
  (∀ id, c.clientId = some id → 2 ≤ id.length) ∧
  (∀ p ∈ c.defaults, configurationCode p.code = true) ∧ 0 < c.offerCapacity ∧
  6 ≤ c.outputCapacity

def badConfig : ClientConfig :=
  { exampleClient with requestedLease := some (.seconds 4294967296) }

theorem former_setup_accepted : FormerClientSound badConfig := by
  rcases exampleClient_sound with ⟨a, b, c, d, e, f, g, h, i, j, k, l, _⟩
  exact ⟨a, b, c, d, e, f, g, h, i, j, k, l⟩

theorem fixed_setup_rejected : ¬ badConfig.Sound := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, requested⟩
  change wireDuration (.seconds 4294967296) = true at requested
  contradiction

def impossibleMessage : Message := clientMessage badConfig {} .discover

theorem no_wire_meaning (wire : Dhcp.Message) : ¬ Interface.Means wire impossibleMessage := by
  rintro ⟨parameters, projected, _⟩
  cases kind : wire.msgType with
  | none => simp [Interface.ofWire, kind] at projected
  | some messageType =>
    have lease := congrArg (Option.map Message.leaseTime) projected
    simp only [Interface.ofWire, kind, Option.map_some, Option.some.injEq] at lease
    have invalid := lease_option_valid lease
    change wireDuration (.seconds 4294967296) = true at invalid
    contradiction

/-- The former client setup forces an actual semantic discovery send
that no correct datagram can encode, regardless of destination. -/
theorem former_discovery_unencodable (destination : Dest) :
    FormerClientSound badConfig ∧
    ¬ ∃ output, Interface.ClientDatagram impossibleMessage destination output := by
  refine ⟨former_setup_accepted, ?_⟩
  rintro ⟨output, wire, wireShape, _⟩
  exact no_wire_meaning wire wireShape.1

theorem finite_limit_and_infinity_valid :
    wireDuration (.seconds 4294967294) = true ∧ wireDuration .infinity = true := by
  decide

#print axioms word_duration_valid
#print axioms lease_option_valid
#print axioms former_setup_accepted
#print axioms fixed_setup_rejected
#print axioms no_wire_meaning
#print axioms former_discovery_unencodable
#print axioms finite_limit_and_infinity_valid

end DhcpEngineSpec.DurationRange
