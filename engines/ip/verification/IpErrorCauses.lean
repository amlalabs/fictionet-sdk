import IpIcmpResponder
import IpReassembly4

/-!
# Causes of originated ICMP errors

The engine's numeric type, code and pointer are joined to the protocol's
semantic cause, including the error detected by the shared option parser.
-/

namespace IpSpec.Interface

open FictionetSpec.Ip

/-- The facts about this host used by the IPv4 error contract. This engine
does not originate Redirects or require additional military security options. -/
def errorContext4 (cfg : Config) : Icmp4ErrorContext :=
  { srcIsBroadcast := fun a => cfg.broadcast4 (natBytes 4 a.toNat) = true
    host := hostAddresses cfg
    supportsProtocol := cfg.upper4
    arrivalNetwork := fun _ => False
    requiredOptionAbsent := fun _ => False }

def OptionProblem (e : Ipv4Error) : Prop :=
  ∃ pointer, e = .optionNoLength pointer ∨ e = .optionBadLength pointer ∨
    e = .optionBadPointer pointer ∨ e = .optionBadFlag pointer ∨ e = .optionNoRoom pointer

theorem framing_error_report (area : List UInt8) (position : Nat) (e : Ipv4Error)
    (error : (frameIpv4Options position area).error = some e) :
    (∃ pointer, e.report = .parameterProblem 0 pointer) ∧ OptionProblem e := by
    cases areaEq : area with
    | nil => rw [areaEq, frameIpv4Options.eq_def] at error; cases error
    | cons t rest =>
      rw [areaEq, frameIpv4Options.eq_def] at error
      dsimp only at error
      by_cases zero : t.toNat = 0
      · simp only [zero, ite_true] at error; cases error
      · simp only [zero, ite_false] at error
        by_cases nop : t.toNat = 1
        · simp only [nop, ite_true] at error
          exact framing_error_report rest (position + 1) e error
        · simp only [nop, ite_false] at error
          cases restEq : rest with
          | nil => rw [restEq] at error; cases error; exact ⟨⟨position, rfl⟩, position, Or.inl rfl⟩
          | cons len data =>
            rw [restEq] at error
            dsimp only at error
            by_cases bad : len.toNat < 2 ∨ len.toNat - 2 > data.length
            · simp only [bad, ite_true] at error
              cases error
              exact ⟨⟨position + 1, rfl⟩, position + 1, Or.inr (Or.inl rfl)⟩
            · simp only [bad, ite_false] at error
              exact framing_error_report (data.drop (len.toNat - 2))
                  (position + len.toNat) e error
termination_by area.length
decreasing_by
  all_goals simp_all only [List.length_cons, List.length_drop]
  all_goals omega

set_option maxHeartbeats 800000 in
theorem option_error_report (position : Nat) (r : RawOption) (e : Ipv4Error)
    (member : e ∈ ipv4OptionErrors position r) :
    (∃ pointer, e.report = .parameterProblem 0 pointer) ∧ OptionProblem e := by
  cases r with
  | single => simp [ipv4OptionErrors] at member
  | tlv t len data =>
    simp only [ipv4OptionErrors] at member
    split_ifs at member <;>
      simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false, false_or] at member
    all_goals aesop (add simp [OptionProblem, Ipv4Error.report])

theorem interpret_error_member (items : List (Nat × RawOption)) (e : Ipv4Error)
    (error : interpretAll items = .error e) :
    ∃ position r, (position, r) ∈ items ∧ e ∈ ipv4OptionErrors position r := by
  induction items with
  | nil => cases error
  | cons item rest ih =>
    obtain ⟨position, r⟩ := item
    simp only [interpretAll] at error
    cases one : interpretIpv4Option position r with
    | error bad =>
      simp only [one] at error
      cases error
      refine ⟨position, r, by simp, ?_⟩
      unfold interpretIpv4Option at one
      cases errors : ipv4OptionErrors position r with
      | nil => rw [errors] at one; cases one
      | cons bad' more =>
        rw [errors] at one
        cases one
        simp
    | ok o =>
      simp only [one] at error
      cases remaining : interpretAll rest with
      | ok os =>
        rw [remaining] at error
        have impossible : (Except.ok ((position, o) :: os) : Except Ipv4Error _) = .error e := error
        cases impossible
      | error bad =>
        simp only [remaining] at error
        cases error
        obtain ⟨p, q, mem, has⟩ := ih remaining
        exact ⟨p, q, List.mem_cons_of_mem _ mem, has⟩

/-- A pointer the engine emits for a bad option is the pointer of an actual
protocol header error, not merely a numeric code that looks plausible. -/
theorem optionsFault4_cause (p : List UInt8) (ok : WellFormed4 p) (pointer : Nat)
    (fault : optionsFault4 p = some pointer) :
    ∃ e, Ipv4HasError p e ∧ e.report = .parameterProblem 0 pointer := by
  have trusted : V4HeaderTrusted p := by
    obtain ⟨len, version, ihl, total, fits, checksum⟩ := ok
    exact ⟨len, version, ihl, by simpa only [v4HeaderLen] using Nat.le_trans total fits, checksum⟩
  unfold optionsFault4 optionFault at fault
  rw [options_area] at fault
  generalize framed : frameIpv4Options 20 (slice p 20 (v4HeaderLen p - 20)) = f at *
  have has (e : Ipv4Error) (opt : Ipv4OptionsError
      (slice p 20 (v4HeaderLen p - 20)) e) (report : e.report = .parameterProblem 0 pointer)
      (allowed : OptionProblem e) :
      ∃ e, Ipv4HasError p e ∧ e.report = .parameterProblem 0 pointer := by
    refine ⟨e, ?_, report⟩
    rcases allowed with ⟨whereAt, rfl | rfl | rfl | rfl | rfl⟩ <;> exact ⟨trusted, opt⟩
  cases err : f.error with
  | some e =>
    obtain ⟨⟨whereAt, report⟩, allowed⟩ := framing_error_report _ _ e (by rw [framed]; exact err)
    simp only [err, Option.map_some, report, Option.some.injEq] at fault
    subst pointer
    exact has e (Or.inl (by rw [framed]; exact err)) report allowed
  | none =>
    cases parsed : interpretAll f.items with
    | ok opts => simp [err, parsed] at fault
    | error e =>
      obtain ⟨position, raw, mem, member⟩ := interpret_error_member f.items e parsed
      obtain ⟨⟨whereAt, report⟩, allowed⟩ := option_error_report position raw e member
      simp only [err, parsed, Option.map_some, report, Option.some.injEq] at fault
      subst pointer
      apply has e (Or.inr (Or.inl ?_)) report allowed
      exact ⟨position, raw, by rw [framed]; exact mem, member⟩

theorem problem4_errorFor (cfg : Config) (p quote : List UInt8) (ok : WellFormed4 p)
    (pointer : Nat) (fault : optionsFault4 p = some pointer) :
    ∃ e, Icmp4ErrorFor (errorContext4 cfg) p (.headerError e)
      (.parameterProblem 0 (BitVec.ofNat 8 pointer) quote) := by
  obtain ⟨e, has, report⟩ := optionsFault4_cause p ok pointer fault
  refine ⟨e, has, ?_⟩
  rw [report]
  exact ⟨quote, rfl⟩

theorem routeFailed4_errorFor (cfg : Config) (p quote : List UInt8)
    (ok : WellFormed4 p) (sound : optionsFault4 p = none)
    (openRoute : routeOpen4 p = true) :
    Icmp4ErrorFor (errorContext4 cfg) p .sourceRouteFailed
      (.destinationUnreachable 5 none quote) := by
  obtain ⟨d, _, meaning, _⟩ := meaning4 p ok sound
  exact ⟨⟨d, meaning, (routeOpen4_iff p ok sound d meaning).mp openRoute⟩, quote, rfl⟩

/-- Link padding is removed before a received packet is retained as an
invoking packet. Its header, addresses and option verdict are unchanged. -/
theorem datagram4_facts (p : List UInt8) (ok : WellFormed4 p) :
    WellFormed4 (datagram4 p) ∧ header4 (datagram4 p) = header4 p ∧
    source4 (datagram4 p) = source4 p ∧ destination4 (datagram4 p) = destination4 p ∧
    v4Protocol (datagram4 p) = v4Protocol p ∧
    v4FragmentOffset (datagram4 p) = v4FragmentOffset p ∧ v4MF (datagram4 p) = v4MF p := by
  obtain ⟨len, version, ihl, total, fits, checksum⟩ := ok
  have size : 20 ≤ v4TotalLength p := by omega
  have byte (i : Nat) (h : i < 20) : byteAt (datagram4 p) i = byteAt p i :=
    byteAt_take p _ i (by omega)
  have ihl' : v4Ihl (datagram4 p) = v4Ihl p := by simp only [v4Ihl, byte 0 (by omega)]
  have tl : v4TotalLength (datagram4 p) = v4TotalLength p := by
    simp only [v4TotalLength, be16_eq, byte 2 (by omega), byte 3 (by omega)]
  have header : header4 (datagram4 p) = header4 p := by
    unfold header4
    rw [ihl']
    simp only [datagram4, List.take_take]
    rw [Nat.min_eq_left total]
  have slice (off n : Nat) (h : off + n ≤ v4TotalLength p) :
      slice (datagram4 p) off n = slice p off n := by
    simp only [FictionetSpec.Ip.slice, datagram4, List.drop_take, List.take_take]
    rw [Nat.min_eq_left (by omega)]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, header, slice 12 4 (by omega),
    slice 16 4 (by omega), ?_, ?_, ?_⟩
  · simp only [datagram4, List.length_take]; omega
  · simpa only [byte 0 (by omega)] using version
  · rw [ihl']; exact ihl
  · rw [ihl', tl]; exact total
  · rw [tl]
    simp only [datagram4, List.length_take]; omega
  · simpa only [header] using checksum
  · exact byte 9 (by omega)
  · simp only [v4FragmentOffset, be16_eq, byte 6 (by omega), byte 7 (by omega)]
  · simp only [v4MF, byte 6 (by omega)]

theorem datagram4_checks (cfg : Config) (p : List UInt8) (b : LinkCast) (ok : WellFormed4 p) :
    optionsFault4 (datagram4 p) = optionsFault4 p ∧
    routeOpen4 (datagram4 p) = routeOpen4 p ∧
    (Addressed4 cfg (datagram4 p) b ↔ Addressed4 cfg p b) := by
  obtain ⟨_, header, source, dest, _⟩ := datagram4_facts p ok
  exact ⟨by simp only [optionsFault4, optionFault, header],
    by simp only [routeOpen4, header], by simp only [Addressed4, source, dest]⟩

theorem unreachable4_errorFor (cfg : Config) (p quote : List UInt8) (b : LinkCast)
    (ok : WellFormed4 p) (addressed : Addressed4 cfg p b) (clean : Clean4 p)
    (initial : v4FragmentOffset p = 0) (notIcmp : v4Protocol p ≠ 1)
    (unsupported : cfg.upper4 (v4Protocol p) = false) :
    Icmp4ErrorFor (errorContext4 cfg) (datagram4 p) .protocolUnreachable
      (.destinationUnreachable 2 none quote) := by
  obtain ⟨ok', _, _, _, proto, offset, _⟩ := datagram4_facts p ok
  obtain ⟨options, route, addresses⟩ := datagram4_checks cfg p b ok
  have clean' : Clean4 (datagram4 p) := by simp only [Clean4, options, route]; exact clean
  have host := hostDelivery4_accept cfg (datagram4 p) b ok' (addresses.mpr addressed) clean'
  obtain ⟨d, meaning, accepted⟩ := host
  have initial' : d.header.fragmentOffset = 0 := by
    simp only [ipv4Meaning] at meaning
    split at meaning
    · split at meaning
      · cases meaning
        simp only [offset, initial]; rfl
      · cases meaning
    · cases meaning
  exact ⟨⟨d, meaning, accepted, initial'⟩, by simpa only [proto] using notIcmp,
    by simpa only [errorContext4, proto] using unsupported, quote, rfl⟩

theorem port4_errorFor (cfg : Config) (p quote : List UInt8) (b : LinkCast)
    (ok : WellFormed4 p) (addressed : Addressed4 cfg p b) (clean : Clean4 p)
    (initial : v4FragmentOffset p = 0)
    (supported : cfg.upper4 (v4Protocol p) = true) :
    Icmp4ErrorFor (errorContext4 cfg) (datagram4 p) .portUnreachable
      (.destinationUnreachable 3 none quote) := by
  obtain ⟨ok', _, _, _, proto, offset, _⟩ := datagram4_facts p ok
  obtain ⟨options, route, addresses⟩ := datagram4_checks cfg p b ok
  have clean' : Clean4 (datagram4 p) := by simp only [Clean4, options, route]; exact clean
  obtain ⟨d, meaning, accepted⟩ :=
    hostDelivery4_accept cfg (datagram4 p) b ok' (addresses.mpr addressed) clean'
  have initial' : d.header.fragmentOffset = 0 := by
    simp only [ipv4Meaning] at meaning
    split at meaning
    · split at meaning
      · cases meaning
        simp only [offset, initial]; rfl
      · cases meaning
    · cases meaning
  exact ⟨⟨d, meaning, accepted, initial'⟩,
    by simpa only [errorContext4, proto] using supported, quote, rfl⟩

/-- A complete processed datagram may have arrived in fragments. An error
can quote its received first fragment, whose More Fragments bit is still set.
The quoted packet remains addressed to the host and has offset zero. -/
theorem first_fragment_error (host : Ipv4HostConfig) (d : Ipv4Datagram) (p : Bytes)
    (meaning : ipv4Meaning p = some d) (accepted : Ipv4HostAccepts host true d)
    (zero : d.header.fragmentOffset = 0) (protocol : v4Protocol p ≠ 1)
    (unsupported : (fun _ : Nat => false) (v4Protocol p) = false) (quote : Bytes) :
    Icmp4ErrorFor
      { srcIsBroadcast := fun _ => False, host := host, supportsProtocol := fun _ => false,
        arrivalNetwork := fun _ => False, requiredOptionAbsent := fun _ => False }
      p .protocolUnreachable (.destinationUnreachable 2 none quote) :=
  ⟨⟨d, meaning, accepted, zero⟩, protocol, unsupported, quote, rfl⟩

theorem port6_errorFor (cfg : Ipv6Config) (inv quote : List UInt8) :
    Icmp6ErrorFor cfg inv .portUnreachable
      (.destinationUnreachable 4 quote) := ⟨quote, rfl⟩

theorem timeout4_errorFor (cfg : Config) (inv quote : List UInt8)
    (initial : v4FragmentOffset inv = 0) (more : v4MF inv = true) :
    Icmp4ErrorFor (errorContext4 cfg) inv .reassemblyTimeout (.timeExceeded 1 quote) :=
  ⟨initial, more, quote, rfl⟩

/-- The offset-zero header saved by the actual reassembly supplies the
fragment cause, including MF, when its finite timer expires. -/
theorem held_timeout4_errorFor (cfg : Config) {k : Key} {r : Reassembly}
    {packets : List (Nat × Bytes)} (held : Reassembly4.Held k r packets)
    (z : Zero) (zero : r.zero = some z) (quote : Bytes) :
    Icmp4ErrorFor (errorContext4 cfg) z.invoking .reassemblyTimeout (.timeExceeded 1 quote) := by
  obtain ⟨tp, _, wellFormed, _, initial, more, invoking⟩ := Reassembly4.zero_invoking held zero
  obtain ⟨_, _, _, _, _, offset, mf⟩ := datagram4_facts tp.2 wellFormed
  rw [invoking]
  exact timeout4_errorFor cfg _ quote (offset.trans initial) (mf.trans more)

/-- The actual numeric Parameter Problem report queued by Receive4.badOption
has a protocol cause for every message ErrorAction is allowed to originate. -/
theorem badOption_action_errorFor (cfg : Config) (s : Machine) (p : Bytes) (pointer : Nat)
    (ok : WellFormed4 p) (fault : optionsFault4 p = some pointer)
    {effect : IcmpEffect} (action : ErrorAction cfg s (problem4 (datagram4 p) pointer) effect) :
    ∀ o ∈ effect.outgoing, ∃ cause message,
      o.message = .v4 message ∧
      Icmp4ErrorFor (errorContext4 cfg) (datagram4 p) cause message := by
  have wf := (datagram4_facts p ok).1
  have fault' : optionsFault4 (datagram4 p) = some pointer := by
    rw [(datagram4_checks cfg p .unicast ok).1, fault]
  cases action with
  | send source quote sourceValid enabled credit quoted bounded =>
    intro o member
    have same : o = ⟨source, source4 (datagram4 p), 0, s.ttl, [],
        errorMessage (problem4 (datagram4 p) pointer) quote, true⟩ := by simpa [problem4] using member
    obtain ⟨e, has⟩ := problem4_errorFor cfg (datagram4 p) quote wf pointer fault'
    refine ⟨.headerError e, .parameterProblem 0 (BitVec.ofNat 8 pointer) quote, ?_, has⟩
    rw [same]
    rfl
  | limited => intro o member; cases member
  | disabled => intro o member; cases member
  | noSource => intro o member; cases member

theorem routeFailed_action_errorFor (cfg : Config) (s : Machine) (p : Bytes)
    (ok : WellFormed4 p) (sound : optionsFault4 p = none) (openRoute : routeOpen4 p = true)
    {effect : IcmpEffect} (action : ErrorAction cfg s (routeFailed4 (datagram4 p)) effect) :
    ∀ o ∈ effect.outgoing, ∃ message,
      o.message = .v4 message ∧
      Icmp4ErrorFor (errorContext4 cfg) (datagram4 p) .sourceRouteFailed message := by
  have wf := (datagram4_facts p ok).1
  obtain ⟨options, route, _⟩ := datagram4_checks cfg p .unicast ok
  have sound' : optionsFault4 (datagram4 p) = none := options.trans sound
  have open' : routeOpen4 (datagram4 p) = true := route.trans openRoute
  cases action with
  | send source quote sourceValid enabled credit quoted bounded =>
    intro o member
    have same : o = ⟨source, source4 (datagram4 p), 0, s.ttl, [],
        errorMessage (routeFailed4 (datagram4 p)) quote, true⟩ := by simpa [routeFailed4] using member
    refine ⟨.destinationUnreachable 5 none quote, ?_,
      routeFailed4_errorFor cfg (datagram4 p) quote wf sound' open'⟩
    rw [same]
    rfl
  | limited => intro o member; cases member
  | disabled => intro o member; cases member
  | noSource => intro o member; cases member

theorem port6_action_errorFor (cfg : Config) (s : Machine) (p : Bytes)
    {effect : IcmpEffect} (action : ErrorAction cfg s ⟨true, 1, 4, 0, p⟩ effect)
    (protocol : Ipv6Config) :
    ∀ o ∈ effect.outgoing, ∃ message,
      o.message = .v6 message ∧ Icmp6ErrorFor protocol p .portUnreachable message := by
  cases action with
  | send source quote sourceValid enabled credit quoted bounded =>
    intro o member
    have same : o = ⟨source, source6 p, 0, s.hopLimit, [],
        errorMessage ⟨true, 1, 4, 0, p⟩ quote, false⟩ := by simpa using member
    refine ⟨.destinationUnreachable 4 quote, ?_, port6_errorFor protocol p quote⟩
    rw [same]
    rfl
  | limited => intro o member; cases member
  | disabled => intro o member; cases member
  | noSource => intro o member; cases member

#print axioms optionsFault4_cause
#print axioms problem4_errorFor
#print axioms port6_errorFor
#print axioms badOption_action_errorFor
#print axioms routeFailed_action_errorFor
#print axioms port6_action_errorFor

end IpSpec.Interface
