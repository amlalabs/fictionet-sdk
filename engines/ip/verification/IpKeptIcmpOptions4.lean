import IpSendOptions4
import IpEchoOrigin4
import IpEchoRebuiltContext4
import IpIcmpEncodable
import IpProgress
import IpKeptSlots

/-!
# The queued ICMP messages keep a sendable option area

The fact `Kept.icmpOptions4` (`IpGood.lean`) states of the spec machine:
every queued ICMP message has at most 40 octets of options, and an IPv4 one
has an option area a sender may send (no option error, no Security option,
RFC 791 3.1) and fits a 65,535-octet datagram with any encoding (RFC 791 3.1,
Total Length). Only `IcmpAction.echo4` (`echoOptions4`, RFC 1122 3.2.2.6) and
`ErrorAction.send` (no options) queue an IPv4 message; an Echo Reply reflects
the options of a received header, which passed the receive checks when it
arrived or when its offset-zero fragment was stored (`Kept.zero4`).
-/

namespace IpSpec

open FictionetSpec.Ip
open Interface (start)

/-- An option area zero padded to the 32-bit boundary IHL counts (RFC 791
3.1: "The padding is zero"), as `paddedOptions4` pads a send's options. -/
def optionArea4 (A : List UInt8) : List UInt8 :=
  A ++ List.replicate (4 * ((A.length + 3) / 4) - A.length) 0

/-- What `Kept.icmpOptions4` says of one queued message. -/
def IcmpOptionsOk (o : IcmpOutgoing) : Prop :=
  o.options.length ≤ 40 ∧ (o.ipv6 = false →
    (∀ e, ¬ FictionetSpec.Ip.Ipv4OptionsError (optionArea4 o.options) e true) ∧
    SecurityOk (optionArea4 o.options) ∧
    ∀ payload, IcmpEncoded o payload →
      20 + 4 * ((o.options.length + 3) / 4) + payload.length ≤ 65535)

/-- What `Kept.icmpOptions4` says of a machine. -/
def IcmpOptions4 (m : Machine) : Prop := ∀ o ∈ m.icmpTransmitted, IcmpOptionsOk o

/-- The facts about stored IPv4 offset-zero headers this proof reads, from
`Kept.zeroStored` and `Kept.zero4`. -/
def StoredHeaders4 (m : Machine) : Prop :=
  ∀ e ∈ m.slots, ∀ z, e.2.zero = some z → ∀ a b c d, e.1 = .v4 a b c d →
    20 ≤ z.header.length ∧ z.header = header4 z.invoking ∧
      z.header.length = v4Ihl z.header * 4 ∧ optionsFault4 z.header = none

namespace IcmpOptionsProof

/-- The receive checks needed by the existing Echo option lemmas. -/
structure Header (h : List UInt8) : Prop where
  long : 20 ≤ h.length
  exactLength : h.length = v4Ihl h * 4
  accepted : optionFault h.length (h.drop 20) 20 = none
  sourceLength : (source4 h).length = 4
  destinationLength : (destination4 h).length = 4

theorem received_header {p : List UInt8} (ok : WellFormed4 p) (clean : Clean4 p) :
    Header (header4 p) := by
  obtain ⟨long, version, ihl, total, fits, checksum⟩ := ok
  have len : (header4 p).length = v4Ihl p * 4 := by
    simp only [header4, List.length_take]; omega
  have same : v4Ihl (header4 p) = v4Ihl p := by
    change byteAt (p.take (v4Ihl p * 4)) 0 % 16 = byteAt p 0 % 16
    rw [Reassembly4.byteAt_take p _ 0 (by omega)]
  refine ⟨by omega, by rw [len, same], ?_, ?_, ?_⟩
  · rw [len]; exact clean.1
  · simp only [source4, slice, List.length_take, List.length_drop]; omega
  · simp only [destination4, slice, List.length_take, List.length_drop]; omega

/-- A stored IPv4 offset-zero header passed the receive checks (`Kept.zero4`). -/
theorem stored_header {h : List UInt8} (long : 20 ≤ h.length) (exact : h.length = v4Ihl h * 4)
    (accepted : optionsFault4 h = none) : Header h := by
  have whole : header4 h = h := by
    unfold header4
    rw [← exact, List.take_length]
  refine ⟨long, exact, ?_, ?_, ?_⟩
  · unfold optionsFault4 at accepted
    rw [whole, ← exact] at accepted
    exact accepted
  · simp only [source4, slice, List.length_take, List.length_drop]; omega
  · simp only [destination4, slice, List.length_take, List.length_drop]; omega

theorem rebuilt_header {p : List UInt8} (h : Header (header4 p))
    (n code : Nat) : Header (reassembledEcn4 (header4 p) n code) := by
  obtain ⟨len, ihl, src, dst, opts⟩ := Interface.reassembled4_context_parts p n code
  exact ⟨by rw [len]; exact h.long, by rw [len, ihl]; exact h.exactLength,
    by rw [len, opts]; exact h.accepted, by rw [src]; exact h.sourceLength,
    by rw [dst]; exact h.destinationLength⟩

def Origin (c : Control) : Prop :=
  c.ipv6 = false → ∀ source, c.specDest = some source →
    source.length = 4 ∧ c.source.length = 4 ∧
    ∃ header receivedAt, Header header ∧
      c.header = stampHeader4 receivedAt (some source) header

def Controls (s : Machine) : Prop := ∀ c ∈ s.controls, Origin c

theorem controls_same {s s' : Machine} (same : s'.controls = s.controls)
    (h : Controls s) : Controls s' := by
  intro c mem; exact h c (same ▸ mem)

theorem controls_empty {s : Machine} (empty : s.controls = []) : Controls s := by
  intro c mem; rw [empty] at mem; cases mem

theorem dispatch4_controls {cfg : Config} (valid : cfg.Valid)
    {h payload : List UInt8} {fr rp : Bool} {inv : List UInt8} {s s' : Machine}
    (dispatch : Dispatch4 cfg h payload fr rp inv s s') (header : Header h)
    (controls : Controls s) : Controls s' := by
  cases dispatch with
  | icmp spec protocol specific accepted =>
    intro c mem
    rcases List.mem_append.mp mem with old | new
    · exact controls c old
    · have eq := List.mem_singleton.mp new
      subst c
      intro family source chosen
      change spec = some source at chosen
      subst spec
      refine ⟨Interface.specific4_length cfg valid _ source header.destinationLength specific,
        ?_, h, s.now, header, rfl⟩
      change (source4 (stampHeader4 s.now (some source) h)).length = 4
      rw [(Interface.stamp_addresses s.now _ h header.long).1]
      exact header.sourceLength
  | unknown =>
    apply controls_same (s := s) _ controls
    exact controls_report ..
  | _ => exact controls_same rfl controls

theorem receive4_controls {cfg : Config} (valid : cfg.Valid) {s s' : Machine}
    {p : List UInt8} {b : LinkCast} (receive : Receive4 cfg s p b s')
    (stored : StoredHeaders4 s) (controls : Controls s) : Controls s' := by
  cases receive with
  | whole s1 after p b ok addressed clean unfragmented flush dispatch =>
    apply dispatch4_controls valid dispatch (received_header ok clean)
    rcases flush with eq | ⟨_, eq⟩ <;> subst s1
    · exact controls
    · exact controls_same rfl controls
  | finish after p b g n z out code ok addressed clean fragmented shape fits room ends done sized
      assembled ecn dispatch =>
    -- The offset-zero header is the arriving fragment's, or one stored earlier.
    obtain ⟨same, header⟩ : z.header = header4 z.invoking ∧ Header z.header := by
      rcases accumulate_zero done.2.2 with fresh | ⟨r, found, held⟩
      · unfold zeroIf4 at fresh
        split at fresh
        · cases fresh
          exact ⟨((zero4_ok cfg b ok clean).2.2.1 _ _ _ _ rfl).1, received_header ok clean⟩
        · cases fresh
      · obtain ⟨e0, mem, key, value⟩ := lookup_mem found
        obtain ⟨long, pre, exact, accepted⟩ :=
          stored e0 mem z (by rw [value]; exact held) _ _ _ _ key
        exact ⟨pre, stored_header long exact accepted⟩
    apply dispatch4_controls valid dispatch
    · rw [same] at header ⊢
      exact rebuilt_header header n code
    · exact controls_same rfl controls
  | _ => first
    | exact controls_same rfl controls
    | simpa only [Controls, Machine.drop, controls_report] using controls

theorem dispatch6_controls {cfg p limit protocol position fragmented linkGroup}
    {s s' : Machine} (dispatch : Dispatch6 cfg p limit protocol position fragmented linkGroup s s')
    (controls : Controls s) : Controls s' := by
  cases dispatch with
  | icmp =>
    intro c mem
    rcases List.mem_append.mp mem with old | new
    · exact controls c old
    · have eq := List.mem_singleton.mp new
      subst c
      intro family; cases family
  | _ => exact controls_same rfl controls

theorem receive6_controls {cfg : Config} {s s' : Machine} {p : List UInt8}
    {limit nh position field : Nat} {first lm fragmented : Bool}
    (receive : Receive6 cfg s p limit nh position field first lm fragmented s')
    (controls : Controls s) : Controls s' := by
  induction receive with
  | upper => rename_i dispatch; exact dispatch6_controls dispatch controls
  | atomic => rename_i ih; exact ih controls
  | finish => rename_i ih; exact ih (controls_same rfl controls)
  | _ => first
    | exact controls_same rfl controls
    | simpa only [Controls, Machine.drop, controls_report] using controls

/-- The body of each IPv4 message the engine originates. -/
def body4 : Icmp4Message → List UInt8
  | .echoReply _ _ _ data => data
  | .destinationUnreachable _ _ quote | .timeExceeded _ quote | .parameterProblem _ _ quote => quote
  | _ => []

theorem decoded_length {payload : List UInt8} {message : Icmp4Message}
    (long : 8 ≤ payload.length) (decoded : icmp4Message payload = message)
    (queued : Interface.Queued (.v4 message)) :
    payload.length = 8 + (body4 message).length := by
  have kind := congrArg Interface.kind4 decoded
  rw [Interface.kind4_of] at kind
  have body : body4 message = payload.drop 8 := by
    cases message <;> simp only [Interface.Queued] at queued
    all_goals simp only [Interface.kind4] at kind
    all_goals simp only [icmp4Message, kind] at decoded
    all_goals first
      | exact (Icmp4Message.echoReply.inj decoded).2.2.2.symm
      | exact (Icmp4Message.destinationUnreachable.inj decoded).2.2.symm
      | exact (Icmp4Message.timeExceeded.inj decoded).2.symm
      | exact (Icmp4Message.parameterProblem.inj decoded).2.2.symm
  rw [body, List.length_drop]
  omega

theorem echo_good (cfg : Config) (s : Machine) (c : Control) (source : List UInt8)
    (id sq : BitVec 16) (data : List UInt8) (origin : Origin c)
    (family : c.ipv6 = false) (specific : c.specDest = some source) :
    IcmpOptionsOk (echoReply4 cfg s c source id sq data) := by
  obtain ⟨sourceLength, peerLength, header, receivedAt, checked, context⟩ :=
    origin family source specific
  have budget := Interface.echoOptions4_received_budget s c source header receivedAt sourceLength
    checked.long checked.exactLength checked.accepted context
  refine ⟨budget, fun _ => ⟨Interface.echo_options_sender_valid s c source header receivedAt
    sourceLength peerLength checked.long checked.exactLength checked.accepted context _, ?_, ?_⟩⟩
  · have security := Interface.echo_options_no_security s c source header receivedAt sourceLength
      peerLength checked.long checked.exactLength checked.accepted context
      (4 * (((echoOptions4 s c source).length + 3) / 4) - (echoOptions4 s c source).length)
    intro option mem
    have clear := security option mem
    cases option with
    | security => exact False.elim clear
    | other kind bytes =>
      by_cases same : kind = 130
      · subst kind; exact False.elim clear
      · simp [same]
    | _ => trivial
  · intro payload encoded
    have length := decoded_length encoded.1 encoded.2.1 (by trivial)
    change payload.length = 8 + (data.take
      (65535 - (20 + 4 * (((echoOptions4 s c source).length + 3) / 4) + 8))).length at length
    change 20 + 4 * (((echoOptions4 s c source).length + 3) / 4) + payload.length ≤ 65535
    simp only [List.length_take] at length
    omega

theorem error_good (r : Report) (source : List UInt8) (hop : Nat) (quote : List UInt8)
    (bounded : if r.ipv6 then True else 20 + 8 + quote.length ≤ 65535) :
    IcmpOptionsOk ⟨source, if r.ipv6 then source6 r.invoking else source4 r.invoking,
      0, hop, [], errorMessage r quote, !r.ipv6⟩ := by
  refine ⟨by simp, fun family => ?_⟩
  have v4 : r.ipv6 = false := by
    cases h : r.ipv6 with
    | false => rfl
    | true => simp [IcmpOutgoing.ipv6, errorMessage, h] at family
  obtain ⟨message, meaning, queued, body⟩ : ∃ message, errorMessage r quote = .v4 message ∧
      Interface.Queued (.v4 message) ∧ body4 message = quote := by
    simp only [errorMessage, v4, Bool.false_eq_true, ite_false]
    split <;> exact ⟨_, rfl, trivial, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro e
    simp [optionArea4, Ipv4OptionsError, frameIpv4Options]
  · simp [SecurityOk, optionArea4, frameIpv4Options]
  · intro payload encoded
    have decoded := encoded.2.1
    rw [meaning] at decoded
    have length := decoded_length encoded.1 decoded queued
    rw [body] at length
    simp only [v4, Bool.false_eq_true, ite_false] at bounded
    simp only [List.length_nil, Nat.reduceAdd, Nat.reduceDiv, Nat.mul_zero, Nat.add_zero]
    omega

theorem action_good {cfg : Config} {s : Machine} {c : Control} {effect : IcmpEffect}
    (action : IcmpAction cfg s c effect) (origin : Origin c) :
    ∀ o ∈ effect.outgoing, IcmpOptionsOk o := by
  intro o mem
  cases action with
  | echo4 code id sq data source family message specific replyable =>
    have eq := List.mem_singleton.mp mem
    subst o
    exact echo_good cfg s c source id sq data origin family specific
  | echo6 =>
    have eq := List.mem_singleton.mp mem
    subst o
    exact ⟨by simp [echoReply6], fun family => by cases family⟩
  | error4 => simp [reportReceived] at mem; split at mem <;> simp at mem
  | error6 => simp [reportReceived] at mem; split at mem <;> simp at mem
  | _ => simp at mem

theorem error_action_good {cfg : Config} {s : Machine} {r : Report} {effect : IcmpEffect}
    (action : ErrorAction cfg s r effect) : ∀ o ∈ effect.outgoing, IcmpOptionsOk o := by
  intro o mem
  cases action with
  | send source quote sourceValid enabled credit quoted bounded =>
    have eq := List.mem_singleton.mp mem
    subst o
    exact error_good r source _ quote bounded
  | _ => simp at mem

theorem drain_keeps {cfg : Config} {s s' : Machine} (drain : IcmpDrain cfg s s')
    (controls : Controls s) (h : IcmpOptions4 s) : IcmpOptions4 s' := by
  induction drain with
  | done => exact h
  | control s after c rest effect head action drain ih =>
    apply ih
    · intro c' mem
      exact controls c' (by rw [head]; exact List.mem_cons_of_mem _ mem)
    · intro o mem
      rcases List.mem_append.mp mem with old | new
      · exact h o old
      · exact action_good action (controls c (by rw [head]; exact List.mem_cons_self)) o new
  | error s after r rest effect head action drain ih =>
    apply ih controls
    intro o mem
    rcases List.mem_append.mp mem with old | new
    · exact h o old
    · exact error_action_good action o new

theorem queue_same {s s' : Machine} (same : s'.icmpTransmitted = s.icmpTransmitted)
    (h : IcmpOptions4 s) : IcmpOptions4 s' := by
  intro o mem; exact h o (same ▸ mem)

theorem queue_tail {s s' : Machine} {o : IcmpOutgoing} {rest : List IcmpOutgoing}
    (head : s.icmpTransmitted = o :: rest) (tail : s'.icmpTransmitted = rest)
    (h : IcmpOptions4 s) : IcmpOptions4 s' := by
  intro x mem
  exact h x (by rw [head]; exact List.mem_cons_of_mem _ (tail ▸ mem))

theorem transition_keeps {cfg : Config} (valid : cfg.Valid) {s s' : Machine} {msg : Message}
    (idle : s.controls = [] ∧ s.errors = []) (stored : StoredHeaders4 s) (step : Transition cfg s msg s')
    (h : IcmpOptions4 s) : IcmpOptions4 s' := by
  have controls := controls_empty idle.1
  cases step with
  | packet4 _ _ _ _ receive handled =>
    exact drain_keeps handled (receive4_controls valid receive stored controls)
      (queue_same (Interface.receive4_grows receive).1 h)
  | packet6 _ _ _ _ _ _ receive handled =>
    exact drain_keeps handled (receive6_controls receive controls)
      (queue_same (Interface.receive6_grows receive).1 h)
  | tick _ _ _ handled =>
    exact drain_keeps handled (controls_same rfl controls) (queue_same rfl h)
  | portUnreachable4 _ _ _ d i _ _ handled =>
    apply drain_keeps handled
    · apply controls_same (s := s) _ controls
      simp only [controls_report, Machine.forgetDelivery]
    · apply queue_same (s := s) _ h
      simp [Machine.report, Machine.forgetDelivery]; split <;> rfl
  | portUnreachable6 _ _ _ d i _ _ handled =>
    apply drain_keeps handled
    · apply controls_same (s := s) _ controls
      simp only [controls_report, Machine.forgetDelivery]
    · apply queue_same (s := s) _ h
      simp [Machine.report, Machine.forgetDelivery]; split <;> rfl
  | emitIcmp4 _ rest _ _ _ _ head => exact queue_tail head rfl h
  | emitIcmp4Fragments _ rest _ _ _ _ _ head => exact queue_tail head rfl h
  | emitIcmp6 _ rest _ _ _ _ head => exact queue_tail head rfl h
  | emitIcmp6Fragments _ rest _ _ _ _ _ head => exact queue_tail head rfl h
  | emitIcmpNoRoute _ rest _ head => exact queue_tail head rfl h
  | emitIcmpTooMany _ rest _ _ _ head => exact queue_tail head rfl h
  | emitIcmpTooLarge _ rest _ _ _ head => exact queue_tail head rfl h
  | _ => exact queue_same rfl h

end IcmpOptionsProof

theorem icmpOptions4_start (cfg : Config) (now : Nat) : IcmpOptions4 (start cfg now) := by
  intro o mem
  simp [start] at mem

theorem admitted_icmpOptions4 {cfg : Config} (valid : cfg.Valid) {m m' : Machine} {msg : Message}
    (idle : m.controls = [] ∧ m.errors = []) (stored : StoredHeaders4 m) (a : Admitted cfg m msg m')
    (h : IcmpOptions4 m) : IcmpOptions4 m' := by
  cases a with
  | accept action room => exact IcmpOptionsProof.transition_keeps valid idle stored action h
  | congested => exact h

end IpSpec

#print axioms IpSpec.icmpOptions4_start
#print axioms IpSpec.admitted_icmpOptions4
