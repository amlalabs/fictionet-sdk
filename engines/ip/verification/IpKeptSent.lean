import IpKeptIcmpOptions4

/-!
# The sent history keeps only what a quote can cover

`Machine.record` keeps `p.take (quoteRoom ipv6)` of every packet it adds, the
tick and the expiry only filter the history, and no other step touches it.
So every kept sent packet is no longer than its family's quote room (RFC 1812
4.3.2.3 for IPv4, RFC 4443 2.4(c) for IPv6): the fact `Kept.sentLength`
(`IpGood.lean`) states of the spec machine.
-/

namespace IpSpec

open Interface (start)
open FictionetSpec.Ip (v4Ihl)

/-- What `Kept.sentLength` says of a machine. -/
def SentLength (m : Machine) : Prop := ∀ p ∈ m.sent, p.bytes.length ≤ quoteRoom p.ipv6

/-- A packet in the history after `record` was there before, or is one of the
recorded packets cut to the quote room, in the recorded family. -/
theorem Machine.record_mem {cfg : Config} {s : Machine} {ipv6 : Bool}
    {packets : List (List UInt8)} {p : SentPacket} (mem : p ∈ s.record cfg ipv6 packets) :
    p ∈ s.sent ∨ (p.ipv6 = ipv6 ∧ ∃ q ∈ packets, p.bytes = q.take (quoteRoom ipv6)) := by
  unfold Machine.record keepNewest at mem
  by_cases on : (if ipv6 then cfg.discover6 else cfg.discover4) = true
  · rw [ite_eq_left on] at mem
    rcases List.mem_append.mp (List.mem_of_mem_drop mem) with old | new
    · exact Or.inl old
    · obtain ⟨q, qMem, eq⟩ := List.mem_map.mp new
      subst eq
      exact Or.inr ⟨rfl, q, qMem, rfl⟩
  · rw [ite_eq_right on] at mem
    exact Or.inl mem

theorem Machine.report_sent (s : Machine) (allowed : Bool) (r : Report) :
    (s.report allowed r).sent = s.sent := by
  unfold Machine.report; split <;> rfl

theorem dispatch4_sent {cfg h payload fr rp inv} {s s' : Machine}
    (h : Dispatch4 cfg h payload fr rp inv s s') : s'.sent = s.sent := by
  cases h <;> first
  | rfl
  | (simp only [Machine.report, Machine.drop]; split <;> rfl)

theorem dispatch6_sent {cfg p limit protocol position fr lm} {s s' : Machine}
    (h : Dispatch6 cfg p limit protocol position fr lm s s') : s'.sent = s.sent := by
  cases h <;> rfl

theorem receive4_sent {cfg : Config} {s s' : Machine} {p : List UInt8} {b : LinkCast}
    (h : Receive4 cfg s p b s') : s'.sent = s.sent := by
  cases h with
  | whole =>
      rename_i dispatch
      rcases ‹_ = _ ∨ (_ ∧ _ = _)› with eq | ⟨_, eq⟩ <;>
        subst eq <;> exact (dispatch4_sent dispatch).trans rfl
  | finish =>
      rename_i dispatch
      exact (dispatch4_sent dispatch).trans rfl
  | badOption | sourceRouteFailed =>
      simp only [Machine.report, Machine.drop]; split <;> rfl
  | _ => rfl

theorem receive6_sent {cfg : Config} {s s' : Machine} {p : List UInt8}
    {limit nh position field : Nat} {first lm fr : Bool}
    (h : Receive6 cfg s p limit nh position field first lm fr s') : s'.sent = s.sent := by
  induction h with
  | upper => exact dispatch6_sent (by assumption)
  | atomic | finish => assumption
  | problem | unaligned | tooLong | headless =>
      simp only [Machine.report, Machine.drop]; split <;> rfl
  | _ => rfl

theorem icmpDrain_sent {cfg : Config} {s after : Machine} (h : IcmpDrain cfg s after) :
    after.sent = s.sent := by
  induction h with
  | done => rfl
  | control _ _ _ _ _ _ _ _ ih => exact ih
  | error _ _ _ _ _ _ _ _ ih => exact ih

theorem record_sentLength (cfg : Config) (s : Machine) (ipv6 : Bool)
    (packets : List (List UInt8)) (old : SentLength s) :
    ∀ p ∈ s.record cfg ipv6 packets, p.bytes.length ≤ quoteRoom p.ipv6 := by
  intro p mem
  rcases Machine.record_mem mem with mem | ⟨family, q, -, eq⟩
  · exact old p mem
  · rw [eq, family, List.length_take]
    exact Nat.min_le_left _ _

theorem transition_sentLength {cfg : Config} {s after : Machine} {msg : Message}
    (h : Transition cfg s msg after) (old : SentLength s) : SentLength after := by
  cases h with
  | packet4 =>
      rename_i middle p b receive handled
      unfold SentLength
      rw [icmpDrain_sent handled, receive4_sent receive]
      exact old
  | packet6 =>
      rename_i middle p lm ok addressed receive handled
      unfold SentLength
      rw [icmpDrain_sent handled, receive6_sent receive]
      exact old
  | tick =>
      unfold SentLength
      rw [icmpDrain_sent ‹IcmpDrain _ _ _›, Machine.tick_eq]
      intro p mem
      exact old p (List.mem_of_mem_filter mem)
  | tickFull =>
      unfold SentLength
      rw [Machine.expire_eq]
      intro p mem
      exact old p (List.mem_of_mem_filter mem)
  | portUnreachable4 | portUnreachable6 =>
      unfold SentLength
      rw [icmpDrain_sent ‹IcmpDrain _ _ _›, Machine.report_sent]
      exact old
  | send4 | send6 | emitIcmp4 | emitIcmp4Fragments | emitIcmp6 | emitIcmp6Fragments
    | probe4 | probe6 | sendFragments4 | sendFragments6 =>
      exact record_sentLength _ _ _ _ old
  | _ => exact old

theorem admitted_sentLength {cfg : Config} {s after : Machine} {msg : Message}
    (h : Admitted cfg s msg after) (old : SentLength s) : SentLength after := by
  cases h with
  | accept action => exact transition_sentLength action old
  | congested => exact old

theorem sentLength_start (cfg : Config) (now : Nat) : SentLength (start cfg now) := by
  simp [SentLength, Interface.start]

/-! ## The option area of a kept IPv4 packet sent whole -/

/-- What `Kept.sentOptions4` says of the kept octets of one IPv4 sent packet:
the header is inside them, and its option area breaks no sender rule and
carries only assigned Security levels (RFC 791 3.1). -/
def SentOptions4Ok (b : List UInt8) : Prop :=
  20 ≤ v4Ihl b * 4 ∧ v4Ihl b * 4 ≤ b.length ∧
  (∀ e, ¬ FictionetSpec.Ip.Ipv4OptionsError ((header4 b).drop 20) e true) ∧
  SecurityOk ((header4 b).drop 20)

/-- A datagram sent whole (`Emits4`) whose options meet `SendOptions4` keeps,
cut to the quote room, a header whose option area is the wire area. The
header is at most 60 octets (RFC 791 3.1, IHL is 4 bits), well inside the 548
octets `record` keeps. -/
theorem emits4_sentOptions {s : Machine} {req : Send} {bytes : List UInt8}
    (emits : Emits4 s req bytes) (small : req.options.length ≤ 40) (ok : SendOptions4 s req) :
    SentOptions4Ok (bytes.take (quoteRoom false)) := by
  obtain ⟨len, first, -, -, -, -, -, -, -, -, -, -, area, -, -, -⟩ := emits
  have room : quoteRoom false = 548 := rfl
  have ihl : v4Ihl (bytes.take (quoteRoom false)) = 5 + (req.options.length + 3) / 4 := by
    unfold v4Ihl
    rw [room, Reassembly4.byteAt_take _ _ 0 (by omega), first]
    omega
  have header : header4 (bytes.take (quoteRoom false)) =
      bytes.take (20 + 4 * ((req.options.length + 3) / 4)) := by
    unfold header4
    rw [ihl, room, List.take_take]
    congr 1
    omega
  have wire : (header4 (bytes.take (quoteRoom false))).drop 20 = wireOptions4 s req := by
    rw [header, List.drop_take, ← area]
    rfl
  refine ⟨by rw [ihl]; omega, ?_, ?_, ?_⟩
  · rw [ihl, List.length_take, room]
    omega
  · rw [wire]; exact ok.2.1
  · rw [wire]; exact ok.2.2

/-- `Transition.send4` keeps a sendable option area. -/
theorem send4_sentOptions {cfg : Config} {s : Machine} {req : Send} {bytes : List UInt8}
    (ok : Sendable4 cfg s req) (emits : Emits4 s req bytes) :
    SentOptions4Ok (bytes.take (quoteRoom false)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, small, options, -⟩ := ok
  exact emits4_sentOptions emits small options

/-- `Transition.probe4` keeps a sendable option area: a probe is a send at
the probed size (`ProbeSendable`), and its wire area reads only the clock. -/
theorem probe4_sentOptions {cfg : Config} {s : Machine} {req : Send} {mtu : Nat}
    {bytes : List UInt8} (family : req.ipv6 = false) (allowed : ProbeSendable cfg s req mtu)
    (emits : Emits4 s req bytes) :
    SentOptions4Ok (bytes.take (quoteRoom false)) := by
  obtain ⟨-, -, -, sendable⟩ := allowed
  rw [family] at sendable
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, small, options, -⟩, -⟩ := sendable
  exact emits4_sentOptions emits small options

/-- `Transition.emitIcmp4` keeps a sendable option area: the queued message's
padded area breaks no sender rule (`Kept.icmpOptions4`), so its stamped wire
area meets `SendOptions4` (`sendOptions4_iff`). -/
theorem emitIcmp4_sentOptions {s : Machine} {o : IcmpOutgoing} {payload bytes : List UInt8}
    (family : o.ipv6 = false) (icmp : IcmpOptionsOk o)
    (emits : Emits4 s (o.request payload) bytes) :
    SentOptions4Ok (bytes.take (quoteRoom false)) := by
  have source : (o.request payload).source.length = 4 := by
    obtain ⟨len, -, -, -, -, -, -, -, -, -, src, -⟩ := emits
    rw [← src]
    simp only [source4, FictionetSpec.Ip.slice, List.length_take, List.length_drop]
    omega
  obtain ⟨small, v4⟩ := icmp
  obtain ⟨valid, security, -⟩ := v4 family
  exact emits4_sentOptions emits small
    ((sendOptions4_iff s (o.request payload) source small).mpr ⟨valid, security⟩)

/-- An option area that frames and whose options (as `optionList` reads them)
are among those of an area with only assigned Security levels has only
assigned Security levels: framing keeps each option's octets, and an option's
meaning is read from its octets (RFC 791 3.1). For a fragment, whose options
are the original ones or the copied ones (RFC 791 3.2). -/
theorem securityOk_of_options {A B : List UInt8} {fuelA fuelB : Nat}
    (enoughA : A.length ≤ fuelA) (enoughB : B.length ≤ fuelB)
    (framedA : (FictionetSpec.Ip.frameIpv4Options 20 A).error = none)
    (framedB : (FictionetSpec.Ip.frameIpv4Options 20 B).error = none)
    (among : ∀ o ∈ optionList fuelB B, o ∈ optionList fuelA A) (security : SecurityOk A) :
    SecurityOk B := by
  intro option member
  obtain ⟨item, itemMember, decoded⟩ := List.mem_map.mp member
  subst decoded
  cases found : Interface.substantiveOption item with
  | none =>
    obtain ⟨position, raw⟩ := item
    cases raw with
    | single kind =>
      have padding : FictionetSpec.Ip.decodeIpv4Option (.single kind) = .endOfList ∨
          FictionetSpec.Ip.decodeIpv4Option (.single kind) = .noOperation := by
        cases kind with
        | zero => exact Or.inl rfl
        | succ k => exact Or.inr rfl
      dsimp only
      rcases padding with eq | eq <;> rw [eq] <;> trivial
    | tlv => cases found
  | some bytes =>
    have inB : bytes ∈ optionList fuelB B := by
      rw [Interface.optionList_frame B 20 fuelB enoughB framedB]
      exact List.mem_filterMap.mpr ⟨item, itemMember, found⟩
    have inA := among bytes inB
    rw [Interface.optionList_frame A 20 fuelA enoughA framedA] at inA
    obtain ⟨other, otherMember, otherFound⟩ := List.mem_filterMap.mp inA
    have same : FictionetSpec.Ip.decodeIpv4Option item.2 =
        FictionetSpec.Ip.decodeIpv4Option other.2 := by
      rw [← Interface.substantive_decodes item
          (Interface.frame_raw_shape 20 B item itemMember) bytes found,
        Interface.substantive_decodes other
          (Interface.frame_raw_shape 20 A other otherMember) bytes otherFound]
    rw [same]
    exact security _ (List.mem_map.mpr ⟨other, otherMember, rfl⟩)

/-! ## The option area of a kept IPv4 fragment -/

/-- A fragment whose option area does not frame. `optionList` stops at a type
octet with no length octet after it, so this header has the options of a
request with one Record Route option (wire area `[7, 7, 4, 0, 0, 0, 0, 0]`),
but its area breaks RFC 791 3.1. -/
def unframedFragment : List UInt8 := [76] ++ List.replicate 19 0 ++ [7, 7, 4, 0, 0, 0, 0, 130]

theorem unframedFragment_options :
    options4 unframedFragment = optionList 40 [7, 7, 4, 0, 0, 0, 0, 0] := by decide +kernel

/-- Such a fragment is not a `Fragments4` packet: every fragment's option
area is one a sender may write. -/
theorem unframedFragment_not_fragments4 (cfg : Config) (s : Machine) (req : Send) (id : Nat)
    (packets : List (List UInt8)) (mem : unframedFragment ∈ packets) :
    ¬ Fragments4 cfg s req id packets := by
  intro fragments
  obtain ⟨-, -, -, each, -⟩ := fragments
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, sender, -⟩ := each unframedFragment mem
  exact sender (.optionNoLength 27) (Or.inl (by decide +kernel))

/-- An area with no sender error frames. -/
theorem framed_of_sender {area : List UInt8}
    (valid : ∀ e, ¬ FictionetSpec.Ip.Ipv4OptionsError area e true) :
    (FictionetSpec.Ip.frameIpv4Options 20 area).error = none := by
  cases found : (FictionetSpec.Ip.frameIpv4Options 20 area).error with
  | none => rfl
  | some e => exact absurd (Or.inl found) (valid e)

/-- Every fragment `Fragments4` admits of a request whose options meet
`SendOptions4` keeps, cut to the quote room, a header whose option area breaks
no sender rule (the conjunct of `Fragments4`) and carries only assigned
Security levels: its options are the original ones or the copied ones (RFC
791 3.2), and the wire area has only assigned levels. -/
theorem fragments4_sentOptions {cfg : Config} {s : Machine} {req : Send} {id : Nat}
    {packets : List (List UInt8)} (fragments : Fragments4 cfg s req id packets)
    (ok : SendOptions4 s req) (small : req.options.length ≤ 40) :
    ∀ q ∈ packets, SentOptions4Ok (q.take (quoteRoom false)) := by
  intro q mem
  obtain ⟨-, -, -, each, -⟩ := fragments
  obtain ⟨well, -, -, -, -, -, -, -, -, -, -, -, options, sender, -⟩ := each q mem
  obtain ⟨-, -, five, ihlTotal, totalLength, -⟩ := well
  have room : quoteRoom false = 548 := rfl
  have ihlSmall : v4Ihl q < 16 := Nat.mod_lt _ (by decide)
  have ihl : v4Ihl (q.take (quoteRoom false)) = v4Ihl q := by
    unfold v4Ihl
    rw [room, Reassembly4.byteAt_take _ _ 0 (by omega)]
  have header : header4 (q.take (quoteRoom false)) = header4 q := by
    unfold header4
    rw [ihl, room, List.take_take]
    congr 1
    omega
  have areaLength : ((header4 q).drop 20).length ≤ v4Ihl q * 4 := by
    simp only [header4, List.length_drop, List.length_take]
    omega
  refine ⟨by rw [ihl]; omega, ?_, ?_, ?_⟩
  · rw [ihl, List.length_take, room]
    omega
  · rw [header]; exact sender
  · rw [header]
    have wireLength : (wireOptions4 s req).length ≤ 40 := by rw [ok.1]; omega
    refine securityOk_of_options wireLength areaLength (framed_of_sender ok.2.1)
      (framed_of_sender sender) ?_ ok.2.2
    intro o found
    change o ∈ options4 q at found
    rw [options] at found
    split at found
    · exact found
    · exact List.mem_of_mem_filter found

/-- The source of a queued IPv4 message sent in fragments is four octets: every
fragment is well formed and names it. -/
theorem fragments4_source {cfg : Config} {s : Machine} {req : Send} {id : Nat}
    {packets : List (List UInt8)} (fragments : Fragments4 cfg s req id packets) :
    req.source.length = 4 := by
  obtain ⟨-, nonempty, -, each, -⟩ := fragments
  obtain ⟨q, mem⟩ := List.exists_mem_of_ne_nil packets nonempty
  obtain ⟨⟨long, -⟩, -, -, -, src, -⟩ := each q mem
  rw [← src]
  simp only [source4, FictionetSpec.Ip.slice, List.length_take, List.length_drop]
  omega

/-! ## `Kept.sentOptions4` is kept -/

/-- What `Kept.sentOptions4` says of a machine. -/
def SentOptions4 (m : Machine) : Prop := ∀ p ∈ m.sent, p.ipv6 = false → SentOptions4Ok p.bytes

theorem record_sentOptions4 (cfg : Config) (s : Machine) (ipv6 : Bool)
    (packets : List (List UInt8)) (old : SentOptions4 s)
    (new : ipv6 = false → ∀ q ∈ packets, SentOptions4Ok (q.take (quoteRoom false))) :
    ∀ p ∈ s.record cfg ipv6 packets, p.ipv6 = false → SentOptions4Ok p.bytes := by
  intro p mem family
  rcases Machine.record_mem mem with mem | ⟨same, q, qMem, eq⟩
  · exact old p mem family
  · rw [family] at same
    subst same
    rw [eq]
    exact new rfl q qMem

theorem transition_sentOptions4 {cfg : Config} {s after : Machine} {msg : Message}
    (h : Transition cfg s msg after) (icmp : IcmpOptions4 s) (old : SentOptions4 s) :
    SentOptions4 after := by
  cases h with
  | packet4 =>
      rename_i middle p b receive handled
      unfold SentOptions4
      rw [icmpDrain_sent handled, receive4_sent receive]
      exact old
  | packet6 =>
      rename_i middle p lm ok addressed receive handled
      unfold SentOptions4
      rw [icmpDrain_sent handled, receive6_sent receive]
      exact old
  | tick =>
      unfold SentOptions4
      rw [icmpDrain_sent ‹IcmpDrain _ _ _›, Machine.tick_eq]
      intro p mem
      exact old p (List.mem_of_mem_filter mem)
  | tickFull =>
      unfold SentOptions4
      rw [Machine.expire_eq]
      intro p mem
      exact old p (List.mem_of_mem_filter mem)
  | portUnreachable4 | portUnreachable6 =>
      unfold SentOptions4
      rw [icmpDrain_sent ‹IcmpDrain _ _ _›, Machine.report_sent]
      exact old
  | send4 _ bytes _ _ ok emits =>
      refine record_sentOptions4 _ _ _ _ old fun _ q mem => ?_
      rw [List.mem_singleton.mp mem]
      exact send4_sentOptions ok emits
  | probe4 _ _ bytes _ _ family allowed emits =>
      refine record_sentOptions4 _ _ _ _ old fun _ q mem => ?_
      rw [List.mem_singleton.mp mem]
      exact probe4_sentOptions family allowed emits
  | emitIcmp4 o rest payload bytes _ _ head family encoded emits =>
      refine record_sentOptions4 _ _ _ _ old fun _ q mem => ?_
      rw [List.mem_singleton.mp mem]
      exact emitIcmp4_sentOptions family (icmp o (by rw [head]; exact List.mem_cons_self ..)) emits
  | emitIcmp4Fragments o rest payload packets id _ _ head family encoded fragment fragments =>
      refine record_sentOptions4 _ _ _ _ old fun _ => ?_
      obtain ⟨small, v4⟩ := icmp o (by rw [head]; exact List.mem_cons_self ..)
      obtain ⟨valid, security, -⟩ := v4 family
      exact fragments4_sentOptions fragments
        ((sendOptions4_iff s (o.request payload) (fragments4_source fragments) small).mpr
          ⟨valid, security⟩) small
  | sendFragments4 _ _ _ _ _ family enabled valid fragments =>
      refine record_sentOptions4 _ _ _ _ old fun _ => ?_
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, small, options, -⟩ := valid
      exact fragments4_sentOptions fragments options small
  | send6 | emitIcmp6 | emitIcmp6Fragments | probe6 | sendFragments6 =>
      exact record_sentOptions4 _ _ _ _ old (fun family => by cases family)
  | _ => exact old

theorem admitted_sentOptions4 {cfg : Config} {s after : Machine} {msg : Message}
    (h : Admitted cfg s msg after) (icmp : IcmpOptions4 s) (old : SentOptions4 s) :
    SentOptions4 after := by
  cases h with
  | accept action => exact transition_sentOptions4 action icmp old
  | congested => exact old

theorem sentOptions4_start (cfg : Config) (now : Nat) : SentOptions4 (start cfg now) := by
  simp [SentOptions4, Interface.start]

end IpSpec

#print axioms IpSpec.Machine.record_mem
#print axioms IpSpec.transition_sentLength
#print axioms IpSpec.admitted_sentLength
#print axioms IpSpec.sentLength_start
#print axioms IpSpec.emits4_sentOptions
#print axioms IpSpec.send4_sentOptions
#print axioms IpSpec.probe4_sentOptions
#print axioms IpSpec.emitIcmp4_sentOptions
#print axioms IpSpec.securityOk_of_options
#print axioms IpSpec.unframedFragment_not_fragments4
#print axioms IpSpec.fragments4_sentOptions
#print axioms IpSpec.transition_sentOptions4
#print axioms IpSpec.admitted_sentOptions4
#print axioms IpSpec.sentOptions4_start
