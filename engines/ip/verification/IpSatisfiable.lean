import IpEngineSpec

/-! # The current IP obligation structures can be met together

Spec-only; this file imports no translation. It gives a plain Lean model of an
IP implementation and proves that it meets every field of the two current
obligation structures at once (`ip_satisfiable`). Through
`IpSpec.Interface.Obligations.identification` the model also keeps every used
Identification taken for its lifetime (`engine_identification`; RFC 6864 4.3),
and it accepts as addressed to it exactly what the protocol's host
contracts accept (`IpSpec.Interface.hostDelivery4_accept`,
`hostDelivery4_discard`, `hostDelivery6`). The
protocol's reassembly, ICMP responder and rate-limit contracts are joined to
the engine in `IpReassembly4`, `IpReassembly6`, `IpIcmpResponder` and
`IpRateLimit`. `run_input_rejected`
checks the corrected shared route-option interpretation. `reachable_storage`
meets the retained-state bound for all admitted deliveries and outputs.
Discarded packets are not retained; `malformed6_no_growth` checks arbitrary
input sequences. The ARP runs fill a queue, consume arbitrary further input
without growth, hand over the queued value and refuse a busy upper request.
The corrected security rule requires both
ESP header and plaintext framing; `shortEsp_rejected` excludes the old packet:

* the protocol spec's `FictionetSpec.Ip.Interface.Obligations` for a codec
  (`codec`): the IPv4, IPv6, ICMP and ICMPv6 receivers reject exactly for real
  errors, always for mandatory ones, and otherwise accept with the spec's
  meaning; every sender, fragmenter and IPsec header or plaintext encoder
  produces an allowed encoding whenever one exists;
* the engine spec's `IpSpec.Interface.Obligations` for an engine (`engine`):
  it starts on every valid configuration in `Interface.start`, every step
  from every reachable state follows `Admitted`, every enabled admitted input
  is taken, all retained state fits, the queue peeks read the heads, and its security service meets
  `IpsecServiceContract`;
* through `Interface.Obligations.refines`, the original `RequiredRefinement`
  for every valid configuration.

The receivers rest on four facts about the spec itself, proved here: when the
IPv4, IPv6, ICMP or ICMPv6 meaning is undefined, the octets break a stated rule
(`ipv4_meaning_none`, `ipv6_meaning_none`, `icmp4_meaning_none`,
`icmp6_meaning_none`). Without them no decoder could be total.

The engine and the senders are classical choices: the engine takes an enabled
`Transition`, a sender returns an encoding the relation allows. The spec leaves
those choices open (any legal encoding, any legal transition), so a choice is
the most general model, and it uses only `Classical.choice`. Nothing is made
vacuous: the engine starts on every valid configuration, and the runs at the
end show the receivers accepting, the engine refusing a bad setting and
delivering the refusal, taking a good setting, and sending a datagram that the
link queue then hands over. -/

namespace IpSatisfiable

open FictionetSpec.Ip

/-! ## Choosing from a relation -/

section Choice

attribute [local instance] Classical.propDecidable

/-- Some `y` with `R x y`, when there is one. -/
noncomputable def pick {α β : Type} (R : α → β → Prop) (x : α) : Option β :=
  if h : ∃ y, R x y then some (Classical.choose h) else none

theorem pick_sound {α β : Type} {R : α → β → Prop} {x : α} {y : β}
    (h : pick R x = some y) : R x y := by
  unfold pick at h
  split at h
  · rename_i e
    cases h
    exact Classical.choose_spec e
  · cases h

theorem pick_complete {α β : Type} {R : α → β → Prop} {x : α}
    (h : ∃ y, R x y) : ∃ y, pick R x = some y := by
  unfold pick
  exact ⟨_, dite_eq_left h⟩

end Choice

/-! ## The receive rules cover every octet string

IPv4: errors that the receive rules name by constructor (truncation, version,
IHL, checksum, total length, reserved flag, fragment alignment) are stated by
the header; every other error is an options error. -/

/-- The errors `Ipv4HasError` states from the header alone. -/
def v4HeaderLevel : Ipv4Error → Bool
  | .truncated | .badVersion | .badIhl | .badChecksum | .badTotalLength
  | .reservedFlag | .fragmentMisaligned => true
  | _ => false

theorem frame_error_options (pos : Nat) (l : Bytes) (e : Ipv4Error)
    (h : (frameIpv4Options pos l).error = some e) : v4HeaderLevel e = false := by
  cases e <;> simp only [v4HeaderLevel, Bool.true_eq_false] <;>
    (fun_induction frameIpv4Options pos l <;> simp_all +zetaDelta)

theorem option_errors_options (pos : Nat) (r : RawOption) (e : Ipv4Error)
    (h : e ∈ ipv4OptionErrors pos r) : v4HeaderLevel e = false := by
  cases r with
  | single => simp [ipv4OptionErrors] at h
  | tlv t len d =>
    simp only [ipv4OptionErrors] at h
    split at h
    · split at h
      · simp_all [v4HeaderLevel]
      · simp only [List.mem_append] at h
        rcases h with (((h | h) | h) | h) | h <;>
          split at h <;> simp_all [v4HeaderLevel]
    · split at h
      · split at h
        · simp_all [v4HeaderLevel]
        · simp only [List.mem_append] at h
          rcases h with ((h | h) | h) | h <;>
            split at h <;> simp_all [v4HeaderLevel]
      · split at h <;> simp_all [v4HeaderLevel]

theorem interpretAll_error (items : List (Nat × RawOption)) (e : Ipv4Error)
    (h : interpretAll items = .error e) :
    ∃ p r, (p, r) ∈ items ∧ e ∈ ipv4OptionErrors p r := by
  induction items with
  | nil => simp [interpretAll] at h
  | cons item rest ih =>
    obtain ⟨p, r⟩ := item
    simp only [interpretAll] at h
    cases hi : interpretIpv4Option p r with
    | error e' =>
      rw [hi] at h
      cases h
      refine ⟨p, r, by simp, ?_⟩
      unfold interpretIpv4Option at hi
      split at hi
      · cases hi
      · rename_i e0 es hes
        cases hi
        rw [hes]
        simp
    | ok o =>
      rw [hi] at h
      cases hr : interpretAll rest with
      | error e' =>
        rw [hr] at h
        cases h
        obtain ⟨p', r', mem, err⟩ := ih hr
        exact ⟨p', r', by simp [mem], err⟩
      | ok os =>
        rw [hr] at h
        cases h

theorem ipv4_options_error (b : Bytes) (e : Ipv4Error) (trusted : V4HeaderTrusted b)
    (options : Ipv4OptionsError (slice b 20 (v4HeaderLen b - 20)) e)
    (level : v4HeaderLevel e = false) : Ipv4HasError b e := by
  cases e <;> simp_all [v4HeaderLevel, Ipv4HasError]

/-- Whenever `ipv4Meaning` is undefined, the octets break a stated rule. -/
theorem ipv4_meaning_none (b : Bytes) (h : ipv4Meaning b = none) : ∃ e, Ipv4HasError b e := by
  by_cases hl : b.length < 20
  · exact ⟨.truncated, Or.inl hl⟩
  by_cases hihl : v4Ihl b < 5
  · exact ⟨.badIhl, by simp only [Ipv4HasError]; omega⟩
  by_cases hhl : b.length < v4HeaderLen b
  · exact ⟨.truncated, Or.inr (Or.inl ⟨by omega, hhl⟩)⟩
  by_cases hck : ChecksumVerifies (b.take (v4HeaderLen b))
  swap
  · exact ⟨.badChecksum, by omega, by omega, by omega, hck⟩
  by_cases hv : v4Version b = 4
  swap
  · exact ⟨.badVersion, by omega, hv⟩
  have trusted : V4HeaderTrusted b := ⟨by omega, hv, by omega, by omega, hck⟩
  by_cases htl : v4TotalLength b < v4HeaderLen b
  · exact ⟨.badTotalLength, trusted, htl⟩
  by_cases hbl : b.length < v4TotalLength b
  · exact ⟨.truncated, Or.inr (Or.inr ⟨by omega, hbl⟩)⟩
  cases hf : (frameIpv4Options 20 (slice b 20 (v4HeaderLen b - 20))).error with
  | some e =>
    exact ⟨e, ipv4_options_error b e trusted (Or.inl hf) (frame_error_options _ _ e hf)⟩
  | none =>
    unfold ipv4Meaning at h
    simp only at h
    rw [ite_eq_left ⟨by omega, by omega, by omega, by omega, hf⟩] at h
    split at h
    · cases h
    · rename_i e he
      obtain ⟨p, r, mem, err⟩ := interpretAll_error _ e he
      exact ⟨e, ipv4_options_error b e trusted (Or.inr (Or.inl ⟨p, r, mem, err⟩))
        (option_errors_options p r e err)⟩

/-! IPv6: the header chain walk stops only with at least one error, and never
with the two errors the receive rules state from the base header. -/

/-- The errors `Ipv6HasError` states from the base header alone. -/
def v6HeaderLevel : Ipv6Error → Bool
  | .truncated | .badVersion => true
  | _ => false

theorem walkOptions_stop (cfg : Ipv6Config) (hopByHop : Bool) (headerStart bpl pos : Nat)
    (l : Bytes) (e : Ipv6Error)
    (h : (walkOptions cfg hopByHop headerStart bpl pos l).stop = some e) :
    v6HeaderLevel e = false := by
  cases e <;> simp only [v6HeaderLevel, Bool.true_eq_false] <;>
    (fun_induction walkOptions cfg hopByHop headerStart bpl pos l <;> simp_all +zetaDelta)

theorem walkOptions_stop_ne (cfg : Ipv6Config) (hopByHop : Bool) (headerStart bpl pos : Nat)
    (l : Bytes) (e : Ipv6Error)
    (h : (walkOptions cfg hopByHop headerStart bpl pos l).stop = some e) :
    Ipv6Error.truncated ≠ e ∧ Ipv6Error.badVersion ≠ e := by
  have lv := walkOptions_stop cfg hopByHop headerStart bpl pos l e h
  constructor <;> intro same <;> subst same <;> simp [v6HeaderLevel] at lv

theorem walkChain_errors (cfg : Ipv6Config) (pl nh nhPos : Nat) (fromIpv6Header : Bool)
    (pos : Nat) (l : Bytes) (bpl : Nat) (es : List Ipv6Error)
    (h : (walkChain cfg pl nh nhPos fromIpv6Header pos l bpl).result = .error es) :
    es ≠ [] ∧ Ipv6Error.truncated ∉ es ∧ Ipv6Error.badVersion ∉ es := by
  fun_induction walkChain cfg pl nh nhPos fromIpv6Header pos l bpl generalizing es <;>
    (try (dsimp only at h; simp only [Except.error.injEq] at h; subst h)) <;>
    first
    | (simp_all +zetaDelta; done)
    | (rename_i stop _
       have := walkOptions_stop_ne _ _ _ _ _ _ _ stop
       simp_all +zetaDelta)

theorem ipv6Walk_errors (cfg : Ipv6Config) (b : Bytes) (es : List Ipv6Error)
    (h : (ipv6Walk cfg b).result = .error es) :
    es ≠ [] ∧ Ipv6Error.truncated ∉ es ∧ Ipv6Error.badVersion ∉ es := by
  unfold ipv6Walk at h
  split at h
  · split at h
    · dsimp only at h
      split at h
      · rename_i e he
        simp only [Except.error.injEq] at h
        subst h
        have lv := walkOptions_stop _ _ _ _ _ _ e he
        refine ⟨by simp, ?_, ?_⟩ <;> intro mem <;> simp only [List.mem_singleton] at mem <;>
          subst mem <;> simp [v6HeaderLevel] at lv
      · simp only [Except.error.injEq] at h
        subst h
        simp
    · simp only [Except.error.injEq] at h
      subst h
      simp
  · exact walkChain_errors _ _ _ _ _ _ _ _ es h

/-- Whenever `ipv6Meaning` is undefined, the packet breaks a stated rule. -/
theorem ipv6_meaning_none (cfg : Ipv6Config) (b : Bytes) (h : ipv6Meaning cfg b = none) :
    ∃ e, Ipv6HasError cfg b e := by
  by_cases hl : b.length < 40 ∨ b.length < 40 + v6PacketPayloadLength b
  · exact ⟨.truncated, hl⟩
  by_cases hv : v6Version b = 6
  swap
  · exact ⟨.badVersion, by omega, hv⟩
  unfold ipv6Meaning at h
  rw [ite_eq_left ⟨by omega, by omega, hv⟩] at h
  split at h
  · cases h
  · rename_i es hes
    obtain ⟨nonempty, notTruncated, notVersion⟩ := ipv6Walk_errors cfg b es hes
    obtain ⟨e, mem⟩ := List.exists_mem_of_ne_nil es nonempty
    refine ⟨e, ?_⟩
    have long : b.length ≥ 40 + v6PacketPayloadLength b := by omega
    cases e <;>
      first
      | (unfold Ipv6HasError; exact ⟨long, hv, Or.inr ⟨es, hes, mem⟩⟩)
      | exact absurd mem notTruncated
      | exact absurd mem notVersion

/-- Whenever `icmp4Meaning` is undefined, the message is truncated. -/
theorem icmp4_meaning_none (m : Bytes) (h : icmp4Meaning m = none) :
    Icmp4HasError m .truncated := by
  by_contra hn
  simp only [Icmp4HasError] at hn
  have defined : (icmp4Meaning m).isSome := by
    unfold icmp4Meaning
    dsimp only
    rw [ite_eq_right hn]
    simp only [apply_ite Option.isSome, Option.isSome_some, ite_self]
  rw [h] at defined
  cases defined

/-- Whenever `icmp6Meaning` is undefined, the message is truncated. -/
theorem icmp6_meaning_none (src dst : BitVec 128) (m : Bytes) (h : icmp6Meaning m = none) :
    Icmp6HasError src dst m .truncated := by
  by_contra hn
  simp only [Icmp6HasError] at hn
  have defined : (icmp6Meaning m).isSome := by
    unfold icmp6Meaning
    dsimp only
    rw [ite_eq_right hn]
    simp only [apply_ite Option.isSome, Option.isSome_some, ite_self]
  rw [h] at defined
  cases defined

/-! ## The protocol: a codec -/

section Codec

attribute [local instance] Classical.propDecidable

noncomputable def decode4 (b : Bytes) : Except Ipv4Error Ipv4Datagram :=
  if h : Ipv4MustReject b then .error (Classical.choose h)
  else match hm : ipv4Meaning b with
    | some d => .ok d
    | none => .error (Classical.choose (ipv4_meaning_none b hm))

noncomputable def decode6 (cfg : Ipv6Config) (b : Bytes) : Except Ipv6Error Ipv6Packet :=
  if h : Ipv6MustReject cfg b then .error (Classical.choose h)
  else match hm : ipv6Meaning cfg b with
    | some p => .ok p
    | none => .error (Classical.choose (ipv6_meaning_none cfg b hm))

noncomputable def decodeIcmp4 (m : Bytes) : Except Icmp4Error Icmp4Message :=
  if h : ∃ e, Icmp4HasError m e ∧ e.mandatory = true then .error (Classical.choose h)
  else match icmp4Meaning m with
    | some x => .ok x
    | none => .error .truncated

noncomputable def decodeIcmp6 (src dst : BitVec 128) (m : Bytes) :
    Except Icmp6Error Icmp6Message :=
  if h : ∃ e, Icmp6HasError src dst m e ∧ e.mandatory = true then .error (Classical.choose h)
  else match icmp6Meaning m with
    | some x => .ok x
    | none => .error .truncated

/-- The IPv4 sender's relation: an allowed encoding of the datagram with the
header checksum the encoder computes. -/
def Ipv4SendsAs (d : Ipv4Datagram) (b : Bytes) : Prop :=
  ∃ d', Ipv4Encodes d' b ∧
    d' = { d with header := { d.header with checksum := d'.header.checksum } }

def Ipv6Fragments (cfg : Ipv6Config) (mtu : Nat) (ident : BitVec 32) (orig : Bytes)
    (pkts : List Bytes) : Prop :=
  ∃ upperLen parts, Ipv6Split cfg upperLen orig parts ∧ Ipv6Fragmentation mtu ident parts pkts

noncomputable def codec : Interface.Codec where
  decode4 := decode4
  encode4 := pick Ipv4SendsAs
  decode6 := decode6
  encode6 cfg := pick (Ipv6Encodes cfg)
  decodeIcmp4 := decodeIcmp4
  encodeIcmp4 := pick Icmp4Encodes
  decodeIcmp6 := decodeIcmp6
  encodeIcmp6 src dst := pick (Icmp6Encodes src dst)
  fragment4 mtu := pick (Ipv4Fragmentation mtu)
  fragment6 cfg mtu ident := pick (Ipv6Fragments cfg mtu ident)
  decodeAh := ahMeaning
  encodeAh ipv6 := pick (AhEncodes ipv6)
  decodeEsp := espMeaning
  encodeEsp := pick EspEncodes
  decodePlaintext := espPlaintextMeaning
  encodePlaintext ipv6 iv block padding := pick (EspPlaintextEncodes ipv6 iv block padding)

theorem receive4 : Ipv4ReceiverContract decode4 where
  rejects_for_real_errors b e h := by
    unfold decode4 at h
    split at h
    · rename_i r
      cases h
      exact (Classical.choose_spec r).1
    · split at h
      · cases h
      · rename_i hm
        cases h
        exact Classical.choose_spec (ipv4_meaning_none b hm)
  rejects_when_required b r := by
    unfold decode4
    exact ⟨_, dite_eq_left r⟩
  accepts_with_meaning b d h := by
    unfold decode4 at h
    split at h
    · cases h
    · split at h
      · rename_i hm
        cases h
        exact hm
      · cases h
  accepts_valid b valid := by
    have nr : ¬ Ipv4MustReject b := fun ⟨e, he, _⟩ => valid e he
    cases hm : ipv4Meaning b with
    | none => exact absurd (ipv4_meaning_none b hm) (fun ⟨e, he⟩ => valid e he)
    | some d =>
      refine ⟨d, ?_⟩
      unfold decode4
      rw [dite_eq_right nr]
      split
      · rename_i d' hm'
        rw [hm] at hm'
        cases hm'
        rfl
      · rename_i hm'
        rw [hm] at hm'
        cases hm'

theorem receive6 (cfg : Ipv6Config) : Ipv6ReceiverContract cfg (decode6 cfg) where
  rejects_for_real_errors b e h := by
    unfold decode6 at h
    split at h
    · rename_i r
      cases h
      exact (Classical.choose_spec r).1
    · split at h
      · cases h
      · rename_i hm
        cases h
        exact Classical.choose_spec (ipv6_meaning_none cfg b hm)
  rejects_when_required b r := by
    unfold decode6
    exact ⟨_, dite_eq_left r⟩
  accepts_with_meaning b p h := by
    unfold decode6 at h
    split at h
    · cases h
    · split at h
      · rename_i hm
        cases h
        exact hm
      · cases h
  accepts_valid b valid := by
    have nr : ¬ Ipv6MustReject cfg b := fun ⟨e, he, _⟩ => valid e he
    cases hm : ipv6Meaning cfg b with
    | none => exact absurd (ipv6_meaning_none cfg b hm) (fun ⟨e, he⟩ => valid e he)
    | some p =>
      refine ⟨p, ?_⟩
      unfold decode6
      rw [dite_eq_right nr]
      split
      · rename_i p' hm'
        rw [hm] at hm'
        cases hm'
        rfl
      · rename_i hm'
        rw [hm] at hm'
        cases hm'

theorem receiveIcmp4 : Icmp4ReceiverContract decodeIcmp4 where
  rejects_for_real_errors m e h := by
    unfold decodeIcmp4 at h
    split at h
    · rename_i r
      cases h
      exact (Classical.choose_spec r).1
    · split at h
      · cases h
      · rename_i hm
        cases h
        exact icmp4_meaning_none m hm
  rejects_when_required m e he mandatory := by
    unfold decodeIcmp4
    exact ⟨_, dite_eq_left ⟨e, he, mandatory⟩⟩
  accepts_with_meaning m x h := by
    unfold decodeIcmp4 at h
    split at h
    · cases h
    · split at h
      · rename_i hm
        cases h
        exact hm
      · cases h
  accepts_valid m valid := by
    have nr : ¬ ∃ e, Icmp4HasError m e ∧ e.mandatory = true := fun ⟨e, he, _⟩ => valid e he
    cases hm : icmp4Meaning m with
    | none => exact absurd (icmp4_meaning_none m hm) (valid _)
    | some x =>
      refine ⟨x, ?_⟩
      unfold decodeIcmp4
      rw [dite_eq_right nr, hm]

theorem receiveIcmp6 : Icmp6ReceiverContract decodeIcmp6 where
  rejects_for_real_errors src dst m e h := by
    unfold decodeIcmp6 at h
    split at h
    · rename_i r
      cases h
      exact (Classical.choose_spec r).1
    · split at h
      · cases h
      · rename_i hm
        cases h
        exact icmp6_meaning_none src dst m hm
  rejects_when_required src dst m e he mandatory := by
    unfold decodeIcmp6
    exact ⟨_, dite_eq_left ⟨e, he, mandatory⟩⟩
  accepts_with_meaning src dst m x h := by
    unfold decodeIcmp6 at h
    split at h
    · cases h
    · split at h
      · rename_i hm
        cases h
        exact hm
      · cases h
  accepts_valid src dst m valid := by
    have nr : ¬ ∃ e, Icmp6HasError src dst m e ∧ e.mandatory = true :=
      fun ⟨e, he, _⟩ => valid e he
    cases hm : icmp6Meaning m with
    | none => exact absurd (icmp6_meaning_none src dst m hm) (valid _)
    | some x =>
      refine ⟨x, ?_⟩
      unfold decodeIcmp6
      rw [dite_eq_right nr, hm]

theorem codec_obligations : Interface.Obligations codec where
  receive4 := receive4
  send4 := ⟨fun _ _ h => pick_sound h, fun _ ⟨b, h⟩ => pick_complete ⟨b, h⟩⟩
  receive6 := receive6
  send6 _ := ⟨fun _ _ h => pick_sound h, fun _ h => pick_complete h⟩
  receiveIcmp4 := receiveIcmp4
  sendIcmp4 := ⟨fun _ _ h => pick_sound h, fun _ h => pick_complete h⟩
  receiveIcmp6 := receiveIcmp6
  sendIcmp6 := ⟨fun _ _ _ _ h => pick_sound h, fun _ _ _ h => pick_complete h⟩
  fragment4_sound _ _ _ h := pick_sound h
  fragment4_complete _ _ h := pick_complete h
  fragment6 _ _ _ _ := ⟨fun _ h => pick_sound h, fun h => pick_complete h⟩
  securityHeaders :=
    { ah_decode := fun _ _ => rfl
      ah_encode := fun _ _ _ h => pick_sound h
      ah_complete := fun _ _ h => pick_complete h
      esp_decode := fun _ => rfl
      esp_encode := fun _ _ h => pick_sound h
      esp_complete := fun _ h => pick_complete h }
  plaintext_decode _ := rfl
  plaintext_encode _ _ _ _ _ _ h := pick_sound h
  plaintext_complete _ _ _ _ _ h := pick_complete h

end Codec

/-! ## The security service

A model transform with explicit framing. Sealing receives the SA and chooses
only a representation satisfying its plaintext parameters. The protected body
is an explicit IV followed by that plaintext and integrity-tag bytes. Cryptographic security is an
assumption of the provider boundary, not a claim about this model. -/

theorem byteAt_append_length (p q : Bytes) (k : Nat) :
    byteAt (p ++ q) (p.length + k) = byteAt q k := by
  simp [byteAt, List.getElem?_append_right]

theorem natBytes4 (x : Nat) : natBytes 4 x =
    [UInt8.ofNat (x / 256 ^ 3 % 256), UInt8.ofNat (x / 256 ^ 2 % 256),
      UInt8.ofNat (x / 256 ^ 1 % 256), UInt8.ofNat (x / 256 ^ 0 % 256)] := rfl

theorem u8_toNat (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by simp

theorem be32_natBytes (r : Bytes) (x : Nat) : be32 (natBytes 4 x ++ r) 0 = x % 2 ^ 32 := by
  rw [natBytes4]
  simp only [be32, FictionetSpec.Ip.beNat, show List.range 4 = [0, 1, 2, 3] from rfl,
    List.foldl, byteAt, List.cons_append, Nat.zero_add, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.map_some, Option.getD_some, u8_toNat]
  omega

theorem be32_natBytes_at (p r : Bytes) (x : Nat) (hp : p.length = 4) :
    be32 (p ++ natBytes 4 x ++ r) 4 = x % 2 ^ 32 := by
  have shift (k : Nat) : byteAt (p ++ natBytes 4 x ++ r) (4 + k) = byteAt (natBytes 4 x ++ r) k := by
    rw [List.append_assoc, ← hp]
    exact byteAt_append_length _ _ k
  have := be32_natBytes r x
  simp only [be32, FictionetSpec.Ip.beNat, show List.range 4 = [0, 1, 2, 3] from rfl,
    List.foldl, shift] at this ⊢
  exact this

/-- A properly framed null-transform ESP packet. -/
def nullEspOutput (a : IpSpec.IpsecSa) (sequence nh : Nat) (payload sealed : Bytes) : Prop :=
  ∃ plain plaintext,
    EspPlaintextEncodes a.ipv6 a.ivLength a.blockSize a.defaultPadding plain plaintext ∧
    plain.payload = payload ∧ plain.nextHeader.toNat = nh ∧
    sealed = natBytes 4 a.spi ++ (natBytes 4 (sequence % 2 ^ 32) ++
      (List.replicate a.ivLength 0 ++ (plaintext ++ List.replicate a.tagLength 0)))

noncomputable def crypto : IpSpec.IpsecTransforms where
  openPacket a _ d :=
    if d.protocol = 51 then
      some (byteAt d.payload 0, d.payload.drop ((byteAt d.payload 1 + 2) * 4))
    else (espPlaintextMeaning
      ((d.payload.take (d.payload.length - a.tagLength)).drop (8 + a.ivLength))).map
      (fun plain => (plain.nextHeader.toNat, plain.payload))
  protectEsp a _ plaintext :=
    some (List.replicate a.ivLength 0 ++ (plaintext ++ List.replicate a.tagLength 0))
  sealPacket a sequence nh _ payload := pick (nullEspOutput a sequence nh) payload

theorem nullEspOutput_framed (a : IpSpec.IpsecSa) (valid : a.Valid)
    (sequence nh : Nat) (payload sealed : Bytes) (output : nullEspOutput a sequence nh payload sealed) :
    IpSpec.EspSealing crypto a sequence nh payload sealed ∧
      be32 sealed 0 = a.spi ∧ be32 sealed 4 = sequence % 2 ^ 32 := by
  obtain ⟨plain, plaintext, encoded, data, next, wire⟩ := output
  subst sealed
  let body := List.replicate a.ivLength (0 : UInt8) ++ (plaintext ++ List.replicate a.tagLength 0)
  have spi := be32_natBytes (natBytes 4 (sequence % 2 ^ 32) ++ body) a.spi
  have seq := be32_natBytes_at (natBytes 4 a.spi) body (sequence % 2 ^ 32)
    (by simp [natBytes])
  have high := valid.2.2.1
  have low := valid.2.1
  have spi32 : (BitVec.ofNat 32 a.spi).toNat = a.spi := Nat.mod_eq_of_lt high
  rw [Nat.mod_eq_of_lt high] at spi
  rw [Nat.mod_mod] at seq
  have length : 2 ≤ plaintext.length := by
    have meaning := encoded.1
    dsimp only [espPlaintextMeaning] at meaning
    split at meaning
    · omega
    · cases meaning
  refine ⟨?_, by simpa [body, List.append_assoc] using spi,
    by simpa [body, List.append_assoc] using seq⟩
  refine ⟨⟨BitVec.ofNat 32 a.spi, BitVec.ofNat 32 (sequence % 2 ^ 32), body⟩,
    plain, plaintext, ?_, data, next, encoded, rfl, ?_⟩
  · refine ⟨?_, by rw [spi32]; exact low,
      by simp [body]; omega, ?_⟩
    · dsimp only [espMeaning]
      have positive : a.spi ≠ 0 := by omega
      have headerLength : (natBytes 4 a.spi ++ natBytes 4 (sequence % 2 ^ 32) ++ body).length ≥ 8 := by
        simp only [List.length_append, natBytes, List.length_map, List.length_range]
        omega
      have nonzero : be32 (natBytes 4 a.spi ++ (natBytes 4 (sequence % 2 ^ 32) ++ body)) 0 ≠ 0 := by
        rw [spi]; exact positive
      rw [ite_eq_left ⟨by simpa only [List.append_assoc] using headerLength, nonzero⟩]
      have seq' := seq
      simp only [List.append_assoc] at seq'
      congr 2
      · exact congrArg (BitVec.ofNat 32) spi
      · exact congrArg (BitVec.ofNat 32) seq'
    · simp only [spi32, BitVec.toNat_ofNat, Nat.mod_mod, List.append_assoc]
      rfl
  · simp [body, Nat.add_assoc]

/-- A dummy may carry arbitrary data. Choosing a whole block multiple avoids
assuming any upper bound on a transform's block size. -/
theorem dummyPlaintext (a : IpSpec.IpsecSa) (valid : a.Valid) (esp : a.protocol = 50) :
    ∃ plain plaintext,
      EspPlaintextEncodes a.ipv6 a.ivLength a.blockSize a.defaultPadding plain plaintext ∧
      plain.nextHeader.toNat = 59 := by
  let payload : Bytes := List.replicate (4 * a.blockSize - 2) 0
  let plaintext := payload ++ [0, 59]
  have parameters := valid.2.2.2.2.2.2.2.2.2.2.1 esp
  have block : 0 < a.blockSize := parameters.1
  have alignment := parameters.2
  have iv4 : a.ivLength % 4 = 0 := by
    cases h : a.ipv6 <;> simp [h] at alignment
    · omega
    · omega
  have len : plaintext.length = 4 * a.blockSize := by
    simp [plaintext, payload]; omega
  have pad : byteAt plaintext (plaintext.length - 2) = 0 := by
    change byteAt (payload ++ [0, 59]) ((payload ++ [0, 59]).length - 2) = 0
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [show payload.length + (1 + (1 + 0)) - 2 = payload.length + 0 by omega,
      byteAt_append_length]
    rfl
  refine ⟨⟨payload, [], 59⟩, plaintext,
    ⟨?_, by simp, block, ?_, ?_, alignment, ?_, by simp [plaintext]⟩, rfl⟩
  · simp only [espPlaintextMeaning, pad]
    have room : 2 ≤ plaintext.length := by rw [len]; omega
    simp [plaintext, FictionetSpec.Ip.slice, byteAt_append_length]
    rfl
  · rw [len]; simp
  · rw [len, Nat.add_mod, iv4]; simp
  · simp

section Security

attribute [local instance] Classical.propDecidable

noncomputable def secInstall (sas : List IpSpec.IpsecSa) (a : IpSpec.IpsecSa) :
    Option (List IpSpec.IpsecSa) :=
  if a.Initial ∧ ∀ b ∈ sas, b.id ≠ a.id then some (sas ++ [a]) else none

/-- Every delivery has a receive result: the accept rule or the discard rule. -/
theorem receive_total (sas : List IpSpec.IpsecSa) (d : IpSpec.Delivery) :
    ∃ r : List IpSpec.IpsecSa × IpSpec.IpsecCleartext,
      IpSpec.IpsecReceive crypto sas d r.1 r.2 := by
  by_cases h : ∃ a sequence nh payload, IpSpec.IpsecSelect sas d a ∧ a.Valid ∧
      IpSpec.IpsecStructure d ∧ IpSpec.IpsecSequenceFits a d sequence ∧
      crypto.openPacket a sequence d = some (nh, payload) ∧
      (d.protocol = 51 → nh = byteAt d.payload 0 ∧
        payload = d.payload.drop ((byteAt d.payload 1 + 2) * 4))
  · obtain ⟨a, sequence, nh, payload, selected, valid, structureOk, sequenceOk, verified,
      contents⟩ := h
    exact ⟨(_, _), .accept a sequence nh payload selected valid structureOk sequenceOk verified
      contents⟩
  · exact ⟨(sas, .discard), .discard h⟩

noncomputable def secReceive (sas : List IpSpec.IpsecSa) (d : IpSpec.Delivery) :
    List IpSpec.IpsecSa × IpSpec.IpsecCleartext :=
  Classical.choose (receive_total sas d)

noncomputable def secSend (a : IpSpec.IpsecSa) (nh : Nat) (header data : List UInt8) :
    Option (IpSpec.IpsecSa × List UInt8) :=
  if h : ∃ r : IpSpec.IpsecSa × List UInt8, IpSpec.IpsecSend crypto a r.1 nh header data r.2
  then some (Classical.choose h) else none

theorem security_contract : IpSpec.IpsecServiceContract crypto secInstall secReceive secSend where
  installs sas a after h := by
    unfold secInstall at h
    split at h
    · rename_i c
      cases h
      exact ⟨c.1, c.2, rfl⟩
    · cases h
  installs_when_new sas a initial fresh := by
    unfold secInstall
    exact ite_eq_left ⟨initial, fresh⟩
  receives sas d := Classical.choose_spec (receive_total sas d)
  sends a nh header data after sealed h := by
    unfold secSend at h
    split at h
    · rename_i e
      have spec := Classical.choose_spec e
      rw [Option.some.inj h] at spec
      exact spec
    · cases h
  sends_when_possible a nh header data := by
    rintro ⟨after, sealed, h⟩
    unfold secSend
    exact ⟨_, dite_eq_left ⟨(after, sealed), h⟩⟩
  ah_zeroes_mutable _ _ _ _ := rfl
  ah_seals_send_form _ _ _ _ _ _ := rfl
  sends_dummy a valid outbound esp room := by
    obtain ⟨plain, plaintext, encoded, next⟩ := dummyPlaintext a valid esp
    have output : nullEspOutput a (a.sent + 1) 59 plain.payload
        (natBytes 4 a.spi ++ (natBytes 4 ((a.sent + 1) % 2 ^ 32) ++
          (List.replicate a.ivLength 0 ++ (plaintext ++ List.replicate a.tagLength 0)))) :=
      ⟨plain, plaintext, encoded, rfl, next, rfl⟩
    obtain ⟨sealed, sealedOk⟩ :=
      pick_complete (R := nullEspOutput a (a.sent + 1) 59) ⟨_, output⟩
    have framed := nullEspOutput_framed a valid (a.sent + 1) 59 plain.payload sealed
      (pick_sound sealedOk)
    refine ⟨[], plain.payload, ?_⟩
    unfold secSend
    refine ⟨_, dite_eq_left ⟨({ a with sent := a.sent + 1 }, sealed),
      valid, outbound, room, sealedOk, ?_, ?_, rfl, fun _ => framed.1⟩⟩
    · simpa [esp] using framed.2.1
    · simpa [esp] using framed.2.2

end Security

/-- The previously emitted nine-octet ESP dummy lacks its mandatory trailer
(RFC 4303 sections 2.5 and 2.6). -/
def shortEspSa : IpSpec.IpsecSa :=
  { id := 0, ipv6 := false, protocol := 50, spi := 256, source := none,
    destination := none, tunnel := false, esn := false, integrity := true,
    inbound := false }

def shortEsp : Bytes := [0, 0, 1, 0, 0, 0, 0, 1, 59]

theorem shortEsp_not_encoded : ¬ ∃ p, EspEncodes p shortEsp := by
  rintro ⟨p, meaning, _, length, _⟩
  have decoded : espMeaning shortEsp = some ⟨256, 1, [59]⟩ := by decide +kernel
  rw [decoded] at meaning
  cases meaning
  simp at length

theorem shortEsp_no_plaintext : espPlaintextMeaning (shortEsp.drop 8) = none := by
  decide +kernel

/-- No provider can send the old malformed packet under the corrected rule. -/
theorem shortEsp_rejected (provider : IpSpec.IpsecTransforms) (after : IpSpec.IpsecSa)
    (header payload : Bytes) :
    ¬ IpSpec.IpsecSend provider shortEspSa after 59 header payload shortEsp := by
  intro sent
  obtain ⟨packet, plain, plaintext, encoded, _⟩ := sent.2.2.2.2.2.2.2 rfl
  exact shortEsp_not_encoded ⟨packet, encoded⟩

#print axioms shortEsp_rejected
#print axioms shortEsp_not_encoded
#print axioms shortEsp_no_plaintext

/-- The same successful operation supplies the selected SA and enforces its
SPI, independently of application data. -/
theorem spi_from_sa (provider : IpSpec.IpsecTransforms) install receive send
    (contract : IpSpec.IpsecServiceContract provider install receive send)
    (a after : IpSpec.IpsecSa) (nh : Nat) (header payload sealed : Bytes)
    (esp : a.protocol = 50) (sent : send a nh header payload = some (after, sealed)) :
    provider.sealPacket a (a.sent + 1) nh header payload = some sealed ∧
      be32 sealed 0 = a.spi := by
  have rule := contract.sends a nh header payload after sealed sent
  exact ⟨rule.2.2.2.1, by simpa [esp] using rule.2.2.2.2.1⟩

/-- The actual service sends a correctly framed dummy for a concrete SA,
using application data independently of SPI and sequence fields. -/
theorem run_dummy : ∃ header payload after sealed,
    secSend shortEspSa 59 header payload = some (after, sealed) ∧
    IpSpec.EspSealing crypto shortEspSa 1 59 payload sealed ∧
    be32 sealed 0 = 256 ∧ be32 sealed 4 = 1 := by
  have valid : shortEspSa.Valid := by simp [IpSpec.IpsecSa.Valid, shortEspSa]
  obtain ⟨header, payload, ⟨after, sealed⟩, sent⟩ :=
    security_contract.sends_dummy shortEspSa valid rfl rfl (by decide +kernel)
  have rule := security_contract.sends shortEspSa 59 header payload after sealed sent
  exact ⟨header, payload, after, sealed, sent, rule.2.2.2.2.2.2.2 rfl,
    rule.2.2.2.2.1, rule.2.2.2.2.2.1⟩

#print axioms nullEspOutput_framed
#print axioms dummyPlaintext
#print axioms security_contract
#print axioms run_dummy

/-! ## The engine

The state is the configuration with the machine. `step` takes an enabled
admitted transition; the queue peeks read their heads. -/

section Engine

attribute [local instance] Classical.propDecidable

noncomputable def engine : IpSpec.Interface.Engine (IpSpec.Config × IpSpec.Machine) where
  new cfg now := if cfg.Valid then some (cfg, IpSpec.Interface.start cfg now) else none
  step st message :=
    if h : ∃ after, IpSpec.Admitted st.1 st.2 message after then
      some (st.1, Classical.choose h)
    else none
  peekReceived st := st.2.received.head?
  peekTransmitted st := st.2.transmitted.head?
  pendingIcmp st := st.2.icmpTransmitted.head?
  view st := st.2
  codec := codec
  security := ⟨crypto, secInstall, secReceive, secSend⟩

theorem engine_new (cfg : IpSpec.Config) (valid : cfg.Valid) (now : Nat) :
    engine.new cfg now = some (cfg, IpSpec.Interface.start cfg now) := by
  simp [engine, valid]

theorem engine_step (cfg : IpSpec.Config) (s : IpSpec.Machine) (message : IpSpec.Message)
    (h : ∃ after, IpSpec.Admitted cfg s message after) :
    engine.step (cfg, s) message = some (cfg, Classical.choose h) := by
  show (if h : ∃ after, IpSpec.Admitted cfg s message after then
      some (cfg, Classical.choose h) else none) = _
  exact dite_eq_left h

theorem engine_step_sound (st after : IpSpec.Config × IpSpec.Machine) (message : IpSpec.Message)
    (h : engine.step st message = some after) :
    after.1 = st.1 ∧ IpSpec.Admitted st.1 st.2 message after.2 := by
  change (if h : ∃ after, IpSpec.Admitted st.1 st.2 message after then
      some (st.1, Classical.choose h) else none) = some after at h
  split at h
  · rename_i e
    cases h
    exact ⟨rfl, Classical.choose_spec e⟩
  · cases h

end Engine

/-- A reachable state carries the configuration it was created with. -/
theorem reachable_config {cfg : IpSpec.Config} {st : IpSpec.Config × IpSpec.Machine}
    (h : engine.Reachable cfg st) : st.1 = cfg := by
  induction h with
  | initial now s valid created =>
    rw [engine_new cfg valid now] at created
    cases created
    rfl
  | step s after message _ stepped ih =>
    rw [← ih]
    exact (engine_step_sound s after message stepped).1

theorem reachable_storage {cfg : IpSpec.Config} {st : IpSpec.Config × IpSpec.Machine}
    (h : engine.Reachable cfg st) : st.2.storage ≤ cfg.stateBudget := by
  induction h with
  | initial now s valid created =>
    rw [engine_new cfg valid now] at created
    cases created
    rw [IpSpec.Interface.start_storage]
    exact Nat.zero_le _
  | step s after message reachable stepped ih =>
    have action := (engine_step_sound s after message stepped).2
    rw [reachable_config reachable] at action
    exact action.storage ih

theorem engine_obligations : IpSpec.Interface.Obligations engine where
  initializes cfg now valid := ⟨_, engine_new cfg valid now⟩
  initial cfg now s valid created := by
    rw [engine_new cfg valid now] at created
    cases created
    exact ⟨IpSpec.Interface.start_initial cfg valid now, rfl⟩
  step_sound cfg s message after reachable stepped := by
    have sound := engine_step_sound s after message stepped
    rw [reachable_config reachable] at sound
    exact sound.2
  step_progress cfg s message reachable enabled := by
    obtain ⟨c, m⟩ := s
    have hc : c = cfg := reachable_config reachable
    subst hc
    exact ⟨_, engine_step c m message enabled⟩
  capacity _ _ reachable := reachable_storage reachable
  peekReceived _ _ _ := rfl
  peekTransmitted _ _ _ := rfl
  pendingIcmp _ _ _ := rfl
  codec := codec_obligations
  security := security_contract

/-! ## Every obligation at once -/

theorem ip_satisfiable :
    Interface.Obligations codec ∧ IpSpec.Interface.Obligations engine ∧
    ∀ cfg, cfg.Valid → IpSpec.RequiredRefinement cfg engine.step engine.view
      (engine.Reachable cfg) engine.security.crypto engine.security.install
      engine.security.receive engine.security.send :=
  ⟨codec_obligations, engine_obligations, fun cfg valid => engine_obligations.refines cfg valid⟩

/-- RFC 6864 4.3 and RFC 8200 4.5 for the model: over every sequence of its
steps from a reachable state, a used Identification stays taken until its
lifetime is over, and no fragmentable datagram or set of fragments can be sent
with it. -/
theorem engine_identification (cfg : IpSpec.Config) {s after : IpSpec.Config × IpSpec.Machine}
    (reachable : engine.Reachable cfg s) (steps : engine.Steps s after)
    (k : IpSpec.Key) (free : Nat) (taken : (k, free) ∈ (engine.view s).recent)
    (live : (engine.view after).now < free) :
    (k, free) ∈ (engine.view after).recent ∧
    (∀ req bytes, k = IpSpec.Key.v4 req.source req.destination req.protocol
        (v4Identification bytes) →
      IpSpec.FreshId (engine.view after) req bytes → v4DF bytes = true) ∧
    (∀ req id packets, k = IpSpec.Key.v4 req.source req.destination req.protocol id →
      ¬ IpSpec.Fragments4 cfg (engine.view after) req id packets) ∧
    (∀ req id packets, k = IpSpec.Key.v6 req.source req.destination id →
      ¬ IpSpec.Fragments6 cfg (engine.view after) req id packets) :=
  engine_obligations.identification cfg reachable steps k free taken live

#print axioms engine_identification

/-! ## Runs: nothing is vacuous

The codec accepts RFC 791 Appendix A's first datagram with its meaning, sends
it, and rejects an empty packet. The engine, on the engine spec's example host
(`IpSpec.RfcExamples.config`), refuses TTL zero and delivers the refusal to the
caller, takes TTL seven, and sends a datagram that the link queue then hands
over. -/

namespace Runs

open IpSpec.RfcExamples (config config_valid)

theorem minimal_valid (sending : Bool := false) : Ipv4Valid RfcExamples.minimal sending := by
  have empty (e : Ipv4Error) : ¬ Ipv4OptionsError [] e sending := by
    simp [Ipv4OptionsError, frameIpv4Options]
  have area : slice RfcExamples.minimal 20 (v4HeaderLen RfcExamples.minimal - 20) = [] := by
    decide +kernel
  intro e
  cases e <;>
    simp only [Ipv4HasError, area, empty, and_false, not_false_eq_true,
      V4HeaderTrusted, ChecksumVerifies] <;>
    decide +kernel

/-- RFC 791 Appendix A, example one: the meaning the protocol spec gives it. -/
def minimalDatagram : Ipv4Datagram :=
  ⟨⟨5, 0, 21, 111, false, false, false, 0, 123, 1, 0x5342, 0xc0000201, 0xc6336402, []⟩, [42]⟩

theorem minimal_meaning (sending : Bool := false) :
    ipv4Meaning RfcExamples.minimal sending = some minimalDatagram := by
  cases sending <;> decide +kernel

/-- The receiver accepts the valid datagram, with exactly its meaning. -/
theorem run_decode_minimal : codec.decode4 RfcExamples.minimal = .ok minimalDatagram := by
  obtain ⟨d, decoded⟩ := receive4.accepts_valid _ minimal_valid
  have meaning := receive4.accepts_with_meaning _ _ decoded
  rw [minimal_meaning] at meaning
  cases meaning
  exact decoded

/-- The sender produces an allowed encoding of that datagram. -/
theorem run_encode_minimal : ∃ b, codec.encode4 minimalDatagram = some b ∧
    Ipv4SendsAs minimalDatagram b := by
  have encodes : Ipv4Encodes minimalDatagram RfcExamples.minimal := by
    refine ⟨minimal_valid true, by decide +kernel, by decide +kernel, ?_, minimal_meaning true⟩
    intro o mem
    simp [minimalDatagram] at mem
  obtain ⟨b, sent⟩ := pick_complete (R := Ipv4SendsAs) (x := minimalDatagram)
    ⟨RfcExamples.minimal, minimalDatagram, encodes, rfl⟩
  exact ⟨b, sent, pick_sound sent⟩

/-- An empty packet is truncated, a mandatory error: the receiver rejects it. -/
theorem run_encode_echo4 : ∃ bytes,
    IpSpec.Interface.encodeIcmp codec
      ⟨[192, 0, 2, 1], [192, 0, 2, 2], 0, 64, [], .v4 (.echoReply 0 1 2 [42]), false⟩ =
        some bytes ∧
    IpSpec.IcmpEncoded
      ⟨[192, 0, 2, 1], [192, 0, 2, 2], 0, 64, [], .v4 (.echoReply 0 1 2 [42]), false⟩ bytes :=
  IpSpec.Interface.encodeIcmp_complete4 codec codec_obligations _ _ rfl
    ⟨_, IpSpec.Interface.echoReplyBody_encodes⟩

def echoSource6 : Bytes := [32, 1] ++ List.replicate 13 0 ++ [1]
def echoDestination6 : Bytes := [32, 1] ++ List.replicate 13 0 ++ [2]

def echoBody6 : Bytes :=
  (withChecksum (pseudoHeader6 (IpSpec.Interface.addr6 echoSource6)
    (IpSpec.Interface.addr6 echoDestination6) 9 nhIcmpv6 ++
    [129, 0, 0, 0, 0, 1, 0, 2, 42]) 42).drop 40

theorem echoBody6_encodes :
    Icmp6Encodes (IpSpec.Interface.addr6 echoSource6)
      (IpSpec.Interface.addr6 echoDestination6) (.echoReply 0 1 2 [42]) echoBody6 := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro error
  cases error <;> unfold Icmp6HasError <;>
    (try unfold Icmp6ChecksumVerifies ChecksumVerifies) <;> decide +kernel

theorem run_encode_echo6 : ∃ bytes,
    IpSpec.Interface.encodeIcmp codec
      ⟨echoSource6, echoDestination6, 0, 64, [], .v6 (.echoReply 0 1 2 [42]), true⟩ =
        some bytes ∧
    IpSpec.IcmpEncoded
      ⟨echoSource6, echoDestination6, 0, 64, [], .v6 (.echoReply 0 1 2 [42]), true⟩ bytes :=
  IpSpec.Interface.encodeIcmp_complete6 codec codec_obligations _ _ trivial rfl
    (by decide +kernel) (by decide +kernel) ⟨_, echoBody6_encodes⟩

#print axioms run_encode_echo4
#print axioms echoBody6_encodes
#print axioms run_encode_echo6

theorem run_reject_empty : ∃ e, codec.decode4 [] = .error e :=
  receive4.rejects_when_required [] ⟨.truncated, by unfold Ipv4HasError; decide, rfl⟩

/-- The public message operation cannot consume an output without returning
it, even when the caller submits an internal take message explicitly. -/
theorem run_public_take_refused (state : IpSpec.Config × IpSpec.Machine) :
    engine.api.submit state .takeReceived = none ∧
    engine.api.submit state .takeTransmitted = none := engine.api_take_refused state

/-- Actual input calls cannot deliver the previously accepted malformed
Record Route packet. The codec rejects the same packet. -/
theorem run_input_rejected (after : IpSpec.Config × IpSpec.Machine)
    (taken : engine.input
      (IpSpec.Interface.shortRecordRouteConfig,
        IpSpec.Interface.start IpSpec.Interface.shortRecordRouteConfig 0)
      (.ipv4 IpSpec.Interface.shortRecordRoute .unicast) = some after) :
    after.2.received = [] ∧
      ∃ error, codec.decode4 IpSpec.Interface.shortRecordRoute = .error error := by
  refine ⟨?_, IpSpec.Interface.shortRecordRoute_codec_rejected codec codec_obligations⟩
  have action := (engine_step_sound _ _ _ taken).2
  generalize after.2 = result at action ⊢
  cases action with
  | accept raw => exact IpSpec.Interface.shortRecordRoute_not_delivered raw
  | congested => rfl

abbrev s0 : IpSpec.Machine := IpSpec.Interface.start config 0

theorem s0_reachable : engine.Reachable config (config, s0) :=
  .initial 0 _ config_valid (engine_new config config_valid 0)

/-- For this witness the projection is the actual retained machine. An
arbitrary number of malformed inputs leaves the complete state unchanged. -/
theorem run_empty6_many (count : Nat) :
    ∃ after, IpSpec.Interface.MalformedInputs engine count (config, s0) after ∧
      after = (config, s0) := by
  obtain ⟨after, inputs, reachable, same⟩ :=
    IpSpec.Interface.malformed6_no_growth engine_obligations config s0_reachable count
  exact ⟨after, inputs, Prod.ext (reachable_config reachable) same⟩

/-- This budget holds one real ARP input, rather than making admission
vacuous. Further input is consumed without retaining another queue item. -/
def oneArpConfig : IpSpec.Config := { config with stateBudget := 21 }
def oneArpStart : IpSpec.Machine := IpSpec.Interface.start oneArpConfig 0
def oneArpFull : IpSpec.Machine := oneArpStart.emit (.arp IpSpec.Interface.peerArp)

theorem oneArp_valid : oneArpConfig.Valid := by
  have valid := config_valid
  cases valid
  constructor <;> assumption

theorem oneArp_room : oneArpFull.storage = oneArpConfig.stateBudget := by decide +kernel

theorem arp_first {after : IpSpec.Machine}
    (h : IpSpec.Admitted oneArpConfig oneArpStart (.arp IpSpec.Interface.peerArp) after) :
    after = oneArpFull := by
  cases h with
  | accept action => exact IpSpec.Interface.peerArp_forced action
  | congested _ _ full =>
    exact False.elim (full ⟨oneArpFull, .arp _ _ IpSpec.Interface.peerArp_valid, by decide +kernel⟩)

theorem arp_full {after : IpSpec.Machine}
    (h : IpSpec.Admitted oneArpConfig oneArpFull (.arp IpSpec.Interface.peerArp) after) :
    after = oneArpFull := by
  cases h with
  | accept action room =>
    rw [IpSpec.Interface.peerArp_forced action] at room
    have impossible : ¬ (oneArpFull.emit (.arp IpSpec.Interface.peerArp)).storage ≤
        oneArpConfig.stateBudget := by decide +kernel
    exact False.elim (impossible room)
  | congested => rfl

theorem run_arp_first : engine.input (oneArpConfig, oneArpStart) (.arp IpSpec.Interface.peerArp) =
    some (oneArpConfig, oneArpFull) := by
  have enabled : ∃ after,
      IpSpec.Admitted oneArpConfig oneArpStart (.arp IpSpec.Interface.peerArp) after :=
    ⟨oneArpFull, .accept (.arp _ _ IpSpec.Interface.peerArp_valid) (by decide +kernel)⟩
  change engine.step (oneArpConfig, oneArpStart) (.arp IpSpec.Interface.peerArp) = _
  rw [engine_step _ _ _ enabled, arp_first (Classical.choose_spec enabled)]

theorem run_arp_full : engine.input (oneArpConfig, oneArpFull) (.arp IpSpec.Interface.peerArp) =
    some (oneArpConfig, oneArpFull) := by
  have enabled : ∃ after,
      IpSpec.Admitted oneArpConfig oneArpFull (.arp IpSpec.Interface.peerArp) after :=
    IpSpec.admitted_lower trivial ⟨_, .arp _ _ IpSpec.Interface.peerArp_valid⟩
  change engine.step (oneArpConfig, oneArpFull) (.arp IpSpec.Interface.peerArp) = _
  rw [engine_step _ _ _ enabled, arp_full (Classical.choose_spec enabled)]

inductive ArpFlood : Nat → IpSpec.Config × IpSpec.Machine → IpSpec.Config × IpSpec.Machine → Prop where
  | zero (s) : ArpFlood 0 s s
  | next (count s middle after)
      (input : engine.input s (.arp IpSpec.Interface.peerArp) = some middle)
      (rest : ArpFlood count middle after) : ArpFlood (count + 1) s after

/-- Actual public calls for arbitrary input volume keep the same full state,
including the saved configuration. No queue-draining assumption is used. -/
theorem run_arp_flood (count : Nat) :
    ArpFlood count (oneArpConfig, oneArpFull) (oneArpConfig, oneArpFull) := by
  induction count with
  | zero => exact .zero _
  | succ n ih => exact .next n _ _ _ run_arp_full ih

theorem run_arp_drain : engine.receive (oneArpConfig, oneArpFull) =
    some (.arp IpSpec.Interface.peerArp, (oneArpConfig, oneArpStart)) := by
  have enabled : ∃ after, IpSpec.Admitted oneArpConfig oneArpFull .takeReceived after :=
    ⟨oneArpStart, .accept (.receive _ _ [] rfl) (by decide +kernel)⟩
  have same : Classical.choose enabled = oneArpStart := by
    have action := (Classical.choose_spec enabled).upper (by simp [IpSpec.Message.lower])
    generalize Classical.choose enabled = after at action ⊢
    cases action with
    | receive o rest head =>
      have queue : oneArpFull.received = [.arp IpSpec.Interface.peerArp] := rfl
      rw [queue] at head
      cases head
      rfl
  unfold IpSpec.Interface.Engine.receive
  rw [show engine.peekReceived (oneArpConfig, oneArpFull) =
    some (.arp IpSpec.Interface.peerArp) from rfl, engine_step _ _ _ enabled, same]
  rfl

/-- The same full state refuses an upper request that would retain an output.
Busy leaves the state with the caller; it does not queue another refusal. -/
theorem run_busy : engine.submit (oneArpConfig, oneArpFull) (.setTtl 0) = none := by
  classical
  have disabled : ¬ ∃ after, IpSpec.Admitted oneArpConfig oneArpFull (.setTtl 0) after := by
    rintro ⟨after, h⟩
    cases h with
    | accept action room =>
      cases action with
      | setTtl ok => omega
      | setTtlRefused => exact (by decide +kernel :
          ¬ (oneArpFull.emit (.refusedSetting 0)).storage ≤ oneArpConfig.stateBudget) room
    | congested lower => exact lower
  change (if h : ∃ after, IpSpec.Admitted oneArpConfig oneArpFull (.setTtl 0) after then
    some (oneArpConfig, Classical.choose h) else none) = none
  exact dite_eq_right disabled

/-- TTL zero has only the refusal (RFC 1122 3.2.1.7). -/
theorem setTtl0_refused (s after : IpSpec.Machine)
    (h : IpSpec.Transition config s (.setTtl 0) after) :
    after = s.emit (.refusedSetting 0) := by
  cases h
  case setTtl ok => exact absurd ok.1 (Nat.lt_irrefl 0)
  case setTtlRefused => rfl

/-- TTL seven has only the setting. -/
theorem setTtl7_taken (s after : IpSpec.Machine)
    (h : IpSpec.Transition config s (.setTtl 7) after) :
    after = { s with ttl := 7 } := by
  cases h
  case setTtl => rfl
  case setTtlRefused bad => exact absurd ⟨by decide, by decide⟩ bad

theorem run_refuse_ttl0 :
    engine.step (config, s0) (.setTtl 0) = some (config, s0.emit (.refusedSetting 0)) := by
  have enabled : ∃ after, IpSpec.Admitted config s0 (.setTtl 0) after :=
    ⟨_, .accept (.setTtlRefused _ 0 (by decide)) (by decide +kernel)⟩
  rw [engine_step _ _ _ enabled, setTtl0_refused _ _
    ((Classical.choose_spec enabled).upper (by simp [IpSpec.Message.lower]))]

/-- Taking from the receive queue removes only its head. -/
theorem take_received (s after : IpSpec.Machine) (o : IpSpec.Output) (rest : List IpSpec.Output)
    (head : s.received = o :: rest) (h : IpSpec.Transition config s .takeReceived after) :
    after = { s with received := rest } := by
  cases h with
  | receive o' rest' head' => rw [head] at head'; cases head'; rfl

/-- The refusal reaches the caller through the receive queue. -/
theorem run_refusal_delivered :
    engine.receive (config, s0.emit (.refusedSetting 0)) =
      some (.refusedSetting 0, (config, s0)) := by
  have enabled :
      ∃ after, IpSpec.Admitted config (s0.emit (.refusedSetting 0)) .takeReceived after :=
    ⟨_, .accept (.receive _ (.refusedSetting 0) [] rfl) (by decide +kernel)⟩
  have taken := take_received _ _ _ [] rfl
    ((Classical.choose_spec enabled).upper (by simp [IpSpec.Message.lower]))
  unfold IpSpec.Interface.Engine.receive
  rw [show engine.peekReceived (config, s0.emit (.refusedSetting 0)) =
      some (.refusedSetting 0) from rfl, engine_step _ _ _ enabled, taken]
  rfl

theorem run_take_ttl7 :
    engine.step (config, s0) (.setTtl 7) = some (config, { s0 with ttl := 7 }) := by
  have enabled : ∃ after, IpSpec.Admitted config s0 (.setTtl 7) after :=
    ⟨_, .accept (.setTtl _ 7 ⟨by decide, by decide⟩) (by decide +kernel)⟩
  rw [engine_step _ _ _ enabled, setTtl7_taken _ _
    ((Classical.choose_spec enabled).upper (by simp [IpSpec.Message.lower]))]

/-- An ordinary public message still makes progress through the wrapper. -/
theorem run_submit_ttl7 :
    engine.submit (config, s0) (.setTtl 7) = some (config, { s0 with ttl := 7 }) :=
  run_take_ttl7

/-- A UDP datagram from this host to a neighbor on its subnet, Don't Fragment set. -/
def request : IpSpec.Send :=
  { ipv6 := false, source := [198, 51, 100, 2], destination := [198, 51, 100, 7],
    protocol := 17, tos := 0, hopLimit := none, dontFragment := true, options := [],
    payload := [1, 2, 3, 4] }

def requestBytes : List UInt8 :=
  withChecksum [0x45, 0, 0, 24, 0, 0, 0x40, 0, 64, 17, 0, 0,
    198, 51, 100, 2, 198, 51, 100, 7] 10 ++ [1, 2, 3, 4]

theorem request_sendable : IpSpec.Sendable4 config s0 request := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (fun v h => by cases h), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, Or.inl (by decide +kernel)⟩ <;> first
  | decide +kernel
  | simp [IpSpec.SendOptions4, IpSpec.wireOptions4, IpSpec.originOptions4,
        request, IpSpec.Send.source, IpSpec.Send.options, IpSpec.stampArea, FictionetSpec.Ip.Ipv4OptionsError,
        FictionetSpec.Ip.frameIpv4Options]

theorem request_emits : IpSpec.Emits4 s0 request requestBytes := by
  unfold IpSpec.Emits4 ChecksumVerifies
  decide +kernel

theorem request_fresh : IpSpec.FreshId s0 request requestBytes := Or.inl (by decide +kernel)

theorem request_route : IpSpec.NextHop config s0 false request.source request.destination
    request.tos request.destination s0.routes :=
  .direct (by decide +kernel)

/-- From `s0`, every transition on this send queues at least one frame for the
link: the refusal is ruled out because the request is sendable. -/
theorem request_transmits (after : IpSpec.Machine)
    (h : IpSpec.Transition config s0 (.send request) after) : after.transmitted ≠ [] := by
  cases h
  case send4 => simp
  case send6 => simp
  case sendFragments4 fragments _ =>
    simp only [ne_eq, List.append_eq_nil_iff, List.map_eq_nil_iff, not_and]
    exact fun _ => fragments.2.1
  case sendFragments6 fragments _ =>
    simp only [ne_eq, List.append_eq_nil_iff, List.map_eq_nil_iff, not_and]
    exact fun _ => fragments.2.2.2.1
  case refuse bad => exact absurd request_sendable bad.1

/-- The engine sends the datagram, and the link queue hands over a frame. -/
theorem run_send :
    ∃ st, engine.step (config, s0) (.send request) = some st ∧ engine.Reachable config st ∧
      ∃ frame st', engine.transmit st = some (frame, st') := by
  have enabled : ∃ after, IpSpec.Admitted config s0 (.send request) after :=
    ⟨_, .accept (.send4 _ request requestBytes _ _ request_sendable request_emits request_fresh
      request_route) (by decide +kernel)⟩
  refine ⟨_, engine_step _ _ _ enabled, .step _ _ _ s0_reachable (engine_step _ _ _ enabled), ?_⟩
  have queued := request_transmits _
    ((Classical.choose_spec enabled).upper (by simp [IpSpec.Message.lower]))
  cases hq : (Classical.choose enabled).transmitted with
  | nil => exact absurd hq queued
  | cons frame rest =>
    have more : ∃ after, IpSpec.Admitted config (Classical.choose enabled) .takeTransmitted after :=
      ⟨_, .accept (.transmitted _ frame rest hq)
        (Nat.le_trans (IpSpec.Interface.storage_transmit _ _ _ hq)
          ((Classical.choose_spec enabled).storage (by decide +kernel)))⟩
    refine ⟨frame, (config, Classical.choose more), ?_⟩
    unfold IpSpec.Interface.Engine.transmit
    rw [show engine.peekTransmitted (config, Classical.choose enabled) = some frame by
      show (Classical.choose enabled).transmitted.head? = some frame
      rw [hq]; rfl, engine_step _ _ _ more]
    rfl

end Runs

end IpSatisfiable

#print axioms IpSatisfiable.ip_satisfiable
#print axioms IpSatisfiable.Runs.run_public_take_refused
#print axioms IpSatisfiable.Runs.run_input_rejected
#print axioms IpSatisfiable.Runs.run_submit_ttl7
#print axioms IpSatisfiable.Runs.run_empty6_many
#print axioms IpSatisfiable.spi_from_sa
#print axioms IpSatisfiable.Runs.run_decode_minimal
#print axioms IpSatisfiable.Runs.run_encode_minimal
#print axioms IpSatisfiable.Runs.run_reject_empty
#print axioms IpSatisfiable.Runs.run_refuse_ttl0
#print axioms IpSatisfiable.Runs.run_refusal_delivered
#print axioms IpSatisfiable.Runs.run_take_ttl7
#print axioms IpSatisfiable.Runs.run_send
#print axioms IpSatisfiable.reachable_storage
#print axioms IpSatisfiable.Runs.run_arp_first
#print axioms IpSatisfiable.Runs.run_arp_full
#print axioms IpSatisfiable.Runs.run_arp_flood
#print axioms IpSatisfiable.Runs.run_arp_drain
#print axioms IpSatisfiable.Runs.run_busy
