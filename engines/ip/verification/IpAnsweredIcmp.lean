import IpAnsweredHoles

/-!
# The head of the ICMP queue against a full budget

Spec-only. An ICMP message waiting in the queue is charged its addresses,
options and message body (`IcmpOutgoing.storage`). Sending it puts the whole
datagram in the transmit queue: the same octets and the IP and ICMP headers
besides. So sending grows the state, and when the budget is full to the
octet the oldest message has no admitted step (`emitIcmp_budget_full`, for an
IPv4 message that goes whole). Only the head's own emission releases ICMP
queue storage, so when nothing else is held (queues pulled, deliveries
released, histories expired) no neighbor can make room, and every later ICMP
message waits behind it.
-/

namespace IpSpec

/-- An encoded ICMP message of at least its eight header octets is at least
four octets longer than what the queue charges for it. -/
theorem icmp4Message_storage (b : List UInt8) (header : 8 ≤ b.length) :
    (IcmpMessage.v4 (icmp4Message b)).storage + 4 ≤ b.length := by
  unfold icmp4Message
  simp only []
  split <;> (simp [IcmpMessage.storage]; omega)

theorem icmp6Message_storage (b : List UInt8) (header : 8 ≤ b.length) :
    (IcmpMessage.v6 (icmp6Message b)).storage + 4 ≤ b.length := by
  unfold icmp6Message
  simp only []
  split <;> (try split) <;> (simp [IcmpMessage.storage]; omega)

/-- What `IcmpEncoded` says about size: the encoding is at least four octets
longer than the queued message's charge. -/
theorem icmpEncoded_storage {o : IcmpOutgoing} {payload : List UInt8}
    (encoded : IcmpEncoded o payload) : o.message.storage + 4 ≤ payload.length := by
  obtain ⟨header, enc, _⟩ := encoded
  cases hm : o.message with
  | v4 m =>
    rw [hm] at enc
    simp only at enc
    rw [← enc]
    exact icmp4Message_storage payload header
  | v6 m =>
    rw [hm] at enc
    simp only at enc
    rw [← enc]
    exact icmp6Message_storage payload header

/-- A next hop never shrinks the route cache. -/
theorem nextHop_routes_storage {cfg : Config} {s : Machine} {v : Bool} {src dst hop : List UInt8}
    {t : Nat} {routes : List Route} (route : NextHop cfg s v src dst t hop routes) :
    storageList (fun r : Route => r.destination.length + r.gateway.length) s.routes ≤
      storageList (fun r : Route => r.destination.length + r.gateway.length) routes := by
  cases route with
  | direct _ => exact Nat.le_refl _
  | cached _ _ _ => exact Nat.le_refl _
  | default _ _ _ _ =>
    rw [storageList_append]
    omega

/-- Hole 7. The oldest ICMP message is an IPv4 one that goes whole, and the
budget is full to the octet with no sent history and no remembered
Identification to expire. Then `.emitIcmp` has no admitted step: sent, the
datagram holds the queued octets and twenty-eight header octets more; with
no route or too large to go whole, the refusal holds the encoded message, at
least four octets more than the queue entry. -/
theorem emitIcmp_budget_full {cfg : Config} {s : Machine} {o : IcmpOutgoing}
    {rest : List IcmpOutgoing} (head : s.icmpTransmitted = o :: rest) (family : o.ipv6 = false)
    (whole : o.fragment = false) (full : s.storage = cfg.stateBudget) (sent : s.sent = [])
    (recent : s.recent = []) : ¬ ∃ after, Admitted cfg s .emitIcmp after := by
  rintro ⟨after, h⟩
  simp only [Machine.storage, head, sent, recent, storageList_cons, storageList_nil,
    Frame.nextHop, Frame.bytes,
    IcmpOutgoing.storage] at full
  cases h with
  | congested lower _ _ => exact False.elim lower
  | accept tr fits =>
    unfold Machine.Fits at fits
    obtain ⟨budget, _⟩ := fits
    cases tr with
    | emitIcmp4 _ _ payload bytes hop routes head' _ encoded emits _ _ route =>
      rw [head] at head'
      cases head'
      have ms := icmpEncoded_storage encoded
      have rt := nextHop_routes_storage route.1
      have len : bytes.length = 20 + 4 * ((o.options.length + 3) / 4) + payload.length := emits.1
      have hs : source4 bytes = o.source := emits.2.2.2.2.2.2.2.2.2.2.1
      have hd : destination4 bytes = o.destination := emits.2.2.2.2.2.2.2.2.2.2.2.1
      have ls : o.source.length ≤ 4 := by
        have := congrArg List.length hs
        simp [source4, FictionetSpec.Ip.slice] at this
        omega
      have ld : o.destination.length ≤ 4 := by
        have := congrArg List.length hd
        simp [destination4, FictionetSpec.Ip.slice] at this
        omega
      simp only [Machine.storage, storageList_append, storageList_cons, storageList_nil,
        Frame.nextHop, Frame.bytes] at budget
      omega
    | emitIcmp4Fragments _ _ _ _ _ _ _ head' _ _ fragment _ _ _ =>
      rw [head] at head'
      cases head'
      rw [whole] at fragment
      cases fragment
    | emitIcmp6 _ _ _ _ _ _ head' family' _ _ _ _ _ =>
      rw [head] at head'
      cases head'
      rw [family] at family'
      cases family'
    | emitIcmp6Fragments _ _ _ _ _ _ _ head' _ _ fragment _ _ _ =>
      rw [head] at head'
      cases head'
      rw [whole] at fragment
      cases fragment
    | emitIcmpNoRoute _ _ payload head' encoded _ =>
      rw [head] at head'
      cases head'
      have ms := icmpEncoded_storage encoded
      have octets : (Output.refused (o.request payload)).storage =
          o.source.length + o.destination.length + o.options.length + payload.length := rfl
      rw [emit_storage, octets] at budget
      simp only [Machine.storage, Frame.nextHop, Frame.bytes] at budget
      omega
    | emitIcmpTooMany _ _ _ _ _ head' _ _ fragment _ _ _ =>
      rw [head] at head'
      cases head'
      rw [whole] at fragment
      cases fragment
    | emitIcmpTooLarge _ _ payload _ _ head' _ encoded _ _ _ =>
      rw [head] at head'
      cases head'
      have ms := icmpEncoded_storage encoded
      have octets : (Output.refused (o.request payload)).storage =
          o.source.length + o.destination.length + o.options.length + payload.length := rfl
      rw [emit_storage, octets] at budget
      simp only [Machine.storage, Frame.nextHop, Frame.bytes] at budget
      omega

end IpSpec

#print axioms IpSpec.emitIcmp_budget_full
