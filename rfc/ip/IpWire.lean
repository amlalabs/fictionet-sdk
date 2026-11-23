import IpReceive4
import IpReceive6

/-!
# Encoding then decoding (RFC 791 3.1, RFC 8200 3, 4)

For every receiver that meets the receive contract:

* IPv6: every packet a sender encodes (`Ipv6Encodes`) is accepted with exactly
  that packet (`ipv6_encode_decode`).
* IPv4: every datagram a sender encodes is accepted with exactly that
  datagram, unless the receiver must reject it (`ipv4_encode_decode`). The
  exception is real: `Ipv4Encodes` lets a sender emit a Timestamp option
  whose next slot is only partly there, and RFC 791 3.1 makes every receiver
  discard that datagram ("If there is some room but not enough room for a full
  timestamp to be inserted ... the original datagram is considered to be in
  error and is discarded"). `timestamp_partial_slot` is such a datagram. The
  receive rules that a sender's encoding may still break are exactly those
  two Timestamp rules (`sentError_receiveOnly`).
* A well-formed message has one meaning: two receivers that meet the contract
  and both accept the same octets give the same datagram or packet
  (`ipv4_one_meaning`, `ipv6_one_meaning`).
-/

namespace FictionetSpec.Ip
namespace Witness

/-! ## IPv4 -/

/-- An option that interprets has the value `decodeIpv4Option` gives it, in
either mode. -/
theorem interpretAll_value {items : List (Nat × RawOption)} {s : Bool}
    {os : List (Nat × Ipv4Option)} (h : interpretAll items s = .ok os) :
    os = items.map (fun x => (x.1, decodeIpv4Option x.2)) := by
  induction items generalizing os with
  | nil => cases h; rfl
  | cons hd tl ih =>
    obtain ⟨p0, r0⟩ := hd
    unfold interpretAll interpretIpv4Option at h
    cases he : ipv4OptionErrors p0 r0 s with
    | cons e es => rw [he] at h; cases h
    | nil =>
      rw [he] at h
      cases ht : interpretAll tl s with
      | error e => rw [ht] at h; cases h
      | ok os' =>
        rw [ht] at h
        cases h
        rw [ih ht]
        rfl

/-- The meaning does not depend on the mode when both modes give one. -/
theorem meaning_mode {b : Bytes} {d d' : Ipv4Datagram} (sent : ipv4Meaning b true = some d)
    (received : ipv4Meaning b false = some d') : d = d' := by
  unfold ipv4Meaning at sent received
  dsimp only at sent received
  split at sent
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by assumption))] at received
    split at sent
    · rename_i os hs
      split at received
      · rename_i os' hr
        rw [interpretAll_value hs] at sent
        rw [interpretAll_value hr] at received
        rw [← Option.some.inj sent, ← Option.some.inj received]
      · cases received
    · cases sent
  · cases sent

/-- A receive-mode error of octets the sender's rules accept is one of the
Timestamp rules RFC 791 3.1 applies at the next processing node, and those
are must-reject. -/
theorem sentError_receiveOnly {b : Bytes} {e : Ipv4Error} (valid : Ipv4Valid b true)
    (h : Ipv4HasError b e) :
    e.mandatory = true ∧ ∃ p r, (p, r) ∈ (frame4 b).items ∧ e ∈ ipv4OptionErrors p r false ∧
      e ∉ ipv4OptionErrors p r true := by
  cases k : optionKind e with
  | false =>
    -- the header rules do not depend on the mode
    exfalso
    apply valid e
    cases e <;> simp [optionKind] at k <;> exact h
  | true =>
    obtain ⟨trusted, opts⟩ := (hasError_option k).mp h
    rcases opts with f | ⟨p, r, mem, err⟩ | dup | two | pad
    · exact absurd ((hasError_option k).mpr ⟨trusted, Or.inl f⟩) (valid e)
    · refine ⟨(optionErrors_kind p r false e err).2, p, r, mem, err, fun sentErr => ?_⟩
      exact valid e ((hasError_option k).mpr ⟨trusted, Or.inr (Or.inl ⟨p, r, mem, sentErr⟩)⟩)
    · obtain ⟨i, j, p1, p2, r1, r2, k', h1, h2, h3, h4, h5, _, h6⟩ := dup
      exact absurd ((hasError_option k).mpr ⟨trusted,
        Or.inr (Or.inr (Or.inl ⟨i, j, p1, p2, r1, r2, k', h1, h2, h3, h4, h5, Or.inr rfl, h6⟩))⟩)
        (valid e)
    · exact absurd ((hasError_option k).mpr ⟨trusted, Or.inr (Or.inr (Or.inr (Or.inl two)))⟩)
        (valid e)
    · exact absurd ((hasError_option k).mpr ⟨trusted, Or.inr (Or.inr (Or.inr (Or.inr pad)))⟩)
        (valid e)

/-- Encoding then decoding: a datagram a sender encodes is accepted by every
receiver that meets the contract, with the datagram encoded, unless the
receiver must reject it. -/
theorem ipv4_encode_decode {dec : Bytes → Except Ipv4Error Ipv4Datagram}
    (c : Ipv4ReceiverContract dec) {d : Ipv4Datagram} {b : Bytes} (h : Ipv4Encodes d b)
    (accepted : ¬ Ipv4MustReject b) : dec b = .ok d := by
  have valid : Ipv4Valid b := fun e he =>
    accepted ⟨e, he, (sentError_receiveOnly h.1 he).1⟩
  obtain ⟨d', hd⟩ := c.accepts_valid b valid
  have := meaning_mode h.2.2.2.2 (c.accepts_with_meaning b d' hd)
  subst this
  exact hd

/-- Two receivers that meet the contract give accepted octets one meaning. -/
theorem ipv4_one_meaning {dec dec' : Bytes → Except Ipv4Error Ipv4Datagram}
    (c : Ipv4ReceiverContract dec) (c' : Ipv4ReceiverContract dec') {b : Bytes}
    {d d' : Ipv4Datagram} (h : dec b = .ok d) (h' : dec' b = .ok d') : d = d' := by
  have := (c.accepts_with_meaning b d h).symm.trans (c'.accepts_with_meaning b d' h')
  exact Option.some.inj this

/-- A 32-octet header (IHL 8) whose only option is an Internet Timestamp of
length 10 with flag 0 and pointer 9: one 4-octet stamp recorded, two octets
left, so "some room but not enough room for a full timestamp" (RFC 791 3.1).
End of Option List and one octet of zero padding fill the header. -/
def partialSlot : Bytes :=
  withChecksum
    ([0x48, 0, 0, 32, 0, 1, 0x40, 0, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] ++
      [68, 10, 9, 0, 0x80, 0, 0, 1, 0, 0, 0, 0]) 10

theorem partialSlot_items :
    (frame4 partialSlot).items = [(20, .tlv 68 10 [9, 0, 0x80, 0, 0, 1, 0, 0]), (30, .single 0)] := by
  decide +kernel

theorem partialSlot_padding : (frame4 partialSlot).padding = [0] := by decide +kernel

theorem partialSlot_error : (frame4 partialSlot).error = none := by decide +kernel

theorem partialSlot_sendValid : Ipv4Valid partialSlot true := by
  intro e he
  have trusted : V4HeaderTrusted partialSlot := by
    unfold V4HeaderTrusted ChecksumVerifies; decide +kernel
  cases k : optionKind e with
  | false =>
    cases e with
    | truncated => revert he; simp only [Ipv4HasError]; decide +kernel
    | badVersion => revert he; simp only [Ipv4HasError]; decide +kernel
    | badIhl => revert he; simp only [Ipv4HasError]; decide +kernel
    | badChecksum => revert he; simp only [Ipv4HasError, ChecksumVerifies]; decide +kernel
    | badTotalLength =>
      revert he; simp only [Ipv4HasError, V4HeaderTrusted, ChecksumVerifies]; decide +kernel
    | reservedFlag =>
      revert he; simp only [Ipv4HasError, V4HeaderTrusted, ChecksumVerifies]; decide +kernel
    | fragmentMisaligned =>
      revert he; simp only [Ipv4HasError, V4HeaderTrusted, ChecksumVerifies]; decide +kernel
    | _ => simp [optionKind] at k
  | true =>
    obtain ⟨-, opts⟩ := (hasError_option k).mp he
    have hitems := partialSlot_items
    have hpad := partialSlot_padding
    have herr := partialSlot_error
    unfold frame4 at hitems hpad herr
    unfold Ipv4OptionsError at opts
    simp only [hitems, hpad, herr] at opts
    rcases opts with f | ⟨p, r, mem, err⟩ | ⟨i, j, pi, pj, ri, rj, kk, lt, hi, hj, ki, kj, -⟩ |
        ⟨i, j, pi, pj, ri, rj, lt, hi, hj, si, sj, -, -⟩ | ⟨kk, lt, nz, -⟩
    · cases f
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
      rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have none : ipv4OptionErrors 20 (.tlv 68 10 [9, 0, 0x80, 0, 0, 1, 0, 0]) true = [] := by
          decide +kernel
        rw [none] at err; cases err
      · simp [ipv4OptionErrors] at err
    · match j, hj with
      | 1, hj =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hj
        obtain ⟨-, rfl⟩ := hj
        simp [decodeIpv4Option, Ipv4Option.onceKind] at kj
      | 0, _ => omega
      | j + 2, hj => simp at hj
    · match j, hj with
      | 1, hj =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hj
        obtain ⟨-, rfl⟩ := hj
        simp [decodeIpv4Option, Ipv4Option.isSourceRoute] at sj
      | 0, _ => omega
      | j + 2, hj => simp at hj
    · simp only [List.length_cons, List.length_nil] at lt
      have : kk = 0 := by omega
      subst this
      exact nz rfl

/-- The datagram is one a sender may emit, and every receiver must reject it.
So encoding then decoding gives the datagram back only for encodings that
break no receive rule, as RFC 791 3.1 says. -/
theorem timestamp_partial_slot :
    ∃ d, Ipv4Encodes d partialSlot ∧ Ipv4MustReject partialSlot := by
  have defined : (ipv4Meaning partialSlot true).isSome = true := by decide +kernel
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp defined
  refine ⟨d, ⟨partialSlot_sendValid, by decide +kernel, by decide +kernel, ?_, hd⟩, ?_⟩
  · have opts : d.header.options = [.timestamp 9 0 0 [0x80, 0, 0, 1, 0, 0], .endOfList] := by
      have value : (ipv4Meaning partialSlot true).map (fun d => d.header.options) =
          some [.timestamp 9 0 0 [0x80, 0, 0, 1, 0, 0], .endOfList] := by decide +kernel
      rw [hd] at value
      exact Option.some.inj value
    rw [opts]
    intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> trivial
  · refine ⟨.optionNoRoom 22, (hasError_option rfl).mpr ⟨?_, ?_⟩, rfl⟩
    · unfold V4HeaderTrusted ChecksumVerifies; decide +kernel
    · refine Or.inr (Or.inl ⟨20, .tlv 68 10 [9, 0, 0x80, 0, 0, 1, 0, 0], ?_, ?_⟩)
      · show _ ∈ (frame4 partialSlot).items
        rw [partialSlot_items]; simp
      · decide +kernel

/-! ## IPv6 -/

/-- Encoding then decoding: every packet a sender encodes is accepted by every
receiver that meets the contract, with the packet encoded. -/
theorem ipv6_encode_decode {cfg : Ipv6Config} {dec : Bytes → Except Ipv6Error Ipv6Packet}
    (c : Ipv6ReceiverContract cfg dec) {p : Ipv6Packet} {b : Bytes} (h : Ipv6Encodes cfg p b) :
    dec b = .ok p := by
  obtain ⟨p', hp⟩ := c.accepts_valid b h.1
  have := (c.accepts_with_meaning b p' hp).symm.trans h.2.2.1
  cases Option.some.inj this
  exact hp

theorem ipv6_one_meaning {cfg : Ipv6Config} {dec dec' : Bytes → Except Ipv6Error Ipv6Packet}
    (c : Ipv6ReceiverContract cfg dec) (c' : Ipv6ReceiverContract cfg dec') {b : Bytes}
    {p p' : Ipv6Packet} (h : dec b = .ok p) (h' : dec' b = .ok p') : p = p' :=
  Option.some.inj ((c.accepts_with_meaning b p h).symm.trans (c'.accepts_with_meaning b p' h'))

end Witness
end FictionetSpec.Ip
