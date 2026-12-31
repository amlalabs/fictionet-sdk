import Ip.Facts.EncodeUnique
import Ip.Facts.Overwrite
import RfcFormIpHostDraws4

/-! # The first message that an event makes the host owe is no later fragment

`Ev.owes` of an event is one ICMP message, whole or cut in fragments in their order. The first fragment has the offset 0 (RFC 791
3.2, RFC 8200 4.5), and an IPv6 message with an upper layer that the node reads is no later fragment itself. So no event of the host
makes the rest of a datagram owed without its start (`owes_first`). -/

open Machines

namespace FictionetSpec.Ip.Host.Whole

/-- The messages owed are none, or the first is no later fragment. -/
def FirstWhole (owe : List StackBoundary.Frame) : Prop := ∀ f ∈ owe.head?, laterFragment f = false

/-! ## IPv4 -/

/-- A datagram with the offset 0 is no later fragment. -/
theorem whole4 {d : Ipv4Datagram} {f : StackBoundary.Frame} (encodes : Ipv4Encodes d f.bytes)
    (zero : d.header.fragmentOffset.toNat = 0) :
    laterFragment f = false := by
  obtain ⟨valid, -, -, -, meaning⟩ := encodes
  have version := valid .badVersion
  unfold ipv4Meaning at meaning
  dsimp only at meaning
  split at meaning
  · next shape =>
    split at meaning
    · cases meaning
      have small : v4FragmentOffset f.bytes < 2 ^ 13 := Nat.mod_lt _ (by decide)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at zero
      simp only [Ipv4HasError, v4Version, not_and, Decidable.not_not] at version
      have four := version (by omega)
      simp [laterFragment, frameKey, four, key4, zero]
    · cases meaning
  · cases meaning

private theorem first_reply4 {limit : Nat} {out : Ipv4Datagram} {owe : List StackBoundary.Frame}
    (carries : Carries4Reply limit out owe)
    (zero : out.header.fragmentOffset.toNat = 0) : FirstWhole owe := by
  rcases carries with ⟨f, rfl, one, -⟩ | ⟨-, dgs, ⟨-, some_, -, -, -, all⟩, count, each⟩
  · rintro _ ⟨⟩; exact whole4 one.1 zero
  · intro f here
    cases dgs with
    | nil => exact (some_ rfl).elim
    | cons d dgs =>
      cases owe with
      | nil => cases here
      | cons g owe =>
        cases here
        have place := (all 0 d rfl).2.2.2.1
        exact whole4 (each (d, _) List.mem_cons_self).1.1 (by simpa [zero] using place)

/-! ## IPv6 -/

private theorem walk_first {c : Ipv6Config} {pl nh nhPos pos base : Nat} {fromHeader : Bool} {l : Bytes} {tail : Ipv6Tail}
    (ok : (walkChain c pl nh nhPos fromHeader pos l base).result = .ok tail) :
    (∀ e ∈ (walkChain c pl nh nhPos fromHeader pos l base).exts.head?, e.pos = pos) ∧
      (nh = 44 → (∃ e ∈ (walkChain c pl nh nhPos fromHeader pos l base).exts, ∃ o m i, e.ext = .fragment o m i) ∧
        8 ≤ l.length ∧ ∀ n off, tail = .upper n off → be16 l 2 / 8 = 0) := by
  generalize is : walkChain c pl nh nhPos fromHeader pos l base = walk at ok ⊢
  rw [walkChain] at is
  by_cases fragment : nh = 44
  · subst fragment
    simp only [nhNoNext, nhHopByHop, nhDestination, nhRouting, nhFragment, Nat.reduceEqDiff, ↓reduceIte, false_and, or_self] at is
    repeat' split at is
    all_goals subst is
    all_goals first
      | cases ok; done
      | cases ok
        refine ⟨by simp, fun _ => ⟨⟨_, List.mem_cons_self, _, _, _, rfl⟩, by omega, by simp_all⟩⟩
      | refine ⟨by simp, fun _ => ⟨⟨_, List.mem_cons_self, _, _, _, rfl⟩, by omega, by simp_all⟩⟩
  · refine ⟨?_, fun no => (fragment no).elim⟩
    simp only [nhFragment, fragment, ↓reduceIte] at is
    split at is
    · subst is; simp
    split at is
    · subst is; simp
    split at is
    · split at is
      · subst is; cases ok
      split at is
      · split at is
        · split at is <;> subst is
          · cases ok
          · simp
        · split at is <;> subst is
          · cases ok
          · simp
      · subst is; cases ok
    repeat' split at is
    all_goals subst is; simp

/-- The first extension header read stands right behind the IPv6 header, and a Fragment header there is among those read. -/
private theorem read_first {c : Ipv6Config} {b : List UInt8} {p : Ipv6Packet} (meaning : ipv6Meaning c b = some p) :
    (40 ≤ b.length ∧ byteAt b 0 / 16 = 6) ∧ (∀ e ∈ p.exts.head?, e.pos = 40) ∧
      (v6NextHeader b = 44 → ∃ e ∈ p.exts, ∃ o m i, e.ext = .fragment o m i) ∧
      (∀ n off, p.tail = .upper n off → v6NextHeader b = 44 → fragOffset b 40 = 0) := by
  unfold ipv6Meaning at meaning
  split at meaning
  · next shape =>
    split at meaning
    · next tail walked =>
      cases meaning
      have plain : ipv6Walk c b = walkChain c (v6PacketPayloadLength b) (v6NextHeader b) 6 true 40 (v6Payload b)
          (v6PayloadLength b) := by
        unfold ipv6Walk at walked ⊢
        split
        · next jumbo =>
          rw [ite_eq_left jumbo] at walked
          split at walked
          · cases walked
          split at walked
          · cases walked
          dsimp only at walked
          split at walked <;> cases walked
        · rfl
      rw [plain] at walked
      obtain ⟨at_, fragment⟩ := walk_first walked
      dsimp only
      rw [plain]
      refine ⟨⟨shape.1, shape.2.2⟩, at_, fun is => (fragment is).1, fun n off upper is => ?_⟩
      obtain ⟨-, long, zero⟩ := fragment is
      have := zero n off upper
      have in_ {i : Nat} (inside : i < 8) : byteAt (v6Payload b) i = byteAt b (40 + i) := by
        unfold v6Payload slice at long ⊢
        rw [List.length_take] at long
        unfold byteAt
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
      rw [fragOffset, Witness.be16_eq]
      rwa [Witness.be16_eq, in_ (by omega), in_ (by omega)] at this
    · cases meaning
  · cases meaning

private theorem whole_of_six {f : StackBoundary.Frame} (six : 40 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 6)
    (zero : v6NextHeader f.bytes = 44 → fragOffset f.bytes 40 = 0) : laterFragment f = false := by
  simp only [laterFragment, frameKey, ge_iff_le, decide_eq_true six, ite_true, key6, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
      bne_eq_false_iff_eq]
  exact Decidable.not_or_of_imp zero

/-- A packet that is cut has no Fragment header behind its IPv6 header. -/
theorem split_next {c : Ipv6Config} {upperLen : Nat} {out : List UInt8} {parts : Ipv6Parts}
    (split : Ipv6Split c upperLen out parts) :
    v6NextHeader out ≠ 44 := fun is =>
  let ⟨_, encodes, _, plain, _⟩ := split
  let ⟨_, _, named, _⟩ := read_first encodes.2.2.1
  let ⟨e, inside, o, m, i, fragment⟩ := named is
  plain e inside o m i fragment

/-- An IPv6 packet with an ICMPv6 message is no later fragment. -/
theorem whole6 {c : Ipv6Config} {p : Ipv6Packet} {f : StackBoundary.Frame} {off : Nat} (encodes : Ipv6Encodes c p f.bytes)
    (upper : p.tail = .upper nhIcmpv6 off) : laterFragment f = false :=
  let ⟨six, _, _, zero⟩ := read_first encodes.2.2.1
  whole_of_six six (zero _ _ upper)

/-- A fragment has the octets of the IPv6 header of its datagram, but the length and the field that names the Fragment header: the
IPv6 header's own, and then nothing stands between the two, or one behind that header. -/
private theorem piece_octets {c : Ipv6Config} {upperLen mtu : Nat} {out pkt : List UInt8} {pkts : List Bytes} {ident : BitVec 32}
    {parts : Ipv6Parts} (split : Ipv6Split c upperLen out parts) (fragments : Ipv6Fragmentation mtu ident parts pkts)
        (here : pkt ∈ pkts) :
    (parts.nhField = 6 ∧ parts.perFragment.length ≤ 40 ∨ 40 ≤ parts.nhField) ∧ 40 ≤ pkt.length ∧ 40 ≤ out.length ∧
      ∀ k, k < 4 ∨ 6 ≤ k ∧ k < 40 → k ≠ parts.nhField → pkt[k]? = out[k]? := by
  obtain ⟨p, encodes, -, plain, -, per, field, -⟩ := split
  obtain ⟨six, first, named, -⟩ := read_first encodes.2.2.1
  have places : parts.nhField = 6 ∧ parts.perFragment.length ≤ 40 ∨ 40 ≤ parts.nhField := by
    rw [field]
    split
    · next h last => exact .inr (of_decide_eq_true (List.mem_filter.mp (List.mem_of_getLast? last)).2).2
    · next none_ =>
      refine .inl ⟨rfl, ?_⟩
      have empty := List.getLast?_eq_none_iff.mp none_
      rw [per, List.length_take]
      cases exts : p.exts with
      | nil => simp
      | cons e rest =>
        have at_ := first e (by rw [exts]; rfl)
        have out_ := List.filter_eq_nil_iff.mp empty e (by rw [exts]; exact List.mem_cons_self)
        rw [exts] at out_
        simp only [decide_eq_true_eq, at_] at out_
        omega
  obtain ⟨n, cut⟩ : ∃ n, parts.perFragment = out.take n := ⟨_, per⟩
  clear per field
  obtain ⟨pieces, two, same, -, long, within, -, -, all⟩ := fragments
  obtain ⟨i, inside, rfl⟩ := List.mem_iff_getElem.mp here
  have made := (all i (pieces[i]'(by omega)) _ (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem inside)).2.2.2.2.2.1
  have inner := Witness.overwrite_length (v := [44]) (Nat.succ_le_of_lt within)
  generalize written : natBytes 2 (parts.perFragment.length - 40 + 8 + _ + _) = length at made
  have two : length.length = 2 := by rw [← written]; simp [natBytes]
  have whole := Witness.overwrite_length (off := 4) (v := length) (b := overwrite parts.perFragment parts.nhField [44]) (by omega)
  refine ⟨places, by rw [made]; simp; omega, six.1, fun k inside clear => ?_⟩
  rw [made, List.append_assoc, List.append_assoc, List.getElem?_append_left (by omega), Witness.overwrite_outside (by omega)
      (by omega),
    Witness.overwrite_outside (Nat.succ_le_of_lt within) (by simp; omega), cut, List.getElem?_take_of_lt (by
      rw [cut, List.length_take] at long; omega)]

/-- The first fragment has the offset 0 behind its IPv6 header, or an extension header there that is no Fragment header. -/
private theorem whole_piece6 {c : Ipv6Config} {upperLen mtu : Nat} {out pkt : List UInt8} {pkts : List Bytes} {ident : BitVec 32}
    {parts : Ipv6Parts} (split : Ipv6Split c upperLen out parts) (fragments : Ipv6Fragmentation mtu ident parts (pkt :: pkts)) :
    (40 ≤ pkt.length ∧ byteAt pkt 0 / 16 = 6) ∧ (v6NextHeader pkt = 44 → fragOffset pkt 40 = 0) := by
  obtain ⟨places, long, -, kept⟩ := piece_octets split fragments List.mem_cons_self
  obtain ⟨p, encodes, -, plain, -⟩ := split
  obtain ⟨six, -, named, -⟩ := read_first encodes.2.2.1
  refine ⟨⟨long, by unfold byteAt; rw [kept 0 (.inl (by omega)) (by omega)]; exact six.2⟩, fun is => ?_⟩
  rcases places with ⟨near, short⟩ | far
  · obtain ⟨pieces, two, same, -, exact_, within, -, -, all⟩ := fragments
    have made := (all 0 (pieces[0]'(by omega)) pkt (List.getElem?_eq_getElem _) rfl).2.2.2.2.2.1
    have more : ¬ 0 + 1 = pieces.length := by omega
    simp only [ite_true, more, ite_false] at made
    have inner := Witness.overwrite_length (v := [44]) (Nat.succ_le_of_lt within)
    generalize written : natBytes 2 _ = length at made
    have two : length.length = 2 := by rw [← written]; simp [natBytes]
    have whole := Witness.overwrite_length (off := 4) (v := length) (b := overwrite parts.perFragment parts.nhField [44]) (by omega)
    obtain ⟨next, others, joined⟩ : ∃ next others,
        pkt = overwrite (overwrite parts.perFragment parts.nhField [44]) 4 length ++ next :: 0 :: 0 :: 1 :: others :=
      ⟨_, _, by rw [made]; simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl⟩
    have at_ (i : Nat) : byteAt pkt (40 + i) = byteAt (next :: 0 :: 0 :: 1 :: others) i := by
      unfold byteAt
      rw [joined, List.getElem?_append_right (by omega)]
      congr 3
      omega
    rw [fragOffset, Witness.be16_eq, at_ 2, at_ 3]
    simp [byteAt]
  · have header : v6NextHeader pkt = v6NextHeader out := by unfold v6NextHeader byteAt; rw [kept 6 (.inr (by omega)) (by omega)]
    obtain ⟨e, inside, o, m, i, fragment⟩ := named (header ▸ is)
    exact (plain e inside o m i fragment).elim

private theorem first_reply6 {cfg : HostConfig} {limit : Nat} {out : List UInt8} {owe : List StackBoundary.Frame}
    {ident : Option (BitVec 32)}
    {c : Ipv6Config} {p : Ipv6Packet} {off : Nat} (carries : Carries6Reply cfg limit out owe ident) (encodes : Ipv6Encodes c p out)
    (upper : p.tail = .upper nhIcmpv6 off) : FirstWhole owe := by
  rcases carries with ⟨-, f, rfl, rfl, -⟩ | ⟨i, upperLen, parts, pkts, -, split, fragments, count, each⟩
  · rintro _ ⟨⟩; exact whole6 encodes upper
  · intro f here
    cases owe with
    | nil => cases here
    | cons g owe =>
      cases here
      cases pkts with
      | nil => cases count
      | cons pkt pkts =>
        have bytes : f.bytes = pkt := (each (pkt, _) List.mem_cons_self).1
        exact whole_of_six (bytes ▸ (whole_piece6 split fragments).1) (bytes ▸ (whole_piece6 split fragments).2)

/-- The messages owed are none, or one IPv6 packet with an ICMPv6 message, whole or cut. -/
def Reply6 (owe : List StackBoundary.Frame) : Prop :=
  owe = [] ∨ ∃ cfg limit out ident c p off, Carries6Reply cfg limit out owe ident ∧ Ipv6Encodes c p out ∧ p.tail = .upper nhIcmpv6
      off

theorem Reply6.first {owe : List StackBoundary.Frame} (reply : Reply6 owe) : FirstWhole owe := by
  obtain rfl | ⟨_, _, _, _, _, _, _, carries, encodes, upper⟩ := reply
  · exact nofun
  · exact first_reply6 carries encodes upper

theorem reply_error6 {cfg : HostConfig} {c : Ipv6Config} {n : Ipv6NodeAddresses} {a : Ipv6Arrival} {cause : Icmp6Cause}
    {required : Prop} {burst perSecond now : Nat} {past : List Nat} {report : Option (Bytes × Icmp6Message)}
    {owe : Option StackBoundary.Frame}
    (shape : match report, owe with
      | none, none => True
      | some (out, _), some f => f.bytes = out ∧ f.tos = trafficClass6 out
      | _, _ => False)
    (sent : Icmp6ReportFor c n a cause required burst perSecond now past report) : Reply6 owe.toList := by
  cases owe with
  | none => exact .inl rfl
  | some g =>
    cases report with
    | none => cases shape
    | some r =>
      obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨_, _, encodes, -, upper, -⟩, -⟩ := sent
      exact .inr ⟨cfg, _, _, none, _, _, _, .inl ⟨rfl, g, rfl, shape.1, le_refl _, shape.2⟩, encodes, upper⟩

/-! ## The events -/

variable {cfg : HostConfig} {ch : Choices} {q q' : State} {e : Ev}

/-- The messages owed are none, or one IPv4 datagram that is no fragment, whole or cut. -/
def Reply4 (owe : List StackBoundary.Frame) : Prop :=
  owe = [] ∨ ∃ limit out, Carries4Reply limit out owe ∧ out.header.fragmentOffset.toNat = 0

theorem Reply4.first {owe : List StackBoundary.Frame} (reply : Reply4 owe) : FirstWhole owe := by
  obtain rfl | ⟨_, _, carries, zero⟩ := reply
  · exact nofun
  · exact first_reply4 carries zero

/-- An IPv4 error is one datagram, also where its quote is cut. -/
theorem reply_error4 {limit : Nat} {orig : List UInt8} {full out : Ipv4Datagram} {ctx : Icmp4ErrorContext} {a : Ipv4Arrival}
    {cause : Icmp4Cause} {x : Icmp4Message} {owe : List StackBoundary.Frame} (cut : out = full ∨ QuoteCut limit orig full out)
    (carries : Carries4Reply limit out owe) (error : Icmp4ErrorResponse ctx a cause full x) : Reply4 owe := by
  refine .inr ⟨_, _, carries, ?_⟩
  obtain ⟨-, -, -, -, -, -, whole, -⟩ := error
  rcases cut with rfl | ⟨-, -, -, header⟩
  · exact whole.1
  · rw [header]; exact whole.1

theorem reply_answer4 {now : Nat} {st st' : HostPaths} {p : List UInt8} {link : StackBoundary.LinkCast} {act : Icmp4Action}
    {owe : List StackBoundary.Frame} {cache : Pmtu4Cache} {longest : Nat}
    (answer : Answer4 cfg ch now st cache longest p link act owe st') : Reply4 owe := by
  by_cases accepted : IcmpAccepted4 cfg p link ch.timestampOption
  · obtain ⟨d, _, sound, bad⟩ := answer.1 accepted
    by_cases wrong : ∃ e, Icmp4HasError d.payload e
    · exact .inl (bad wrong).2.1
    obtain ⟨x, _, _, _, _, _, _, _, ⟨_, _, _, action⟩, owes⟩ := sound (not_exists.mp wrong)
    cases act with
    | reply out =>
      refine owes.1.elim (fun carries => .inr ⟨_, _, carries, ?_⟩) fun silent => .inl silent.1
      cases x <;> dsimp only at action <;> grind [EchoReplyFor, TimestampReplyFor, Ipv4Whole]
    | toTransport _ y => cases y <;> exact .inl owes.1
    | _ => exact .inl owes.1
  · exact .inl (answer.2 accepted).2.1

private theorem reply_answer6 {now : Nat} {st st' : HostPaths} {sent6 : List (List UInt8 × List UInt8)}
    {frag frag' : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × Bytes)} {p : List UInt8} {position room slots : Nat}
    {act : Icmp6Action} {owe : List StackBoundary.Frame} {had : Bool}
    {heldSource : List UInt8 → Bool}
    (answer : Answer6 cfg ch now st sent6 frag room p position act owe frag' st' had slots heldSource) : Reply6 owe := by
  by_cases wrong : ∃ e, Icmp6HasError (addr6 (source6 p)) (addr6 (destination6 p)) (slice p position (limit6 p - position)) e
  · exact .inl (answer.2 wrong).2.1
  obtain ⟨x, _, _, _, allowed, owes⟩ := answer.1 (not_exists.mp wrong)
  cases act with
  | reply out =>
    refine owes.1.elim (fun ⟨_, carries, _⟩ => ?_) fun silent => .inl silent.1
    split_ifs at allowed
    have echo : ∃ src dst m loopback, Icmp6EchoReplyFor (protocolConfig6 cfg) (nodeAddresses cfg) src dst m out loopback := by
      cases x with
      | echoRequest =>
        simp only [Icmp6AllowedAction, Icmp6MessageAction] at allowed
        split at allowed
        · exact nomatch allowed.2
        · obtain ⟨-, ⟨_, ⟨⟩, echo⟩ | ⟨silent, -⟩⟩ := allowed
          · exact ⟨_, _, _, _, echo⟩
          · cases silent
      | _ =>
        simp only [Icmp6AllowedAction, Icmp6MessageAction] at allowed
        repeat' split at allowed
        all_goals exact nomatch allowed.2
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, encodes, _, upper, _⟩, _⟩ := echo
    exact .inr ⟨_, _, _, _, _, _, _, carries, encodes, upper⟩
  | toUpperLayer _ y => cases y <;> exact .inl owes.1
  | _ => exact .inl owes.1

/-- What an event makes the host owe is one ICMP message or none. -/
theorem owes_reply {H : Hosts} (step : HostStep H ch q e q') : Reply4 e.owes ∨ Reply6 e.owes := by
  cases e with
  | icmp4 =>
    obtain ⟨_, _, _, _, _, answer, _⟩ := step
    exact .inl (reply_answer4 answer)
  | completeReasmIcmp4 =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, answer, _⟩ := step
    exact .inl (reply_answer4 answer)
  | icmp6 =>
    obtain ⟨_, _, _, _, _, answer, _⟩ := step
    exact .inr (reply_answer6 answer)
  | completeReasmIcmp6 =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, answer, _⟩ := step
    exact .inr (reply_answer6 answer)
  | handBack4 =>
    obtain ⟨rfl | ⟨_, _, _, cut, carries, error⟩, _⟩ := step
    · exact .inl (.inl rfl)
    · exact .inl (reply_error4 cut carries error)
  | expireReasm4 =>
    obtain ⟨_, _, _, _, _, ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, cut, carries, error⟩, _⟩ := step
    · exact .inl (.inl rfl)
    · exact .inl (reply_error4 cut carries error)
  | reject6 =>
    obtain ⟨⟨_, _, ⟨_, sent⟩, shape⟩ | ⟨rfl, _⟩, _⟩ := step
    · exact .inr (reply_error6 (cfg := H.now q) shape sent)
    · exact .inl (.inl rfl)
  | completeReasmReject6 =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, ⟨_, sent⟩, shape⟩ | ⟨rfl, _⟩, _⟩ := step
    · exact .inr (reply_error6 (cfg := H.now q) shape sent)
    · exact .inl (.inl rfl)
  | handBack6 =>
    obtain ⟨⟨_, _, _, _, _, _, _, sent, shape⟩ | ⟨rfl, _⟩, _⟩ := step
    · exact .inr (reply_error6 (cfg := H.now q) shape sent)
    · exact .inl (.inl rfl)
  | expireReasm6 now k owe =>
    obtain ⟨_, _, _, _, _, answer, _⟩ := step
    cases owe with
    | none => exact .inl (.inl rfl)
    | some f =>
      obtain ⟨_, _, _, _, _, _, sent, rfl, shape⟩ := answer
      exact .inr (reply_error6 (cfg := H.now q) (report := some (_, _)) (owe := some f) shape sent)
  | _ => exact .inl (.inl rfl)

/-- **No event makes the rest of a datagram owed without its start.** -/
theorem owes_first {H : Hosts} (step : HostStep H ch q e q') : FirstWhole e.owes :=
  (owes_reply step).elim Reply4.first Reply6.first

end FictionetSpec.Ip.Host.Whole
