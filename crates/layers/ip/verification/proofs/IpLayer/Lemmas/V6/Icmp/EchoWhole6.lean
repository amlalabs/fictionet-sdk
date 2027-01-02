import IpLayer.Lemmas.V6.Icmp.V6Told

/-! # An ICMPv6 message in a packet put together from fragments (`v6.echo_whole`)

The host answers an Echo Request (`v6_echo_whole_reads`). Any other message that IP did not hold for a transport leaves
no reply. A Packet Too Big can lower the estimate (`unanswered_whole6`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `v6.echo_whole` with its message read. -/
theorem v6_echo_whole_reads (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) {p : Slice U8} {header : fictionet_proto_ip.ipv6.Packet}
    {at_ reply most : Usize} {read : Option fictionet_proto_ip.icmp.Message} (reads : v6.message_of header at_ p = ok read)
    (replies : v6.HEADER + core.num.Usize.saturating_sub header.end at_ = ok reply)
    (longest : icmp.Icmp.longest mem host.icmp = ok most) :
    v6.echo_whole mem host now header at_ p =
      match read with
      | some (.V6EchoRequest _ request) =>
        if reply > most then v6.echo mem host header at_ request p
        else do
          let (room, host1) ← Host.room_for_answer mem host now reply
          if room then v6.echo mem host1 header at_ request p else ok host1
      | some (.V6PacketTooBig mtu) =>
        do let i ← lift (UScalar.cast .Usize mtu)
           if i >= v6.MTU_MIN then v6.echo_path mem host now header at_ p mtu else ok host
      | _ => ok host := by
  conv_lhs => unfold v6.echo_whole; rw [reads, bind_ok]
  cases read with
  | none => rfl
  | some message => cases message <;> simp only [lift, bind_ok, replies, longest]

/-- With another message than an Echo Request it looks at a Packet Too Big alone. -/
theorem v6_echo_whole_other (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) {p : Slice U8} {header : fictionet_proto_ip.ipv6.Packet}
    {at_ : Usize} {read : fictionet_proto_ip.icmp.Message} (reads : v6.message_of header at_ p = ok (some read))
    (request : ¬ ∃ code echo, read = .V6EchoRequest code echo) :
    v6.echo_whole mem host now header at_ p =
      match read with
      | .V6PacketTooBig mtu =>
        do let i ← lift (UScalar.cast .Usize mtu)
           if i >= v6.MTU_MIN then v6.echo_path mem host now header at_ p mtu else ok host
      | _ => ok host := by
  conv_lhs => unfold v6.echo_whole; rw [reads, bind_ok]
  cases read <;> first | rfl | exact absurd ⟨_, _, rfl⟩ request

/-- **The rules ask for no answer to a message `x` that is no Echo Request.** `quiet`: nothing in it is for a
transport, or it is a Packet Too Big below 1280 octets (RFC 8201 4). -/
theorem unanswered6 {cfg : HostConfig} (q : Whole.State) (now : Nat) {p : List UInt8} {at_ : Nat} {x : Icmp6Message}
    (clean : ∀ e, ¬ Icmp6HasError (addr6 (source6 p)) (addr6 (destination6 p)) (slice p at_ (limit6 p - at_)) e)
    (means : icmp6Meaning (slice p at_ (limit6 p - at_)) = some x)
    (excluded : ∀ mtu quote, x = .packetTooBig mtu quote → ipv6MinMtu ≤ mtu.toNat →
      deliveredQuotedProtocol6 quote ≠ some 58)
    (other : ∀ code ident sequence data, x ≠ .echoRequest code ident sequence data)
    (quiet : RecvIcmp6 cfg p .none true ∨ ∃ mtu quote,
      icmp6Meaning (slice p at_ (limit6 p - at_)) = some (.packetTooBig mtu quote) ∧ mtu.toNat < ipv6MinMtu) :
    ∃ act, Answer6 (q.cfg6 cfg) ipChoices now q.paths q.sent6 q.sent6Frag (room6 cfg q) p at_ act [] q.sent6Frag q.paths true
        q.pmtu6Slots
          (heldSource := fun src => q.six.held.any (fun a => src == a.1)) ∧
      ∀ protocol y, act = .toUpperLayer protocol y → RecvIcmp6 cfg p .none true := by
  have goes : ∀ {act} (refused : Bool), (refused = true → ∃ mtu quote, x = .packetTooBig mtu quote ∧
        (mtu.toNat < ipv6MinMtu ∨ (source6 quote, destination6 quote) ∉ q.sent6)) →
      Icmp6AllowedAction (protocolConfig6 cfg) ipChoices.recognizes6 refused (nodeAddresses cfg)
        (addr6 (source6 p)) (addr6 (destination6 p)) (slice p at_ (limit6 p - at_)) x act false true →
      (match act with
        | .reply _ => False
        | .toUpperLayer _ _ => RecvIcmp6 cfg p .none true
        | _ => True) →
      ∃ act, Answer6 (q.cfg6 cfg) ipChoices now q.paths q.sent6 q.sent6Frag (room6 cfg q) p at_ act [] q.sent6Frag q.paths true
          q.pmtu6Slots
            (heldSource := fun src => q.six.held.any (fun a => src == a.1)) ∧
        ∀ protocol y, act = .toUpperLayer protocol y → RecvIcmp6 cfg p .none true := by
    intro act refused small allowed up
    refine ⟨act, answer_unchanged clean means small allowed ?_ ?_, ?_⟩
    · rintro _ rfl; exact up
    · rintro mtu quote rfl icmp
      have tiny : mtu.toNat < ipv6MinMtu := Nat.lt_of_not_ge fun le => excluded _ _ rfl le icmp
      refine ⟨?_, tiny⟩
      simpa [Icmp6AllowedAction, means, tiny] using allowed
    · rintro _ _ rfl
      exact up
  cases about : errorQuote6 x with
  | some quote =>
    by_cases small : ∃ mtu quote, x = .packetTooBig mtu quote ∧ mtu.toNat < ipv6MinMtu
    · obtain ⟨mtu, quote, rfl, small⟩ := small
      exact goes (act := .discard) true (fun _ => ⟨_, _, rfl, .inl small⟩) (by simp [Icmp6AllowedAction, means]) trivial
    · have up := quiet.resolve_right fun ⟨mtu, quote, again, less⟩ =>
        small ⟨mtu, quote, Option.some.inj (means.symm.trans again), less⟩
      have allowed := error_allowed (cfg := protocolConfig6 cfg) (n := nodeAddresses cfg)
        (source := addr6 (source6 p)) (destination := addr6 (destination6 p)) (fragments := true) means about
        fun mtu quote same => by by_contra less; exact small ⟨mtu, quote, same, by omega⟩
      refine goes false nofun allowed ?_
      cases deliveredQuotedProtocol6 quote with
      | none => trivial
      | some => exact up
  | none =>
    cases x with
    | echoRequest => exact absurd rfl (other _ _ _ _)
    | echoReply code ident sequence data =>
      refine goes (act := .toIcmpUser (.echoReply code ident sequence data)) false nofun ?_ trivial
      have fragment : icmp6NdNoFragmentType (icmpType (slice p at_ (limit6 p - at_))) = false := by
        rw [type_of_meaning means]; decide
      simp [Icmp6AllowedAction, Icmp6MessageAction, means, fragment]
    | otherInformational =>
      exact goes (act := .discard) false nofun
        (by simp [Icmp6AllowedAction, Icmp6MessageAction, means, ipChoices, RfcFormIpReading.ipHostChoices]) trivial
    | _ => cases about

/-- Reassembly has ruled out transport delivery and an Echo Request. The
remaining message may update the path table, including at offset zero. -/
theorem unanswered_whole6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {cfg : HostConfig} {q : Whole.State} (now : U64)
    {p : Slice U8} {h : fictionet_proto_ip.ipv6.Packet} {at_ : Usize} {read : fictionet_proto_ip.icmp.Message}
    (message : Placed6 p h at_) (reads : v6.message_of h at_ p = ok (some read))
    (request : ¬ ∃ code echo, read = .V6EchoRequest code echo)
    (quiet : RecvIcmp6 cfg (wire p.val) .none true ∨ ∃ mtu quote,
      icmp6Meaning (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)) =
        some (.packetTooBig mtu quote) ∧ mtu.toNat < ipv6MinMtu)
    {post : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → HostPaths → Prop}
    (keep : post host q.paths) (reports : Reports mem host cfg q now h at_ p post) :
    ∃ out paths act, v6.echo_whole mem host now h at_ p = ok out ∧ post out paths ∧
      Answer6 (q.cfg6 cfg) ipChoices now.val q.paths q.sent6 q.sent6Frag (room6 cfg q) (wire p.val) at_.val
        act [] q.sent6Frag paths true q.pmtu6Slots (held6 q) ∧
      (∀ protocol y, act = .toUpperLayer protocol y → RecvIcmp6 cfg (wire p.val) .none true) ∧
      ∀ code ident sequence data, icmp6Meaning (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)) ≠
        some (.echoRequest code ident sequence data) := by
  let m := slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)
  obtain ⟨read', ran, facts⟩ := v6_message_of_spec h at_ p message.long message.fits message.inside
    message.source message.destination message.limit
  cases Library.ok_inj (reads.symm.trans ran)
  obtain ⟨clean, -, means⟩ := facts
  have run := v6_echo_whole_other mem host now reads request
  have other : ∀ code ident sequence data, icmp6Meaning m ≠ some (.echoRequest code ident sequence data) := by
    intro code ident sequence data asks
    rw [asks] at means
    cases read with
    | V6EchoRequest code echo => exact request ⟨code, echo, rfl⟩
    | V6Unknown => dsimp only at means; split at means <;> cases means
    | _ => cases means
  have normal : (∀ mtu quote, icmp6Meaning m = some (.packetTooBig mtu quote) → ipv6MinMtu ≤ mtu.toNat →
        deliveredQuotedProtocol6 quote ≠ some 58) →
      ∃ act, Answer6 (q.cfg6 cfg) ipChoices now.val q.paths q.sent6 q.sent6Frag (room6 cfg q) (wire p.val)
        at_.val act [] q.sent6Frag q.paths true q.pmtu6Slots (held6 q) ∧
        ∀ protocol y, act = .toUpperLayer protocol y → RecvIcmp6 cfg (wire p.val) .none true := by
    intro excluded
    obtain ⟨x, reads⟩ : ∃ x, icmp6Meaning m = some x :=
      Option.ne_none_iff_exists'.mp (icmp6Meaning_ne_none_of_no_error _ _ _ clean)
    exact unanswered6 q now.val clean reads (by rintro _ _ rfl; exact excluded _ _ reads)
      (by rintro _ _ _ _ rfl; exact other _ _ _ _ reads) quiet
  by_cases big : ∃ mtu, read = .V6PacketTooBig mtu
  · obtain ⟨mtu, rfl⟩ := big
    simp only [lift, bind_ok] at run means
    have value : (UScalar.cast .Usize mtu : Usize).val = mtu.val := U32.cast_Usize_val_eq mtu
    have least : v6.MTU_MIN.val = 1280 := by rw [IpEffect.v6_MTU_MIN_eq]; rfl
    split at run
    · have report := reports mtu (by scalar_tac) means
      by_cases icmp : deliveredQuotedProtocol6 (m.drop 8) = some 58
      · rw [ite_eq_left icmp] at report
        obtain ⟨out, paths, apply_, left, effect⟩ := report
        exact ⟨_, _, .discard, run.trans apply_, left, answer_report clean means icmp effect, nofun, other⟩
      · rw [ite_eq_right icmp] at report
        obtain ⟨act, answer, up⟩ := normal (by
          intro _ _ read _; cases Option.some.inj (means.symm.trans read); exact icmp)
        exact ⟨_, _, act, run.trans report, keep, answer, up, other⟩
    · obtain ⟨act, answer, up⟩ := normal (by
        intro _ _ read large
        cases Option.some.inj (means.symm.trans read)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu), ipv6MinMtu] at large
        scalar_tac)
      exact ⟨_, _, act, run, keep, answer, up, other⟩
  · have same : v6.echo_whole mem host now h at_ p = ok host := by
      rw [run]
      cases read <;> first | rfl | exact absurd ⟨_, rfl⟩ big
    obtain ⟨act, answer, up⟩ := normal (by
      intro _ _ read'
      rw [read'] at means
      cases read with
      | V6PacketTooBig mtu => exact absurd ⟨mtu, rfl⟩ big
      | V6Unknown => dsimp only at means; split at means <;> cases means
      | _ => cases means)
    exact ⟨_, _, act, same, keep, answer, up, other⟩

end IpLayerV6
