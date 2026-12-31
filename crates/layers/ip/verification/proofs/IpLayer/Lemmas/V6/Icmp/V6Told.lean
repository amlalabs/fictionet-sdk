import IpLayer.Lemmas.V6.Icmp.Reported
import IpLayer.Lemmas.V6.Base.DecodeRead
import IpLayer.Lemmas.V6.Icmp.MessageType
import IpLayer.Lemmas.V6.Icmp.V6MessageOf
import IpLayer.Lemmas.SpecFields.StepArrive
import IpLayer.Effect.Constants

/-! # An ICMPv6 message that is no Echo Request (`v6.icmp`)

Only an Echo Reply quote can change the path estimates. What it hands up is what the rules' event hands up, for any host that takes
the packet in. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The octets of the upper layer in the packet `p` stand from `at_` to `header.end`, and `header` has the addresses
of `p`. -/
structure Placed6 (p : Slice U8) (header : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) : Prop where
  long : 40 ≤ p.length
  after : 40 ≤ at_.val
  fits : at_.val ≤ header.end.val
  inside : header.end.val ≤ p.length
  bound : header.end.val ≤ U32.max
  limit : header.end.val = limit6 (wire p.val)
  source : header.source.val = v6Src (wire p.val)
  destination : header.destination.val = v6Dst (wire p.val)

theorem Placed6.of_decode {p : Slice U8} {header : fictionet_proto_ip.ipv6.Packet} {protocol : U8} {at_ : Usize}
    (decode : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok header))
    (upper : header.tail = .Upper protocol at_) (bound : header.end.val ≤ U32.max) : Placed6 p header at_ := by
  obtain ⟨whole, limit, inside, source, destination, -, -⟩ := decode6_readback p header decode
  obtain ⟨after, fits⟩ := decode6_upper_inside decode upper
  exact ⟨by simpa [wire_length] using whole.1, after, fits, inside, bound, limit, source, destination⟩

/-- The packet `p` has the ICMPv6 message `at_` to `header.end`. -/
structure Message6 (p : Slice U8) (header : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) : Prop
    extends Placed6 p header at_ where
  decode : fictionet_proto_ip.ipv6.decode
    fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok header)
  upper : header.tail = .Upper 58#u8 at_
  version : v6Version (wire p.val) = 6

theorem Message6.of_decode {p : Slice U8} {header : fictionet_proto_ip.ipv6.Packet} {at_ : Usize}
    (decode : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok header))
    (upper : header.tail = .Upper 58#u8 at_) (bound : header.end.val ≤ U32.max) : Message6 p header at_ :=
  ⟨.of_decode decode upper bound, decode, upper, (decode6_readback p header decode).1.2.1⟩

/-- `v6.icmp` with its packet and its message read. -/
theorem v6_icmp_reads (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (fragments : Bool) {p : Slice U8}
    {h : fictionet_proto_ip.ipv6.Packet} {at_ : Usize} {read : Option fictionet_proto_ip.icmp.Message}
    (message : Message6 p h at_) (reads : v6.message_of h at_ p = ok read) :
    v6.icmp mem host now fragments p =
      match read with
      | none => ok (.Done, host)
      | some (.V6DestinationUnreachable _) | some (.V6TimeExceeded _) | some (.V6ParameterProblem _ _) =>
        do let o1 ← v6.quoted h at_ fragments p
           match o1 with | none => ok (.Done, host) | some e => ok (.Up e, host)
      | some (.V6PacketTooBig mtu) =>
        do let i ← lift (UScalar.cast .Usize mtu)
           if i < v6.MTU_MIN then ok (.Done, host)
           else do let host1 ← v6.echo_path mem host now h at_ p mtu
                   let o1 ← v6.quoted h at_ fragments p
                   match o1 with | none => ok (.Done, host1) | some e => ok (.Up e, host1)
      | some (.V6EchoRequest _ req) =>
        do let host1 ← v6.echo mem host h at_ req p; ok (.Done, host1)
      | some (.V6EchoReply _) => ok (.Done, host)
      | some (.V6Unknown k _) =>
        if k < 128#u8 then
          do let o1 ← v6.quoted h at_ fragments p
             match o1 with | none => ok (.Done, host) | some e => ok (.Up e, host)
        else ok (.Done, host)
      | some _ => ok (.Done, host) := by
  obtain ⟨-, decode, upper, -⟩ := message
  rcases h with ⟨end_, tail, field_, src_, dst_⟩
  dsimp only at upper
  subst upper
  unfold v6.icmp
  conv_lhs => rw [decode, bind_ok]; dsimp only; rw [reads, bind_ok]
  cases read with
  | none => rfl
  | some message =>
    cases message with
    | V6Unknown k c =>
      unfold v6.error_kind; dsimp only
      by_cases low : k < 128#u8 <;> simp only [low, bind_ok, ↓reduceIte, Bool.false_eq_true]; rfl
    | V6EchoRequest _ _ => rfl
    | V6DestinationUnreachable _ | V6TimeExceeded _ | V6ParameterProblem _ _ | V6PacketTooBig _ =>
      simp only [v6.error_kind, bind_ok, ↓reduceIte]; rfl
    | V6EchoReply _ => simp only [v6.error_kind, bind_ok, Bool.false_eq_true, ↓reduceIte]
    | _ => simp only [v6.error_kind, bind_ok, Bool.false_eq_true, ↓reduceIte]

/-- An error the host reads is one that goes up (RFC 1122 3.2.2, RFC 4443 2.3). -/
theorem valid_error {b : List UInt8} {position : Nat} (header : 40 ≤ b.length) {x : Icmp6Message} {quote : Bytes}
    (sum : Icmp6ChecksumVerifies (addr6 (source6 b)) (addr6 (destination6 b)) (slice b position (limit6 b - position)))
    (reads : icmp6Meaning (slice b position (limit6 b - position)) = some x)
    (about : errorQuote6 x = some quote) (long : 8 ≤ (slice b position (limit6 b - position)).length)
    (spec : Option (List UInt8)) : ValidIcmp (control6 b position spec) := by
  have low := lt_of_quote reads about
  have ends (at_ : Nat) : natBytes 16 (addr6 (natBytes 16 (beNat b at_ 16))).toNat = natBytes 16 (beNat b at_ 16) := by
    have small : beNat b at_ 16 < 2 ^ 128 := beNat_lt b at_ 16
    rw [addr6, beNat_natBytes, Nat.mod_eq_of_lt (a := beNat b at_ 16) (b := 256 ^ 16) small, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
        small]
  have summed : (control6 b position spec).checksumBytes =
      pseudoHeader6 (addr6 (source6 b)) (addr6 (destination6 b)) (slice b position (limit6 b - position)).length nhIcmpv6 ++
        slice b position (limit6 b - position) := by
    unfold Control.checksumBytes control6 pseudoHeader6
    rw [source6_eq b header, destination6_eq b header, v6Src, v6Dst, ends, ends]
    simp only [nhIcmpv6, List.append_assoc]
    rfl
  exact ⟨by unfold ValidChecksum; rw [summed]; exact sum, long, fun _ => not_discovery_of_lt low, .inl low⟩

/-- **A message that is no Echo Request.** Nothing is owed. Only the path estimates can change. -/
theorem v6_icmp_told (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) {cfg : HostConfig}
    (transports : ∀ n, cfg.upper6 n = decide (n ≠ 58 ∧ n ≠ 50 ∧ n ≠ 51))
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) (group : Bool) {p : Slice U8}
    {h : fictionet_proto_ip.ipv6.Packet} {at_ : Usize} (message : Message6 p h at_)
    (accepted : Accepted6 cfg (wire p.val) 58 at_.val) (other : byteAt (wire p.val) at_.val ≠ 128 ∨
      ∀ code request, v6.message_of h at_ p ≠ ok (some (.V6EchoRequest code request)))
    {post : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → HostPaths → Prop}
    (keep : post host q.paths) (reports : Reports mem host cfg q now h at_ p post) :
    ∃ a out act after paths, v6.icmp mem host now false p = ok (a, after) ∧ post after paths ∧
      Whole.Step cfg ipChoices q (.icmp6 now.val (wire p.val) group out act []) { q with paths } ∧
      (match a with
        | .Done => out = .none
        | .Up above => ReadUp6 above (.upward out)
        | .Held | .Refused _ => False) := by
  let m := slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)
  obtain ⟨read, reads, facts⟩ := v6_message_of_spec h at_ p message.long message.fits message.inside message.source
    message.destination message.limit
  have run := v6_icmp_reads mem host now false message reads
  have step : ∀ {out act paths}, (match act with | .toUpperLayer _ _ => RecvIcmp6 cfg (wire p.val) out | _ => out = .none) →
      Answer6 (q.cfg6 cfg) ipChoices now.val q.paths q.sent6 q.sent6Frag (room6 cfg q)
          (wire p.val) at_.val act [] q.sent6Frag paths
        (cacheSlots := q.pmtu6Slots)
          (heldSource := fun src => q.six.held.any (fun a => src == a.1)) →
      Whole.Step cfg ipChoices q (.icmp6 now.val (wire p.val) group out act []) { q with paths } := fun up answer =>
    StepIcmp6Facts.step { upward := up, accepted, answer, state_eq := by simp }
  cases read with
  | none =>
    obtain ⟨error, has⟩ := facts
    exact ⟨.Done, .none, .discard, _, _, run, keep, step rfl ⟨fun no => absurd has (no error), fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩, rfl⟩
  | some read =>
  obtain ⟨clean, sum, means⟩ := facts
  have quiet : ∀ {x act refused}, icmp6Meaning m = some x → v6.icmp mem host now false p = ok (.Done, host) →
      (refused = true → ∃ mtu q', x = .packetTooBig mtu q' ∧
        (mtu.toNat < ipv6MinMtu ∨ (source6 q', destination6 q') ∉ q.sent6)) →
      Icmp6AllowedAction (protocolConfig6 cfg) ipChoices.recognizes6 refused (nodeAddresses cfg)
        (addr6 (source6 (wire p.val))) (addr6 (destination6 (wire p.val))) m x act false
        (hasFragmentHeader6 (wire p.val)) →
      (act = .discard ∨ act = .toIcmpUser x) →
      (∀ mtu quote, x = .packetTooBig mtu quote → deliveredQuotedProtocol6 quote = some 58 →
        act = .discard ∧ mtu.toNat < ipv6MinMtu) →
      ∃ a out act after paths, v6.icmp mem host now false p = ok (a, after) ∧ post after paths ∧
        Whole.Step cfg ipChoices q (.icmp6 now.val (wire p.val) group out act []) { q with paths } ∧
        (match a with
          | .Done => out = .none
          | .Up above => ReadUp6 above (.upward out)
          | .Held | .Refused _ => False) := by
    intro x act refused reads run small allowed silent untouched
    refine ⟨.Done, .none, act, _, _, run, keep, step (by rcases silent with rfl | rfl <;> rfl)
      (answer_unchanged clean reads small allowed ?_ untouched), rfl⟩
    rcases silent with rfl | rfl <;> exact fun _ => nofun
  have error : ∀ {x}, icmp6Meaning m = some x → errorQuote6 x = some (m.drop 8) →
      (∀ mtu q, x = .packetTooBig mtu q → ipv6MinMtu ≤ mtu.toNat) →
      (∀ mtu q, x = .packetTooBig mtu q → deliveredQuotedProtocol6 q ≠ some 58) →
      v6.icmp mem host now false p =
        (do let above ← v6.quoted h at_ false p
            match above with | none => ok (.Done, host) | some e => ok (.Up e, host)) →
      ∃ a out act after paths, v6.icmp mem host now false p = ok (a, after) ∧ post after paths ∧
        Whole.Step cfg ipChoices q (.icmp6 now.val (wire p.val) group out act []) { q with paths } ∧
        (match a with
          | .Done => out = .none
          | .Up above => ReadUp6 above (.upward out)
          | .Held | .Refused _ => False) := by
    intro x reads about size untouched run
    have allowed := error_allowed (cfg := protocolConfig6 cfg) (n := nodeAddresses cfg)
      (source := addr6 (source6 (wire p.val))) (destination := addr6 (destination6 (wire p.val)))
      (fragments := hasFragmentHeader6 (wire p.val)) reads about size
    have same : icmp6Message m = x := icmp6Message_eq_of_meaning m x reads
    obtain ⟨above, quoted, finds⟩ := v6_quoted_spec h at_ false p message.long message.version message.after message.fits
      message.inside message.bound message.limit message.source message.destination
    rw [quoted, bind_ok] at run
    have goes : ∀ {protocol out}, deliveredQuotedProtocol6 (m.drop 8) = some protocol →
        RecvIcmp6 cfg (wire p.val) out →
        Whole.Step cfg ipChoices q (.icmp6 now.val (wire p.val) group out (.toUpperLayer protocol x) []) q := by
      intro protocol out selected up
      rw [selected] at allowed
      exact step up (answer_unchanged (refused := false) clean reads nofun allowed (fun _ => nofun)
        fun mtu quote is icmp => absurd icmp (untouched mtu quote is))
    cases above with
    | some above =>
      obtain ⟨protocol, upper, up⟩ := finds
      have long : 8 ≤ m.length := by
        have : 40 ≤ (m.drop 8).length := up.len_ge_40
        rw [List.length_drop] at this
        omega
      have selected : deliveredQuotedProtocol6 (m.drop 8) = some protocol := by
        rw [deliveredQuotedProtocol6_of_upper up.len_ge_40 up.version_6 up.chain_upper, ite_eq_left up.eligible]
      refine ⟨.Up above, .error protocol (error6 (wire p.val) at_.val (some (destination6 (wire p.val))) (m.drop 8) protocol upper),
        _, _, _, run, keep, goes selected ⟨at_.val, accepted, valid_error (wire_length p.val ▸ message.long) sum reads about long, ?_, m.drop 8,
            upper, ?_,
        up.len_ge_40, up.version_6, up.chain_upper, up.eligible, some (destination6 (wire p.val)), rfl, rfl⟩, up.read⟩
      · simp [transports, up.not_icmp, up.not_esp, up.not_ah]
      · rw [same]; exact about
    | none =>
      cases selected : deliveredQuotedProtocol6 (m.drop 8) with
      | none =>
        rw [selected] at allowed
        exact quiet (refused := false) reads run nofun allowed (.inl rfl)
          fun mtu quote is icmp => absurd icmp (untouched mtu quote is)
      | some protocol =>
        refine ⟨.Done, .none, _, _, _, run, keep, goes selected ?_, rfl⟩
        have named := invokingProtocol_of_delivered6 selected
        rintro ⟨position, quote, transport, upper, takes, -, registered, quotes, longer, version, chain, eligible⟩
        obtain rfl : position = at_.val := by
          have walk := takes.2.2
          rw [accepted.2.2] at walk
          injection walk with _ same
          exact same.symm
        rw [show slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val) = m from rfl, same, about,
          Option.some.injEq] at quotes
        subst quotes
        rcases finds with ⟨-, no⟩ | ⟨quoted, upper', refused⟩
        · rw [selected] at no; cases no
        rw [refused.chain_upper] at chain
        cases chain
        rw [transports, decide_eq_true_eq] at registered
        exact refused.excluded.elim (by omega) fun no => by rw [eligible] at no; cases no
  cases read with
  | V6DestinationUnreachable _ | V6TimeExceeded _ | V6ParameterProblem _ _ => exact error means rfl nofun nofun run
  | V6EchoRequest code request =>
    rcases other with other | other
    · have asks := (type_of_meaning means).1
      simp only [icmpType, byteAt, slice, List.getElem?_take, List.getElem?_drop, Nat.add_zero] at asks
      split at asks
      · exact absurd asks other
      · cases asks
    · exact absurd reads (other code request)
  | V6EchoReply _ =>
    refine quiet (refused := false) means run nofun ?_ (.inr rfl) nofun
    have other : icmp6NdNoFragmentType (icmpType m) = false := by rw [type_of_meaning means]; decide
    simp [m, Icmp6AllowedAction, Icmp6MessageAction, means, other]
  | V6PacketTooBig mtu =>
    have value : (UScalar.cast .Usize mtu : Usize).val = mtu.val := U32.cast_Usize_val_eq mtu
    have least : v6.MTU_MIN.val = 1280 := by rw [IpEffect.v6_MTU_MIN_eq]; rfl
    have octets : (BitVec.ofNat 32 mtu.val).toNat = mtu.val := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]
    simp only [lift, bind_ok] at run
    split at run
    · rename_i small
      have small : (BitVec.ofNat 32 mtu.val).toNat < ipv6MinMtu := by
        rw [octets]; exact (show mtu.val < 1280 by scalar_tac)
      exact quiet (refused := true) means run (fun _ => ⟨_, _, rfl, .inl small⟩)
        (by simp [m, Icmp6AllowedAction, means]) (.inl rfl) (by rintro _ _ ⟨⟩ _; exact ⟨rfl, small⟩)
    · have large : 1280 ≤ mtu.val := by scalar_tac
      have report := reports mtu large means
      by_cases icmp : deliveredQuotedProtocol6 (m.drop 8) = some 58
      · rw [ite_eq_left icmp] at report
        obtain ⟨after, paths, learned, left, effect⟩ := report
        obtain ⟨above, quoted, finds⟩ := v6_quoted_spec h at_ false p message.long message.version message.after
          message.fits message.inside message.bound message.limit message.source message.destination
        rw [learned, bind_ok, quoted, bind_ok] at run
        cases above with
        | none =>
          exact ⟨.Done, .none, .discard, _, _, run, left, step rfl (answer_report clean means icmp effect), rfl⟩
        | some above =>
          obtain ⟨protocol, upper, up⟩ := finds
          rw [deliveredQuotedProtocol6_of_upper up.len_ge_40 up.version_6 up.chain_upper, ite_eq_left up.eligible] at icmp
          exact absurd (Option.some.inj icmp) up.not_icmp
      · rw [ite_eq_right icmp] at report
        rw [report, bind_ok] at run
        refine error means rfl ?_ ?_ run
        · rintro _ _ ⟨⟩; rw [octets]; exact large
        · rintro _ _ ⟨⟩; exact icmp
  | V6Unknown kind code =>
    dsimp only at run means
    split at run
    · rename_i low
      rw [ite_eq_left (show kind.val < 128 by scalar_tac)] at means
      exact error means (by simp [m, errorQuote6, List.drop_drop]) nofun nofun run
    · rename_i high
      rw [ite_eq_right (show ¬ kind.val < 128 by scalar_tac)] at means
      refine quiet (refused := false) means run nofun ?_ (.inl rfl) nofun
      simp [m, Icmp6AllowedAction, Icmp6MessageAction, means, ipChoices, RfcFormIpReading.ipHostChoices]
  | _ => exact absurd means (icmp6Meaning_ne_none_of_no_error _ _ _ clean)

end IpLayerV6
