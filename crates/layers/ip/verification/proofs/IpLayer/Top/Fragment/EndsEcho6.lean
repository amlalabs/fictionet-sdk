import IpLayer.Lemmas.V6.Icmp.V6DeliverIcmp
import IpLayer.Top.Routed.Learned6
import IpLayer.Top.Fragment.Ends6
import IpLayer.Top.Fragment.Held6
import IpLayer.Top.Routed.Echo6

/-! # The packet put together from fragments has an ICMPv6 message

An Echo Request is answered, or the ring of owed messages is full, or the memory refused the octets of the answer. A Packet Too Big
can lower an estimate without leaving a reply. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerAcceptance.Runs IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {now : U64} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st stx sty : IpEvolvedState}
  {k : Key} {entry : Reassembly} {made : Slice U8} {group : Bool}
  {header : fictionet_proto_ip.ipv6.Packet} {offset : Usize} {p : List UInt8} {destination : U128} {position : Nat}

open scoped Classical in
/-- The host has no answer to the message, and the rules ask for none. -/
private theorem HeldAt.unanswered (held : HeldAt k entry stx sty) (at_ : RoutedAt mem c₀ h s sty)
    (clock : s.host.now = now) (aged : sty.q.aged = now.val) (done : Completes6 k entry p group)
    (to_ : destination6 p = natBytes 16 destination.val)
    (accepted : Accepted6 (hostConfigTaking h.host (sty.takenFor6 c₀ now p)) p 58 position)
    (kept : ¬ Dropped6 (hostConfigTaking h.host (sty.takenFor6 c₀ now p)) sty.q.loopback p) {act : Icmp6Action}
    {out : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {paths : HostPaths}
    (learned : IpLayerPathReport.Learned6 mem s.host sty.q out paths)
    (answer : Answer6 (sty.q.cfg6 (hostConfigTaking h.host (sty.takenFor6 c₀ now p))) ipChoices now.val sty.q.paths
      sty.q.sent6 sty.q.sent6Frag (room6 (hostConfigTaking h.host (sty.takenFor6 c₀ now p)) sty.q) p position act [] sty.q.sent6Frag paths true sty.q.pmtu6Slots
        (heldSource := fun src => sty.q.six.held.any (fun a => src == a.1)))
    (up : ∀ protocol y, act = .toUpperLayer protocol y →
      RecvIcmp6 (hostConfigTaking h.host (sty.takenFor6 c₀ now p)) p .none true)
    (other : ¬ EchoRequest6 (hostConfigTaking h.host (sty.takenFor6 c₀ now p)) p) :
    Ended6 mem c₀ h now (sty.takenFor6 c₀ now p) stx sty s { s with host := out } := by
  obtain ⟨n, z, body, code, key, live, fits, finished, bytes, ecn, same, link⟩ := done
  refine held.ends (q' := { sty.q with paths }) at_ at_.quiet aged to_ (ev := .completeReasmIcmp6 now.val k p group .none act []) (router := none)
    nofun (by not_sets_host) id rfl rfl rfl
    (fun qx with_ => takenStep_of_plain rfl ⟨entry, n, z, body, code, with_.mem, key, live, fits, finished, bytes, ecn,
      same, link, ?_, position, paths, sty.q.sent6Frag, accepted, ?_, ?_⟩)
    (fun qx with_ host_ => ?_) (fun _ owed => none_owed owed) (at_.learned6 learned)
      (by rw [learned.1]; rfl) (by rw [learned.1]; exact clock) (by rw [learned.1]; rfl) (by rw [learned.2.1]) rfl
  · cases act <;> first | rfl | exact up _ _ rfl
  · rw [with_.state_eq]; exact answer
  · rw [with_.state_eq]
    simp
    exact ⟨by simpa using with_.rest.symm, with_.none_held⟩
  · unfold Reasoned6
    dsimp only [IpNativeRoutedEv.rule, Told6]
    rw [host_, with_.state_eq]
    exact ⟨kept, fun asks => absurd asks other⟩

open scoped Classical in
/-- **The host reads the ICMPv6 message of the packet.** `quiet`: IP holds the packet for no transport. -/
theorem HeldAt.message (held : HeldAt k entry stx sty) (at_ : RoutedAt mem c₀ h s sty) (again : callNow now = now)
    (clock : s.host.now = now) (aged : sty.q.aged = now.val) (done : Completes6 k entry (wire made.val) group)
    (message : Message6 made header offset)
    (accepted : Accepted6 (hostConfigTaking h.host (sty.takenFor6 c₀ now (wire made.val))) (wire made.val) 58
      offset.val)
    (quiet : RecvIcmp6 (hostConfigTaking h.host (sty.takenFor6 c₀ now (wire made.val))) (wire made.val) .none true ∨
      ∃ mtu quote, icmp6Meaning (slice (wire made.val) offset.val (limit6 (wire made.val) - offset.val)) =
        some (.packetTooBig mtu quote) ∧ mtu.toNat < ipv6MinMtu) :
    ∃ host, v6.echo_whole mem s.host now header offset made = ok host ∧
      Ended6 mem c₀ h now (sty.takenFor6 c₀ now (wire made.val)) stx sty s { s with host } := by
  have to_ : destination6 (wire made.val) = natBytes 16 header.destination.val := by
    rw [destination6_eq _ (by simpa [wire_length] using message.long), message.destination]
  obtain ⟨n, z, body, code, key, live, fits, finished, bytes, ecn, same, link⟩ := id done
  have kept : ∀ {loopback}, loopback = h.config.loopback →
      ¬ Dropped6 (hostConfigTaking h.host (sty.takenFor6 c₀ now (wire made.val))) loopback (wire made.val) := by
    rintro _ rfl
    exact accepted.not_dropped (by
      have := message.bound
      have : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
      rw [← message.limit]
      omega)
  obtain ⟨read, reads, facts⟩ := v6_message_of_spec header offset made message.long message.fits message.inside
    message.source message.destination message.limit
  obtain ⟨reply, is, run⟩ := at_.inv.echo_whole6 now message.toPlaced6 reads
  have place : ∀ {position}, walked (hostConfigTaking h.host (sty.takenFor6 c₀ now (wire made.val))) (wire made.val) =
      .upper 58 position → position = offset.val := fun walk => by cases accepted.2.2.symm.trans walk; rfl
  cases read with
  | none =>
    obtain ⟨error, has⟩ := facts
    refine ⟨s.host, run, held.unanswered (act := .discard) at_ clock aged done to_ accepted
      (kept at_.inv.loopback) at_.inv.unchanged6 ⟨fun no => absurd has (no error), fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩ nofun ?_⟩
    rintro ⟨position, walk, -, clean, -⟩
    cases place walk
    exact clean error has
  | some read =>
  obtain ⟨clean, -, means⟩ := facts
  by_cases request : ∃ code echo, read = .V6EchoRequest code echo
  case neg =>
    obtain ⟨out, paths, act, applied, learned, answer, up, other⟩ :=
      unanswered_whole6 mem s.host now message.toPlaced6 reads request quiet at_.inv.unchanged6
        (at_.inv.reports clock.symm aged rfl rfl rfl message.inside message.limit)
    refine ⟨out, applied, held.unanswered at_ clock aged done to_ accepted (kept at_.inv.loopback)
      learned answer up ?_⟩
    rintro ⟨position, walk, -, -, _, _, _, _, asks⟩
    cases place walk
    exact other _ _ _ _ asks
  obtain ⟨type, echo, rfl⟩ := request
  dsimp only at means run
  -- The host answers it, or the ring is full, or the memory refused the octets.
  have goes : (∃ host q, Quiet6 mem c₀ h now s sty host q ∧ host.now = now ∧ q.aged = now.val ∧
      ReplyRoom6 mem { s with host } q (wire made.val) offset.val ∧
      v6.echo_whole mem s.host now header offset made = v6.echo mem host header offset echo made) ∨
      ∃ host, v6.echo_whole mem s.host now header offset made = ok host ∧
        Ended6 mem c₀ h now (sty.takenFor6 c₀ now (wire made.val)) stx sty s { s with host } := by
    by_cases long : reply.val > min s.reasm.data_max.val 65535 + 40
    · exact .inl ⟨s.host, sty.q, at_.quiet, clock, aged, fun short => absurd long (by dsimp only at short; omega), by rw [run, ite_eq_left long]⟩
    rw [ite_eq_right long] at run
    obtain ⟨place, host, q, places, quiet, decided, same, -, late⟩ := at_.makes_place again (congrArg _ clock).le
    have time : host.now = now := late.elim (·.trans clock) id
    have aged := same.trans aged
    rcases quiet.asks_room places decided (len := reply) (by omega) with
      ⟨full, room⟩ | ⟨ring, quiet, free, has, room⟩ | ⟨host', no, lost, room⟩ <;> rw [room, bind_ok] at run
    · exact .inr ⟨host, run, held.dropped at_ quiet time aged to_ key
        (.inr ⟨_, _, done, accepted.2.1, full, .inl ⟨offset.val, accepted.2.2, accepted.1, clean, _, _, _, _, means⟩⟩)⟩
    · exact .inl ⟨_, q, quiet, time, aged, fun _ => ⟨free, is ▸ has⟩, run⟩
    · refine .inr ⟨host', run, held.lost at_ quiet time aged to_ done
        (.inl ⟨accepted.2.1, offset.val, accepted.2.2, accepted.1, clean, _, _, _, _, means⟩) ?_ lost⟩
      have := message.limit
      have := message.inside
      have := message.after
      rw [is, show (wire made.val).length = made.length from wire_length _]
      omega
  rcases goes with ⟨host, q, quieted, time, aged', room, run⟩ | ends
  swap
  · exact ends
  have at2 := quieted.left
  obtain ⟨host', act, owe, fragmented, told⟩ := v6_echo_told at2.inv (aged'.trans (congrArg _ time.symm))
    at_.takenFor6_held message.toPlaced6 room accepted.2.1 clean means true
  have left := told.left at2
  have redirect := hostSameCore_redirOf told.core
  have time' : host'.now = now := told.core.now_eq.trans time
  have ids : hostIds host' = hostIds host := hostIds_same told.core.ident4 told.core.now_eq
  refine ⟨host', run.trans told.run, ?_⟩
  refine held.ends at_ quieted aged' to_ (ev := .completeReasmIcmp6 now.val k (wire made.val) group .none act owe)
    (router := selectRoute6 h.routes6 header.source now) (fun gw picked => ⟨header.source.bv, ?_⟩) (by not_sets_host)
    id rfl rfl rfl (fun qx with_ => takenStep_of_plain rfl
      ⟨entry, n, z, body, code, with_.mem, key, live, fits, finished, bytes, ecn, same, link, ?_, offset.val, q.paths,
        fragmented, (accepted6_hostConfigWithStatic_iff _ none _ _ _ _).mpr accepted, ?_, ?_⟩)
    (fun qx with_ host_ => ?_) (fun more owed => ?_) left redirect time' ids rfl rfl
  · have := selectRoute6_longest h.routes6 header.source now
    rwa [picked] at this
  · cases act <;> first | rfl | exact absurd rfl (told.alone _ _)
  · have answer := told.answer
    dsimp only at answer
    rw [time] at answer
    rw [with_.state_eq]
    exact answer
  · have after := congrArg (fun q : Whole.State => { q with owed := q.owed ++ owe, sent6Frag := fragmented }) with_.released.symm
    rw [with_.state_eq] at after ⊢
    exact after
  · have silent := told.silent ⟨accepted.2.2, at2.entries6⟩
    dsimp only at silent
    rw [time] at silent
    unfold Reasoned6
    dsimp only [IpNativeRoutedEv.rule, Told6]
    rw [host_, with_.state_eq]
    refine ⟨kept at2.inv.loopback, fun _ => ?_⟩
    dsimp only
    rw [at_.routes4, at_.routes6, aged']
    exact silent
  · cases List.append_cancel_left owed
    have goes := told.goes at2
    dsimp only at goes
    rwa [time] at goes

end IpLayerTop
