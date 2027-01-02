import IpLayer.Lemmas.Send.Ipv4BuiltOfWrite
import IpLayer.Lemmas.SpecFields.NextHeader6
import IpLayer.Lemmas.V6.Field.DecodeFieldUnrecognized
import IpLayer.Lemmas.V6.Send.Settled6
import IpLayer.Lemmas.V6.Send.QuietReport6
import IpLayer.Lemmas.V6.Send.TakenError6
import IpLayer.Lemmas.V6.Send.V6RefusedCall
import IpLayer.Lemmas.V6.Send.V6ReportInnerSpec3
import IpLayer.Top.Routed.ReportRoom
import IpLayer.Top.Accepted6

/-! # The ICMPv6 error about a datagram the layer above hands back (`v6.refused`)

`v6_refused_routed`: with any static routes, and whatever address the host took in for the datagram. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerTop IpLayerFrontFitting Machines
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- What `v6.refused` leaves of `s` for the datagram `p`, which the host `wide` accepts: the host `h'` and the error
`owe`, if any, beside the ring `ring` that the room check left. It goes from an address held, whatever more `wide` counts as its own. -/
structure HandedBack6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128) (wide : HostConfig) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (now : U64) (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (why : Refused)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (owe : Option StackBoundary.Frame)
    (ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (left : Whole.State) (drops : List StackBoundary.Frame) : Prop
    extends Owing6 mem c e6 r6 { s with host := { s.host with icmp := ring } } left now h' owe where
  run : v6.refused mem s.host now cast p why = ok h'
  prefix_ : ReportPrefix mem (hostOf c e4 e6 g4 g6) s.host q now now.val ring left drops
  next : ∀ f, owe = some f → v6NextHeader f.bytes = nhIcmpv6
  answer : HandBack6From wide (hostOf c e4 e6 g4 g6) ipChoices now.val left.errors6 (wire p.val)
    (IpLayerV4.castOf cast != .unicast) (match (generalizing := false) why with | .Protocol => .noTransport | .Port => .noPort) owe
  quiet : owe = none → ∀ protocol position, Accepted6 wide (wire p.val) protocol position → protocol ≠ 58 →
    QuietError6 (hostOf c e4 e6 g4 g6) r4 r6 left now.val (wire p.val) (IpLayerV4.castOf cast != .unicast)

theorem HandedBack6.step {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4}
    {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {wide : HostConfig} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {now : U64}
    {cast : fictionet_interface_packets.LinkCast} {p : Slice U8} {why : Refused}
    {h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {owe : Option StackBoundary.Frame}
    {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {left : Whole.State} {drops : List StackBoundary.Frame}
    (back : HandedBack6 mem c e4 e6 r4 r6 g4 g6 wide s q now cast p why h' owe ring left drops) :
    TakenStep wide (hostOf c e4 e6 g4 g6) ipChoices left (.handBack6 now.val (wire p.val) (IpLayerV4.castOf cast)
      (match (generalizing := false) why with | .Protocol => .noTransport | .Port => .noPort) owe)
      { left.owe left.paths owe with errors6 := left.errors6 ++ (owe.map (fun _ => now.val)).toList } :=
  ⟨.inl back.answer, rfl⟩

/-- What `v6.refused` leaves of `s` when the memory refused by `no` the octets of the error about the datagram `p`, which was due. -/
structure BackLost6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (now : U64) (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (why : Refused)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (no : Machines.Storage.Refusal)
    (ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (left : Whole.State) (drops : List StackBoundary.Frame) : Prop where
  run : v6.refused mem s.host now cast p why = ok h'
  lost : ∃ len ≤ longestError (wire p.val), MessageLost mem (hostOf c e4 e6 g4 g6) s.host q now now.val false len h' no ring left drops
  due : ¬ NoError6 (hostOf c e4 e6 g4 g6) r4 r6 { left with errors6 := [] } now.val (wire p.val) (IpLayerV4.castOf cast != .unicast)

open scoped Classical in
/-- The error goes, or has a reason not to, or the memory refused it. -/
theorem v6_refused_routed {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4}
    {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    (entries : r6 ≠ [] → ∀ e ∈ q.paths.routes, e.key.ipv6 = false)
    {now : U64} (clock : s.host.now = now) (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (why : Refused)
    {taken : TakenAddress} (unicast : ∀ d, taken.v6 = some d → unicastSource6 d = true) {protocol position : Nat}
    (accepted : Accepted6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val) protocol position) :
    ∃ h' ring left drops,
      (∃ owe, HandedBack6 mem c e4 e6 r4 r6 g4 g6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) s q now cast p why h' owe
        ring left drops) ∨
      ∃ no, BackLost6 mem c e4 e6 r4 r6 g4 g6 s q now cast p why h' no ring left drops := by
  obtain ⟨header, upper, at_, decode, tail, rfl⟩ :=
    accepted6_decodes p ((accepted6_withTaken6 (c' := c) accepted.2.1 rfl).2 accepted)
  obtain ⟨⟨long, version, whole⟩, -, -, -, -, jumbo, walk⟩ := decode6_readback p header decode
  rw [tail] at walk
  have last : s.host.limit.last.val ≤ now.val := clock ▸ inv.limitLeNow
  have past : ∀ t ∈ q.errors6.map (· / 100), t ≤ now.val / 100 := by
    intro t inside
    obtain ⟨x, old, rfl⟩ := List.mem_map.mp inside
    exact (inv.limit.past_le_last x old).trans (Nat.div_le_div_right last)
  have limited : Icmp6RateLimited 9 1 (q.errors6.map (· / 100)) := inv.limit.rate_limited
  have linked : (IpLayerV4.castOf cast != .unicast) = (cast != .Unicast) := by
    cases cast
    · exact (bne_self_eq_false _).symm
    all_goals exact (bne_iff_ne (b := fictionet_interface_packets.LinkCast.Unicast) |>.mpr (by simp)).symm
  -- The rules let the host be silent
  have silent {left : Whole.State} {drops : List StackBoundary.Frame}
      {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
      (prefix_ : ReportPrefix mem (hostOf c e4 e6 g4 g6) s.host q now now.val ring left drops)
      (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
      (run : v6.refused mem s.host now cast p why = ok h') (owing : Owing6 mem c e6 r6 { s with host := { s.host with icmp := ring } } left now h' none)
      (quiet : upper.val ≠ 58 → QuietError6 (hostOf c e4 e6 g4 g6) r4 r6 left now.val (wire p.val) (cast != .Unicast)) :
      ∃ owe, HandedBack6 mem c e4 e6 r4 r6 g4 g6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) s q now cast p why h' owe
        ring left drops := by
    have state := prefix_.state
    have past' : ∀ t ∈ left.errors6.map (· / 100), t ≤ now.val / 100 := by rw [state]; exact past
    have limited' : Icmp6RateLimited 9 1 (left.errors6.map (· / 100)) := by rw [state]; exact limited
    refine ⟨none, { owing with
      run, prefix_
      next := nofun, answer := ⟨_, _, accepted, ?_⟩, quiet := fun _ _ _ other not58 => ?_ }⟩
    · cases why
      · exact ⟨.headerError (.nextHeaderUnrecognized 0), none, nofun, fun _ => ⟨0, rfl⟩,
          ⟨by decide, by decide, past', limited', .inl id⟩, trivial⟩
      · exact ⟨.portUnreachable, none, fun _ => rfl, nofun, ⟨by decide, by decide, past', limited', .inl id⟩, trivial⟩
    · cases other.2.2.symm.trans accepted.2.2
      rw [linked]; exact quiet not58
  rcases v6_refused_call mem s.host now cast p why decode tail with
    ⟨is58, run⟩ | ⟨not58, quoted, error, quotes, atLeast, kind, call⟩
  · exact ⟨_, _, _, _, .inl (silent .unneeded _ run {
      core := hostSameCore_refl _, last, owes := by simpa using inv.owed, room := .inl rfl
      limit := by simpa using inv.limit, sent := nofun } (absurd is58))⟩
  have head := v6_fixed_header_prefix (wire p.val) _ atLeast
  have source_ : v6Src (wire quoted.val) = v6Src (wire p.val) := by rw [quotes, head.source]
  have destination_ : v6Dst (wire quoted.val) = v6Dst (wire p.val) := by rw [quotes, head.destination]
  have quotedLong : 40 ≤ quoted.length := by
    rw [Slice.length, ← wire_length, quotes, List.length_take]
    exact Nat.le_min.mpr ⟨atLeast, long⟩
  obtain ⟨notLoop, scope⟩ := addressed6_static_dst_props _ (wire p.val) long accepted.2.1
  let source : U128 := ⟨BitVec.ofNat 128 (v6Src (wire p.val))⟩
  have from_ : source.val = v6Src (wire p.val) := Nat.mod_eq_of_lt (beNat_lt _ 8 16)
  obtain ⟨h', ring, left, drops, run, ends⟩ :=
    v6_report_spec inv clock cast quoted quotedLong (by rw [quotes]; exact head.version.trans version)
      (by rw [destination_]; exact notLoop) { error, group := false, timeout := false } nofun (by
        rcases kind with ⟨-, rfl⟩ | ⟨-, rfl⟩
        exacts [.inr (.inr ⟨_, _, by decide, rfl⟩), .inl ⟨_, by decide, rfl⟩])
  rw [← call] at run
  refine ⟨h', ring, left, drops, ?_⟩
  have allowed (some_ : v6Src (wire p.val) ≠ 0) (notLocal : v6Src (wire p.val) ≠ 1)
      (single : v6IsMulticast (v6Src (wire p.val)) = false)
      (alone : (v6IsMulticast (v6Dst (wire p.val)) = false ∧ cast = .Unicast) ∨ false = true) : ∀ exception, ¬ Icmp6ErrorForbidden
        ⟨wire p.val, IpLayerV4.castOf cast != .unicast,
          (hostOf c e4 e6 g4 g6).anycast6 (source6 (wire p.val)), false⟩ exception := by
    obtain ⟨oneHost, direct_⟩ := alone.resolve_right nofun
    rintro exception (carries | reserved | ⟨-, many | link⟩ | zero | many | any | ⟨-, one⟩)
    · exact not_carriesIcmp6ErrorOrRedirect_of_upper_ne58 _ _ _ whole jumbo _ _ walk not58 carries
    · exact scope reserved
    · cases oneHost.symm.trans many
    · exact bne_iff_ne.mp (linked ▸ link) direct_
    · exact some_ zero
    · cases single.symm.trans many
    · cases any
    · exact notLocal one
  rw [source_, destination_] at ends
  obtain ⟨owe, reported, said⟩ | ⟨tells, no, lost⟩ := ends
  swap
  · refine .inr ⟨no, run, ⟨_, ?_, lost⟩, tells.due (lost.prefix_.routed_inv inv) ?_ long from_
      (allowed tells.some_ tells.notLoop tells.single tells.alone _)⟩
    · have := congrArg List.length quotes
      rw [wire_length, List.length_take, wire_length] at this
      rw [longestError, ite_eq_right (by have six : byteAt (wire p.val) 0 / 16 = 6 := version; omega), wire_length, Slice.length]
      omega
    · rw [lost.prefix_.state]; exact entries
  have prefix_ := reported.prefix_
  have last' := reported.last.trans (max_le last le_rfl)
  have limit := reported.limit
  have state := prefix_.state
  have errors : left.errors6 = q.errors6 := by rw [state]
  rw [← errors] at limit said past limited
  cases owe with
  | none => exact .inl (silent prefix_ h' run {
      core := reported.core, last := last', owes := reported.owes, room := .inl rfl, limit
      sent := nofun } fun _ =>
      .of_report (prefix_.routed_inv inv) now long from_ said)
  | some f =>
    obtain ⟨some_, notLocal, single, alone, rate, short, fits, ⟨src, value, goes⟩, held, pk, x, message, encodes, may,
      bare, upperIs, encoded⟩ := said
    obtain rfl : src = source := UScalar.eq_of_val_eq (value.trans from_.symm)
    have allowed := allowed some_ notLocal single alone
    -- The message answers the packet
    have answers {cfg : Ipv6Config} {cause : Icmp6Cause} (plain : ∀ n, cfg.recognizesOption n = false)
        (reached : cause = .portUnreachable → Ipv6DestinedForNode
            (errorAddresses6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (hostOf c e4 e6 g4 g6)) true
            (BitVec.ofNat 128 (v6Dst (wire p.val))) ∧
          ∃ m next off, ipv6Meaning cfg (wire p.val) = some m ∧ m.tail = .upper next off)
        (tells : Icmp6ErrorFor cfg (wire p.val) cause x) :
        Icmp6ErrorResponse cfg (errorAddresses6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (hostOf c e4 e6 g4 g6))
          ⟨wire p.val, IpLayerV4.castOf cast != .unicast,
            (hostOf c e4 e6 g4 g6).anycast6 (source6 (wire p.val)), false⟩ cause f.bytes x := by
      refine ⟨long, version, allowed _, reached, tells, ⟨pk, 40, encodes _ plain, ipv6NodeMaySend_taking may, upperIs,
        encoded, ?_⟩, goes.destination.trans from_, icmp6SourceAddress_taking (fun _ => rfl) unicast held⟩
      have quote : Icmp6Quote (40 - 40) ((wire p.val).take (v6ErrorInspectLength (wire p.val)))
          ((wire quoted.val).take 1232) := by
        rw [quotes]; exact ⟨by decide, rfl⟩
      rcases kind with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> dsimp only at message <;> subst message <;> exact quote
    have tos : f.tos = trafficClass6 f.bytes := by rw [goes.tos, goes.traffic_class]
    have allowance : Icmp6RateLimited ipChoices.burst ipChoices.perSecond
        (left.errors6.map (· / ipChoices.tickMs) ++ [now.val / ipChoices.tickMs]) := by
      simpa [ipChoices, RfcFormIpReading.ipHostChoices, List.map_append] using rate
    refine .inl ⟨some f, {
      prefix_, core := reported.core, last := last', owes := reported.owes
      room := reported.roomy inv, limit, run, quiet := nofun
      sent := fun g same => by cases same; exact ⟨short, fits, _, goes⟩
      next := fun g same => by
        cases same; exact IpLayerWireFacts.encodes6_next (encodes (protocolConfig6 (hostOf c e4 e6 g4 g6)) fun _ => rfl) bare
            upperIs
      answer := ⟨_, _, accepted, ?_⟩ }⟩
    rcases kind with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp only at message
    · have tells : Icmp6ErrorFor _ (wire p.val) (.headerError (.nextHeaderUnrecognized header.field.val)) x :=
        ⟨(decode_field_unrecognized c e4 e6 g4 g6 p header upper at_ decode tail not58).2, _, by
          rw [message]; congr 1; exact BitVec.eq_of_toNat_eq (by simp)⟩
      exact ⟨_, some (f.bytes, x), nofun, fun _ => ⟨_, rfl⟩,
        ⟨by decide, by decide, past, limited, allowance, answers (fun _ => rfl) nofun tells⟩, rfl, tos⟩
    · have shown := Ipv6Walk.ipv6_packet_decode p
      rw [decode, WP.spec_ok] at shown
      obtain ⟨m, meaning, ends, -⟩ := shown
      rw [tail] at ends
      have read : ipv6Meaning (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire p.val) = some m := by
        rw [ipv6Meaning_hostOf, walk]; exact meaning
      exact ⟨.portUnreachable, some (f.bytes, x), fun _ => rfl, nofun,
        ⟨by decide, by decide, past, limited, allowance, answers (fun _ => rfl)
          (fun _ => ⟨ipv6DestinedForNode_taking inv.cfgOk unicast long accepted.2.1, m, _, _, read, ends⟩)
          ⟨_, message⟩⟩, rfl, tos⟩

end IpLayerV6
