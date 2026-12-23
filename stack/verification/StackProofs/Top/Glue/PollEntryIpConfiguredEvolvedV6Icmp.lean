import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Echo
import IpLayer.Lemmas.V6.Icmp.V6Icmp

/-! Configured IPv6 ICMPv6 handling (`v6.icmp`) directly on `IpEvolvedInv` with
arbitrary live static routes `r4`/`r6`, emitting `Whole.Step (hostConfigWithStatic ... none sg6)`
for Echo Request replies (and `sg6 = none` for all other ICMPv6 messages). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev IpHostV6I (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

section V6IcmpEvolved

variable {R MB : Usize}

/-- Read the actual native ICMPv6 branch after successful decoding. -/
theorem v6_icmp_dispatch_ev
    (mem : memory.Memory (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize))
    (host : IpHostV6I R MB) (now : U64) (fragments : Bool) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize)
    (om : Option fictionet_proto_ip.icmp.Message)
    (hdec : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h))
    (htail : h.tail = .Upper 58#u8 at_)
    (hom : v6.message_of h at_ p = ok om) :
    v6.icmp mem host now fragments p =
      match om with
      | none => ok (.Done, host)
      | some (.V6DestinationUnreachable _) | some (.V6TimeExceeded _) | some (.V6ParameterProblem _ _) =>
        do let o1 ← v6.quoted h at_ fragments p
           match o1 with | none => ok (.Done, host) | some e => ok (.Up e, host)
      | some (.V6PacketTooBig mtu) =>
        do let i ← lift (UScalar.cast .Usize mtu)
           if i < v6.MTU_MIN then ok (.Done, host)
           else do let o1 ← v6.quoted h at_ fragments p
                   match o1 with | none => ok (.Done, host) | some e => ok (.Up e, host)
      | some (.V6EchoRequest _ req) =>
        do let b ← v6.multicast h.destination
           if b then ok (.Done, host)
           else do let host1 ← v6.echo mem host h at_ req p; ok (.Done, host1)
      | some (.V6EchoReply _) => ok (.Done, host)
      | some (.V6Unknown k _) =>
        if k < 128#u8 then
          do let o1 ← v6.quoted h at_ fragments p
             match o1 with | none => ok (.Done, host) | some e => ok (.Up e, host)
        else ok (.Done, host)
      | some _ => ok (.Done, host) := by
  rcases h with ⟨end_, tail, field_, src_, dst_⟩
  dsimp only at htail; subst htail
  unfold v6.icmp
  conv_lhs => rw [hdec, bind_ok]; dsimp only; rw [hom, bind_ok]
  cases om with
  | none => rfl
  | some msg =>
    cases msg with
    | V6DestinationUnreachable _ | V6TimeExceeded _ | V6ParameterProblem _ _ =>
      simp only [v6.error_kind, bind_ok, ↓reduceIte]; rfl
    | V6PacketTooBig mtu =>
      simp only [v6.error_kind, bind_ok, ↓reduceIte]; rfl
    | V6EchoRequest _ _ => rfl
    | V6EchoReply _ => simp only [v6.error_kind, bind_ok, Bool.false_eq_true, ↓reduceIte]
    | V6Unknown k c =>
      unfold v6.error_kind; dsimp only
      by_cases hk : k < 128#u8 <;> simp only [hk, bind_ok, ↓reduceIte, Bool.false_eq_true]; rfl
    | _ => simp only [v6.error_kind, bind_ok, Bool.false_eq_true, ↓reduceIte]

/-- Output of `v6.icmp` on `IpEvolvedInv` with arbitrary live static routes `r4`/`r6`. -/
structure V6IcmpEvolvedOut
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (wide : HostConfig := hostOf c e4 e6 g4 g6) : Type where
  a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken
  h' : IpHostV6I R MB
  out : Upward
  act : Icmp6Action
  owe : List StackBoundary.Frame
  sg6 : Option U128
  q' : Whole.State
  icmp_ok : v6.icmp (StackEffect.Tx.ipMem R MB) s.host now false p = ok (a, h')
  route_ok : ∀ gw, sg6 = some gw → ∃ dst6,
    LongestPrefixRoute6 (r6.map toSpecRoute6) dst6 s.host.now.val (some gw.bv)
  step : Whole.Step (hostConfigWithStatic wide none sg6) ipChoices q
    (.icmp6 now.val (wire p.val) (IpLayerV4.castOf link != .unicast) out act owe) q'
  arrival_out : (match (generalizing := false) a with
    | .Done => out = .none
    | .Up u => ReadUp6 u (.upward out)
    | .Held | .Refused _ => False)
  inv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q'
  core : HostSameCore s.host h'
  limit : h'.limit = s.host.limit
  reasm_eq : q'.reasm = q.reasm
  aged_eq : q'.aged = q.aged

theorem v6_icmp_taking
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64)
    {taken : TakenAddress} (router : taken.v6.isSome = true → e6 ≠ [])
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize)
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (aged : q.aged = s.host.now.val)
    (hroom : (∃ hlt : at_.val < p.length, p.val[at_.val] = 128#u8) → s.host.icmp.len.val < s.host.icmp.count.val)
    (hdec : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h))
    (htail : h.tail = .Upper 58#u8 at_)
    (haddr : Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val))
    (hacc : Accepted6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val) 58 at_.val)
    (h40 : 40 ≤ p.length) (hv6 : v6Version (wire p.val) = 6)
    (h40_at : 40 ≤ at_.val)
    (hle : at_.val ≤ h.end.val) (hend_le : h.end.val ≤ p.length) (hend32 : h.end.val ≤ U32.max)
    (hlim : h.end.val = limit6 (wire p.val))
    (hsrc : h.source.val = v6Src (wire p.val)) (hdst : h.destination.val = v6Dst (wire p.val)) :
    Nonempty (V6IcmpEvolvedOut c e4 e6 r4 r6 g4 g6 s q now link p
      (hostConfigTaking (hostOf c e4 e6 g4 g6) taken)) := by
  let mem := StackEffect.Tx.ipMem R MB
  let m := slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)
  let src6 := addr6 (source6 (wire p.val))
  let dst6 := addr6 (destination6 (wire p.val))
  have hsrc_bv : h.source.bv = src6 := by
    rw [show src6 = addr6 (source6 (wire p.val)) from rfl, source6_eq (wire p.val) (by simpa [wire_length] using h40), ← hsrc, addr6_natBytes]
  have hdst_bv : h.destination.bv = dst6 := by
    rw [show dst6 = addr6 (destination6 (wire p.val)) from rfl, destination6_eq (wire p.val) (by simpa [wire_length] using h40), ← hdst, addr6_natBytes]
  have hacc_uniq : ∀ pos', Accepted6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val) 58 pos' → pos' = at_.val := by
    intro pos' hp'; have h1 := hacc.2.2; have h2 := hp'.2.2; rw [h1] at h2; injection h2 with _ hp; exact hp.symm
  have hnd_lt128 : ∀ k, k < 128 → icmp6NdNoFragmentType k = false := by
    intro k hk; unfold icmp6NdNoFragmentType; simp; omega
  obtain ⟨om, hom_ok, hom_spec⟩ := v6_message_of_spec h at_ p h40 hle hend_le hsrc hdst hlim
  have hdisp := v6_icmp_dispatch_ev mem s.host now false p h at_ om hdec htail hom_ok
  cases om with
  | none =>
    obtain ⟨err, herr⟩ := hom_spec
    have hans : Answer6 (q.cfg6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken)) ipChoices now.val q.paths q.sent6 q.sent6Frag
        (wire p.val) at_.val .discard [] q.sent6Frag q.paths (cacheSlots := q.pmtu6Slots) :=
      ⟨fun hno => absurd herr (hno err), fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    have hstep : Whole.Step (hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) none none) ipChoices q
        (.icmp6 now.val (wire p.val) (IpLayerV4.castOf link != .unicast) .none .discard []) q :=
      StepIcmp6Facts.step (position := at_.val) (paths := q.paths) (sent6Frag' := q.sent6Frag)
        { upward := rfl, accepted := hacc, answer := hans, state_eq := by cases q; simp }
    exact ⟨{
      a := .Done, h' := s.host, out := .none, act := .discard, owe := [], sg6 := none, q' := q
      icmp_ok := hdisp, route_ok := (fun _ h => by cases h), step := hstep, arrival_out := rfl
      inv := hinv, core := hostSameCore_refl s.host, limit := rfl, reasm_eq := rfl, aged_eq := rfl }⟩
  | some msg =>
    obtain ⟨hno_err, hck, hmean⟩ := hom_spec
    have hquoted_branch : ∀ (x : Icmp6Message),
        icmp6Meaning m = some x → errorQuote6 x = some (m.drop 8) →
        (∀ act, (match deliveredQuotedProtocol6 (m.drop 8) with
            | some pr => act = .toUpperLayer pr x
            | none => act = .discard) →
          Icmp6AllowedAction (protocolConfig6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken)) ipChoices.recognizes6 false
            (nodeAddresses (hostConfigTaking (hostOf c e4 e6 g4 g6) taken)) src6 dst6 m x act false (hasFragmentHeader6 (wire p.val))) →
        v6.icmp mem s.host now false p =
          (do let o1 ← v6.quoted h at_ false p
              match o1 with | none => ok (.Done, s.host) | some e => ok (.Up e, s.host)) →
        Nonempty (V6IcmpEvolvedOut c e4 e6 r4 r6 g4 g6 s q now link p
        (hostConfigTaking (hostOf c e4 e6 g4 g6) taken)) := by
      intro x hx hxq hact hbody_eq
      have hmsg_eq : icmp6Message m = x := icmp6Message_eq_of_meaning m x hx
      obtain ⟨ou, hou_ok, hou_spec⟩ := v6_quoted_spec h at_ false p h40 hv6 h40_at hle hend_le hend32 hlim hsrc hdst
      rw [hou_ok, bind_ok] at hbody_eq
      cases ou with
      | none =>
        cases selected : deliveredQuotedProtocol6 (m.drop 8) with
        | none =>
          have hans : Answer6 (q.cfg6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken)) ipChoices now.val q.paths q.sent6 q.sent6Frag
              (wire p.val) at_.val .discard [] q.sent6Frag q.paths (cacheSlots := q.pmtu6Slots) := by
            refine ⟨fun _ => ⟨x, false, hx, (fun h => by cases h), hact .discard (by rw [selected]), rfl, rfl, ?_⟩,
              fun ⟨e, he⟩ => absurd he (hno_err e)⟩
            simp [ipChoices, RfcFormIpReading.ipHostChoices]
          have hstep : Whole.Step (hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) none none) ipChoices q
              (.icmp6 now.val (wire p.val) (IpLayerV4.castOf link != .unicast) .none .discard []) q :=
            StepIcmp6Facts.step (position := at_.val) (paths := q.paths) (sent6Frag' := q.sent6Frag)
              { upward := rfl, accepted := hacc, answer := hans, state_eq := by cases q; simp }
          exact ⟨{
            a := .Done, h' := s.host, out := .none, act := .discard, owe := [], sg6 := none, q' := q
            icmp_ok := hbody_eq, route_ok := (fun _ h => by cases h), step := hstep, arrival_out := rfl
            inv := hinv, core := hostSameCore_refl s.host, limit := rfl, reasm_eq := rfl, aged_eq := rfl }⟩
        | some pr =>
          have raw := invokingProtocol_of_delivered6 selected
          have unsupported : pr = 58 ∨ pr = 50 ∨ pr = 51 := by
            rcases hou_spec with ⟨_, none⟩ | ⟨parsed, upper, hrefused⟩
            · rw [selected] at none; cases none
            · rcases hrefused.excluded with unsupported | short
              · exact (Option.some.inj (hrefused.invoking.symm.trans raw)) ▸ unsupported
              · have undelivered := deliveredQuotedProtocol6_of_upper hrefused.len_ge_40 hrefused.version_6 hrefused.chain_upper
                simp only [short, Bool.false_eq_true, ↓reduceIte] at undelivered; rw [selected] at undelivered; cases undelivered
          have hrec_none : RecvIcmp6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val) .none := by
            rintro ⟨position, quote, transport, upper, accepted, _, registered, hit, long, version, atUpper, eligible⟩
            have exactPos := hacc_uniq position accepted; subst position
            rw [hmsg_eq, hxq, Option.some.injEq] at hit; subst quote
            have read := deliveredQuotedProtocol6_of_upper long version atUpper
            rw [selected, v6_if_t eligible] at read
            have equal : pr = transport := Option.some.inj read; subst transport
            rcases unsupported with rfl | rfl | rfl <;> simp [hostConfigTaking, hostOf, RfcFormIpReading.ipHostOf] at registered
          have hans : Answer6 (q.cfg6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken)) ipChoices now.val q.paths q.sent6 q.sent6Frag
              (wire p.val) at_.val (.toUpperLayer pr x) [] q.sent6Frag q.paths (cacheSlots := q.pmtu6Slots) := by
            refine ⟨fun _ => ⟨x, false, hx, (fun h => by cases h), hact (.toUpperLayer pr x) (by rw [selected]), ?_⟩,
              fun ⟨e, he⟩ => absurd he (hno_err e)⟩
            cases x <;> exact ⟨rfl, rfl, by simp [ipChoices, RfcFormIpReading.ipHostChoices]⟩
          have hstep : Whole.Step (hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) none none) ipChoices q
              (.icmp6 now.val (wire p.val) (IpLayerV4.castOf link != .unicast) .none (.toUpperLayer pr x) []) q :=
            StepIcmp6Facts.step (position := at_.val) (paths := q.paths) (sent6Frag' := q.sent6Frag)
              { upward := hrec_none, accepted := hacc, answer := hans, state_eq := by cases q; simp }
          exact ⟨{
            a := .Done, h' := s.host, out := .none, act := .toUpperLayer pr x, owe := [], sg6 := none, q' := q
            icmp_ok := hbody_eq, route_ok := (fun _ h => by cases h), step := hstep, arrival_out := rfl
            inv := hinv, core := hostSameCore_refl s.host, limit := rfl, reasm_eq := rfl, aged_eq := rfl }⟩
      | some u =>
        obtain ⟨pr, up, hqup⟩ := hou_spec
        have hq40 := hqup.len_ge_40; have hqv6 := hqup.version_6; have hcu0 := hqup.chain_upper
        have hne58 := hqup.not_icmp; have hne50 := hqup.not_esp; have hne51 := hqup.not_ah
        have qualified := hqup.eligible; have hread := hqup.read
        have selected : deliveredQuotedProtocol6 (m.drop 8) = some pr := by
          rw [deliveredQuotedProtocol6_of_upper hq40 hqv6 hcu0, v6_if_t qualified]
        have hup6 : (hostConfigTaking (hostOf c e4 e6 g4 g6) taken).upper6 pr = true := by
          simp [hostConfigTaking, hostOf, RfcFormIpReading.ipHostOf, hne58, hne50, hne51]
        have hvalid_icmp : ∀ spec, ValidIcmp (control6 (wire p.val) at_.val spec) := by
          intro spec
          have hm8 : 8 ≤ m.length := by have hq40' : 40 ≤ (m.drop 8).length := hq40; rw [List.length_drop] at hq40'; omega
          have hkind_lt : byteAt m 0 < 128 := by
            unfold icmp6Meaning at hx
            by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
            · rw [v6_if_t htr] at hx; cases hx
            rw [v6_if_f htr] at hx
            by_cases ht1 : icmpType m = 1; · unfold icmpType at ht1; omega
            by_cases ht2 : icmpType m = 2; · unfold icmpType at ht2; omega
            by_cases ht3 : icmpType m = 3; · unfold icmpType at ht3; omega
            by_cases ht4 : icmpType m = 4; · unfold icmpType at ht4; omega
            by_cases ht128 : icmpType m = 128
            · rw [v6_if_f ht1, v6_if_f ht2, v6_if_f ht3, v6_if_f ht4, v6_if_t ht128] at hx
              simp only [Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
            by_cases ht129 : icmpType m = 129
            · rw [v6_if_f ht1, v6_if_f ht2, v6_if_f ht3, v6_if_f ht4, v6_if_f ht128, v6_if_t ht129] at hx
              simp only [Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
            rw [v6_if_f ht1, v6_if_f ht2, v6_if_f ht3, v6_if_f ht4, v6_if_f ht128, v6_if_f ht129] at hx
            by_cases hlt : icmpType m < 128
            · exact hlt
            · rw [v6_if_f hlt, Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
          refine ⟨?_, hm8, ?_⟩
          · have hck_eq : (control6 (wire p.val) at_.val spec).checksumBytes =
                pseudoHeader6 src6 dst6 m.length nhIcmpv6 ++ m := by
              unfold Control.checksumBytes control6 pseudoHeader6
              have hs_nat : natBytes 16 src6.toNat = source6 (wire p.val) := by
                rw [← hsrc_bv, UScalar.bv_toNat, hsrc, source6_eq (wire p.val) (by simpa [wire_length] using h40)]
              have hd_nat : natBytes 16 dst6.toNat = destination6 (wire p.val) := by
                rw [← hdst_bv, UScalar.bv_toNat, hdst, destination6_eq (wire p.val) (by simpa [wire_length] using h40)]
              rw [hs_nat, hd_nat]; simp only [m, nhIcmpv6, List.append_assoc]; rfl
            unfold ValidChecksum; rw [hck_eq]; exact hck
          · simp only [control6, ↓reduceIte]; exact ⟨fun _ => hnd_lt128 _ hkind_lt, Or.inl hkind_lt⟩
        have hrec : RecvIcmp6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val)
            (.error pr (error6 (wire p.val) at_.val (some (destination6 (wire p.val))) (m.drop 8) pr up)) :=
          ⟨at_.val, hacc, hvalid_icmp, hup6, m.drop 8, up, by rw [hmsg_eq]; exact hxq, hq40, hqv6, hcu0,
            qualified, some (destination6 (wire p.val)), rfl, rfl⟩
        have hans : Answer6 (q.cfg6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken)) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val (.toUpperLayer pr x) [] q.sent6Frag q.paths (cacheSlots := q.pmtu6Slots) := by
          refine ⟨fun _ => ⟨x, false, hx, (fun h => by cases h), hact (.toUpperLayer pr x) (by rw [selected]), ?_⟩,
            fun ⟨e, he⟩ => absurd he (hno_err e)⟩
          cases x <;> exact ⟨rfl, rfl, by simp [ipChoices, RfcFormIpReading.ipHostChoices]⟩
        have hstep : Whole.Step (hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) none none) ipChoices q
            (.icmp6 now.val (wire p.val) (IpLayerV4.castOf link != .unicast)
              (.error pr (error6 (wire p.val) at_.val (some (destination6 (wire p.val))) (m.drop 8) pr up))
              (.toUpperLayer pr x) []) q :=
          StepIcmp6Facts.step (position := at_.val) (paths := q.paths) (sent6Frag' := q.sent6Frag)
            { upward := hrec, accepted := hacc, answer := hans, state_eq := by cases q; simp }
        exact ⟨{
          a := .Up u, h' := s.host, out := _, act := _, owe := [], sg6 := none, q' := q
          icmp_ok := hbody_eq, route_ok := (fun _ h => by cases h), step := hstep, arrival_out := hread
          inv := hinv, core := hostSameCore_refl s.host, limit := rfl, reasm_eq := rfl, aged_eq := rfl }⟩
    have hnd_of_err : ∀ (x : Icmp6Message), icmp6Meaning m = some x → errorQuote6 x = some (m.drop 8) →
        icmp6NdNoFragmentType (icmpType m) = false := by
      intro x hx hxq; apply hnd_lt128
      unfold icmp6Meaning at hx
      by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
      · rw [v6_if_t htr] at hx; cases hx
      rw [v6_if_f htr] at hx
      by_cases ht1 : icmpType m = 1; · omega
      by_cases ht2 : icmpType m = 2; · omega
      by_cases ht3 : icmpType m = 3; · omega
      by_cases ht4 : icmpType m = 4; · omega
      by_cases ht128 : icmpType m = 128
      · rw [v6_if_f ht1, v6_if_f ht2, v6_if_f ht3, v6_if_f ht4, v6_if_t ht128] at hx
        simp only [Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
      by_cases ht129 : icmpType m = 129
      · rw [v6_if_f ht1, v6_if_f ht2, v6_if_f ht3, v6_if_f ht4, v6_if_f ht128, v6_if_t ht129] at hx
        simp only [Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
      rw [v6_if_f ht1, v6_if_f ht2, v6_if_f ht3, v6_if_f ht4, v6_if_f ht128, v6_if_f ht129] at hx
      by_cases hlt : icmpType m < 128
      · exact hlt
      · rw [v6_if_f hlt, Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
    cases msg with
    | V6DestinationUnreachable code =>
      dsimp only at hmean hdisp
      exact hquoted_branch _ hmean rfl (fun act ha => by
        unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩) hdisp
    | V6TimeExceeded code =>
      dsimp only at hmean hdisp
      exact hquoted_branch _ hmean rfl (fun act ha => by
        unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩) hdisp
    | V6ParameterProblem code ptr =>
      dsimp only at hmean hdisp
      exact hquoted_branch _ hmean rfl (fun act ha => by
        unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩) hdisp
    | V6PacketTooBig mtu =>
      dsimp only at hmean hdisp
      have hmtu_u : (UScalar.cast .Usize mtu : Usize).val = mtu.val := U32.cast_Usize_val_eq mtu
      have h1280_v : v6.MTU_MIN.val = 1280 := by unfold v6.MTU_MIN; rfl
      by_cases hlt1280 : UScalar.cast .Usize mtu < v6.MTU_MIN
      · have hlt_v : mtu.val < 1280 := by
          have h1 : (UScalar.cast .Usize mtu : Usize).val < v6.MTU_MIN.val := by scalar_tac
          omega
        have hlt_bv : (BitVec.ofNat 32 mtu.val).toNat < ipv6MinMtu := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]; exact hlt_v
        have hans : Answer6 (q.cfg6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken)) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val .discard [] q.sent6Frag q.paths (cacheSlots := q.pmtu6Slots) := by
          refine ⟨fun _ => ⟨_, true, hmean, fun _ => ⟨_, _, rfl, Or.inl hlt_bv⟩, ?_, rfl, rfl, rfl⟩,
            fun ⟨e, he⟩ => absurd he (hno_err e)⟩
          unfold Icmp6AllowedAction; simp [hmean]
        have hstep : Whole.Step (hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) none none) ipChoices q
            (.icmp6 now.val (wire p.val) (IpLayerV4.castOf link != .unicast) .none .discard []) q :=
          StepIcmp6Facts.step (position := at_.val) (paths := q.paths) (sent6Frag' := q.sent6Frag)
            { upward := rfl, accepted := hacc, answer := hans, state_eq := by cases q; simp }
        exact ⟨{
          a := .Done, h' := s.host, out := .none, act := .discard, owe := [], sg6 := none, q' := q
          icmp_ok := by rw [hdisp]; exact v6_step_bind (show lift (UScalar.cast .Usize mtu) = ok _ from rfl) (by rw [v6_if_t hlt1280])
          route_ok := (fun _ h => by cases h), step := hstep, arrival_out := rfl
          inv := hinv, core := hostSameCore_refl s.host, limit := rfl, reasm_eq := rfl, aged_eq := rfl }⟩
      · have hge_v : 1280 ≤ mtu.val := by
          have h1 : v6.MTU_MIN.val ≤ (UScalar.cast .Usize mtu : Usize).val := by scalar_tac
          omega
        have hge_bv : 1280 ≤ (BitVec.ofNat 32 mtu.val).toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]; exact hge_v
        exact hquoted_branch _ hmean rfl (fun act ha => by
          have hnot_lt : ¬ ((BitVec.ofNat 32 mtu.val).toNat < ipv6MinMtu ∨ false = true) := by unfold ipv6MinMtu; simp; omega
          unfold Icmp6AllowedAction Icmp6MessageAction; dsimp only; rw [v6_if_f hnot_lt]
          simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩)
          (by rw [hdisp]; exact v6_step_bind (show lift (UScalar.cast .Usize mtu) = ok _ from rfl) (by rw [v6_if_f hlt1280]))
    | V6EchoReply e =>
      dsimp only at hmean hdisp
      have hnd129 : icmp6NdNoFragmentType (icmpType m) = false := by
        have ht129 : icmpType m = 129 := by
          have hm' := hmean; unfold icmp6Meaning at hm'
          by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
          · rw [v6_if_t htr] at hm'; cases hm'
          rw [v6_if_f htr] at hm'
          by_cases h1 : icmpType m = 1; · rw [v6_if_t h1] at hm'; cases hm'
          rw [v6_if_f h1] at hm'
          by_cases h2 : icmpType m = 2; · rw [v6_if_t h2] at hm'; cases hm'
          rw [v6_if_f h2] at hm'
          by_cases h3 : icmpType m = 3; · rw [v6_if_t h3] at hm'; cases hm'
          rw [v6_if_f h3] at hm'
          by_cases h4 : icmpType m = 4; · rw [v6_if_t h4] at hm'; cases hm'
          rw [v6_if_f h4] at hm'
          by_cases h128 : icmpType m = 128; · rw [v6_if_t h128] at hm'; cases hm'
          rw [v6_if_f h128] at hm'
          by_cases h129 : icmpType m = 129; · exact h129
          rw [v6_if_f h129] at hm'
          by_cases hlt : icmpType m < 128
          · rw [v6_if_t hlt] at hm'; cases hm'
          · rw [v6_if_f hlt] at hm'; cases hm'
        rw [ht129]; decide
      have hans : Answer6 (q.cfg6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken)) ipChoices now.val q.paths q.sent6 q.sent6Frag
          (wire p.val) at_.val (.toIcmpUser (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (m.drop 8)))
          [] q.sent6Frag q.paths (cacheSlots := q.pmtu6Slots) := by
        refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
          fun ⟨er, her⟩ => absurd her (hno_err er)⟩
        unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [show icmp6NdNoFragmentType (icmpType (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val))) = false from hnd129,
          Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, rfl⟩
      have hstep : Whole.Step (hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) none none) ipChoices q
          (.icmp6 now.val (wire p.val) (IpLayerV4.castOf link != .unicast) .none
            (.toIcmpUser (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (m.drop 8))) []) q :=
        StepIcmp6Facts.step (position := at_.val) (paths := q.paths) (sent6Frag' := q.sent6Frag)
          { upward := rfl, accepted := hacc, answer := hans, state_eq := by cases q; simp }
      exact ⟨{
        a := .Done, h' := s.host, out := .none, act := _, owe := [], sg6 := none, q' := q
        icmp_ok := hdisp, route_ok := (fun _ h => by cases h), step := hstep, arrival_out := rfl
        inv := hinv, core := hostSameCore_refl s.host, limit := rfl, reasm_eq := rfl, aged_eq := rfl }⟩
    | V6Unknown k code =>
      dsimp only at hmean hdisp
      by_cases hk : k < 128#u8
      · have hkv : k.val < 128 := by scalar_tac
        rw [v6_if_t hkv] at hmean
        have hdrop8 : (m.drop 4).drop 4 = m.drop 8 := by rw [List.drop_drop]
        exact hquoted_branch _ hmean (by simp only [errorQuote6, Option.some.injEq]; exact hdrop8) (fun act ha => by
          unfold Icmp6AllowedAction Icmp6MessageAction
          simp only [hnd_of_err _ hmean (by simp only [errorQuote6, Option.some.injEq]; exact hdrop8),
            Bool.false_eq_true, and_false, ↓reduceIte]
          refine ⟨hmean, ?_⟩
          simp only [ipChoices, RfcFormIpReading.ipHostChoices, Bool.false_eq_true, ↓reduceIte]
          rw [show (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)).drop 4 = m.drop 4 from rfl, hdrop8]
          exact ha) (by rw [hdisp, v6_if_t hk])
      · have hkv : ¬ k.val < 128 := by scalar_tac
        rw [v6_if_f hkv] at hmean
        have hans : Answer6 (q.cfg6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken)) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val .discard [] q.sent6Frag q.paths (cacheSlots := q.pmtu6Slots) := by
          refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
            fun ⟨er, her⟩ => absurd her (hno_err er)⟩
          unfold Icmp6AllowedAction Icmp6MessageAction
          by_cases hnd : hasFragmentHeader6 (wire p.val) = true ∧ icmp6NdNoFragmentType (icmpType m) = true
          · simp [hmean, hnd, ipChoices, RfcFormIpReading.ipHostChoices]
          · simp [hmean, ipChoices, RfcFormIpReading.ipHostChoices]
        have hstep : Whole.Step (hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) none none) ipChoices q
            (.icmp6 now.val (wire p.val) (IpLayerV4.castOf link != .unicast) .none .discard []) q :=
          StepIcmp6Facts.step (position := at_.val) (paths := q.paths) (sent6Frag' := q.sent6Frag)
            { upward := rfl, accepted := hacc, answer := hans, state_eq := by cases q; simp }
        exact ⟨{
          a := .Done, h' := s.host, out := .none, act := .discard, owe := [], sg6 := none, q' := q
          icmp_ok := by rw [hdisp, v6_if_f hk]
          route_ok := (fun _ h => by cases h), step := hstep, arrival_out := rfl
          inv := hinv, core := hostSameCore_refl s.host, limit := rfl, reasm_eq := rfl, aged_eq := rfl }⟩
    | V6EchoRequest _ req =>
      dsimp only at hmean hdisp
      obtain ⟨bmc, hmc_ok, hmc_v⟩ := ok_of_spec (multicast_spec h.destination)
      have hdst_mc_iff : multicast6 (natBytes 16 h.destination.val) = v6IsMulticast dst6.toNat := by
        rw [← hdst_bv, show h.destination.bv.toNat = h.destination.val from rfl, multicast6_natBytes _ (u128_lt _)]; rfl
      have ht128 : icmpType m = 128 := by
        have hm' := hmean; unfold icmp6Meaning at hm'
        by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
        · rw [v6_if_t htr] at hm'; cases hm'
        rw [v6_if_f htr] at hm'
        by_cases h1 : icmpType m = 1; · rw [v6_if_t h1] at hm'; cases hm'
        rw [v6_if_f h1] at hm'
        by_cases h2 : icmpType m = 2; · rw [v6_if_t h2] at hm'; cases hm'
        rw [v6_if_f h2] at hm'
        by_cases h3 : icmpType m = 3; · rw [v6_if_t h3] at hm'; cases hm'
        rw [v6_if_f h3] at hm'
        by_cases h4 : icmpType m = 4; · rw [v6_if_t h4] at hm'; cases hm'
        rw [v6_if_f h4] at hm'
        by_cases h128 : icmpType m = 128; · exact h128
        rw [v6_if_f h128] at hm'
        by_cases h129 : icmpType m = 129; · rw [v6_if_t h129] at hm'; cases hm'
        rw [v6_if_f h129] at hm'
        by_cases hlt : icmpType m < 128
        · rw [v6_if_t hlt] at hm'; cases hm'
        · rw [v6_if_f hlt] at hm'; cases hm'
      by_cases hmd : multicast6 (natBytes 16 h.destination.val) = true
      · have hnd128 : icmp6NdNoFragmentType (icmpType m) = false := by
          rw [ht128]; decide
        have hans : Answer6 (q.cfg6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken)) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val .discard [] q.sent6Frag q.paths (cacheSlots := q.pmtu6Slots) := by
          refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
            fun ⟨er, her⟩ => absurd her (hno_err er)⟩
          unfold Icmp6AllowedAction Icmp6MessageAction
          simp only [show icmp6NdNoFragmentType (icmpType (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val))) = false from hnd128,
            Bool.false_eq_true, and_false, ↓reduceIte]
          exact ⟨hmean, Or.inr ⟨trivial, Or.inl (by rw [← hdst_mc_iff]; exact hmd)⟩⟩
        have hstep : Whole.Step (hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) none none) ipChoices q
            (.icmp6 now.val (wire p.val) (IpLayerV4.castOf link != .unicast) .none .discard []) q :=
          StepIcmp6Facts.step (position := at_.val) (paths := q.paths) (sent6Frag' := q.sent6Frag)
            { upward := rfl, accepted := hacc, answer := hans, state_eq := by cases q; simp }
        exact ⟨{
          a := .Done, h' := s.host, out := .none, act := .discard, owe := [], sg6 := none, q' := q
          icmp_ok := by rw [hdisp]; exact v6_step_bind hmc_ok (by rw [hmc_v, v6_if_t hmd])
          route_ok := (fun _ h => by cases h), step := hstep, arrival_out := rfl
          inv := hinv, core := hostSameCore_refl s.host, limit := rfl, reasm_eq := rfl, aged_eq := rfl }⟩
      · have hmd_f : multicast6 (natBytes 16 h.destination.val) = false := Bool.eq_false_iff.mpr hmd
        obtain ⟨h', hecho⟩ :=
          v6_echo_taking s q now router hinv aged h at_ req p h40 h40_at hle hend_le hend32
            hlim hsrc hdst haddr hmd_f hno_err hmean (hasFragmentHeader6 (wire p.val))
        rcases hecho.outcome with ⟨act, owe, sg6, hanswered⟩ | ⟨_, hfull⟩
        · have hicmp_ok : v6.icmp mem s.host now false p = ok (.Done, h') := by
            rw [hdisp]; exact v6_step_bind hmc_ok (by rw [hmc_v, v6_if_f hmd]; exact v6_step_bind hecho.echo_ok rfl)
          have hacc' : Accepted6 (hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) none sg6) (wire p.val) 58 at_.val := by
            have hwalk : ∀ lim nh pos fld fst,
                walkFrom (hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) none sg6) (wire p.val) lim nh pos fld fst =
                  walkFrom (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val) lim nh pos fld fst := by
              intro lim nh pos fld fst
              have hoptRaw : ∀ grp hp fuel p0 fin,
                  optionsRaw (hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) none sg6) (wire p.val) grp hp fuel p0 fin =
                    optionsRaw (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val) grp hp fuel p0 fin := by
                intro grp hp fuel; induction fuel with
                | zero => intros; rfl
                | succ fuel ih => intro p0 fin; simp only [optionsRaw, ih]; rfl
              have hopt : ∀ grp hp fuel p0 fin,
                  options (hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) none sg6) (wire p.val) grp hp fuel p0 fin =
                    options (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val) grp hp fuel p0 fin := by
                intro grp hp fuel p0 fin; simp only [options, hoptRaw]
              have hw : ∀ grp fuel nh0 p0 fld0 fst0,
                  walk (hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) none sg6) (wire p.val) lim grp fuel nh0 p0 fld0 fst0 =
                    walk (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val) lim grp fuel nh0 p0 fld0 fst0 := by
                intro grp fuel; induction fuel with
                | zero => intros; rfl
                | succ fuel ih => intro nh0 p0 fld0 fst0; simp only [walk, hopt, ih]; rfl
              exact hw _ _ _ _ _ _
            exact ⟨hacc.1, hacc.2.1, by rw [hwalk]; exact hacc.2.2⟩
          have hnot_up : (match act with | .toUpperLayer _ _ => RecvIcmp6 (hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) none sg6) (wire p.val) .none | _ => True) := by
            rcases hanswered.owe_shape with ⟨_, hnu⟩ | ⟨_, _, rfl⟩
            · cases act with | toUpperLayer pr msg => exact absurd rfl (hnu pr msg) | _ => trivial
            · trivial
          have hstep : Whole.Step (hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) none sg6) ipChoices q
              (.icmp6 now.val (wire p.val) (IpLayerV4.castOf link != .unicast) .none act owe)
              { q with owed := q.owed ++ owe } :=
            ⟨by cases act with | toUpperLayer _ _ => exact hnot_up | _ => rfl,
              at_.val, q.paths, q.sent6Frag, hacc', hanswered.answer, rfl⟩
          exact ⟨{
            a := .Done, h' := h', out := .none, act := act, owe := owe, sg6 := sg6, q' := { q with owed := q.owed ++ owe }
            icmp_ok := hicmp_ok, route_ok := hanswered.route_ok, step := hstep, arrival_out := rfl
            inv := hanswered.inv, core := hecho.core, limit := hecho.limit, reasm_eq := rfl, aged_eq := rfl }⟩
        · exfalso
          have hb : byteAt (wire p.val) at_.val = 128 := by
            have h := ht128
            simp only [icmpType, byteAt, m, slice] at h
            by_cases hz : limit6 (wire p.val) - at_.val = 0
            · rw [hz] at h; simp at h
            · simpa [byteAt, List.getElem?_take, hz, Nat.pos_of_ne_zero hz] using h
          have hlt : at_.val < p.length := by
            by_contra hge
            rw [byteAt_wire_ge _ _ (by simp only [Slice.length] at hge; omega)] at hb
            omega
          have h128 : p.val[at_.val] = 128#u8 := by
            apply UScalar.eq_of_val_eq
            rw [← byteAt_wire p.val at_.val hlt, hb]; rfl
          have := hroom ⟨hlt, h128⟩
          omega
    | _ =>
      dsimp only at hmean
      exact absurd hmean (icmp6Meaning_ne_none_of_no_error src6 dst6 m hno_err)

/-- The same with nothing taken in. -/
theorem v6_icmp_evolved
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize)
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (aged : q.aged = s.host.now.val)
    (hroom : (∃ hlt : at_.val < p.length, p.val[at_.val] = 128#u8) → s.host.icmp.len.val < s.host.icmp.count.val)
    (hdec : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h))
    (htail : h.tail = .Upper 58#u8 at_)
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (hacc : Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) 58 at_.val)
    (h40 : 40 ≤ p.length) (hv6 : v6Version (wire p.val) = 6)
    (h40_at : 40 ≤ at_.val)
    (hle : at_.val ≤ h.end.val) (hend_le : h.end.val ≤ p.length) (hend32 : h.end.val ≤ U32.max)
    (hlim : h.end.val = limit6 (wire p.val))
    (hsrc : h.source.val = v6Src (wire p.val)) (hdst : h.destination.val = v6Dst (wire p.val)) :
    Nonempty (V6IcmpEvolvedOut c e4 e6 r4 r6 g4 g6 s q now link p) := by
  have law := @v6_icmp_taking R MB c e4 e6 r4 r6 g4 g6 s q now {} (fun none => by cases none)
  simp only [hostConfigTaking_none] at law
  exact law link p h at_ hinv aged hroom hdec htail haddr hacc h40 hv6 h40_at hle hend_le hend32
    hlim hsrc hdst

end V6IcmpEvolved

#print axioms v6_icmp_taking
#print axioms v6_icmp_evolved

end StackGlue.Poll
