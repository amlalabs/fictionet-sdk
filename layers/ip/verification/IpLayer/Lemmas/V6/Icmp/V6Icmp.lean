import IpLayer.Lemmas.V6.Icmp.V6MessageOf

/-! # IPv6 ICMPv6 handling (`v6.icmp`)

This file: `v6_icmp_dispatch`, `V6IcmpOut`, `v6_icmp_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-! ## `v6.icmp` (100% unconditional when `s.host.icmp.len < s.host.icmp.count`) -/

private theorem v6_icmp_dispatch
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (fragments : Bool) (p : Slice U8)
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
                   let host1 ← v6.too_big mem host now mtu p at_ h.end
                   match o1 with | none => ok (.Done, host1) | some e => ok (.Up e, host1)
      | some (.V6EchoRequest req) =>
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
  dsimp only at htail
  subst htail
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
    | V6EchoRequest _ => rfl
    | V6EchoReply _ => simp only [v6.error_kind, bind_ok, Bool.false_eq_true, ↓reduceIte]
    | V6Unknown k c =>
      unfold v6.error_kind; dsimp only
      by_cases hk : k < 128#u8 <;> simp only [hk, bind_ok, ↓reduceIte, Bool.false_eq_true]; rfl
    | _ => simp only [v6.error_kind, bind_ok, Bool.false_eq_true, ↓reduceIte]

/-- What `v6.icmp` gives for an ICMPv6 message: the arrival `a`, the host `h'`,
the `icmp6` event's output `out`, action `act` and errors owed `owe`, and the
state `q'` it steps to. -/
structure V6IcmpOut
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8) : Type where
  a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken
  h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
  out : Upward
  act : Icmp6Action
  owe : List StackBoundary.Frame
  q' : Whole.State
  icmp_ok : v6.icmp mem s.host now false p = ok (a, h')
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.icmp6 now.val (wire p.val) (link != .Unicast) out act owe) q'
  /-- What goes up is the event's output. The match does not generalize over
  `icmp_ok`. -/
  arrival_out : (match (generalizing := false) a with
       | .Done => out = .none
       | .Up u => ReadUp6 u (.upward out)
       | .Held | .Refused _ => False)
  inv : IpInv mem c e4 e6 g4 g6 { s with host := h' } q'
  core : HostSameCore s.host { h' with pmtu6 := s.host.pmtu6, has_pmtu6 := s.host.has_pmtu6 }
  limit : h'.limit = s.host.limit

theorem v6_icmp_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hroom : s.host.icmp.len.val < s.host.icmp.count.val)
    (hdec : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h))
    (htail : h.tail = .Upper 58#u8 at_)
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (hacc : Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) 58 at_.val)
    (h40 : 40 ≤ p.length) (hv6 : v6Version (wire p.val) = 6)
    (h40_at : 40 ≤ at_.val)
    (hle : at_.val ≤ h.end.val) (hend_le : h.end.val ≤ p.length) (hend32 : h.end.val ≤ U32.max)
    (hlim : h.end.val = limit6 (wire p.val))
    (hsrc : h.source.val = v6Src (wire p.val)) (hdst : h.destination.val = v6Dst (wire p.val)) :
    Nonempty (V6IcmpOut mem c e4 e6 g4 g6 s q now link p) := by
  let m := slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)
  let src6 := addr6 (source6 (wire p.val))
  let dst6 := addr6 (destination6 (wire p.val))
  have hsrc_bv : h.source.bv = src6 := by
    rw [show src6 = addr6 (source6 (wire p.val)) from rfl, source6_eq (wire p.val) (by simpa [wire_length] using h40), ← hsrc, addr6_natBytes]
  have hdst_bv : h.destination.bv = dst6 := by
    rw [show dst6 = addr6 (destination6 (wire p.val)) from rfl, destination6_eq (wire p.val) (by simpa [wire_length] using h40), ← hdst, addr6_natBytes]
  have hacc_uniq : ∀ pos', Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) 58 pos' → pos' = at_.val := by
    intro pos' hp'
    have h1 := hacc.2.2; have h2 := hp'.2.2
    rw [h1] at h2; injection h2 with _ hp; exact hp.symm
  have hnd_lt128 : ∀ k, k < 128 → icmp6NdNoFragmentType k = false := by
    intro k hk; unfold icmp6NdNoFragmentType; simp; omega
  obtain ⟨om, hom_ok, hom_spec⟩ := v6_message_of_spec h at_ p h40 hle hend_le hsrc hdst hlim
  have hdisp := v6_icmp_dispatch mem s.host now false p h at_ om hdec htail hom_ok
  cases om with
  | none =>
    obtain ⟨err, herr⟩ := hom_spec
    have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag
        (wire p.val) at_.val .discard [] q.sent6Frag q.paths (cacheSlots := q.pmtu6Slots) :=
      ⟨fun hno => absurd herr (hno err), fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.icmp6 now.val (wire p.val) (link != .Unicast) .none .discard []) q :=
      StepIcmp6Facts.step (position := at_.val) (paths := q.paths) (sent6Frag' := q.sent6Frag)
        { upward := rfl, accepted := hacc, answer := hans, state_eq := by cases q; simp }
    exact ⟨
      { a := .Done
        h' := s.host
        out := .none
        act := .discard
        owe := []
        q' := q
        icmp_ok := hdisp
        step := hstep
        arrival_out := rfl
        inv := hinv
        core := hostSameCore_refl s.host
        limit := rfl }⟩
  | some msg =>
    obtain ⟨hno_err, hck, hmean⟩ := hom_spec
    have hquoted_branch : ∀ (x : Icmp6Message) (post : Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)),
        icmp6Meaning m = some x →
        errorQuote6 x = some (m.drop 8) →
        (∀ act, (match deliveredQuotedProtocol6 (m.drop 8) with
            | some pr => act = .toUpperLayer pr x
            | none => act = .discard) →
          Icmp6AllowedAction (protocolConfig6 (hostOf c e4 e6 g4 g6)) ipChoices.recognizes6 false
            (nodeAddresses (hostOf c e4 e6 g4 g6)) src6 dst6 m x act false (hasFragmentHeader6 (wire p.val))) →
        (∃ h1 paths1, post = ok h1 ∧ HostSameCore s.host { h1 with pmtu6 := s.host.pmtu6, has_pmtu6 := s.host.has_pmtu6 } ∧
            h1.limit = s.host.limit ∧
            (match x with
             | .packetTooBig mtu' q0 =>
                 (invokingProtocol q0 = none → paths1 = q.paths) ∧
                 ∀ pr, invokingProtocol q0 = some pr → ∀ sent,
                   cachedTooBig6 q.pmtu6Slots (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths now.val (Whole.key6 q0) mtu'.toNat sent paths1
             | _ => paths1 = q.paths) ∧
            IpInv mem c e4 e6 g4 g6 { s with host := h1 } { q with paths := paths1 }) →
        v6.icmp mem s.host now false p =
          (do let o1 ← v6.quoted h at_ false p
              let h1 ← post
              match o1 with | none => ok (.Done, h1) | some e => ok (.Up e, h1)) →
        Nonempty (V6IcmpOut mem c e4 e6 g4 g6 s q now link p) := by
      intro x post hx hxq hact hpost hbody_eq
      have hmsg_eq : icmp6Message m = x := icmp6Message_eq_of_meaning m x hx
      obtain ⟨h1, paths1, hpost_ok, hcore1, hlim1, htb1, hinv1⟩ := hpost
      -- The PMTU records after the message: the same unless it is a Packet Too Big
      -- whose quote has an upper layer (RFC 8201 4).
      have hans_tb : ∀ pr, invokingProtocol (m.drop 8) = some pr →
          (match x with
           | .packetTooBig mtu' q0 =>
               cachedTooBig6 q.pmtu6Slots (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths now.val (Whole.key6 q0) mtu'.toNat
                 (decide ((source6 q0, destination6 q0) ∈ q.sent6)) paths1
           | _ => paths1 = q.paths) := by
        intro pr hpr
        cases x with
        | packetTooBig _ q0 =>
          have hq0 : q0 = m.drop 8 := by simpa [errorQuote6] using hxq
          subst hq0; exact htb1.2 pr hpr _
        | _ => exact htb1
      obtain ⟨ou, hou_ok, hou_spec⟩ := v6_quoted_spec h at_ false p h40 hv6 h40_at hle hend_le hend32 hlim
      rw [hou_ok, bind_ok, hpost_ok, bind_ok] at hbody_eq
      cases ou with
      | none =>
        cases selected : deliveredQuotedProtocol6 (m.drop 8) with
        | none =>
          have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag
              (wire p.val) at_.val .discard [] q.sent6Frag paths1 (cacheSlots := q.pmtu6Slots) :=
            ⟨fun _ => ⟨x, false, hx, (fun h => by cases h), hact .discard (by rw [selected]), rfl, rfl,
              discardPaths6_of_quote (message := x) (next := paths1) (st := q.paths)
                (by cases x <;> exact htb1)⟩,
              fun ⟨e, he⟩ => absurd he (hno_err e)⟩
          have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
              (.icmp6 now.val (wire p.val) (link != .Unicast) .none .discard []) { q with paths := paths1 } :=
            StepIcmp6Facts.step (position := at_.val) (paths := paths1) (sent6Frag' := q.sent6Frag)
              { upward := rfl, accepted := hacc, answer := hans, state_eq := by cases q; simp }
          exact ⟨
            { a := .Done
              h' := h1
              out := .none
              act := .discard
              owe := []
              q' := { q with paths := paths1 }
              icmp_ok := hbody_eq
              step := hstep
              arrival_out := rfl
              inv := hinv1
              core := hcore1
              limit := hlim1 }⟩
        | some pr =>
          have raw := invokingProtocol_of_delivered6 selected
          have unsupported : pr = 58 ∨ pr = 50 ∨ pr = 51 := by
            rcases hou_spec with ⟨_, none⟩ | ⟨parsed, upper, hrefused⟩
            · rw [selected] at none
              cases none
            · have long := hrefused.len_ge_40; have version := hrefused.version_6
              have atUpper := hrefused.chain_upper; have protocol := hrefused.invoking
              rcases hrefused.excluded with unsupported | short
              · have equal : parsed = pr := Option.some.inj (protocol.symm.trans raw)
                exact equal ▸ unsupported
              · have undelivered := deliveredQuotedProtocol6_of_upper long version atUpper
                simp only [short, Bool.false_eq_true, ↓reduceIte] at undelivered
                rw [selected] at undelivered
                cases undelivered
          have hrec_none : RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire p.val) .none := by
            rintro ⟨position, quote, transport, upper, accepted, _, registered, hit, long, version, atUpper, eligible⟩
            have exactPos := hacc_uniq position accepted
            subst position
            rw [hmsg_eq, hxq, Option.some.injEq] at hit
            subst quote
            have read := deliveredQuotedProtocol6_of_upper long version atUpper
            rw [selected, v6_if_t eligible] at read
            have equal : pr = transport := Option.some.inj read
            subst transport
            rcases unsupported with rfl | rfl | rfl <;> simp [hostOf, RfcFormIpReading.ipHostOf] at registered
          have htb := hans_tb pr raw
          have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag
              (wire p.val) at_.val (.toUpperLayer pr x) [] q.sent6Frag paths1 (cacheSlots := q.pmtu6Slots) := by
            refine ⟨fun _ => ⟨x, false, hx, (fun h => by cases h), hact (.toUpperLayer pr x) (by rw [selected]), ?_⟩,
              fun ⟨e, he⟩ => absurd he (hno_err e)⟩
            cases x <;> exact ⟨rfl, rfl, htb⟩
          have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
              (.icmp6 now.val (wire p.val) (link != .Unicast) .none (.toUpperLayer pr x) [])
              { q with paths := paths1 } :=
            StepIcmp6Facts.step (position := at_.val) (paths := paths1) (sent6Frag' := q.sent6Frag)
              { upward := hrec_none, accepted := hacc, answer := hans, state_eq := by cases q; simp }
          exact ⟨
            { a := .Done
              h' := h1
              out := .none
              act := .toUpperLayer pr x
              owe := []
              q' := { q with paths := paths1 }
              icmp_ok := hbody_eq
              step := hstep
              arrival_out := rfl
              inv := hinv1
              core := hcore1
              limit := hlim1 }⟩
      | some u =>
        obtain ⟨pr, up, hqup⟩ := hou_spec
        have hq40 := hqup.len_ge_40; have hqv6 := hqup.version_6; have hcu0 := hqup.chain_upper
        have hinv_s := hqup.invoking; have hne58 := hqup.not_icmp; have hne50 := hqup.not_esp
        have hne51 := hqup.not_ah; have qualified := hqup.eligible; have hread := hqup.read
        have selected : deliveredQuotedProtocol6 (m.drop 8) = some pr := by
          rw [deliveredQuotedProtocol6_of_upper hq40 hqv6 hcu0, v6_if_t qualified]
        have hup6 : (hostOf c e4 e6 g4 g6).upper6 pr = true := by
          simp [hostOf, RfcFormIpReading.ipHostOf, hne58, hne50, hne51]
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
          · simp only [control6, ↓reduceIte]
            exact ⟨fun _ => hnd_lt128 _ hkind_lt, Or.inl hkind_lt⟩
        have hrec : RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire p.val)
            (.error pr (error6 (wire p.val) at_.val (some (destination6 (wire p.val))) (m.drop 8) pr up)) :=
          ⟨at_.val, hacc, hvalid_icmp, hup6, m.drop 8, up, by rw [hmsg_eq]; exact hxq, hq40, hqv6, hcu0,
            qualified, some (destination6 (wire p.val)), rfl, rfl⟩
        have htb := hans_tb pr hinv_s
        have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val (.toUpperLayer pr x) [] q.sent6Frag paths1 (cacheSlots := q.pmtu6Slots) := by
          refine ⟨fun _ => ⟨x, false, hx, (fun h => by cases h), hact (.toUpperLayer pr x) (by rw [selected]), ?_⟩,
            fun ⟨e, he⟩ => absurd he (hno_err e)⟩
          cases x with
          | packetTooBig _ _ => exact ⟨rfl, rfl, htb⟩
          | _ => exact ⟨rfl, rfl, htb⟩
        have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
            (.icmp6 now.val (wire p.val) (link != .Unicast)
              (.error pr (error6 (wire p.val) at_.val (some (destination6 (wire p.val))) (m.drop 8) pr up))
              (.toUpperLayer pr x) []) { q with paths := paths1 } :=
          StepIcmp6Facts.step (position := at_.val) (paths := paths1) (sent6Frag' := q.sent6Frag)
            { upward := hrec, accepted := hacc, answer := hans, state_eq := by cases q; simp }
        exact ⟨
          { a := .Up u
            h' := h1
            out := _
            act := _
            owe := []
            q' := { q with paths := paths1 }
            icmp_ok := hbody_eq
            step := hstep
            arrival_out := hread
            inv := hinv1
            core := hcore1
            limit := hlim1 }⟩
    have hnd_of_err : ∀ (x : Icmp6Message), icmp6Meaning m = some x → errorQuote6 x = some (m.drop 8) →
        icmp6NdNoFragmentType (icmpType m) = false := by
      intro x hx hxq
      apply hnd_lt128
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
      apply hquoted_branch _ (ok s.host) hmean rfl
      · intro act ha; unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩
      · exact ⟨s.host, q.paths, rfl, hostSameCore_refl s.host, rfl, rfl, by cases q; exact hinv⟩
      · rw [hdisp]; simp only [bind_ok]
    | V6TimeExceeded code =>
      dsimp only at hmean hdisp
      apply hquoted_branch _ (ok s.host) hmean rfl
      · intro act ha; unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩
      · exact ⟨s.host, q.paths, rfl, hostSameCore_refl s.host, rfl, rfl, by cases q; exact hinv⟩
      · rw [hdisp]; simp only [bind_ok]
    | V6ParameterProblem code ptr =>
      dsimp only at hmean hdisp
      apply hquoted_branch _ (ok s.host) hmean rfl
      · intro act ha; unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩
      · exact ⟨s.host, q.paths, rfl, hostSameCore_refl s.host, rfl, rfl, by cases q; exact hinv⟩
      · rw [hdisp]; simp only [bind_ok]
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
        have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val .discard [] q.sent6Frag q.paths (cacheSlots := q.pmtu6Slots) := by
          refine ⟨fun _ => ⟨_, true, hmean, fun _ => ⟨_, _, rfl, Or.inl hlt_bv⟩, ?_, rfl, rfl, rfl⟩,
            fun ⟨e, he⟩ => absurd he (hno_err e)⟩
          unfold Icmp6AllowedAction; simp [hmean]
        have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
            (.icmp6 now.val (wire p.val) (link != .Unicast) .none .discard []) q :=
          StepIcmp6Facts.step (position := at_.val) (paths := q.paths) (sent6Frag' := q.sent6Frag)
            { upward := rfl, accepted := hacc, answer := hans, state_eq := by cases q; simp }
        exact ⟨
          { a := .Done
            h' := s.host
            out := .none
            act := .discard
            owe := []
            q' := q
            icmp_ok := by rw [hdisp]; exact v6_step_bind (show lift (UScalar.cast .Usize mtu) = ok _ from rfl) (by rw [v6_if_t hlt1280])
            step := hstep
            arrival_out := rfl
            inv := hinv
            core := hostSameCore_refl s.host
            limit := rfl }⟩
      · have hge_v : 1280 ≤ mtu.val := by
          have h1 : v6.MTU_MIN.val ≤ (UScalar.cast .Usize mtu : Usize).val := by scalar_tac
          omega
        have hge_bv : 1280 ≤ (BitVec.ofNat 32 mtu.val).toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]; exact hge_v
        apply hquoted_branch _ (v6.too_big mem s.host now mtu p at_ h.end) hmean rfl
        · intro act ha
          have hnot_lt : ¬ ((BitVec.ofNat 32 mtu.val).toNat < ipv6MinMtu ∨ false = true) := by
            unfold ipv6MinMtu; simp; omega
          unfold Icmp6AllowedAction Icmp6MessageAction; dsimp only
          rw [v6_if_f hnot_lt]
          simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩
        · -- RFC 8201 4: the Packet Too Big lowers the PMTU of the quoted packet's path.
          have hpl : p.val.length = p.length := rfl
          have hm_len : m.length = h.end.val - at_.val := by
            simp only [m, slice, List.length_take, List.length_drop, wire_length, hpl, ← hlim]; omega
          have hq0 : at_.val + 8 ≤ h.end.val → wire (p.val.slice (at_.val + 8) h.end.val) = m.drop 8 := by
            intro _
            simp only [m, slice, List.slice, ← hlim]
            unfold wire
            rw [List.map_take, List.map_drop, List.drop_take, List.drop_drop]
            congr 1
          have hq0len : (m.drop 8).length = h.end.val - at_.val - 8 := by rw [List.length_drop, hm_len]
          obtain ⟨t, htbp⟩ := too_big_spec mem c e4 e6 g4 g6 s q hinv.toIpInv0 now mtu p at_ h.end
            hle hend_le (m.drop 8) hq0 hq0len
          refine ⟨_, { q.paths with paths := IpLayerPmtu.pmtuPaths t.val }, htbp.too_big_ok, hostSameCore_refl s.host, rfl,
            ⟨fun hn => ?_, fun pr hpr sent => ?_⟩, ipInv_with_pmtu hinv t htbp.cache⟩
          · rw [(htbp.unchanged (Or.inr hn)).2.2]
          · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]
            exact htbp.received hge_v pr hpr sent
        · rw [hdisp]; exact v6_step_bind (show lift (UScalar.cast .Usize mtu) = ok _ from rfl) (by rw [v6_if_f hlt1280])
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
      have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag
          (wire p.val) at_.val (.toIcmpUser (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (m.drop 8)))
          [] q.sent6Frag q.paths (cacheSlots := q.pmtu6Slots) := by
        refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
          fun ⟨er, her⟩ => absurd her (hno_err er)⟩
        unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [show icmp6NdNoFragmentType (icmpType (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val))) = false from hnd129,
          Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, rfl⟩
      have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
          (.icmp6 now.val (wire p.val) (link != .Unicast) .none
            (.toIcmpUser (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (m.drop 8))) []) q :=
        StepIcmp6Facts.step (position := at_.val) (paths := q.paths) (sent6Frag' := q.sent6Frag)
          { upward := rfl, accepted := hacc, answer := hans, state_eq := by cases q; simp }
      exact ⟨
        { a := .Done
          h' := s.host
          out := .none
          act := _
          owe := []
          q' := q
          icmp_ok := hdisp
          step := hstep
          arrival_out := rfl
          inv := hinv
          core := hostSameCore_refl s.host
          limit := rfl }⟩
    | V6Unknown k code =>
      dsimp only at hmean hdisp
      by_cases hk : k < 128#u8
      · have hkv : k.val < 128 := by scalar_tac
        rw [v6_if_t hkv] at hmean
        have hdrop8 : (m.drop 4).drop 4 = m.drop 8 := by rw [List.drop_drop]
        apply hquoted_branch _ (ok s.host) hmean (by simp only [errorQuote6, Option.some.injEq]; exact hdrop8)
        · intro act ha
          unfold Icmp6AllowedAction Icmp6MessageAction
          simp only [hnd_of_err _ hmean (by simp only [errorQuote6, Option.some.injEq]; exact hdrop8),
            Bool.false_eq_true, and_false, ↓reduceIte]
          refine ⟨hmean, ?_⟩
          simp only [ipChoices, RfcFormIpReading.ipHostChoices, Bool.false_eq_true, ↓reduceIte]
          rw [show (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)).drop 4 = m.drop 4 from rfl, hdrop8]
          exact ha
        · exact ⟨s.host, q.paths, rfl, hostSameCore_refl s.host, rfl, rfl, by cases q; exact hinv⟩
        · rw [hdisp, v6_if_t hk]; simp only [bind_ok]
      · have hkv : ¬ k.val < 128 := by scalar_tac
        rw [v6_if_f hkv] at hmean
        have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val .discard [] q.sent6Frag q.paths (cacheSlots := q.pmtu6Slots) := by
          refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
            fun ⟨er, her⟩ => absurd her (hno_err er)⟩
          unfold Icmp6AllowedAction Icmp6MessageAction
          by_cases hnd : hasFragmentHeader6 (wire p.val) = true ∧ icmp6NdNoFragmentType (icmpType m) = true
          · simp [hmean, hnd, ipChoices, RfcFormIpReading.ipHostChoices]
          · simp [hmean, ipChoices, RfcFormIpReading.ipHostChoices]
        have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
            (.icmp6 now.val (wire p.val) (link != .Unicast) .none .discard []) q :=
          StepIcmp6Facts.step (position := at_.val) (paths := q.paths) (sent6Frag' := q.sent6Frag)
            { upward := rfl, accepted := hacc, answer := hans, state_eq := by cases q; simp }
        exact ⟨
          { a := .Done
            h' := s.host
            out := .none
            act := .discard
            owe := []
            q' := q
            icmp_ok := by rw [hdisp, v6_if_f hk]
            step := hstep
            arrival_out := rfl
            inv := hinv
            core := hostSameCore_refl s.host
            limit := rfl }⟩
    | V6EchoRequest req =>
      dsimp only at hmean hdisp
      obtain ⟨bmc, hmc_ok, hmc_v⟩ := ok_of_spec (multicast_spec h.destination)
      have hdst_mc_iff : multicast6 (natBytes 16 h.destination.val) = v6IsMulticast dst6.toNat := by
        rw [← hdst_bv, show h.destination.bv.toNat = h.destination.val from rfl, multicast6_natBytes _ (u128_lt _)]; rfl
      by_cases hmd : multicast6 (natBytes 16 h.destination.val) = true
      · have hnd128 : icmp6NdNoFragmentType (icmpType m) = false := by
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
          rw [ht128]; decide
        have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val .discard [] q.sent6Frag q.paths (cacheSlots := q.pmtu6Slots) := by
          refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
            fun ⟨er, her⟩ => absurd her (hno_err er)⟩
          unfold Icmp6AllowedAction Icmp6MessageAction
          simp only [show icmp6NdNoFragmentType (icmpType (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val))) = false from hnd128,
            Bool.false_eq_true, and_false, ↓reduceIte]
          exact ⟨hmean, Or.inr ⟨trivial, Or.inl (by rw [← hdst_mc_iff]; exact hmd)⟩⟩
        have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
            (.icmp6 now.val (wire p.val) (link != .Unicast) .none .discard []) q :=
          StepIcmp6Facts.step (position := at_.val) (paths := q.paths) (sent6Frag' := q.sent6Frag)
            { upward := rfl, accepted := hacc, answer := hans, state_eq := by cases q; simp }
        exact ⟨
          { a := .Done
            h' := s.host
            out := .none
            act := .discard
            owe := []
            q' := q
            icmp_ok := by rw [hdisp]; exact v6_step_bind hmc_ok (by rw [hmc_v, v6_if_t hmd])
            step := hstep
            arrival_out := rfl
            inv := hinv
            core := hostSameCore_refl s.host
            limit := rfl }⟩
      · have hmd_f : multicast6 (natBytes 16 h.destination.val) = false := Bool.eq_false_iff.mpr hmd
        obtain ⟨h', hecho⟩ :=
          v6_echo_spec mem c e4 e6 g4 g6 s q now hinv h at_ req p h40 h40_at hle hend_le hend32
            hlim hsrc hdst haddr hmd_f hno_err hmean (hasFragmentHeader6 (wire p.val))
        have hecho_ok := hecho.echo_ok
        have hcore' := hecho.core
        have hlim' := hecho.limit
        have hres := hecho.outcome
        rcases hres with ⟨act, owe, hanswered⟩ | ⟨_, hfull⟩
        · have hans := hanswered.answer; have hshape := hanswered.owe_shape
          have hinv' := hanswered.inv
          have hicmp_ok : v6.icmp mem s.host now false p = ok (.Done, h') := by
            rw [hdisp]; exact v6_step_bind hmc_ok (by rw [hmc_v, v6_if_f hmd]; exact v6_step_bind hecho_ok rfl)
          have hnot_up : (match act with | .toUpperLayer _ _ => RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire p.val) .none | _ => True) := by
            rcases hshape with ⟨_, hnu⟩ | ⟨_, _, rfl⟩
            · cases act with | toUpperLayer pr msg => exact absurd rfl (hnu pr msg) | _ => trivial
            · trivial
          have hstep : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
              (.icmp6 now.val (wire p.val) (link != .Unicast) .none act owe)
              { q with owed := q.owed ++ owe } :=
            ⟨by cases act with | toUpperLayer _ _ => exact hnot_up | _ => rfl,
              at_.val, q.paths, q.sent6Frag, hacc, hans, rfl⟩
          exact ⟨
            { a := .Done
              h' := h'
              out := .none
              act := act
              owe := owe
              q' := { q with owed := q.owed ++ owe }
              icmp_ok := hicmp_ok
              step := hstep
              arrival_out := rfl
              inv := hinv'
              core := hostSameCore_pmtu hcore'
              limit := hlim' }⟩
        · omega
    | _ =>
      dsimp only at hmean
      exact absurd hmean (icmp6Meaning_ne_none_of_no_error src6 dst6 m hno_err)

end IpLayerV6
