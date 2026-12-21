import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Owes

/-! Native settle/age prefix (`NativeSettlePre`) and low-MTU (`c.mtu.val < 1280`)
ICMPv6 handling (`v6_icmp_native_of_lt_1280`, where multicast Echo Requests are silent). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section NativeArrivalLowMtuV6Deliver

variable {R MB : Usize}

/-! ## Section 1: Native settle/age prefix -/

/-- Native settle/age prefix emitted before a low-MTU `v6.deliver` or
`v6.parameter` step: 0 or more `.outTooBig t` drops plus an optional silent
`.age t` step. -/
structure NativeSettlePre
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (t : Nat) (s s1 : StackDriven.IpState R MB) (q q0 : Whole.State) (pre : List Whole.Ev) : Prop where
  runs : Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) pre q0
  no_reconfig : ∀ ev ∈ pre, ¬ ev.Reconfig
  below_nil : pre.flatMap (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below = []
  above_nil : pre.flatMap (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above = []
  up_nil : pre.flatMap (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up = []
  down_nil : pre.flatMap (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down = []
  at_t : ∀ ev ∈ pre, ∀ tx, (Whole.whole (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = some tx → tx = t
  inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s1 q0
  reasm_eq : q0.reasm = q.reasm
  clock_move : (pre = [] ∧ s1.host.now = s.host.now) ∨ (pre ≠ [] ∧ s1.host.now.val = t)

theorem nativeSettlePre_nil
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {t : Nat} {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) :
    NativeSettlePre c e4 e6 r4 r6 g4 g6 t s s q q [] :=
  { runs := .nil rfl, no_reconfig := fun _ h => by cases h
    below_nil := rfl, above_nil := rfl, up_nil := rfl, down_nil := rfl
    at_t := (fun _ h => by cases h), inv := hinv, reasm_eq := rfl, clock_move := Or.inl ⟨rfl, rfl⟩ }

theorem nativeSettlePre_aged
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {t : Nat} {s s1 : StackDriven.IpState R MB} {q q1 qa : Whole.State}
    {ds : List StackBoundary.Frame} {k4 : Nat → Bool} {k6 : PathEntry → Bool}
    (hdrop : Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
      (ds.map (Whole.Ev.outTooBig t)) q1)
    (hq1 : q1 = { q with owed := q1.owed })
    (hage : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q1 (.age t k4 k6) qa)
    (hqa : qa = { q1 with pmtu4 := qa.pmtu4, paths := { q1.paths with paths := qa.paths.paths }, aged := t })
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s1 qa)
    (hnow : s1.host.now.val = t) :
    NativeSettlePre c e4 e6 r4 r6 g4 g6 t s s1 q qa (ds.map (Whole.Ev.outTooBig t) ++ [.age t k4 k6]) :=
  { runs := .snoc hdrop hage
    no_reconfig := fun ev hev => by
      rcases List.mem_append.mp hev with h1 | h2
      · obtain ⟨f, _, rfl⟩ := List.mem_map.mp h1; intro hr; cases hr
      · rw [List.mem_singleton.mp h2]; intro hr; cases hr
    below_nil := by simp [List.flatMap_append, Whole.whole, Machines.Rfc.ofSteps]
    above_nil := by simp [List.flatMap_append, Whole.whole, Machines.Rfc.ofSteps]
    up_nil := by simp [List.flatMap_append, Whole.whole, Machines.Rfc.ofSteps]
    down_nil := by simp [List.flatMap_append, Whole.whole, Machines.Rfc.ofSteps]
    at_t := fun ev hev tx htx => by
      rcases List.mem_append.mp hev with h1 | h2
      · obtain ⟨f, _, rfl⟩ := List.mem_map.mp h1
        change some t = some tx at htx; injection htx with h; exact h.symm
      · rw [List.mem_singleton.mp h2] at htx
        change some t = some tx at htx; injection htx with h; exact h.symm
    inv := hinv
    reasm_eq := by rw [hqa, hq1]
    clock_move := Or.inr ⟨by simp, hnow⟩ }

/-! ## Section 2: Low-MTU `v6.icmp` (multicast Echo Request always silent) -/

private theorem v6_icmp_dispatch_low
    (mem : memory.Memory (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
      (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
      (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
      (Array PathMtu4 61#usize) (Array Pmtu6 61#usize))
    (host : IpHostLowV6 R MB) (now : U64) (fragments : Bool) (p : Slice U8)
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
    | V6DestinationUnreachable _ | V6TimeExceeded _ | V6ParameterProblem _ _ | V6PacketTooBig _ =>
      simp only [v6.error_kind, bind_ok, ↓reduceIte]; rfl
    | V6EchoRequest _ _ => rfl
    | V6EchoReply _ => simp only [v6.error_kind, bind_ok, Bool.false_eq_true, ↓reduceIte]
    | V6Unknown k _ =>
      unfold v6.error_kind; dsimp only
      by_cases hk : k < 128#u8 <;> simp only [hk, bind_ok, ↓reduceIte, Bool.false_eq_true]; rfl
    | _ => simp only [v6.error_kind, bind_ok, Bool.false_eq_true, ↓reduceIte]

/-- Output of low-MTU `v6.icmp` on `IpNativeEvolvedInv`: always leaves `s.host`
and `q` unchanged with zero owed frames. -/
structure V6IcmpNativeLowOut
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8) : Type where
  a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken
  out : Upward
  act : Icmp6Action
  icmp_ok : v6.icmp (ipMem R MB) s.host now false p = ok (a, s.host)
  step : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
    (.icmp6 now.val (wire p.val) (IpLayerV4.castOf link != .unicast) out act []) q
  arrival_out : (match (generalizing := false) a with
    | .Done => out = .none
    | .Up u => ReadUp6 u (.upward out)
    | .Held | .Refused _ => False)

/-- Low-MTU (`c.mtu.val < 1280`) `v6.icmp` specification directly on
`IpNativeEvolvedInv`: since every accepted destination is multicast, Echo
Requests are always silently discarded and `s.host` is never modified. -/
theorem v6_icmp_native_of_lt_1280 {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize)
    (hinv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (hlt : c.mtu.val < 1280)
    (hdec : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h))
    (htail : h.tail = .Upper 58#u8 at_)
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (hacc : Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) 58 at_.val)
    (h40 : 40 ≤ p.length) (hv6 : v6Version (wire p.val) = 6)
    (h40_at : 40 ≤ at_.val)
    (hle : at_.val ≤ h.end.val) (hend_le : h.end.val ≤ p.length) (hend32 : h.end.val ≤ U32.max)
    (hlim : h.end.val = limit6 (wire p.val))
    (hsrc : h.source.val = v6Src (wire p.val)) (hdst : h.destination.val = v6Dst (wire p.val)) :
    Nonempty (V6IcmpNativeLowOut c e4 e6 g4 g6 s q now link p) := by
  let mem := ipMem R MB
  let m := slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)
  let src6 := addr6 (source6 (wire p.val))
  let dst6 := addr6 (destination6 (wire p.val))
  have h40w : 40 ≤ (wire p.val).length := by simpa [wire_length] using h40
  have hsrc_bv : h.source.bv = src6 := by
    rw [show src6 = addr6 (source6 (wire p.val)) from rfl, source6_eq (wire p.val) h40w, ← hsrc, addr6_natBytes]
  have hdst_bv : h.destination.bv = dst6 := by
    rw [show dst6 = addr6 (destination6 (wire p.val)) from rfl, destination6_eq (wire p.val) h40w, ← hdst, addr6_natBytes]
  have hacc_uniq : ∀ pos', Accepted6 (hostOf c e4 e6 g4 g6) (wire p.val) 58 pos' → pos' = at_.val := by
    intro pos' hp'; have h1 := hacc.2.2; have h2 := hp'.2.2; rw [h1] at h2; injection h2 with _ hp; exact hp.symm
  have hnd_lt128 : ∀ k, k < 128 → icmp6NdNoFragmentType k = false := by
    intro k hk; unfold icmp6NdNoFragmentType; simp; omega
  obtain ⟨om, hom_ok, hom_spec⟩ := v6_message_of_spec h at_ p h40 hle hend_le hsrc hdst hlim
  have hdisp := v6_icmp_dispatch_low mem s.host now false p h at_ om hdec htail hom_ok
  cases om with
  | none =>
    obtain ⟨err, herr⟩ := hom_spec
    have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag
        (wire p.val) at_.val .discard [] q.sent6Frag q.paths (cacheSlots := q.pmtu6Slots) :=
      ⟨fun hno => absurd herr (hno err), fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    exact ⟨{
      a := .Done, out := .none, act := .discard, icmp_ok := hdisp
      step := StepIcmp6Facts.step (position := at_.val) (paths := q.paths) (sent6Frag' := q.sent6Frag)
        { upward := rfl, accepted := hacc, answer := hans, state_eq := by cases q; simp }
      arrival_out := rfl }⟩
  | some msg =>
    obtain ⟨hno_err, hck, hmean⟩ := hom_spec
    have hquoted_branch : ∀ (x : Icmp6Message),
        icmp6Meaning m = some x → errorQuote6 x = some (m.drop 8) →
        (∀ act, (match deliveredQuotedProtocol6 (m.drop 8) with
            | some pr => act = .toUpperLayer pr x
            | none => act = .discard) →
          Icmp6AllowedAction (protocolConfig6 (hostOf c e4 e6 g4 g6)) ipChoices.recognizes6 false
            (nodeAddresses (hostOf c e4 e6 g4 g6)) src6 dst6 m x act false (hasFragmentHeader6 (wire p.val))) →
        v6.icmp mem s.host now false p =
          (do let o1 ← v6.quoted h at_ false p
              match o1 with | none => ok (.Done, s.host) | some e => ok (.Up e, s.host)) →
        Nonempty (V6IcmpNativeLowOut c e4 e6 g4 g6 s q now link p) := by
      intro x hx hxq hact hbody_eq
      have hmsg_eq : icmp6Message m = x := icmp6Message_eq_of_meaning m x hx
      obtain ⟨ou, hou_ok, hou_spec⟩ := v6_quoted_spec h at_ false p h40 hv6 h40_at hle hend_le hend32 hlim hsrc hdst
      rw [hou_ok, bind_ok] at hbody_eq
      cases ou with
      | none =>
        cases selected : deliveredQuotedProtocol6 (m.drop 8) with
        | none =>
          have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag
              (wire p.val) at_.val .discard [] q.sent6Frag q.paths (cacheSlots := q.pmtu6Slots) := by
            refine ⟨fun _ => ⟨x, false, hx, (fun h => by cases h), hact .discard (by rw [selected]), rfl, rfl, ?_⟩,
              fun ⟨e, he⟩ => absurd he (hno_err e)⟩
            simp [ipChoices, RfcFormIpReading.ipHostChoices]
          exact ⟨{
            a := .Done, out := .none, act := .discard, icmp_ok := hbody_eq
            step := StepIcmp6Facts.step (position := at_.val) (paths := q.paths) (sent6Frag' := q.sent6Frag)
              { upward := rfl, accepted := hacc, answer := hans, state_eq := by cases q; simp }
            arrival_out := rfl }⟩
        | some pr =>
          have raw := invokingProtocol_of_delivered6 selected
          have unsupported : pr = 58 ∨ pr = 50 ∨ pr = 51 := by
            rcases hou_spec with ⟨_, none⟩ | ⟨_, _, hrefused⟩
            · rw [selected] at none; cases none
            · rcases hrefused.excluded with unsupported | short
              · exact (Option.some.inj (hrefused.invoking.symm.trans raw)) ▸ unsupported
              · have undelivered := deliveredQuotedProtocol6_of_upper hrefused.len_ge_40 hrefused.version_6 hrefused.chain_upper
                simp only [short, Bool.false_eq_true, ↓reduceIte] at undelivered; rw [selected] at undelivered; cases undelivered
          have hrec_none : RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire p.val) .none := by
            rintro ⟨position, quote, transport, upper, accepted, _, registered, hit, long, version, atUpper, eligible⟩
            have exactPos := hacc_uniq position accepted; subst position
            rw [hmsg_eq, hxq, Option.some.injEq] at hit; subst quote
            have read := deliveredQuotedProtocol6_of_upper long version atUpper
            rw [selected, ite_eq_left eligible] at read
            have equal : pr = transport := Option.some.inj read; subst transport
            rcases unsupported with rfl | rfl | rfl <;> simp [hostOf, RfcFormIpReading.ipHostOf] at registered
          have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag
              (wire p.val) at_.val (.toUpperLayer pr x) [] q.sent6Frag q.paths (cacheSlots := q.pmtu6Slots) := by
            refine ⟨fun _ => ⟨x, false, hx, (fun h => by cases h), hact (.toUpperLayer pr x) (by rw [selected]), ?_⟩,
              fun ⟨e, he⟩ => absurd he (hno_err e)⟩
            cases x <;> exact ⟨rfl, rfl, by simp [ipChoices, RfcFormIpReading.ipHostChoices]⟩
          exact ⟨{
            a := .Done, out := .none, act := .toUpperLayer pr x, icmp_ok := hbody_eq
            step := StepIcmp6Facts.step (position := at_.val) (paths := q.paths) (sent6Frag' := q.sent6Frag)
              { upward := hrec_none, accepted := hacc, answer := hans, state_eq := by cases q; simp }
            arrival_out := rfl }⟩
      | some u =>
        obtain ⟨pr, up, hqup⟩ := hou_spec
        have hq40 := hqup.len_ge_40; have hqv6 := hqup.version_6; have hcu0 := hqup.chain_upper
        have hne58 := hqup.not_icmp; have hne50 := hqup.not_esp; have hne51 := hqup.not_ah
        have qualified := hqup.eligible; have hread := hqup.read
        have selected : deliveredQuotedProtocol6 (m.drop 8) = some pr := by
          rw [deliveredQuotedProtocol6_of_upper hq40 hqv6 hcu0, ite_eq_left qualified]
        have hup6 : (hostOf c e4 e6 g4 g6).upper6 pr = true := by
          simp [hostOf, RfcFormIpReading.ipHostOf, hne58, hne50, hne51]
        have hvalid_icmp : ∀ spec, ValidIcmp (control6 (wire p.val) at_.val spec) := by
          intro spec
          have hm8 : 8 ≤ m.length := by have hq40' : 40 ≤ (m.drop 8).length := hq40; rw [List.length_drop] at hq40'; omega
          have hkind_lt : byteAt m 0 < 128 := by
            unfold icmp6Meaning at hx
            by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
            · rw [ite_eq_left htr] at hx; cases hx
            rw [ite_eq_right htr] at hx
            by_cases ht1 : icmpType m = 1; · unfold icmpType at ht1; omega
            by_cases ht2 : icmpType m = 2; · unfold icmpType at ht2; omega
            by_cases ht3 : icmpType m = 3; · unfold icmpType at ht3; omega
            by_cases ht4 : icmpType m = 4; · unfold icmpType at ht4; omega
            by_cases ht128 : icmpType m = 128
            · rw [ite_eq_right ht1, ite_eq_right ht2, ite_eq_right ht3, ite_eq_right ht4, ite_eq_left ht128] at hx
              simp only [Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
            by_cases ht129 : icmpType m = 129
            · rw [ite_eq_right ht1, ite_eq_right ht2, ite_eq_right ht3, ite_eq_right ht4, ite_eq_right ht128, ite_eq_left ht129] at hx
              simp only [Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
            rw [ite_eq_right ht1, ite_eq_right ht2, ite_eq_right ht3, ite_eq_right ht4, ite_eq_right ht128, ite_eq_right ht129] at hx
            by_cases hlt' : icmpType m < 128
            · exact hlt'
            · rw [ite_eq_right hlt', Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
          refine ⟨?_, hm8, ?_⟩
          · have hck_eq : (control6 (wire p.val) at_.val spec).checksumBytes =
                pseudoHeader6 src6 dst6 m.length nhIcmpv6 ++ m := by
              unfold Control.checksumBytes control6 pseudoHeader6
              have hs_nat : natBytes 16 src6.toNat = source6 (wire p.val) := by
                rw [← hsrc_bv, UScalar.bv_toNat, hsrc, source6_eq (wire p.val) h40w]
              have hd_nat : natBytes 16 dst6.toNat = destination6 (wire p.val) := by
                rw [← hdst_bv, UScalar.bv_toNat, hdst, destination6_eq (wire p.val) h40w]
              rw [hs_nat, hd_nat]; simp only [m, nhIcmpv6, List.append_assoc]; rfl
            unfold ValidChecksum; rw [hck_eq]; exact hck
          · simp only [control6, ↓reduceIte]; exact ⟨fun _ => hnd_lt128 _ hkind_lt, Or.inl hkind_lt⟩
        have hrec : RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire p.val)
            (.error pr (error6 (wire p.val) at_.val (some (destination6 (wire p.val))) (m.drop 8) pr up)) :=
          ⟨at_.val, hacc, hvalid_icmp, hup6, m.drop 8, up, by rw [hmsg_eq]; exact hxq, hq40, hqv6, hcu0,
            qualified, some (destination6 (wire p.val)), rfl, rfl⟩
        have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val (.toUpperLayer pr x) [] q.sent6Frag q.paths (cacheSlots := q.pmtu6Slots) := by
          refine ⟨fun _ => ⟨x, false, hx, (fun h => by cases h), hact (.toUpperLayer pr x) (by rw [selected]), ?_⟩,
            fun ⟨e, he⟩ => absurd he (hno_err e)⟩
          cases x <;> exact ⟨rfl, rfl, by simp [ipChoices, RfcFormIpReading.ipHostChoices]⟩
        exact ⟨{
          a := .Up u, out := _, act := _, icmp_ok := hbody_eq
          step := StepIcmp6Facts.step (position := at_.val) (paths := q.paths) (sent6Frag' := q.sent6Frag)
            { upward := hrec, accepted := hacc, answer := hans, state_eq := by cases q; simp }
          arrival_out := hread }⟩
    have hnd_of_err : ∀ (x : Icmp6Message), icmp6Meaning m = some x → errorQuote6 x = some (m.drop 8) →
        icmp6NdNoFragmentType (icmpType m) = false := by
      intro x hx hxq; apply hnd_lt128
      unfold icmp6Meaning at hx
      by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
      · rw [ite_eq_left htr] at hx; cases hx
      rw [ite_eq_right htr] at hx
      by_cases ht1 : icmpType m = 1; · omega
      by_cases ht2 : icmpType m = 2; · omega
      by_cases ht3 : icmpType m = 3; · omega
      by_cases ht4 : icmpType m = 4; · omega
      by_cases ht128 : icmpType m = 128
      · rw [ite_eq_right ht1, ite_eq_right ht2, ite_eq_right ht3, ite_eq_right ht4, ite_eq_left ht128] at hx
        simp only [Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
      by_cases ht129 : icmpType m = 129
      · rw [ite_eq_right ht1, ite_eq_right ht2, ite_eq_right ht3, ite_eq_right ht4, ite_eq_right ht128, ite_eq_left ht129] at hx
        simp only [Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
      rw [ite_eq_right ht1, ite_eq_right ht2, ite_eq_right ht3, ite_eq_right ht4, ite_eq_right ht128, ite_eq_right ht129] at hx
      by_cases hlt' : icmpType m < 128
      · exact hlt'
      · rw [ite_eq_right hlt', Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
    cases msg with
    | V6DestinationUnreachable _ | V6TimeExceeded _ | V6ParameterProblem _ _ =>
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
        have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val .discard [] q.sent6Frag q.paths (cacheSlots := q.pmtu6Slots) := by
          refine ⟨fun _ => ⟨_, true, hmean, fun _ => ⟨_, _, rfl, Or.inl hlt_bv⟩, ?_, rfl, rfl, rfl⟩,
            fun ⟨e, he⟩ => absurd he (hno_err e)⟩
          unfold Icmp6AllowedAction; simp [hmean]
        exact ⟨{
          a := .Done, out := .none, act := .discard
          icmp_ok := by rw [hdisp]; exact v6_low_bind (show lift (UScalar.cast .Usize mtu) = ok _ from rfl) (by rw [ite_eq_left hlt1280])
          step := StepIcmp6Facts.step (position := at_.val) (paths := q.paths) (sent6Frag' := q.sent6Frag)
            { upward := rfl, accepted := hacc, answer := hans, state_eq := by cases q; simp }
          arrival_out := rfl }⟩
      · have hge_v : 1280 ≤ mtu.val := by
          have h1 : v6.MTU_MIN.val ≤ (UScalar.cast .Usize mtu : Usize).val := by scalar_tac
          omega
        have hge_bv : 1280 ≤ (BitVec.ofNat 32 mtu.val).toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]; exact hge_v
        exact hquoted_branch _ hmean rfl (fun act ha => by
          have hnot_lt : ¬ ((BitVec.ofNat 32 mtu.val).toNat < ipv6MinMtu ∨ false = true) := by unfold ipv6MinMtu; simp; omega
          unfold Icmp6AllowedAction Icmp6MessageAction; dsimp only; rw [ite_eq_right hnot_lt]
          simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩)
          (by rw [hdisp]; exact v6_low_bind (show lift (UScalar.cast .Usize mtu) = ok _ from rfl) (by rw [ite_eq_right hlt1280]))
    | V6EchoReply e =>
      dsimp only at hmean hdisp
      have hnd129 : icmp6NdNoFragmentType (icmpType m) = false := by
        have ht129 : icmpType m = 129 := by
          have hm' := hmean; unfold icmp6Meaning at hm'
          by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4); · rw [ite_eq_left htr] at hm'; cases hm'
          rw [ite_eq_right htr] at hm'
          by_cases h1 : icmpType m = 1; · rw [ite_eq_left h1] at hm'; cases hm'
          rw [ite_eq_right h1] at hm'
          by_cases h2 : icmpType m = 2; · rw [ite_eq_left h2] at hm'; cases hm'
          rw [ite_eq_right h2] at hm'
          by_cases h3 : icmpType m = 3; · rw [ite_eq_left h3] at hm'; cases hm'
          rw [ite_eq_right h3] at hm'
          by_cases h4 : icmpType m = 4; · rw [ite_eq_left h4] at hm'; cases hm'
          rw [ite_eq_right h4] at hm'
          by_cases h128 : icmpType m = 128; · rw [ite_eq_left h128] at hm'; cases hm'
          rw [ite_eq_right h128] at hm'
          by_cases h129 : icmpType m = 129; · exact h129
          rw [ite_eq_right h129] at hm'
          by_cases hlt' : icmpType m < 128
          · rw [ite_eq_left hlt'] at hm'; cases hm'
          · rw [ite_eq_right hlt'] at hm'; cases hm'
        rw [ht129]; decide
      have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag
          (wire p.val) at_.val (.toIcmpUser (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (m.drop 8)))
          [] q.sent6Frag q.paths (cacheSlots := q.pmtu6Slots) := by
        refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
          fun ⟨er, her⟩ => absurd her (hno_err er)⟩
        unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [show icmp6NdNoFragmentType (icmpType (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val))) = false from hnd129,
          Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, rfl⟩
      exact ⟨{
        a := .Done, out := .none, act := _, icmp_ok := hdisp
        step := StepIcmp6Facts.step (position := at_.val) (paths := q.paths) (sent6Frag' := q.sent6Frag)
          { upward := rfl, accepted := hacc, answer := hans, state_eq := by cases q; simp }
        arrival_out := rfl }⟩
    | V6Unknown k _ =>
      dsimp only at hmean hdisp
      by_cases hk : k < 128#u8
      · have hkv : k.val < 128 := by scalar_tac
        rw [ite_eq_left hkv] at hmean
        have hdrop8 : (m.drop 4).drop 4 = m.drop 8 := by rw [List.drop_drop]
        exact hquoted_branch _ hmean (by simp only [errorQuote6, Option.some.injEq]; exact hdrop8) (fun act ha => by
          unfold Icmp6AllowedAction Icmp6MessageAction
          simp only [hnd_of_err _ hmean (by simp only [errorQuote6, Option.some.injEq]; exact hdrop8),
            Bool.false_eq_true, and_false, ↓reduceIte]
          refine ⟨hmean, ?_⟩
          simp only [ipChoices, RfcFormIpReading.ipHostChoices, Bool.false_eq_true, ↓reduceIte]
          rw [show (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)).drop 4 = m.drop 4 from rfl, hdrop8]
          exact ha) (by rw [hdisp, ite_eq_left hk])
      · have hkv : ¬ k.val < 128 := by scalar_tac
        rw [ite_eq_right hkv] at hmean
        have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val .discard [] q.sent6Frag q.paths (cacheSlots := q.pmtu6Slots) := by
          refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
            fun ⟨er, her⟩ => absurd her (hno_err er)⟩
          unfold Icmp6AllowedAction Icmp6MessageAction
          by_cases hnd : hasFragmentHeader6 (wire p.val) = true ∧ icmp6NdNoFragmentType (icmpType m) = true
          · simp [hmean, hnd, ipChoices, RfcFormIpReading.ipHostChoices]
          · simp [hmean, ipChoices, RfcFormIpReading.ipHostChoices]
        exact ⟨{
          a := .Done, out := .none, act := .discard, icmp_ok := by rw [hdisp, ite_eq_right hk]
          step := StepIcmp6Facts.step (position := at_.val) (paths := q.paths) (sent6Frag' := q.sent6Frag)
            { upward := rfl, accepted := hacc, answer := hans, state_eq := by cases q; simp }
          arrival_out := rfl }⟩
    | V6EchoRequest _ _ =>
      dsimp only at hmean hdisp
      obtain ⟨bmc, hmc_ok, hmc_v⟩ := ok_of_spec (multicast_spec h.destination)
      have hmd : multicast6 (natBytes 16 h.destination.val) = true := by
        have hmc := addressed6_multicast_of_lt_1280 hinv.cfgOk hlt h40w haddr
        rw [destination6_eq (wire p.val) h40w, ← hdst] at hmc; exact hmc
      have hdst_mc_iff : multicast6 (natBytes 16 h.destination.val) = v6IsMulticast dst6.toNat := by
        rw [← hdst_bv, show h.destination.bv.toNat = h.destination.val from rfl, multicast6_natBytes _ (u128_lt _)]; rfl
      have hnd128 : icmp6NdNoFragmentType (icmpType m) = false := by
        have ht128 : icmpType m = 128 := by
          have hm' := hmean; unfold icmp6Meaning at hm'
          by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4); · rw [ite_eq_left htr] at hm'; cases hm'
          rw [ite_eq_right htr] at hm'
          by_cases h1 : icmpType m = 1; · rw [ite_eq_left h1] at hm'; cases hm'
          rw [ite_eq_right h1] at hm'
          by_cases h2 : icmpType m = 2; · rw [ite_eq_left h2] at hm'; cases hm'
          rw [ite_eq_right h2] at hm'
          by_cases h3 : icmpType m = 3; · rw [ite_eq_left h3] at hm'; cases hm'
          rw [ite_eq_right h3] at hm'
          by_cases h4 : icmpType m = 4; · rw [ite_eq_left h4] at hm'; cases hm'
          rw [ite_eq_right h4] at hm'
          by_cases h128 : icmpType m = 128; · exact h128
          rw [ite_eq_right h128] at hm'
          by_cases h129 : icmpType m = 129; · rw [ite_eq_left h129] at hm'; cases hm'
          rw [ite_eq_right h129] at hm'
          by_cases hlt' : icmpType m < 128
          · rw [ite_eq_left hlt'] at hm'; cases hm'
          · rw [ite_eq_right hlt'] at hm'; cases hm'
        rw [ht128]; decide
      have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag
          (wire p.val) at_.val .discard [] q.sent6Frag q.paths (cacheSlots := q.pmtu6Slots) := by
        refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
          fun ⟨er, her⟩ => absurd her (hno_err er)⟩
        unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [show icmp6NdNoFragmentType (icmpType (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val))) = false from hnd128,
          Bool.false_eq_true, and_false, ↓reduceIte]
        exact ⟨hmean, Or.inr ⟨trivial, Or.inl (by rw [← hdst_mc_iff]; exact hmd)⟩⟩
      exact ⟨{
        a := .Done, out := .none, act := .discard
        icmp_ok := by rw [hdisp]; exact v6_low_bind hmc_ok (by rw [hmc_v, ite_eq_left hmd])
        step := StepIcmp6Facts.step (position := at_.val) (paths := q.paths) (sent6Frag' := q.sent6Frag)
          { upward := rfl, accepted := hacc, answer := hans, state_eq := by cases q; simp }
        arrival_out := rfl }⟩
    | _ =>
      dsimp only at hmean
      exact absurd hmean (icmp6Meaning_ne_none_of_no_error src6 dst6 m hno_err)


end NativeArrivalLowMtuV6Deliver

end StackGlue.Poll
