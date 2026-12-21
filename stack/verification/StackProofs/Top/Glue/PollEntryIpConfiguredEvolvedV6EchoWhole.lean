import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Echo
import IpLayer.Lemmas.V6.Icmp.V6EchoWhole

/-! Evolved `v6.echo_whole` directly on `IpEvolvedInv` with arbitrary live static
routes `r4`/`r6`, producing an exact `Answer6` witness against
`hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev IpHostV6W (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

section V6EchoWholeEvolved

variable {R MB : Usize}

/-- Answered ICMPv6 message taken whole on `IpEvolvedInv`, carrying the exact
static-selected IPv6 gateway `sg6` and `Answer6` against `hostConfigWithStatic`. -/
structure V6EchoWholeEvolvedAnswered
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64) (at_ : Usize) (d : Slice U8)
    (h' : IpHostV6W R MB) (paths' : HostPaths) (act : Icmp6Action)
    (owe : List StackBoundary.Frame) (sg6 : Option U128)
    (wide : HostConfig := hostOf c e4 e6 g4 g6)
    (times : IpTimes := .steady c) : Prop where
  route_ok : ∀ gw, sg6 = some gw → ∃ dst6,
    LongestPrefixRoute6 (r6.map toSpecRoute6) dst6 s.host.now.val (some gw.bv)
  answer : Answer6 (q.cfg6 (hostConfigWithStatic wide none sg6)) ipChoices now.val
    q.paths q.sent6 q.sent6Frag (wire d.val) at_.val act owe q.sent6Frag paths' true q.pmtu6Slots
  upward : match act with
    | .toUpperLayer _ _ => RecvIcmp6 wide (wire d.val) .none true
    | _ => True
  inv : IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe, paths := paths' }

/-- Full postcondition of `v6.echo_whole` on `IpEvolvedInv`. -/
structure V6EchoWholeEvolvedPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (d : Slice U8)
    (h' : IpHostV6W R MB) (paths' : HostPaths)
    (wide : HostConfig := hostOf c e4 e6 g4 g6)
    (times : IpTimes := .steady c) : Prop where
  echo_whole_ok : v6.echo_whole (StackEffect.Tx.ipMem R MB) s.host h at_ d = ok h'
  core : HostSameCore s.host { h' with pmtu6 := s.host.pmtu6, has_pmtu6 := s.host.has_pmtu6 }
  routes4 : h'.routes4 = s.host.routes4
  routes6 : h'.routes6 = s.host.routes6
  last6_until : h'.last6_until = s.host.last6_until
  limit : h'.limit = s.host.limit
  outcome : ((∃ act owe sg6, V6EchoWholeEvolvedAnswered (times := times) c e4 e6 r4 r6 g4 g6 s q now at_ d h' paths' act owe sg6 wide) ∨
       (s.host.icmp.len.val = s.host.icmp.count.val ∧ paths' = q.paths ∧
          IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := h' } q))

/-- Native `v6.echo_whole` directly on `IpEvolvedInv` with arbitrary live static
routes `r4`/`r6`. -/
theorem v6_echo_whole_taking {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64)
    {taken : TakenAddress} (router : taken.v6.isSome = true → e6 ≠ [])
    (hinv : IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (aged : q.aged = s.host.now.val)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (d : Slice U8)
    (h40 : 40 ≤ d.length) (h40_at : 40 ≤ at_.val)
    (hle : at_.val ≤ h.end.val) (hend_le : h.end.val ≤ d.length) (hend32 : h.end.val ≤ U32.max)
    (hlim : h.end.val = limit6 (wire d.val))
    (hsrc : h.source.val = v6Src (wire d.val)) (hdst : h.destination.val = v6Dst (wire d.val))
    (haddr : Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire d.val))
    (hrec_or_ptb : RecvIcmp6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire d.val) .none true ∨
      ∃ mtu q0, icmp6Meaning (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)) =
        some (.packetTooBig mtu q0) ∧ mtu.toNat < ipv6MinMtu) :
    ∃ h' paths', V6EchoWholeEvolvedPost (times := times) c e4 e6 r4 r6 g4 g6 s q now h at_ d h' paths'
      (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) := by
  let mem := StackEffect.Tx.ipMem R MB
  let m := slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)
  let dst6 := addr6 (destination6 (wire d.val))
  have hdst_bv : h.destination.bv = dst6 := by
    rw [show dst6 = addr6 (destination6 (wire d.val)) from rfl,
      destination6_eq (wire d.val) (by simpa [wire_length] using h40), ← hdst, addr6_natBytes]
  have hnd_lt128 : ∀ k, k < 128 → icmp6NdNoFragmentType k = false := by
    intro k hk; unfold icmp6NdNoFragmentType; simp; omega
  obtain ⟨om, hom_ok, hom_spec⟩ := v6_message_of_spec h at_ d h40 hle hend_le hsrc hdst hlim
  have hdisp : v6.echo_whole mem s.host h at_ d =
      match om with
      | some (.V6EchoRequest _ req) =>
        do let b ← v6.multicast h.destination
           if b then ok s.host else v6.echo mem s.host h at_ req d
      | _ => ok s.host := by
    conv_lhs => unfold v6.echo_whole; rw [hom_ok, bind_ok]
    cases om with | none => rfl | some m0 => cases m0 <;> rfl
  have hnoop : ∀ (act : Icmp6Action),
      Answer6 (q.cfg6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken)) ipChoices now.val q.paths q.sent6 q.sent6Frag
        (wire d.val) at_.val act [] q.sent6Frag q.paths true q.pmtu6Slots →
      (match act with | .toUpperLayer _ _ => RecvIcmp6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire d.val) .none true | _ => True) →
      v6.echo_whole mem s.host h at_ d = ok s.host →
      ∃ h' paths', V6EchoWholeEvolvedPost (times := times) c e4 e6 r4 r6 g4 g6 s q now h at_ d h' paths'
        (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) := by
    intro act hans hup hok
    exact ⟨s.host, q.paths,
      { echo_whole_ok := hok, core := hostSameCore_refl s.host
        routes4 := rfl, routes6 := rfl, last6_until := rfl, limit := rfl
        outcome := Or.inl ⟨act, [], none,
          { route_ok := (fun _ h => by cases h), answer := hans, upward := by cases act <;> exact hup
            inv := by cases q; simpa using hinv }⟩ }⟩
  cases om with
  | none =>
    obtain ⟨err, herr⟩ := hom_spec
    exact hnoop .discard ⟨fun hno => absurd herr (hno err), fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩ trivial hdisp
  | some msg =>
    obtain ⟨hno_err, _, hmean⟩ := hom_spec
    have hnd_of_err : ∀ (x : Icmp6Message), icmp6Meaning m = some x → errorQuote6 x = some (m.drop 8) →
        icmp6NdNoFragmentType (icmpType m) = false := by
      intro x hx hxq; apply hnd_lt128; unfold icmp6Meaning at hx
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
    have herr_close : ∀ (x : Icmp6Message), icmp6Meaning m = some x →
        (∀ m0 q0, x = .packetTooBig m0 q0 → ipv6MinMtu ≤ m0.toNat) →
        (∀ act, (match deliveredQuotedProtocol6 (m.drop 8) with
            | some pr => act = .toUpperLayer pr x
            | none => act = .discard) →
          Icmp6AllowedAction (protocolConfig6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken)) ipChoices.recognizes6 false
            (nodeAddresses (hostConfigTaking (hostOf c e4 e6 g4 g6) taken)) (addr6 (source6 (wire d.val))) dst6 m x act false true) →
        v6.echo_whole mem s.host h at_ d = ok s.host →
        ∃ h' paths', V6EchoWholeEvolvedPost (times := times) c e4 e6 r4 r6 g4 g6 s q now h at_ d h' paths'
        (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) := by
      intro x hx hptb_ge hact hok
      have hrec : RecvIcmp6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire d.val) .none true := by
        rcases hrec_or_ptb with hrec | ⟨m0, q0, hm0, hlt0⟩
        · exact hrec
        · rw [hx, Option.some.injEq] at hm0; exact absurd hlt0 (Nat.not_lt.mpr (hptb_ge m0 q0 hm0))
      cases selected : deliveredQuotedProtocol6 (m.drop 8) with
      | none =>
        refine hnoop .discard
          ⟨fun _ => ⟨x, false, hx, (fun h => by cases h), hact .discard (by rw [selected]), rfl, rfl,
            by simp [ipChoices, RfcFormIpReading.ipHostChoices]⟩, fun ⟨e, he⟩ => absurd he (hno_err e)⟩
          trivial hok
      | some pr =>
        refine hnoop (.toUpperLayer pr x)
          ⟨fun _ => ⟨x, false, hx, (fun h => by cases h), hact (.toUpperLayer pr x) (by rw [selected]),
            by cases x <;> exact ⟨rfl, rfl, by simp [ipChoices, RfcFormIpReading.ipHostChoices]⟩⟩,
            fun ⟨e, he⟩ => absurd he (hno_err e)⟩
          hrec hok
    cases msg with
    | V6EchoRequest _ req =>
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
        refine hnoop .discard
          ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
            fun ⟨er, her⟩ => absurd her (hno_err er)⟩
          trivial (by rw [hdisp]; exact v6_step_bind hmc_ok (by rw [hmc_v, v6_if_t hmd]))
        unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [show icmp6NdNoFragmentType (icmpType (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val))) = false from hnd128,
          Bool.false_eq_true, and_false, ↓reduceIte]
        exact ⟨hmean, Or.inr ⟨trivial, Or.inl (by rw [← hdst_mc_iff]; exact hmd)⟩⟩
      · have hmd_f : multicast6 (natBytes 16 h.destination.val) = false := Bool.eq_false_iff.mpr hmd
        obtain ⟨h', hecho⟩ :=
          v6_echo_taking s q now router hinv aged h at_ req d h40 h40_at hle hend_le hend32
            hlim hsrc hdst haddr hmd_f hno_err hmean true
        have hew_ok : v6.echo_whole mem s.host h at_ d = ok h' := by
          rw [hdisp]; exact v6_step_bind hmc_ok (by rw [hmc_v, v6_if_f hmd]; exact hecho.echo_ok)
        rcases hecho.outcome with ⟨act, owe, sg6, hans⟩ | ⟨hinv', hfull⟩
        · rcases hans.owe_shape with ⟨_, hnu⟩ | ⟨_, _, rfl⟩
          · refine ⟨h', q.paths,
              { echo_whole_ok := hew_ok, core := hostSameCore_pmtu hecho.core
                routes4 := hecho.routes4, routes6 := hecho.routes6, last6_until := hecho.last6_until
                limit := hecho.limit
                outcome := Or.inl ⟨act, owe, sg6,
                  { route_ok := hans.route_ok, answer := hans.answer, upward := ?_, inv := hans.inv }⟩ }⟩
            cases act with
            | toUpperLayer pr0 x0 => exact absurd rfl (hnu pr0 x0)
            | _ => trivial
          · exact ⟨h', q.paths,
              { echo_whole_ok := hew_ok, core := hostSameCore_pmtu hecho.core
                routes4 := hecho.routes4, routes6 := hecho.routes6, last6_until := hecho.last6_until
                limit := hecho.limit
                outcome := Or.inl ⟨_, owe, sg6,
                  { route_ok := hans.route_ok, answer := hans.answer, upward := trivial, inv := hans.inv }⟩ }⟩
        · exact ⟨h', q.paths,
            { echo_whole_ok := hew_ok, core := hostSameCore_pmtu hecho.core
              routes4 := hecho.routes4, routes6 := hecho.routes6, last6_until := hecho.last6_until
              limit := hecho.limit, outcome := Or.inr ⟨hfull, rfl, hinv'⟩ }⟩
    | V6DestinationUnreachable _ | V6TimeExceeded _ | V6ParameterProblem _ _ =>
      dsimp only at hmean hdisp
      exact herr_close _ hmean (fun _ _ hc => by cases hc)
        (fun act ha => by
          unfold Icmp6AllowedAction Icmp6MessageAction
          simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩) hdisp
    | V6PacketTooBig mtu =>
      dsimp only at hmean hdisp
      by_cases hlt1280 : mtu.val < 1280
      · have hlt_bv : (BitVec.ofNat 32 mtu.val).toNat < ipv6MinMtu := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]; exact hlt1280
        exact hnoop .discard
          ⟨fun _ => ⟨_, true, hmean, fun _ => ⟨_, _, rfl, Or.inl hlt_bv⟩, by unfold Icmp6AllowedAction; simp [hmean], rfl, rfl, rfl⟩,
            fun ⟨e, he⟩ => absurd he (hno_err e)⟩ trivial hdisp
      · have hge_bv : ipv6MinMtu ≤ (BitVec.ofNat 32 mtu.val).toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]; unfold ipv6MinMtu; omega
        exact herr_close _ hmean
          (fun _ _ hc => by injection hc with hm _; rw [← hm]; exact hge_bv)
          (fun act ha => by
            have hnot_lt : ¬ ((BitVec.ofNat 32 mtu.val).toNat < ipv6MinMtu ∨ false = true) := by
              simp only [Bool.false_eq_true, or_false]; exact Nat.not_lt.mpr hge_bv
            unfold Icmp6AllowedAction Icmp6MessageAction; dsimp only; rw [v6_if_f hnot_lt]
            simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩) hdisp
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
      refine hnoop (.toIcmpUser (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (m.drop 8)))
        ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
          fun ⟨er, her⟩ => absurd her (hno_err er)⟩ trivial hdisp
      unfold Icmp6AllowedAction Icmp6MessageAction
      simp only [show icmp6NdNoFragmentType (icmpType (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val))) = false from hnd129,
        Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, rfl⟩
    | V6Unknown k code =>
      dsimp only at hmean hdisp
      by_cases hkv : k.val < 128
      · rw [v6_if_t hkv] at hmean
        have hdrop8 : (m.drop 4).drop 4 = m.drop 8 := by rw [List.drop_drop]
        exact herr_close _ hmean (fun _ _ hc => by cases hc)
          (fun act ha => by
            unfold Icmp6AllowedAction Icmp6MessageAction
            simp only [hnd_of_err _ hmean (by simp only [errorQuote6, Option.some.injEq]; exact hdrop8),
              Bool.false_eq_true, and_false, ↓reduceIte]
            refine ⟨hmean, ?_⟩
            simp only [ipChoices, RfcFormIpReading.ipHostChoices, Bool.false_eq_true, ↓reduceIte]
            rw [show (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)).drop 4 = m.drop 4 from rfl, hdrop8]
            exact ha) hdisp
      · rw [v6_if_f hkv] at hmean
        refine hnoop .discard
          ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
            fun ⟨er, her⟩ => absurd her (hno_err er)⟩ trivial hdisp
        unfold Icmp6AllowedAction Icmp6MessageAction
        by_cases hnd : icmp6NdNoFragmentType (icmpType m) = true <;>
          simp [hmean, ipChoices, RfcFormIpReading.ipHostChoices]
    | _ =>
      dsimp only at hmean
      exact absurd hmean (icmp6Meaning_ne_none_of_no_error _ _ m hno_err)

/-- The same with nothing taken in. -/
theorem v6_echo_whole_evolved {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64)
    (hinv : IpEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (aged : q.aged = s.host.now.val)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (d : Slice U8)
    (h40 : 40 ≤ d.length) (h40_at : 40 ≤ at_.val)
    (hle : at_.val ≤ h.end.val) (hend_le : h.end.val ≤ d.length) (hend32 : h.end.val ≤ U32.max)
    (hlim : h.end.val = limit6 (wire d.val))
    (hsrc : h.source.val = v6Src (wire d.val)) (hdst : h.destination.val = v6Dst (wire d.val))
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire d.val))
    (hrec_or_ptb : RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire d.val) .none true ∨
      ∃ mtu q0, icmp6Meaning (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)) =
        some (.packetTooBig mtu q0) ∧ mtu.toNat < ipv6MinMtu) :
    ∃ h' paths', V6EchoWholeEvolvedPost (times := times) c e4 e6 r4 r6 g4 g6 s q now h at_ d h' paths' := by
  have law := @v6_echo_whole_taking R MB times c e4 e6 r4 r6 g4 g6 s q now {} (fun none => by cases none)
  simp only [hostConfigTaking_none] at law
  exact law hinv aged h at_ d h40 h40_at hle hend_le hend32 hlim hsrc hdst haddr hrec_or_ptb

end V6EchoWholeEvolved

#print axioms v6_echo_whole_taking
#print axioms v6_echo_whole_evolved

end StackGlue.Poll
