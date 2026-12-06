import IpLayer.Lemmas.V6.Icmp.V6MessageOf

/-! # Answering an ICMPv6 Echo Request taken whole (`v6.echo_whole`)

This file: `V6EchoWholeAnswered`, `V6EchoWholePost`, `v6_echo_whole_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- The answer `act` to an ICMPv6 Echo Request taken whole, the frames `owe` it leaves owed, and
the state it leaves, by name. -/
structure V6EchoWholeAnswered
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) (at_ : Usize) (d : Slice U8)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (paths' : HostPaths) (act : Icmp6Action)
    (owe : List StackBoundary.Frame) : Prop where
  answer : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire d.val) at_.val act owe q.sent6Frag paths' true q.pmtu6Slots
  upward : (match act with
           | .toUpperLayer _ _ => RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire d.val) .none true
           | _ => True)
  inv : IpInv mem c e4 e6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe, paths := paths' }

/-- What `v6.echo_whole` gives for an ICMPv6 message the host answers itself:
the host `h'`, the PMTU records `paths'`, and either the answer with the state
it leaves, or nothing sent because the queue is full. -/
structure V6EchoWholePost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (d : Slice U8)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (paths' : HostPaths) : Prop where
  echo_whole_ok : v6.echo_whole mem s.host now h at_ d = ok h'
  core : HostSameCore s.host { h' with pmtu6 := s.host.pmtu6, has_pmtu6 := s.host.has_pmtu6 }
  limit : h'.limit = s.host.limit
  outcome : ((∃ act owe, V6EchoWholeAnswered mem c e4 e6 g4 g6 s q now at_ d h' paths' act owe) ∨
       (s.host.icmp.len.val = s.host.icmp.count.val ∧ paths' = q.paths ∧
          IpInv mem c e4 e6 g4 g6 { s with host := h' } q))

theorem v6_echo_whole_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (d : Slice U8)
    (h40 : 40 ≤ d.length) (h40_at : 40 ≤ at_.val)
    (hle : at_.val ≤ h.end.val) (hend_le : h.end.val ≤ d.length) (hend32 : h.end.val ≤ U32.max)
    (hlim : h.end.val = limit6 (wire d.val))
    (hsrc : h.source.val = v6Src (wire d.val)) (hdst : h.destination.val = v6Dst (wire d.val))
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire d.val))
    (hrec_or_ptb : RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire d.val) .none true ∨
      ∃ mtu q0, icmp6Meaning (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)) =
        some (.packetTooBig mtu q0) ∧ mtu.toNat < ipv6MinMtu) :
    ∃ h' paths', V6EchoWholePost mem c e4 e6 g4 g6 s q now h at_ d h' paths' := by
  let m := slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)
  let dst6 := addr6 (destination6 (wire d.val))
  have hdst_bv : h.destination.bv = dst6 := by
    rw [show dst6 = addr6 (destination6 (wire d.val)) from rfl,
      destination6_eq (wire d.val) (by simpa [wire_length] using h40), ← hdst, addr6_natBytes]
  have hnd_lt128 : ∀ k, k < 128 → icmp6NdNoFragmentType k = false := by
    intro k hk; unfold icmp6NdNoFragmentType; simp; omega
  obtain ⟨om, hom_ok, hom_spec⟩ := v6_message_of_spec h at_ d h40 hle hend_le hsrc hdst hlim
  have hdisp : v6.echo_whole mem s.host now h at_ d =
      match om with
      | some (.V6EchoRequest req) =>
        do let b ← v6.multicast h.destination
           if b then ok s.host else v6.echo mem s.host h at_ req d
      | some (.V6PacketTooBig mtu) => v6.too_big mem s.host now mtu d at_ h.end
      | _ => ok s.host := by
    conv_lhs => unfold v6.echo_whole; rw [hom_ok, bind_ok]
    cases om with | none => rfl | some m0 => cases m0 <;> rfl
  cases om with
  | none =>
    obtain ⟨err, herr⟩ := hom_spec
    have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag
        (wire d.val) at_.val .discard [] q.sent6Frag q.paths true q.pmtu6Slots :=
      ⟨fun hno => absurd herr (hno err), fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    exact ⟨s.host, q.paths,
      { echo_whole_ok := hdisp
        core := hostSameCore_refl s.host
        limit := rfl
        outcome := Or.inl ⟨.discard, [], { answer := hans, upward := trivial, inv := by cases q; simpa using hinv }⟩ }⟩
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
    have herr_close : ∀ (x : Icmp6Message) (h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (paths1 : HostPaths),
        icmp6Meaning m = some x →
        (∀ m0 q0, x = .packetTooBig m0 q0 → ipv6MinMtu ≤ m0.toNat) →
        (∀ m0 q0, x = .packetTooBig m0 q0 → q0 = m.drop 8) →
        (∀ act, (match deliveredQuotedProtocol6 (m.drop 8) with
            | some pr => act = .toUpperLayer pr x
            | none => act = .discard) →
          Icmp6AllowedAction (protocolConfig6 (hostOf c e4 e6 g4 g6)) ipChoices.recognizes6 false
            (nodeAddresses (hostOf c e4 e6 g4 g6)) (addr6 (source6 (wire d.val))) dst6 m x act false true) →
        HostSameCore s.host { h1 with pmtu6 := s.host.pmtu6, has_pmtu6 := s.host.has_pmtu6 } → h1.limit = s.host.limit →
        (match x with
         | .packetTooBig mtu' q0 =>
             (invokingProtocol q0 = none → paths1 = q.paths) ∧
             ∀ pr, invokingProtocol q0 = some pr → ∀ sent,
               cachedTooBig6 q.pmtu6Slots (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths now.val (Whole.key6 q0) mtu'.toNat sent paths1
         | _ => paths1 = q.paths) →
        IpInv mem c e4 e6 g4 g6 { s with host := h1 } { q with paths := paths1 } →
        v6.echo_whole mem s.host now h at_ d = ok h1 →
        ∃ h' paths', V6EchoWholePost mem c e4 e6 g4 g6 s q now h at_ d h' paths' := by
      intro x h1 paths1 hx hptb_ge hxq hact hcore1 hlim1 htb1 hinv1 hok
      have hrec : RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire d.val) .none true := by
        rcases hrec_or_ptb with hrec | ⟨m0, q0, hm0, hlt0⟩
        · exact hrec
        · rw [hx, Option.some.injEq] at hm0; exact absurd hlt0 (Nat.not_lt.mpr (hptb_ge m0 q0 hm0))
      cases selected : deliveredQuotedProtocol6 (m.drop 8) with
      | none =>
        have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire d.val) at_.val .discard [] q.sent6Frag paths1 true q.pmtu6Slots :=
          ⟨fun _ => ⟨x, false, hx, (fun h => by cases h), hact .discard (by rw [selected]), rfl, rfl,
              discardPaths6_of_quote htb1⟩,
           fun ⟨e, he⟩ => absurd he (hno_err e)⟩
        exact ⟨h1, paths1,
          { echo_whole_ok := hok
            core := hcore1
            limit := hlim1
            outcome := Or.inl ⟨.discard, [], { answer := hans, upward := trivial, inv := by simpa using hinv1 }⟩ }⟩
      | some pr =>
        have raw := invokingProtocol_of_delivered6 selected
        have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire d.val) at_.val (.toUpperLayer pr x) [] q.sent6Frag paths1 true q.pmtu6Slots := by
          refine ⟨fun _ => ⟨x, false, hx, (fun h => by cases h), hact (.toUpperLayer pr x) (by rw [selected]), ?_⟩,
            fun ⟨e, he⟩ => absurd he (hno_err e)⟩
          cases x with
          | packetTooBig _ q0 =>
            have hq0 : q0 = m.drop 8 := hxq _ _ rfl
            subst hq0; exact ⟨rfl, rfl, htb1.2 pr raw _⟩
          | _ => exact ⟨rfl, rfl, htb1⟩
        exact ⟨h1, paths1,
          { echo_whole_ok := hok
            core := hcore1
            limit := hlim1
            outcome := Or.inl ⟨.toUpperLayer pr x, [], { answer := hans, upward := hrec, inv := by simpa using hinv1 }⟩ }⟩
    cases msg with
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
            (wire d.val) at_.val .discard [] q.sent6Frag q.paths true q.pmtu6Slots := by
          refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
            fun ⟨er, her⟩ => absurd her (hno_err er)⟩
          unfold Icmp6AllowedAction Icmp6MessageAction
          simp only [show icmp6NdNoFragmentType (icmpType (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val))) = false from hnd128,
            Bool.false_eq_true, and_false, ↓reduceIte]
          exact ⟨hmean, Or.inr ⟨trivial, Or.inl (by rw [← hdst_mc_iff]; exact hmd)⟩⟩
        exact ⟨s.host, q.paths,
          { echo_whole_ok := by rw [hdisp]; exact v6_step_bind hmc_ok (by rw [hmc_v, v6_if_t hmd])
            core := hostSameCore_refl s.host
            limit := rfl
            outcome := Or.inl ⟨.discard, [], { answer := hans, upward := trivial, inv := by cases q; simpa using hinv }⟩ }⟩
      · have hmd_f : multicast6 (natBytes 16 h.destination.val) = false := Bool.eq_false_iff.mpr hmd
        obtain ⟨h', hecho⟩ :=
          v6_echo_spec mem c e4 e6 g4 g6 s q now hinv h at_ req d h40 h40_at hle hend_le hend32
            hlim hsrc hdst haddr hmd_f hno_err hmean true
        have hecho_ok := hecho.echo_ok
        have hcore' := hecho.core
        have hlim' := hecho.limit
        have hres := hecho.outcome
        have hew_ok : v6.echo_whole mem s.host now h at_ d = ok h' := by
          rw [hdisp]; exact v6_step_bind hmc_ok (by rw [hmc_v, v6_if_f hmd]; exact hecho_ok)
        rcases hres with ⟨act, owe, hanswered⟩ | ⟨hinv', hfull⟩
        · have hans := hanswered.answer; have hshape := hanswered.owe_shape
          have hinv' := hanswered.inv
          rcases hshape with ⟨_, hnu⟩ | ⟨_, _, rfl⟩
          · refine ⟨h', q.paths,
            { echo_whole_ok := hew_ok
              core := hostSameCore_pmtu hcore'
              limit := hlim'
              outcome := Or.inl ⟨act, owe, { answer := hans, upward := ?_, inv := hinv' }⟩ }⟩
            cases act with
            | toUpperLayer pr0 x0 => exact absurd rfl (hnu pr0 x0)
            | _ => trivial
          · exact ⟨h', q.paths,
            { echo_whole_ok := hew_ok
              core := hostSameCore_pmtu hcore'
              limit := hlim'
              outcome := Or.inl ⟨_, owe, { answer := hans, upward := trivial, inv := hinv' }⟩ }⟩
        · exact ⟨h', q.paths,
          { echo_whole_ok := hew_ok
            core := hostSameCore_pmtu hcore'
            limit := hlim'
            outcome := Or.inr ⟨hfull, rfl, hinv'⟩ }⟩
    | V6DestinationUnreachable code =>
      dsimp only at hmean hdisp
      exact herr_close _ s.host q.paths hmean (fun _ _ hc => by cases hc) (fun _ _ hc => by cases hc)
        (fun act ha => by
          unfold Icmp6AllowedAction Icmp6MessageAction
          simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩)
        (hostSameCore_refl s.host) rfl rfl (by cases q; exact hinv) hdisp
    | V6TimeExceeded code =>
      dsimp only at hmean hdisp
      exact herr_close _ s.host q.paths hmean (fun _ _ hc => by cases hc) (fun _ _ hc => by cases hc)
        (fun act ha => by
          unfold Icmp6AllowedAction Icmp6MessageAction
          simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩)
        (hostSameCore_refl s.host) rfl rfl (by cases q; exact hinv) hdisp
    | V6ParameterProblem code ptr =>
      dsimp only at hmean hdisp
      exact herr_close _ s.host q.paths hmean (fun _ _ hc => by cases hc) (fun _ _ hc => by cases hc)
        (fun act ha => by
          unfold Icmp6AllowedAction Icmp6MessageAction
          simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩)
        (hostSameCore_refl s.host) rfl rfl (by cases q; exact hinv) hdisp
    | V6PacketTooBig mtu =>
      dsimp only at hmean hdisp
      have hpl : d.val.length = d.length := rfl
      have hm_len : m.length = h.end.val - at_.val := by
        simp only [m, slice, List.length_take, List.length_drop, wire_length, hpl, ← hlim]; omega
      have hq0 : at_.val + 8 ≤ h.end.val → wire (d.val.slice (at_.val + 8) h.end.val) = m.drop 8 := by
        intro _
        simp only [m, slice, List.slice, ← hlim]
        unfold wire
        rw [List.map_take, List.map_drop, List.drop_take, List.drop_drop]
        congr 1
      have hq0len : (m.drop 8).length = h.end.val - at_.val - 8 := by rw [List.length_drop, hm_len]
      obtain ⟨t, htbp⟩ := too_big_spec mem c e4 e6 g4 g6 s q hinv.toIpInv0 now mtu d at_ h.end
        hle hend_le (m.drop 8) hq0 hq0len
      by_cases hlt1280 : mtu.val < 1280
      · have hlt_bv : (BitVec.ofNat 32 mtu.val).toNat < ipv6MinMtu := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]; exact hlt1280
        have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire d.val) at_.val .discard [] q.sent6Frag q.paths true q.pmtu6Slots := by
          refine ⟨fun _ => ⟨_, true, hmean, fun _ => ⟨_, _, rfl, Or.inl hlt_bv⟩, ?_, rfl, rfl, rfl⟩,
            fun ⟨e, he⟩ => absurd he (hno_err e)⟩
          unfold Icmp6AllowedAction; simp [hmean]
        have hkeep : v6.echo_whole mem s.host now h at_ d = ok s.host := by
          rw [hdisp, htbp.too_big_ok, (htbp.unchanged (Or.inl hlt1280)).1, (htbp.unchanged (Or.inl hlt1280)).2.1]
        exact ⟨s.host, q.paths,
          { echo_whole_ok := hkeep
            core := hostSameCore_refl s.host
            limit := rfl
            outcome := Or.inl ⟨.discard, [], { answer := hans, upward := trivial, inv := by cases q; simpa using hinv }⟩ }⟩
      · have hge_bv : ipv6MinMtu ≤ (BitVec.ofNat 32 mtu.val).toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]; unfold ipv6MinMtu; omega
        have hge_v : 1280 ≤ mtu.val := by omega
        exact herr_close _ { s.host with pmtu6 := t.arena, has_pmtu6 := t.learned } { q.paths with paths := IpLayerPmtu.pmtuPaths t.val } hmean
          (fun _ _ hc => by injection hc with hm _; rw [← hm]; exact hge_bv)
          (fun _ _ hc => by injection hc with _ hq; exact hq.symm)
          (fun act ha => by
            have hnot_lt : ¬ ((BitVec.ofNat 32 mtu.val).toNat < ipv6MinMtu ∨ false = true) := by
              simp only [Bool.false_eq_true, or_false]; exact Nat.not_lt.mpr hge_bv
            unfold Icmp6AllowedAction Icmp6MessageAction; dsimp only
            rw [v6_if_f hnot_lt]
            simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩)
          (hostSameCore_refl s.host) rfl
          ⟨fun hn => by rw [(htbp.unchanged (Or.inr hn)).2.2],
           fun pr hpr sent => by
             rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]; exact htbp.received hge_v pr hpr sent⟩
          (ipInv_with_pmtu hinv t htbp.cache) (hdisp.trans htbp.too_big_ok)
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
          (wire d.val) at_.val (.toIcmpUser (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (m.drop 8)))
          [] q.sent6Frag q.paths true q.pmtu6Slots := by
        refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
          fun ⟨er, her⟩ => absurd her (hno_err er)⟩
        unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [show icmp6NdNoFragmentType (icmpType (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val))) = false from hnd129,
          Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, rfl⟩
      exact ⟨s.host, q.paths,
        { echo_whole_ok := hdisp
          core := hostSameCore_refl s.host
          limit := rfl
          outcome := Or.inl ⟨_, [], { answer := hans, upward := trivial, inv := by cases q; simpa using hinv }⟩ }⟩
    | V6Unknown k code =>
      dsimp only at hmean hdisp
      by_cases hkv : k.val < 128
      · rw [v6_if_t hkv] at hmean
        have hdrop8 : (m.drop 4).drop 4 = m.drop 8 := by rw [List.drop_drop]
        exact herr_close _ s.host q.paths hmean (fun _ _ hc => by cases hc) (fun _ _ hc => by cases hc)
          (fun act ha => by
            unfold Icmp6AllowedAction Icmp6MessageAction
            simp only [hnd_of_err _ hmean (by simp only [errorQuote6, Option.some.injEq]; exact hdrop8),
              Bool.false_eq_true, and_false, ↓reduceIte]
            refine ⟨hmean, ?_⟩
            simp only [ipChoices, RfcFormIpReading.ipHostChoices, Bool.false_eq_true, ↓reduceIte]
            rw [show (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)).drop 4 = m.drop 4 from rfl, hdrop8]
            exact ha)
          (hostSameCore_refl s.host) rfl rfl (by cases q; exact hinv) hdisp
      · rw [v6_if_f hkv] at hmean
        have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire d.val) at_.val .discard [] q.sent6Frag q.paths true q.pmtu6Slots := by
          refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
            fun ⟨er, her⟩ => absurd her (hno_err er)⟩
          unfold Icmp6AllowedAction Icmp6MessageAction
          by_cases hnd : icmp6NdNoFragmentType (icmpType m) = true
          · simp [hmean, ipChoices, RfcFormIpReading.ipHostChoices]
          · simp [hmean, ipChoices, RfcFormIpReading.ipHostChoices]
        exact ⟨s.host, q.paths,
          { echo_whole_ok := hdisp
            core := hostSameCore_refl s.host
            limit := rfl
            outcome := Or.inl ⟨.discard, [], { answer := hans, upward := trivial, inv := by cases q; simpa using hinv }⟩ }⟩
    | _ =>
      dsimp only at hmean
      exact absurd hmean (icmp6Meaning_ne_none_of_no_error _ _ m hno_err)

end IpLayerV6
