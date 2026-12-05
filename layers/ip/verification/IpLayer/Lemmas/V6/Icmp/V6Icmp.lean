import IcmpHeaderRfc
import IpLayer.Lemmas.V6.Icmp.V6Echo
import IpLayer.Lemmas.V6.TooBig
import IpLayer.Lemmas.SpecFields.StepArrive

/-! # IPv6 ICMPv6 handling and transport refusal (`v6.message_of`, `v6.quoted`, `v6.echo`, `v6.echo_whole`, `v6.icmp`, `v6.refused`)

This file: `v6_message_of_spec`, `v6_echo_whole_spec`, `v6_icmp_dispatch`, `v6_icmp_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
open scoped Classical

theorem v6_message_of_spec (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (d : Slice U8)
    (h40 : 40 ≤ d.length) (hle : at_.val ≤ h.end.val) (hend : h.end.val ≤ d.length)
    (hsrc : h.source.val = v6Src (wire d.val)) (hdst : h.destination.val = v6Dst (wire d.val))
    (hlim : h.end.val = limit6 (wire d.val)) :
    let m := slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)
    let src := addr6 (source6 (wire d.val))
    let dst := addr6 (destination6 (wire d.val))
    ∃ om, v6.message_of h at_ d = ok om ∧
      match om with
      | none => ∃ e, Icmp6HasError src dst m e
      | some msg =>
        (∀ e, ¬ Icmp6HasError src dst m e) ∧
        Icmp6ChecksumVerifies src dst m ∧
        icmp6Meaning m = match msg with
          | .V6DestinationUnreachable c => some (.destinationUnreachable (BitVec.ofNat 8 c.val) (m.drop 8))
          | .V6PacketTooBig mtu => some (.packetTooBig (BitVec.ofNat 32 mtu.val) (m.drop 8))
          | .V6TimeExceeded c => some (.timeExceeded (BitVec.ofNat 8 c.val) (m.drop 8))
          | .V6ParameterProblem c p => some (.parameterProblem (BitVec.ofNat 8 c.val) (BitVec.ofNat 32 p.val) (m.drop 8))
          | .V6EchoRequest e => some (.echoRequest 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (m.drop 8))
          | .V6EchoReply e => some (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (m.drop 8))
          | .V6Unknown k c => some (if k.val < 128 then .otherError (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) (m.drop 4)
              else .otherInformational (BitVec.ofNat 8 k.val) (BitVec.ofNat 8 c.val) (m.drop 4))
          | _ => none := by
  have hsrc_bv : h.source.bv = addr6 (source6 (wire d.val)) := by
    rw [source6_eq (wire d.val) (by simpa [wire_length] using h40), ← hsrc, addr6_natBytes]
  have hdst_bv : h.destination.bv = addr6 (destination6 (wire d.val)) := by
    rw [destination6_eq (wire d.val) (by simpa [wire_length] using h40), ← hdst, addr6_natBytes]
  obtain ⟨msl, hmsl_ok, hmsl_v, hmsl_l⟩ :=
    ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := at_, «end» := h.end } d hle hend)
  dsimp only at hmsl_v hmsl_l
  have hmsl_w : wire msl.val = slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val) := by
    rw [hmsl_v, ← hlim]; unfold wire slice List.slice
    rw [List.map_take, List.map_drop]
  obtain ⟨ck, hck_ok, hck_iff⟩ := ok_of_spec (IcmpChecksum.icmp6_checksum h.source h.destination msl)
  change ck.val = 0 ↔ Icmp6ChecksumVerifies h.source.bv h.destination.bv (wire msl.val) at hck_iff
  rw [hsrc_bv, hdst_bv, hmsl_w] at hck_iff
  by_cases hck0 : ck != 0#u16
  · have hck_nz : ck.val ≠ 0 := by simpa using hck0
    have hncv : ¬ Icmp6ChecksumVerifies (addr6 (source6 (wire d.val))) (addr6 (destination6 (wire d.val)))
        (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)) := fun hv => hck_nz (hck_iff.mpr hv)
    refine ⟨none, ?_, ?_⟩
    · unfold v6.message_of
      exact v6_step_bind hmsl_ok (v6_step_bind hck_ok (by rw [v6_if_t hck0]))
    · by_cases h4 : (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)).length < 4
      · refine ⟨.truncated, ?_⟩
        unfold Icmp6HasError; split_ifs <;> omega
      · exact ⟨.badChecksum, by omega, hncv⟩
  · have hck_z : ck.val = 0 := by simpa using hck0
    have hcv := hck_iff.mp hck_z
    obtain ⟨rr, hrr_ok, hrr_spec⟩ := ok_of_spec (IcmpHeaderRfc.icmp6_header_decode msl)
    have hmsl_w' : List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) msl.val =
        slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val) := hmsl_w
    rw [hmsl_w'] at hrr_spec
    cases rr with
    | Err err =>
      refine ⟨none, ?_, ?_⟩
      · unfold v6.message_of
        exact v6_step_bind hmsl_ok (v6_step_bind hck_ok (by rw [v6_if_f hck0]; exact v6_step_bind hrr_ok rfl))
      · rcases hrr_spec with ⟨_, ht⟩ | ⟨_, hc⟩
        · exact ⟨.truncated, ht _ _⟩
        · exact ⟨.undefinedCode, hc _ _⟩
    | Ok rd =>
      obtain ⟨_, hmean⟩ := hrr_spec
      have hnot_none : icmp6Meaning (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)) ≠ none := by
        intro hnn
        rw [← hmsl_w] at hnn
        have hlen_lt : msl.length < (if icmp6IsKnown (icmpType (wire msl.val)) then 8 else 4) := by
          unfold icmp6Meaning at hnn
          by_contra hge
          rw [v6_if_f (by rw [wire_length]; exact hge)] at hnn
          split_ifs at hnn
        unfold fictionet_proto_ip.icmp.read at hrr_ok
        dsimp only at hrr_ok
        by_cases hlt2 : msl.len < 2#usize
        · rw [v6_if_t hlt2] at hrr_ok; simp at hrr_ok
        rw [v6_if_f hlt2] at hrr_ok
        have h2' : 2 ≤ msl.length := by scalar_tac
        obtain ⟨t0, c1⟩ := IcmpHeaderRfc.kc msl h2'
        rw [IcmpHeaderRfc.idx_lit msl 0 (IcmpHeaderRfc.small _ (by norm_num)) (by omega),
          IcmpHeaderRfc.idx_lit msl 1 (IcmpHeaderRfc.small _ (by norm_num)) (by omega)] at hrr_ok
        simp only [bind_ok] at hrr_ok
        obtain ⟨rc, hrc_ok, _⟩ := ok_of_spec (IcmpHeaderRfc.code6_spec (msl.val[0]!) (msl.val[1]!))
        rw [hrc_ok, bind_ok] at hrr_ok
        cases rc with
        | Err _ => simp at hrr_ok
        | Ok _ =>
          dsimp only at hrr_ok
          obtain ⟨L, hL_ok, hL_val⟩ := ok_of_spec (IcmpHeaderRfc.hlen6_spec (msl.val[0]!))
          rw [hL_ok, bind_ok] at hrr_ok
          have hL_ge : (if icmp6IsKnown (icmpType (wire msl.val)) then 8 else 4) = L.val := by
            have ht0 : msl.val[0]!.val = byteAt (wire msl.val) 0 := t0.symm
            rw [hL_val, ht0]; unfold IcmpHeaderRfc.hlen6 icmp6IsKnown icmpType
            by_cases h1 : byteAt (wire msl.val) 0 = 1 <;>
            by_cases h2 : byteAt (wire msl.val) 0 = 2 <;>
            by_cases h3 : byteAt (wire msl.val) 0 = 3 <;>
            by_cases h4 : byteAt (wire msl.val) 0 = 4 <;>
            by_cases h128 : byteAt (wire msl.val) 0 = 128 <;>
            by_cases h129 : byteAt (wire msl.val) 0 = 129 <;>
            simp [h1, h2, h3, h4, h128, h129]
          have hltL : msl.len < L := by
            change msl.length < L.val; omega
          rw [v6_if_t hltL] at hrr_ok; simp at hrr_ok
      have hno_err := (icmp6Meaning_some_of_msg _ rd.message hmean).resolve_right hnot_none _ _ hcv
      refine ⟨some rd.message, ?_, hno_err, hcv, hmean⟩
      unfold v6.message_of
      exact v6_step_bind hmsl_ok (v6_step_bind hck_ok (by rw [v6_if_f hck0]; exact v6_step_bind hrr_ok rfl))

/-- The answer `act` to an ICMPv6 Echo Request taken whole, the frames `owe` it leaves owed, and
the state it leaves, by name. -/
structure V6EchoWholeAnswered
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64) (at_ : Usize) (d : Slice U8)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb) (paths' : HostPaths) (act : Icmp6Action)
    (owe : List StackBoundary.Frame) : Prop where
  answer : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire d.val) at_.val act owe q.sent6Frag paths' true
  upward : (match act with
           | .toUpperLayer _ _ => RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire d.val) .none true
           | _ => True)
  inv : IpInv mem c e4 e6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe, paths := paths' }

/-- What `v6.echo_whole` gives for an ICMPv6 message the host answers itself:
the host `h'`, the PMTU records `paths'`, and either the answer with the state
it leaves, or nothing sent because the queue is full. -/
structure V6EchoWholePost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (d : Slice U8)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb) (paths' : HostPaths) : Prop where
  echo_whole_ok : v6.echo_whole mem s.host now h at_ d = ok h'
  core : HostSameCore s.host { h' with pmtu6 := s.host.pmtu6 }
  limit : h'.limit = s.host.limit
  outcome : ((∃ act owe, V6EchoWholeAnswered mem c e4 e6 g4 g6 s q now at_ d h' paths' act owe) ∨
       (s.host.icmp.len.val = s.host.icmp.count.val ∧ paths' = q.paths ∧
          IpInv mem c e4 e6 g4 g6 { s with host := h' } q))

theorem v6_echo_whole_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64)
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
        (wire d.val) at_.val .discard [] q.sent6Frag q.paths true :=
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
    have herr_close : ∀ (x : Icmp6Message) (h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb) (paths1 : HostPaths),
        icmp6Meaning m = some x →
        (∀ m0 q0, x = .packetTooBig m0 q0 → ipv6MinMtu ≤ m0.toNat) →
        (∀ m0 q0, x = .packetTooBig m0 q0 → q0 = m.drop 8) →
        (∀ act, (match deliveredQuotedProtocol6 (m.drop 8) with
            | some pr => act = .toUpperLayer pr x
            | none => act = .discard) →
          Icmp6AllowedAction (protocolConfig6 (hostOf c e4 e6 g4 g6)) ipChoices.recognizes6 false
            (nodeAddresses (hostOf c e4 e6 g4 g6)) (addr6 (source6 (wire d.val))) dst6 m x act false true) →
        HostSameCore s.host { h1 with pmtu6 := s.host.pmtu6 } → h1.limit = s.host.limit →
        (match x with
         | .packetTooBig mtu' q0 =>
             (invokingProtocol q0 = none → paths1 = q.paths) ∧
             ∀ pr, invokingProtocol q0 = some pr → ∀ sent,
               TooBigReceived6 (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths now.val (Whole.key6 q0) mtu'.toNat sent paths1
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
            (wire d.val) at_.val .discard [] q.sent6Frag paths1 true :=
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
            (wire d.val) at_.val (.toUpperLayer pr x) [] q.sent6Frag paths1 true := by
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
            (wire d.val) at_.val .discard [] q.sent6Frag q.paths true := by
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
            (wire d.val) at_.val .discard [] q.sent6Frag q.paths true := by
          refine ⟨fun _ => ⟨_, true, hmean, fun _ => ⟨_, _, rfl, Or.inl hlt_bv⟩, ?_, rfl, rfl, rfl⟩,
            fun ⟨e, he⟩ => absurd he (hno_err e)⟩
          unfold Icmp6AllowedAction; simp [hlt_bv, hmean]
        have hkeep : v6.echo_whole mem s.host now h at_ d = ok s.host := by
          rw [hdisp, htbp.too_big_ok, htbp.unchanged (Or.inl hlt1280)]
        exact ⟨s.host, q.paths,
          { echo_whole_ok := hkeep
            core := hostSameCore_refl s.host
            limit := rfl
            outcome := Or.inl ⟨.discard, [], { answer := hans, upward := trivial, inv := by cases q; simpa using hinv }⟩ }⟩
      · have hge_bv : ipv6MinMtu ≤ (BitVec.ofNat 32 mtu.val).toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]; unfold ipv6MinMtu; omega
        have hge_v : 1280 ≤ mtu.val := by omega
        exact herr_close _ { s.host with pmtu6 := t } { q.paths with paths := IpLayerPmtu.pmtuPaths t.val } hmean
          (fun _ _ hc => by injection hc with hm _; rw [← hm]; exact hge_bv)
          (fun _ _ hc => by injection hc with _ hq; exact hq.symm)
          (fun act ha => by
            have hnot_lt : ¬ ((BitVec.ofNat 32 mtu.val).toNat < ipv6MinMtu ∨ false = true) := by
              simp only [Bool.false_eq_true, or_false]; exact Nat.not_lt.mpr hge_bv
            unfold Icmp6AllowedAction Icmp6MessageAction; dsimp only
            rw [v6_if_f hnot_lt]
            simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩)
          (hostSameCore_refl s.host) rfl
          ⟨fun hn => by rw [htbp.unchanged (Or.inr hn), ← hinv.pmtu.1],
           fun pr hpr sent => by
             rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]; exact htbp.received hge_v pr hpr sent⟩
          (ipInv_with_pmtu hinv t htbp.table_ok) (hdisp.trans htbp.too_big_ok)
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
          [] q.sent6Frag q.paths true := by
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
            (wire d.val) at_.val .discard [] q.sent6Frag q.paths true := by
          refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
            fun ⟨er, her⟩ => absurd her (hno_err er)⟩
          unfold Icmp6AllowedAction Icmp6MessageAction
          by_cases hnd : icmp6NdNoFragmentType (icmpType m) = true
          · simp [hmean, hnd, ipChoices, RfcFormIpReading.ipHostChoices]
          · simp [hmean, hnd, ipChoices, RfcFormIpReading.ipHostChoices]
        exact ⟨s.host, q.paths,
          { echo_whole_ok := hdisp
            core := hostSameCore_refl s.host
            limit := rfl
            outcome := Or.inl ⟨.discard, [], { answer := hans, upward := trivial, inv := by cases q; simpa using hinv }⟩ }⟩
    | _ =>
      dsimp only at hmean
      exact absurd hmean (icmp6Meaning_ne_none_of_no_error _ _ m hno_err)

/-! ## `v6.icmp` (100% unconditional when `s.host.icmp.len < s.host.icmp.count`) -/

private theorem v6_icmp_dispatch
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64) (fragments : Bool) (p : Slice U8)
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
      by_cases hk : k < 128#u8 <;> simp only [hk, decide_true, decide_false, bind_ok, ↓reduceIte, Bool.false_eq_true]; rfl
    | _ => simp only [v6.error_kind, bind_ok, Bool.false_eq_true, ↓reduceIte]

/-- What `v6.icmp` gives for an ICMPv6 message: the arrival `a`, the host `h'`,
the `icmp6` event's output `out`, action `act` and errors owed `owe`, and the
state `q'` it steps to. -/
structure V6IcmpOut
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8) : Type where
  a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken
  h' : Host M A4 A6 R4 R6 Sl Re Ms Mb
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
  core : HostSameCore s.host { h' with pmtu6 := s.host.pmtu6 }
  limit : h'.limit = s.host.limit

theorem v6_icmp_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (now : U64)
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
        (wire p.val) at_.val .discard [] q.sent6Frag q.paths :=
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
    have hquoted_branch : ∀ (x : Icmp6Message) (post : Result (Host M A4 A6 R4 R6 Sl Re Ms Mb)),
        icmp6Meaning m = some x →
        errorQuote6 x = some (m.drop 8) →
        (∀ act, (match deliveredQuotedProtocol6 (m.drop 8) with
            | some pr => act = .toUpperLayer pr x
            | none => act = .discard) →
          Icmp6AllowedAction (protocolConfig6 (hostOf c e4 e6 g4 g6)) ipChoices.recognizes6 false
            (nodeAddresses (hostOf c e4 e6 g4 g6)) src6 dst6 m x act false (hasFragmentHeader6 (wire p.val))) →
        (∃ h1 paths1, post = ok h1 ∧ HostSameCore s.host { h1 with pmtu6 := s.host.pmtu6 } ∧
            h1.limit = s.host.limit ∧
            (match x with
             | .packetTooBig mtu' q0 =>
                 (invokingProtocol q0 = none → paths1 = q.paths) ∧
                 ∀ pr, invokingProtocol q0 = some pr → ∀ sent,
                   TooBigReceived6 (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths now.val (Whole.key6 q0) mtu'.toNat sent paths1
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
               TooBigReceived6 (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths now.val (Whole.key6 q0) mtu'.toNat
                 (decide ((source6 q0, destination6 q0) ∈ q.sent6)) paths1
           | _ => paths1 = q.paths) := by
        intro pr hpr
        cases x with
        | packetTooBig _ q0 =>
          have hq0 : q0 = m.drop 8 := by simpa [errorQuote6] using hxq
          subst hq0; exact htb1.2 pr hpr _
        | _ => exact htb1
      obtain ⟨ou, hou_ok, hou_spec⟩ := v6_quoted_spec h at_ false p h40 hv6 h40_at hle hend_le hend32 hsrc hdst hlim
      rw [hou_ok, bind_ok, hpost_ok, bind_ok] at hbody_eq
      cases ou with
      | none =>
        cases selected : deliveredQuotedProtocol6 (m.drop 8) with
        | none =>
          have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag
              (wire p.val) at_.val .discard [] q.sent6Frag paths1 :=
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
              (wire p.val) at_.val (.toUpperLayer pr x) [] q.sent6Frag paths1 := by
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
            (wire p.val) at_.val (.toUpperLayer pr x) [] q.sent6Frag paths1 := by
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
            (wire p.val) at_.val .discard [] q.sent6Frag q.paths := by
          refine ⟨fun _ => ⟨_, true, hmean, fun _ => ⟨_, _, rfl, Or.inl hlt_bv⟩, ?_, rfl, rfl, rfl⟩,
            fun ⟨e, he⟩ => absurd he (hno_err e)⟩
          unfold Icmp6AllowedAction; simp [hlt_bv, hmean]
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
            ⟨fun hn => ?_, fun pr hpr sent => ?_⟩, ipInv_with_pmtu hinv t htbp.table_ok⟩
          · rw [htbp.unchanged (Or.inr hn), ← hinv.pmtu.1]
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
          [] q.sent6Frag q.paths := by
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
            (wire p.val) at_.val .discard [] q.sent6Frag q.paths := by
          refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
            fun ⟨er, her⟩ => absurd her (hno_err er)⟩
          unfold Icmp6AllowedAction Icmp6MessageAction
          by_cases hnd : hasFragmentHeader6 (wire p.val) = true ∧ icmp6NdNoFragmentType (icmpType m) = true
          · simp [hmean, hnd, ipChoices, RfcFormIpReading.ipHostChoices]
          · simp [hmean, hnd, ipChoices, RfcFormIpReading.ipHostChoices]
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
            (wire p.val) at_.val .discard [] q.sent6Frag q.paths := by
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
