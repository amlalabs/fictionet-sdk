import IpLayer.Lemmas.V6.Icmp.V6MessageOf
import IpLayer.Lemmas.Arrive.HostMoves
import IpLayer.Lemmas.V6.Icmp.V6Echo
import IpLayer.Top.Join.RefusedOwedOnly
import IpLayer.Lemmas.EchoRoom

/-! # Answering an ICMPv6 Echo Request taken whole (`v6.echo_whole`)

This file: `V6EchoWholeAnswered`, `V6EchoWholePost`, `v6_echo_whole_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- The answer `act` to an ICMPv6 Echo Request taken whole, the frames `owe` it leaves owed, the
packets `fragmented` sent in fragments with it, and the state it leaves, by name. -/
structure V6EchoWholeAnswered
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) (at_ : Usize) (d : Slice U8)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (paths' : HostPaths) (act : Icmp6Action)
    (owe : List StackBoundary.Frame)
    (fragmented : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × Bytes)) : Prop where
  answer : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag (room6 (hostOf c e4 e6 g4 g6) q)
            (wire d.val) at_.val act owe fragmented paths' true q.pmtu6Slots
  upward : (match act with
           | .toUpperLayer _ _ => RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire d.val) .none true
           | _ => True)
  inv : IpInv mem c e4 e6 g4 g6 { s with host := h' }
      { q with owed := q.owed ++ owe, sent6Frag := fragmented, paths := paths' }

/-- What `v6.echo_whole` gives for an ICMPv6 message the host answers itself:
the host `h'`, the PMTU records `paths'`, the messages `drops` that made room for an Echo Reply and
those still owed (`rest`), and either the answer with the state it leaves, or nothing sent because
the queue is still full and the message at its head fits its path at `now`. -/
structure V6EchoWholePost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (d : Slice U8)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (paths' : HostPaths)
    (drops rest : List StackBoundary.Frame) : Prop where
  echo_whole_ok : v6.echo_whole mem s.host now h at_ d = ok h'
  core : HostSameCore { s.host with ident6 := h'.ident6 } h'
  limit : h'.limit = s.host.limit
  stale : IpLayerFrontFitting.RoomMade (hostOf c e4 e6 g4 g6) now.val c.path_mtu_expiry_ms.2 q drops rest False
  outcome : ((∃ act owe fragmented,
          V6EchoWholeAnswered mem c e4 e6 g4 g6 s { q with owed := rest } now at_ d h' paths' act owe fragmented) ∨
       (q.ring ≤ ({ q with owed := rest } : Whole.State).messages ∧ paths' = q.paths ∧
          IpLayerFrontFitting.RoomMade (hostOf c e4 e6 g4 g6) now.val c.path_mtu_expiry_ms.2 q drops rest True ∧
          IpInv mem c e4 e6 g4 g6 { s with host := h' } { q with owed := rest }))

theorem v6_echo_whole_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (aged : q.aged = s.host.now.val) (clock : now.val = s.host.now.val)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (d : Slice U8)
    (h40 : 40 ≤ d.length) (h40_at : 40 ≤ at_.val)
    (hle : at_.val ≤ h.end.val) (hend_le : h.end.val ≤ d.length) (hend32 : h.end.val ≤ U32.max)
    (hlim : h.end.val = limit6 (wire d.val))
    (hsrc : h.source.val = v6Src (wire d.val)) (hdst : h.destination.val = v6Dst (wire d.val))
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire d.val))
    (hrec_or_ptb : RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire d.val) .none true ∨
      ∃ mtu q0, icmp6Meaning (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val)) =
        some (.packetTooBig mtu q0) ∧ mtu.toNat < ipv6MinMtu) :
    ∃ h' paths' drops rest, V6EchoWholePost mem c e4 e6 g4 g6 s q now h at_ d h' paths' drops rest := by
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
      | some (.V6EchoRequest _ req) => do
        let (room, host1) ← Host.room_for_answer mem s.host now
        if room then v6.echo mem host1 h at_ req d else ok host1
      | _ => ok s.host := by
    conv_lhs => unfold v6.echo_whole; rw [hom_ok, bind_ok]
    cases om with | none => rfl | some m0 => cases m0 <;> rfl
  cases om with
  | none =>
    obtain ⟨err, herr⟩ := hom_spec
    have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag (room6 (hostOf c e4 e6 g4 g6) q)
        (wire d.val) at_.val .discard [] q.sent6Frag q.paths true q.pmtu6Slots :=
      ⟨fun hno => absurd herr (hno err), fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
    exact ⟨s.host, q.paths, [], q.owed,
      { echo_whole_ok := hdisp
        core := hostSameCore_refl s.host
        limit := rfl
        stale := .nil
        outcome := Or.inl ⟨.discard, [], _,
            { answer := hans, upward := trivial, inv := by cases q; simpa using hinv }⟩ }⟩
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
        HostSameCore { s.host with ident6 := h1.ident6 } h1 → h1.limit = s.host.limit →
        paths1 = q.paths →
        IpInv mem c e4 e6 g4 g6 { s with host := h1 } { q with paths := paths1 } →
        v6.echo_whole mem s.host now h at_ d = ok h1 →
        ∃ h' paths' drops rest, V6EchoWholePost mem c e4 e6 g4 g6 s q now h at_ d h' paths' drops rest := by
      intro x h1 paths1 hx hptb_ge hxq hact hcore1 hlim1 htb1 hinv1 hok
      have hrec : RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire d.val) .none true := by
        rcases hrec_or_ptb with hrec | ⟨m0, q0, hm0, hlt0⟩
        · exact hrec
        · rw [hx, Option.some.injEq] at hm0; exact absurd hlt0 (Nat.not_lt.mpr (hptb_ge m0 q0 hm0))
      cases selected : deliveredQuotedProtocol6 (m.drop 8) with
      | none =>
        have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag (room6 (hostOf c e4 e6 g4 g6) q)
            (wire d.val) at_.val .discard [] q.sent6Frag paths1 true q.pmtu6Slots := by
          refine ⟨fun _ => ⟨x, false, hx, (fun h => by cases h), hact .discard (by rw [selected]), rfl, rfl, ?_⟩,
           fun ⟨e, he⟩ => absurd he (hno_err e)⟩
          simp [ipChoices, RfcFormIpReading.ipHostChoices, htb1]
        exact ⟨h1, paths1, [], q.owed,
          { echo_whole_ok := hok
            core := hcore1
            limit := hlim1
            stale := .nil
            outcome := Or.inl ⟨.discard, [], _, { answer := hans, upward := trivial, inv := by simpa using hinv1 }⟩ }⟩
      | some pr =>
        have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag (room6 (hostOf c e4 e6 g4 g6) q)
            (wire d.val) at_.val (.toUpperLayer pr x) [] q.sent6Frag paths1 true q.pmtu6Slots := by
          refine ⟨fun _ => ⟨x, false, hx, (fun h => by cases h), hact (.toUpperLayer pr x) (by rw [selected]), ?_⟩,
            fun ⟨e, he⟩ => absurd he (hno_err e)⟩
          cases x <;> exact ⟨rfl, rfl, by simp [ipChoices, RfcFormIpReading.ipHostChoices, htb1]⟩
        exact ⟨h1, paths1, [], q.owed,
          { echo_whole_ok := hok
            core := hcore1
            limit := hlim1
            stale := .nil
            outcome := Or.inl ⟨.toUpperLayer pr x, [], _, { answer := hans, upward := hrec, inv := by simpa using hinv1 }⟩ }⟩
    cases msg with
    | V6EchoRequest _ req =>
      dsimp only at hmean hdisp
      obtain ⟨ring, drops, rest, room⟩ :=
        IpLayerFrontFitting.echo_room_spec mem c e4 e6 g4 g6 s q now hinv clock
      rw [room.run, bind_ok] at hdisp
      by_cases free : ring.len < ring.most
      swap
      · have still : q.ring ≤ ({ q with owed := rest } : Whole.State).messages :=
          Nat.le_of_not_lt (mt room.inv.room_iff.mp free)
        exact ⟨{ s.host with icmp := ring }, q.paths, drops, rest,
          { echo_whole_ok := by rw [hdisp, decide_eq_false free]; rfl
            core := hostSameCore_with_icmp s.host ring room.count room.most
            limit := rfl
            stale := room.stale.frame fun no => no.elim
            outcome := .inr ⟨still, rfl, room.stale.frame fun _ => still, room.inv⟩ }⟩
      rw [decide_eq_true free] at hdisp
      obtain ⟨h', hecho⟩ :=
        v6_echo_spec mem c e4 e6 g4 g6 { s with host := { s.host with icmp := ring } } { q with owed := rest }
          now room.inv (room.inv.room_iff.mpr free) aged clock h at_ req d h40 h40_at hle hend_le hend32 hlim hsrc hdst haddr
          hno_err hmean true
      obtain ⟨act, owe, fragmented, hanswered⟩ := hecho.answered
      refine ⟨h', q.paths, drops, rest,
        { echo_whole_ok := hdisp.trans hecho.echo_ok
          core := { hecho.core with
            icmp_count := hecho.core.icmp_count.trans room.count
            icmp_most := hecho.core.icmp_most.trans room.most }
          limit := hecho.limit
          stale := room.stale.frame fun no => no.elim
          outcome := .inl ⟨act, owe, fragmented, { answer := hanswered.answer, upward := ?_, inv := hanswered.inv }⟩ }⟩
      cases act with
      | toUpperLayer pr0 x0 => exact absurd rfl (hanswered.alone pr0 x0)
      | _ => trivial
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
      by_cases hlt1280 : mtu.val < 1280
      · have hlt_bv : (BitVec.ofNat 32 mtu.val).toNat < ipv6MinMtu := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]; exact hlt1280
        have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag (room6 (hostOf c e4 e6 g4 g6) q)
            (wire d.val) at_.val .discard [] q.sent6Frag q.paths true q.pmtu6Slots := by
          refine ⟨fun _ => ⟨_, true, hmean, fun _ => ⟨_, _, rfl, Or.inl hlt_bv⟩, ?_, rfl, rfl, rfl⟩,
            fun ⟨e, he⟩ => absurd he (hno_err e)⟩
          unfold Icmp6AllowedAction; simp [hmean]
        exact ⟨s.host, q.paths, [], q.owed,
          { echo_whole_ok := hdisp
            core := hostSameCore_refl s.host
            limit := rfl
            stale := .nil
            outcome := Or.inl ⟨.discard, [], _, { answer := hans, upward := trivial, inv := by cases q; simpa using hinv }⟩ }⟩
      · have hge_bv : ipv6MinMtu ≤ (BitVec.ofNat 32 mtu.val).toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]; unfold ipv6MinMtu; omega
        exact herr_close _ s.host q.paths hmean
          (fun _ _ hc => by injection hc with hm _; rw [← hm]; exact hge_bv)
          (fun _ _ hc => by injection hc with _ hq; exact hq.symm)
          (fun act ha => by
            have hnot_lt : ¬ ((BitVec.ofNat 32 mtu.val).toNat < ipv6MinMtu ∨ false = true) := by
              simp only [Bool.false_eq_true, or_false]; exact Nat.not_lt.mpr hge_bv
            unfold Icmp6AllowedAction Icmp6MessageAction; dsimp only
            rw [v6_if_f hnot_lt]
            simp only [hnd_of_err _ hmean rfl, Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, ha⟩)
          (hostSameCore_refl s.host) rfl rfl (by cases q; exact hinv) hdisp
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
      have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag (room6 (hostOf c e4 e6 g4 g6) q)
          (wire d.val) at_.val (.toIcmpUser (.echoReply 0 (BitVec.ofNat 16 e.identifier.val) (BitVec.ofNat 16 e.sequence.val) (m.drop 8)))
          [] q.sent6Frag q.paths true q.pmtu6Slots := by
        refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
          fun ⟨er, her⟩ => absurd her (hno_err er)⟩
        unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [show icmp6NdNoFragmentType (icmpType (slice (wire d.val) at_.val (limit6 (wire d.val) - at_.val))) = false from hnd129,
          Bool.false_eq_true, and_false, ↓reduceIte]; exact ⟨hmean, rfl⟩
      exact ⟨s.host, q.paths, [], q.owed,
        { echo_whole_ok := hdisp
          core := hostSameCore_refl s.host
          limit := rfl
          stale := .nil
          outcome := Or.inl ⟨_, [], _, { answer := hans, upward := trivial, inv := by cases q; simpa using hinv }⟩ }⟩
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
        have hans : Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now.val q.paths q.sent6 q.sent6Frag (room6 (hostOf c e4 e6 g4 g6) q)
            (wire d.val) at_.val .discard [] q.sent6Frag q.paths true q.pmtu6Slots := by
          refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
            fun ⟨er, her⟩ => absurd her (hno_err er)⟩
          unfold Icmp6AllowedAction Icmp6MessageAction
          by_cases hnd : icmp6NdNoFragmentType (icmpType m) = true
          · simp [hmean, ipChoices, RfcFormIpReading.ipHostChoices]
          · simp [hmean, ipChoices, RfcFormIpReading.ipHostChoices]
        exact ⟨s.host, q.paths, [], q.owed,
          { echo_whole_ok := hdisp
            core := hostSameCore_refl s.host
            limit := rfl
            stale := .nil
            outcome := Or.inl ⟨.discard, [], _, { answer := hans, upward := trivial, inv := by cases q; simpa using hinv }⟩ }⟩
    | _ =>
      dsimp only at hmean
      exact absurd hmean (icmp6Meaning_ne_none_of_no_error _ _ m hno_err)

end IpLayerV6

/-! ### What these calls may do to the host -/

namespace IpLayerMoves

open IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

theorem v6_echo_whole_moves {hd : fictionet_proto_ip.ipv6.Packet} {at_ : Usize} {p : Slice U8}
    (ran : v6.echo_whole mem h now hd at_ p = ok h') : HostMoves now h h' := by
  walk ran h'
  unfold v6.echo_whole
  answer_steps
  all_goals first
    | exact .refl _
    | exact echo_room_moves (by assumption)
    | exact fun _ ran => .trans (echo_room_moves (by assumption)) (.of_owed (v6_echo_owed ..) ran)

end IpLayerMoves
