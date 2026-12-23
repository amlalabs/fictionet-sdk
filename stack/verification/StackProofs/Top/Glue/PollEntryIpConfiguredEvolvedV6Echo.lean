import StackProofs.Top.Glue.PollEntryIpTakenPaths
import StackProofs.Top.Glue.PollEntryIpConfiguredPaths6
import StackProofs.Top.Glue.PollEntryIpConfiguredPathsFit
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Wire
import IpLayer.Lemmas.V6.Icmp.V6Echo
import IpLayer.Top.EchoReply6

/-! Configured IPv6 ICMPv6 Echo Request handler (`v6.echo`) directly on
`IpEvolvedInv` with arbitrary live static routes `r4`/`r6`.

Uses `v6_send_evolved_3` and `payload_max6_at_evolved` to produce an exact
`Answer6` witness against `hostConfigWithStatic (hostOf c e4 e6 g4 g6) none sg6`,
ready for `IpEvolvedStep.routed` (or `.normal` when `sg6 = none`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev IpHostV6E (R MB : Usize) :=
  Host (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

section V6EchoEvolved

variable {R MB : Usize}

/-- Answered Echo Request outcome on `IpEvolvedInv`, carrying the exact static-selected
IPv6 gateway `sg6` and `Answer6` against `hostConfigWithStatic`. -/
structure V6EchoEvolvedAnswered
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64) (p : Slice U8) (at_ : Usize)
    (hadFrag : Bool) (h' : IpHostV6E R MB) (act : Icmp6Action)
    (owe : List StackBoundary.Frame) (sg6 : Option U128)
    (wide : HostConfig := hostOf c e4 e6 g4 g6) : Prop where
  route_ok : ∀ gw, sg6 = some gw → ∃ dst6,
    LongestPrefixRoute6 (r6.map toSpecRoute6) dst6 s.host.now.val (some gw.bv)
  answer : Answer6 (q.cfg6 (hostConfigWithStatic wide none sg6)) ipChoices now.val
    q.paths q.sent6 q.sent6Frag (wire p.val) at_.val act owe q.sent6Frag q.paths hadFrag q.pmtu6Slots
  owe_shape : ((owe = [] ∧ ∀ pr msg, act ≠ .toUpperLayer pr msg) ∨ ∃ f, owe = [f] ∧ act = .reply f.bytes)
  inv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe }

/-- Full postcondition of `v6.echo` on `IpEvolvedInv`. -/
structure V6EchoEvolvedPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (req : fictionet_proto_ip.icmp.Echo) (p : Slice U8)
    (hadFrag : Bool) (h' : IpHostV6E R MB)
    (wide : HostConfig := hostOf c e4 e6 g4 g6) : Prop where
  echo_ok : v6.echo (StackEffect.Tx.ipMem R MB) s.host h at_ req p = ok h'
  core : HostSameCore s.host h'
  routes4 : h'.routes4 = s.host.routes4
  routes6 : h'.routes6 = s.host.routes6
  last6_until : h'.last6_until = s.host.last6_until
  limit : h'.limit = s.host.limit
  outcome : ((∃ act owe sg6, V6EchoEvolvedAnswered c e4 e6 r4 r6 g4 g6 s q now p at_ hadFrag h' act owe sg6 wide) ∨
       (IpEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q ∧ s.host.icmp.len.val = s.host.icmp.count.val))

theorem v6_echo_taking
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64)
    {taken : TakenAddress}
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (aged : q.aged = s.host.now.val)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (req : fictionet_proto_ip.icmp.Echo) (p : Slice U8)
    (h40 : 40 ≤ p.length) (h40_at : 40 ≤ at_.val)
    (hle : at_.val ≤ h.end.val) (hend_le : h.end.val ≤ p.length) (hend32 : h.end.val ≤ U32.max)
    (hlim : h.end.val = limit6 (wire p.val))
    (hsrc : h.source.val = v6Src (wire p.val)) (hdst : h.destination.val = v6Dst (wire p.val))
    (haddr : Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val))
    (hno_err : ∀ e, ¬ Icmp6HasError (addr6 (source6 (wire p.val))) (addr6 (destination6 (wire p.val)))
      (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)) e)
    {code : BitVec 8}
    (hmean : icmp6Meaning (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)) =
      some (.echoRequest code (BitVec.ofNat 16 req.identifier.val) (BitVec.ofNat 16 req.sequence.val)
        ((slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)).drop 8)))
    (hadFrag : Bool) :
    ∃ h', V6EchoEvolvedPost c e4 e6 r4 r6 g4 g6 s q now h at_ req p hadFrag h'
      (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) := by
  let mem := StackEffect.Tx.ipMem R MB
  let m := slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)
  let src6 := addr6 (source6 (wire p.val))
  let dst6 := addr6 (destination6 (wire p.val))
  have hsrc_bv : h.source.bv = src6 := by
    rw [show src6 = addr6 (source6 (wire p.val)) from rfl, source6_eq (wire p.val) (by simpa [wire_length] using h40), ← hsrc, addr6_natBytes]
  have hdst_bv : h.destination.bv = dst6 := by
    rw [show dst6 = addr6 (destination6 (wire p.val)) from rfl, destination6_eq (wire p.val) (by simpa [wire_length] using h40), ← hdst, addr6_natBytes]
  have hdst_mc_iff : multicast6 (natBytes 16 h.destination.val) = v6IsMulticast dst6.toNat := by
    rw [← hdst_bv, show h.destination.bv.toNat = h.destination.val from rfl, multicast6_natBytes _ (u128_lt _)]; rfl
  have hown_dst : multicast6 (natBytes 16 h.destination.val) = false →
      (nodeAddresses (hostConfigTaking (hostOf c e4 e6 g4 g6) taken)).ownUnicast h.destination.bv := by
    intro hmd_f
    have hd := haddr.fields.dst_ours
    rw [destination6_eq (wire p.val) (by simpa [wire_length] using h40), ← hdst, hmd_f] at hd
    simp only [Bool.false_and, Bool.or_false] at hd
    exact hd
  have hnd_f : icmp6NdNoFragmentType (icmpType m) = false := by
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
  have hsilent : (v6IsMulticast dst6.toNat = true ∨
      (nodeAddresses (hostConfigTaking (hostOf c e4 e6 g4 g6) taken)).ownAnycast dst6 ∨
      src6.toNat = v6Unspecified ∨ v6IsMulticast src6.toNat = true ∨ (True ∧ src6.toNat = v6Loopback)) →
      v6.echo mem s.host h at_ req p = ok s.host →
      ∃ h', V6EchoEvolvedPost c e4 e6 r4 r6 g4 g6 s q now h at_ req p hadFrag h'
        (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) := by
    intro hwhy hrun
    have hans : Answer6 (q.cfg6 (hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) none none)) ipChoices now.val q.paths q.sent6 q.sent6Frag
        (wire p.val) at_.val .discard [] q.sent6Frag q.paths hadFrag q.pmtu6Slots := by
      refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_, rfl, rfl, rfl⟩,
        fun ⟨er, her⟩ => absurd her (hno_err er)⟩
      unfold Icmp6AllowedAction Icmp6MessageAction
      simp only [show icmp6NdNoFragmentType (icmpType (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val))) = false from hnd_f,
        Bool.false_eq_true, and_false, ↓reduceIte]
      exact ⟨hmean, Or.inr ⟨trivial, hwhy⟩⟩
    exact ⟨s.host, {
      echo_ok := hrun
      core := hostSameCore_refl s.host, routes4 := rfl, routes6 := rfl, last6_until := rfl, limit := rfl
      outcome := Or.inl ⟨.discard, [], none, {
        route_ok := (fun _ h => by cases h), answer := hans
        owe_shape := Or.inl ⟨rfl, fun _ _ hc => by cases hc⟩, inv := by simpa using hinv }⟩ }⟩
  -- The reply goes from the address the request was sent to, or, for a group, from the source selected.
  obtain ⟨found, hselect, hfrom_held, -⟩ := IpLayerRoutes.source_for6_held hinv.addr6 hinv.sixLen h.source
  have answers := echo_reply6 mem s.host h at_ req p hselect
  by_cases hs01 : ((h.source = 0#u128) || (h.source = 1#u128)) = true
  · have hs_bad : src6.toNat = v6Unspecified ∨ src6.toNat = v6Loopback := by
      rw [← hsrc_bv, show h.source.bv.toNat = h.source.val from rfl]
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hs01
      rcases hs01 with h0 | h1
      · exact Or.inl (by rw [h0]; rfl)
      · exact Or.inr (by rw [h1]; rfl)
    exact hsilent (by rcases hs_bad with h0 | h1
                      · exact Or.inr (Or.inr (Or.inl h0))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, h1⟩))))
      (answers.1 (ite_eq_left (by simpa using hs01)))
  · have hs01_f : ((h.source = 0#u128) || (h.source = 1#u128)) = false := Bool.eq_false_iff.mpr hs01
    have hsrc_nz : h.source ≠ 0#u128 := fun e => by rw [e] at hs01_f; simp at hs01_f
    have hsrc_nl : h.source ≠ 1#u128 := fun e => by rw [e] at hs01_f; simp at hs01_f
    by_cases hnone : multicast6 (natBytes 16 h.destination.val) = true ∧ found = none
    · obtain ⟨hmd, rfl⟩ := hnone
      exact hsilent (Or.inl (by rw [← hdst_mc_iff]; exact hmd))
        (answers.1 (by simp [echoReplySource6, hmd]))
    obtain ⟨own, hrun, hheld, hown_nm, hown_nl, hown_nz, hsame⟩ : ∃ own : U128,
        echoReplySource6 h found = some own ∧
        (nodeAddresses (hostConfigTaking (hostOf c e4 e6 g4 g6) taken)).ownUnicast own.bv ∧
        v6IsMulticast own.val = false ∧ own.val ≠ 1 ∧
        (multicast6 (natBytes 16 h.destination.val) = true → own.val ≠ 0) ∧
        (multicast6 (natBytes 16 h.destination.val) = false → own = h.destination) := by
      cases hmd : multicast6 (natBytes 16 h.destination.val) with
      | false =>
        obtain ⟨hdnl, _⟩ := addressed6_static_dst_props (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val) (by simpa [wire_length] using h40) haddr
        exact ⟨h.destination, by simp [echoReplySource6, hsrc_nz, hsrc_nl, hmd], hown_dst hmd,
          by rw [multicast6_natBytes _ (u128_lt _)] at hmd; exact hmd, by rw [hdst]; exact hdnl, fun hc => (by cases hc), fun _ => rfl⟩
      | true =>
        cases found with
        | none => exact absurd ⟨hmd, rfl⟩ hnone
        | some own =>
          obtain ⟨e, entry, heq⟩ := hfrom_held own rfl
          obtain ⟨hgroup, hzero, hone⟩ := hinv.held6_unicast entry
          refine ⟨own, by simp [echoReplySource6, hsrc_nz, hsrc_nl, hmd], ?_, ?_, by rw [heq]; exact hone,
            fun _ => by rw [heq]; exact hzero, fun hc => by cases hc⟩
          · change ((hostOf c e4 e6 g4 g6).own6 (natBytes 16 own.val) || taken.names6 (natBytes 16 own.val)) = true
            rw [Bool.or_eq_true, hostOf_own6, List.any_eq_true]
            exact Or.inl ⟨e, entry, by rw [heq]; exact beq_self_eq_true _⟩
          · rw [heq]; simpa [v6IsMulticast] using hgroup
    have hm8 : 8 ≤ m.length := by
      have hmean' := hmean; unfold icmp6Meaning at hmean'
      by_cases htr : m.length < (if icmp6IsKnown (icmpType m) then 8 else 4)
      · rw [v6_if_t htr] at hmean'; cases hmean'
      have h128 : icmpType m = 128 := by
        rw [v6_if_f htr] at hmean'
        by_cases h1 : icmpType m = 1; · rw [v6_if_t h1] at hmean'; cases hmean'
        rw [v6_if_f h1] at hmean'
        by_cases h2 : icmpType m = 2; · rw [v6_if_t h2] at hmean'; cases hmean'
        rw [v6_if_f h2] at hmean'
        by_cases h3 : icmpType m = 3; · rw [v6_if_t h3] at hmean'; cases hmean'
        rw [v6_if_f h3] at hmean'
        by_cases h4 : icmpType m = 4; · rw [v6_if_t h4] at hmean'; cases hmean'
        rw [v6_if_f h4] at hmean'
        by_cases h128 : icmpType m = 128; · exact h128
        rw [v6_if_f h128] at hmean'
        by_cases h129 : icmpType m = 129; · rw [v6_if_t h129] at hmean'; cases hmean'
        rw [v6_if_f h129] at hmean'
        by_cases hlt : icmpType m < 128
        · rw [v6_if_t hlt] at hmean'; cases hmean'
        · rw [v6_if_f hlt] at hmean'; cases hmean'
      rw [h128] at htr; simp [icmp6IsKnown] at htr; omega
    have hm_len : m.length = h.end.val - at_.val := by
      have hpl : p.val.length = p.length := rfl
      simp only [m, slice, List.length_take, List.length_drop, wire_length, hpl, ← hlim]; omega
    let emp : Slice U8 := Array.to_slice (Std.Array.empty U8)
    have hemp_v : emp.val = [] := rfl
    obtain ⟨r6_pm, hr6, hr6v⟩ := payload_max6_at_evolved hinv s.host.now (fun _ => aged) h.source
      (natBytes 16 own.val) 0
    have hr6_s : Host.payload_max6 mem s.host h.source = ok r6_pm := hr6
    obtain ⟨data, room, hdata_v, hdata_end, hroom_v, hanswered⟩ :=
      answers.2 hrun hr6_s (by omega) hend_le
    have hdata_w : wire data.val = m.drop 8 := by
      rw [hdata_v]; simp only [m, slice, List.slice, ← hlim]
      unfold wire; rw [List.map_take, List.map_drop, List.drop_take, List.drop_drop]; congr 1
    have hdata_len : data.length = (m.drop 8).length := by rw [← hdata_w, wire_length]
    have hr6_lo : 536 ≤ r6_pm.val := by
      have hlo := (hostOf_mtu4_ge_576 hinv.cfgOk).1
      have hb := hinv.paths.fitsCurrentLink6 (k := ⟨true, natBytes 16 own.val,
        natBytes 16 h.source.val, 0⟩) rfl (n := 576) (by omega)
        hinv.pmax.mtu6_floor hinv.pmax.mtu6_le
      omega
    have hroom_le : room.val + 48 ≤ c.mtu.val := by have cap := hinv.pmax.mtu6_le; omega
    obtain ⟨h', owe, hsend_ok, hcore', hlim_eq, hr4', hr6', hl6u', howes', hcnt', hsz', hroute, hpost⟩ :=
      v6_send_evolved_3 s q hinv h.source own (.V6EchoReply req)
        (.echoReply 0 req.identifier.bv req.sequence.bv (wire data.val)) data emp emp room hroom_le
        (by simp [hemp_v])
    let sg6 := selectRoute6 r6 h.source s.host.now
    let c' := { c with gateway6 := sg6.getD c.gateway6 }
    have hcfg_eq : (hostConfigTaking (hostOf c' e4 e6 g4 g6) taken) = hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) none sg6 :=
      congrArg (hostConfigTaking · taken)
        (hostConfigWithStatic_v6_eq c e4 e6 g4 g6 sg6 (fun gw hgw => (hroute gw hgw).1))
    have hcfg6_eq : q.cfg6 (hostConfigTaking (hostOf c' e4 e6 g4 g6) taken) = q.cfg6 (hostConfigWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) none sg6) := by
      rw [hcfg_eq]
    have hsendLim_eq : ∀ k, q.paths.sendLimit (q.cfg6 (hostConfigTaking (hostOf c' e4 e6 g4 g6) taken)) k =
        q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) k := fun _ => rfl
    have hmtu6_eq : (q.cfg6 (hostConfigTaking (hostOf c' e4 e6 g4 g6) taken)).mtu6 = (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 := by
      simp [Whole.State.cfg6, hostConfigTaking, HostConfig.withLinkMtu6, hostOf, RfcFormIpReading.ipHostOf, c']
    have hecho_ok : v6.echo mem s.host h at_ req p = ok h' := hanswered h' hsend_ok
    have hreply_lim : ∀ out : Bytes, 40 ≤ out.length → v6Src out = own.val →
        v6Dst out = h.source.val → trafficClass6 out = 0 →
        min (q.cfg6 (hostConfigTaking (hostOf c' e4 e6 g4 g6) taken)).mtu6 (q.paths.sendLimit (q.cfg6 (hostConfigTaking (hostOf c' e4 e6 g4 g6) taken)) (Whole.key6 out)) =
          r6_pm.val + 40 := by
      intro out h40o hso hdo htco
      rw [hmtu6_eq, hsendLim_eq]
      have hkey : Whole.key6 out = ⟨true, natBytes 16 own.val, natBytes 16 h.source.val, 0⟩ := by
        unfold Whole.key6; rw [source6_eq out h40o, destination6_eq out h40o, hso, hdo, htco]
      rw [hkey, hr6v]
      apply (Nat.min_eq_right ?_).symm
      have cap := hinv.pmax.mtu6_le; have ceiling := (hostOf_mtu4_ge_576 hinv.cfgOk).2; omega
    have hsrc_nm : v6IsMulticast src6.toNat = false := by
      have hns := haddr.fields.src_not_multicast
      rw [source6_eq (wire p.val) (by simpa [wire_length] using h40), ← hsrc, multicast6_natBytes _ (u128_lt _)] at hns
      rw [← hsrc_bv]; exact hns
    have hbv16 : ∀ u : U16, BitVec.ofNat 16 u.val = u.bv := fun u => BitVec.eq_of_toNat_eq (by simp)
    have hmk_reply_for : ∀ (out_b : Bytes) (pk : Ipv6Packet) (off : Nat),
        v6Src out_b = own.val → v6Dst out_b = h.source.val →
        Ipv6Encodes (protocolConfig6 (hostConfigTaking (hostOf c' e4 e6 g4 g6) taken)) pk out_b →
        pk.header.src = own.bv → pk.header.dst = h.source.bv →
        pk.tail = .upper nhIcmpv6 off →
        Icmp6Encodes own.bv h.source.bv (.echoReply 0 req.identifier.bv req.sequence.bv (wire data.val)) pk.body →
        Icmp6EchoReplyFor (protocolConfig6 (hostConfigTaking (hostOf c' e4 e6 g4 g6) taken))
          (nodeAddresses (hostConfigTaking (hostOf c' e4 e6 g4 g6) taken)) src6 dst6 m out_b false := by
      intro out_b pk off hfs hfd henc hps hpd hpt hbi
      have hmay : Ipv6NodeMaySend (nodeAddresses (hostConfigTaking (hostOf c' e4 e6 g4 g6) taken)) true pk.header := by
        unfold Ipv6NodeMaySend; dsimp only; rw [hps, hpd]
        refine ⟨Or.inl hheld, hown_nm,
          (by intro e; exact hsrc_nz (UScalar.eq_of_val_eq e)),
          (by rintro ⟨hm, _⟩; rw [hsrc_bv] at hm; rw [hsrc_nm] at hm; cases hm),
          fun _ => ⟨hown_nl, fun e => hsrc_nl (UScalar.eq_of_val_eq e)⟩⟩
      refine Icmp6EchoReplyForFields.spec (c := code) (id := req.identifier.bv) (sq := req.sequence.bv)
        (data := m.drop 8)
        { src_specified := by rw [← hsrc_bv]; exact fun e => hsrc_nz (UScalar.eq_of_val_eq e),
          src_not_multicast := hsrc_nm,
          src_not_loopback := fun _ => by rw [← hsrc_bv]; exact fun e => hsrc_nl (UScalar.eq_of_val_eq e),
          request := by simpa [hbv16] using hmean, reply_encodes := ?reply, dst_eq := ?dst,
          src_for_group := ?group, src_for_unicast := ?unicast }
      case reply =>
        refine ⟨pk, off, henc, hmay, hpt, ?_⟩
        have hs_eq : BitVec.ofNat 128 (v6Src out_b) = own.bv :=
          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, hfs, Nat.mod_eq_of_lt (u128_lt _)]; rfl)
        rw [hs_eq, ← hsrc_bv, ← hdata_w]; exact hbi
      case dst =>
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, hfd, ← hsrc_bv, show h.source.bv.toNat = h.source.val from rfl, Nat.mod_eq_of_lt (u128_lt _)]
      case group =>
        have hs_eq : BitVec.ofNat 128 (v6Src out_b) = own.bv :=
          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, hfs, Nat.mod_eq_of_lt (u128_lt _)]; rfl)
        intro src hto
        have hmd : multicast6 (natBytes 16 h.destination.val) = true := by
          rcases hto with hmc | hany
          · rw [hdst_mc_iff]; exact hmc
          · simp [nodeAddresses, hostConfigTaking, hostOf, RfcFormIpReading.ipHostOf] at hany
        rw [show src = own.bv from hs_eq]
        exact ⟨hheld, hheld, by simp [nodeAddresses, hostConfigTaking, hostOf, RfcFormIpReading.ipHostOf], hown_nz hmd, hown_nm⟩
      case unicast =>
        intro _ hnot
        have hto := hsame (by rw [hdst_mc_iff]; exact Bool.eq_false_iff.mpr fun hc => hnot (Or.inl hc))
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, hfs, ← hdst_bv, hto, Nat.mod_eq_of_lt (u128_lt _)]; rfl
    have hlimNow' : h'.limit.last.val ≤ h'.now.val := by rw [hlim_eq, hcore'.now_eq]; exact hinv.limitLeNow
    cases owe with
    | none =>
      have hemp_l : emp.length = 0 := rfl
      simp only [hemp_l, Nat.add_zero] at hpost
      have hpay_u : 8 + data.length ≤ Usize.max := Nat.le_trans (by omega) (usize_le_max h.end)
      have hpay_32 : 16 + data.length < 2 ^ 32 := by
        have h32 : U32.max < 2 ^ 32 := by scalar_tac
        omega
      have hinv' := ipEvolvedInv_of_hostSameCore hinv h' hcore' hr4' hr6' hl6u' rfl
        (by simpa using howes') hcnt' hsz' hinv.owedWire (by rw [hlim_eq]; exact hinv.limit) hlimNow'
      rcases hpost with hgt1232 | hnh_n | hfull
      · obtain ⟨out_w, pk_w, off_w, hbuilt⟩ :=
          v6_build_echo_reply_witness c'.hop_limit h.source own req data hpay_u hpay_32
        have hrf := hmk_reply_for out_w pk_w off_w hbuilt.source hbuilt.destination (hbuilt.encodes _)
          hbuilt.pk_source hbuilt.pk_destination hbuilt.pk_tail hbuilt.icmp_encodes
        have hans : Answer6 (q.cfg6 (hostConfigTaking (hostOf c' e4 e6 g4 g6) taken)) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val (.reply out_w) [] q.sent6Frag q.paths hadFrag q.pmtu6Slots := by
          refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_,
            ⟨Or.inr ⟨rfl, rfl, Or.inr ⟨rfl, ?_⟩⟩, rfl⟩⟩,
            fun ⟨er, her⟩ => absurd her (hno_err er)⟩
          · unfold Icmp6AllowedAction Icmp6MessageAction
            simp only [show icmp6NdNoFragmentType (icmpType (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val))) = false from hnd_f,
              Bool.false_eq_true, and_false, ↓reduceIte]
            exact ⟨hmean, Or.inl ⟨out_w, rfl, hrf⟩⟩
          · have := hbuilt.length_ge
            rw [hreply_lim out_w (by omega) hbuilt.source hbuilt.destination hbuilt.traffic_class]; omega
        exact ⟨h', {
          echo_ok := hecho_ok, core := hcore', routes4 := hr4', routes6 := hr6', last6_until := hl6u', limit := hlim_eq
          outcome := Or.inl ⟨.reply out_w, [], sg6, {
            route_ok := fun gw hgw => ⟨h.source.bv, (hroute gw hgw).2⟩
            answer := hcfg6_eq ▸ hans
            owe_shape := Or.inl ⟨rfl, fun _ _ hc => by cases hc⟩, inv := by simpa using hinv' }⟩ }⟩
      · obtain ⟨out_w, pk_w, off_w, hbuilt⟩ :=
          v6_build_echo_reply_witness c'.hop_limit h.source own req data hpay_u hpay_32
        have hrf := hmk_reply_for out_w pk_w off_w hbuilt.source hbuilt.destination (hbuilt.encodes _)
          hbuilt.pk_source hbuilt.pk_destination hbuilt.pk_tail hbuilt.icmp_encodes
        have hnfh : ¬ ∃ hop, FirstHop (hostConfigTaking (hostOf c' e4 e6 g4 g6) taken) q.paths (Whole.key6 out_w) hop := by
          have hsg_none : sg6 = none := by
            cases hsg : sg6 with
            | none => rfl
            | some gw =>
              have hne := (hroute gw hsg).1
              have hhop_g : hop6Of gw e6 h.source = none := by
                have hsg' : selectRoute6 r6 h.source s.host.now = some gw := hsg
                simpa only [c', hsg', Option.getD_some] using hnh_n
              unfold hop6Of at hhop_g; split_ifs at hhop_g
          have hc'_eq : c' = c := by simp [c', hsg_none]
          have := hbuilt.length_ge
          have hkey_w : Whole.key6 out_w = ⟨true, natBytes 16 own.val, natBytes 16 h.source.val, 0⟩ := by
            unfold Whole.key6; rw [source6_eq out_w (by omega), destination6_eq out_w (by omega),
              hbuilt.source, hbuilt.destination, hbuilt.traffic_class]
          rw [hkey_w]
          simp only [firstHop6_taking (k := ⟨true, _, _, _⟩) rfl]
          have hpaths' : ConfiguredPaths c' (redirOf s.host) q.paths := hc'_eq ▸ hinv.paths
          have hfh := hpaths'.firstHop6 e4 e6 g4 g6 (natBytes 16 own.val) h.source 0
          change hop6Of c'.gateway6 e6 h.source = none at hnh_n
          rw [hnh_n] at hfh; exact hfh
        have hans : Answer6 (q.cfg6 (hostConfigTaking (hostOf c' e4 e6 g4 g6) taken)) ipChoices now.val q.paths q.sent6 q.sent6Frag
            (wire p.val) at_.val (.reply out_w) [] q.sent6Frag q.paths hadFrag q.pmtu6Slots := by
          refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_,
            ⟨Or.inr ⟨rfl, rfl, Or.inl (by simpa only [Whole.firstHop_cfg6] using hnfh)⟩, rfl⟩⟩,
            fun ⟨er, her⟩ => absurd her (hno_err er)⟩
          unfold Icmp6AllowedAction Icmp6MessageAction
          simp only [show icmp6NdNoFragmentType (icmpType (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val))) = false from hnd_f,
            Bool.false_eq_true, and_false, ↓reduceIte]
          exact ⟨hmean, Or.inl ⟨out_w, rfl, hrf⟩⟩
        exact ⟨h', {
          echo_ok := hecho_ok, core := hcore', routes4 := hr4', routes6 := hr6', last6_until := hl6u', limit := hlim_eq
          outcome := Or.inl ⟨.reply out_w, [], sg6, {
            route_ok := fun gw hgw => ⟨h.source.bv, (hroute gw hgw).2⟩
            answer := hcfg6_eq ▸ hans
            owe_shape := Or.inl ⟨rfl, fun _ _ hc => by cases hc⟩, inv := by simpa using hinv' }⟩ }⟩
      · exact ⟨h', {
          echo_ok := hecho_ok, core := hcore', routes4 := hr4', routes6 := hr6', last6_until := hl6u', limit := hlim_eq
          outcome := Or.inr ⟨hinv', hfull⟩ }⟩
    | some f =>
      have hsent := hpost
      obtain ⟨pk, hsentp⟩ := hsent.packet
      have hrf := hmk_reply_for f.bytes pk 40 hsent.src_eq hsent.dst_eq (hsentp.encodes _)
        hsentp.src_eq hsentp.dst_eq hsentp.tail_eq hsentp.body_encodes
      have hcar : Carries6Reply (hostConfigTaking (hostOf c' e4 e6 g4 g6) taken)
          (min (q.cfg6 (hostConfigTaking (hostOf c' e4 e6 g4 g6) taken)).mtu6 (q.paths.sendLimit (q.cfg6 (hostConfigTaking (hostOf c' e4 e6 g4 g6) taken)) (Whole.key6 f.bytes)))
          f.bytes [f] none := by
        left; refine ⟨rfl, f, rfl, rfl, ?_, by rw [hsent.tos_eq, hsent.traffic_class_eq]⟩
        have := hsent.length_eq; have := hsent.length_le
        rw [hreply_lim f.bytes (by omega) hsent.src_eq hsent.dst_eq hsent.traffic_class_eq]; omega
      have hans : Answer6 (q.cfg6 (hostConfigTaking (hostOf c' e4 e6 g4 g6) taken)) ipChoices now.val q.paths q.sent6 q.sent6Frag
          (wire p.val) at_.val (.reply f.bytes) [f] q.sent6Frag q.paths hadFrag q.pmtu6Slots := by
        refine ⟨fun _ => ⟨_, false, hmean, (fun h => by cases h), ?_,
          ⟨Or.inl ⟨none, hcar, by simp, (fun h => by cases h)⟩, rfl⟩⟩,
          fun ⟨er, her⟩ => absurd her (hno_err er)⟩
        unfold Icmp6AllowedAction Icmp6MessageAction
        simp only [show icmp6NdNoFragmentType (icmpType (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val))) = false from hnd_f,
          Bool.false_eq_true, and_false, ↓reduceIte]
        exact ⟨hmean, Or.inl ⟨f.bytes, rfl, hrf⟩⟩
      let q' : Whole.State := { q with owed := q.owed ++ [f] }
      have hinv' := ipEvolvedInv_of_hostSameCore (q' := q') hinv h' hcore' hr4' hr6' hl6u' rfl
        (by simpa [q'] using howes') hcnt' hsz'
        (fun g hg => by
          simp only [q', List.mem_append, List.mem_singleton] at hg
          rcases hg with hg | rfl
          · exact hinv.owedWire g hg
          · exact ⟨Nat.le_trans hsent.length_le hroom_le, hsent.tos_eq⟩)
        (by rw [hlim_eq]; exact hinv.limit) hlimNow'
      exact ⟨h', {
        echo_ok := hecho_ok, core := hcore', routes4 := hr4', routes6 := hr6', last6_until := hl6u', limit := hlim_eq
        outcome := Or.inl ⟨.reply f.bytes, [f], sg6, {
          route_ok := fun gw hgw => ⟨h.source.bv, (hroute gw hgw).2⟩
          answer := hcfg6_eq ▸ hans
          owe_shape := Or.inr ⟨f, rfl, rfl⟩, inv := hinv' }⟩ }⟩

/-- The same with nothing taken in. -/
theorem v6_echo_evolved
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    (s : StackDriven.IpState R MB) (q : Whole.State) (now : U64)
    (hinv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (aged : q.aged = s.host.now.val)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (req : fictionet_proto_ip.icmp.Echo) (p : Slice U8)
    (h40 : 40 ≤ p.length) (h40_at : 40 ≤ at_.val)
    (hle : at_.val ≤ h.end.val) (hend_le : h.end.val ≤ p.length) (hend32 : h.end.val ≤ U32.max)
    (hlim : h.end.val = limit6 (wire p.val))
    (hsrc : h.source.val = v6Src (wire p.val)) (hdst : h.destination.val = v6Dst (wire p.val))
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (hno_err : ∀ e, ¬ Icmp6HasError (addr6 (source6 (wire p.val))) (addr6 (destination6 (wire p.val)))
      (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)) e)
    {code : BitVec 8}
    (hmean : icmp6Meaning (slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)) =
      some (.echoRequest code (BitVec.ofNat 16 req.identifier.val) (BitVec.ofNat 16 req.sequence.val)
        ((slice (wire p.val) at_.val (limit6 (wire p.val) - at_.val)).drop 8)))
    (hadFrag : Bool) :
    ∃ h', V6EchoEvolvedPost c e4 e6 r4 r6 g4 g6 s q now h at_ req p hadFrag h' := by
  have law := @v6_echo_taking R MB c e4 e6 r4 r6 g4 g6 s q now {}
  simp only [hostConfigTaking_none] at law
  exact law hinv aged h at_ req p h40 h40_at hle hend_le hend32 hlim hsrc hdst haddr hno_err
    hmean hadFrag

end V6EchoEvolved

#print axioms v6_echo_taking
#print axioms v6_echo_evolved

end StackGlue.Poll
