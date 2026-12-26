import IpLayer.Lemmas.V4.Deliver.QuietIcmp4
import IpLayer.Inv.IpInv.FrameTactic
import IpLayer.Effect.V4.Echo
import IpLayer.Lemmas.Arrive.IpMoves
import IpLayer.Lemmas.FrontFitting
import IpLayer.Lemmas.Host.IsDirect4Loop
import IpLayer.Lemmas.Host.StaticRouteLifetime
import IpLayer.Lemmas.V4.Deliver.HandleRedirect

/-! # IP layer proofs: V4 Deliver (`v4.deliver`)

This file: `v4_deliver_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReroute IpLayerRedirect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- Unconditional IPv4 whole-datagram delivery (`v4.deliver`): non-ICMP transport
datagrams and ICMP errors ALWAYS refine `Whole.Step.recv4`/`Whole.Step.icmp4`
(never bailing out on `icmp.len > 0`), and so does a Redirect. An Echo Request first settles the
owed queue when the reply ring is full (`Host.settle_owed`: the outgrown head
messages are dropped, `ds`, each an `outTooBig` at `t`); only it can then
hit the bail-out disjunct, when a message that fits is still owed (Form 2
`controlOnly`). -/
theorem v4_deliver_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (now : U64) (t : Nat) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv4.Header) (cast : v4.Cast4)
    (hot : v4.taken_ingress p = ok (some h))
    (hwf : WellFormed4 (wire p.val)) (hclean : Clean4 (wire p.val))
    (hwh : Whole4 (wire p.val))
    (hmean_ex : ∃ d, ipv4Meaning (wire p.val) = some d ∧ d.payload = payload4 (wire p.val))
    (hhl : h.header_len.val = v4HeaderLen (wire p.val))
    (htl : h.total_len.val = v4TotalLength (wire p.val))
    (hpr : h.protocol.val = v4Protocol (wire p.val))
    (hsrc : h.source.val = v4Src (wire p.val))
    (hdst : h.destination.val = v4Dst (wire p.val))
    (hcast_ne : cast ≠ .Not)
    (hcast_acq : cast ≠ .Acquiring)
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link))
    (hours : cast = .Ours ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) ∧ IsLocal4 e4 h.destination ∧ link ≠ .Broadcast)
    (hbc : cast = .Broadcast ↔ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) ∧ IsBcast4 e4 h.destination ∧ ¬ IsLocal4 e4 h.destination)
    (hmc : cast = .Multicast ↔ V4MulticastArrival c e4 e6 g4 g6 link p h) :
    ∃ a h', V4DeliverPost mem c e4 e6 g4 g6 s q now t link p h cast a h' := by
  have allowed := taken_source_route_allowed hot
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  have hacc : Accepted4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) := ⟨hwf, hwh, haddr, hclean⟩
  have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
  have hlen : (wire p.val).length = p.length := by simp [Slice.length]
  by_cases hp1 : h.protocol = 1#u8
  · -- ICMPv4 path (`v4.icmp`)!
    have hp1v : v4Protocol (wire p.val) = 1 := by rw [← hpr, hp1]; rfl
    obtain ⟨eff, host1, htickPost⟩ := host_tick_val mem s.host now
    have htick := htickPost.run; have heff_val := htickPost.eff_val
    have hhost1_eq := htickPost.host_eq
    have heff_ge : s.host.now.val ≤ eff.val := by rw [heff_val]; exact Nat.le_max_left _ _
    have hnow1_max : host1.now.val = max (min now.val (U64.max - 1)) s.host.now.val := by
      rw [hhost1_eq, heff_val]; omega
    have hinv1 : IpInv mem c e4 e6 g4 g6 { s with host := host1 } q := by
      rw [hhost1_eq]; exact ipInv_with_now hinv eff heff_ge (by have := hinv.nowBelowMax; omega)
    have hr4z : host1.routes4_len = 0#usize := by rw [hhost1_eq]; exact hinv.routes4Empty
    -- The same tick from any host with no IPv4 routes (a settled one).
    have htick_bindx : ∀ (hx : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (effx : U64) {β : Type}
        (f : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Result β),
        Host.tick mem hx now = ok (effx, { hx with now := effx }) → hx.routes4_len = 0#usize →
        (do
          let (now1, host1') ← Host.tick mem hx now
          let host2 ← if host1'.routes4_len != 0#usize then Host.set_now mem host1' now1 else ok host1'
          f host2) = f { hx with now := effx } := by
      intro hx effx β f ht hr
      rw [ht, bind_ok]
      change ((if hx.routes4_len != 0#usize then Host.set_now mem { hx with now := effx } effx
        else ok { hx with now := effx }) >>= f) = _
      rw [hr]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
    have htick4 : IpEffect.ticked4 mem s.host now = ok host1 := by
      unfold IpEffect.ticked4
      rw [htick, bind_ok]
      change (if host1.routes4_len != 0#usize then _ else _) = _
      rw [hr4z]; rfl
    by_cases quiet : ChecksumVerifies (payload4 (wire p.val)) → 8 ≤ (payload4 (wire p.val)).length →
        byteAt (payload4 (wire p.val)) 0 ≠ 5 ∧ ¬ (byteAt (payload4 (wire p.val)) 0 = 8 ∧ cast = .Ours)
    · obtain ⟨a, out, act, run, step, told⟩ := deliver_quiet4 q t hot hp1 hwh hcast_ne hcast_acq ⟨_, hinv.cfgOk⟩
        (fun _ => hinv1.addr4) haddr hours hbc hmc htick4 quiet
      refine ⟨a, host1, {
        run
        not_refused := by rcases told with ⟨rfl, -⟩ | ⟨_, rfl, -⟩ <;> trivial
        settle := ⟨[], q, {
          runs := .nil rfl
          q0_eq := rfl
          now_ticked := absurd rfl
          host := ⟨s.host, { inv := hinv, limit_last := rfl, none_dropped := fun _ => rfl, now_eq := absurd rfl }⟩
          outcome := .inl ⟨.icmp4 t (wire p.val) (castOf link) out act [], q, {
            step, below := rfl, above := rfl, down := rfl
            up := by
              rcases told with ⟨rfl, rfl⟩ | ⟨u, rfl, reads, _, _, error⟩
              · rfl
              · refine ⟨.upward out, ?_, reads, by rw [error]; nofun⟩
                cases out <;> first | rfl | (rw [error] at reads; exact reads.elim)
            time := .inr ⟨rfl, hnow1_max⟩
            inv := hinv1
            limit_last := by rw [hhost1_eq]
            sent4 := rfl
            errors6 := rfl }⟩ }⟩ }⟩
    simp only [not_forall] at quiet
    obtain ⟨hcv, h8, asks⟩ := quiet
    obtain ⟨msg, csum, is, hmsg_w, good⟩ := icmp_datagram hot hp1
    have hmsg_wlen : (payload4 (wire p.val)).length = msg.length := by rw [← hmsg_w, wire_length]
    have h8m : 8 ≤ msg.length := by omega
    obtain ⟨kind, hkind_op, hbt0⟩ := message_type (message := msg) (by rw [hmsg_w]; exact h8)
    rw [hmsg_w] at hbt0
    obtain ⟨d_m, hdm, hdm_pay⟩ := hmean_ex
    have hri_none (ask : byteAt (payload4 (wire p.val)) 0 = 5 ∨ byteAt (payload4 (wire p.val)) 0 = 8) :
        RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) .none := by
      refine RecvIcmp4QuotedFields.none_of fun hq => ?_
      have heq4 := hq.error_quote
      rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at heq4; cases heq4
    have hdeliv := IpEffect.deliver_icmp_eq mem s.host now { cast, link } is
    rw [ite_eq_right (by simp [good.mpr hcv, show ¬ (Slice.len msg < 8#usize) by change ¬ msg.length < 8; omega]),
      hkind_op, bind_ok] at hdeliv
    by_cases ht5 : byteAt (payload4 (wire p.val)) 0 = 5
    · have hk5 : kind = 5#u8 := UScalar.eq_of_val_eq (hbt0.symm.trans ht5)
      have hredir_from : ∀ (hx : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (qx : Whole.State),
          IpInv mem c e4 e6 g4 g6 { s with host := hx } qx →
          s.host.now.val ≤ hx.now.val → hx.now.val ≤ max (min now.val (U64.max - 1)) s.host.now.val →
          ∃ h', Nonempty (RedirectAnswered mem c e4 e6 g4 g6 s now t link p qx hx h'
            (IpEffect.redirectFollowed mem now h msg hx = ok (.Done, h'))) := by
        intro hx qx hinvx hge hle
        obtain ⟨effx, hx1, htickPost⟩ := host_tick_val mem hx now
        have htickx := htickPost.run; have heffx := htickPost.eff_val
        have hhx1 := htickPost.host_eq
        subst hhx1
        have heffx' : effx.val = max (min now.val (U64.max - 1)) s.host.now.val := by rw [heffx]; omega
        have hinvx1 : IpInv mem c e4 e6 g4 g6 { s with host := { hx with now := effx } } qx :=
          ipInv_with_now hinvx effx (by rw [heffx]; exact Nat.le_max_left _ _)
            (by have : hx.now.val < U64.max := hinvx.nowBelowMax; omega)
        obtain ⟨h', hred⟩ :=
          handle_redirect_spec mem c e4 e6 g4 g6 { s with host := { hx with now := effx } } qx hinvx1
            (wire p.val) hwf hwh hclean hp1v (castOf link) haddr d_m hdm hdm_pay
            h.source hsrc msg hmsg_w h8m hcv ht5 t
        have hred_run := hred.run
        have hred_res := hred.reply
        obtain ⟨act, st', owed', hreply⟩ := hred_res
        have hans := hreply.answer
        have hrer := hreply.rerouted
        have hinv' := hreply.inv
        have hlim' := hreply.limit_last
        have hnow' := hreply.now_kept
        refine ⟨h', ⟨{
          act := act, paths := st', owed := owed', run := ?_, answer := hans,
          rerouted := hrer, inv := hinv', now_eq := by rw [hnow']; exact heffx',
          limit_last := hlim' }⟩⟩
        refine (htick_bindx hx effx _ htickx hinvx.routes4Empty).trans ?_
        simp only [hred_run, bind_ok]
      obtain ⟨h', ⟨hR⟩⟩ :=
        hredir_from s.host q hinv (le_refl _) (Nat.le_max_right _ _)
      have hk := hR.run; have hans := hR.answer; have hrer := hR.rerouted
      have hinv' := hR.inv; have hnow' := hR.now_eq; have hlim' := hR.limit_last
      have hdeliv_ok : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (.Done, h') := by
        rw [hdeliv, hk5]
        exact hk
      refine ⟨.Done, h', {
        run := hdeliv_ok,
        not_refused := trivial,
        settle := ⟨[], q, {
          runs := .nil rfl,
          q0_eq := rfl,
          now_ticked := (fun h => absurd rfl h),
          host := ⟨s.host, {
              inv := hinv, limit_last := rfl,
              none_dropped := (fun _ => rfl),
              now_eq := (fun h => absurd rfl h) }⟩,
          outcome := Or.inl ?_ }⟩ }⟩
      refine ⟨.icmp4 t (wire p.val) (castOf link) .none hR.act [], { q with paths := hR.paths, owed := hR.owed }, {
          step := StepIcmp4Facts.step (paths := hR.paths) (owed' := hR.owed) {
            icmp_protocol := hp1v, accepted := ⟨hacc, allowed⟩, recv_icmp := hri_none (.inl ht5),
            answer := hans, rerouted := hrer,
            state_eq := by simp [RfcFormIpReading.ipHostChoices] },
          below := rfl,
          above := rfl,
          up := rfl,
          down := rfl,
          time := Or.inr ⟨rfl, hnow'⟩,
          inv := hinv',
          limit_last := hlim',
          sent4 := rfl,
          errors6 := rfl }⟩
    obtain ⟨ht8, hcast_ours⟩ : byteAt (payload4 (wire p.val)) 0 = 8 ∧ cast = .Ours :=
      by_contra fun no => asks ⟨ht5, no⟩
    have hk8 : kind = 8#u8 := UScalar.eq_of_val_eq (hbt0.symm.trans ht8)
    subst hk8 hcast_ours
    obtain ⟨_, hloc_d, _⟩ := hours.mp rfl
    have hloc_w : (hostOf c e4 e6 g4 g6).local4 (destination4 (wire p.val)) = true := by
      have := hwf.1
      rw [← IpLayerWireFacts.destination4_natBytes (wire p.val) (by omega) h.destination hdst, local4_hostOf_iff]
      exact hloc_d
    obtain ⟨i2, hi2, hi2v⟩ := slice_idx_ok msg 4#usize 4 rfl (by omega)
    obtain ⟨i3, hi3, hi3v⟩ := slice_idx_ok msg 5#usize 5 rfl (by omega)
    obtain ⟨i5, hi5, hi5v⟩ := slice_idx_ok msg 6#usize 6 rfl (by omega)
    obtain ⟨i6, hi6, hi6v⟩ := slice_idx_ok msg 7#usize 7 rfl (by omega)
    let idU : U16 := core.num.U16.from_be_bytes (Array.make 2#usize [i2, i3])
    let sqU : U16 := core.num.U16.from_be_bytes (Array.make 2#usize [i5, i6])
    have hid_eq : idU.bv = BitVec.ofNat 16 (be16 (payload4 (wire p.val)) 4) := by
      apply BitVec.eq_of_toNat_eq; simp only [UScalar.bv_toNat, BitVec.toNat_ofNat]
      have hval : idU.val = i2.val * 256 + i3.val := by
        dsimp only [idU]; rw [CodecMeaning.u16_from_be_bytes, Array.make_val]
        simp [Wire.beNat]
      have hbe : be16 (payload4 (wire p.val)) 4 = i2.val * 256 + i3.val := by
        rw [← hmsg_w]; unfold be16 beNat byteAt wire
        simp [List.range_succ, hi2v, hi3v,
          List.getElem?_eq_getElem (show 4 < msg.val.length by simpa [Slice.length] using (show 4 < msg.length by omega)),
          List.getElem?_eq_getElem (show 5 < msg.val.length by simpa [Slice.length] using (show 5 < msg.length by omega))]
      rw [hval, hbe, Nat.mod_eq_of_lt (by have := u8_lt i2; have := u8_lt i3; omega)]
    have hsq_eq : sqU.bv = BitVec.ofNat 16 (be16 (payload4 (wire p.val)) 6) := by
      apply BitVec.eq_of_toNat_eq; simp only [UScalar.bv_toNat, BitVec.toNat_ofNat]
      have hval : sqU.val = i5.val * 256 + i6.val := by
        dsimp only [sqU]; rw [CodecMeaning.u16_from_be_bytes, Array.make_val]
        simp [Wire.beNat]
      have hbe : be16 (payload4 (wire p.val)) 6 = i5.val * 256 + i6.val := by
        rw [← hmsg_w]; unfold be16 beNat byteAt wire
        simp [List.range_succ, hi5v, hi6v,
          List.getElem?_eq_getElem (show 6 < msg.val.length by simpa [Slice.length] using (show 6 < msg.length by omega)),
          List.getElem?_eq_getElem (show 7 < msg.val.length by simpa [Slice.length] using (show 7 < msg.length by omega))]
      rw [hval, hbe, Nat.mod_eq_of_lt (by have := u8_lt i5; have := u8_lt i6; omega)]
    have hmean_echo : icmp4Meaning (payload4 (wire p.val)) =
        some (.echo (BitVec.ofNat 8 (byteAt (payload4 (wire p.val)) 1)) idU.bv sqU.bv
        ((payload4 (wire p.val)).drop 8)) := by
      unfold icmp4Meaning icmp4MinLength icmpType icmpCode
      rw [ht8, ← hid_eq, ← hsq_eq]
      simp [show ¬ (payload4 (wire p.val)).length < 8 by omega]
    -- From a host whose reply ring has room (`s.host` itself, or the settled one).
    have hecho_from : ∀ (hx : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (qx : Whole.State),
        IpInv mem c e4 e6 g4 g6 { s with host := hx } qx → hx.icmp.len.val < hx.icmp.count.val →
        hx.icmp.count = s.host.icmp.count →
        s.host.now.val ≤ hx.now.val → hx.now.val ≤ max (min now.val (U64.max - 1)) s.host.now.val →
        ∃ h' act owe, EchoAnswered mem c e4 e6 g4 g6 s now t link p qx hx h' act owe
          (IpEffect.echoAnswered mem now h msg p hx = ok (.Done, h')) := by
      intro hx qx hinvx hlenx hcntx hge hle
      obtain ⟨effx, hx1, htickPost⟩ := host_tick_val mem hx now
      have htickx := htickPost.run; have heffx := htickPost.eff_val
      have hhx1 := htickPost.host_eq
      subst hhx1
      have heffx' : effx.val = max (min now.val (U64.max - 1)) s.host.now.val := by rw [heffx]; omega
      have hinvx1 : IpInv mem c e4 e6 g4 g6 { s with host := { hx with now := effx } } qx :=
        ipInv_with_now hinvx effx (by rw [heffx]; exact Nat.le_max_left _ _)
          (by have : hx.now.val < U64.max := hinvx.nowBelowMax; omega)
      obtain ⟨h', hecho_post⟩ :=
        v4_echo_spec mem c e4 e6 g4 g6 { s with host := { hx with now := effx } } qx hinvx1
          h { identifier := idU, sequence := sqU } p
          (wire p.val) rfl hwf hwh hclean allowed hp1v (castOf link) haddr hloc_d
          hhl htl hsrc hdst d_m hdm hdm_pay h8 hcv ht8 hmean_echo t
      have hecho := hecho_post.run
      have hlim' := hecho_post.limit_last
      have hnow' := hecho_post.now_kept
      have hres := hecho_post.outcome
      rcases hres with ⟨hpos, _⟩ | ⟨act, owe, hans, hinv'⟩
      · exfalso
        have h1 : hx.icmp.len.val = hx.icmp.count.val := hpos
        omega
      · refine ⟨h', act, owe, {
          run := ?_, answer := hans, inv := hinv',
          now_eq := by rw [hnow']; exact heffx', limit_last := hlim' }⟩
        refine (htick_bindx hx effx _ htickx hinvx.routes4Empty).trans ?_
        simp only [bind_ok, hi2, hi3, hi5, hi6, lift, idU, sqU, hecho]
    by_cases hicmp_pos : s.host.icmp.len >= s.host.icmp.count
    · obtain ⟨settled⟩ :=
        IpLayerFrontFitting.settle_owed_drops_spec mem c e4 e6 g4 g6 s q now t hinv
      have hsettle := settled.run; have hft := settled.settled
      have hnnil := settled.none_dropped; have hncons := settled.now_eq
      have hinv0 := settled.inv
      have hdeliv_settle : v4.deliver mem s.host now h { cast := .Ours, link } p =
          (if settled.ring.len >= settled.ring.count then ok (fictionet_core.layer.Arrival.Done, { s.host with icmp := settled.ring, now := settled.clock })
           else IpEffect.echoAnswered mem now h msg p { s.host with icmp := settled.ring, now := settled.clock }) := by
        rw [hdeliv]
        simp only [IpEffect.castOurs, ↓reduceIte, bind_ok, hicmp_pos, hsettle]
      have hn_ge : s.host.now.val ≤ settled.clock.val := by
        by_cases hd : settled.drops = []
        · rw [hnnil hd]
        · rw [hncons hd]; exact Nat.le_max_right _ _
      have hn_le : settled.clock.val ≤ max (min now.val (U64.max - 1)) s.host.now.val := by
        by_cases hd : settled.drops = []
        · rw [hnnil hd]; exact Nat.le_max_right _ _
        · rw [hncons hd]
      have hq0 := hft.stateEq
      by_cases hpos1 : settled.ring.len >= settled.ring.count
      · refine ⟨.Done, { s.host with icmp := settled.ring, now := settled.clock }, {
          run := by rw [hdeliv_settle]; simp only [hpos1, ↓reduceIte],
          not_refused := trivial,
          settle := ⟨settled.drops, settled.state, {
            runs := hft.runs,
            q0_eq := hq0,
            now_ticked := hncons,
            host := ⟨{ s.host with icmp := settled.ring, now := settled.clock }, {
                inv := hinv0, limit_last := rfl,
                none_dropped := (fun hd => by rw [hft.same hd, hnnil hd]),
                now_eq := hncons }⟩,
            outcome := Or.inr {
                arrival_done := rfl, limit_last := rfl, control := fun _ => ⟨hwh, hp1v, h8, hcv, ht8, hloc_w⟩, owed_left := ?_,
                inv := hinv0, none_dropped := fun hd => by rw [hft.same hd, hnnil hd] } }⟩ }⟩
        have hcnt : settled.ring.count.val = s.host.icmp.count.val := by rw [hft.count]
        have hcnt_pos : 0 < s.host.icmp.count.val := hinv.owed.count_pos
        have hge : settled.ring.count.val ≤ settled.ring.len.val := hpos1
        exact settled.leftOwed (show 0 < settled.ring.len.val by omega)
      · have hlen0 : settled.ring.len.val < settled.ring.count.val := by
          have : ¬ (settled.ring.count.val ≤ settled.ring.len.val) := hpos1
          omega
        obtain ⟨h', act, owe, hE⟩ :=
          hecho_from { s.host with icmp := settled.ring, now := settled.clock } settled.state hinv0 hlen0 hft.count hn_ge hn_le
        have hk := hE.run; have hans := hE.answer; have hinv' := hE.inv
        have hnow' := hE.now_eq; have hlim' := hE.limit_last
        refine ⟨.Done, h', {
          run := by rw [hdeliv_settle]; simp only [hpos1, ↓reduceIte]; exact hk,
          not_refused := trivial,
          settle := ⟨settled.drops, settled.state, {
            runs := hft.runs,
            q0_eq := hq0,
            now_ticked := fun _ => hnow',
            host := ⟨{ s.host with icmp := settled.ring, now := settled.clock }, {
                inv := hinv0, limit_last := rfl,
                none_dropped := (fun hd => by rw [hft.same hd, hnnil hd]),
                now_eq := hncons }⟩,
            outcome := Or.inl ?_ }⟩ }⟩
        refine ⟨.icmp4 t (wire p.val) (castOf link) .none act owe, { settled.state with owed := settled.state.owed ++ owe }, {
            step := StepIcmp4Facts.step (paths := settled.state.paths) (owed' := settled.state.owed) {
              icmp_protocol := hp1v, accepted := ⟨hacc, allowed⟩, recv_icmp := hri_none (.inr ht8),
              answer := hans, rerouted := rerouted_refl _ _ _,
              state_eq := by simp [RfcFormIpReading.ipHostChoices] },
            below := rfl,
            above := rfl,
            up := rfl,
            down := rfl,
            time := Or.inr ⟨rfl, hnow'⟩,
            inv := hinv',
            limit_last := hlim',
            sent4 := by rw [hq0],
            errors6 := by rw [hq0] }⟩
    · have hicmp0 : s.host.icmp.len.val < s.host.icmp.count.val := by
        have : ¬ (s.host.icmp.count.val ≤ s.host.icmp.len.val) := hicmp_pos
        omega
      obtain ⟨h', act, owe, hE⟩ :=
        hecho_from s.host q hinv hicmp0 rfl (le_refl _) (Nat.le_max_right _ _)
      have hk := hE.run; have hans := hE.answer; have hinv' := hE.inv
      have hnow' := hE.now_eq; have hlim' := hE.limit_last
      have hdeliv_ok : v4.deliver mem s.host now h { cast := .Ours, link } p = ok (.Done, h') := by
        rw [hdeliv]
        simp only [IpEffect.castOurs, ↓reduceIte, bind_ok, hicmp_pos]
        exact hk
      refine ⟨.Done, h', {
        run := hdeliv_ok,
        not_refused := trivial,
        settle := ⟨[], q, {
          runs := .nil rfl,
          q0_eq := rfl,
          now_ticked := (fun h => absurd rfl h),
          host := ⟨s.host, {
              inv := hinv, limit_last := rfl,
              none_dropped := (fun _ => rfl),
              now_eq := (fun h => absurd rfl h) }⟩,
          outcome := Or.inl ?_ }⟩ }⟩
      refine ⟨.icmp4 t (wire p.val) (castOf link) .none act owe, { q with owed := q.owed ++ owe }, {
          step := StepIcmp4Facts.step (paths := q.paths) (owed' := q.owed) {
            icmp_protocol := hp1v, accepted := ⟨hacc, allowed⟩, recv_icmp := hri_none (.inr ht8),
            answer := hans, rerouted := rerouted_refl _ _ _,
            state_eq := by simp [RfcFormIpReading.ipHostChoices] },
          below := rfl,
          above := rfl,
          up := rfl,
          down := rfl,
          time := Or.inr ⟨rfl, hnow'⟩,
          inv := hinv',
          limit_last := hlim',
          sent4 := rfl,
          errors6 := rfl }⟩
  · -- Non-ICMPv4 transport delivery (`v4.datagram`): NEVER bails out on `icmp.len > 0`!
    have hp1v : v4Protocol (wire p.val) ≠ 1 := fun e => hp1 (UScalar.eq_of_val_eq (by rw [hpr, e]; rfl))
    obtain ⟨pkt, hpkt_op, hpkt_eq, _⟩ := ok_of_spec (show
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p
          { «end» := h.total_len } ⦃ sl => sl.val = p.val.slice 0 h.total_len.val ∧ sl.length = h.total_len.val ⦄ by
      step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
    have hpkt_w : wire pkt.val = datagram4 (wire p.val) := by
      rw [hpkt_eq, htl]; unfold datagram4; simp [List.slice, wire_take]
    obtain ⟨dg, hdgp⟩ :=
      datagram_spec mem c e4 e6 g4 g6 hinv.cfgOk s.host s4 hs4 hs4le hs4eq h cast link pkt
        (wire p.val) hwf hwh hp1v hpkt_w hhl htl hsrc hdst
        (by have taken := taken_ingress_spec p; rw [hot, WP.spec_ok] at taken; exact taken.1.tos_eq)
        hcast_ne hcast_acq haddr hours hbc
    have hdg := hdgp.run
    have hdg_pkt := hdgp.packet_eq
    obtain ⟨spec_d, ifaces, hrecv⟩ := hdgp.received
    have hsp_d := hrecv.spec_dest
    have hif_d := hrecv.interface_addresses
    have hrdg := hrecv.read
    have hdeliv_ok : v4.deliver mem s.host now h { cast := cast, link := link } p =
        ok (.Up (.Upward (.Transport h.protocol dg)), s.host) := by
      unfold v4.deliver; simp only [hicmp_n, hp1, ↓reduceIte, hpkt_op, bind_ok, hdg]
    refine ⟨.Up (.Upward (.Transport h.protocol dg)), s.host, {
      run := hdeliv_ok,
      not_refused := trivial,
      settle := ⟨[], q, {
        runs := .nil rfl,
        q0_eq := rfl,
        now_ticked := (fun h => absurd rfl h),
        host := ⟨s.host, {
            inv := hinv, limit_last := rfl,
            none_dropped := (fun _ => rfl),
            now_eq := (fun h => absurd rfl h) }⟩,
        outcome := Or.inl ?_ }⟩ }⟩
    refine ⟨.recv4 (wire p.val) (castOf link) (.transport (v4Protocol (wire p.val))
        (received4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) spec_d ifaces)), q, {
        step := ⟨Or.inl ⟨allowed, Or.inl (Recv4TransportFields.spec {
          accepted := hacc, protocol_eq := rfl, protocol_ne_icmp := hp1v,
          upper := by simp [hostOf, RfcFormIpReading.ipHostOf, hp1v], dest_spec := spec_d,
          interfaces := ifaces, spec_dest := hsp_d, interface_addresses := hif_d, received := rfl }),
        fun h => hp1v h.left, fun h => absurd hwh h.right.right.right⟩, rfl⟩,
        below := rfl,
        above := rfl,
        up := ⟨_, rfl, ⟨hpr, hrdg⟩, fun _ _ heq => by
        injection heq with heq; injection heq with _ heq; subst heq
        have htl20 : 20 ≤ v4TotalLength (wire p.val) := by
          have := hwf.fields.ihl_ge_5; have := hwf.fields.header_le_total; omega
        have hlen_dg : dg.packet.length = v4TotalLength (wire p.val) := by
          rw [hdg_pkt]; omega
        have hv4_dg : byteAt (wire dg.packet.val) 0 / 16 = 4 := by
          rw [hdg_pkt, hpkt_w]; unfold datagram4 byteAt; rw [List.getElem?_take_of_lt (by omega)]
          exact hwf.fields.version_4
        exact ⟨by omega, hv4_dg⟩⟩,
        down := rfl,
        time := Or.inl ⟨rfl, rfl⟩,
        inv := hinv,
        limit_last := rfl,
        sent4 := rfl,
        errors6 := rfl }⟩

end IpLayerV4

/-! ### What these calls may do to the host -/

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

theorem v4_icmp_moves {arrived : v4.Arrived} {d : Slice U8} {out}
    (ran : v4.icmp mem h now arrived d = ok out) :
    HostMoves now h out.2 (IpLayerTop.RedirectFrom (wire d.val) out.2 ∧ out.1 = .Done) := by
  have clocked : ∀ {a b : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {t : U64},
      (if a.routes4_len != 0#usize then Host.set_now mem a t else ok a) = ok b → HostMoves t a b := by
    intro a b t ran
    split at ran
    · exact host_set_now_moves ran
    · cases Library.ok_inj ran; exact .refl _
  walk ran out
  unfold v4.icmp
  answer_steps
  all_goals first
    | refine .trans ?_ ((v4_handle_redirect_moves (by assumption)).imp
        (⟨IpLayerTop.redirect_from ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ·, rfl⟩))
    | refine .learning ?_
  all_goals moves_back [.of_owed (v4_echo_owed ..) (by assumption),
    host_tick_then (by assumption) (clocked (by assumption)),
    host_tick_then (by assumption) (host_set_now_moves (by assumption)),
    (host_tick_moves (by assumption)).1, host_settle_owed_moves (by assumption)]

theorem v4_deliver_moves {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {hd : fictionet_proto_ip.ipv4.Header} {arrived : v4.Arrived} {d : Slice U8} {out}
    (ran : v4.deliver mem h now hd arrived d = ok out) :
    HostMoves now h out.2 (hd.protocol = v4.ICMP ∧ IpLayerTop.RedirectFrom (wire d.val) out.2 ∧ out.1 = .Done) := by
  walk ran out
  unfold v4.deliver
  answer_steps
  · exact fun _ ran => (v4_icmp_moves ran).imp (⟨‹_›, ·⟩)
  · exact .refl _

end IpLayerMoves
