import IpLayer.Lemmas.V4.Deliver.QuietIcmp4
import IpLayer.Lemmas.V4.Deliver.Transport4
import IpLayer.Inv.IpInv.FrameTactic
import IpLayer.Effect.V4.Echo
import IpLayer.Lemmas.Arrive.IpMoves
import IpLayer.Lemmas.FrontFitting
import IpLayer.Lemmas.Host.IsDirect4Loop
import IpLayer.Lemmas.Host.StaticRouteLifetime
import IpLayer.Lemmas.V4.Deliver.HandleRedirect
import IpLayer.Lemmas.MessageLost
import IpLayer.Lemmas.V4.Echo.EchoRequest
import IpLayer.Lemmas.V4.Echo.Unanswered4

/-! # IP layer proofs: V4 Deliver (`v4.deliver`)

This file: `v4_deliver_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReroute IpLayerRedirect
open IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- Unconditional IPv4 whole-datagram delivery (`v4.deliver`): non-ICMP transport
datagrams and ICMP errors ALWAYS refine `Whole.Step.recv4`/`Whole.Step.icmp4`
(never bailing out on `icmp.len > 0`), and so does a Redirect. An Echo Request first settles the
owed queue when the reply ring is full (`Host.settle_owed`: the outgrown head
messages are dropped, each an `outTooBig` at `t`), and its reply is sized by the
estimates aged to `t`; only it can
hit the bail-out disjunct, when a message that fits is still owed (Form 2
`controlOnly`), or lose its reply to a memory that refuses the octets (`refused`). -/
theorem v4_deliver_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (now : U64) (t : Nat) (ht : t = max (min now.val (U64.max - 1)) s.host.now.val)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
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
        settle := ⟨[], q, s.host, {
          before := IpLayerFrontFitting.settlePre_nil hinv
          now_ticked := absurd rfl
          outcome := .inl ⟨.icmp4 t (wire p.val) (castOf link) out act [], q, {
            step := .inl step
            ids := .silent rfl (IpLayerId4.hostIds_idle (by rw [hhost1_eq]) (by rw [hhost1_eq]; exact heff_ge))
            below := rfl, above := rfl, down := rfl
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
          rerouted := hrer, inv := hinv', ident4_eq := hreply.ident4_eq, now_eq := by rw [hnow']; exact heffx',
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
        settle := ⟨[], q, s.host, {
          before := IpLayerFrontFitting.settlePre_nil hinv,
          now_ticked := absurd rfl,
          outcome := Or.inl ?_ }⟩ }⟩
      refine ⟨.icmp4 t (wire p.val) (castOf link) .none hR.act [], { q with paths := hR.paths, owed := hR.owed }, {
          step := .inl <| StepIcmp4Facts.step (paths := hR.paths) (owed' := hR.owed) {
            icmp_protocol := hp1v, accepted := ⟨hacc, allowed⟩, recv_icmp := hri_none (.inl ht5),
            answer := hans, rerouted := hrer,
            state_eq := by simp [RfcFormIpReading.ipHostChoices] },
          ids := .silent rfl (IpLayerId4.hostIds_idle hR.ident4_eq (by rw [hnow']; exact Nat.le_max_right _ _)),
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
    have octets := IpLayerWireFacts.destination4_natBytes (wire p.val) (by have := hwf.1; omega) h.destination hdst
    have hloc_n := (local4_hostOf_iff c e4 e6 g4 g6 h.destination).mpr hloc_d
    have hloc_w : (hostOf c e4 e6 g4 g6).local4 (destination4 (wire p.val)) = true := by rw [← octets]; exact hloc_n
    obtain ⟨i2, i3, i5, i6, hi2, hi3, hi5, hi6, hmean_echo⟩ := echo_request (message := msg) (by rw [hmsg_w]; exact h8)
      (by rw [hmsg_w]; exact ht8)
    rw [hmsg_w] at hmean_echo
    have asked : EchoAsked (hostOf c e4 e6 g4 g6) e4 (wire p.val) (castOf link) h
        { identifier := core.num.U16.from_be_bytes (Array.make 2#usize [i2, i3])
          sequence := core.num.U16.from_be_bytes (Array.make 2#usize [i5, i6]) } :=
      ⟨hwf, hwh, hclean, haddr, allowed, hp1v, hhl, htl, hsrc, hdst, ⟨d_m, hdm, hdm_pay⟩, h8, hcv, ht8, ⟨_, hmean_echo⟩,
        hloc_n, .of_local hinv.cfgOk hloc_d⟩
    obtain ⟨most, longest, mostIs⟩ := (RoutedInv.of_ipInv hinv).longest_spec
    obtain ⟨len, lenIs⟩ := echo_octets p
    rw [hmsg_wlen] at lenIs
    have reply := echo_reply_length lenIs
    simp only [IpEffect.castOurs, ↓reduceIte, reply, longest, bind_ok] at hdeliv
    have accepts : ∀ {act : Icmp4Action} {owe : List StackBoundary.Frame} (left : Whole.State),
        Answer4 (hostOf c e4 e6 g4 g6) ipChoices t left.paths left.pmtu4 (emtu4Of (hostOf c e4 e6 g4 g6) left.reassembly_data4 - 20)
          (wire p.val) (castOf link) act owe left.paths →
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices left (.icmp4 t (wire p.val) (castOf link) .none act owe)
          { left with owed := left.owed ++ owe } := fun left answer =>
      StepIcmp4Facts.step (paths := left.paths) (owed' := left.owed) {
        icmp_protocol := hp1v, accepted := ⟨hacc, allowed⟩, recv_icmp := hri_none (.inr ht8)
        answer, rerouted := rerouted_refl _ _ _
        state_eq := by simp [RfcFormIpReading.ipHostChoices] }
    by_cases short : len <= most
    swap
    · -- No answer is owed for a request this long.
      obtain ⟨act, answer⟩ := (RoutedInv.of_ipInv hinv).echo4_unanswered (sel := none) (address := {})
        (by rw [hostConfigTaking_none]; exact asked) (by rw [hmsg_wlen]; scalar_tac) t
      rw [show hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none none) {} = hostOf c e4 e6 g4 g6 from
        hostConfigTaking_none _] at answer
      exact ⟨.Done, host1, {
        run := by rw [hdeliv, ite_eq_right short, htick4, bind_ok]
        not_refused := trivial
        settle := ⟨[], q, s.host, {
          before := IpLayerFrontFitting.settlePre_nil hinv
          now_ticked := absurd rfl
          outcome := .inl ⟨_, _, {
            step := .inl (accepts q answer)
            ids := .silent rfl (IpLayerId4.hostIds_idle (by rw [hhost1_eq]) (by rw [hhost1_eq]; exact heff_ge))
            below := rfl, above := rfl, up := rfl, down := rfl
            time := .inr ⟨rfl, hnow1_max⟩
            inv := by simpa using hinv1
            limit_last := by rw [hhost1_eq]
            sent4 := rfl
            errors6 := rfl }⟩ }⟩ }⟩
    rw [ite_eq_left short] at hdeliv
    have fits : len.val ≤ s.reasm.data_max.val + 40 := by scalar_tac
    -- From a host with a place for the reply (`s.host` itself, or the settled one), once the messages `gone` left.
    have answered : ∀ (hx₀ : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (qx : Whole.State) (gone : List StackBoundary.Frame),
        IpLayerFrontFitting.SettlePre mem c e4 e6 g4 g6 t s { s with host := hx₀ } q qx (gone.map (Whole.Ev.outTooBig t)) →
        Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) (gone.map (Whole.Ev.outTooBig t)) qx →
        qx = { q with owed := qx.owed } → IpInv mem c e4 e6 g4 g6 { s with host := hx₀ } qx →
        hx₀.icmp.len.val < hx₀.icmp.most.val → s.host.now.val ≤ hx₀.now.val → hx₀.now.val ≤ t →
        hx₀.limit.last = s.host.limit.last → hx₀.ident4 = s.host.ident4 →
        ∃ h' pre q0 h1, (do
            let (room, host1) ← (do
              let (room, ring) ← icmp.Icmp.make_room mem hx₀.icmp hx₀.icmp.kept len
              ok (room, { hx₀ with icmp := ring }))
            if room then IpEffect.echoAnswered mem now h msg p host1 else ok (fictionet_core.layer.Arrival.Done, host1)) =
              ok (.Done, h') ∧
          V4DeliverSettled mem c e4 e6 g4 g6 s q now t link p .Done h' pre q0 h1 := by
      intro hx₀ qx gone settledPre runs from_ inv₀ room lower upper limit counters
      have routed := RoutedInv.of_ipInv inv₀
      have place := routed.room_iff.mpr room
      obtain ⟨_, ring, _, asks, made⟩ := routed.asks_reply place fits
      have inv := inv₀.asked made
      simp only [asks, bind_ok, Std.uncurry_apply_pair]
      cases made with
      | @refused _ no same owes refused =>
        have lost : MessageLost mem (hostOf c e4 e6 g4 g6) hx₀ qx now t false len.val { hx₀ with icmp := ring } no hx₀.icmp qx [] :=
          { prefix_ := .unneeded, whole := nofun, same := rfl, asked := .refused same owes refused, free := fun _ => room }
        have ⟨asks, may⟩ := lost.asks (n := (wire p.val).length + 48) (by
          have := hwf.fields.total_le_len
          have := payload4_length hwf
          omega)
        exact ⟨{ hx₀ with icmp := ring }, _, qx, hx₀, rfl, {
          before := settledPre
          now_ticked := fun some_ => by
            obtain ⟨_, _, before⟩ := settledPre
            exact (before.now_eq some_).trans ht
          outcome := .inl ⟨.refused (.answer (.input (.ipv4 (wire p.val) (castOf link)))) no, _, {
            step := .inr ⟨_, _, rfl, refused.grows, ⟨hwh, hp1v, h8, hcv, ht8, hloc_w⟩, asks, may, rfl⟩
            ids := .still rfl
            below := rfl, above := rfl, up := rfl, down := rfl
            time := .inl ⟨rfl, rfl⟩
            inv
            limit_last := limit
            sent4 := (congrArg Whole.State.sent4 from_ :)
            errors6 := (congrArg Whole.State.errors6 from_ :) }⟩ }⟩
      | room same room =>
      rw [List.append_nil] at inv
      simp only [↓reduceIte]
      generalize hx_eq : ({ hx₀ with icmp := ring } : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) = hx at inv ⊢
      have lower : s.host.now.val ≤ hx.now.val := by rw [← hx_eq]; exact lower
      have upper : hx.now.val ≤ t := by rw [← hx_eq]; exact upper
      have limit : hx.limit.last = s.host.limit.last := by rw [← hx_eq]; exact limit
      have counters : hx.ident4 = s.host.ident4 := by rw [← hx_eq]; exact counters
      have room : HasRoom mem hx.icmp qx.owed (20 + (payload4 (wire p.val)).length) := by
        rw [← hx_eq, hmsg_wlen, ← lenIs]; exact room
      obtain ⟨eff, _, tick⟩ := host_tick_val mem hx now
      have ticked := tick.run
      have value := tick.eff_val
      obtain rfl := tick.host_eq
      have clock : eff.val = t := by omega
      have below : hx.now.val < U64.max := inv.nowBelowMax
      have upto : hx.now.val ≤ eff.val := by omega
      -- The reply is sized at the ticked clock: the learned estimates are aged to it first.
      obtain ⟨_, qa, aged⟩ := IpLayerAge.ip_age (ipInv_with_now inv eff upto (by omega)) eff.val
        (inv.agedLe.trans upto) le_rfl
      have same := aged.state_eq
      obtain ⟨h', echoed⟩ := v4_echo_spec aged.inv (by rw [same]; exact place) aged.aged_eq asked (by rw [same]; exact room) t
      have late : h'.now.val = max (min now.val (U64.max - 1)) s.host.now.val := by
        rw [echoed.now_kept, ← ht]; exact clock
      obtain ⟨act, owe, answer, ids, left⟩ := echoed.answered
      refine ⟨h', _, qa, { hx with now := eff }, ?_, {
        before := IpLayerFrontFitting.settlePre_aged runs from_ aged.step
          ⟨aged.below_nil, aged.above_nil, aged.up_nil, aged.down_nil, clock ▸ aged.time_eq⟩ (clock ▸ same) aged.inv
          aged.silent4 limit counters clock
        now_ticked := fun _ => late
        outcome := .inl ⟨.icmp4 t (wire p.val) (castOf link) .none act owe, { qa with owed := qa.owed ++ owe }, {
          step := .inl (accepts qa answer)
          ids, below := rfl, above := rfl, up := rfl, down := rfl
          time := .inr ⟨rfl, late⟩
          inv := left
          limit_last := echoed.limit_last.trans limit
          sent4 := (congrArg Whole.State.sent4 same :).trans (congrArg Whole.State.sent4 from_ :)
          errors6 := (congrArg Whole.State.errors6 same :).trans (congrArg Whole.State.errors6 from_ :) }⟩ }⟩
      refine (htick_bindx hx eff _ ticked inv.routes4Empty).trans ?_
      simp only [bind_ok, hi2, hi3, hi5, hi6, lift, echoed.run]
    by_cases hicmp_pos : s.host.icmp.len >= s.host.icmp.most
    · obtain ⟨settled⟩ :=
        IpLayerFrontFitting.settle_owed_drops_spec mem c e4 e6 g4 g6 s q now t hinv
      have places := IpEffect.place_for_answer_full hicmp_pos settled.run
      by_cases still : settled.ring.len >= settled.ring.most
      · rw [decide_eq_false (not_lt.mpr still)] at places
        refine ⟨.Done, _, {
          run := by rw [hdeliv, IpEffect.room_for_answer_unplaced places]; simp only [bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
          not_refused := trivial
          settle := ⟨_, settled.state, _, {
            before := settled.settlePre ht
            now_ticked := fun some_ => settled.now_eq fun none_ => some_ (by rw [none_]; rfl)
            outcome := .inr {
              arrival_done := rfl, host_eq := rfl, control := fun _ => ⟨hwh, hp1v, h8, hcv, ht8, hloc_w⟩
              owed_left := settled.full_owes still } }⟩ }⟩
      · rw [decide_eq_true (not_le.mp still)] at places
        have between : s.host.now.val ≤ settled.clock.val ∧ settled.clock.val ≤ t := by
          by_cases none_ : settled.drops = []
          · rw [settled.none_dropped none_]; omega
          · rw [settled.now_eq none_]; omega
        obtain ⟨h', pre, q0, h1, run, left⟩ := answered _ settled.state settled.drops (settled.settlePre ht) settled.settled.runs
          settled.settled.stateEq settled.inv (Nat.lt_of_not_le still) between.1 between.2 rfl rfl
        exact ⟨.Done, h', by rw [hdeliv, IpEffect.room_for_answer_placed places]; exact run, trivial, pre, q0, h1, left⟩
    · obtain ⟨h', pre, q0, h1, run, left⟩ := answered s.host q [] (IpLayerFrontFitting.settlePre_nil hinv) (.nil rfl) rfl hinv
        (Nat.lt_of_not_le hicmp_pos) le_rfl (by omega) rfl rfl
      exact ⟨.Done, h', by
        rw [hdeliv, IpEffect.room_for_answer_placed (IpEffect.place_for_answer_free (not_le.mp hicmp_pos))]; exact run,
        trivial, pre, q0, h1, left⟩
  · -- A datagram for a transport
    obtain ⟨dg, _, run, step, read, some_, version, -⟩ := deliver_transport4 (now := now) q hot hp1 hwh hcast_ne hcast_acq
      ⟨_, hinv.cfgOk⟩ (fun _ => ⟨s4, hs4, hs4le, hs4eq⟩) haddr hours hbc
    refine ⟨.Up (.Upward (.Transport h.protocol dg)), s.host, {
      run := run,
      not_refused := trivial,
      settle := ⟨[], q, s.host, {
        before := IpLayerFrontFitting.settlePre_nil hinv,
        now_ticked := absurd rfl,
        outcome := Or.inl ⟨_, q, {
          step := .inl step,
          ids := .still rfl,
          below := rfl,
          above := rfl,
          up := ⟨_, rfl, read, fun _ _ heq => by
            injection heq with heq; injection heq with _ heq; subst heq
            exact ⟨some_, version⟩⟩,
          down := rfl,
          time := Or.inl ⟨rfl, rfl⟩,
          inv := hinv,
          limit_last := rfl,
          sent4 := rfl,
          errors6 := rfl }⟩ }⟩ }⟩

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
    (host_tick_moves (by assumption)).1, answer_room_moves (by assumption)]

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
