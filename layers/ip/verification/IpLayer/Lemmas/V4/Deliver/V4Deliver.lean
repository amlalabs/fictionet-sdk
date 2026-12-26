import IpLayer.Lemmas.V4.Deliver.Answer4OfErrorKind
import IpLayer.Lemmas.V4.Deliver.V4DeliverAnswers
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
(never bailing out on `icmp.len > 0`). Echo Request first settles the owed
queue when the reply ring is full, Redirect when it is not empty (`Host.settle_owed`: the outgrown head
messages are dropped, `ds`, each an `outTooBig` at `t`); only they can then
hit the bail-out disjunct, when a message that fits is still owed (both have
`v4Protocol = 1`, matching Form 2 `controlOnly`). -/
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
    (httl : h.ttl.val = v4Ttl (wire p.val))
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
    have hhl_tl : v4HeaderLen (wire p.val) ≤ v4TotalLength (wire p.val) := hwf.fields.header_le_total
    have htl_le : v4TotalLength (wire p.val) ≤ p.length := by rw [← hlen]; exact hwf.fields.total_le_len
    obtain ⟨msg, hmsg_op, hmsg_eq, hmsg_len⟩ := ok_of_spec (show
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
          { start := h.header_len, «end» := h.total_len } ⦃ sl =>
          sl.val = p.val.slice h.header_len.val h.total_len.val ∧
          sl.length = h.total_len.val - h.header_len.val ⦄ by
      step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
    have hmsg_w : wire msg.val = payload4 (wire p.val) := by
      rw [hmsg_eq, hhl, htl]; unfold payload4 slice v4HeaderLen
      simp only [List.slice, wire_take, wire_drop]
    have hmsg_wlen : (payload4 (wire p.val)).length = msg.length := by
      rw [← hmsg_w, wire_length]
    obtain ⟨csum, hcsum_op, hcsum_iff⟩ := ok_of_spec (IpCodecWire.checksum_verifies msg)
    have hcsum_cv : csum.val = 0 ↔ ChecksumVerifies (payload4 (wire p.val)) := by
      rw [← hmsg_w]; exact hcsum_iff
    have step_bind : ∀ {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β},
        x = ok a → f a = r → (do let y ← x; f y) = r := by
      intro _ _ x a f r hx hf; rw [hx, bind_ok, hf]
    have htick_done :
        (do
          let (now1, host1') ← Host.tick mem s.host now
          if host1'.routes4_len != 0#usize then do
            let host2 ← Host.set_now mem host1' now1
            ok (fictionet_core.layer.Arrival.Done, host2)
          else ok (fictionet_core.layer.Arrival.Done, host1')) =
        (ok (fictionet_core.layer.Arrival.Done, host1) :
          Result (fictionet_core.layer.Arrival
            (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
              (fictionet_interface_datagrams.Errored (Slice U8)))
            fictionet_interface_packets.Taken × Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)) := by
      rw [htick, bind_ok]
      change (if host1.routes4_len != 0#usize then _ else _) = _
      rw [hr4z]; rfl
    have htick_bind : ∀ {β : Type} (f : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Result β),
        (do
          let (now1, host1') ← Host.tick mem s.host now
          let host2 ← if host1'.routes4_len != 0#usize then Host.set_now mem host1' now1 else ok host1'
          f host2) = f host1 := by
      intro β f
      rw [htick, bind_ok]
      change ((if host1.routes4_len != 0#usize then Host.set_now mem host1 eff else ok host1) >>= f) = f host1
      rw [hr4z]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_tc_ok]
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
    have bind_congr : ∀ {α β : Type} (x : Result α) (f g : α → Result β),
        (∀ a, f a = g a) → (do let y ← x; f y) = (do let y ← x; g y) :=
      fun _ _ _ h => by rw [funext h]; rfl
    -- What an Echo Request and a Redirect do once nothing (or nothing that
    -- fits) is owed: tick, then answer or update the cache.
    let echoK : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 →
        Result (fictionet_core.layer.Arrival
          (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
            (fictionet_interface_datagrams.Errored (Slice U8)))
          fictionet_interface_packets.Taken × Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) := fun hx => do
      let (now1, host2) ← Host.tick mem hx now
      let host3 ← if host2.routes4_len != 0#usize then Host.set_now mem host2 now1 else ok host2
      let i2 ← Slice.index_usize msg 4#usize
      let i3 ← Slice.index_usize msg 5#usize
      let i4 ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [i2, i3]))
      let i5 ← Slice.index_usize msg 6#usize
      let i6 ← Slice.index_usize msg 7#usize
      let i7 ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [i5, i6]))
      let host4 ← v4.echo mem host3 h { identifier := i4, sequence := i7 } p
      ok (fictionet_core.layer.Arrival.Done, host4)
    let redirK : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 →
        Result (fictionet_core.layer.Arrival
          (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
            (fictionet_interface_datagrams.Errored (Slice U8)))
          fictionet_interface_packets.Taken × Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) := fun hx => do
      let (now1, host2) ← Host.tick mem hx now
      let host3 ← if host2.routes4_len != 0#usize then Host.set_now mem host2 now1 else ok host2
      let host4 ← v4.handle_redirect mem host3 h.source msg
      ok (fictionet_core.layer.Arrival.Done, host4)
    have hdeliv_prefix : v4.deliver mem s.host now h { cast := cast, link := link } p =
        (if (Slice.len msg < 8#usize) || (csum != 0#u16) then ok (fictionet_core.layer.Arrival.Done, host1)
         else do
           let kind ← Slice.index_usize msg 0#usize
           if kind = 8#u8 then do
             let b ← match cast with
               | .Ours => ok true
               | .Broadcast => ok false
               | .Multicast => ok false
               | .Not => ok false
               | .Acquiring => ok false
             if b then
               if s.host.icmp.len >= s.host.icmp.count then do
                 let hs ← Host.settle_owed mem s.host now
                 if hs.icmp.len >= hs.icmp.count then ok (fictionet_core.layer.Arrival.Done, hs)
                 else echoK hs
               else echoK s.host
             else ok (fictionet_core.layer.Arrival.Done, host1)
           else if kind = 5#u8 then
             if s.host.icmp.len > 0#usize then do
               let hs ← Host.settle_owed mem s.host now
               if hs.icmp.len > 0#usize then ok (fictionet_core.layer.Arrival.Done, hs)
               else redirK hs
             else redirK s.host
           else
             if ((kind != 3#u8) && (kind != 11#u8)) && (kind != 12#u8) then ok (fictionet_core.layer.Arrival.Done, host1)
             else do
               let o1 ← v4.quoted mem host1 h { cast := cast, link := link } p
               match o1 with
               | none => ok (fictionet_core.layer.Arrival.Done, host1)
               | some e => ok (fictionet_core.layer.Arrival.Up e, host1)) := by
      unfold v4.deliver v4.icmp
      simp only [hicmp_n, hp1, ↓reduceIte, hot, bind_ok, hmsg_op, hcsum_op]
      by_cases hbad0 : ((Slice.len msg < 8#usize) || (csum != 0#u16)) = true
      · simp only [hbad0, ↓reduceIte]; exact htick_done
      · simp only [hbad0, Bool.false_eq_true, ↓reduceIte]
        refine bind_congr _ _ _ fun kind => ?_
        by_cases hk80 : kind = 8#u8
        · simp only [hk80, ↓reduceIte]
          refine bind_congr _ _ _ fun b => ?_
          by_cases hcb0 : b = true
          · simp only [hcb0, ↓reduceIte]; rfl
          · simp only [hcb0, Bool.false_eq_true, ↓reduceIte]; exact htick_done
        · simp only [hk80, ↓reduceIte]
          by_cases hk50 : kind = 5#u8
          · simp only [hk50, ↓reduceIte]; rfl
          · simp only [hk50, ↓reduceIte]; exact htick_bind _
    by_cases hbad : ((Slice.len msg < 8#usize) || (csum != 0#u16)) = true
    · -- Short message or bad checksum → `¬ IcmpAccepted4`!
      have hnia : ¬ IcmpAccepted4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) := by
        intro hia
        obtain ⟨hcv, h8, _⟩ := hia.2.2 none
        unfold control4 at hcv h8; rw [hmsg_wlen] at h8
        have hlt8_f : ¬ (Slice.len msg < 8#usize) := by
          change ¬ (msg.length < 8); omega
        have hcs0 : csum = 0#u16 := UScalar.eq_of_val_eq (hcsum_cv.mpr hcv)
        simp [hlt8_f, hcs0] at hbad
      refine ⟨.Done, host1, {
        run := by rw [hdeliv_prefix, hbad]; simp only [↓reduceIte],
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
      refine ⟨.icmp4 t (wire p.val) (castOf link) .none .discard [], q, {
          step := StepIcmp4Facts.step (paths := q.paths) (owed' := q.owed) {
            icmp_protocol := hp1v, accepted := ⟨hacc, allowed⟩, recv_icmp := fun h => hnia h.left,
            answer := ⟨fun h => absurd h hnia, fun _ => ⟨rfl, rfl, rfl⟩⟩, rerouted := rerouted_refl _ _ _,
            state_eq := by cases q; simp [RfcFormIpReading.ipHostChoices] },
          below := rfl,
          above := rfl,
          up := rfl,
          down := rfl,
          time := Or.inr ⟨rfl, hnow1_max⟩,
          inv := hinv1,
          limit_last := by rw [hhost1_eq],
          sent4 := rfl,
          errors6 := rfl }⟩
    · -- Valid length ≥ 8 and valid checksum!
      have hbad_f' : ((Slice.len msg < 8#usize) || (csum != 0#u16)) = false :=
        Bool.eq_false_iff.mpr hbad
      have hbad_f := hbad_f'
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq] at hbad_f
      have h8m : 8 ≤ msg.length := by
        have : ¬ (msg.length < 8) := hbad_f.1; omega
      have h8 : 8 ≤ (payload4 (wire p.val)).length := by omega
      have hcv : ChecksumVerifies (payload4 (wire p.val)) :=
        hcsum_cv.mp (by rw [hbad_f.2]; rfl)
      obtain ⟨kind, hkind_op, hkind_eq⟩ := slice_idx_ok msg 0#usize 0 rfl (by omega)
      have hbt0 : byteAt (payload4 (wire p.val)) 0 = kind.val := by
        rw [← hmsg_w, hkind_eq]; unfold byteAt wire
        simp [List.getElem?_eq_getElem (show 0 < msg.val.length by simpa [Slice.length] using (show 0 < msg.length by omega))]
      obtain ⟨d_m, hdm, hdm_pay⟩ := hmean_ex
      obtain ⟨spec_c, hspec_c, hown_c, hdst_c⟩ :=
        specDest_choice c e4 e6 g4 g6 (wire p.val) hwf.1 (castOf link) haddr d_m hdm
      have hlim1_eq : host1.limit.last = s.host.limit.last := by rw [hhost1_eq]
      by_cases hk8 : kind = 8#u8
      · have ht8 : byteAt (payload4 (wire p.val)) 0 = 8 := by rw [hbt0, hk8]; rfl
        have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) .none := by
          refine RecvIcmp4QuotedFields.none_of fun hq => ?_
          have heq4 := hq.error_quote
          rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at heq4; cases heq4
        by_cases hcast_ours : cast = .Ours
        · obtain ⟨_, hloc_d, _⟩ := hours.mp hcast_ours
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
                (echoK hx = ok (.Done, h')) := by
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
            have hdeliv_settle : v4.deliver mem s.host now h { cast := cast, link := link } p =
                (if settled.ring.len >= settled.ring.count then ok (fictionet_core.layer.Arrival.Done, { s.host with icmp := settled.ring, now := settled.clock })
                 else echoK { s.host with icmp := settled.ring, now := settled.clock }) := by
              rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hkind_op, bind_ok, hcast_ours]
              simp only [hk8, ↓reduceIte, bind_ok, hicmp_pos, hsettle]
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
                      arrival_done := rfl, limit_last := rfl, icmp_protocol := hp1v, owed_left := ?_,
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
                    icmp_protocol := hp1v, accepted := ⟨hacc, allowed⟩, recv_icmp := hri_none,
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
            have hdeliv_ok : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (.Done, h') := by
              rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hkind_op, bind_ok, hcast_ours]
              simp only [hk8, ↓reduceIte, bind_ok, hicmp_pos]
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
                  icmp_protocol := hp1v, accepted := ⟨hacc, allowed⟩, recv_icmp := hri_none,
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
        · -- `kind = 8` but `cast ≠ .Ours` → discard!
          have hdeliv_ok : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (.Done, host1) := by
            rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hkind_op, bind_ok]
            cases hcc : cast with
            | Not => exact absurd hcc hcast_ne
            | Acquiring => exact absurd hcc hcast_acq
            | Broadcast | Multicast => simp [hk8]
            | Ours => exact absurd hcc hcast_ours
          have hans := answer4_echo_discard c e4 e6 g4 g6 q t link p h cast hdst hcast_ne hcast_acq hbc hmc
            h8 d_m hdm hdm_pay spec_c hspec_c hown_c hdst_c ht8 hcast_ours
          refine ⟨.Done, host1, {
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
          refine ⟨.icmp4 t (wire p.val) (castOf link) .none .discard [], q, {
              step := StepIcmp4Facts.step (paths := q.paths) (owed' := q.owed) {
                icmp_protocol := hp1v, accepted := ⟨hacc, allowed⟩, recv_icmp := hri_none,
                answer := hans, rerouted := rerouted_refl _ _ _,
                state_eq := by cases q; simp [RfcFormIpReading.ipHostChoices] },
              below := rfl,
              above := rfl,
              up := rfl,
              down := rfl,
              time := Or.inr ⟨rfl, hnow1_max⟩,
              inv := hinv1,
              limit_last := hlim1_eq,
              sent4 := rfl,
              errors6 := rfl }⟩
      · by_cases hk5 : kind = 5#u8
        · have ht5 : byteAt (payload4 (wire p.val)) 0 = 5 := by rw [hbt0, hk5]; rfl
          have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) .none := by
            refine RecvIcmp4QuotedFields.none_of fun hq => ?_
            have heq4 := hq.error_quote
            rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at heq4; cases heq4
          -- From a host owing nothing (`s.host` itself, or the settled one).
          have hredir_from : ∀ (hx : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (qx : Whole.State),
              IpInv mem c e4 e6 g4 g6 { s with host := hx } qx →
              s.host.now.val ≤ hx.now.val → hx.now.val ≤ max (min now.val (U64.max - 1)) s.host.now.val →
              ∃ h', Nonempty (RedirectAnswered mem c e4 e6 g4 g6 s now t link p qx hx h'
                (redirK hx = ok (.Done, h'))) := by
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
          by_cases hicmp_pos : s.host.icmp.len > 0#usize
          · obtain ⟨settled⟩ :=
              IpLayerFrontFitting.settle_owed_drops_spec mem c e4 e6 g4 g6 s q now t hinv
            have hsettle := settled.run; have hft := settled.settled
            have hnnil := settled.none_dropped; have hncons := settled.now_eq
            have hinv0 := settled.inv
            have hdeliv_settle : v4.deliver mem s.host now h { cast := cast, link := link } p =
                (if settled.ring.len > 0#usize then ok (fictionet_core.layer.Arrival.Done, { s.host with icmp := settled.ring, now := settled.clock })
                 else redirK { s.host with icmp := settled.ring, now := settled.clock }) := by
              rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hkind_op, bind_ok]
              simp only [hk8, ↓reduceIte]
              simp only [hk5, ↓reduceIte, hicmp_pos, hsettle, bind_ok]
            have hn_ge : s.host.now.val ≤ settled.clock.val := by
              by_cases hd : settled.drops = []
              · rw [hnnil hd]
              · rw [hncons hd]; exact Nat.le_max_right _ _
            have hn_le : settled.clock.val ≤ max (min now.val (U64.max - 1)) s.host.now.val := by
              by_cases hd : settled.drops = []
              · rw [hnnil hd]; exact Nat.le_max_right _ _
              · rw [hncons hd]
            have hq0 := hft.stateEq
            by_cases hpos1 : settled.ring.len > 0#usize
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
                      arrival_done := rfl, limit_last := rfl, icmp_protocol := hp1v, owed_left := ?_,
                      inv := hinv0, none_dropped := fun hd => by rw [hft.same hd, hnnil hd] } }⟩ }⟩
              exact settled.leftOwed hpos1
            · obtain ⟨h', ⟨hR⟩⟩ :=
                hredir_from { s.host with icmp := settled.ring, now := settled.clock } settled.state hinv0 hn_ge hn_le
              have hk := hR.run; have hans := hR.answer; have hrer := hR.rerouted
              have hinv' := hR.inv; have hnow' := hR.now_eq; have hlim' := hR.limit_last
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
              refine ⟨.icmp4 t (wire p.val) (castOf link) .none hR.act [], { settled.state with paths := hR.paths, owed := hR.owed }, {
                  step := StepIcmp4Facts.step (paths := hR.paths) (owed' := hR.owed) {
                    icmp_protocol := hp1v, accepted := ⟨hacc, allowed⟩, recv_icmp := hri_none,
                    answer := hans, rerouted := hrer,
                    state_eq := by simp [RfcFormIpReading.ipHostChoices] },
                  below := rfl,
                  above := rfl,
                  up := rfl,
                  down := rfl,
                  time := Or.inr ⟨rfl, hnow'⟩,
                  inv := hinv',
                  limit_last := hlim',
                  sent4 := by show settled.state.sent4 = q.sent4; rw [hq0],
                  errors6 := by show settled.state.errors6 = q.errors6; rw [hq0] }⟩
          · obtain ⟨h', ⟨hR⟩⟩ :=
              hredir_from s.host q hinv (le_refl _) (Nat.le_max_right _ _)
            have hk := hR.run; have hans := hR.answer; have hrer := hR.rerouted
            have hinv' := hR.inv; have hnow' := hR.now_eq; have hlim' := hR.limit_last
            have hdeliv_ok : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (.Done, h') := by
              rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hkind_op, bind_ok]
              simp only [hk8, ↓reduceIte]
              simp only [hk5, ↓reduceIte, hicmp_pos]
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
                  icmp_protocol := hp1v, accepted := ⟨hacc, allowed⟩, recv_icmp := hri_none,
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
        · by_cases hkerr : kind = 3#u8 ∨ kind = 11#u8 ∨ kind = 12#u8
          · -- ICMPv4 error (types 3, 11, 12) → `v4.quoted`! NEVER bails out on `icmp.len > 0`!
            have htk : byteAt (payload4 (wire p.val)) 0 = 3 ∨
                byteAt (payload4 (wire p.val)) 0 = 11 ∨ byteAt (payload4 (wire p.val)) 0 = 12 := by
              rcases hkerr with e | e | e <;> [left; (right; left); (right; right)] <;> rw [hbt0, e] <;> rfl
            have hcond_f : (((kind != 3#u8) && (kind != 11#u8)) && (kind != 12#u8)) = false := by
              rcases hkerr with rfl | rfl | rfl <;> decide
            have heq4_some : errorQuote4 (icmp4Message (payload4 (wire p.val))) = some ((payload4 (wire p.val)).drop 8) := by
              unfold icmp4Message errorQuote4
              rcases htk with h | h | h <;> simp [h]
            obtain ⟨act, hans⟩ := answer4_of_error_kind c e4 e6 g4 g6 t q.paths (wire p.val) (castOf link)
              d_m hdm hdm_pay spec_c hspec_c hown_c hdst_c h8 htk
            obtain ⟨ou, hou, hq_out⟩ := ok_of_spec
              (quoted_spec mem c e4 e6 g4 g6 hinv.cfgOk host1 s4
                (by rw [hhost1_eq]; exact hs4)
                (by rw [hhost1_eq]; exact hs4le)
                (by rw [hhost1_eq]; exact hs4eq) h
                { cast := cast, link := link } p (wire p.val) rfl hwf hhl htl httl hsrc hdst
                h8 hcast_ne haddr hours hbc)
            cases ou with
            | none =>
              have hdeliv_ok : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (.Done, host1) := by
                rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hkind_op, bind_ok]
                simp only [hk8, ↓reduceIte, hk5, hcond_f, Bool.false_eq_true]
                change (do
                  let out ← v4.quoted mem host1 h { cast := cast, link := link } p
                  match out with
                  | none => ok (fictionet_core.layer.Arrival.Done, host1)
                  | some e => ok (fictionet_core.layer.Arrival.Up e, host1)) = _
                simp only [hou, bind_tc_ok]
              have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) .none := by
                refine RecvIcmp4QuotedFields.none_of fun hq => ?_
                have heq4 := hq.error_quote
                have hqp0 := hq.quoted_protocol
                have hup0 := hq.upper
                rw [heq4_some, Option.some.injEq] at heq4; rw [← heq4] at hqp0
                have hpr1 : hq.protocol = 1 := hq_out hq.protocol hqp0
                simp [hostOf, RfcFormIpReading.ipHostOf, hpr1] at hup0
              refine ⟨.Done, host1, {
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
              refine ⟨.icmp4 t (wire p.val) (castOf link) .none act [], q, {
                  step := StepIcmp4Facts.step (paths := q.paths) (owed' := q.owed) {
                    icmp_protocol := hp1v, accepted := ⟨hacc, allowed⟩, recv_icmp := hri_none,
                    answer := hans, rerouted := rerouted_refl _ _ _,
                    state_eq := by cases q; simp [RfcFormIpReading.ipHostChoices] },
                  below := rfl,
                  above := rfl,
                  up := rfl,
                  down := rfl,
                  time := Or.inr ⟨rfl, hnow1_max⟩,
                  inv := hinv1,
                  limit_last := hlim1_eq,
                  sent4 := rfl,
                  errors6 := rfl }⟩
            | some u =>
              obtain ⟨pr, spec_e, te, hqu⟩ := hq_out
              have hqp := hqu.delivered
              have hpr_ne1 := hqu.not_icmp
              have hsp_e := hqu.spec_dest
              have hrup := hqu.read
              have hdeliv_ok : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (.Up u, host1) := by
                rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hkind_op, bind_ok]
                simp only [hk8, ↓reduceIte, hk5, hcond_f, Bool.false_eq_true]
                change (do
                  let out ← v4.quoted mem host1 h { cast := cast, link := link } p
                  match out with
                  | none => ok (fictionet_core.layer.Arrival.Done, host1)
                  | some e => ok (fictionet_core.layer.Arrival.Up e, host1)) = _
                simp only [hou, bind_tc_ok]
              have hia : IcmpAccepted4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) := by
                refine ⟨hacc, hp1v, fun _ => ⟨hcv, h8, Or.inl ⟨?_, ?_⟩⟩⟩
                · change icmpError4 (byteAt (payload4 (wire p.val)) 0) = true
                  rcases htk with e | e | e <;> simp [icmpError4, e]
                · change byteAt (payload4 (wire p.val)) 0 ≠ 4; omega
              have hri_err : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link)
                  (.error pr (error4 (wire p.val) spec_e ((payload4 (wire p.val)).drop 8))) :=
                RecvIcmp4ErrorFields.spec {
                  accepted := hia, upper := by simp [hostOf, RfcFormIpReading.ipHostOf, hpr_ne1],
                  quote := (payload4 (wire p.val)).drop 8, error_quote := heq4_some,
                  quoted_protocol := hqp, dest_spec := spec_e, spec_dest := hsp_e, error_eq := rfl }
              refine ⟨.Up u, host1, {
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
              refine ⟨.icmp4 t (wire p.val) (castOf link)
                  (.error pr (error4 (wire p.val) spec_e ((payload4 (wire p.val)).drop 8))) act [], q, {
                  step := StepIcmp4Facts.step (paths := q.paths) (owed' := q.owed) {
                    icmp_protocol := hp1v, accepted := ⟨hacc, allowed⟩, recv_icmp := hri_err,
                    answer := hans, rerouted := rerouted_refl _ _ _,
                    state_eq := by cases q; simp [RfcFormIpReading.ipHostChoices] },
                  below := rfl,
                  above := rfl,
                  up := ⟨_, rfl, hrup, fun _ _ heq => by rw [heq] at hrup; exact False.elim hrup⟩,
                  down := rfl,
                  time := Or.inr ⟨rfl, hnow1_max⟩,
                  inv := hinv1,
                  limit_last := hlim1_eq,
                  sent4 := rfl,
                  errors6 := rfl }⟩
          · -- All other ICMPv4 kinds (`∉ {8, 5, 3, 11, 12}`): quiet!
            have hne3 : kind ≠ 3#u8 := fun e => hkerr (Or.inl e)
            have hne11 : kind ≠ 11#u8 := fun e => hkerr (Or.inr (Or.inl e))
            have hne12 : kind ≠ 12#u8 := fun e => hkerr (Or.inr (Or.inr e))
            have hcond_t : (((kind != 3#u8) && (kind != 11#u8)) && (kind != 12#u8)) = true := by
              simp [hne3, hne11, hne12]
            have hdeliv_ok : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (.Done, host1) := by
              rw [hdeliv_prefix, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hkind_op, bind_ok]
              simp only [hk8, ↓reduceIte, hk5, hcond_t]
            have hne3v : byteAt (payload4 (wire p.val)) 0 ≠ 3 := fun e => hne3 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
            have hne5v : byteAt (payload4 (wire p.val)) 0 ≠ 5 := fun e => hk5 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
            have hne8v : byteAt (payload4 (wire p.val)) 0 ≠ 8 := fun e => hk8 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
            have hne11v : byteAt (payload4 (wire p.val)) 0 ≠ 11 := fun e => hne11 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
            have hne12v : byteAt (payload4 (wire p.val)) 0 ≠ 12 := fun e => hne12 (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))
            have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link) .none := by
              refine RecvIcmp4QuotedFields.none_of fun hq => ?_
              have heq4 := hq.error_quote
              rw [errorQuote4_icmp4Message_ne _ hne3v hne11v hne12v] at heq4; cases heq4
            have hans := answer4_of_other_kind c e4 e6 g4 g6 q t link p h8 d_m hdm hdm_pay spec_c hspec_c
              hown_c hdst_c hne3v hne5v hne8v hne11v hne12v
            obtain ⟨act, hans⟩ := hans
            refine ⟨.Done, host1, {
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
            refine ⟨.icmp4 t (wire p.val) (castOf link) .none act [], q, {
                step := StepIcmp4Facts.step (paths := q.paths) (owed' := q.owed) {
                  icmp_protocol := hp1v, accepted := ⟨hacc, allowed⟩, recv_icmp := hri_none,
                  answer := hans, rerouted := rerouted_refl _ _ _,
                  state_eq := by cases q; simp [RfcFormIpReading.ipHostChoices] },
                below := rfl,
                above := rfl,
                up := rfl,
                down := rfl,
                time := Or.inr ⟨rfl, hnow1_max⟩,
                inv := hinv1,
                limit_last := hlim1_eq,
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
