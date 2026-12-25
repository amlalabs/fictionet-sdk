import LinkLayer.Effect.Arp
import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Arp.Emit
import LinkLayer.Lemmas.Arp.Held
import LinkLayer.Lemmas.Arp.Request
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Arp.SenderFilter
import LinkLayer.Lemmas.Arp.Lock
import LinkLayer.Lemmas.Arp.MergeInv
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls
import LinkLayer.Record.Clause.Station
import Library
import LinkLayer.Inv.State.DeferredNowFresh
import LinkLayer.Effect.Constants

/-! # ARP, IPv4 address management, and IPv4 send/receive proofs for `Link`

This file: `arp_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkEffect
open LinkLayerState LinkLayerReceive

set_option autoImplicit false

namespace LinkLayerArp

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer
attribute [local instance] LinkLayerArp.instDecidableEqWant_linkLayer

/-- What `arp_spec` gives about `s'`, `es`, `q'`. -/
structure ArpSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) (b : _root_.Link.Bytes) (p : Slice U8) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : fictionet_layer_link.Link.arp Mem s s.now p = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  below_out : (es.flatMap (_root_.Link.Calls.rfc c).below) = [.frame b]
  above_out : (es.flatMap (_root_.Link.Calls.rfc c).above) = []
  up_out : (es.flatMap (_root_.Link.Calls.rfc c).up) = []
  down_out : (es.flatMap (_root_.Link.Calls.rfc c).down) = []
  time_ok : (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some s.now.val)
  inv : StateInv c s' q'
  requests_recorded : ArpRequestsRecorded s q → ArpRequestsRecorded s' q'

theorem arp_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (b : _root_.Link.Bytes) (f : _root_.Link.Eth.Frame) (p : Slice U8)
    (hrec : _root_.Link.Eth.Receives b (.ok f))
    (hrecog : c.station.recog.Recognizes f.dst) (htag : f.tag = none)
    (hpay : f.payload = .typed _root_.Link.Eth.etherTypeArp (p.val.map _root_.Link.ofWire))
    (howed_lt : s.owed_len.val < 8) :
    ∃ s' es q', ArpSpecPost c s q b p s' es q' := by
  have hof : _root_.Link.Arp.ofFrame f = some (_root_.Link.Arp.decode (p.val.map _root_.Link.ofWire)) := by
    simp [_root_.Link.Arp.ofFrame, _root_.Link.Eth.Frame.client, hpay, htag]
  obtain ⟨decOut, hdec, hdec_rfc⟩ := LinkRfc.arp_decode_rfc p
  cases decOut with
  | Err e =>
    have hbad : _root_.Link.Arp.decode (p.val.map _root_.Link.ofWire) = .error .truncated := hdec_rfc.symm
    have hstep : _root_.Link.Calls.Step c q (.station (.arpBad b f .truncated)) q := by
      refine LinkStep.station_iff.mpr ⟨q.arp, q.nd.missedDeadline, { station := ⟨hrec, hrecog, ?_, rfl⟩, missed := rfl, next := rfl, ip_not_nd := (fun _ _ _ h => by cases h), medium := Or.inr inv.bareIp_false }⟩
      rw [hof, hbad]
    exact ⟨s, [.station (.arpBad b f .truncated)], q, { run := (LinkEffect.arp_effect Mem s s.now p _).mpr (.undecoded hdec), runs := show Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) ([] ++ [_]) q from .snoc (.nil rfl) hstep, below_out := rfl, above_out := rfl, up_out := rfl, down_out := rfl, time_ok := fun ev hev => by simp at hev; subst hev; exact Or.inl rfl, inv := inv, requests_recorded := id }⟩
  | Ok decoded =>
    obtain ⟨hok, hwf, hsha_len, hspa_len, hsh_b, hsh_l, hsp_b, hsp_l, htp_b, htp_l⟩ :=
      arp_decode_spans p decoded hdec
    let pkt : _root_.Link.Arp.Packet :=
      { hrd := (core.num.U16.from_be_bytes decoded.header.hardware).val
        pro := (core.num.U16.from_be_bytes decoded.header.protocol).val
        op := (core.num.U16.from_be_bytes decoded.header.operation).val
        sha := ((p.val.drop decoded.sender_hardware.start.val).take
          (decoded.sender_hardware.end.val - decoded.sender_hardware.start.val)).map _root_.Link.ofWire
        spa := ((p.val.drop decoded.sender_protocol.start.val).take
          (decoded.sender_protocol.end.val - decoded.sender_protocol.start.val)).map _root_.Link.ofWire
        tha := ((p.val.drop decoded.target_hardware.start.val).take
          (decoded.target_hardware.end.val - decoded.target_hardware.start.val)).map _root_.Link.ofWire
        tpa := ((p.val.drop decoded.target_protocol.start.val).take
          (decoded.target_protocol.end.val - decoded.target_protocol.start.val)).map _root_.Link.ofWire }
    have hu16_get : ∀ x : fictionet_pz.byteorder.U16,
        fictionet_pz.byteorder.U16.get x = ok (core.num.U16.from_be_bytes x) := fun x => rfl
    let chk : _root_.Link.Arp.OptionalChecks := ⟨true, true, true⟩
    -- Helper when RFC 826 ignores the packet (returns `(tbl, none)`, the timed table unchanged)
    have hignore : fictionet_layer_link.Link.arp Mem s s.now p = ok s →
        _root_.Link.Arp.receive (q.station c).st chk q.arp.tbl pkt = (q.arp.tbl, none) →
        (_root_.Link.Arp.receiveWithLock _root_.Link.Station.lockMs s.now.val (q.station c).st chk
          q.arp.table pkt).1 = q.arp.table →
        ∃ es q', ArpSpecPost c s q b p s es q' := by
      intro hrun hrecv hlocked
      by_cases filtered : (q.station c).discardsSenderHw pkt
      · have ignored : _root_.Link.Calls.Step c q (.station (.arpIgnored b f)) q :=
          LinkStep.station_iff.mpr ⟨q.arp, q.nd.missedDeadline, { station := ⟨hrec, ⟨.ok pkt, by rw [hof, hok]⟩, Or.inr (Or.inr ⟨pkt, by rw [hof, hok], Or.inr filtered⟩), rfl⟩, missed := rfl, next := rfl, ip_not_nd := (fun _ _ _ equation => by cases equation), medium := Or.inr inv.bareIp_false }⟩
        exact ⟨[.station (.arpIgnored b f)], q, {
          run := hrun
          runs := .snoc (log := []) (.nil rfl) ignored
          below_out := rfl, above_out := rfl, up_out := rfl, down_out := rfl
          time_ok := fun e member => by
            simp only [List.mem_singleton] at member
            subst member
            exact Or.inl rfl
          inv := inv, requests_recorded := id }⟩
      obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
      let q' : _root_.Link.Calls.State := { q with nd := { q.nd with missedDeadline := m } }
      have hstep : _root_.Link.Calls.Step c q (.station (.arp b f s.now.val chk pkt)) q' := by
        refine LinkStep.station_iff.mpr ⟨q.arp, m, { station := (LinkStationStep.arp_iff.mpr { receives := hrec, recognized := hrecog, hln := rfl, parses := by rw [hof, hok], clock_le := by rw [inv.clock_eq], adds_or_unasked := Or.inl rfl, sender_ordinary := filtered, next := ?_ }), missed := hm, next := ?_, ip_not_nd := (fun _ _ _ h => by cases h), medium := Or.inr inv.bareIp_false }⟩
        · rw [hrecv]; dsimp only
          rw [hlocked]
          simp only [Option.map_none, Option.toList_none, List.append_nil, ← inv.clock_eq, station_unanswered_after_self]
        · dsimp only [q']
          simp only [station_learns_self, Bool.false_eq_true, ↓reduceIte]
      exact ⟨[.station (.arp b f s.now.val chk pkt)], q', { run := hrun,
                                                            runs := show Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) ([] ++ [_]) q' from .snoc (.nil rfl) hstep,
                                                            below_out := rfl, above_out := rfl, up_out := rfl, down_out := rfl,
                                                            time_ok := fun ev hev => by simp at hev; subst hev; exact Or.inr rfl,
                                                            inv := inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h))
                                                            requests_recorded := id }⟩
    by_cases hbad_hdr : (((core.num.U16.from_be_bytes decoded.header.hardware != 1#u16) ||
        (core.num.U16.from_be_bytes decoded.header.protocol != IPV4)) ||
        (decoded.header.hardware_len != 6#u8)) || (decoded.header.protocol_len != 4#u8)
    · have hdisj : pkt.hrd ≠ 1 ∨ pkt.pro ≠ 0x0800 ∨ pkt.sha.length ≠ 6 ∨ pkt.spa.length ≠ 4 := by
        simp only [Bool.or_eq_true, bne_iff_ne] at hbad_hdr
        rcases hbad_hdr with ((h1 | h2) | h3) | h4
        · left; intro e; apply h1; exact UScalar.eq_of_val_eq e
        · right; left; intro e; apply h2; exact UScalar.eq_of_val_eq (by simpa [LinkEffect.ipv4_eq] using e)
        · right; right; left; rw [hsha_len]; intro e; apply h3; exact UScalar.eq_of_val_eq e
        · right; right; right; rw [hspa_len]; intro e; apply h4; exact UScalar.eq_of_val_eq e
      have hrec_eq : ∀ tbl, _root_.Link.Arp.receive (q.station c).st chk tbl pkt = (tbl, none) := by
        intro tbl
        unfold _root_.Link.Arp.receive
        have hrd1 : (q.station c).st.hrd = 1 := inv.station_hrd
        have hw6 : (q.station c).st.hw.length = 6 := by simp [_root_.Link.Calls.State.station, inv.station_hw, s.address.property]
        rcases hdisj with h1 | h2 | h3 | h4
        · simp [hrd1, h1]
        · split
          · rfl
          · split
            · rfl
            · have hnone : (q.station c).st.addrs.find? (·.1 == pkt.pro) = none := by
                rw [List.find?_eq_none]
                intro x hx
                simp only [_root_.Link.Calls.State.station, inv.addrs4_perm.mem_iff, List.mem_map] at hx
                obtain ⟨a, -, rfl⟩ := hx
                simp [beq_iff_eq, Ne.symm h2]
              rw [hnone]
        · split
          · rfl
          · simp [chk, hw6, h3]
        · split
          · rfl
          · split
            · rfl
            · cases hfd : (q.station c).st.addrs.find? (·.1 == pkt.pro) with
              | none => rfl
              | some pair =>
                have hmem := List.mem_of_find?_eq_some hfd
                simp only [_root_.Link.Calls.State.station, inv.addrs4_perm.mem_iff, List.mem_map] at hmem
                obtain ⟨a, -, heq⟩ := hmem
                have hlen4 : pair.2.length = 4 := by rw [← heq]; exact bytes4_length a
                simp [chk, hlen4, h4]
      exact ⟨s, hignore ((LinkEffect.arp_effect Mem s s.now p _).mpr (.refused hdec (hu16_get _) (hu16_get _) hbad_hdr)) (hrec_eq q.arp.tbl) (congrArg Prod.fst (receiveWithLock_of_ignores hrec_eq))⟩
    · have hgood : pkt.hrd = 1 ∧ pkt.pro = 0x0800 ∧ decoded.header.hardware_len = 6#u8 ∧ decoded.header.protocol_len = 4#u8 := by
        simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at hbad_hdr
        refine ⟨?_, ?_, hbad_hdr.1.2, hbad_hdr.2⟩
        · have := hbad_hdr.1.1.1; simp [pkt, this]
        · have := hbad_hdr.1.1.2; simp [pkt, this, LinkEffect.ipv4_eq]
      obtain ⟨hgood_hrd, hgood_pro, hgood_hln, hgood_pln⟩ := hgood
      by_cases h0 : s.addresses_len = 0#usize
      · have haddrs_nil : q.addrs4 = [] := addrs4_nil inv (by simp [h0])
        have hrec_eq : ∀ tbl, _root_.Link.Arp.receive (q.station c).st chk tbl pkt = (tbl, none) := by
          intro tbl; unfold _root_.Link.Arp.receive
          have hsha6 : pkt.sha.length = 6 := by rw [hsha_len, hgood_hln]; rfl
          simp [_root_.Link.Calls.State.station, haddrs_nil, inv.station_hrd, hgood_hrd, chk, inv.station_hw, s.address.property, hsha6]
        exact ⟨s, hignore ((LinkEffect.arp_effect Mem s s.now p _).mpr (.unaddressed hdec (hu16_get _) (hu16_get _) (Bool.eq_false_iff.mpr hbad_hdr) h0)) (hrec_eq q.arp.tbl) (congrArg Prod.fst (receiveWithLock_of_ignores hrec_eq))⟩
      · have hpos : s.addresses_len.val > 0 := by
          have : s.addresses_len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e)
          omega
        -- Extract `sender_link`, `sender`, `target`
        have h6 : decoded.header.hardware_len.val = 6 := by rw [hgood_hln]; rfl
        have h4 : decoded.header.protocol_len.val = 4 := by rw [hgood_pln]; rfl
        obtain ⟨sender_link, hsl, hslv⟩ := LinkStationSend.ok_of_spec
          (LinkStationSend.six_spec p decoded.sender_hardware.start (by simp [Slice.length]; omega))
        obtain ⟨sender, hsp, hspv⟩ := be32_spec p decoded.sender_protocol.start (by omega)
        obtain ⟨target, htp, htpv⟩ := be32_spec p decoded.target_protocol.start (by omega)
        have header : LinkEffect.ArpHeader s p decoded _ _ sender_link :=
          ⟨hdec, hu16_get _, hu16_get _, Bool.eq_false_iff.mpr hbad_hdr, h0, hsl⟩
        have hsha_eq : pkt.sha = sender_link.val.map _root_.Link.ofWire := by
          have : decoded.sender_hardware.end.val - decoded.sender_hardware.start.val = 6 := by omega
          simp only [pkt, this, hslv]
        have hspa_eq : pkt.spa = bytes4 sender := by
          have : decoded.sender_protocol.end.val - decoded.sender_protocol.start.val = 4 := by omega
          simp only [pkt, this, hspv]
        have htpa_eq : pkt.tpa = bytes4 target := by
          have : decoded.target_protocol.end.val - decoded.target_protocol.start.val = 4 := by omega
          simp only [pkt, this, htpv]
        let station := q.station c
        have configured : ArpBroadcastsAgree s station := inv.station_broadcasts
        have senderRead := arp_group4_matches_station s station configured sender
        have targetRead := arp_group4_matches_station s station configured target
        have decodedPacket : _root_.Link.Arp.ofFrame f = some (.ok pkt) := by
          rw [hof, hok]
        let discard : _root_.Link.Calls.Ev := .station (.arpIgnored b f)
        have discardStep (why : station.discardsArpGroup pkt ∨ station.discardsSenderHw pkt) :
            _root_.Link.Calls.Step c q discard q := by
          refine LinkStep.station_iff.mpr ⟨q.arp, q.nd.missedDeadline, { station := ⟨hrec, ⟨.ok pkt, decodedPacket⟩, Or.inr (Or.inr ⟨pkt, decodedPacket, why⟩), rfl⟩, missed := rfl, next := rfl, ip_not_nd := (fun _ _ _ equation => by cases equation), medium := Or.inr inv.bareIp_false }⟩
        by_cases unusable : LinkEffect.arpSenderUnusable sender_link s.address = true
        · have hw_eq : station.st.hw = s.address.val.map _root_.Link.ofWire := by
            simp [station, _root_.Link.Calls.State.station, inv.station_hw]
          have filtered : station.discardsSenderHw pkt :=
            ⟨by rw [hgood_hrd]; rfl, by rw [hw_eq, hsha_eq, ← senderUnusable_eq]; exact unusable⟩
          exact ⟨s, [discard], q, {
            run := (LinkEffect.arp_effect Mem s s.now p _).mpr (.badSender header unusable)
            runs := .snoc (log := []) (.nil rfl) (discardStep (Or.inr filtered))
            below_out := rfl, above_out := rfl, up_out := rfl, down_out := rfl
            time_ok := fun e member => by
              simp only [List.mem_singleton] at member
              subst member
              exact Or.inl rfl
            inv := inv, requests_recorded := id }⟩
        have usable : LinkEffect.arpSenderUnusable sender_link s.address = false :=
          Bool.eq_false_iff.mpr unusable
        have senderOk (qq : _root_.Link.Calls.State)
            (hw : (qq.station c).st.hw = s.address.val.map _root_.Link.ofWire) :
            ¬ (qq.station c).discardsSenderHw pkt := fun ⟨_, bad⟩ => by
          rw [hw, hsha_eq, ← senderUnusable_eq, usable] at bad
          exact Bool.false_ne_true bad
        by_cases senderGroup : station.ipv4ArpGroup (bytes4 sender) = true
        · exact ⟨s, [discard], q, {
            run := (LinkEffect.arp_effect Mem s s.now p _).mpr (.groupSender header usable hsp htp (senderRead.trans (congrArg ok senderGroup)))
            runs := .snoc (log := []) (.nil rfl) (discardStep (Or.inl ⟨hgood_pro, Or.inl (by rw [hspa_eq]; exact senderGroup)⟩))
            below_out := rfl, above_out := rfl, up_out := rfl, down_out := rfl
            time_ok := fun e member => by
              simp only [List.mem_singleton] at member
              subst member
              exact Or.inl rfl
            inv := inv, requests_recorded := id }⟩
        have senderOrdinary0 : station.ipv4ArpGroup (bytes4 sender) = false := Bool.eq_false_iff.mpr senderGroup
        by_cases targetGroup : station.ipv4ArpGroup (bytes4 target) = true
        · exact ⟨s, [discard], q, {
            run := (LinkEffect.arp_effect Mem s s.now p _).mpr (.groupTarget header usable hsp htp (senderRead.trans (congrArg ok senderOrdinary0)) (targetRead.trans (congrArg ok targetGroup)))
            runs := .snoc (log := []) (.nil rfl) (discardStep (Or.inl ⟨hgood_pro, Or.inr (by rw [htpa_eq]; exact targetGroup)⟩))
            below_out := rfl, above_out := rfl, up_out := rfl, down_out := rfl
            time_ok := fun e member => by
              simp only [List.mem_singleton] at member
              subst member
              exact Or.inl rfl
            inv := inv, requests_recorded := id }⟩
        have targetOrdinary : fictionet_layer_link.Link.arp_group4 Mem s target = ok false :=
          targetRead.trans (congrArg ok (Bool.eq_false_iff.mpr targetGroup))
        have senderOrdinary : station.ipv4ArpGroup (bytes4 sender) = false :=
          Bool.eq_false_iff.mpr senderGroup
        have ordinary : fictionet_layer_link.Link.arp_group4 Mem s sender = ok false :=
          senderRead.trans (congrArg ok senderOrdinary)
        -- Flush expired entries first so `q1` has only live ARP entries, and
        -- drop the sender's pair when the cache does not hold the sender
        obtain ⟨es0, q0, flush_expired_post⟩ := inv.flush_expired_with_nd
        obtain ⟨esU, q1, forget_post⟩ :=
          flush_expired_post.inv.forget_if_unheld sender flush_expired_post.fresh
        have asked1 := forget_post.asked_eq.trans flush_expired_post.asked_eq
        have requests1 (before : ArpRequestsRecorded s q) : ArpRequestsRecorded s q1 := by
          intro row member at_ asked
          rw [asked1]
          exact before row member at_ asked
        let es1 := es0 ++ esU
        have hruns1 : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es1 q1 :=
          runs_append flush_expired_post.runs forget_post.runs
        have hclk1 : q1.arp.clock = q.arp.clock := by
          rw [forget_post.clock_eq, flush_expired_post.clock_eq]
        have hsil1 : ∀ e ∈ es1, LinkSilentAt c s.now.val e := by
          intro e he
          rcases List.mem_append.mp he with h | h
          · rw [← inv.clock_eq]; exact (flush_expired_post.silent e h).silentAt
          · exact (forget_post.quiet e h).silentAt _
        have inv1 := forget_post.inv
        have hfresh1 := forget_post.fresh
        have hunheld := forget_post.spa_ne
        have hq1_clk : q1.arp.clock = s.now.val := by rw [hclk1, inv.clock_eq]
        -- Compute `Arp.receive (q1.station c).st chk q1.arp.tbl pkt`
        have hfind_some : ∃ a0, (q1.station c).st.addrs.find? (·.1 == pkt.pro) = some (0x0800, bytes4 a0) := by
          have hne_nil : s.addresses.val.take s.addresses_len.val ≠ [] := by
            intro he; have := congrArg List.length he
            rw [List.length_take, addrs_len_4, Nat.min_eq_left inv1.addrs4_len] at this
            simp at this; omega
          have same := inv1.addrs4_perm
          cases held : q1.addrs4 with
          | nil =>
            rw [held] at same
            exact absurd (List.map_eq_nil_iff.mp (List.nil_perm.mp same)) hne_nil
          | cons p rest =>
            obtain ⟨a0, -, rfl⟩ := List.mem_map.mp (same.mem_iff.mp (by rw [held]; exact List.mem_cons_self))
            refine ⟨a0, ?_⟩
            simp [_root_.Link.Calls.State.station, held, hgood_pro]
        obtain ⟨a0, hfind_eq⟩ := hfind_some
        have hhrd1 : (q1.station c).st.hrd = 1 := inv1.station_hrd
        have hsha6 : pkt.sha.length = 6 := by rw [hsha_len, h6]
        have hspa4 : pkt.spa.length = 4 := by rw [hspa_len, h4]
        have hrecv_unfold :
            let merge := q1.arp.tbl.any fun e => e.pro == 0x0800 && e.spa == bytes4 sender
            let tbl1 := q1.arp.tbl.map fun e =>
              if e.pro == 0x0800 && e.spa == bytes4 sender then { e with sha := pkt.sha } else e
            _root_.Link.Arp.receive (q1.station c).st chk q1.arp.tbl pkt =
              if (0x0800, bytes4 target) ∈ (q1.station c).st.addrs then
                let tbl2 := if merge then tbl1 else tbl1 ++ [⟨0x0800, bytes4 sender, pkt.sha⟩]
                if pkt.op = 1 then
                  (tbl2, some ⟨pkt.sha, { pkt with op := 2, sha := (q1.station c).st.hw, spa := bytes4 target, tha := pkt.sha, tpa := bytes4 sender }⟩)
                else (tbl2, none)
              else (tbl1, none) := by
          dsimp only
          unfold _root_.Link.Arp.receive
          have hw6 : (q1.station c).st.hw.length = 6 := by simp [_root_.Link.Calls.State.station, inv1.station_hw, s.address.property]
          rw [hgood_hrd, hhrd1, hfind_eq]
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, chk, hw6, hsha6, bytes4_length,
            and_false, hgood_pro, hspa_eq, htpa_eq, _root_.Link.Arp.opRequest, _root_.Link.Arp.opReply]
          by_cases hc : (2048, bytes4 target) ∈ (q1.station c).st.addrs
          · by_cases hop : pkt.op = 1 <;> simp [hc, hop, List.any_eq_true]
          · simp [hc]
        -- Step 1: `learn(..., Insert.No)`
        obtain ⟨merged, s1, learn_no_spec_post⟩ :=
          learn_no_spec s sender sender_link (LinkEffect.arpAnnounced sender target) ordinary
            inv1.nb_nodup inv1.nb_used_bound inv1.nb_hint_valid
        have hlearn1 := learn_no_spec_post.run
        have hs1_f := learn_no_spec_post.frame
        have hmerge_f := learn_no_spec_post.merge_false
        have hmerge_t := learn_no_spec_post.merge_true
        have hs1_now : s1.now = s.now := by rw [hs1_f]
        have hs1_keep : s1.keep_ms = s.keep_ms := by rw [hs1_f]
        have hs1_addrs : s1.addresses = s.addresses ∧ s1.addresses_len = s.addresses_len := ⟨by rw [hs1_f], by rw [hs1_f]⟩
        have hs1_owed : s1.owed = s.owed ∧ s1.owed_start = s.owed_start ∧ s1.owed_len = s.owed_len :=
          ⟨by rw [hs1_f], by rw [hs1_f], by rw [hs1_f]⟩
        -- The state after `learn(..., Insert.No)`
        let s2 : ArrayLink := s1
        have hs2_nb : s2.neighbours = s1.neighbours := rfl
        have requests2 (before : ArpRequestsRecorded s q) : ArpRequestsRecorded s2 q1 := by
          have kept := requests1 before
          change ArpRequestsRecorded s1 q1
          cases merged with
          | false =>
            rw [(hmerge_f rfl).1]
            exact kept
          | true =>
            obtain ⟨_, row, held⟩ := hmerge_t rfl
            cases locked : learnLocks (LinkEffect.arpAnnounced sender target) row sender_link s.now with
            | true =>
              rw [held.locked locked]
              exact kept
            | false =>
              exact kept.write (held.updated locked) (fun at_ asked =>
                kept row (List.mem_of_getElem? held.read) at_ asked)
        have hs2_now : s2.now = s.now := hs1_now
        have hs2_keep : s2.keep_ms = s.keep_ms := hs1_keep
        have hs2_addrs : s2.addresses = s.addresses ∧ s2.addresses_len = s.addresses_len := hs1_addrs
        have hs2_owed : s2.owed = s.owed ∧ s2.owed_start = s.owed_start ∧ s2.owed_len = s.owed_len := hs1_owed
        -- Check `s2.ours target`
        have hours_eq : fictionet_layer_link.Link.ours Mem s1 target =
            ok (decide (target ∈ s.addresses.val.take s.addresses_len.val)) := by
          rw [ours_spec s1 target (by rw [hs1_addrs.2]; exact inv1.addrs4_len), hs1_addrs.1, hs1_addrs.2]
        -- The merge of `tbl1` over the timed table
        let mergeSpec := q1.arp.tbl.any fun e => e.pro == 0x0800 && e.spa == bytes4 sender
        let tbl1 := q1.arp.tbl.map fun e =>
          if e.pro == 0x0800 && e.spa == bytes4 sender then { e with sha := pkt.sha } else e
        -- RFC 826's merge under the lock (call 7): the sender's entry takes
        -- `pkt.sha` at `s.now` when `mergeOverrides`, else stays
        let table1 := q1.arp.table.map fun ea =>
          if ea.1.pro == 0x0800 && ea.1.spa == bytes4 sender then
            if _root_.Link.Arp.mergeOverrides _root_.Link.Station.lockMs s.now.val ea.2 ea.1.sha pkt then
              ({ ea.1 with sha := pkt.sha }, s.now.val)
            else ea
          else ea
        have hlock_unfold :
            (_root_.Link.Arp.receiveWithLock _root_.Link.Station.lockMs s.now.val (q1.station c).st chk
              q1.arp.table pkt).1 =
              if (0x0800, bytes4 target) ∈ (q1.station c).st.addrs then
                (if mergeSpec then table1 else table1 ++ [(⟨0x0800, bytes4 sender, pkt.sha⟩, s.now.val)])
              else table1 := by
          unfold _root_.Link.Arp.receiveWithLock
          have hw6 : (q1.station c).st.hw.length = 6 := by simp [_root_.Link.Calls.State.station, inv1.station_hw, s.address.property]
          rw [hgood_hrd, hhrd1, hfind_eq]
          have hany : (q1.arp.table.any fun ea => ea.1.pro == 2048 && ea.1.spa == bytes4 sender) = mergeSpec := by
            simp only [mergeSpec, _root_.Link.Station.State.tbl, List.any_map, Function.comp_def]
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, chk, hw6, hsha6, bytes4_length,
            and_false, hgood_pro, hspa_eq, htpa_eq]
          by_cases hc : (2048, bytes4 target) ∈ (q1.station c).st.addrs
          · by_cases hop : pkt.op = _root_.Link.Arp.opRequest <;> simp [hc, hop, table1, hany]
          · simp [hc, table1]
        let q1_tbl1 : _root_.Link.Calls.State :=
          { q1 with arp := { q1.arp with table := table1, clock := s.now.val } }
        -- With the cache not holding the sender, `q1` holds no pair for it
        have htable1_unheld : merged = false → table1 = q1.arp.table.map fun ea =>
            if ea.1.pro == 0x0800 && ea.1.spa == bytes4 sender then
              ({ ea.1 with sha := pkt.sha }, s.now.val)
            else ea := by
          intro hm_b
          obtain ⟨-, hnot_held⟩ := hmerge_f hm_b
          exact lockMerge_eq_of_overrides (fun ea member same => absurd same
            (hunheld (fun n hn hr hl e => hnot_held n hn e ⟨hr, hl⟩) ea member))
        have hinv_s2 : StateInv c s2 q1_tbl1 :=
          merge_keeps_inv inv1 hfresh1 hunheld hq1_clk hsha_eq hspa_eq htpa_eq learn_no_spec_post
        let failedAfter (table : _root_.Link.Arp.TimedTable) :=
          if q1.arp.learns (bytes4 sender) s.now.val table then
            q1.failed4.filter (fun row => row.1 != bytes4 sender)
          else q1.failed4
        have oldCooldownAbsent (mergedNow : merged = true) :
            ∀ row ∈ s2.neighbours.val, row.kept = .Empty → row.address = sender →
              row.until.val ≤ s2.now.val := by
          obtain ⟨_, _, read⟩ := hmerge_t mergedNow
          intro row member empty named
          by_contra! live
          have stored := (hinv_s2.nb_arp_cooldown sender row.until.val live).mpr
            ⟨row, member, empty, named, rfl⟩
          have liveBefore : s.now.val < row.until.val := by rwa [hs2_now] at live
          obtain ⟨old, oldMem, oldEmpty, oldNamed, oldDate⟩ :=
            (inv1.nb_arp_cooldown sender row.until.val liveBefore).mp stored
          have expired := inv1.no_failed_of_used read.read (by simp [read.resolved])
            old oldMem oldEmpty (oldNamed.trans read.address.symm)
          omega
        -- Now branch on whether `target` is one of our IPv4 addresses
        by_cases ht_ours : target ∈ s.addresses.val.take s.addresses_len.val
        · -- We ARE the target!
          have oursYes : fictionet_layer_link.Link.ours Mem s1 target = ok true := hours_eq.trans (by simp [ht_ours])
          have hcont : (0x0800, bytes4 target) ∈ (q1.station c).st.addrs := by
            simpa [_root_.Link.Calls.State.station] using (ours_iff_mem_addrs4 inv1 target).mpr ht_ours
          let tbl2 := if mergeSpec then tbl1 else tbl1 ++ [⟨0x0800, bytes4 sender, pkt.sha⟩]
          let table2 := if mergeSpec then table1 else table1 ++ [(⟨0x0800, bytes4 sender, pkt.sha⟩, s.now.val)]
          have htable2_eq : table2 = if mergeSpec then table1 else table1 ++ [(⟨0x0800, bytes4 sender, pkt.sha⟩, s.now.val)] := rfl
          have hlock_ours : (_root_.Link.Arp.receiveWithLock _root_.Link.Station.lockMs s.now.val
              (q1.station c).st chk q1.arp.table pkt).1 = table2 := by
            rw [hlock_unfold, ite_eq_left hcont]
          let q2_tbl : _root_.Link.Calls.State := { q1 with
            arp := { q1.arp with table := table2, clock := s.now.val }
            failed4 := failedAfter table2 }
          -- Step 3: `if merged then ok s2 else learn(s2, sender, sender_link, now, Insert.Peer)`
          have hs3_step : ∃ s3,
              LinkEffect.ArpAdd Mem s2 s.now sender sender_link (LinkEffect.arpAnnounced sender target) merged s3 ∧
              s3.owed = s.owed ∧ s3.owed_start = s.owed_start ∧ s3.owed_len = s.owed_len ∧
              StateInv c s3 q2_tbl ∧ (ArpRequestsRecorded s q → ArpRequestsRecorded s3 q1) := by
            cases hm_b : merged with
            | true =>
              -- Since `merged = true`, `sender` was held in `s`, so by `nb_resolved_in_table`, `mergeSpec = true`!
              obtain ⟨idx, n, row⟩ := hmerge_t hm_b
              have hnaddr := row.address
              obtain ⟨t0, t0_held⟩ := inv1.nb_resolved_in_table n (List.mem_of_getElem? row.read) row.resolved row.live
              have hms : mergeSpec = true := by
                dsimp only [mergeSpec]
                rw [List.any_eq_true]
                refine ⟨⟨0x0800, bytes4 sender, n.link.val.map _root_.Link.ofWire⟩, ?_, by simp⟩
                rw [_root_.Link.Station.State.tbl, List.mem_map]
                exact ⟨(⟨0x0800, bytes4 n.address, n.link.val.map _root_.Link.ofWire⟩, t0), t0_held.mem, by rw [hnaddr]⟩
              have hq2_eq : q2_tbl = { q1_tbl1 with failed4 := failedAfter table1 } := by
                dsimp only [q2_tbl, q1_tbl1]; rw [htable2_eq, hms]; rfl
              obtain ⟨owed2, owedStart2, owedLen2⟩ := hs2_owed
              refine ⟨s2, .merged, owed2, owedStart2, owedLen2, ?_, requests2⟩
              rw [hq2_eq]
              exact LinkStateFrame.inv_frame hinv_s2 [] [.failed4]
                (by frame_same) (by frame_same) (by
                  state_frame_rest
                  case nbArpAttempts =>
                    intro row member pending
                    obtain ⟨bound, history⟩ := hinv_s2.nb_arp_attempts row member pending
                    refine ⟨bound, fun positive => ?_⟩
                    obtain ⟨wanted, attempt⟩ := history positive
                    refine ⟨wanted, ?_⟩
                    unfold failedAfter
                    split
                    · rename_i learned
                      exact attempt.filter_failed4 sender (pending_address_ne_of_learned hinv_s2
                        (by rwa [hs2_now]) row member pending positive)
                    · exact attempt
                  case nbArpWaiting =>
                    intro row member pending
                    have prior := hinv_s2.nb_arp_waiting row member pending
                    refine ⟨fun expiry stored => prior.1 expiry ?_, prior.2⟩
                    change (bytes4 row.address, expiry) ∈ failedAfter table1 at stored
                    unfold failedAfter at stored
                    split at stored
                    · exact (List.mem_filter.mp stored).1
                    · exact stored
                  case nbArpCooldown =>
                    intro address expiry live
                    change (bytes4 address, expiry) ∈ failedAfter table1 ↔ _
                    unfold failedAfter
                    split
                    · exact hinv_s2.arp_cooldown_filter sender (oldCooldownAbsent hm_b) address expiry live
                    · exact hinv_s2.nb_arp_cooldown address expiry live)
            | false =>
              have htable1_eq := htable1_unheld hm_b
              obtain ⟨hs1_eq, hnot_held⟩ := hmerge_f hm_b
              have hnot_held2 : ∀ m ∈ s2.neighbours.val, m.address = sender → ¬ (m.kept = .Resolved ∧ s2.now.val < m.until.val) := by
                rw [hs2_nb, hs1_eq, hs2_now]; exact hnot_held
              have hs2_now' : s.now = s2.now := hs2_now.symm
              have ordinary2 : fictionet_layer_link.Link.arp_group4 Mem s2 sender = ok false :=
                (arp_group4_matches_station s2 station hinv_s2.station_broadcasts sender).trans
                  (congrArg ok senderOrdinary)
              obtain ⟨s3, hlearn2, hs3_f, hs3_used, hs3_hint, hs3_cases⟩ :=
                learn_insert_spec s2 sender sender_link .Peer (LinkEffect.arpAnnounced sender target) nofun ordinary2
                  hnot_held2 hinv_s2.nb_nodup hinv_s2.nb_claims_distinct hinv_s2.nb_used_bound hinv_s2.nb_hint_valid
              have hadd : LinkEffect.ArpAdd Mem s2 s.now sender sender_link (LinkEffect.arpAnnounced sender target) false s3 :=
                .added (by rw [hs2_now']; exact hlearn2)
              obtain ⟨owed3, owedStart3, owedLen3⟩ : s3.owed = s.owed ∧ s3.owed_start = s.owed_start ∧ s3.owed_len = s.owed_len := by
                rw [hs3_f]; exact hs2_owed
              have htbl2_pro : ∀ ea ∈ table2, ea.1.pro = 0x0800 ∧ ea.1.spa.length = 4 ∧ ea.1.sha.length = 6 ∧ ea.2 ≤ s.now.val := by
                intro ea hea
                rw [htable2_eq] at hea
                by_cases hms : mergeSpec
                · simp only [hms, ↓reduceIte] at hea; have := hinv_s2.table_pro ea hea; rwa [hs2_now] at this
                · simp only [hms, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton] at hea
                  rcases hea with h1 | rfl
                  · have := hinv_s2.table_pro ea h1; rwa [hs2_now] at this
                  · exact ⟨rfl, bytes4_length sender, by rw [hsha_eq]; simp [sender_link.property], le_refl _⟩
              have htbl2_nodup : (table2.map (fun ea => ea.1.spa)).Nodup := by
                rw [htable2_eq]
                by_cases hms : mergeSpec
                · simp only [hms, ↓reduceIte]; exact hinv_s2.table_nodup
                · simp only [hms, Bool.false_eq_true, ↓reduceIte, List.map_append, List.map_singleton, List.nodup_append]
                  refine ⟨hinv_s2.table_nodup, List.nodup_singleton _, fun x hx y hy heq => ?_⟩
                  simp only [List.mem_singleton] at hy; subst hy; subst heq
                  obtain ⟨ea, hea, hspa⟩ := List.mem_map.mp hx
                  have hpro := (hinv_s2.table_pro ea hea).1
                  rw [htable1_eq, List.mem_map] at hea
                  obtain ⟨ea0, hea0, rfl⟩ := hea
                  have hpro0 := (inv1.table_pro ea0 hea0).1
                  have hspa0 : ea0.1.spa = bytes4 sender := by
                    split at hspa <;> exact hspa
                  have hms_t : mergeSpec = true := by
                    dsimp only [mergeSpec]; rw [List.any_eq_true]
                    refine ⟨ea0.1, List.mem_map.mpr ⟨ea0, hea0, rfl⟩, by simp [hpro0, hspa0]⟩
                  exact hms hms_t
              have hsender_in_tbl2 : (⟨0x0800, bytes4 sender, pkt.sha⟩, s.now.val) ∈ table2 := by
                rw [htable2_eq]
                by_cases hms : mergeSpec
                · simp only [hms, ↓reduceIte]
                  dsimp only [mergeSpec] at hms
                  obtain ⟨e0, he0, hcond⟩ := List.any_eq_true.mp hms
                  obtain ⟨ea0, hea0, rfl⟩ := List.mem_map.mp he0
                  rw [htable1_eq, List.mem_map]
                  refine ⟨ea0, hea0, ?_⟩
                  have ⟨hp0, hs0⟩ : ea0.1.pro = 0x0800 ∧ ea0.1.spa = bytes4 sender := by
                    simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond
                  simp only [hcond, ↓reduceIte]
                  cases e0' : ea0.1; simp only [e0'] at hp0 hs0 ⊢; rw [hp0, hs0]
                · rw [ite_eq_right_of_eq_false _ _ (eq_false hms)]
                  exact List.mem_append_right _ (List.mem_singleton_self _)
              have learns : q1.arp.learns (bytes4 sender) s.now.val table2 = true := by
                unfold _root_.Link.Station.State.learns
                apply List.any_eq_true.mpr
                refine ⟨_, hsender_in_tbl2, ?_⟩
                have notHeld : (⟨0x0800, bytes4 sender, pkt.sha⟩, s.now.val) ∉ q1.arp.table :=
                  fun member => hunheld
                    (fun n hn hr live named => hnot_held n hn named ⟨hr, live⟩)
                    _ member rfl
                simp [_root_.Link.Eth.etherTypeIPv4, notHeld]
              have table2Waiting (row : Neighbour) (member : row ∈ s2.neighbours.val)
                  (unresolved : isPending row.kept) (different : row.address ≠ sender)
                  (counted : 0 < row.sent.val) (entry : _root_.Link.Arp.Entry × Nat)
                  (found : entry ∈ table2) (same : entry.1.spa = bytes4 row.address) :
                  entry.2 + s2.keep_ms.val ≤ s2.now.val := by
                have prior := (hinv_s2.nb_arp_waiting row member unresolved).2 counted entry
                rw [htable2_eq] at found
                by_cases merges : mergeSpec = true
                · simp only [merges, ↓reduceIte] at found
                  exact prior found same
                · rw [ite_eq_right merges] at found
                  rcases List.mem_append.mp found with old | added
                  · exact prior old same
                  · have value := List.mem_singleton.mp added
                    rw [value] at same
                    exact False.elim (different (bytes4_inj same.symm))
              rcases hs3_cases with ⟨hs3_nb, noSender⟩ | ⟨idx, hidx8, old, asked, origin, hold_get, hold_ok, oldCooldown, hask_same, hask_new, hs3_nb_val, othersUnclaimed⟩
              · -- No place for the sender: the cache stays as it was.
                refine ⟨s3, hadd, owed3, owedStart3, owedLen3, ?_, fun before => (requests2 before).same (congrArg (·.val) hs3_nb)⟩
                exact
                  (LinkStateFrame.inv_frame hinv_s2 [.neighboursUsed, .neighbourHint] [.arpTable, .failed4]
                    (by frame_same [hs3_f, hs2_now, hs3_nb, hs2_keep])
                    (by frame_same)
                    (by
                      state_frame_rest
                      case nbResolvedInTable =>
                        exact fun m hm hmr hmu => by
                            rw [hs3_nb] at hm
                            have hs3_now : s3.now = s2.now := by rw [hs3_f]
                            have hs3_keep : s3.keep_ms = s2.keep_ms := by rw [hs3_f]
                            rw [hs3_now] at hmu
                            obtain ⟨t0, t0_held⟩ := hinv_s2.nb_resolved_in_table m hm hmr hmu
                            refine ⟨t0, { t0_held with mem := ?_, until_eq := by rw [hs3_keep]; exact t0_held.until_eq }⟩
                            dsimp only [q2_tbl]; rw [htable2_eq]
                            by_cases hms : mergeSpec
                            · simp only [hms, ↓reduceIte]; exact t0_held.mem
                            · simp only [hms, Bool.false_eq_true, ↓reduceIte, List.mem_append]; exact Or.inl t0_held.mem
                      case tablePro =>
                        exact fun ea hea => by
                            have hs3_now : s3.now = s.now := by rw [hs3_f, hs2_now]
                            rw [hs3_now]; exact htbl2_pro ea hea
                      case tableNodup =>
                        exact htbl2_nodup
                      case nbArpAttempts =>
                        intro row member pending
                        rw [hs3_nb] at member
                        obtain ⟨bound, history⟩ := hinv_s2.nb_arp_attempts row member pending
                        refine ⟨bound, fun positive => ?_⟩
                        obtain ⟨wanted, attempt⟩ := history positive
                        refine ⟨wanted, ?_⟩
                        simp only [q2_tbl, failedAfter, learns, ↓reduceIte]
                        exact attempt.filter_failed4 sender (noSender row member
                          (.inl (LinkEffect.isPending_ne_empty pending)))
                      case nbArpWaiting =>
                        exact fun row member unresolved => by
                            rw [hs3_nb] at member
                            have room : row.kept ≠ .Empty := LinkEffect.isPending_ne_empty unresolved
                            have old := (hinv_s2.nb_arp_waiting row member unresolved).1
                            have clock : s3.now = s2.now := by rw [hs3_f]
                            have keep : s3.keep_ms = s2.keep_ms := by rw [hs3_f]
                            refine ⟨fun expiry prior => by
                              rw [clock]
                              change (bytes4 row.address, expiry) ∈ failedAfter table2 at prior
                              simp only [failedAfter, learns, ↓reduceIte] at prior
                              exact old expiry (List.mem_filter.mp prior).1, ?_⟩
                            rw [clock, keep]
                            exact table2Waiting row member unresolved (noSender row member (.inl room))
                      case nbArpCooldown =>
                        intro address expiry live
                        have clock : s3.now = s2.now := by rw [hs3_f]
                        rw [clock] at live
                        rw [hs3_nb]
                        change (bytes4 address, expiry) ∈ failedAfter table2 ↔ _
                        simp only [failedAfter, learns, ↓reduceIte]
                        exact hinv_s2.arp_cooldown_filter sender
                          (fun row member empty named => Nat.le_of_not_gt (fun live =>
                            noSender row member (.inr live) named)) address expiry live
                      case nbUsedBound => exact hs3_used
                      case nbHintValid => exact hs3_hint))
              · -- Inserted at slot `idx` in `s3.neighbours`
                let n_ins : Neighbour :=
                  LinkEffect.learnedRow sender sender_link (LinkEffect.learnUntil s2.now s2.keep_ms) s2.now asked origin
                have hs3_now : s3.now = s.now := by rw [hs3_f, hs2_now]
                have hs3_keep : s3.keep_ms = s.keep_ms := by rw [hs3_f, hs2_keep]
                have slot : idx < s2.neighbours.val.length := by rwa [nb_len_8]
                have claims : ArpClaimsDistinct (s2.neighbours.val.set idx n_ins) s2.now :=
                  hinv_s2.nb_claims_distinct.write slot (fun j distinct row read _ claimed =>
                    (othersUnclaimed j distinct row read claimed).symm)
                have hask_le : ∀ a : U64, asked = .At a → a.val ≤ s.now.val := by
                  intro a ha
                  by_cases hsame : old.address = sender ∧ (old.kept ≠ .Empty ∨ s2.now.val < old.until.val)
                  · obtain ⟨askedOld, -⟩ := hask_same hsame
                    rw [askedOld] at ha
                    have := hinv_s2.nb_asked_le old (List.mem_of_getElem? hold_get) a ha
                    rwa [hs2_now] at this
                  · obtain ⟨askedNever, -⟩ := hask_new hsame
                    rw [askedNever] at ha; cases ha
                have requests3 (before : ArpRequestsRecorded s q) : ArpRequestsRecorded s3 q1 := by
                  refine (requests2 before).write hs3_nb_val (fun at_ actual => ?_)
                  change asked = .At at_ at actual
                  change (bytes4 sender, at_.val) ∈ q1.arp.asked
                  by_cases same : old.address = sender ∧ (old.kept ≠ .Empty ∨ s2.now.val < old.until.val)
                  · rw [← same.1]
                    exact requests2 before old (List.mem_of_getElem? hold_get) at_
                      ((hask_same same).1.symm.trans actual)
                  · rw [(hask_new same).1] at actual
                    cases actual
                refine ⟨s3, hadd, owed3, owedStart3, owedLen3, ?_, requests3⟩
                exact
                  (LinkStateFrame.inv_frame hinv_s2 [.neighbours, .neighboursUsed, .neighbourHint] [.arpTable, .failed4]
                    (by frame_same [hs3_f, hs3_now, hs3_nb_val, hsha_eq, hs2_now, hs2_keep, hs3_keep])
                    (by frame_same)
                    (by
                      state_frame_rest
                      case nbNodup =>
                        intro i j _ _ different row other here there used otherUsed
                        rw [hs3_nb_val] at here there
                        exact claims i j different row other here there (.inl used) (.inl otherUsed)
                      case nbClaimsDistinct =>
                        rw [hs3_nb_val, hs3_now, ← hs2_now]
                        exact claims
                      case nbResolvedInTable =>
                        exact fun m hm hmr hmu => by
                            rw [hs3_now] at hmu; rw [hs3_nb_val] at hm
                            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                            by_cases hji : j = idx
                            · subst hji; rw [List.getElem_set_self] at hmr hmu ⊢
                              refine ⟨s.now.val, { mem := by simpa [hsha_eq, LinkEffect.learnedRow] using hsender_in_tbl2,
                                                   until_eq := ?_, updated_eq := by rw [← hs2_now]; rfl }⟩
                              simp only [LinkEffect.learnedRow, LinkEffect.learnUntil]
                              rw [Library.u64_saturating_add_val, hs2_now, hs2_keep, hs3_keep]
                            · rw [List.getElem_set_ne (Ne.symm hji)] at hmr hmu ⊢
                              have hj0 : j < s2.neighbours.val.length := by rw [List.length_set] at hj; exact hj
                              obtain ⟨t0, t0_held⟩ := hinv_s2.nb_resolved_in_table _ (List.getElem_mem hj0) hmr (by rw [hs2_now]; exact hmu)
                              refine ⟨t0, { t0_held with mem := ?_, until_eq := by rw [hs3_keep, ← hs2_keep]; exact t0_held.until_eq }⟩
                              dsimp only [q2_tbl]; rw [htable2_eq]
                              by_cases hms : mergeSpec
                              · rw [ite_eq_left_of_eq_true _ _ (eq_true hms)]; exact t0_held.mem
                              · rw [ite_eq_right_of_eq_false _ _ (eq_false hms)]; exact List.mem_append_left _ t0_held.mem
                      case tablePro =>
                        exact fun ea hea => by rw [hs3_now]; exact htbl2_pro ea hea
                      case tableNodup =>
                        exact htbl2_nodup
                      case askedBound =>
                        exact fun p hp => by
                            rw [hs3_now]
                            rcases hinv_s2.asked_bound p hp with ⟨m, hm_mem, hmk, hma, a, hmask, hpa⟩ | h1000
                            · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm_mem
                              by_cases hji : j = idx
                              · subst hji
                                have hmj : s2.neighbours.val[j] = old := by rw [List.getElem?_eq_getElem hj] at hold_get; exact Option.some.inj hold_get
                                rw [hmj] at hmk hma hmask
                                rcases hold_ok with hke | haddr | ⟨-, hsp⟩
                                · exact absurd hke hmk
                                · left
                                  obtain ⟨hask_eq, -⟩ := hask_same ⟨haddr, .inl hmk⟩
                                  refine ⟨n_ins, ?_, by simp [n_ins, LinkEffect.learnedRow], by dsimp [n_ins, LinkEffect.learnedRow]; rw [← haddr]; exact hma, a, by dsimp [n_ins, LinkEffect.learnedRow]; rw [hask_eq]; exact hmask, hpa⟩
                                  rw [hs3_nb_val]
                                  have hmem' : (s2.neighbours.val.set j n_ins)[j]'(by rw [List.length_set]; exact hj) ∈ _ := List.getElem_mem _
                                  rwa [List.getElem_set_self] at hmem'
                                · right
                                  rw [hmask, hs2_now] at hsp; omega
                              · left
                                refine ⟨s2.neighbours.val[j], ?_, hmk, hma, a, hmask, hpa⟩
                                rw [hs3_nb_val]
                                have hmem' : (s2.neighbours.val.set idx n_ins)[j]'(by rw [List.length_set]; exact hj) ∈ _ := List.getElem_mem _
                                rwa [List.getElem_set_ne (Ne.symm hji)] at hmem'
                            · exact Or.inr (by rw [← hs2_now]; exact h1000)
                      case nbAskedLe =>
                        exact fun m hm a hma => by
                            rw [hs3_now]; rw [hs3_nb_val] at hm
                            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                            by_cases hji : j = idx
                            · subst hji; rw [List.getElem_set_self] at hma; exact hask_le a hma
                            · rw [List.getElem_set_ne (Ne.symm hji)] at hma
                              have := hinv_s2.nb_asked_le _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) a hma
                              rwa [hs2_now] at this
                      case nbEmptySpaced =>
                        exact fun m hm he a hma => by
                            rw [hs3_now]; rw [hs3_nb_val] at hm
                            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                            by_cases hji : j = idx
                            · subst hji; rw [List.getElem_set_self] at he; cases he
                            · rw [List.getElem_set_ne (Ne.symm hji)] at he hma
                              have := hinv_s2.nb_empty_spaced _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) he a hma
                              rwa [hs2_now] at this
                      case arpDueBound =>
                        exact fun hp m hm hmk hmw => by
                            rw [hs3_nb_val] at hm
                            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                            by_cases hji : j = idx
                            · subst hji; rw [List.getElem_set_self] at hmk; cases hmk
                            · rw [List.getElem_set_ne (Ne.symm hji)] at hmk hmw ⊢
                              have hj0 : j < s2.neighbours.val.length := by rw [List.length_set] at hj; exact hj
                              have hb := hinv_s2.arp_due_bound (by rw [hs3_f] at hp; exact hp) _ (List.getElem_mem hj0) hmk hmw
                              have hdue_eq : s3.arp_due = s2.arp_due := by rw [hs3_f]
                              rw [hdue_eq]; exact hb
                      case nbWantUnicast =>
                        exact fun m hm hmk hmw => by
                            rw [hs3_nb_val] at hm
                            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                            by_cases hji : j = idx
                            · subst hji; rw [List.getElem_set_self] at hmk; cases hmk
                            · rw [List.getElem_set_ne (Ne.symm hji)] at hmk hmw ⊢
                              exact hinv_s2.nb_want_unicast _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) hmk hmw
                      case nbArpUnresolvedWanted =>
                        exact fun row member unresolved => by
                            rw [hs3_nb_val] at member
                            rcases List.mem_or_eq_of_mem_set member with prior | rfl
                            · exact hinv_s2.nb_arp_unresolved_wanted row prior unresolved
                            · cases unresolved
                      case nbArpAttempts =>
                        intro row member pending
                        rw [hs3_nb_val] at member
                        obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem member
                        by_cases selected : j = idx
                        · subst j
                          rw [List.getElem_set_self] at pending
                          cases pending
                        · rw [List.getElem_set_ne (Ne.symm selected)] at pending ⊢
                          have was : j < s2.neighbours.val.length := by rwa [List.length_set] at inside
                          obtain ⟨bound, history⟩ := hinv_s2.nb_arp_attempts _ (List.getElem_mem was) pending
                          refine ⟨bound, fun positive => ?_⟩
                          obtain ⟨wanted, attempt⟩ := history positive
                          refine ⟨wanted, ?_⟩
                          simp only [q2_tbl, failedAfter, learns, ↓reduceIte]
                          exact attempt.filter_failed4 sender (othersUnclaimed j (Ne.symm selected) _
                            (List.getElem?_eq_getElem was) (.inl (LinkEffect.isPending_ne_empty pending)))
                      case nbArpWaiting =>
                        exact fun row member unresolved => by
                            rw [hs3_nb_val] at member
                            obtain ⟨j, inside, rfl⟩ := List.getElem_of_mem member
                            by_cases sameIndex : j = idx
                            · subst j
                              rw [List.getElem_set_self] at unresolved
                              cases unresolved
                            · rw [List.getElem_set_ne (Ne.symm sameIndex)] at unresolved ⊢
                              have oldInside : j < s2.neighbours.val.length := by rwa [List.length_set] at inside
                              let prior := s2.neighbours.val[j]
                              have member := List.getElem_mem oldInside
                              have notEmpty : prior.kept ≠ .Empty := LinkEffect.isPending_ne_empty unresolved
                              have different : prior.address ≠ sender :=
                                othersUnclaimed j (Ne.symm sameIndex) prior
                                  (List.getElem?_eq_getElem oldInside) (.inl notEmpty)
                              have oldWaiting := (hinv_s2.nb_arp_waiting prior member unresolved).1
                              have clock : s3.now = s2.now := by rw [hs3_f]
                              have keep : s3.keep_ms = s2.keep_ms := by rw [hs3_f]
                              refine ⟨fun expiry recorded => by
                                rw [clock]
                                change (bytes4 prior.address, expiry) ∈ failedAfter table2 at recorded
                                simp only [failedAfter, learns, ↓reduceIte] at recorded
                                exact oldWaiting expiry (List.mem_filter.mp recorded).1, ?_⟩
                              rw [clock, keep]
                              exact table2Waiting prior member unresolved different
                      case nbArpCooldown =>
                        intro address expiry live
                        have clock : s3.now = s2.now := by rw [hs3_f]
                        rw [clock] at live
                        rw [hs3_nb_val]
                        change (bytes4 address, expiry) ∈ failedAfter table2 ↔ _
                        simp only [failedAfter, learns, ↓reduceIte]
                        exact hinv_s2.arp_cooldown_learn sender idx n_ins slot rfl rfl
                          (fun row read empty => by
                            rw [hold_get] at read
                            obtain rfl := Option.some.inj read
                            exact oldCooldown empty) claims address expiry live
                      case nbUsedBound => exact hs3_used
                      case nbHintValid => exact hs3_hint))
          obtain ⟨s3, hs3_run, hs3_ow, hs3_st, hs3_len, hinv3, requests3⟩ := hs3_step
          let q2Received : _root_.Link.Calls.State := { q2_tbl with arp := { q2_tbl.arp with
            unanswered := q1.arp.unansweredAfter (bytes4 sender) s.now.val table2 } }
          have hinv3Received : StateInv c s3 q2Received :=
            record_arp_learning hinv3 q1.arp (bytes4 sender) s.now.val
              (hinv3.clock_eq : s.now.val = s3.now.val) rfl
          by_cases hop1 : core.num.U16.from_be_bytes decoded.header.operation = 1#u16
          · have hpkt_op1 : pkt.op = 1 := by simp [pkt, hop1]
            let arpOut : ArpOut := { operation := 2#u16, target_link := sender_link, target := sender, sender := target }
            obtain ⟨s4, owe_spec_post⟩ :=
              owe_spec s3 (.Arp arpOut) (by rw [hs3_st]; exact inv1.owed_start_lt) (by rw [hs3_len]; exact howed_lt)
            have howe := owe_spec_post.run
            have hs4_st := owe_spec_post.owed_start_eq
            have hs4_len := owe_spec_post.len_inc
            have hs4_f := owe_spec_post.frame
            have hs4_ring := owe_spec_post.ring
            let rp : _root_.Link.Arp.Reply :=
              ⟨pkt.sha, { pkt with op := 2, sha := (q1.station c).st.hw, spa := bytes4 target, tha := pkt.sha, tpa := bytes4 sender }⟩
            let owedItem : _root_.Link.Station.Owed := ⟨(q1.station c).st, chk, q1.arp.tbl, tbl2, pkt, rp⟩
            obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q1.nd s.now.val
            let q' : _root_.Link.Calls.State :=
              { q2Received with
                arp := { q2Received.arp with owed := q1.arp.owed ++ [owedItem] }
                nd := { q1.nd with missedDeadline := m } }
            have hrecv_eq : _root_.Link.Arp.receive (q1.station c).st chk q1.arp.tbl pkt = (tbl2, some rp) := by
              rw [hrecv_unfold]; simp [hcont, hpkt_op1, tbl2, rp, mergeSpec, tbl1]
            have hstep : _root_.Link.Calls.Step c q1 (.station (.arp b f s.now.val chk pkt)) q' := by
              refine LinkStep.station_iff.mpr ⟨q'.arp, m, { station := (LinkStationStep.arp_iff.mpr { receives := hrec, recognized := hrecog, hln := rfl, parses := by rw [hof, hok], clock_le := by rw [hq1_clk], adds_or_unasked := Or.inl rfl, sender_ordinary := senderOk q1 (by simp [_root_.Link.Calls.State.station, inv1.station_hw]), next := ?_ }), missed := hm, next := ?_, ip_not_nd := (fun _ _ _ h => by cases h), medium := Or.inr inv1.bareIp_false }⟩
              · rw [hrecv_eq, hlock_ours, hspa_eq]; rfl
              · dsimp only; rw [hspa_eq]
            have hrel_item : ArpOwedRel (s3.address.val.map _root_.Link.ofWire) arpOut owedItem := by
              refine ⟨rfl, inv1.station_hrd, hinv3.station_hw, hsha_eq, ?_, hwf, hrecv_eq⟩
              simp [owedItem, rp, arpOut, hgood_hrd, hgood_pro, hsha_eq, hinv3.station_hw, _root_.Link.Calls.State.station]
            let qfin : _root_.Link.Calls.State := q'
            have hinv4 : StateInv c s4 qfin :=
              (LinkStateFrame.inv_frame hinv3Received [.owed, .owedLen] [.arpOwed, .ndMissedDeadline]
                (by frame_same [hs4_f, hs4_st, hs4_len, hs3_len, hs4_ring])
                (by frame_same)
                (by
                  state_frame_rest
                  case owedLenLe =>
                    rw [hs4_len, hs3_len]; omega
                  case deferredNowFresh =>
                    exact deferredNowFresh_push hinv3.deferred_now_fresh (by rw [hs4_f]) (by rw [hs4_f])
                      (by rw [hs4_f]) (.Arp arpOut) hs4_ring (fun _ h => by cases h)
                  case owedArpRel =>
                    have haddr_eq : s4.address = s3.address := by rw [hs4_f]
                    rw [haddr_eq, hs4_ring]
                    unfold owedArps; rw [List.filterMap_append]
                    have happ : ∀ {α β : Type} {R : α → β → Prop} {a₁ a₂ b₁ b₂},
                        List.Forall₂ R a₁ b₁ → List.Forall₂ R a₂ b₂ → List.Forall₂ R (a₁ ++ a₂) (b₁ ++ b₂) := by
                      intro _ _ _ _ _ _ _ h1 h2; induction h1 with
                      | nil => simpa using h2
                      | cons h _ ih => exact .cons h ih
                    exact happ hinv3.owed_arp_rel (.cons hrel_item .nil)
                  case owedNdRel =>
                    have haddr_eq : s4.address = s3.address := by rw [hs4_f]
                    have hnow_eq : s4.now = s3.now := by rw [hs4_f]
                    rw [haddr_eq, hnow_eq, hs4_ring]
                    unfold owedNds; rw [List.filterMap_append]
                    obtain ⟨d, lv, h1, h2, h3⟩ := hinv3.owed_nd_rel
                    refine ⟨d, lv, h1, fun x hx => ?_,
                      by simpa [owedNds] using h3.imp (fun _ _ h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned, q'] using h)⟩
                    exact (h2 x hx).imp_right (.imp_left fun hmd => hm.mpr (Or.inl hmd))))
            obtain ⟨es2, hruns2, hsil2⟩ : ∃ es2, Machines.Rfc.Runs (fun x => x = q') (_root_.Link.Calls.Step c) es2 q' ∧
                ∀ e ∈ es2, LinkSilentUntimed c e := ⟨[], .nil rfl, by simp⟩
            have sides := arp_runs_sides (es1 := es1) (es2 := es2)
              (ev := .station (.arp b f s.now.val chk pkt)) (now := s.now.val) (b := b)
              hsil1
              hsil2 rfl rfl rfl rfl rfl
            exact ⟨s4, es1 ++ [.station (.arp b f s.now.val chk pkt)] ++ es2, qfin, { run := (LinkEffect.arp_effect Mem s s.now p _).mpr (.toUs header usable hsp htp ordinary targetOrdinary hlearn1 oursYes hs3_run (.request ((hu16_get _).trans (congrArg ok hop1)) howe)), runs := runs_append (.snoc hruns1 hstep) hruns2, below_out := sides.below_eq, above_out := sides.above_nil, up_out := sides.up_nil, down_out := sides.down_nil, time_ok := sides.time_ok, inv := hinv4, requests_recorded := fun before => (requests3 before).same (by rw [hs4_f]) }⟩
          · have hpkt_op_ne : pkt.op ≠ 1 := fun e => hop1 (UScalar.eq_of_val_eq e)
            have hrecv_eq : _root_.Link.Arp.receive (q1.station c).st chk q1.arp.tbl pkt = (tbl2, none) := by
              rw [hrecv_unfold]; simp [hcont, hpkt_op_ne, tbl2, mergeSpec, tbl1]
            obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q1.nd s.now.val
            let q2_tbl' : _root_.Link.Calls.State := { q2Received with nd := { q1.nd with missedDeadline := m } }
            have hstep : _root_.Link.Calls.Step c q1 (.station (.arp b f s.now.val chk pkt)) q2_tbl' := by
              refine LinkStep.station_iff.mpr ⟨q2Received.arp, m, { station := (LinkStationStep.arp_iff.mpr { receives := hrec, recognized := hrecog, hln := rfl, parses := by rw [hof, hok], clock_le := by rw [hq1_clk], adds_or_unasked := Or.inl rfl, sender_ordinary := senderOk q1 (by simp [_root_.Link.Calls.State.station, inv1.station_hw]), next := ?_ }), missed := hm, next := ?_, ip_not_nd := (fun _ _ _ h => by cases h), medium := Or.inr inv1.bareIp_false }⟩
              · rw [hrecv_eq, hlock_ours, hspa_eq]
                simp only [Option.map_none, Option.toList_none, List.append_nil]
                rfl
              · dsimp only; rw [hspa_eq]
            obtain ⟨es2, hruns2, hsil2⟩ : ∃ es2, Machines.Rfc.Runs (fun x => x = q2_tbl') (_root_.Link.Calls.Step c) es2 q2_tbl' ∧
                ∀ e ∈ es2, LinkSilentUntimed c e := ⟨[], .nil rfl, by simp⟩
            have sides := arp_runs_sides (es1 := es1) (es2 := es2)
              (ev := .station (.arp b f s.now.val chk pkt)) (now := s.now.val) (b := b)
              hsil1
              hsil2 rfl rfl rfl rfl rfl
            exact ⟨s3, es1 ++ [.station (.arp b f s.now.val chk pkt)] ++ es2, _, { run := (LinkEffect.arp_effect Mem s s.now p _).mpr (.toUs header usable hsp htp ordinary targetOrdinary hlearn1 oursYes hs3_run (.other (hu16_get _) hop1)), runs := runs_append (.snoc hruns1 hstep) hruns2, below_out := sides.below_eq, above_out := sides.above_nil, up_out := sides.up_nil, down_out := sides.down_nil, time_ok := sides.time_ok, inv := hinv3Received.with_missedDeadline m (fun h => hm.mpr (Or.inl h)), requests_recorded := requests3 }⟩
        · -- We are NOT the target
          have oursNo : fictionet_layer_link.Link.ours Mem s1 target = ok false := hours_eq.trans (by simp [ht_ours])
          have hnot_cont : (0x0800, bytes4 target) ∉ (q1.station c).st.addrs := by
            intro h
            exact ht_ours ((ours_iff_mem_addrs4 inv1 target).mp (by simpa [_root_.Link.Calls.State.station] using h))
          have noMergeWhenLearned : q1.arp.learns (bytes4 sender) s.now.val table1 = true → merged = true := by
            intro learned
            cases decision : merged with
            | true => rfl
            | false =>
              unfold _root_.Link.Station.State.learns at learned
              obtain ⟨entry, member, conditions⟩ := List.any_eq_true.mp learned
              simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at conditions
              rw [htable1_unheld decision] at member
              obtain ⟨prior, priorMem, result⟩ := List.mem_map.mp member
              obtain ⟨_, absent⟩ := hmerge_f decision
              have different := hunheld
                (fun n hn resolved live named => absent n hn named ⟨resolved, live⟩) prior priorMem
              simp only [beq_iff_eq, Bool.and_eq_true] at result
              rw [ite_eq_right (fun same => different same.2)] at result
              have named := conditions.2.1
              rw [← result] at named
              exact False.elim (different named)
          obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q1.nd s.now.val
          let qa : _root_.Link.Calls.State :=
            { q1_tbl1 with
              arp := { q1_tbl1.arp with
                unanswered := q1.arp.unansweredAfter (bytes4 sender) s.now.val table1 }
              nd := { q1.nd with missedDeadline := m }
              failed4 := failedAfter table1 }
          have received : StateInv c s2 qa := by
            have prior := (record_arp_learning hinv_s2 q1.arp (bytes4 sender) s.now.val
              (hinv_s2.clock_eq : s.now.val = s2.now.val) rfl).with_missedDeadline m
                (fun h => hm.mpr (Or.inl h))
            have cooldown := prior.nb_arp_cooldown
            refine LinkStateFrame.inv_frame prior [] [.failed4] (by frame_same) (by frame_same) ?_
            state_frame_rest
            case nbArpAttempts =>
              intro row member pending
              obtain ⟨bound, history⟩ := prior.nb_arp_attempts row member pending
              refine ⟨bound, fun positive => ?_⟩
              obtain ⟨wanted, attempt⟩ := history positive
              refine ⟨wanted, ?_⟩
              change ArpFailureAttemptHistory { qa with failed4 := failedAfter table1 } row
              unfold failedAfter
              split
              · rename_i learned
                exact attempt.filter_failed4 sender (pending_address_ne_of_learned hinv_s2
                  (by rwa [hs2_now]) row member pending positive)
              · exact attempt
            case nbArpWaiting =>
              intro row member pending
              have waiting := prior.nb_arp_waiting row member pending
              refine ⟨fun expiry stored => waiting.1 expiry ?_, waiting.2⟩
              change (bytes4 row.address, expiry) ∈ failedAfter table1 at stored
              unfold failedAfter at stored
              split at stored
              · exact (List.mem_filter.mp stored).1
              · exact stored
            case nbArpCooldown =>
              intro address expiry live
              change (bytes4 address, expiry) ∈ failedAfter table1 ↔ _
              unfold failedAfter
              split
              · rename_i learned
                exact prior.arp_cooldown_filter sender (oldCooldownAbsent (noMergeWhenLearned learned))
                  address expiry live
              · exact cooldown address expiry live
          have hstep : _root_.Link.Calls.Step c q1 (.station (.arp b f s.now.val chk pkt)) qa := by
            refine LinkStep.station_iff.mpr ⟨qa.arp, m, { station := (LinkStationStep.arp_iff.mpr { receives := hrec, recognized := hrecog, hln := rfl, parses := by rw [hof, hok], clock_le := by rw [hq1_clk], adds_or_unasked := Or.inl rfl, sender_ordinary := senderOk q1 (by simp [_root_.Link.Calls.State.station, inv1.station_hw]), next := ?_ }), missed := hm, next := ?_, ip_not_nd := (fun _ _ _ h => by cases h), medium := Or.inr inv1.bareIp_false }⟩
            · rw [hrecv_unfold, hlock_unfold, hspa_eq]; simp [hnot_cont, qa, q1_tbl1, table1]
            · dsimp only; rw [hspa_eq]
          obtain ⟨es2, hruns2, hsil2⟩ : ∃ es2, Machines.Rfc.Runs (fun x => x = qa) (_root_.Link.Calls.Step c) es2 qa ∧
              ∀ e ∈ es2, LinkSilentUntimed c e := ⟨[], .nil rfl, by simp⟩
          have sides := arp_runs_sides (es1 := es1) (es2 := es2)
            (ev := .station (.arp b f s.now.val chk pkt)) (now := s.now.val) (b := b)
            hsil1
            hsil2 rfl rfl rfl rfl rfl
          exact ⟨s2, es1 ++ [.station (.arp b f s.now.val chk pkt)] ++ es2, _, { run := (LinkEffect.arp_effect Mem s s.now p _).mpr (.elsewhere header usable hsp htp ordinary targetOrdinary hlearn1 oursNo), runs := runs_append (.snoc hruns1 hstep) hruns2, below_out := sides.below_eq, above_out := sides.above_nil, up_out := sides.up_nil, down_out := sides.down_nil, time_ok := sides.time_ok, inv := received, requests_recorded := requests2 }⟩

end LinkLayerArp
