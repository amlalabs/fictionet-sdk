import LinkLayer.Effect.Arp
import LinkLayer.Effect.ArpFrame
import LinkLayer.Effect.AskedBy
import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Arp.Emit
import LinkLayer.Lemmas.Arp.Held
import LinkLayer.Lemmas.Arp.Insert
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

variable {lm : _root_.Link.Calls.LinkMemory}

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer
attribute [local instance] LinkLayerArp.instDecidableEqWant_linkLayer

/-- What `arp_spec` gives about `s'`, `es`, `q'`. -/
structure ArpSpecPost (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) (b : _root_.Link.Bytes) (p : Slice U8) (s' : lm.State) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : fictionet_layer_link.Link.arp lm.mem s s.now p = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  below_out : (es.flatMap (_root_.Link.Calls.rfc c).below) = [.frame b]
  above_out : (es.flatMap (_root_.Link.Calls.rfc c).above) = []
  up_out : (es.flatMap (_root_.Link.Calls.rfc c).up) = []
  down_out : (es.flatMap (_root_.Link.Calls.rfc c).down) = []
  time_ok : (∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some s.now.val)
  inv : StateInv c s' q'
  requests_recorded : ArpRequestsRecorded s q → ArpRequestsRecorded s' q'
  keeps : ∀ e ∈ es, KeepsPlaces e := by simp [KeepsPlaces]

theorem arp_spec {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (b : _root_.Link.Bytes) (f : _root_.Link.Eth.Frame) (p : Slice U8)
    (hrec : _root_.Link.Eth.Receives b (.ok f))
    (hrecog : c.station.recog.Recognizes f.dst) (htag : f.NoVlan)
    (hpay : f.payload = .typed _root_.Link.Eth.etherTypeArp (p.val.map _root_.Link.ofWire))
    (read : ¬ ArpUnread s p) :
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
    exact ⟨s, [.station (.arpBad b f .truncated)], q, { run := (LinkEffect.arp_effect lm.mem s s.now p _).mpr (.undecoded hdec), runs := show Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) ([] ++ [_]) q from .snoc (.nil rfl) hstep, below_out := rfl, above_out := rfl, up_out := rfl, down_out := rfl, time_ok := fun ev hev => by simp at hev; subst hev; exact Or.inl rfl, inv := inv, requests_recorded := id }⟩
  | Ok decoded =>
    obtain ⟨hok, hwf, hsha_len, hspa_len, hsh_b, hsh_l, hsp_b, hsp_l, htp_b, htp_l, hth_b, hth_l⟩ :=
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
    have hignore : fictionet_layer_link.Link.arp lm.mem s s.now p = ok s →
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
      exact ⟨s, hignore ((LinkEffect.arp_effect lm.mem s s.now p _).mpr (.refused hdec (hu16_get _) (hu16_get _) hbad_hdr)) (hrec_eq q.arp.tbl) (congrArg Prod.fst (receiveWithLock_of_ignores hrec_eq))⟩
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
        exact ⟨s, hignore ((LinkEffect.arp_effect lm.mem s s.now p _).mpr (.unaddressed hdec (hu16_get _) (hu16_get _) (Bool.eq_false_iff.mpr hbad_hdr) h0)) (hrec_eq q.arp.tbl) (congrArg Prod.fst (receiveWithLock_of_ignores hrec_eq))⟩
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
            run := (LinkEffect.arp_effect lm.mem s s.now p _).mpr (.badSender header unusable)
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
            run := (LinkEffect.arp_effect lm.mem s s.now p _).mpr (.groupSender header usable hsp htp (senderRead.trans (congrArg ok senderGroup)))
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
            run := (LinkEffect.arp_effect lm.mem s s.now p _).mpr (.groupTarget header usable hsp htp (senderRead.trans (congrArg ok senderOrdinary0)) (targetRead.trans (congrArg ok targetGroup)))
            runs := .snoc (log := []) (.nil rfl) (discardStep (Or.inl ⟨hgood_pro, Or.inr (by rw [htpa_eq]; exact targetGroup)⟩))
            below_out := rfl, above_out := rfl, up_out := rfl, down_out := rfl
            time_ok := fun e member => by
              simp only [List.mem_singleton] at member
              subst member
              exact Or.inl rfl
            inv := inv, requests_recorded := id }⟩
        have targetOrdinary : fictionet_layer_link.Link.arp_group4 lm.mem s target = ok false :=
          targetRead.trans (congrArg ok (Bool.eq_false_iff.mpr targetGroup))
        have senderOrdinary : station.ipv4ArpGroup (bytes4 sender) = false :=
          Bool.eq_false_iff.mpr senderGroup
        have ordinary : fictionet_layer_link.Link.arp_group4 lm.mem s sender = ok false :=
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
        have hsil1 : ∀ e ∈ es1, QuietAt c s.now.val e := by
          intro e he
          rcases List.mem_append.mp he with h | h
          · refine ⟨inv.clock_eq ▸ (flush_expired_post.silent e h).silentAt, ?_⟩
            obtain ⟨_, _, rfl⟩ := flush_expired_post.flushes e h
            trivial
          · exact ⟨(forget_post.quiet e h).silentAt _, keeps_of_untimed (forget_post.quiet e h).time_eq⟩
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
        -- What the packet is to this host
        obtain ⟨target_link, hthl, hthlv⟩ := LinkStationSend.ok_of_spec
          (LinkStationSend.six_spec p decoded.target_hardware.start (by simp [Slice.length]; omega))
        have htha_eq : pkt.tha = target_link.val.map _root_.Link.ofWire := by
          have : decoded.target_hardware.end.val - decoded.target_hardware.start.val = 6 := by omega
          simp only [pkt, this, hthlv]
        have hown : (q1.station c).st.addrs.contains (pkt.pro, pkt.tpa) =
            decide (target ∈ s.addresses.val.take s.addresses_len.val) := by
          rw [hgood_pro, htpa_eq, Bool.eq_iff_iff, List.contains_iff_mem, decide_eq_true_iff]
          simpa [_root_.Link.Calls.State.station] using ours_iff_mem_addrs4 inv1 target
        obtain ⟨heard, reads, hears⟩ : ∃ heard, LinkEffect.ArpHeard lm.mem s p decoded sender_link sender target
            (decide (target ∈ s.addresses.val.take s.addresses_len.val)) heard ∧ Hears (q1.station c).st pkt heard :=
          ⟨_, .reads (hu16_get _) (ours_spec s target inv.addrs4_len) hthl, hears_arpHeard rfl hsha_eq htha_eq hspa_eq htpa_eq hown⟩
        -- Step 1: `merge(..., Insert.No)`
        obtain ⟨merged, s1, merge_no_spec_post⟩ :=
          merge_no_spec s sender sender_link heard ordinary
            inv1.nb_nodup inv1.nb_used_bound inv1.nb_hint_valid
        have hlearn1 := merge_no_spec_post.run
        have hs1_f := merge_no_spec_post.frame
        have hmerge_f := merge_no_spec_post.merge_false
        have hmerge_t := merge_no_spec_post.merge_true
        have hs1_now : s1.now = s.now := by rw [hs1_f]
        have hs1_keep : s1.keep_ms = s.keep_ms := by rw [hs1_f]
        have hs1_addrs : s1.addresses = s.addresses ∧ s1.addresses_len = s.addresses_len := ⟨by rw [hs1_f], by rw [hs1_f]⟩
        have hs1_owed : s1.owed = s.owed ∧ s1.owed_start = s.owed_start ∧ s1.owed_len = s.owed_len :=
          ⟨by rw [hs1_f], by rw [hs1_f], by rw [hs1_f]⟩
        -- The state after `merge(..., Insert.No)`
        let s2 : lm.State := s1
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
            cases locked : mergeLocks heard row sender_link s.now with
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
        -- The merge of `tbl1` over the timed table
        let mergeSpec := q1.arp.tbl.any fun e => e.pro == 0x0800 && e.spa == bytes4 sender
        let tbl1 := q1.arp.tbl.map fun e =>
          if e.pro == 0x0800 && e.spa == bytes4 sender then { e with sha := pkt.sha } else e
        -- RFC 826's merge under the lock (call 7)
        let table1 := q1.arp.table.map fun ea =>
          if ea.1.pro == 0x0800 && ea.1.spa == bytes4 sender then
            if _root_.Link.Arp.mergeOverrides _root_.Link.Station.lockMs s.now.val ea.2.changed ea.1.sha (q1.station c).st pkt then
              ({ ea.1 with sha := pkt.sha },
                ea.2.merge s.now.val (ea.1.sha != pkt.sha) (_root_.Link.Arp.confirms (q1.station c).st pkt))
            else ea
          else ea
        have hlock_unfold :
            (_root_.Link.Arp.receiveWithLock _root_.Link.Station.lockMs s.now.val (q1.station c).st chk
              q1.arp.table pkt).1 =
              if (0x0800, bytes4 target) ∈ (q1.station c).st.addrs then
                (if mergeSpec then table1 else table1 ++ [(⟨0x0800, bytes4 sender, pkt.sha⟩, ⟨s.now.val, s.now.val, _root_.Link.Arp.confirms (q1.station c).st pkt⟩)])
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
        have unpaired (separate : merged = false) : ∀ ea ∈ q1.arp.table, ea.1.spa ≠ bytes4 sender :=
          hunheld fun n hn hr hl named => (hmerge_f separate).2 n hn named ⟨hr, hl⟩
        have unpaired1 (separate : merged = false) : ∀ ea ∈ table1, ea.1.spa ≠ bytes4 sender := by
          rw [show table1 = q1.arp.table from map_unpaired fun ea there named => absurd named (unpaired separate ea there)]
          exact unpaired separate
        have hinv_s2 : StateInv c s2 q1_tbl1 :=
          merge_keeps_inv inv1 hfresh1 hunheld (fun _ _ _ _ live => merged_entry hears hsha_eq live) merge_no_spec_post
        let failedAfter (table : _root_.Link.Arp.TimedTable) :=
          if q1.arp.learns (bytes4 sender) s.now.val table then
            q1.failed4.filter (fun row => row.1 != bytes4 sender)
          else q1.failed4
        -- A pair in date ends the hold on its address
        have counted : StateInv c s2 { q1_tbl1 with
            arp := { q1_tbl1.arp with unanswered := q1.arp.unansweredAfter (bytes4 sender) s.now.val table1 } } :=
          record_arp_learning hinv_s2 q1.arp (bytes4 sender) s.now.val (hinv_s2.clock_eq : s.now.val = s2.now.val) rfl
        have settled : StateInv c s2 { q1_tbl1 with
            arp := { q1_tbl1.arp with unanswered := q1.arp.unansweredAfter (bytes4 sender) s.now.val table1 }
            failed4 := failedAfter table1 } := by
          unfold failedAfter
          split
          · rename_i learned
            have mergedNow : merged = true := by
              cases decision : merged with
              | true => rfl
              | false =>
                obtain ⟨entry, member, facts⟩ := List.any_eq_true.mp learned
                simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at facts
                exact absurd facts.2.1 (unpaired1 decision entry member)
            obtain ⟨_, used, read⟩ := hmerge_t mergedNow
            refine counted.hold_ended sender (fun row member named => ?_) fun e member => by
              rw [_root_.Link.Station.State.unansweredAfter, ite_eq_left learned] at member
              exact bne_iff_ne.mp (List.mem_filter.mp member).2
            by_contra! live
            have stored := (hinv_s2.nb_arp_cooldown sender _ live).mpr ⟨row, member, named, rfl⟩
            have expired := inv1.nb_unfailed used (List.mem_of_getElem? read.read) (by simp [read.resolved]) _
              (by rw [read.address]; exact stored)
            rw [hs2_now] at live
            omega
          · exact counted
        -- Now branch on whether `target` is one of our IPv4 addresses
        by_cases ht_ours : target ∈ s.addresses.val.take s.addresses_len.val
        · -- We ARE the target!
          rw [decide_eq_true ht_ours] at reads
          have hcont : (0x0800, bytes4 target) ∈ (q1.station c).st.addrs := by
            simpa [_root_.Link.Calls.State.station] using (ours_iff_mem_addrs4 inv1 target).mpr ht_ours
          let tbl2 := if mergeSpec then tbl1 else tbl1 ++ [⟨0x0800, bytes4 sender, pkt.sha⟩]
          let table2 := if mergeSpec then table1 else table1 ++ [(⟨0x0800, bytes4 sender, pkt.sha⟩, ⟨s.now.val, s.now.val, _root_.Link.Arp.confirms (q1.station c).st pkt⟩)]
          have htable2_eq : table2 = if mergeSpec then table1 else table1 ++ [(⟨0x0800, bytes4 sender, pkt.sha⟩, ⟨s.now.val, s.now.val, _root_.Link.Arp.confirms (q1.station c).st pkt⟩)] := rfl
          have hlock_ours : (_root_.Link.Arp.receiveWithLock _root_.Link.Station.lockMs s.now.val
              (q1.station c).st chk q1.arp.table pkt).1 = table2 := by
            rw [hlock_unfold, ite_eq_left hcont]
          let q2_tbl : _root_.Link.Calls.State := { q1 with
            arp := { q1.arp with
              table := table2, clock := s.now.val
              unanswered := q1.arp.unansweredAfter (bytes4 sender) s.now.val table2 }
            failed4 := failedAfter table2 }
          -- Step 3: `if merged then ok s2 else merge(s2, sender, sender_link, now, Insert.Peer)`
          have hs3_step : ∃ s3,
              LinkEffect.ArpAdd lm.mem s2 s.now sender sender_link heard merged s3 ∧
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
              have hq2_eq : q2_tbl = { q1_tbl1 with
                  arp := { q1_tbl1.arp with unanswered := q1.arp.unansweredAfter (bytes4 sender) s.now.val table1 }
                  failed4 := failedAfter table1 } := by
                dsimp only [q2_tbl, q1_tbl1]; rw [htable2_eq, hms]; rfl
              obtain ⟨owed2, owedStart2, owedLen2⟩ := hs2_owed
              refine ⟨s2, .merged, owed2, owedStart2, owedLen2, ?_, requests2⟩
              rw [hq2_eq]
              exact settled
            | false =>
              obtain ⟨hs1_eq, hnot_held⟩ := hmerge_f hm_b
              have hnot_held2 : ∀ m ∈ s2.neighbours.val, m.address = sender → ¬ (m.kept = .Resolved ∧ s2.now.val < m.until.val) := by
                rw [hs2_nb, hs1_eq, hs2_now]; exact hnot_held
              have hs2_now' : s.now = s2.now := hs2_now.symm
              have ordinary2 : fictionet_layer_link.Link.arp_group4 lm.mem s2 sender = ok false :=
                (arp_group4_matches_station s2 station hinv_s2.station_broadcasts sender).trans
                  (congrArg ok senderOrdinary)
              obtain ⟨s3, hlearn2, hs3_f, added, requests3⟩ :=
                insert_keeps_stateInv hinv_s2 sender sender_link (insert := .Peer) nofun
                  heard ordinary2 hnot_held2 (unpaired1 hm_b)
              have hadd : LinkEffect.ArpAdd lm.mem s2 s.now sender sender_link heard false s3 :=
                .added (by rw [hs2_now']; exact hlearn2)
              obtain ⟨owed3, owedStart3, owedLen3⟩ : s3.owed = s.owed ∧ s3.owed_start = s.owed_start ∧ s3.owed_len = s.owed_len := by
                rw [hs3_f]; exact hs2_owed
              refine ⟨s3, hadd, owed3, owedStart3, owedLen3, ?_, fun before => requests3 (requests2 before)⟩
              let pair : _root_.Link.Arp.Entry × _root_.Link.Arp.Times := (⟨0x0800, bytes4 sender, pkt.sha⟩, ⟨s.now.val, s.now.val, _root_.Link.Arp.confirms (q1.station c).st pkt⟩)
              have table2_eq : table2 = table1 ++ [pair] := by
                have lone : mergeSpec = false := by
                  dsimp only [mergeSpec]
                  refine List.any_eq_false.mpr fun e member => ?_
                  obtain ⟨ea, found, rfl⟩ := List.mem_map.mp member
                  simp [unpaired hm_b ea found]
                rw [htable2_eq, lone]
                rfl
              have learns : q1.arp.learns (bytes4 sender) s.now.val table2 = true := by
                refine List.any_eq_true.mpr ⟨pair, by rw [table2_eq]; exact List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
                have fresh : pair ∉ q1.arp.table := fun member => unpaired hm_b pair member rfl
                simp [pair, _root_.Link.Eth.etherTypeIPv4, fresh]
              rw [← hsha_eq, hs2_now, hears.confirms] at added
              dsimp only [q2_tbl]
              rw [show failedAfter table2 = q1.failed4.filter (fun row => row.1 != bytes4 sender) from ite_eq_left learns,
                show q1.arp.unansweredAfter (bytes4 sender) s.now.val table2 =
                  q1.arp.unanswered.filter (fun row => row.1 != bytes4 sender) from ite_eq_left learns, table2_eq]
              exact added
          obtain ⟨s3, hs3_run, hs3_ow, hs3_st, hs3_len, hinv3, requests3⟩ := hs3_step
          by_cases hop1 : core.num.U16.from_be_bytes decoded.header.operation = 1#u16
          · have hpkt_op1 : pkt.op = 1 := by simp [pkt, hop1]
            let arpOut : ArpOut := { operation := 2#u16, target_link := sender_link, target := sender, sender := target }
            have howed_lt : s.owed_len.val < 8 := by
              have own : fictionet_layer_link.Link.ours lm.mem s target = ok true := by
                rw [ours_spec s target inv.addrs4_len]
                exact congrArg ok (decide_eq_true ht_ours)
              have room : s.owed_len ≠ 8#usize := fun full =>
                read ⟨full, asked_by_iff.mpr ⟨_, _, hdec, hop1, hgood_pln, htp, own⟩⟩
              exact lt_of_le_of_ne inv.owed_len_le fun full => room (UScalar.eq_of_val_eq (full.trans (by simp)))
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
              { q2_tbl with
                arp := { q2_tbl.arp with owed := q1.arp.owed ++ [owedItem] }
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
              (LinkStateFrame.inv_frame hinv3 [.owed, .owedLen] [.arpOwed, .ndMissedDeadline]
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
            exact ⟨s4, es1 ++ [.station (.arp b f s.now.val chk pkt)] ++ es2, qfin, { run := (LinkEffect.arp_effect lm.mem s s.now p _).mpr (.toUs header usable hsp htp ordinary targetOrdinary hlearn1 reads hs3_run (.request ((hu16_get _).trans (congrArg ok hop1)) howe)), runs := runs_append (.snoc hruns1 hstep) hruns2, below_out := sides.below_eq, above_out := sides.above_nil, up_out := sides.up_nil, down_out := sides.down_nil, time_ok := sides.time_ok, keeps := sides.keeps, inv := hinv4, requests_recorded := fun before => (requests3 before).same (by rw [hs4_f]) }⟩
          · have hpkt_op_ne : pkt.op ≠ 1 := fun e => hop1 (UScalar.eq_of_val_eq e)
            have hrecv_eq : _root_.Link.Arp.receive (q1.station c).st chk q1.arp.tbl pkt = (tbl2, none) := by
              rw [hrecv_unfold]; simp [hcont, hpkt_op_ne, tbl2, mergeSpec, tbl1]
            obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q1.nd s.now.val
            let q2_tbl' : _root_.Link.Calls.State := { q2_tbl with nd := { q1.nd with missedDeadline := m } }
            have hstep : _root_.Link.Calls.Step c q1 (.station (.arp b f s.now.val chk pkt)) q2_tbl' := by
              refine LinkStep.station_iff.mpr ⟨q2_tbl.arp, m, { station := (LinkStationStep.arp_iff.mpr { receives := hrec, recognized := hrecog, hln := rfl, parses := by rw [hof, hok], clock_le := by rw [hq1_clk], adds_or_unasked := Or.inl rfl, sender_ordinary := senderOk q1 (by simp [_root_.Link.Calls.State.station, inv1.station_hw]), next := ?_ }), missed := hm, next := ?_, ip_not_nd := (fun _ _ _ h => by cases h), medium := Or.inr inv1.bareIp_false }⟩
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
            exact ⟨s3, es1 ++ [.station (.arp b f s.now.val chk pkt)] ++ es2, _, { run := (LinkEffect.arp_effect lm.mem s s.now p _).mpr (.toUs header usable hsp htp ordinary targetOrdinary hlearn1 reads hs3_run (.other (hu16_get _) hop1)), runs := runs_append (.snoc hruns1 hstep) hruns2, below_out := sides.below_eq, above_out := sides.above_nil, up_out := sides.up_nil, down_out := sides.down_nil, time_ok := sides.time_ok, keeps := sides.keeps, inv := hinv3.with_missedDeadline m (fun h => hm.mpr (Or.inl h)), requests_recorded := requests3 }⟩
        · -- We are NOT the target
          rw [decide_eq_false ht_ours] at reads
          have hnot_cont : (0x0800, bytes4 target) ∉ (q1.station c).st.addrs := by
            intro h
            exact ht_ours ((ours_iff_mem_addrs4 inv1 target).mp (by simpa [_root_.Link.Calls.State.station] using h))
          obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q1.nd s.now.val
          let qa : _root_.Link.Calls.State :=
            { q1_tbl1 with
              arp := { q1_tbl1.arp with
                unanswered := q1.arp.unansweredAfter (bytes4 sender) s.now.val table1 }
              nd := { q1.nd with missedDeadline := m }
              failed4 := failedAfter table1 }
          have received : StateInv c s2 qa :=
            settled.with_missedDeadline m fun h => hm.mpr (Or.inl h)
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
          exact ⟨s2, es1 ++ [.station (.arp b f s.now.val chk pkt)] ++ es2, _, { run := (LinkEffect.arp_effect lm.mem s s.now p _).mpr (.elsewhere header usable hsp htp ordinary targetOrdinary hlearn1 reads), runs := runs_append (.snoc hruns1 hstep) hruns2, below_out := sides.below_eq, above_out := sides.above_nil, up_out := sides.up_nil, down_out := sides.down_nil, time_ok := sides.time_ok, keeps := sides.keeps, inv := received, requests_recorded := requests2 }⟩

end LinkLayerArp
