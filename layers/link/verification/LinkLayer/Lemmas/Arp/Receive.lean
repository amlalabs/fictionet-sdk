import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Arp.Emit
import LinkLayer.Lemmas.Arp.Held
import LinkLayer.Lemmas.Arp.Request
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls
import LinkLayer.Record.Clause.Station

/-! # ARP, IPv4 address management, and IPv4 send/receive proofs for `Link`

This file: `arp_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerReceive

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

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

theorem arp_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (b : _root_.Link.Bytes) (f : _root_.Link.Eth.Frame) (p : Slice U8)
    (hrec : _root_.Link.Eth.Receives b (.ok f))
    (hrecog : c.station.recog.Recognizes f.dst) (htag : f.tag = none)
    (hpay : f.payload = .typed _root_.Link.Eth.etherTypeArp (p.val.map _root_.Link.ofWire))
    (howed_lt : s.owed_len.val < 8) :
    ∃ s' es q', ArpSpecPost c s q b p s' es q' := by
  have hof : _root_.Link.Arp.ofFrame f = some (_root_.Link.Arp.decode (p.val.map _root_.Link.ofWire)) := by
    simp [_root_.Link.Arp.ofFrame, _root_.Link.Eth.Frame.client, hpay, htag]
  obtain ⟨R, hR0⟩ : ∃ R, fictionet_layer_link.Link.arp Mem s s.now p = R := ⟨_, rfl⟩
  have hR := hR0
  unfold fictionet_layer_link.Link.arp at hR
  obtain ⟨decOut, hdec, hdec_rfc⟩ := LinkRfc.arp_decode_rfc p
  rw [hdec, Std.bind_ok] at hR
  cases decOut with
  | Err e =>
    have hbad : _root_.Link.Arp.decode (p.val.map _root_.Link.ofWire) = .error .truncated := hdec_rfc.symm
    have hstep : _root_.Link.Calls.Step c q (.station (.arpBad b f .truncated)) q := by
      refine LinkStep.station_iff.mpr ⟨q.arp, q.nd.missedDeadline, { station := ⟨hrec, hrecog, ?_, rfl⟩, missed := rfl, next := rfl, ip_not_nd := (fun _ _ _ h => by cases h), medium := Or.inr inv.bareIp_false }⟩
      rw [hof, hbad]
    exact ⟨s, [.station (.arpBad b f .truncated)], q, { run := hR0.trans hR.symm, runs := show Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) ([] ++ [_]) q from .snoc (.nil rfl) hstep, below_out := rfl, above_out := rfl, up_out := rfl, down_out := rfl, time_ok := fun ev hev => by simp at hev; subst hev; exact Or.inl rfl, inv := inv }⟩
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
    dsimp only at hR; rw [hu16_get, Std.bind_ok, hu16_get, Std.bind_ok] at hR
    let chk : _root_.Link.Arp.OptionalChecks := ⟨true, true, true⟩
    -- Helper when RFC 826 ignores the packet (returns `(tbl, none)` with `Merges = False`)
    have hignore : fictionet_layer_link.Link.arp Mem s s.now p = ok s →
        _root_.Link.Arp.receive (q.station c).st chk q.arp.tbl pkt = (q.arp.tbl, none) →
        ¬ _root_.Link.Station.Merges (q.station c).st chk pkt →
        ∃ es q', ArpSpecPost c s q b p s es q' := by
      intro hrun hrecv hnm
      have hst_eq : _root_.Link.Station.stamp (_root_.Link.Station.Merges (q.station c).st chk pkt)
          pkt s.now.val q.arp.table q.arp.tbl = q.arp.table := by
        have : _root_.Link.Station.stamp (_root_.Link.Station.Merges (q.station c).st chk pkt)
            pkt s.now.val q.arp.table q.arp.tbl =
            _root_.Link.Station.stamp False pkt s.now.val q.arp.table q.arp.tbl := by
          unfold _root_.Link.Station.stamp; congr 1; funext i e; simp [hnm]
        rw [this]; exact stamp_false pkt s.now.val q.arp.table
      obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
      let q' : _root_.Link.Calls.State := { q with nd := { q.nd with missedDeadline := m } }
      have hstep : _root_.Link.Calls.Step c q (.station (.arp b f s.now.val chk pkt)) q' := by
        refine LinkStep.station_iff.mpr ⟨q.arp, m, { station := (LinkStationStep.arp_iff.mpr { receives := hrec, recognized := hrecog, hln := rfl, parses := by rw [hof, hok], clock_le := by rw [inv.clock_eq], adds_or_unasked := Or.inl rfl, next := ?_ }), missed := hm, next := rfl, ip_not_nd := (fun _ _ _ h => by cases h), medium := Or.inr inv.bareIp_false }⟩
        rw [hrecv]; dsimp only
        rw [hst_eq]
        simp only [Option.map_none, Option.toList_none, List.append_nil, ← inv.clock_eq]
      exact ⟨[.station (.arp b f s.now.val chk pkt)], q', { run := hrun,
                                                            runs := show Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) ([] ++ [_]) q' from .snoc (.nil rfl) hstep,
                                                            below_out := rfl, above_out := rfl, up_out := rfl, down_out := rfl,
                                                            time_ok := fun ev hev => by simp at hev; subst hev; exact Or.inr rfl,
                                                            inv := inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h)) }⟩
    by_cases hbad_hdr : (((core.num.U16.from_be_bytes decoded.header.hardware != 1#u16) ||
        (core.num.U16.from_be_bytes decoded.header.protocol != IPV4)) ||
        (decoded.header.hardware_len != 6#u8)) || (decoded.header.protocol_len != 4#u8)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hbad_hdr)] at hR
      have hdisj : pkt.hrd ≠ 1 ∨ pkt.pro ≠ 0x0800 ∨ pkt.sha.length ≠ 6 ∨ pkt.spa.length ≠ 4 := by
        simp only [Bool.or_eq_true, bne_iff_ne] at hbad_hdr
        rcases hbad_hdr with ((h1 | h2) | h3) | h4
        · left; intro e; apply h1; exact UScalar.eq_of_val_eq e
        · right; left; intro e; apply h2; exact UScalar.eq_of_val_eq (by simpa [IPV4] using e)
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
                simp only [_root_.Link.Calls.State.station, inv.addrs4_eq, List.mem_map] at hx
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
                simp only [_root_.Link.Calls.State.station, inv.addrs4_eq, List.mem_map] at hmem
                obtain ⟨a, -, heq⟩ := hmem
                have hlen4 : pair.2.length = 4 := by rw [← heq]; exact bytes4_length a
                simp [chk, hlen4, h4]
      have hnm : ¬ _root_.Link.Station.Merges (q.station c).st chk pkt := by
        unfold _root_.Link.Station.Merges
        rw [hrec_eq]
        simp only [List.head?_cons, Option.map_some, Option.some.injEq]
        intro hc
        have := congrArg List.length hc; simp at this
      exact ⟨s, hignore (hR0.trans hR.symm) (hrec_eq q.arp.tbl) hnm⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hbad_hdr)] at hR
      have hgood : pkt.hrd = 1 ∧ pkt.pro = 0x0800 ∧ decoded.header.hardware_len = 6#u8 ∧ decoded.header.protocol_len = 4#u8 := by
        simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at hbad_hdr
        refine ⟨?_, ?_, hbad_hdr.1.2, hbad_hdr.2⟩
        · have := hbad_hdr.1.1.1; simp [pkt, this]
        · have := hbad_hdr.1.1.2; simp [pkt, this, IPV4]
      by_cases h0 : s.addresses_len = 0#usize
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)] at hR
        have haddrs_nil : q.addrs4 = [] := by
          simp [inv.addrs4_eq, h0]
        have hrec_eq : ∀ tbl, _root_.Link.Arp.receive (q.station c).st chk tbl pkt = (tbl, none) := by
          intro tbl; unfold _root_.Link.Arp.receive
          have hsha6 : pkt.sha.length = 6 := by rw [hsha_len, hgood.2.2.1]; rfl
          simp [_root_.Link.Calls.State.station, haddrs_nil, inv.station_hrd, hgood.1, chk, inv.station_hw, s.address.property, hsha6]
        have hnm : ¬ _root_.Link.Station.Merges (q.station c).st chk pkt := by
          unfold _root_.Link.Station.Merges; rw [hrec_eq]
          simp only [List.head?_cons, Option.map_some, Option.some.injEq]
          intro hc; have := congrArg List.length hc; simp at this
        exact ⟨s, hignore (hR0.trans hR.symm) (hrec_eq q.arp.tbl) hnm⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)] at hR
        have hpos : s.addresses_len.val > 0 := by
          have : s.addresses_len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e)
          omega
        -- Extract `sender_link`, `sender`, `target`
        have h6 : decoded.header.hardware_len.val = 6 := by rw [hgood.2.2.1]; rfl
        have h4 : decoded.header.protocol_len.val = 4 := by rw [hgood.2.2.2]; rfl
        obtain ⟨sender_link, hsl, hslv⟩ := LinkStationSend.ok_of_spec
          (LinkStationSend.six_spec p decoded.sender_hardware.start (by simp [Slice.length]; omega))
        obtain ⟨sender, hsp, hspv⟩ := be32_spec p decoded.sender_protocol.start (by omega)
        obtain ⟨target, htp, htpv⟩ := be32_spec p decoded.target_protocol.start (by omega)
        rw [hsl, Std.bind_ok, hsp, Std.bind_ok, htp, Std.bind_ok] at hR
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
        have discardStep (group : station.discardsArpGroup pkt) :
            _root_.Link.Calls.Step c q discard q := by
          refine LinkStep.station_iff.mpr ⟨q.arp, q.nd.missedDeadline, { station := ⟨hrec, ⟨.ok pkt, decodedPacket⟩, Or.inr (Or.inr ⟨pkt, decodedPacket, group⟩), rfl⟩, missed := rfl, next := rfl, ip_not_nd := (fun _ _ _ equation => by cases equation), medium := Or.inr inv.bareIp_false }⟩
        rw [senderRead, Std.bind_ok] at hR
        by_cases senderGroup : station.ipv4ArpGroup (bytes4 sender) = true
        · rw [ite_eq_left senderGroup] at hR
          exact ⟨s, [discard], q, {
            run := hR0.trans hR.symm
            runs := .snoc (log := []) (.nil rfl) (discardStep ⟨hgood.2.1, Or.inl (by rw [hspa_eq]; exact senderGroup)⟩)
            below_out := rfl, above_out := rfl, up_out := rfl, down_out := rfl
            time_ok := fun e member => by
              simp only [List.mem_singleton] at member
              subst member
              exact Or.inl rfl
            inv := inv }⟩
        rw [ite_eq_right senderGroup, targetRead, Std.bind_ok] at hR
        by_cases targetGroup : station.ipv4ArpGroup (bytes4 target) = true
        · rw [ite_eq_left targetGroup] at hR
          exact ⟨s, [discard], q, {
            run := hR0.trans hR.symm
            runs := .snoc (log := []) (.nil rfl) (discardStep ⟨hgood.2.1, Or.inr (by rw [htpa_eq]; exact targetGroup)⟩)
            below_out := rfl, above_out := rfl, up_out := rfl, down_out := rfl
            time_ok := fun e member => by
              simp only [List.mem_singleton] at member
              subst member
              exact Or.inl rfl
            inv := inv }⟩
        rw [ite_eq_right targetGroup] at hR
        have senderOrdinary : station.ipv4ArpGroup (bytes4 sender) = false :=
          Bool.eq_false_iff.mpr senderGroup
        have ordinary : fictionet_layer_link.Link.arp_group4 Mem s sender = ok false :=
          senderRead.trans (congrArg ok senderOrdinary)
        -- Flush expired entries first so `q1` has only live ARP entries
        obtain ⟨es1, q1, flush_expired_post⟩ := inv.flush_expired
        have hruns1 := flush_expired_post.runs
        have hsil1 := flush_expired_post.silent
        have hclk1 := flush_expired_post.clock_eq
        have inv1 := flush_expired_post.inv
        have hfresh1 := flush_expired_post.fresh
        have hq1_clk : q1.arp.clock = s.now.val := by rw [hclk1, inv.clock_eq]
        -- Compute `Arp.receive (q1.station c).st chk q1.arp.tbl pkt`
        have hfind_some : ∃ a0, (q1.station c).st.addrs.find? (·.1 == pkt.pro) = some (0x0800, bytes4 a0) := by
          have hne_nil : s.addresses.val.take s.addresses_len.val ≠ [] := by
            intro he; have := congrArg List.length he
            rw [List.length_take, addrs_len_4, Nat.min_eq_left inv1.addrs4_len] at this
            simp at this; omega
          cases htk : s.addresses.val.take s.addresses_len.val with
          | nil => exact absurd htk hne_nil
          | cons a0 rest =>
            refine ⟨a0, ?_⟩
            simp [_root_.Link.Calls.State.station, inv1.addrs4_eq, htk, hgood.2.1]
        obtain ⟨a0, hfind_eq⟩ := hfind_some
        have hhrd1 : (q1.station c).st.hrd = 1 := inv1.station_hrd
        have hsha6 : pkt.sha.length = 6 := by rw [hsha_len, h6]
        have hspa4 : pkt.spa.length = 4 := by rw [hspa_len, h4]
        have hmerges : _root_.Link.Station.Merges (q1.station c).st chk pkt := by
          unfold _root_.Link.Station.Merges _root_.Link.Arp.receive
          have hw6 : (q1.station c).st.hw.length = 6 := by simp [_root_.Link.Calls.State.station, inv1.station_hw, s.address.property]
          rw [hgood.1, hhrd1, hfind_eq]
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, chk, hw6, hsha6, hspa4, bytes4_length,
            and_false, List.head?_cons, Option.map_some, Option.some.injEq]
          by_cases hc : (pkt.pro, pkt.tpa) ∈ (q1.station c).st.addrs
          · by_cases hop : pkt.op = _root_.Link.Arp.opRequest <;> simp [hc, hop]
          · simp [hc]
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
          rw [hgood.1, hhrd1, hfind_eq]
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, chk, hw6, hsha6, hspa4, bytes4_length,
            and_false, hgood.2.1, hspa_eq, htpa_eq, _root_.Link.Arp.opRequest, _root_.Link.Arp.opReply]
          by_cases hc : (2048, bytes4 target) ∈ (q1.station c).st.addrs
          · by_cases hop : pkt.op = 1 <;> simp [hc, hop, List.any_eq_true]
          · simp [hc]
        -- Step 1: `learn(..., Insert.No)`
        obtain ⟨merged, s1, learn_no_spec_post⟩ := learn_no_spec s sender sender_link ordinary inv1.nb_nodup
        have hlearn1 := learn_no_spec_post.run
        have hs1_f := learn_no_spec_post.frame
        have hmerge_f := learn_no_spec_post.merge_false
        have hmerge_t := learn_no_spec_post.merge_true
        rw [hlearn1, Std.bind_ok] at hR
        have hs1_now : s1.now = s.now := by rw [hs1_f]
        have hs1_keep : s1.keep_ms = s.keep_ms := by rw [hs1_f]
        have hs1_addrs : s1.addresses = s.addresses ∧ s1.addresses_len = s.addresses_len := ⟨by rw [hs1_f], by rw [hs1_f]⟩
        have hs1_owed : s1.owed = s.owed ∧ s1.owed_start = s.owed_start ∧ s1.owed_len = s.owed_len :=
          ⟨by rw [hs1_f], by rw [hs1_f], by rw [hs1_f]⟩
        -- The state after `learn(..., Insert.No)`
        let s2 : ArrayLink := s1
        have hs2_nb : s2.neighbours = s1.neighbours := rfl
        have hs2_now : s2.now = s.now := hs1_now
        have hs2_keep : s2.keep_ms = s.keep_ms := hs1_keep
        have hs2_addrs : s2.addresses = s.addresses ∧ s2.addresses_len = s.addresses_len := hs1_addrs
        have hs2_owed : s2.owed = s.owed ∧ s2.owed_start = s.owed_start ∧ s2.owed_len = s.owed_len := hs1_owed
        -- Check `s2.ours target`
        have hours_eq : fictionet_layer_link.Link.ours Mem s1 target =
            ok (decide (target ∈ s.addresses.val.take s.addresses_len.val)) := by
          rw [ours_spec s1 target (by rw [hs1_addrs.2]; exact inv1.addrs4_len), hs1_addrs.1, hs1_addrs.2]
        change (fictionet_layer_link.Link.ours Mem s1 target >>= ?k) = _ at hR
        rw [hours_eq, bind_tc_ok] at hR
        -- Helper: `stamp_tbl1` structure for `tbl1`
        let mergeSpec := q1.arp.tbl.any fun e => e.pro == 0x0800 && e.spa == bytes4 sender
        let tbl1 := q1.arp.tbl.map fun e =>
          if e.pro == 0x0800 && e.spa == bytes4 sender then { e with sha := pkt.sha } else e
        let table1 := _root_.Link.Station.stamp (_root_.Link.Station.Merges (q1.station c).st chk pkt)
          pkt s.now.val q1.arp.table tbl1
        have htable1_eq : table1 = q1.arp.table.map fun ea =>
            if ea.1.pro == 0x0800 && ea.1.spa == bytes4 sender then
              ({ ea.1 with sha := pkt.sha }, s.now.val)
            else ea := by
          dsimp only [table1, tbl1]
          unfold _root_.Link.Station.stamp
          apply List.ext_getElem
          · simp [_root_.Link.Station.State.tbl]
          · intro i h1 h2
            simp only [List.getElem_mapIdx, List.getElem_map, _root_.Link.Station.State.tbl,
              List.getElem?_eq_getElem (by simpa using h2), Option.map_some, Option.getD_some,
              hmerges, true_and, hgood.2.1, hspa_eq]
            by_cases hm : (q1.arp.table[i]'(by simpa using h2)).1.pro == 0x0800 &&
                (q1.arp.table[i]'(by simpa using h2)).1.spa == bytes4 sender
            · simp only [hm, ↓reduceIte]
              have ⟨h1', h2'⟩ : (q1.arp.table[i]'(by simpa using h2)).1.pro = 0x0800 ∧
                  (q1.arp.table[i]'(by simpa using h2)).1.spa = bytes4 sender := by
                simp only [Bool.and_eq_true, beq_iff_eq] at hm; exact hm
              simp [h1', h2']
            · simp only [hm, Bool.false_eq_true, ↓reduceIte]
              have hnot : ¬ ((q1.arp.table[i]'(by simpa using h2)).1.pro = 0x0800 ∧
                  (q1.arp.table[i]'(by simpa using h2)).1.spa = bytes4 sender) := by
                rintro ⟨h1', h2'⟩; apply hm; simp [h1', h2']
              simp [hnot]
        -- Helper: `StateInv` for `(s2, q1_tbl1)` (the merge-only state)
        have noPendingTable1 (row : Neighbour) (member : row ∈ s.neighbours.val)
            (unresolved : row.kept = .Unresolved) (counted : 0 < row.sent.val) :
            ∀ entry ∈ table1, entry.1.spa ≠ bytes4 row.address := by
          intro entry found same
          rw [htable1_eq, List.mem_map] at found
          obtain ⟨previous, wasPresent, rfl⟩ := found
          have priorAddress : previous.1.spa = bytes4 row.address := by
            split at same <;> exact same
          have expired := (inv1.nb_arp_waiting row member unresolved).2 counted previous wasPresent priorAddress
          have fresh := hfresh1 previous wasPresent
          rw [inv1.clock_eq, inv1.station_timeout] at fresh
          omega
        let q1_tbl1 : _root_.Link.Calls.State :=
          { q1 with arp := { q1.arp with table := table1, clock := s.now.val, heldBack := heldOf s2.unheld_since } }
        have hw2 : s2.unheld_since = s.unheld_since ∨
            (s2.unheld_since = unheldFrom s.unheld_since s.keep_ms s.now ∧ ∃ ea ∈ table1, ea.2 = s.now.val) := by
          cases hm_b : merged with
          | false =>
            left
            show s1.unheld_since = _
            rw [(hmerge_f hm_b).1]
          | true =>
            obtain ⟨idx, hidx8, n, hn_get, hnr, hnaddr, hnlt, -, hovf_gt, hovf_le⟩ := hmerge_t hm_b
            by_cases hgt : s.now.val + s.keep_ms.val > U64.max
            · obtain ⟨t0, ht0_mem, -⟩ := inv1.nb_resolved_in_table n (List.mem_of_getElem? hn_get) hnr hnlt
              refine Or.inr ⟨hovf_gt hgt, ?_⟩
              rw [htable1_eq]
              exact ⟨_, List.mem_map_of_mem ht0_mem, by simp [hnaddr]⟩
            · exact Or.inl (hovf_le (by omega))
        have hinv_s2 : StateInv c s2 q1_tbl1 := by
          have hs2_f : s2 = { s with neighbours := s2.neighbours, unheld_since := s2.unheld_since } := hs1_f
          have hnb_len_eq : s2.neighbours.val.length = 8 := nb_len_8 s2
          cases hm_b : merged with
          | true =>
            obtain ⟨idx, hidx8, n, hn_get, hnr, hnaddr, hnlt, hs1_nb, hovf_gt, hovf_le⟩ := hmerge_t hm_b
            have hs2_eq_s1 : s2 = s1 := rfl
            let n_upd : Neighbour := { n with link := sender_link, «until» := core.num.U64.saturating_add s.now s.keep_ms }
            have hs2_nb_val : s2.neighbours.val = s.neighbours.val.set idx n_upd := by
              rw [hs2_nb, hs1_nb]
            have hunh_le' : ∀ u : U64, s2.unheld_since = .At u → u.val ≤ s.now.val := by
              intro u hu
              rw [hs2_eq_s1] at hu
              by_cases hgt : s.now.val + s.keep_ms.val > U64.max
              · rw [hovf_gt hgt] at hu
                exact unheldFrom_le inv1.unheld_le.1 hu
              · rw [hovf_le (by omega)] at hu; exact inv1.unheld_le.1 u hu
            -- Check `nb_resolved_in_table` and `table_in_nb`
            have hnb_in_tbl : ∀ m ∈ s2.neighbours.val, m.kept = .Resolved → s.now.val < m.until.val →
                ∃ t, (⟨0x0800, bytes4 m.address, m.link.val.map _root_.Link.ofWire⟩, t) ∈ table1 ∧
                  m.until.val = min U64.max (t + s.keep_ms.val) := by
              intro m hm hmr hmu
              rw [hs2_nb_val] at hm
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
              by_cases hji : j = idx
              · subst hji
                rw [List.getElem_set_self] at hmr hmu ⊢
                obtain ⟨t0, ht0_mem, -⟩ := inv1.nb_resolved_in_table n (List.mem_of_getElem? hn_get) hnr hnlt
                refine ⟨s.now.val, ?_, ?_⟩
                · rw [htable1_eq, List.mem_map]
                  refine ⟨(⟨0x0800, bytes4 n.address, n.link.val.map _root_.Link.ofWire⟩, t0), ht0_mem, ?_⟩
                  dsimp only [n_upd]
                  simp only [hnaddr, hsha_eq, beq_self_eq_true, Bool.and_self, ↓reduceIte]
                · rw [u64_saturating_add_val]
              · rw [List.getElem_set_ne (Ne.symm hji)] at hmr hmu ⊢
                have hj0 : j < s.neighbours.val.length := by rw [List.length_set] at hj; exact hj
                have haddr_ne : s.neighbours.val[j].address ≠ sender := by
                  rw [← hnaddr]
                  exact inv1.nb_nodup j idx (by rw [nb_len_8] at hj0; exact hj0) hidx8 hji _ _
                    (List.getElem?_eq_getElem hj0) hn_get (by rw [hmr]; decide) (by rw [hnr]; decide)
                obtain ⟨t0, ht0_mem, ht0_u⟩ := inv1.nb_resolved_in_table _ (List.getElem_mem hj0) hmr hmu
                refine ⟨t0, ?_, ht0_u⟩
                rw [htable1_eq, List.mem_map]
                refine ⟨(⟨0x0800, bytes4 (s.neighbours.val[j]).address, (s.neighbours.val[j]).link.val.map _root_.Link.ofWire⟩, t0), ht0_mem, ?_⟩
                have hne_b : bytes4 (s.neighbours.val[j]).address ≠ bytes4 sender := fun e => haddr_ne (bytes4_inj e)
                simp [hne_b]
            have htbl_in_nb : ∀ ea ∈ table1, s.now.val < ea.2 + s.keep_ms.val →
                (∃ m ∈ s2.neighbours.val, m.kept = .Resolved ∧
                  ea.1 = ⟨0x0800, bytes4 m.address, m.link.val.map _root_.Link.ofWire⟩ ∧
                  ea.2 + s.keep_ms.val ≤ U64.max ∧
                  m.until.val = ea.2 + s.keep_ms.val) ∨
                (∃ u : U64, s2.unheld_since = .At u) := by
              intro ea hea hlt
              rw [htable1_eq, List.mem_map] at hea
              obtain ⟨ea0, hea0_mem, rfl⟩ := hea
              by_cases hm0 : ea0.1.pro == 0x0800 && ea0.1.spa == bytes4 sender
              · simp only [hm0, ↓reduceIte] at hlt ⊢
                have ⟨hpro0, hspa0⟩ : ea0.1.pro = 0x0800 ∧ ea0.1.spa = bytes4 sender := by
                  simp only [Bool.and_eq_true, beq_iff_eq] at hm0; exact hm0
                by_cases hgt : s.now.val + s.keep_ms.val > U64.max
                · right
                  rw [hs2_eq_s1, hovf_gt hgt]
                  exact unheldFrom_at _ _ _
                · left
                  refine ⟨{ n with link := sender_link, «until» := core.num.U64.saturating_add s.now s.keep_ms }, ?_, hnr, ?_, by omega, ?_⟩
                  · rw [hs2_nb_val]
                    have hmem' : (s.neighbours.val.set idx { n with link := sender_link, «until» := core.num.U64.saturating_add s.now s.keep_ms })[idx]'(by rw [List.length_set, nb_len_8]; exact hidx8) ∈ _ := List.getElem_mem _
                    rwa [List.getElem_set_self] at hmem'
                  · cases e0 : ea0.1; simp only [e0] at hpro0 hspa0 ⊢; rw [hpro0, hspa0, hnaddr, hsha_eq]
                  · rw [u64_saturating_add_val]; omega
              · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
                rcases inv1.table_in_nb ea0 hea0_mem hlt with ⟨m, hm_mem, hmr, hmea, hle_m, hmu⟩ | ⟨u, hu⟩
                · left
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm_mem
                  have hji : j ≠ idx := by
                    intro heq; subst heq
                    have hmj : s.neighbours.val[j] = n := by
                      rw [List.getElem?_eq_getElem hj] at hn_get; exact Option.some.inj hn_get
                    apply hm0; rw [hmea, hmj, hnaddr]; simp
                  refine ⟨s.neighbours.val[j], ?_, hmr, hmea, hle_m, hmu⟩
                  rw [hs2_nb_val]
                  have hmem' : (s.neighbours.val.set idx n_upd)[j]'(by rw [List.length_set]; exact hj) ∈ _ := List.getElem_mem _
                  rwa [List.getElem_set_ne (Ne.symm hji)] at hmem'
                · right
                  rw [hs2_eq_s1]
                  by_cases hgt : s.now.val + s.keep_ms.val > U64.max
                  · rw [hovf_gt hgt]; exact unheldFrom_at _ _ _
                  · rw [hovf_le (by omega)]; exact ⟨u, hu⟩
            exact
              { inv1 with
                medium := by rw [hs2_f]; exact inv1.medium
                station_hw := by rw [hs2_f]; exact inv1.station_hw
                station_mac := by rw [hs2_f]; exact inv1.station_mac
                station_timeout := by rw [hs2_f]; exact inv1.station_timeout
                station_broadcasts := by rw [hs2_f]; exact inv1.station_broadcasts
                keep_ms_eq := by rw [hs2_f]; exact inv1.keep_ms_eq
                transmits_eq := by rw [hs2_f]; exact inv1.transmits_eq
                dad_one := by rw [hs2_f]; exact inv1.dad_one
                loopback_s := by rw [hs2_f]; exact inv1.loopback_s
                clock_eq := by rw [hs2_now]
                addrs4_len := by rw [hs2_addrs.2]; exact inv1.addrs4_len
                addrs4_nodup := by rw [hs2_addrs.1, hs2_addrs.2]; exact inv1.addrs4_nodup
                addrs4_eq := by rw [hs2_addrs.1, hs2_addrs.2]; exact inv1.addrs4_eq
                nb_arp_waiting := fun row member unresolved => by
                  rw [hs2_nb_val] at member
                  rcases List.mem_or_eq_of_mem_set member with old | rfl
                  · obtain ⟨expired, _⟩ := inv1.nb_arp_waiting row old unresolved
                    refine ⟨fun expiry prior => by rw [hs2_now]; exact expired expiry prior, ?_⟩
                    intro counted entry found same
                    exact False.elim (noPendingTable1 row old unresolved counted entry found same)
                  · change n.kept = .Unresolved at unresolved
                    rw [hnr] at unresolved
                    cases unresolved
                nb_arp_unresolved_wanted := fun row member unresolved => by
                  rw [hs2_nb_val] at member
                  rcases List.mem_or_eq_of_mem_set member with old | rfl
                  · exact inv1.nb_arp_unresolved_wanted row old unresolved
                  · change n.kept = .Unresolved at unresolved
                    rw [hnr] at unresolved
                    cases unresolved
                nb_arp_attempts := fun row member unresolved => by
                  rw [hs2_nb_val] at member
                  rcases List.mem_or_eq_of_mem_set member with old | rfl
                  · exact inv1.nb_arp_attempts row old unresolved
                  · change n.kept = .Unresolved at unresolved
                    rw [hnr] at unresolved
                    cases unresolved
                nb_arp_cooldown := by
                  intro address expiry live
                  rw [hs2_now] at live
                  rw [hs2_nb_val]
                  refine inv1.arp_cooldown_set idx n_upd (fun old read empty => ?_) (fun empty => ?_)
                    address expiry live
                  · rw [hn_get] at read
                    obtain rfl := Option.some.inj read
                    rw [hnr] at empty
                    cases empty
                  · change n.kept = .Empty at empty
                    rw [hnr] at empty
                    cases empty
                nb_nodup := fun i j hi hj hij m1 m2 hm1 hm2 hne1 hne2 => by
                  rw [hs2_nb_val] at hm1 hm2
                  have hg : ∀ k (hk : k < 8) m, (s.neighbours.val.set idx n_upd)[k]? = some m →
                      ∃ m0, s.neighbours.val[k]? = some m0 ∧ m.kept = m0.kept ∧ m.address = m0.address := by
                    intro k hk m hm
                    by_cases hki : k = idx
                    · subst hki; rw [List.getElem?_set_self (by rw [nb_len_8]; exact hk)] at hm; cases hm; exact ⟨n, hn_get, rfl, rfl⟩
                    · rw [List.getElem?_set_ne (Ne.symm hki)] at hm; exact ⟨m, hm, rfl, rfl⟩
                  obtain ⟨m1', hm1', hk1, ha1⟩ := hg i hi m1 hm1
                  obtain ⟨m2', hm2', hk2, ha2⟩ := hg j hj m2 hm2
                  rw [ha1, ha2]
                  exact inv1.nb_nodup i j hi hj hij m1' m2' hm1' hm2' (hk1 ▸ hne1) (hk2 ▸ hne2)
                nb_resolved_in_table := by rw [hs2_now, hs2_keep]; exact hnb_in_tbl
                table_in_nb := by rw [hs2_now, hs2_keep]; exact htbl_in_nb
                table_pro := fun ea hea => by
                  dsimp only [q1_tbl1] at hea
                  rw [htable1_eq, List.mem_map] at hea
                  obtain ⟨ea0, hea0, rfl⟩ := hea
                  obtain ⟨h1, h2, h3, h4⟩ := inv1.table_pro ea0 hea0
                  split
                  · refine ⟨h1, h2, by rw [hsha_eq]; simp [sender_link.property], by rw [hs2_now]⟩
                  · exact ⟨h1, h2, h3, by rw [hs2_now]; exact h4⟩
                table_nodup := by
                  have hmap : table1.map (fun ea => ea.1.spa) = q1.arp.table.map (fun ea => ea.1.spa) := by
                    rw [htable1_eq, List.map_map]
                    apply List.map_congr_left
                    intro ea _; simp only [Function.comp_apply]; split <;> rfl
                  rw [hmap]; exact inv1.table_nodup
                asked_bound := fun p hp => by
                  rw [hs2_now]
                  rcases inv1.asked_bound p hp with ⟨m, hm_mem, hmk, hma, a, hmask, hpa⟩ | h1000
                  · left
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm_mem
                    by_cases hji : j = idx
                    · subst hji
                      have hmj : s.neighbours.val[j] = n := by rw [List.getElem?_eq_getElem hj] at hn_get; exact Option.some.inj hn_get
                      refine ⟨n_upd, ?_, by dsimp [n_upd]; rw [← hmj]; exact hmk, by dsimp [n_upd]; rw [← hmj]; exact hma, a, by dsimp [n_upd]; rw [← hmj]; exact hmask, hpa⟩
                      rw [hs2_nb_val]
                      have hmem' : (s.neighbours.val.set j n_upd)[j]'(by rw [List.length_set]; exact hj) ∈ _ := List.getElem_mem _
                      rwa [List.getElem_set_self] at hmem'
                    · refine ⟨s.neighbours.val[j], ?_, hmk, hma, a, hmask, hpa⟩
                      rw [hs2_nb_val]
                      have hmem' : (s.neighbours.val.set idx n_upd)[j]'(by rw [List.length_set]; exact hj) ∈ _ := List.getElem_mem _
                      rwa [List.getElem_set_ne (Ne.symm hji)] at hmem'
                  · exact Or.inr h1000
                nb_asked_le := fun m hm a hma => by
                  rw [hs2_now]; rw [hs2_nb_val] at hm
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                  by_cases hji : j = idx
                  · subst hji; rw [List.getElem_set_self] at hma
                    exact inv1.nb_asked_le n (List.mem_of_getElem? hn_get) a hma
                  · rw [List.getElem_set_ne (Ne.symm hji)] at hma
                    exact inv1.nb_asked_le _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) a hma
                unheld_le := ⟨by rw [hs2_now]; exact hunh_le', rfl⟩
                arp_due_bound := fun hp m hm hmk hmw => by
                  rw [hs2_nb_val] at hm
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                  by_cases hji : j = idx
                  · subst hji; rw [List.getElem_set_self] at hmk; rw [hnr] at hmk; cases hmk
                  · rw [List.getElem_set_ne (Ne.symm hji)] at hmk hmw ⊢
                    have hj0 : j < s.neighbours.val.length := by rw [List.length_set] at hj; exact hj
                    have hb := inv1.arp_due_bound (by rw [← hs2_addrs.2]; exact hp) _ (List.getElem_mem hj0) hmk hmw
                    have hunh_mono : whenReady s.unheld_since s.keep_ms.val ≤ whenReady s2.unheld_since s2.keep_ms.val := by
                      rw [hs2_keep, hs2_eq_s1]
                      by_cases hgt : s.now.val + s.keep_ms.val > U64.max
                      · rw [hovf_gt hgt]; exact whenReady_unheldFrom_ge _ inv1.unheld_le.1
                      · rw [hovf_le (by omega)]
                    have hdue_eq : s2.arp_due = s.arp_due := by rw [hs2_f]
                    rw [hdue_eq]; unfold activeAt at hb ⊢; omega
                nb_want_unicast := fun m hm hmk hmw => by
                  rw [hs2_nb_val] at hm
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                  by_cases hji : j = idx
                  · subst hji; rw [List.getElem_set_self] at hmk; rw [hnr] at hmk; cases hmk
                  · rw [List.getElem_set_ne (Ne.symm hji)] at hmk hmw ⊢
                    exact inv1.nb_want_unicast _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) hmk hmw
                owed_start_lt := by rw [hs2_f]; exact inv1.owed_start_lt
                owed_len_le := by rw [hs2_f]; exact inv1.owed_len_le
                owed_arp_rel := by rw [hs2_f]; exact inv1.owed_arp_rel
                owed_nd_rel := by
                  rw [hs2_f]
                  obtain ⟨d, lv, h1, h2, h3⟩ := inv1.owed_nd_rel
                  exact ⟨d, lv, h1, h2, h3.imp fun _ _ h => by simpa [NdNaRel, q1_tbl1, hq1_clk] using h⟩
                owed_up_start_lt := by rw [hs2_f]; exact inv1.owed_up_start_lt
                owed_up_len_le := by rw [hs2_f]; exact inv1.owed_up_len_le
                owed_up_eq := by rw [hs2_f]; exact inv1.owed_up_eq
                own_len_le := by rw [hs2_f]; exact inv1.own_len_le
                own_nonzero := by rw [hs2_f]; exact inv1.own_nonzero
                own_nodup := by rw [hs2_f]; exact inv1.own_nodup
                own_eq := by rw [hs2_f]; exact inv1.own_eq
                dups_mem := by rw [hs2_f]; exact inv1.dups_mem
                own_dad_inv := by rw [hs2_f]; exact inv1.own_dad_inv
                own_refused_inv := by (try rw [hs2_f]); exact inv1.own_refused_inv
                active_count_lt := by rw [hs2_f]; exact inv1.active_count_lt
                cache_nodup := by rw [hs2_f]; exact inv1.cache_nodup
                cache_nonmcast := by rw [hs2_f]; exact inv1.cache_nonmcast
                cache_eq := by rw [hs2_f]; exact inv1.cache_eq
                cache_fields := by rw [hs2_f]; exact inv1.cache_fields
                cache_failed := by rw [hs2_f]; exact inv1.cache_failed
                nd_cooldown := by rw [hs2_f]; exact inv1.nd_cooldown
                owedNs_perm := by rw [hs2_f]; exact inv1.owedNs_perm
                nsTimes_bound := by rw [hs2_f]; exact inv1.nsTimes_bound
                ns_unheld_le := by rw [hs2_f]; exact inv1.ns_unheld_le
                cache_spaced_le_since := by rw [hs2_f]; exact inv1.cache_spaced_le_since
                retransChangedAt_le := by rw [hs2_f]; exact inv1.retransChangedAt_le
                routers_nodup := by rw [hs2_f]; exact inv1.routers_nodup
                routers_eq := by rw [hs2_f]; exact inv1.routers_eq
                routers_fields := by rw [hs2_f]; exact inv1.routers_fields
                dests_nodup := by rw [hs2_f]; exact inv1.dests_nodup
                dests_nonmcast := by rw [hs2_f]; exact inv1.dests_nonmcast
                dest_next_lt := by rw [hs2_f]; exact inv1.dest_next_lt
                dests_eq := by rw [hs2_f]; exact inv1.dests_eq
                vars_eq := by rw [hs2_f]; exact inv1.vars_eq
                mtu_bounds := by rw [hs2_f]; exact inv1.mtu_bounds
                retrans_bounds := by rw [hs2_f]; exact inv1.retrans_bounds
                reachable_bounds := by rw [hs2_f]; exact inv1.reachable_bounds
                enabled_eq := by rw [hs2_f]; exact inv1.enabled_eq
                enabled_inv := by rw [hs2_f]; exact inv1.enabled_inv
                rs_len := by rw [hs2_f]; exact inv1.rs_len
                rs_last := by rw [hs2_f]; exact inv1.rs_last
                rs_solicit_at := by rw [hs2_f]; exact inv1.rs_solicit_at
                due_bound := by rw [hs2_f]; exact inv1.due_bound }
          | false =>
            obtain ⟨hs1_eq, hnot_held⟩ := hmerge_f hm_b
            subst s1
            have hunh_le' : ∀ u : U64, s2.unheld_since = .At u → u.val ≤ s.now.val :=
              inv1.unheld_le.1
            have hnb_in_tbl : ∀ m ∈ s2.neighbours.val, m.kept = .Resolved → s.now.val < m.until.val →
                ∃ t, (⟨0x0800, bytes4 m.address, m.link.val.map _root_.Link.ofWire⟩, t) ∈ table1 ∧
                  m.until.val = min U64.max (t + s.keep_ms.val) := by
              intro m hm hmr hmu
              rw [hs2_nb] at hm
              have hne_s : m.address ≠ sender := fun e => hnot_held m hm e ⟨hmr, hmu⟩
              obtain ⟨t0, ht0_mem, ht0_u⟩ := inv1.nb_resolved_in_table m hm hmr hmu
              refine ⟨t0, ?_, ht0_u⟩
              rw [htable1_eq, List.mem_map]
              refine ⟨(⟨0x0800, bytes4 m.address, m.link.val.map _root_.Link.ofWire⟩, t0), ht0_mem, ?_⟩
              have hne_b : bytes4 m.address ≠ bytes4 sender := fun e => hne_s (bytes4_inj e)
              simp [hne_b]
            have htbl_in_nb : ∀ ea ∈ table1, s.now.val < ea.2 + s.keep_ms.val →
                (∃ m ∈ s2.neighbours.val, m.kept = .Resolved ∧
                  ea.1 = ⟨0x0800, bytes4 m.address, m.link.val.map _root_.Link.ofWire⟩ ∧
                  ea.2 + s.keep_ms.val ≤ U64.max ∧
                  m.until.val = ea.2 + s.keep_ms.val) ∨
                (∃ u : U64, s2.unheld_since = .At u) := by
              intro ea hea hlt
              rw [htable1_eq, List.mem_map] at hea
              obtain ⟨ea0, hea0_mem, rfl⟩ := hea
              have hlt0 : s.now.val < ea0.2 + s.keep_ms.val := by
                have := hfresh1 ea0 hea0_mem; rw [hq1_clk, inv1.station_timeout] at this; exact this
              by_cases hm0 : ea0.1.pro == 0x0800 && ea0.1.spa == bytes4 sender
              · simp only [hm0, ↓reduceIte] at hlt ⊢
                have ⟨hpro0, hspa0⟩ : ea0.1.pro = 0x0800 ∧ ea0.1.spa = bytes4 sender := by
                  simp only [Bool.and_eq_true, beq_iff_eq] at hm0; exact hm0
                rcases inv1.table_in_nb ea0 hea0_mem hlt0 with ⟨m, hm_mem, hmr, hmea, hle_m, hmu⟩ | ⟨u, hu⟩
                · exfalso
                  have haddr : m.address = sender := bytes4_inj (by rw [← hspa0, hmea])
                  exact hnot_held m hm_mem haddr ⟨hmr, by rw [hmu]; exact hlt0⟩
                · right; exact ⟨u, hu⟩
              · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at hlt ⊢
                rcases inv1.table_in_nb ea0 hea0_mem hlt with ⟨m, hm_mem, hmr, hmea, hle_m, hmu⟩ | ⟨u, hu⟩
                · left; exact ⟨m, by rw [hs2_nb]; exact hm_mem, hmr, hmea, hle_m, hmu⟩
                · right; exact ⟨u, hu⟩
            exact
              { inv1 with
                medium := by rw [hs2_f]; exact inv1.medium
                station_hw := by rw [hs2_f]; exact inv1.station_hw
                station_mac := by rw [hs2_f]; exact inv1.station_mac
                station_timeout := by rw [hs2_f]; exact inv1.station_timeout
                nb_arp_waiting := fun row member unresolved => by
                  rw [hs2_nb] at member
                  obtain ⟨expired, _⟩ := inv1.nb_arp_waiting row member unresolved
                  refine ⟨fun expiry prior => by rw [hs2_now]; exact expired expiry prior, ?_⟩
                  intro counted entry found same
                  exact False.elim (noPendingTable1 row member unresolved counted entry found same)
                station_broadcasts := by rw [hs2_f]; exact inv1.station_broadcasts
                keep_ms_eq := by rw [hs2_f]; exact inv1.keep_ms_eq
                transmits_eq := by rw [hs2_f]; exact inv1.transmits_eq
                dad_one := by rw [hs2_f]; exact inv1.dad_one
                loopback_s := by rw [hs2_f]; exact inv1.loopback_s
                clock_eq := by rw [hs2_now]
                addrs4_len := by rw [hs2_addrs.2]; exact inv1.addrs4_len
                addrs4_nodup := by rw [hs2_addrs.1, hs2_addrs.2]; exact inv1.addrs4_nodup
                addrs4_eq := by rw [hs2_addrs.1, hs2_addrs.2]; exact inv1.addrs4_eq
                nb_nodup := by rw [hs2_nb]; exact inv1.nb_nodup
                nb_resolved_in_table := by rw [hs2_now, hs2_keep]; exact hnb_in_tbl
                table_in_nb := by rw [hs2_now, hs2_keep]; exact htbl_in_nb
                table_pro := fun ea hea => by
                  dsimp only [q1_tbl1] at hea
                  rw [htable1_eq, List.mem_map] at hea
                  obtain ⟨ea0, hea0, rfl⟩ := hea
                  obtain ⟨h1, h2, h3, h4⟩ := inv1.table_pro ea0 hea0
                  split
                  · refine ⟨h1, h2, by rw [hsha_eq]; simp [sender_link.property], by rw [hs2_now]⟩
                  · exact ⟨h1, h2, h3, by rw [hs2_now]; exact h4⟩
                table_nodup := by
                  have hmap : table1.map (fun ea => ea.1.spa) = q1.arp.table.map (fun ea => ea.1.spa) := by
                    rw [htable1_eq, List.map_map]
                    apply List.map_congr_left
                    intro ea _; simp only [Function.comp_apply]; split <;> rfl
                  rw [hmap]; exact inv1.table_nodup
                asked_bound := by rw [hs2_now, hs2_nb]; exact inv1.asked_bound
                nb_asked_le := by rw [hs2_now, hs2_nb]; exact inv1.nb_asked_le
                unheld_le := ⟨by rw [hs2_now]; exact hunh_le', rfl⟩
                arp_due_bound := fun hp m hm hmk hmw => by
                  rw [hs2_nb] at hm
                  have hb := inv1.arp_due_bound (by rw [← hs2_addrs.2]; exact hp) m hm hmk hmw
                  have hunh_mono : whenReady s.unheld_since s.keep_ms.val ≤ whenReady s2.unheld_since s2.keep_ms.val := by
                    rw [hs2_keep]
                  have hdue_eq : s2.arp_due = s.arp_due := by rw [hs2_f]
                  rw [hdue_eq]; unfold activeAt at hb ⊢; omega
                nb_want_unicast := by rw [hs2_nb]; exact inv1.nb_want_unicast
                owed_start_lt := by rw [hs2_f]; exact inv1.owed_start_lt
                owed_len_le := by rw [hs2_f]; exact inv1.owed_len_le
                owed_arp_rel := by rw [hs2_f]; exact inv1.owed_arp_rel
                owed_nd_rel := by
                  rw [hs2_f]
                  obtain ⟨d, lv, h1, h2, h3⟩ := inv1.owed_nd_rel
                  exact ⟨d, lv, h1, h2, h3.imp fun _ _ h => by simpa [NdNaRel, q1_tbl1, hq1_clk] using h⟩
                owed_up_start_lt := by rw [hs2_f]; exact inv1.owed_up_start_lt
                owed_up_len_le := by rw [hs2_f]; exact inv1.owed_up_len_le
                owed_up_eq := by rw [hs2_f]; exact inv1.owed_up_eq
                own_len_le := by rw [hs2_f]; exact inv1.own_len_le
                own_nonzero := by rw [hs2_f]; exact inv1.own_nonzero
                own_nodup := by rw [hs2_f]; exact inv1.own_nodup
                own_eq := by rw [hs2_f]; exact inv1.own_eq
                dups_mem := by rw [hs2_f]; exact inv1.dups_mem
                own_dad_inv := by rw [hs2_f]; exact inv1.own_dad_inv
                own_refused_inv := by (try rw [hs2_f]); exact inv1.own_refused_inv
                active_count_lt := by rw [hs2_f]; exact inv1.active_count_lt
                cache_nodup := by rw [hs2_f]; exact inv1.cache_nodup
                cache_nonmcast := by rw [hs2_f]; exact inv1.cache_nonmcast
                cache_eq := by rw [hs2_f]; exact inv1.cache_eq
                cache_fields := by rw [hs2_f]; exact inv1.cache_fields
                cache_failed := by rw [hs2_f]; exact inv1.cache_failed
                nd_cooldown := by rw [hs2_f]; exact inv1.nd_cooldown
                owedNs_perm := by rw [hs2_f]; exact inv1.owedNs_perm
                nsTimes_bound := by rw [hs2_f]; exact inv1.nsTimes_bound
                ns_unheld_le := by rw [hs2_f]; exact inv1.ns_unheld_le
                cache_spaced_le_since := by rw [hs2_f]; exact inv1.cache_spaced_le_since
                retransChangedAt_le := by rw [hs2_f]; exact inv1.retransChangedAt_le
                routers_nodup := by rw [hs2_f]; exact inv1.routers_nodup
                routers_eq := by rw [hs2_f]; exact inv1.routers_eq
                routers_fields := by rw [hs2_f]; exact inv1.routers_fields
                dests_nodup := by rw [hs2_f]; exact inv1.dests_nodup
                dests_nonmcast := by rw [hs2_f]; exact inv1.dests_nonmcast
                dest_next_lt := by rw [hs2_f]; exact inv1.dest_next_lt
                dests_eq := by rw [hs2_f]; exact inv1.dests_eq
                vars_eq := by rw [hs2_f]; exact inv1.vars_eq
                mtu_bounds := by rw [hs2_f]; exact inv1.mtu_bounds
                retrans_bounds := by rw [hs2_f]; exact inv1.retrans_bounds
                reachable_bounds := by rw [hs2_f]; exact inv1.reachable_bounds
                enabled_eq := by rw [hs2_f]; exact inv1.enabled_eq
                enabled_inv := by rw [hs2_f]; exact inv1.enabled_inv
                rs_len := by rw [hs2_f]; exact inv1.rs_len
                rs_last := by rw [hs2_f]; exact inv1.rs_last
                rs_solicit_at := by rw [hs2_f]; exact inv1.rs_solicit_at
                due_bound := by rw [hs2_f]; exact inv1.due_bound }
        -- Now branch on whether `target` is one of our IPv4 addresses
        by_cases ht_ours : target ∈ s.addresses.val.take s.addresses_len.val
        · -- We ARE the target!
          simp only [ht_ours, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hR
          have hcont : (0x0800, bytes4 target) ∈ (q1.station c).st.addrs := by
            simpa [_root_.Link.Calls.State.station] using (ours_iff_mem_addrs4 inv1 target).mpr ht_ours
          let tbl2 := if mergeSpec then tbl1 else tbl1 ++ [⟨0x0800, bytes4 sender, pkt.sha⟩]
          let table2 := _root_.Link.Station.stamp (_root_.Link.Station.Merges (q1.station c).st chk pkt)
            pkt s.now.val q1.arp.table tbl2
          have htable2_eq : table2 = if mergeSpec then table1 else table1 ++ [(⟨0x0800, bytes4 sender, pkt.sha⟩, s.now.val)] := by
            by_cases hms : mergeSpec
            · simp [table2, tbl2, table1, hms]
            · simp only [table2, tbl2, hms, Bool.false_eq_true, ↓reduceIte]
              unfold _root_.Link.Station.stamp
              rw [List.mapIdx_append]
              congr 1
              simp only [List.mapIdx_cons, List.mapIdx_nil, hmerges, hgood.2.1, hspa_eq, true_and, and_self, ↓reduceIte]
          let q2_tbl : _root_.Link.Calls.State := { q1 with arp := { q1.arp with table := table2, clock := s.now.val } }
          -- Step 3: `if merged then ok s2 else learn(s2, sender, sender_link, now, Insert.Yes)`
          have hs3_step : ∃ s3,
              (if merged then ok s2 else do let (_, s4) ← fictionet_layer_link.Link.learn Mem s2 sender sender_link s.now .Yes; ok s4) = ok s3 ∧
              s3.owed = s.owed ∧ s3.owed_start = s.owed_start ∧ s3.owed_len = s.owed_len ∧
              StateInv c s3 { q2_tbl with arp := { q2_tbl.arp with heldBack := heldOf s3.unheld_since } } ∧
              (s3.unheld_since = s.unheld_since ∨
                (s3.unheld_since = unheldFrom s.unheld_since s.keep_ms s.now ∧ ∃ ea ∈ table2, ea.2 = s.now.val)) := by
            cases hm_b : merged with
            | true =>
              simp only [↓reduceIte]
              -- Since `merged = true`, `sender` was held in `s`, so by `nb_resolved_in_table`, `mergeSpec = true`!
              obtain ⟨idx, hidx8, n, hn_get, hnr, hnaddr, hnlt, -, -, -⟩ := hmerge_t hm_b
              obtain ⟨t0, ht0_mem, -⟩ := inv1.nb_resolved_in_table n (List.mem_of_getElem? hn_get) hnr hnlt
              have hms : mergeSpec = true := by
                dsimp only [mergeSpec]
                rw [List.any_eq_true]
                refine ⟨⟨0x0800, bytes4 sender, n.link.val.map _root_.Link.ofWire⟩, ?_, by simp⟩
                rw [_root_.Link.Station.State.tbl, List.mem_map]
                exact ⟨(⟨0x0800, bytes4 n.address, n.link.val.map _root_.Link.ofWire⟩, t0), ht0_mem, by rw [hnaddr]⟩
              have hq2_eq : { q2_tbl with arp := { q2_tbl.arp with heldBack := heldOf s2.unheld_since } } = q1_tbl1 := by
                dsimp only [q2_tbl, q1_tbl1]; rw [htable2_eq, hms]; rfl
              have htbl21 : table2 = table1 := by rw [htable2_eq, hms]; rfl
              exact ⟨s2, rfl, hs2_owed.1, hs2_owed.2.1, hs2_owed.2.2, by rw [hq2_eq]; exact hinv_s2,
                by rw [htbl21]; exact hw2⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨hs1_eq, hnot_held⟩ := hmerge_f hm_b
              have hnot_held2 : ∀ m ∈ s2.neighbours.val, m.address = sender → ¬ (m.kept = .Resolved ∧ s2.now.val < m.until.val) := by
                rw [hs2_nb, hs1_eq, hs2_now]; exact hnot_held
              have hs2_now' : s.now = s2.now := hs2_now.symm
              have ordinary2 : fictionet_layer_link.Link.arp_group4 Mem s2 sender = ok false :=
                (arp_group4_matches_station s2 station hinv_s2.station_broadcasts sender).trans
                  (congrArg ok senderOrdinary)
              obtain ⟨s3, hlearn2, hs3_f, hs3_cases⟩ := learn_yes_spec s2 sender sender_link ordinary2 hnot_held2
              rw [hs2_now', hlearn2, Std.bind_ok]
              have hs3_owed : s3.owed = s.owed ∧ s3.owed_start = s.owed_start ∧ s3.owed_len = s.owed_len := by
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
              have table2Waiting (row : Neighbour) (member : row ∈ s2.neighbours.val)
                  (unresolved : row.kept = .Unresolved) (different : row.address ≠ sender)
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
              rcases hs3_cases with ⟨hs3_nb, hs3_unh, noSender⟩ | ⟨idx, hidx8, old, asked, hold_get, hold_ok, oldCooldown, hask_same, hask_new, hs3_nb_val, hovf_gt, hovf_le⟩
              · -- No free place in `s2.neighbours`: `unheld_since := whenMax s2.unheld_since (.At s.now)`
                have hunh_le3 : ∀ u : U64, s3.unheld_since = .At u → u.val ≤ s.now.val := by
                  intro u hu; rw [hs3_unh] at hu
                  have := unheldFrom_le hinv_s2.unheld_le.1 hu; rwa [hs2_now] at this
                have hw3 : (s3.unheld_since = s.unheld_since ∨
                (s3.unheld_since = unheldFrom s.unheld_since s.keep_ms s.now ∧ ∃ ea ∈ table2, ea.2 = s.now.val)) := by
                  refine Or.inr ⟨?_, _, hsender_in_tbl2, rfl⟩
                  rw [hs3_unh]
                  show unheldFrom s1.unheld_since s1.keep_ms s1.now = _
                  rw [hs1_eq]
                refine ⟨s3, rfl, hs3_owed.1, hs3_owed.2.1, hs3_owed.2.2, ?_, by rw [hs2_now]; exact hw3⟩
                exact
                  { hinv_s2 with
                    medium := by rw [hs3_f]; exact hinv_s2.medium
                    station_hw := by rw [hs3_f]; exact hinv_s2.station_hw
                    station_mac := by rw [hs3_f]; exact hinv_s2.station_mac
                    station_timeout := by rw [hs3_f]; exact hinv_s2.station_timeout
                    station_broadcasts := by rw [hs3_f]; exact hinv_s2.station_broadcasts
                    keep_ms_eq := by rw [hs3_f]; exact hinv_s2.keep_ms_eq
                    transmits_eq := by rw [hs3_f]; exact hinv_s2.transmits_eq
                    dad_one := by rw [hs3_f]; exact hinv_s2.dad_one
                    loopback_s := by rw [hs3_f]; exact hinv_s2.loopback_s
                    clock_eq := by rw [hs3_f, hs2_now]
                    addrs4_len := by rw [hs3_f]; exact hinv_s2.addrs4_len
                    addrs4_nodup := by rw [hs3_f]; exact hinv_s2.addrs4_nodup
                    addrs4_eq := by rw [hs3_f]; exact hinv_s2.addrs4_eq
                    nb_arp_waiting := fun row member unresolved => by
                      rw [hs3_nb] at member
                      have room : row.kept ≠ .Empty := by rw [unresolved]; decide
                      have old := (hinv_s2.nb_arp_waiting row member unresolved).1
                      have clock : s3.now = s2.now := by rw [hs3_f]
                      have keep : s3.keep_ms = s2.keep_ms := by rw [hs3_f]
                      refine ⟨fun expiry prior => by rw [clock]; exact old expiry prior, ?_⟩
                      rw [clock, keep]
                      exact table2Waiting row member unresolved (noSender row member room)
                    nb_arp_unresolved_wanted := by rw [hs3_nb]; exact hinv_s2.nb_arp_unresolved_wanted
                    nb_arp_attempts := by rw [hs3_nb]; exact hinv_s2.nb_arp_attempts
                    nb_arp_cooldown := by rw [hs3_nb, hs3_f]; exact hinv_s2.nb_arp_cooldown
                    nb_nodup := by rw [hs3_nb]; exact hinv_s2.nb_nodup
                    nb_resolved_in_table := fun m hm hmr hmu => by
                      rw [hs3_nb] at hm
                      have hs3_now : s3.now = s2.now := by rw [hs3_f]
                      have hs3_keep : s3.keep_ms = s2.keep_ms := by rw [hs3_f]
                      rw [hs3_now] at hmu
                      obtain ⟨t0, ht0_mem, ht0_u⟩ := hinv_s2.nb_resolved_in_table m hm hmr hmu
                      refine ⟨t0, ?_, by rw [hs3_keep]; exact ht0_u⟩
                      dsimp only [q2_tbl]; rw [htable2_eq]
                      by_cases hms : mergeSpec
                      · simp only [hms, ↓reduceIte]; exact ht0_mem
                      · simp only [hms, Bool.false_eq_true, ↓reduceIte, List.mem_append]; exact Or.inl ht0_mem
                    table_in_nb := fun ea hea hlt => by
                      have hs3_now : s3.now = s.now := by rw [hs3_f, hs2_now]
                      have hs3_keep : s3.keep_ms = s.keep_ms := by rw [hs3_f, hs2_keep]
                      rw [hs3_now, hs3_keep] at hlt
                      dsimp only [q2_tbl] at hea; rw [htable2_eq] at hea
                      by_cases hms : mergeSpec
                      · simp only [hms, ↓reduceIte] at hea
                        rcases hinv_s2.table_in_nb ea hea (by rw [hs2_now, hs2_keep]; exact hlt) with ⟨m, hm, hmr, hmea, hlem, hmu⟩ | -
                        · left; exact ⟨m, by rw [hs3_nb]; exact hm, hmr, hmea, by rw [hs3_keep]; exact by rw [← hs2_keep]; exact hlem, by rw [hs3_keep]; exact by rw [← hs2_keep]; exact hmu⟩
                        · right
                          rw [hs3_unh]; exact unheldFrom_at _ _ _
                      · simp only [hms, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton] at hea
                        rcases hea with h1 | rfl
                        · rcases hinv_s2.table_in_nb ea h1 (by rw [hs2_now, hs2_keep]; exact hlt) with ⟨m, hm, hmr, hmea, hlem, hmu⟩ | -
                          · left; exact ⟨m, by rw [hs3_nb]; exact hm, hmr, hmea, by rw [hs3_keep, ← hs2_keep]; exact hlem, by rw [hs3_keep, ← hs2_keep]; exact hmu⟩
                          · right
                            rw [hs3_unh]; exact unheldFrom_at _ _ _
                        · right
                          rw [hs3_unh]; exact unheldFrom_at _ _ _
                    table_pro := fun ea hea => by
                      have hs3_now : s3.now = s.now := by rw [hs3_f, hs2_now]
                      rw [hs3_now]; exact htbl2_pro ea hea
                    table_nodup := htbl2_nodup
                    asked_bound := by rw [hs3_f, hs3_nb]; exact hinv_s2.asked_bound
                    nb_asked_le := by rw [hs3_f, hs3_nb]; exact hinv_s2.nb_asked_le
                    unheld_le := ⟨by rw [hs3_f, hs2_now]; exact hunh_le3, rfl⟩
                    arp_due_bound := fun hp m hm hmk hmw => by
                      have hs3_now : s3.now = s.now := by rw [hs3_f, hs2_now]
                      have hs3_keep : s3.keep_ms = s2.keep_ms := by rw [hs3_f]
                      rw [hs3_nb] at hm
                      have hb := hinv_s2.arp_due_bound (by rw [hs3_f] at hp; exact hp) m hm hmk hmw
                      have hunh_mono : whenReady s2.unheld_since s2.keep_ms.val ≤ whenReady s3.unheld_since s3.keep_ms.val := by
                        rw [hs3_keep, hs3_unh]; exact whenReady_unheldFrom_ge _ hinv_s2.unheld_le.1
                      have hdue_eq : s3.arp_due = s2.arp_due := by rw [hs3_f]
                      rw [hdue_eq]; unfold activeAt at hb ⊢; omega
                    nb_want_unicast := by rw [hs3_nb]; exact hinv_s2.nb_want_unicast
                    owed_start_lt := by rw [hs3_f]; exact hinv_s2.owed_start_lt
                    owed_len_le := by rw [hs3_f]; exact hinv_s2.owed_len_le
                    owed_arp_rel := by rw [hs3_f]; exact hinv_s2.owed_arp_rel
                    owed_nd_rel := by rw [hs3_f]; exact hinv_s2.owed_nd_rel
                    owed_up_start_lt := by rw [hs3_f]; exact hinv_s2.owed_up_start_lt
                    owed_up_len_le := by rw [hs3_f]; exact hinv_s2.owed_up_len_le
                    owed_up_eq := by rw [hs3_f]; exact hinv_s2.owed_up_eq
                    own_len_le := by rw [hs3_f]; exact hinv_s2.own_len_le
                    own_nonzero := by rw [hs3_f]; exact hinv_s2.own_nonzero
                    own_nodup := by rw [hs3_f]; exact hinv_s2.own_nodup
                    own_eq := by rw [hs3_f]; exact hinv_s2.own_eq
                    dups_mem := by rw [hs3_f]; exact hinv_s2.dups_mem
                    own_dad_inv := by rw [hs3_f]; exact hinv_s2.own_dad_inv
                    own_refused_inv := by (try rw [hs3_f]); exact hinv_s2.own_refused_inv
                    active_count_lt := by rw [hs3_f]; exact hinv_s2.active_count_lt
                    cache_nodup := by rw [hs3_f]; exact hinv_s2.cache_nodup
                    cache_nonmcast := by rw [hs3_f]; exact hinv_s2.cache_nonmcast
                    cache_eq := by rw [hs3_f]; exact hinv_s2.cache_eq
                    cache_fields := by rw [hs3_f]; exact hinv_s2.cache_fields
                    cache_failed := by rw [hs3_f]; exact hinv_s2.cache_failed
                    nd_cooldown := by rw [hs3_f]; exact hinv_s2.nd_cooldown
                    owedNs_perm := by rw [hs3_f]; exact hinv_s2.owedNs_perm
                    nsTimes_bound := by rw [hs3_f]; exact hinv_s2.nsTimes_bound
                    ns_unheld_le := by rw [hs3_f]; exact hinv_s2.ns_unheld_le
                    cache_spaced_le_since := by rw [hs3_f]; exact hinv_s2.cache_spaced_le_since
                    retransChangedAt_le := by rw [hs3_f]; exact hinv_s2.retransChangedAt_le
                    routers_nodup := by rw [hs3_f]; exact hinv_s2.routers_nodup
                    routers_eq := by rw [hs3_f]; exact hinv_s2.routers_eq
                    routers_fields := by rw [hs3_f]; exact hinv_s2.routers_fields
                    dests_nodup := by rw [hs3_f]; exact hinv_s2.dests_nodup
                    dests_nonmcast := by rw [hs3_f]; exact hinv_s2.dests_nonmcast
                    dest_next_lt := by rw [hs3_f]; exact hinv_s2.dest_next_lt
                    dests_eq := by rw [hs3_f]; exact hinv_s2.dests_eq
                    vars_eq := by rw [hs3_f]; exact hinv_s2.vars_eq
                    mtu_bounds := by rw [hs3_f]; exact hinv_s2.mtu_bounds
                    retrans_bounds := by rw [hs3_f]; exact hinv_s2.retrans_bounds
                    reachable_bounds := by rw [hs3_f]; exact hinv_s2.reachable_bounds
                    enabled_eq := by rw [hs3_f]; exact hinv_s2.enabled_eq
                    enabled_inv := by rw [hs3_f]; exact hinv_s2.enabled_inv
                    rs_len := by rw [hs3_f]; exact hinv_s2.rs_len
                    rs_last := by rw [hs3_f]; exact hinv_s2.rs_last
                    rs_solicit_at := by rw [hs3_f]; exact hinv_s2.rs_solicit_at
                    due_bound := by rw [hs3_f]; exact hinv_s2.due_bound }
              · -- Inserted at slot `idx` in `s3.neighbours`
                let n_ins : Neighbour := ⟨.Resolved, sender, sender_link, core.num.U64.saturating_add s2.now s2.keep_ms, 0#u8, .No, asked⟩
                have hs3_now : s3.now = s.now := by rw [hs3_f, hs2_now]
                have hs3_keep : s3.keep_ms = s.keep_ms := by rw [hs3_f, hs2_keep]
                have hunh_le3 : ∀ u : U64, s3.unheld_since = .At u → u.val ≤ s.now.val := by
                  intro u hu
                  by_cases hgt : s2.now.val + s2.keep_ms.val > U64.max
                  · rw [hovf_gt hgt] at hu
                    have := unheldFrom_le hinv_s2.unheld_le.1 hu; rwa [hs2_now] at this
                  · rw [hovf_le (by omega)] at hu; have := hinv_s2.unheld_le.1 u hu; rwa [hs2_now] at this
                have hask_le : ∀ a : U64, asked = .At a → a.val ≤ s.now.val := by
                  intro a ha
                  by_cases hsame : old.kept ≠ .Empty ∧ old.address = sender
                  · rw [hask_same hsame] at ha
                    have := hinv_s2.nb_asked_le old (List.mem_of_getElem? hold_get) a ha
                    rwa [hs2_now] at this
                  · rw [(hask_new hsame).1] at ha; cases ha
                have hw3 : (s3.unheld_since = s.unheld_since ∨
                (s3.unheld_since = unheldFrom s.unheld_since s.keep_ms s.now ∧ ∃ ea ∈ table2, ea.2 = s.now.val)) := by
                  by_cases hgt : s2.now.val + s2.keep_ms.val > U64.max
                  · refine Or.inr ⟨?_, _, hsender_in_tbl2, rfl⟩
                    rw [hovf_gt hgt]
                    show unheldFrom s1.unheld_since s1.keep_ms s1.now = _
                    rw [hs1_eq]
                  · left
                    rw [hovf_le (by omega)]
                    show s1.unheld_since = _
                    rw [hs1_eq]
                refine ⟨s3, rfl, hs3_owed.1, hs3_owed.2.1, hs3_owed.2.2, ?_, by rw [hs2_now]; exact hw3⟩
                exact
                  { hinv_s2 with
                    medium := by rw [hs3_f]; exact hinv_s2.medium
                    station_hw := by rw [hs3_f]; exact hinv_s2.station_hw
                    station_mac := by rw [hs3_f]; exact hinv_s2.station_mac
                    station_timeout := by rw [hs3_f]; exact hinv_s2.station_timeout
                    station_broadcasts := by rw [hs3_f]; exact hinv_s2.station_broadcasts
                    keep_ms_eq := by rw [hs3_f]; exact hinv_s2.keep_ms_eq
                    transmits_eq := by rw [hs3_f]; exact hinv_s2.transmits_eq
                    dad_one := by rw [hs3_f]; exact hinv_s2.dad_one
                    loopback_s := by rw [hs3_f]; exact hinv_s2.loopback_s
                    clock_eq := by rw [hs3_now]
                    addrs4_len := by rw [hs3_f]; exact hinv_s2.addrs4_len
                    addrs4_nodup := by rw [hs3_f]; exact hinv_s2.addrs4_nodup
                    addrs4_eq := by rw [hs3_f]; exact hinv_s2.addrs4_eq
                    nb_arp_waiting := fun row member unresolved => by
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
                        have notEmpty : prior.kept ≠ .Empty := by rw [unresolved]; decide
                        have different : prior.address ≠ sender := by
                          by_cases same : old.kept ≠ .Empty ∧ old.address = sender
                          · rw [← same.2]
                            have j8 : j < 8 := by rwa [nb_len_8] at oldInside
                            exact hinv_s2.nb_nodup j idx j8 hidx8 sameIndex prior old
                              (List.getElem?_eq_getElem oldInside) hold_get notEmpty same.1
                          · exact (hask_new same).2 prior member notEmpty
                        have oldWaiting := (hinv_s2.nb_arp_waiting prior member unresolved).1
                        have clock : s3.now = s2.now := by rw [hs3_f]
                        have keep : s3.keep_ms = s2.keep_ms := by rw [hs3_f]
                        refine ⟨fun expiry recorded => by rw [clock]; exact oldWaiting expiry recorded, ?_⟩
                        rw [clock, keep]
                        exact table2Waiting prior member unresolved different
                    nb_arp_unresolved_wanted := fun row member unresolved => by
                      rw [hs3_nb_val] at member
                      rcases List.mem_or_eq_of_mem_set member with prior | rfl
                      · exact hinv_s2.nb_arp_unresolved_wanted row prior unresolved
                      · cases unresolved
                    nb_arp_attempts := fun row member unresolved => by
                      rw [hs3_nb_val] at member
                      rcases List.mem_or_eq_of_mem_set member with prior | rfl
                      · exact hinv_s2.nb_arp_attempts row prior unresolved
                      · cases unresolved
                    nb_arp_cooldown := by
                      intro address expiry live
                      have clock : s3.now = s2.now := by rw [hs3_f]
                      rw [clock] at live
                      rw [hs3_nb_val]
                      refine hinv_s2.arp_cooldown_set idx n_ins (fun row read empty => ?_)
                        (fun empty => by cases empty) address expiry live
                      rw [hold_get] at read
                      obtain rfl := Option.some.inj read
                      exact oldCooldown empty
                    nb_nodup := fun i j hi hj hij m1 m2 hm1 hm2 hne1 hne2 => by
                      rw [hs3_nb_val] at hm1 hm2
                      by_cases hi_eq : i = idx
                      · subst hi_eq
                        rw [List.getElem?_set_self (by rw [nb_len_8]; exact hidx8)] at hm1; cases hm1
                        rw [List.getElem?_set_ne (Ne.symm (Ne.symm hij))] at hm2
                        by_cases hsame : old.kept ≠ .Empty ∧ old.address = sender
                        · rw [← hsame.2]
                          exact hinv_s2.nb_nodup i j hi hj hij old m2 hold_get hm2 hsame.1 hne2
                        · exact ((hask_new hsame).2 m2 (List.mem_of_getElem? hm2) hne2).symm
                      · by_cases hj_eq : j = idx
                        · subst hj_eq
                          rw [List.getElem?_set_self (by rw [nb_len_8]; exact hidx8)] at hm2; cases hm2
                          rw [List.getElem?_set_ne (Ne.symm hi_eq)] at hm1
                          by_cases hsame : old.kept ≠ .Empty ∧ old.address = sender
                          · rw [← hsame.2]
                            exact hinv_s2.nb_nodup i j hi hj hij m1 old hm1 hold_get hne1 hsame.1
                          · exact (hask_new hsame).2 m1 (List.mem_of_getElem? hm1) hne1
                        · rw [List.getElem?_set_ne (Ne.symm hi_eq)] at hm1
                          rw [List.getElem?_set_ne (Ne.symm hj_eq)] at hm2
                          exact hinv_s2.nb_nodup i j hi hj hij m1 m2 hm1 hm2 hne1 hne2
                    nb_resolved_in_table := fun m hm hmr hmu => by
                      rw [hs3_now] at hmu; rw [hs3_nb_val] at hm
                      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                      by_cases hji : j = idx
                      · subst hji; rw [List.getElem_set_self] at hmr hmu ⊢
                        refine ⟨s.now.val, by simpa [hsha_eq] using hsender_in_tbl2, ?_⟩
                        rw [u64_saturating_add_val, hs2_now, hs2_keep, hs3_keep]
                      · rw [List.getElem_set_ne (Ne.symm hji)] at hmr hmu ⊢
                        have hj0 : j < s2.neighbours.val.length := by rw [List.length_set] at hj; exact hj
                        obtain ⟨t0, ht0_mem, ht0_u⟩ := hinv_s2.nb_resolved_in_table _ (List.getElem_mem hj0) hmr (by rw [hs2_now]; exact hmu)
                        refine ⟨t0, ?_, by rw [hs3_keep, ← hs2_keep]; exact ht0_u⟩
                        dsimp only [q2_tbl]; rw [htable2_eq]
                        by_cases hms : mergeSpec
                        · rw [ite_eq_left_of_eq_true _ _ (eq_true hms)]; exact ht0_mem
                        · rw [ite_eq_right_of_eq_false _ _ (eq_false hms)]; exact List.mem_append_left _ ht0_mem
                    table_in_nb := fun ea hea hlt => by
                      dsimp only [q2_tbl] at hea
                      rw [hs3_now, hs3_keep] at hlt
                      by_cases hsender_ea : ea.1.pro = 0x0800 ∧ ea.1.spa = bytes4 sender
                      · -- `ea` is the sender entry, which in `table2` has `sha = pkt.sha` and `time = s.now.val`
                        have hea_eq : ea = (⟨0x0800, bytes4 sender, pkt.sha⟩, s.now.val) := by
                          obtain ⟨i1, hi1, he1⟩ := List.getElem_of_mem hea
                          obtain ⟨i2, hi2, he2⟩ := List.getElem_of_mem hsender_in_tbl2
                          have hsp : (table2.map (·.1.spa))[i1]'(by rw [List.length_map]; exact hi1) =
                              (table2.map (·.1.spa))[i2]'(by rw [List.length_map]; exact hi2) := by
                            simp only [List.getElem_map, he1, he2, hsender_ea.2]
                          have hi_eq : i1 = i2 := (List.Nodup.getElem_inj_iff htbl2_nodup).mp hsp
                          subst hi_eq; rw [← he1, he2]
                        subst hea_eq
                        by_cases hgt : s2.now.val + s2.keep_ms.val > U64.max
                        · right; rw [hovf_gt hgt]; exact unheldFrom_at _ _ _
                        · left
                          refine ⟨n_ins, ?_, rfl, by simp [n_ins, hsha_eq], by rw [hs3_keep, ← hs2_keep, ← hs2_now]; omega, ?_⟩
                          · rw [hs3_nb_val]
                            have hmem' : (s2.neighbours.val.set idx n_ins)[idx]'(by rw [List.length_set, nb_len_8]; exact hidx8) ∈ _ := List.getElem_mem _
                            rwa [List.getElem_set_self] at hmem'
                          · simp only [n_ins, u64_saturating_add_val, hs2_now, hs2_keep, hs3_keep]
                            rw [hs2_now, hs2_keep] at hgt; omega
                      · -- `ea` is not the sender entry, so it came from `table1`
                        have hea1 : ea ∈ table1 := by
                          rw [htable2_eq] at hea
                          by_cases hms : mergeSpec
                          · simp only [hms, ↓reduceIte] at hea; exact hea
                          · simp only [hms, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton] at hea
                            rcases hea with h1 | h2
                            · exact h1
                            · exfalso; apply hsender_ea; rw [h2]; exact ⟨rfl, rfl⟩
                        rcases hinv_s2.table_in_nb ea hea1 (by rw [hs2_now, hs2_keep]; exact hlt) with ⟨m, hm_mem, hmr, hmea, hlem, hmu⟩ | ⟨u, hu⟩
                        · left
                          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm_mem
                          have hji : j ≠ idx := by
                            intro heq; subst heq
                            have hmj : s2.neighbours.val[j] = old := by rw [List.getElem?_eq_getElem hj] at hold_get; exact Option.some.inj hold_get
                            rw [hmj] at hmr hmea hmu
                            rcases hold_ok with hke | haddr | ⟨hnot_r, -⟩
                            · rw [hke] at hmr; cases hmr
                            · apply hsender_ea; rw [hmea, haddr]; exact ⟨rfl, rfl⟩
                            · exact hnot_r ⟨hmr, by rw [hmu, hs2_now, hs2_keep]; exact hlt⟩
                          refine ⟨s2.neighbours.val[j], ?_, hmr, hmea, by rw [hs3_keep, ← hs2_keep]; exact hlem, by rw [hs3_keep, ← hs2_keep]; exact hmu⟩
                          rw [hs3_nb_val]
                          have hmem' : (s2.neighbours.val.set idx n_ins)[j]'(by rw [List.length_set]; exact hj) ∈ _ := List.getElem_mem _
                          rwa [List.getElem_set_ne (Ne.symm hji)] at hmem'
                        · right
                          by_cases hgt : s2.now.val + s2.keep_ms.val > U64.max
                          · rw [hovf_gt hgt]; exact unheldFrom_at _ _ _
                          · rw [hovf_le (by omega)]; exact ⟨u, hu⟩
                    table_pro := fun ea hea => by rw [hs3_now]; exact htbl2_pro ea hea
                    table_nodup := htbl2_nodup
                    asked_bound := fun p hp => by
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
                            have hask_eq : asked = old.asked := hask_same ⟨hmk, haddr⟩
                            refine ⟨n_ins, ?_, by simp [n_ins], by dsimp [n_ins]; rw [← haddr]; exact hma, a, by dsimp [n_ins]; rw [hask_eq]; exact hmask, hpa⟩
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
                    nb_asked_le := fun m hm a hma => by
                      rw [hs3_now]; rw [hs3_nb_val] at hm
                      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                      by_cases hji : j = idx
                      · subst hji; rw [List.getElem_set_self] at hma; exact hask_le a hma
                      · rw [List.getElem_set_ne (Ne.symm hji)] at hma
                        have := hinv_s2.nb_asked_le _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) a hma
                        rwa [hs2_now] at this
                    unheld_le := ⟨by rw [hs3_now]; exact hunh_le3, rfl⟩
                    arp_due_bound := fun hp m hm hmk hmw => by
                      rw [hs3_nb_val] at hm
                      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                      by_cases hji : j = idx
                      · subst hji; rw [List.getElem_set_self] at hmk; cases hmk
                      · rw [List.getElem_set_ne (Ne.symm hji)] at hmk hmw ⊢
                        have hj0 : j < s2.neighbours.val.length := by rw [List.length_set] at hj; exact hj
                        have hb := hinv_s2.arp_due_bound (by rw [hs3_f] at hp; exact hp) _ (List.getElem_mem hj0) hmk hmw
                        have hunh_mono : whenReady s2.unheld_since s2.keep_ms.val ≤ whenReady s3.unheld_since s3.keep_ms.val := by
                          rw [hs3_keep, ← hs2_keep]
                          by_cases hgt : s2.now.val + s2.keep_ms.val > U64.max
                          · rw [hovf_gt hgt]; exact whenReady_unheldFrom_ge _ hinv_s2.unheld_le.1
                          · rw [hovf_le (by omega)]
                        have hdue_eq : s3.arp_due = s2.arp_due := by rw [hs3_f]
                        rw [hdue_eq]; unfold activeAt at hb ⊢; omega
                    nb_want_unicast := fun m hm hmk hmw => by
                      rw [hs3_nb_val] at hm
                      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
                      by_cases hji : j = idx
                      · subst hji; rw [List.getElem_set_self] at hmk; cases hmk
                      · rw [List.getElem_set_ne (Ne.symm hji)] at hmk hmw ⊢
                        exact hinv_s2.nb_want_unicast _ (List.getElem_mem (by rw [List.length_set] at hj; exact hj)) hmk hmw
                    owed_start_lt := by rw [hs3_f]; exact hinv_s2.owed_start_lt
                    owed_len_le := by rw [hs3_f]; exact hinv_s2.owed_len_le
                    owed_arp_rel := by rw [hs3_f]; exact hinv_s2.owed_arp_rel
                    owed_nd_rel := by rw [hs3_f]; exact hinv_s2.owed_nd_rel
                    owed_up_start_lt := by rw [hs3_f]; exact hinv_s2.owed_up_start_lt
                    owed_up_len_le := by rw [hs3_f]; exact hinv_s2.owed_up_len_le
                    owed_up_eq := by rw [hs3_f]; exact hinv_s2.owed_up_eq
                    own_len_le := by rw [hs3_f]; exact hinv_s2.own_len_le
                    own_nonzero := by rw [hs3_f]; exact hinv_s2.own_nonzero
                    own_nodup := by rw [hs3_f]; exact hinv_s2.own_nodup
                    own_eq := by rw [hs3_f]; exact hinv_s2.own_eq
                    dups_mem := by rw [hs3_f]; exact hinv_s2.dups_mem
                    own_dad_inv := by rw [hs3_f]; exact hinv_s2.own_dad_inv
                    own_refused_inv := by (try rw [hs3_f]); exact hinv_s2.own_refused_inv
                    active_count_lt := by rw [hs3_f]; exact hinv_s2.active_count_lt
                    cache_nodup := by rw [hs3_f]; exact hinv_s2.cache_nodup
                    cache_nonmcast := by rw [hs3_f]; exact hinv_s2.cache_nonmcast
                    cache_eq := by rw [hs3_f]; exact hinv_s2.cache_eq
                    cache_fields := by rw [hs3_f]; exact hinv_s2.cache_fields
                    cache_failed := by rw [hs3_f]; exact hinv_s2.cache_failed
                    nd_cooldown := by rw [hs3_f]; exact hinv_s2.nd_cooldown
                    owedNs_perm := by rw [hs3_f]; exact hinv_s2.owedNs_perm
                    nsTimes_bound := by rw [hs3_f]; exact hinv_s2.nsTimes_bound
                    ns_unheld_le := by rw [hs3_f]; exact hinv_s2.ns_unheld_le
                    cache_spaced_le_since := by rw [hs3_f]; exact hinv_s2.cache_spaced_le_since
                    retransChangedAt_le := by rw [hs3_f]; exact hinv_s2.retransChangedAt_le
                    routers_nodup := by rw [hs3_f]; exact hinv_s2.routers_nodup
                    routers_eq := by rw [hs3_f]; exact hinv_s2.routers_eq
                    routers_fields := by rw [hs3_f]; exact hinv_s2.routers_fields
                    dests_nodup := by rw [hs3_f]; exact hinv_s2.dests_nodup
                    dests_nonmcast := by rw [hs3_f]; exact hinv_s2.dests_nonmcast
                    dest_next_lt := by rw [hs3_f]; exact hinv_s2.dest_next_lt
                    dests_eq := by rw [hs3_f]; exact hinv_s2.dests_eq
                    vars_eq := by rw [hs3_f]; exact hinv_s2.vars_eq
                    mtu_bounds := by rw [hs3_f]; exact hinv_s2.mtu_bounds
                    retrans_bounds := by rw [hs3_f]; exact hinv_s2.retrans_bounds
                    reachable_bounds := by rw [hs3_f]; exact hinv_s2.reachable_bounds
                    enabled_eq := by rw [hs3_f]; exact hinv_s2.enabled_eq
                    enabled_inv := by rw [hs3_f]; exact hinv_s2.enabled_inv
                    rs_len := by rw [hs3_f]; exact hinv_s2.rs_len
                    rs_last := by rw [hs3_f]; exact hinv_s2.rs_last
                    rs_solicit_at := by rw [hs3_f]; exact hinv_s2.rs_solicit_at
                    due_bound := by rw [hs3_f]; exact hinv_s2.due_bound }
          obtain ⟨s3, hs3_run, hs3_ow, hs3_st, hs3_len, hinv3, hw3⟩ := hs3_step
          rw [hs3_run, Std.bind_ok, hu16_get, Std.bind_ok] at hR
          by_cases hop1 : core.num.U16.from_be_bytes decoded.header.operation = 1#u16
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hop1)] at hR
            have hpkt_op1 : pkt.op = 1 := by simp [pkt, hop1]
            let arpOut : ArpOut := { operation := 2#u16, target_link := sender_link, target := sender, sender := target }
            obtain ⟨s4, owe_spec_post⟩ :=
              owe_spec s3 (.Arp arpOut) (by rw [hs3_st]; exact inv1.owed_start_lt) (by rw [hs3_len]; exact howed_lt)
            have howe := owe_spec_post.run
            have hs4_st := owe_spec_post.owed_start_eq
            have hs4_len := owe_spec_post.len_inc
            have hs4_f := owe_spec_post.frame
            have hs4_ring := owe_spec_post.ring
            rw [howe, Std.bind_ok] at hR
            let rp : _root_.Link.Arp.Reply :=
              ⟨pkt.sha, { pkt with op := 2, sha := (q1.station c).st.hw, spa := bytes4 target, tha := pkt.sha, tpa := bytes4 sender }⟩
            let owedItem : _root_.Link.Station.Owed := ⟨(q1.station c).st, chk, q1.arp.tbl, tbl2, pkt, rp⟩
            obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q1.nd s.now.val
            let q' : _root_.Link.Calls.State :=
              { q2_tbl with arp := { q2_tbl.arp with owed := q1.arp.owed ++ [owedItem] },
                            nd := { q1.nd with missedDeadline := m } }
            have hrecv_eq : _root_.Link.Arp.receive (q1.station c).st chk q1.arp.tbl pkt = (tbl2, some rp) := by
              rw [hrecv_unfold]; simp [hcont, hpkt_op1, tbl2, rp, mergeSpec, tbl1]
            have hstep : _root_.Link.Calls.Step c q1 (.station (.arp b f s.now.val chk pkt)) q' := by
              refine LinkStep.station_iff.mpr ⟨q'.arp, m, { station := (LinkStationStep.arp_iff.mpr { receives := hrec, recognized := hrecog, hln := rfl, parses := by rw [hof, hok], clock_le := by rw [hq1_clk], adds_or_unasked := Or.inl rfl, next := ?_ }), missed := hm, next := rfl, ip_not_nd := (fun _ _ _ h => by cases h), medium := Or.inr inv1.bareIp_false }⟩
              rw [hrecv_eq]; rfl
            have hrel_item : ArpOwedRel (s3.address.val.map _root_.Link.ofWire) arpOut owedItem := by
              refine ⟨rfl, inv1.station_hrd, hinv3.station_hw, hsha_eq, ?_, hwf, hrecv_eq⟩
              simp [owedItem, rp, arpOut, hgood.1, hgood.2.1, hsha_eq, hinv3.station_hw, _root_.Link.Calls.State.station]
            let qfin : _root_.Link.Calls.State := { q' with arp := { q'.arp with heldBack := heldOf s3.unheld_since } }
            have hinv4 : StateInv c s4 qfin :=
              { hinv3.with_missedDeadline m (fun h => hm.mpr (Or.inl h)) with
                medium := by rw [hs4_f]; exact hinv3.medium
                station_hw := by rw [hs4_f]; exact hinv3.station_hw
                station_mac := by rw [hs4_f]; exact hinv3.station_mac
                station_timeout := by rw [hs4_f]; exact hinv3.station_timeout
                station_broadcasts := by rw [hs4_f]; exact hinv3.station_broadcasts
                keep_ms_eq := by rw [hs4_f]; exact hinv3.keep_ms_eq
                transmits_eq := by rw [hs4_f]; exact hinv3.transmits_eq
                dad_one := by rw [hs4_f]; exact hinv3.dad_one
                loopback_s := by rw [hs4_f]; exact hinv3.loopback_s
                clock_eq := by rw [hs4_f]; exact hinv3.clock_eq
                addrs4_len := by rw [hs4_f]; exact hinv3.addrs4_len
                addrs4_nodup := by rw [hs4_f]; exact hinv3.addrs4_nodup
                addrs4_eq := by rw [hs4_f]; exact hinv3.addrs4_eq
                nb_arp_waiting := by rw [hs4_f]; exact hinv3.nb_arp_waiting
                nb_arp_unresolved_wanted := by rw [hs4_f]; exact hinv3.nb_arp_unresolved_wanted
                nb_arp_attempts := by rw [hs4_f]; exact hinv3.nb_arp_attempts
                nb_arp_cooldown := by rw [hs4_f]; exact hinv3.nb_arp_cooldown
                nb_nodup := by rw [hs4_f]; exact hinv3.nb_nodup
                nb_resolved_in_table := by rw [hs4_f]; exact hinv3.nb_resolved_in_table
                table_in_nb := by rw [hs4_f]; exact hinv3.table_in_nb
                table_pro := by rw [hs4_f]; exact hinv3.table_pro
                asked_bound := by rw [hs4_f]; exact hinv3.asked_bound
                nb_asked_le := by rw [hs4_f]; exact hinv3.nb_asked_le
                unheld_le := by rw [hs4_f]; exact hinv3.unheld_le
                arp_due_bound := by rw [hs4_f]; exact hinv3.arp_due_bound
                nb_want_unicast := by rw [hs4_f]; exact hinv3.nb_want_unicast
                owed_start_lt := by rw [hs4_st]; exact hinv3.owed_start_lt
                owed_len_le := by rw [hs4_len, hs3_len]; omega
                owed_arp_rel := by
                  have haddr_eq : s4.address = s3.address := by rw [hs4_f]
                  rw [haddr_eq, hs4_ring]
                  unfold owedArps; rw [List.filterMap_append]
                  have happ : ∀ {α β : Type} {R : α → β → Prop} {a₁ a₂ b₁ b₂},
                      List.Forall₂ R a₁ b₁ → List.Forall₂ R a₂ b₂ → List.Forall₂ R (a₁ ++ a₂) (b₁ ++ b₂) := by
                    intro _ _ _ _ _ _ _ h1 h2; induction h1 with
                    | nil => simpa using h2
                    | cons h _ ih => exact .cons h ih
                  exact happ hinv3.owed_arp_rel (.cons hrel_item .nil)
                owed_nd_rel := by
                  have haddr_eq : s4.address = s3.address := by rw [hs4_f]
                  have hnow_eq : s4.now = s3.now := by rw [hs4_f]
                  rw [haddr_eq, hnow_eq, hs4_ring]
                  unfold owedNds; rw [List.filterMap_append]
                  obtain ⟨d, lv, h1, h2, h3⟩ := hinv3.owed_nd_rel
                  refine ⟨d, lv, h1, fun x hx => ?_,
                    by simpa [owedNds] using h3.imp (fun _ _ h => by simpa [NdNaRel, _root_.Link.Calls.NdState.assigned, q'] using h)⟩
                  rcases h2 x hx with hmd | hrest
                  · exact Or.inl (hm.mpr (Or.inl hmd))
                  · exact Or.inr hrest
                owed_up_start_lt := by rw [hs4_f]; exact hinv3.owed_up_start_lt
                owed_up_len_le := by rw [hs4_f]; exact hinv3.owed_up_len_le
                owed_up_eq := by rw [hs4_f]; exact hinv3.owed_up_eq
                own_len_le := by rw [hs4_f]; exact hinv3.own_len_le
                own_nonzero := by rw [hs4_f]; exact hinv3.own_nonzero
                own_nodup := by rw [hs4_f]; exact hinv3.own_nodup
                own_eq := by rw [hs4_f]; exact hinv3.own_eq
                dups_mem := by rw [hs4_f]; exact hinv3.dups_mem
                own_dad_inv := by rw [hs4_f]; exact hinv3.own_dad_inv
                own_refused_inv := by (try rw [hs4_f]); exact hinv3.own_refused_inv
                active_count_lt := by rw [hs4_f]; exact hinv3.active_count_lt
                cache_nodup := by rw [hs4_f]; exact hinv3.cache_nodup
                cache_nonmcast := by rw [hs4_f]; exact hinv3.cache_nonmcast
                cache_eq := by rw [hs4_f]; exact hinv3.cache_eq
                cache_fields := by rw [hs4_f]; exact hinv3.cache_fields
                cache_failed := by rw [hs4_f]; exact hinv3.cache_failed
                nd_cooldown := by rw [hs4_f]; exact hinv3.nd_cooldown
                owedNs_perm := by rw [hs4_f]; exact hinv3.owedNs_perm
                nsTimes_bound := by rw [hs4_f]; exact hinv3.nsTimes_bound
                ns_unheld_le := by rw [hs4_f]; exact hinv3.ns_unheld_le
                cache_spaced_le_since := by rw [hs4_f]; exact hinv3.cache_spaced_le_since
                retransChangedAt_le := by rw [hs4_f]; exact hinv3.retransChangedAt_le
                routers_nodup := by rw [hs4_f]; exact hinv3.routers_nodup
                routers_eq := by rw [hs4_f]; exact hinv3.routers_eq
                routers_fields := by rw [hs4_f]; exact hinv3.routers_fields
                dests_nodup := by rw [hs4_f]; exact hinv3.dests_nodup
                dests_nonmcast := by rw [hs4_f]; exact hinv3.dests_nonmcast
                dest_next_lt := by rw [hs4_f]; exact hinv3.dest_next_lt
                dests_eq := by rw [hs4_f]; exact hinv3.dests_eq
                vars_eq := by rw [hs4_f]; exact hinv3.vars_eq
                mtu_bounds := by rw [hs4_f]; exact hinv3.mtu_bounds
                retrans_bounds := by rw [hs4_f]; exact hinv3.retrans_bounds
                reachable_bounds := by rw [hs4_f]; exact hinv3.reachable_bounds
                enabled_eq := by rw [hs4_f]; exact hinv3.enabled_eq
                enabled_inv := by rw [hs4_f]; exact hinv3.enabled_inv
                rs_len := by rw [hs4_f]; exact hinv3.rs_len
                rs_last := by rw [hs4_f]; exact hinv3.rs_last
                rs_solicit_at := by rw [hs4_f]; exact hinv3.rs_solicit_at
                due_bound := by rw [hs4_f]; exact hinv3.due_bound }
            obtain ⟨es2, hruns2, hsil2⟩ := holdBack_tail (q := q') (w' := s3.unheld_since)
              inv1.bareIp_false inv1.station_timeout inv1.unheld_le.2 rfl hw3
            obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := arp_runs_sides (es1 := es1) (es2 := es2)
              (ev := .station (.arp b f s.now.val chk pkt)) (now := s.now.val) (b := b)
              (fun e he => let h := hsil1 e he; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by rw [h.2.2.2.2, inv.clock_eq]⟩)
              hsil2 rfl rfl rfl rfl rfl
            exact ⟨s4, es1 ++ [.station (.arp b f s.now.val chk pkt)] ++ es2, qfin, { run := hR0.trans hR.symm, runs := runs_append (.snoc hruns1 hstep) hruns2, below_out := hb1, above_out := hb2, up_out := hb3, down_out := hb4, time_ok := hb5, inv := hinv4 }⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hop1)] at hR
            have hpkt_op_ne : pkt.op ≠ 1 := fun e => hop1 (UScalar.eq_of_val_eq e)
            have hrecv_eq : _root_.Link.Arp.receive (q1.station c).st chk q1.arp.tbl pkt = (tbl2, none) := by
              rw [hrecv_unfold]; simp [hcont, hpkt_op_ne, tbl2, mergeSpec, tbl1]
            obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q1.nd s.now.val
            let q2_tbl' : _root_.Link.Calls.State := { q2_tbl with nd := { q1.nd with missedDeadline := m } }
            have hstep : _root_.Link.Calls.Step c q1 (.station (.arp b f s.now.val chk pkt)) q2_tbl' := by
              refine LinkStep.station_iff.mpr ⟨q2_tbl.arp, m, { station := (LinkStationStep.arp_iff.mpr { receives := hrec, recognized := hrecog, hln := rfl, parses := by rw [hof, hok], clock_le := by rw [hq1_clk], adds_or_unasked := Or.inl rfl, next := ?_ }), missed := hm, next := rfl, ip_not_nd := (fun _ _ _ h => by cases h), medium := Or.inr inv1.bareIp_false }⟩
              rw [hrecv_eq]; simp [q2_tbl, table2]
            obtain ⟨es2, hruns2, hsil2⟩ := holdBack_tail (q := q2_tbl') (w' := s3.unheld_since)
              inv1.bareIp_false inv1.station_timeout inv1.unheld_le.2 rfl hw3
            obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := arp_runs_sides (es1 := es1) (es2 := es2)
              (ev := .station (.arp b f s.now.val chk pkt)) (now := s.now.val) (b := b)
              (fun e he => let h := hsil1 e he; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by rw [h.2.2.2.2, inv.clock_eq]⟩)
              hsil2 rfl rfl rfl rfl rfl
            exact ⟨s3, es1 ++ [.station (.arp b f s.now.val chk pkt)] ++ es2, _, { run := hR0.trans hR.symm, runs := runs_append (.snoc hruns1 hstep) hruns2, below_out := hb1, above_out := hb2, up_out := hb3, down_out := hb4, time_ok := hb5, inv := hinv3.with_missedDeadline m (fun h => hm.mpr (Or.inl h)) }⟩
        · -- We are NOT the target
          simp only [ht_ours, decide_false, Bool.not_false, ↓reduceIte] at hR
          have hnot_cont : (0x0800, bytes4 target) ∉ (q1.station c).st.addrs := by
            intro h
            exact ht_ours ((ours_iff_mem_addrs4 inv1 target).mp (by simpa [_root_.Link.Calls.State.station] using h))
          obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q1.nd s.now.val
          let qa : _root_.Link.Calls.State :=
            { q1 with arp := { q1.arp with table := table1, clock := s.now.val },
                      nd := { q1.nd with missedDeadline := m } }
          have hstep : _root_.Link.Calls.Step c q1 (.station (.arp b f s.now.val chk pkt)) qa := by
            refine LinkStep.station_iff.mpr ⟨qa.arp, m, { station := (LinkStationStep.arp_iff.mpr { receives := hrec, recognized := hrecog, hln := rfl, parses := by rw [hof, hok], clock_le := by rw [hq1_clk], adds_or_unasked := Or.inl rfl, next := ?_ }), missed := hm, next := rfl, ip_not_nd := (fun _ _ _ h => by cases h), medium := Or.inr inv1.bareIp_false }⟩
            rw [hrecv_unfold]; simp [hnot_cont, qa, table1, tbl1]
          obtain ⟨es2, hruns2, hsil2⟩ := holdBack_tail (q := qa) (w' := s2.unheld_since)
            inv1.bareIp_false inv1.station_timeout inv1.unheld_le.2 rfl hw2
          obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := arp_runs_sides (es1 := es1) (es2 := es2)
            (ev := .station (.arp b f s.now.val chk pkt)) (now := s.now.val) (b := b)
            (fun e he => let h := hsil1 e he; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by rw [h.2.2.2.2, inv.clock_eq]⟩)
            hsil2 rfl rfl rfl rfl rfl
          exact ⟨s2, es1 ++ [.station (.arp b f s.now.val chk pkt)] ++ es2, _, { run := hR0.trans hR.symm, runs := runs_append (.snoc hruns1 hstep) hruns2, below_out := hb1, above_out := hb2, up_out := hb3, down_out := hb4, time_ok := hb5, inv := hinv_s2.with_missedDeadline m (fun h => hm.mpr (Or.inl h)) }⟩

end LinkLayerArp
