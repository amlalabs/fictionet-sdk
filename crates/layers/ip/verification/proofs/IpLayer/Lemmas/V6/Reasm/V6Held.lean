import IpLayer.Lemmas.V6.Silence
import IpLayer.Lemmas.V6.Icmp.V6MessageOf
import IpLayer.Lemmas.V6.Icmp.V6Transport
import IpLayer.Lemmas.V6.Reasm.ReasmNotAccOfDecodeErr
import IpLayer.Lemmas.V6.Send.V6ReportInnerSpec3
import IpLayer.Lemmas.Arrive.HostMoves
import IpLayer.Top.Join.OwedSameLimit4

/-! # IPv6 reassembly (`v6.held`, `v6.timed_out`, `v6.reassembled`)

This file: `v6_held_spec`, `overwrite_singleton_eq_set`, `overwrite_nat2_eq_set45`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

theorem v6_held_spec (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6)
    (cast : fictionet_interface_packets.LinkCast) (unit : Slice U8)
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire unit.val)) :
    ∃ ou, v6.held cast unit = ok ou ∧
      match ou with
      | none =>
          limit6 (wire unit.val) ≤ U32.max →
          (¬ ∃ pr pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) pr pos ∧
              pr ≠ 58 ∧ pr ≠ 50 ∧ pr ≠ 51 ∧ (hostOf c e4 e6 g4 g6).upper6 pr = true) ∧
          (∀ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) 58 pos →
              RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire unit.val) .none true ∨
              ∃ mtu q0, icmp6Meaning (slice (wire unit.val) pos (limit6 (wire unit.val) - pos)) =
                some (.packetTooBig mtu q0) ∧ mtu.toNat < ipv6MinMtu)
      | some u =>
        (∃ pr rec6,
          Recv6 (hostOf c e4 e6 g4 g6) (wire unit.val) (cast != .Unicast) (.transport pr rec6) ∧
          (¬ ∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) 58 pos) ∧
          ReadUp6 u (.upward (.transport pr rec6)) ∧
          (∀ pr' dg', u = .Upward (.Transport pr' dg') →
            wire dg'.packet.val = (wire unit.val).take (limit6 (wire unit.val)) ∧
            dg'.link = cast ∧ limit6 (wire unit.val) ≤ U32.max)) ∨
        (∃ pos out pr x,
          Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) 58 pos ∧
          RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire unit.val) out true ∧
          ReadUp6 u (.upward out) ∧
          (∀ (q : Whole.State) now st sent6 sent6Frag,
            Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now st sent6 sent6Frag (room6 (hostOf c e4 e6 g4 g6) q)
                (wire unit.val) pos
              (.toUpperLayer pr x) [] sent6Frag st true q.pmtu6Slots
                (heldSource := fun src => q.six.held.any (fun a => src == a.1))) ∧
          Icmp6Reads (wire unit.val) pos x) := by
  obtain ⟨dec, hdec_ok, hdec_spec⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode unit)
  cases dec with
  | Err refusal =>
    have hnot_acc := reasm_not_acc_of_decode_err c e4 e6 g4 g6 (wire unit.val) refusal
      (by cases refusal <;> exact hdec_spec)
    refine ⟨none, by unfold v6.held; rw [hdec_ok, bind_ok], fun _ => ⟨?_, ?_⟩⟩
    · rintro ⟨pr, pos, ha, _⟩; exact hnot_acc pr pos ha
    · intro pos ha; exact absurd ha (hnot_acc 58 pos)
  | Ok h =>
    have shown := Ipv6Walk.decode_spec Ipv6Walk.receiver_represents Ipv6Walk.receiver_upper unit
    rw [hdec_ok, WP.spec_ok, ← wire_eq] at shown
    obtain ⟨hcw_eq, len, hfit, version, hend_eq, hsrc_eq, hdst_eq, -, hlim_at⟩ := shown
    have hcond : (wire unit.val).length ≥ 40 ∧ (wire unit.val).length ≥ 40 + v6PacketPayloadLength (wire unit.val) ∧
        v6Version (wire unit.val) = 6 := ⟨len, hfit, version⟩
    have hfit : limit6 (wire unit.val) ≤ (wire unit.val).length := hfit
    have hno_mj := (decode_walk_ok unit h hdec_ok).no_missing_jumbo
    have hto_wf := walkChain_to_walkFrom c e4 e6 g4 g6 (wire unit.val) hfit hno_mj len version hlim_at
    cases htl : h.tail with
    | Ipsec pr_i at_i =>
      have hcw_i : (ipv6Walk Ipv6Walk.C (wire unit.val)).result = .ok (.ipsec pr_i.val at_i.val) := by
        rw [htl] at hcw_eq; exact hcw_eq
      obtain ⟨_, hwk⟩ := hto_wf.ipsec pr_i.val at_i.val hcw_i
      refine ⟨none, by unfold v6.held; rw [hdec_ok, bind_ok]; dsimp only; rw [htl], fun _ => ⟨?_, ?_⟩⟩
      · rintro ⟨_, _, ha, _⟩; have hw := ha.2.2; rw [hwk] at hw; cases hw
      · intro _ ha; exfalso; have hw := ha.2.2; rw [hwk] at hw; cases hw
    | NoNext at_n =>
      have hcw_n : (ipv6Walk Ipv6Walk.C (wire unit.val)).result = .ok (.noNext at_n.val) := by
        rw [htl] at hcw_eq; exact hcw_eq
      have hwk := hto_wf.no_next at_n.val hcw_n
      refine ⟨none, by unfold v6.held; rw [hdec_ok, bind_ok]; dsimp only; rw [htl], fun _ => ⟨?_, ?_⟩⟩
      · rintro ⟨_, _, ha, _⟩; have hw := ha.2.2; rw [hwk] at hw; cases hw
      · intro _ ha; exfalso; have hw := ha.2.2; rw [hwk] at hw; cases hw
    | Fragment at_f =>
      have hcw_f : (ipv6Walk Ipv6Walk.C (wire unit.val)).result = .ok (.fragmentData (at_f.val + 8)) := by
        rw [htl] at hcw_eq; exact hcw_eq
      obtain ⟨_, _, hwk⟩ := hto_wf.fragment (at_f.val + 8) hcw_f
      refine ⟨none, by unfold v6.held; rw [hdec_ok, bind_ok]; dsimp only; rw [htl], fun _ => ⟨?_, ?_⟩⟩
      · rintro ⟨_, _, ha, _⟩; have hw := ha.2.2; rw [hwk] at hw; cases hw
      · intro _ ha; exfalso; have hw := ha.2.2; rw [hwk] at hw; cases hw
    | Upper pr at_ =>
      by_cases hgt32 : h.end > UScalar.cast .Usize core.num.U32.MAX
      · have hgt_lim : U32.max < limit6 (wire unit.val) := by
          have hmax32 : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = U32.max := by
            rw [U32.cast_Usize_val_eq]; simp [U32.max, U32.numBits]; rfl
          have : (UScalar.cast .Usize core.num.U32.MAX : Usize).val < h.end.val := hgt32
          rw [hend_eq, hmax32] at this; exact this
        exact ⟨none, (by
          unfold v6.held; rw [hdec_ok, bind_ok]; dsimp only; rw [htl]
          exact v6_step_bind (show lift (UScalar.cast .Usize core.num.U32.MAX) = ok _ from rfl) (by rw [v6_if_t hgt32])),
          fun hle32 => absurd hle32 (Nat.not_le.mpr hgt_lim)⟩
      · have hend32 : h.end.val ≤ U32.max := by
          have hmax32 : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = U32.max := by
            rw [U32.cast_Usize_val_eq]; simp [U32.max, U32.numBits]; rfl
          have : ¬ (UScalar.cast .Usize core.num.U32.MAX : Usize).val < h.end.val := fun hc => hgt32 hc
          omega
        have h40 : 40 ≤ unit.length := by simpa [wire_length] using hcond.1
        have hlim : h.end.val = limit6 (wire unit.val) := hend_eq
        have hend_le : h.end.val ≤ unit.length := by rw [hlim]; simpa [wire_length] using hfit
        have hcw_ok : (ipv6Walk Ipv6Walk.C (wire unit.val)).result = .ok (.upper pr.val at_.val) := by
          rw [htl] at hcw_eq; exact hcw_eq
        have hwf_eq := hto_wf.upper pr.val at_.val hcw_ok
        have hacc : Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) pr.val at_.val := ⟨⟨hcond.1, hcond.2.2, hfit⟩, haddr, hwf_eq⟩
        have hcu_at := chainUpperAt_of_walkChain_upper (v6PacketPayloadLength (wire unit.val))
          (v6PayloadLength (wire unit.val)) (v6Payload (wire unit.val)) (v6NextHeader (wire unit.val)) 6 40 true
          pr.val at_.val (by unfold ipv6Walk at hcw_ok; rw [v6_if_f hno_mj] at hcw_ok; exact hcw_ok)
        have h40_at : 40 ≤ at_.val := (chainUpperAt_bounds _ _ _ _ _ hcu_at).1
        have hle_end : at_.val ≤ h.end.val := by
          have hbd := (chainUpperAt_bounds _ _ _ _ _ hcu_at).2
          have hwl : (wire unit.val).length = unit.val.length := wire_length unit.val
          have hpl_l : (v6Payload (wire unit.val)).length = v6PacketPayloadLength (wire unit.val) := by
            unfold v6Payload slice; simp [List.length_take, List.length_drop]; omega
          rw [hlim]; unfold limit6 payloadLength6; omega
        have hv6icmp : v6.ICMP6 = 58#u8 := by unfold v6.ICMP6 fictionet_proto_ip.ipv6.ICMPV6; rfl
        by_cases h58 : pr = v6.ICMP6
        · subst h58
          have h58v : v6.ICMP6.val = 58 := by rw [hv6icmp]; rfl
          have hacc58 : Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) 58 at_.val := h58v ▸ hacc
          have hnot_other58 : ¬ ∃ pr' pos', Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) pr' pos' ∧
              pr' ≠ 58 ∧ pr' ≠ 50 ∧ pr' ≠ 51 ∧ (hostOf c e4 e6 g4 g6).upper6 pr' = true := by
            rintro ⟨pr', pos', ha', hne58', _⟩
            have hw := ha'.2.2; rw [hwf_eq, h58v] at hw; injection hw with hp _; exact hne58' hp.symm
          have hacc58_uniq : ∀ pos', Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) 58 pos' → pos' = at_.val := by
            intro pos' ha'; have hw := ha'.2.2; rw [hwf_eq] at hw; injection hw with _ hp; exact hp.symm
          obtain ⟨om, hom_ok, hom_spec⟩ := v6_message_of_spec h at_ unit h40 hle_end hend_le hsrc_eq hdst_eq hlim
          have hdisp := v6_held_icmp_dispatch h at_ cast unit om hdec_ok htl hgt32 hom_ok
          cases om with
          | none =>
            obtain ⟨err_i, herr_i⟩ := hom_spec
            have hrec_n : RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire unit.val) .none true := by
              rintro ⟨pos', _, _, _, ha', hval, _, heq', _⟩
              have := hacc58_uniq pos' ha'; subst this
              obtain ⟨hck', hlen8', _⟩ := hval none
              cases err_i with
              | truncated =>
                unfold Icmp6HasError at herr_i
                have : (slice (wire unit.val) at_.val (limit6 (wire unit.val) - at_.val)).length ≥ 8 := hlen8'
                have hbound : (if icmp6IsKnown (icmpType (slice (wire unit.val) at_.val (limit6 (wire unit.val) - at_.val))) then 8 else 4) ≤ 8 := by
                  split <;> omega
                omega
              | badChecksum =>
                apply herr_i.2
                unfold ValidChecksum Control.checksumBytes control6 at hck'
                have hs_nat : natBytes 16 (addr6 (source6 (wire unit.val))).toNat = source6 (wire unit.val) := by
                  rw [source6_eq (wire unit.val) hcond.1, show v6Src (wire unit.val) = h.source.val from hsrc_eq.symm,
                    addr6_natBytes, UScalar.bv_toNat]
                have hd_nat : natBytes 16 (addr6 (destination6 (wire unit.val))).toNat = destination6 (wire unit.val) := by
                  rw [destination6_eq (wire unit.val) hcond.1, show v6Dst (wire unit.val) = h.destination.val from hdst_eq.symm,
                    addr6_natBytes, UScalar.bv_toNat]
                unfold Icmp6ChecksumVerifies pseudoHeader6
                simpa [hs_nat, hd_nat, nhIcmpv6, List.append_assoc] using hck'
              | undefinedCode =>
                unfold Icmp6HasError icmpType icmpCode at herr_i
                obtain ⟨_, h129, _⟩ := herr_i
                unfold icmp6Message errorQuote6 at heq'; rw [h129] at heq'; cases heq'
            exact ⟨none, hdisp, fun _ => ⟨hnot_other58, fun _ _ => Or.inl hrec_n⟩⟩
          | some msg =>
            obtain ⟨hno_err, hck, hmean_i⟩ := hom_spec
            let mm := slice (wire unit.val) at_.val (limit6 (wire unit.val) - at_.val)
            let src6 := addr6 (source6 (wire unit.val))
            let dst6 := addr6 (destination6 (wire unit.val))
            have hsrc_bv : h.source.bv = src6 := by
              rw [show src6 = addr6 (source6 (wire unit.val)) from rfl, source6_eq (wire unit.val) hcond.1,
                show v6Src (wire unit.val) = h.source.val from hsrc_eq.symm, addr6_natBytes]
            have hdst_bv : h.destination.bv = dst6 := by
              rw [show dst6 = addr6 (destination6 (wire unit.val)) from rfl, destination6_eq (wire unit.val) hcond.1,
                show v6Dst (wire unit.val) = h.destination.val from hdst_eq.symm, addr6_natBytes]
            have hq_helper : ∀ (x : Icmp6Message),
                icmp6Meaning mm = some x → errorQuote6 x = some (mm.drop 8) →
                (∀ pr_q, deliveredQuotedProtocol6 (mm.drop 8) = some pr_q →
                  Icmp6AllowedAction (protocolConfig6 (hostOf c e4 e6 g4 g6)) ipChoices.recognizes6 false
                    (nodeAddresses (hostOf c e4 e6 g4 g6)) src6 dst6 mm x (.toUpperLayer pr_q x) false true) →
                v6.held cast unit = v6.quoted h at_ true unit →
                ∃ ou, v6.held cast unit = ok ou ∧
                  match ou with
                  | none =>
                      limit6 (wire unit.val) ≤ U32.max →
                      (¬ ∃ pr pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) pr pos ∧
                          pr ≠ 58 ∧ pr ≠ 50 ∧ pr ≠ 51 ∧ (hostOf c e4 e6 g4 g6).upper6 pr = true) ∧
                      (∀ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) 58 pos →
                          RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire unit.val) .none true ∨
                          ∃ mtu q0, icmp6Meaning (slice (wire unit.val) pos (limit6 (wire unit.val) - pos)) =
                            some (.packetTooBig mtu q0) ∧ mtu.toNat < ipv6MinMtu)
                  | some u =>
                    (∃ pr rec6, Recv6 (hostOf c e4 e6 g4 g6) (wire unit.val) (cast != .Unicast) (.transport pr rec6) ∧
                      (¬ ∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) 58 pos) ∧ ReadUp6 u (.upward (.transport pr rec6)) ∧
                      (∀ pr' dg', u = .Upward (.Transport pr' dg') →
                        wire dg'.packet.val = (wire unit.val).take (limit6 (wire unit.val)) ∧
                        dg'.link = cast ∧ limit6 (wire unit.val) ≤ U32.max)) ∨
                    (∃ pos out pr x, Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) 58 pos ∧
                      RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire unit.val) out true ∧ ReadUp6 u (.upward out) ∧
                      (∀ (q : Whole.State) now st sent6 sent6Frag,
                        Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now st sent6 sent6Frag (room6 (hostOf c e4 e6 g4 g6) q) (wire unit.val) pos
                          (.toUpperLayer pr x) [] sent6Frag st true q.pmtu6Slots
                            (heldSource := fun src => q.six.held.any (fun a => src == a.1))) ∧
                      Icmp6Reads (wire unit.val) pos x) := by
              intro x hx hxq hact hheq
              obtain ⟨ou, hou_ok, hou_spec⟩ := v6_quoted_spec h at_ true unit h40 hcond.2.2 h40_at hle_end hend_le hend32 hlim hsrc_eq hdst_eq
              rw [← hheq] at hou_ok
              cases ou with
              | none =>
                have hrec_n : RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire unit.val) .none true := by
                  rintro ⟨pos', q_, pr', up', hp', _, hup6', heq', hq40', hqv6', hcu', eligible⟩
                  have position := hacc58_uniq pos' hp'
                  subst pos'
                  rw [icmp6Message_eq_of_meaning mm x hx, hxq, Option.some.injEq] at heq'
                  subst q_
                  rcases hou_spec with ⟨_, undelivered⟩ | ⟨pr0, up0, hrefused⟩
                  · rw [deliveredQuotedProtocol6_of_upper hq40' hqv6' hcu', v6_if_t eligible] at undelivered
                    cases undelivered
                  · have hcu0 := hrefused.chain_upper; have excluded := hrefused.excluded
                    rw [hcu0, Option.some.injEq, Prod.mk.injEq] at hcu'
                    obtain ⟨rfl, rfl⟩ := hcu'
                    rcases excluded with unsupported | short
                    · rcases unsupported with rfl | rfl | rfl <;> simp [hostOf, RfcFormIpReading.ipHostOf] at hup6'
                    · rw [short] at eligible
                      cases eligible
                exact ⟨none, hou_ok, fun _ => ⟨hnot_other58, fun _ _ => Or.inl hrec_n⟩⟩
              | some u =>
                obtain ⟨pr_q, up_q, hqup⟩ := hou_spec
                have hq40 := hqup.len_ge_40; have hqv6 := hqup.version_6; have hcu0 := hqup.chain_upper
                have hinv_s := hqup.invoking; have hne58_q := hqup.not_icmp; have hne50_q := hqup.not_esp
                have hne51_q := hqup.not_ah; have eligible := hqup.eligible; have hread := hqup.read
                have selected : deliveredQuotedProtocol6 (mm.drop 8) = some pr_q := by
                  rw [deliveredQuotedProtocol6_of_upper hq40 hqv6 hcu0, v6_if_t eligible]
                have hup6 : (hostOf c e4 e6 g4 g6).upper6 pr_q = true := by
                  simp [hostOf, RfcFormIpReading.ipHostOf, hne58_q, hne50_q, hne51_q]
                have hkind_lt : byteAt mm 0 < 128 := by
                  unfold icmp6Meaning at hx
                  by_cases htr : mm.length < (if icmp6IsKnown (icmpType mm) then 8 else 4)
                  · rw [v6_if_t htr] at hx; cases hx
                  rw [v6_if_f htr] at hx
                  by_cases ht1 : icmpType mm = 1; · unfold icmpType at ht1; omega
                  by_cases ht2 : icmpType mm = 2; · unfold icmpType at ht2; omega
                  by_cases ht3 : icmpType mm = 3; · unfold icmpType at ht3; omega
                  by_cases ht4 : icmpType mm = 4; · unfold icmpType at ht4; omega
                  by_cases ht128 : icmpType mm = 128
                  · rw [v6_if_f ht1, v6_if_f ht2, v6_if_f ht3, v6_if_f ht4, v6_if_t ht128] at hx
                    simp only [Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
                  by_cases ht129 : icmpType mm = 129
                  · rw [v6_if_f ht1, v6_if_f ht2, v6_if_f ht3, v6_if_f ht4, v6_if_f ht128, v6_if_t ht129] at hx
                    simp only [Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
                  rw [v6_if_f ht1, v6_if_f ht2, v6_if_f ht3, v6_if_f ht4, v6_if_f ht128, v6_if_f ht129] at hx
                  by_cases hlt : icmpType mm < 128
                  · exact hlt
                  · rw [v6_if_f hlt, Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
                have hnd_f : icmp6NdNoFragmentType (byteAt mm 0) = false := by
                  unfold icmp6NdNoFragmentType
                  simp [show ¬ (133 ≤ byteAt mm 0) by omega, show byteAt mm 0 ≠ 148 by omega]
                have hvalid_icmp : ∀ spec, ValidIcmp (control6 (wire unit.val) at_.val spec true) := by
                  intro spec
                  have hm8 : 8 ≤ mm.length := by have hq40' : 40 ≤ (mm.drop 8).length := hq40; rw [List.length_drop] at hq40'; omega
                  refine ⟨?_, hm8, ?_⟩
                  · have hck_eq : (control6 (wire unit.val) at_.val spec true).checksumBytes =
                        pseudoHeader6 src6 dst6 mm.length nhIcmpv6 ++ mm := by
                      unfold Control.checksumBytes control6 pseudoHeader6
                      have hs_nat : natBytes 16 src6.toNat = source6 (wire unit.val) := by
                        rw [← hsrc_bv, UScalar.bv_toNat, show h.source.val = v6Src (wire unit.val) from hsrc_eq, source6_eq (wire unit.val) hcond.1]
                      have hd_nat : natBytes 16 dst6.toNat = destination6 (wire unit.val) := by
                        rw [← hdst_bv, UScalar.bv_toNat, show h.destination.val = v6Dst (wire unit.val) from hdst_eq, destination6_eq (wire unit.val) hcond.1]
                      rw [hs_nat, hd_nat]; simp only [mm, nhIcmpv6, List.append_assoc]; rfl
                    unfold ValidChecksum; rw [hck_eq]; exact hck
                  · simp only [control6, ↓reduceIte]; exact ⟨fun _ => hnd_f, Or.inl hkind_lt⟩
                have hrec : RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire unit.val)
                    (.error pr_q (error6 (wire unit.val) at_.val (some (destination6 (wire unit.val))) (mm.drop 8) pr_q up_q true)) true :=
                  ⟨at_.val, hacc58, hvalid_icmp, hup6, mm.drop 8, up_q, by rw [icmp6Message_eq_of_meaning mm x hx]; exact hxq,
                    hq40, hqv6, hcu0, eligible, some (destination6 (wire unit.val)), rfl, rfl⟩
                refine ⟨some u, hou_ok, Or.inr ⟨at_.val, _, pr_q, x, hacc58, hrec, hread,
                  fun q now st sent6 sent6Frag => ?_, hx, hno_err⟩⟩
                refine ⟨fun _ => ⟨x, false, hx, (fun h => by cases h), ?_, ?_⟩,
                  fun ⟨e, he⟩ => absurd he (hno_err e)⟩
                · have allowed := hact pr_q selected
                  cases x with
                  | packetTooBig mtu quote =>
                    have same : quote = mm.drop 8 := Option.some.inj hxq
                    simp [same, selected, hne58_q]
                    rw [same] at allowed
                    exact allowed
                  | _ => exact allowed
                cases x <;> exact ⟨rfl, rfl, by simp [ipChoices, RfcFormIpReading.ipHostChoices]⟩
            have hnd_lt128 : ∀ k, k < 128 → icmp6NdNoFragmentType k = false := by
              intro k hk; unfold icmp6NdNoFragmentType
              simp [show ¬ (133 ≤ k) by omega, show k ≠ 148 by omega]
            cases msg with
            | V6DestinationUnreachable code =>
              dsimp only at hmean_i hdisp
              exact hq_helper _ hmean_i rfl (fun pr_q hs => by
                have ht1 : icmpType mm < 128 := by
                  unfold icmp6Meaning at hmean_i; by_cases htr : mm.length < (if icmp6IsKnown (icmpType mm) then 8 else 4)
                  · rw [v6_if_t htr] at hmean_i; cases hmean_i
                  rw [v6_if_f htr] at hmean_i; by_cases h1 : icmpType mm = 1; · omega
                  rw [v6_if_f h1] at hmean_i; split_ifs at hmean_i <;> simp at hmean_i
                unfold Icmp6AllowedAction Icmp6MessageAction
                simp only [hnd_lt128 _ ht1, Bool.false_eq_true, and_false, ↓reduceIte]
                exact ⟨hmean_i, by rw [show slice (wire unit.val) at_.val (limit6 (wire unit.val) - at_.val) = mm from rfl, hs]⟩)
                hdisp
            | V6TimeExceeded code =>
              dsimp only at hmean_i hdisp
              exact hq_helper _ hmean_i rfl (fun pr_q hs => by
                have ht3 : icmpType mm < 128 := by
                  unfold icmp6Meaning at hmean_i; by_cases htr : mm.length < (if icmp6IsKnown (icmpType mm) then 8 else 4)
                  · rw [v6_if_t htr] at hmean_i; cases hmean_i
                  rw [v6_if_f htr] at hmean_i; by_cases h3 : icmpType mm = 3; · omega
                  split_ifs at hmean_i <;> simp at hmean_i
                unfold Icmp6AllowedAction Icmp6MessageAction
                simp only [hnd_lt128 _ ht3, Bool.false_eq_true, and_false, ↓reduceIte]
                exact ⟨hmean_i, by rw [show slice (wire unit.val) at_.val (limit6 (wire unit.val) - at_.val) = mm from rfl, hs]⟩)
                hdisp
            | V6ParameterProblem code ptr =>
              dsimp only at hmean_i hdisp
              exact hq_helper _ hmean_i rfl (fun pr_q hs => by
                have ht4 : icmpType mm < 128 := by
                  unfold icmp6Meaning at hmean_i; by_cases htr : mm.length < (if icmp6IsKnown (icmpType mm) then 8 else 4)
                  · rw [v6_if_t htr] at hmean_i; cases hmean_i
                  rw [v6_if_f htr] at hmean_i; by_cases h4 : icmpType mm = 4; · omega
                  split_ifs at hmean_i <;> simp at hmean_i
                unfold Icmp6AllowedAction Icmp6MessageAction
                simp only [hnd_lt128 _ ht4, Bool.false_eq_true, and_false, ↓reduceIte]
                exact ⟨hmean_i, by rw [show slice (wire unit.val) at_.val (limit6 (wire unit.val) - at_.val) = mm from rfl, hs]⟩)
                hdisp
            | V6PacketTooBig mtu =>
              dsimp only at hmean_i hdisp
              have hmtu_u : (UScalar.cast .Usize mtu : Usize).val = mtu.val := U32.cast_Usize_val_eq mtu
              have h1280_v : v6.MTU_MIN.val = 1280 := by unfold v6.MTU_MIN; rfl
              by_cases hlt1280 : UScalar.cast .Usize mtu < v6.MTU_MIN
              · have hlt_v : mtu.val < 1280 := by
                  have h1 : (UScalar.cast .Usize mtu : Usize).val < v6.MTU_MIN.val := by scalar_tac
                  omega
                have hlt_bv : (BitVec.ofNat 32 mtu.val).toNat < ipv6MinMtu := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]; exact hlt_v
                exact ⟨none, by rw [hdisp]; exact v6_step_bind (show lift (UScalar.cast .Usize mtu) = ok _ from rfl) (by rw [v6_if_t hlt1280]),
                  fun _ => ⟨hnot_other58, fun pos' hp' => Or.inr ⟨_, _, by have hpeq := hacc58_uniq pos' hp'; subst hpeq; exact hmean_i, hlt_bv⟩⟩⟩
              · have hge_v : 1280 ≤ mtu.val := by
                  have h1 : v6.MTU_MIN.val ≤ (UScalar.cast .Usize mtu : Usize).val := by scalar_tac
                  omega
                have hge_bv : 1280 ≤ (BitVec.ofNat 32 mtu.val).toNat := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]; exact hge_v
                exact hq_helper _ hmean_i rfl (fun pr_q hs => by
                  have ht2 : icmpType mm < 128 := by
                    unfold icmp6Meaning at hmean_i; by_cases htr : mm.length < (if icmp6IsKnown (icmpType mm) then 8 else 4)
                    · rw [v6_if_t htr] at hmean_i; cases hmean_i
                    rw [v6_if_f htr] at hmean_i; by_cases h2 : icmpType mm = 2; · omega
                    split_ifs at hmean_i <;> simp at hmean_i
                  have hnot_lt : ¬ ((BitVec.ofNat 32 mtu.val).toNat < ipv6MinMtu ∨ false = true) := by
                    unfold ipv6MinMtu; simp; omega
                  unfold Icmp6AllowedAction Icmp6MessageAction; dsimp only
                  rw [v6_if_f hnot_lt]
                  simp only [hnd_lt128 _ ht2, Bool.false_eq_true, and_false, ↓reduceIte]
                  exact ⟨hmean_i, by rw [show slice (wire unit.val) at_.val (limit6 (wire unit.val) - at_.val) = mm from rfl, hs]⟩)
                  (by rw [hdisp]; exact v6_step_bind (show lift (UScalar.cast .Usize mtu) = ok _ from rfl) (by rw [v6_if_f hlt1280]))
            | V6Unknown k code =>
              dsimp only at hmean_i hdisp
              by_cases hk : k < 128#u8
              · have hkv : k.val < 128 := by scalar_tac
                rw [v6_if_t hkv] at hmean_i
                have hdrop8 : (mm.drop 4).drop 4 = mm.drop 8 := by rw [List.drop_drop]
                exact hq_helper _ hmean_i (by simp only [errorQuote6, Option.some.injEq]; exact hdrop8) (fun pr_q hs => by
                  have ht_lt : icmpType mm < 128 := by
                    unfold icmp6Meaning at hmean_i; by_cases htr : mm.length < (if icmp6IsKnown (icmpType mm) then 8 else 4)
                    · rw [v6_if_t htr] at hmean_i; cases hmean_i
                    rw [v6_if_f htr] at hmean_i
                    by_cases hlt : icmpType mm < 128; · exact hlt
                    split_ifs at hmean_i <;> simp at hmean_i
                  unfold Icmp6AllowedAction Icmp6MessageAction
                  simp only [hnd_lt128 _ ht_lt, Bool.false_eq_true, and_false, ↓reduceIte]
                  refine ⟨hmean_i, ?_⟩
                  simp only [ipChoices, RfcFormIpReading.ipHostChoices, Bool.false_eq_true, ↓reduceIte]
                  rw [show (slice (wire unit.val) at_.val (limit6 (wire unit.val) - at_.val)).drop 4 = mm.drop 4 from rfl, hdrop8, hs])
                  (by rw [hdisp, v6_if_t hk])
              · have hkv : ¬ k.val < 128 := by scalar_tac
                rw [v6_if_f hkv] at hmean_i
                have hrec_n : RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire unit.val) .none true := by
                  rintro ⟨pos', _, _, _, hp', _, _, heq', _⟩
                  have := hacc58_uniq pos' hp'; subst this
                  rw [icmp6Message_eq_of_meaning mm _ hmean_i] at heq'; simp [errorQuote6] at heq'
                exact ⟨none, by rw [hdisp, v6_if_f hk], fun _ => ⟨hnot_other58, fun _ _ => Or.inl hrec_n⟩⟩
            | V6EchoRequest _ _ | V6EchoReply _ =>
              dsimp only at hmean_i hdisp
              have hrec_n : RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire unit.val) .none true := by
                rintro ⟨pos', _, _, _, hp', _, _, heq', _⟩
                have := hacc58_uniq pos' hp'; subst this
                rw [icmp6Message_eq_of_meaning mm _ hmean_i] at heq'; simp [errorQuote6] at heq'
              exact ⟨none, hdisp, fun _ => ⟨hnot_other58, fun _ _ => Or.inl hrec_n⟩⟩
            | _ =>
              dsimp only at hmean_i
              exfalso
              exact icmp6Meaning_ne_none_of_no_error src6 dst6 mm hno_err hmean_i
        · have hne58 : pr.val ≠ 58 := fun e => h58 (UScalar.eq_of_val_eq (by rw [hv6icmp]; exact e))
          obtain ⟨u, rec6, htr⟩ :=
            v6_transport_spec c e4 e6 g4 g6 hok h pr at_ cast unit h40 hcond.2.2 h40_at hle_end hend_le hend32
              hlim hsrc_eq hdst_eq hno_mj hcw_ok haddr hacc hne58
          have hnot58 : ¬ ∃ pos', Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) 58 pos' := by
            rintro ⟨pos', hacc'⟩; have := hacc'.2.2; rw [hwf_eq] at this; injection this with hp _; exact hne58 hp
          refine ⟨some u, ?_, Or.inl ⟨pr.val, rec6, htr.recv, hnot58, htr.read_up, fun pr' dg' heq => ?_⟩⟩
          · unfold v6.held
            rw [hdec_ok, bind_ok]; dsimp only; rw [htl]
            refine v6_step_bind (show lift (UScalar.cast .Usize core.num.U32.MAX) = ok _ from rfl) ?_
            rw [v6_if_f hgt32, v6_if_t (by simp [h58] : (pr != v6.ICMP6) = true)]
            exact v6_step_bind htr.transport_ok rfl
          · have delivered := htr.delivered pr' dg' heq
            have hpw := delivered.packet_eq
            have hlk := delivered.link_eq
            exact ⟨hpw, hlk, by rw [← hlim]; exact hend32⟩

/-! ## Bridging `ipv6.rejoin` to `rebuildEcn6` -/

theorem overwrite_singleton_eq_set (l : Bytes) (pos : Nat) (b : UInt8) (h : pos < l.length) :
    overwrite l pos [b] = l.set pos b := by
  unfold overwrite
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro i hi1 hi2
    have hi : i < l.length := by simp at hi2; exact hi2
    rw [List.getElem_set]
    by_cases hlt : i < pos
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega), List.getElem_take]
      simp [show pos ≠ i by omega]
    · by_cases heq : i = pos
      · subst heq
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
        simp [Nat.min_eq_left (le_of_lt h)]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
        simp [Nat.min_eq_left (le_of_lt h), show pos ≠ i by omega]
        congr 1; omega

theorem overwrite_nat2_eq_set45 (l : Bytes) (n : Nat) (h6 : 6 ≤ l.length) :
    overwrite l 4 (natBytes 2 n) = (l.set 4 (UInt8.ofNat (n / 256))).set 5 (UInt8.ofNat n) := by
  have hnb : natBytes 2 n = [UInt8.ofNat (n / 256), UInt8.ofNat n] := by
    unfold natBytes
    rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.map_cons, List.map_nil]
    congr 1
    · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp
    · congr 1; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp
  unfold overwrite; rw [hnb]
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro i hi1 hi2
    have hi : i < l.length := by simp at hi2; exact hi2
    rw [List.getElem_set, List.getElem_set]
    by_cases hlt4 : i < 4
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega), List.getElem_take]
      simp [show (5 : Nat) ≠ i by omega, show (4 : Nat) ≠ i by omega]
    · by_cases h4 : i = 4
      · subst h4
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
        simp [show min 4 l.length = 4 by omega]
      · by_cases h5 : i = 5
        · subst h5
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
          simp [show min 4 l.length = 4 by omega]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
          simp [show min 4 l.length = 4 by omega, show (5 : Nat) ≠ i by omega, show (4 : Nat) ≠ i by omega]
          congr 1; omega

end IpLayerV6
