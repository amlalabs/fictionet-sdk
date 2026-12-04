import IpLayer.Lemmas.V6.Icmp.V6Icmp
import IpLayer.Lemmas.V6.Icmp.V6Transport
import IpLayer.Lemmas.V6.Reasm.ReasmNotAccOfDecodeErr
import IpLayer.Lemmas.V6.Send.V6ReportInnerSpec3

/-! # IPv6 reassembly (`v6.held`, `v6.timed_out`, `v6.reassembled`)

This file: `v6_held_spec`, `v6_timed_out_static_spec`, `v6_timed_out_stored_spec`, `overwrite_singleton_eq_set`, `overwrite_nat2_eq_set45`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV6
open scoped Classical

theorem v6_held_spec (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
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
            dg'.link = cast ∧ limit6 (wire unit.val) ≤ U32.max) ∧
          V6ReleasedKeeps unit) ∨
        (∃ pos out pr x,
          Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) 58 pos ∧
          RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire unit.val) out true ∧
          ReadUp6 u (.upward out) ∧
          (∀ (q : Whole.State) now st st' sent6 sent6Frag,
            (match x with
             | .packetTooBig mtu' q0 => TooBigReceived6 (q.cfg6 (hostOf c e4 e6 g4 g6)) st now (Whole.key6 q0)
                 mtu'.toNat (decide ((source6 q0, destination6 q0) ∈ sent6)) st'
             | _ => st' = st) →
            Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now st sent6 sent6Frag (wire unit.val) pos
              (.toUpperLayer pr x) [] sent6Frag st' true) ∧
          V6Released c e4 e6 g4 g6 unit x ∧ Icmp6Reads (wire unit.val) pos x) := by
  obtain ⟨dec, hdec_ok, hdec_spec⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode unit)
  cases dec with
  | Err refusal =>
    have hnot_acc := reasm_not_acc_of_decode_err c e4 e6 g4 g6 (wire unit.val) refusal (by cases refusal <;> exact hdec_spec)
    refine ⟨none, by unfold v6.held; rw [hdec_ok, bind_ok], fun _ => ⟨?_, ?_⟩⟩
    · rintro ⟨pr, pos, ha, _, h50, h51, _⟩; rcases hnot_acc pr pos ha with rfl | rfl <;> contradiction
    · intro pos ha; exfalso; rcases hnot_acc 58 pos ha with h | h <;> omega
  | Ok h =>
    obtain ⟨m, hmean, hmtail, hend_eq, hsrc_eq, hdst_eq⟩ := hdec_spec
    have hcond : (wire unit.val).length ≥ 40 ∧ (wire unit.val).length ≥ 40 + v6PacketPayloadLength (wire unit.val) ∧
        v6Version (wire unit.val) = 6 := by
      unfold ipv6Meaning at hmean
      by_contra hc
      have hneg : ¬ ((List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val).length ≥ 40 ∧
          (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val).length ≥
            40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val) ∧
          v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val) = 6) := hc
      rw [v6_if_f hneg] at hmean; cases hmean
    have hfit : limit6 (wire unit.val) ≤ (wire unit.val).length := hcond.2.1
    have hno_mj : ¬ (v6PayloadLength (wire unit.val) = 0 ∧ v6NextHeader (wire unit.val) = nhHopByHop ∧
        v6ValidJumboField (wire unit.val) = none) := by
      intro hmj
      have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val).length ≥ 40 ∧
          (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val).length ≥
            40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val) ∧
          v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val) = 6 := hcond
      have hmj' : v6PayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val) = 0 ∧
          v6NextHeader (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val) = nhHopByHop ∧
          v6ValidJumboField (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val) = none := hmj
      unfold ipv6Meaning ipv6Walk at hmean; rw [v6_if_t hcond', v6_if_t hmj'] at hmean
      by_cases h48 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val).length ≥
          48 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val) 41
      · rw [v6_if_t h48] at hmean; dsimp only at hmean
        cases hws : (walkOptions { recognizesOption := fun _ => false, recognizesUpper := fun _ => true, upperHeaderLen := fun _ => 0 }
            true 40 0 42 (slice (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val) 42
            (6 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val) 41))).stop <;>
          (rw [hws] at hmean; cases hmean)
      · rw [v6_if_f h48] at hmean; cases hmean
    have hcw_eq : (ipv6Walk Ipv6Walk.C (wire unit.val)).result = .ok m.tail := by
      unfold ipv6Meaning at hmean
      have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val).length ≥ 40 ∧
          (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val).length ≥
            40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val) ∧
          v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val) = 6 := hcond
      rw [v6_if_t hcond'] at hmean
      cases hw : (ipv6Walk Ipv6Walk.C (wire unit.val)).result with
      | error _ =>
        change (match (ipv6Walk Ipv6Walk.C (wire unit.val)).result with | Except.ok _ => _ | Except.error _ => none) = some m at hmean
        rw [hw] at hmean; cases hmean
      | ok t =>
        change (match (ipv6Walk Ipv6Walk.C (wire unit.val)).result with | Except.ok _ => _ | Except.error _ => none) = some m at hmean
        rw [hw] at hmean; simp only [Option.some.injEq] at hmean; rw [← hmean]
    have hto_wf := walkChain_to_walkFrom c e4 e6 g4 g6 (wire unit.val) hcond.1 hfit hno_mj
    cases htl : h.tail with
    | Ipsec pr_i at_i =>
      have hcw_i : (ipv6Walk Ipv6Walk.C (wire unit.val)).result = .ok (.ipsec pr_i.val at_i.val) := by
        rw [hcw_eq, hmtail, htl]
      obtain ⟨h5051, hwk⟩ := hto_wf.2.1 pr_i.val at_i.val hcw_i
      refine ⟨none, by unfold v6.held; rw [hdec_ok, bind_ok]; dsimp only; rw [htl], fun _ => ⟨?_, ?_⟩⟩
      · rintro ⟨pr, pos, ha, _, h50, h51, _⟩
        have hw := ha.2.2; rw [hwk] at hw; injection hw with hp _; rcases h5051 with h5051 | h5051 <;> omega
      · intro pos ha; exfalso; have hw := ha.2.2; rw [hwk] at hw; injection hw with hp _; rcases h5051 with h5051 | h5051 <;> omega
    | NoNext at_n =>
      have hcw_n : (ipv6Walk Ipv6Walk.C (wire unit.val)).result = .ok (.noNext at_n.val) := by
        rw [hcw_eq, hmtail, htl]
      have hwk := hto_wf.2.2.1 at_n.val hcw_n
      refine ⟨none, by unfold v6.held; rw [hdec_ok, bind_ok]; dsimp only; rw [htl], fun _ => ⟨?_, ?_⟩⟩
      · rintro ⟨_, _, ha, _⟩; have hw := ha.2.2; rw [hwk] at hw; cases hw
      · intro _ ha; exfalso; have hw := ha.2.2; rw [hwk] at hw; cases hw
    | Fragment at_f =>
      have hcw_f : (ipv6Walk Ipv6Walk.C (wire unit.val)).result = .ok (.fragmentData (at_f.val + 8)) := by
        rw [hcw_eq, hmtail, htl]
      obtain ⟨_, _, hwk⟩ := hto_wf.2.2.2.1 (at_f.val + 8) hcw_f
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
          rw [hcw_eq, hmtail, htl]
        have hwf_eq := hto_wf.1 pr.val at_.val hcw_ok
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
                obtain ⟨_, h128 | h129, _⟩ := herr_i
                · unfold icmp6Message errorQuote6 at heq'; rw [h128] at heq'; cases heq'
                · unfold icmp6Message errorQuote6 at heq'; rw [h129] at heq'; cases heq'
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
                ((∃ pr_q, invokingProtocol (mm.drop 8) = some pr_q) → V6Released c e4 e6 g4 g6 unit x) →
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
                        dg'.link = cast ∧ limit6 (wire unit.val) ≤ U32.max) ∧
          V6ReleasedKeeps unit) ∨
                    (∃ pos out pr x, Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) 58 pos ∧
                      RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire unit.val) out true ∧ ReadUp6 u (.upward out) ∧
                      (∀ (q : Whole.State) now st st' sent6 sent6Frag,
                        (match x with
                         | .packetTooBig mtu' q0 => TooBigReceived6 (q.cfg6 (hostOf c e4 e6 g4 g6)) st now (Whole.key6 q0)
                             mtu'.toNat (decide ((source6 q0, destination6 q0) ∈ sent6)) st'
                         | _ => st' = st) →
                        Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now st sent6 sent6Frag (wire unit.val) pos
                          (.toUpperLayer pr x) [] sent6Frag st' true) ∧
                      V6Released c e4 e6 g4 g6 unit x ∧ Icmp6Reads (wire unit.val) pos x) := by
              intro x hx hxq hact hrel hheq
              obtain ⟨ou, hou_ok, hou_spec⟩ := v6_quoted_spec h at_ true unit h40 hcond.2.2 h40_at hle_end hend_le hend32 hsrc_eq hdst_eq hlim
              rw [← hheq] at hou_ok
              cases ou with
              | none =>
                have hrec_n : RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire unit.val) .none true := by
                  rintro ⟨pos', q_, pr', up', hp', _, hup6', heq', hq40', hqv6', hcu', eligible⟩
                  have position := hacc58_uniq pos' hp'
                  subst pos'
                  rw [icmp6Message_eq_of_meaning mm x hx, hxq, Option.some.injEq] at heq'
                  subst q_
                  rcases hou_spec with ⟨_, undelivered⟩ | ⟨pr0, up0, _, _, hcu0, _, excluded⟩
                  · rw [deliveredQuotedProtocol6_of_upper hq40' hqv6' hcu', v6_if_t eligible] at undelivered
                    cases undelivered
                  · rw [hcu0, Option.some.injEq, Prod.mk.injEq] at hcu'
                    obtain ⟨rfl, rfl⟩ := hcu'
                    rcases excluded with unsupported | short
                    · rcases unsupported with rfl | rfl | rfl <;> simp [hostOf, RfcFormIpReading.ipHostOf] at hup6'
                    · rw [short] at eligible
                      cases eligible
                exact ⟨none, hou_ok, fun _ => ⟨hnot_other58, fun _ _ => Or.inl hrec_n⟩⟩
              | some u =>
                obtain ⟨pr_q, up_q, hq40, hqv6, hcu0, hinv_s, hne58_q, hne50_q, hne51_q, eligible, hread⟩ := hou_spec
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
                  fun q now st st' sent6 sent6Frag hst => ?_, hrel ⟨pr_q, hinv_s⟩, hx, hno_err⟩⟩
                refine ⟨fun _ => ⟨x, false, hx, (fun h => by cases h), hact pr_q selected, ?_⟩,
                  fun ⟨e, he⟩ => absurd he (hno_err e)⟩
                cases x with
                | packetTooBig _ _ => exact ⟨rfl, rfl, hst⟩
                | _ => exact ⟨rfl, rfl, hst⟩
            have hnd_lt128 : ∀ k, k < 128 → icmp6NdNoFragmentType k = false := by
              intro k hk; unfold icmp6NdNoFragmentType
              simp [show ¬ (133 ≤ k) by omega, show k ≠ 148 by omega]
            have hrel_keep : ∀ x : Icmp6Message, icmp6Meaning mm = some x → (∀ mtu' q0, x ≠ .packetTooBig mtu' q0) →
                V6ReleasedKeeps unit → V6Released c e4 e6 g4 g6 unit x := by
              intro x _ hx hkeep M A4 A6 R4 R6 Sl Re Ms Mb mem s q hinv
              refine ⟨s.host.pmtu6, by rw [hkeep], hinv.pmtu.2, ?_⟩
              cases x with
              | packetTooBig mtu' q0 => exact absurd rfl (hx mtu' q0)
              | _ => rfl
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
                (fun _ => hrel_keep _ hmean_i (by intro _ _ hc; cases hc)
                  (fun mem host => v6_released_icmp_dispatch mem host h at_ unit _ hdec_ok htl hgt32 hom_ok)) hdisp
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
                (fun _ => hrel_keep _ hmean_i (by intro _ _ hc; cases hc)
                  (fun mem host => v6_released_icmp_dispatch mem host h at_ unit _ hdec_ok htl hgt32 hom_ok)) hdisp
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
                (fun _ => hrel_keep _ hmean_i (by intro _ _ hc; cases hc)
                  (fun mem host => v6_released_icmp_dispatch mem host h at_ unit _ hdec_ok htl hgt32 hom_ok)) hdisp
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
                  (fun ⟨pr_q, hpr_q⟩ => fun mem s q hinv => by
                    have hpl : unit.val.length = unit.length := rfl
                    have hm_len : mm.length = h.end.val - at_.val := by
                      simp only [mm, slice, List.length_take, List.length_drop, wire_length, hpl, ← hlim]; omega
                    have hq0 : at_.val + 8 ≤ h.end.val → wire (unit.val.slice (at_.val + 8) h.end.val) = mm.drop 8 := by
                      intro _
                      simp only [mm, slice, List.slice, ← hlim]
                      unfold wire
                      rw [List.map_take, List.map_drop, List.drop_take, List.drop_drop]
                      congr 1
                    have hq0len : (mm.drop 8).length = h.end.val - at_.val - 8 := by rw [List.length_drop, hm_len]
                    obtain ⟨t, htb, hok, _, hrec⟩ := too_big_spec mem c e4 e6 g4 g6 s q hinv s.host.now mtu unit
                      at_ h.end hle_end hend_le (mm.drop 8) hq0 hq0len
                    refine ⟨t, (v6_released_icmp_dispatch mem s.host h at_ unit _ hdec_ok htl hgt32 hom_ok).trans htb, hok, fun sent => ?_⟩
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]
                    exact hrec hge_v pr_q hpr_q sent)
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
                  (fun _ => hrel_keep _ hmean_i (by intro _ _ hc; cases hc)
                  (fun mem host => v6_released_icmp_dispatch mem host h at_ unit _ hdec_ok htl hgt32 hom_ok)) (by rw [hdisp, v6_if_t hk])
              · have hkv : ¬ k.val < 128 := by scalar_tac
                rw [v6_if_f hkv] at hmean_i
                have hrec_n : RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire unit.val) .none true := by
                  rintro ⟨pos', _, _, _, hp', _, _, heq', _⟩
                  have := hacc58_uniq pos' hp'; subst this
                  rw [icmp6Message_eq_of_meaning mm _ hmean_i] at heq'; simp [errorQuote6] at heq'
                exact ⟨none, by rw [hdisp, v6_if_f hk], fun _ => ⟨hnot_other58, fun _ _ => Or.inl hrec_n⟩⟩
            | V6EchoRequest _ | V6EchoReply _ =>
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
          obtain ⟨u, rec6, htr_ok, hrecv6, hread, htr_info⟩ :=
            v6_transport_spec c e4 e6 g4 g6 hok h pr at_ cast unit h40 hcond.2.2 h40_at hle_end hend_le hend32
              hlim hsrc_eq hdst_eq hno_mj hcw_ok haddr hacc hne58
          have hnot58 : ¬ ∃ pos', Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) 58 pos' := by
            rintro ⟨pos', hacc'⟩; have := hacc'.2.2; rw [hwf_eq] at this; injection this with hp _; exact hne58 hp
          refine ⟨some u, ?_, Or.inl ⟨pr.val, rec6, hrecv6, hnot58, hread, fun pr' dg' heq => ?_,
            fun mem host => v6_released_transport mem host h pr at_ unit hdec_ok htl h58⟩⟩
          · unfold v6.held
            rw [hdec_ok, bind_ok]; dsimp only; rw [htl]
            refine v6_step_bind (show lift (UScalar.cast .Usize core.num.U32.MAX) = ok _ from rfl) ?_
            rw [v6_if_f hgt32, v6_if_t (by simp [h58] : (pr != v6.ICMP6) = true)]
            exact v6_step_bind htr_ok rfl
          · obtain ⟨hpw, hlk, _, _, _, _⟩ := htr_info pr' dg' heq
            exact ⟨hpw, hlk, by rw [← hlim]; exact hend32⟩

/-! ## `v6.timed_out` (100% unconditional IPv6 reassembly timeout) -/

/-- Timeout uses the admitted fragment's stored validity even when its
address is no longer assigned. The current host still governs reply source,
route, rate limit and output; the original slot and deadline are unchanged. -/
theorem v6_timed_out_static_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (atIdx : Usize) (now : U64)
    (hnow_eq : now.val = s.host.now.val)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering)
    (hhead_pos : 0 < (ss.val[atIdx.val]'hvl).head.val)
    (hv6_sl : (ss.val[atIdx.val]'hvl).key.version = .V6)
    (k : FictionetSpec.Ip.Host.Key) (r : FictionetSpec.Ip.Host.Reassembly)
    (hmem : (k, r) ∈ q.reasm)
    (hmatch : SlotMatches (hostOf c e4 e6 g4 g6) s.reasm.data_max.val bs atIdx.val
      (ss.val[atIdx.val]'hvl) k r)
    (hexp : r.first + timeout (hostOf c e4 e6 g4 g6) k ≤ now.val)
    (hunf : ¬ ∃ n z, Finished r n z)
    (stored : ∀ z, r.zero = some z → V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)) z) :
    ∃ h' owe, v6.timed_out mem s.host s.reasm atIdx now = ok h' ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.expireReasm6 now.val k owe)
        { q.owe q.paths owe with
          reasm := q.reasm.filter (fun p => decide (p.1 ≠ k)),
          errors6 := q.errors6 ++ (owe.map (fun _ => now.val)).toList } ∧
      IpInv mem c e4 e6 g4 g6 { s with host := h' }
        { q.owe q.paths owe with errors6 := q.errors6 ++ (owe.map (fun _ => now.val)).toList } ∧
      HostSameCore s.host h' ∧
      h'.icmp.len.val ≤ s.host.icmp.len.val + 1 ∧
      (∀ f, owe = some f → f.bytes.length ≤ 1280) := by
  let sl := ss.val[atIdx.val]'hvl
  obtain ⟨hvl', hslot⟩ := reasm_slot_spec mem s.reasm atIdx hinv.reasm.wf hat ss hss
  have hsl_eq : ss.val[atIdx.val]'hvl' = sl := rfl; rw [hsl_eq] at hslot
  have hk_v6 : ∃ sv dv iv, k = .v6 sv dv iv := by
    have hk := hmatch.keyEq; unfold keyOf at hk; rw [hv6_sl] at hk; exact ⟨_, _, _, hk⟩
  have hr_nab : r.abandoned = false := by
    rcases hmatch.phaseMatch with ⟨_, hab⟩ | ⟨hab, _⟩
    · exact hab
    · rw [hgath] at hab; cases hab
  obtain ⟨_, _, _, _, _, _, _, hhd0_iff, hzero_m⟩ := hmatch.gathering hgath
  obtain ⟨z, hz⟩ : ∃ z, r.zero = some z := by
    cases hz0 : r.zero with
    | none => exact absurd (hhd0_iff.mpr hz0) (by omega)
    | some z => exact ⟨z, rfl⟩
  have hzok := stored z hz
  obtain ⟨_, hhd128, hlg_eq, hv6_m⟩ := hzero_m z hz
  rw [hv6_sl] at hv6_m
  obtain ⟨hzero_le_dm, hnext_eq, hfield_eq, hzh_eq, hinv_eq, _, _⟩ := hv6_m
  have hnf_sl : ∀ ss0, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss0 →
      ∀ (h : atIdx.val < ss0.val.length), (ss0.val[atIdx.val]'h).phase ≠ .Free := by
    intro ss0 hss0 h0; rw [hss, Result.ok.injEq] at hss0; subst hss0
    change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc
  obtain ⟨hvl2, unit, hunit, _, hunit_app, hunit_len⟩ :=
    reasm_unit_spec mem s.reasm atIdx hinv.reasm.wf hat hnf_sl ss bs hss hbs
  have hsl2 : ss.val[atIdx.val]'hvl2 = sl := rfl; rw [hsl2] at hunit_app hunit_len
  -- Compute `sl.head + sl.zero ≤ unit.length`!
  -- Wait: `unit.length = sl.head + (if sl.total = UNKNOWN then sl.reach else sl.total)` and `sl.zero ≤ sl.reach` (or `sl.total`)!
  obtain ⟨ss0, bs0, hss0, hbs0, _, hblen0, hswfs0, _, _⟩ := hinv.reasm.wf.memSlices
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  rw [hbs, Result.ok.injEq] at hbs0; subst hbs0
  have hswf := hswfs0 atIdx.val hat
  have hhz_le_u : sl.head.val + sl.zero.val ≤ unit.length := by
    have h1 : sl.zero.val ≤ sl.reach.val := hswf.zeroBound (by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc)
    have h2 : sl.reach.val ≤ s.reasm.data_max.val := hswf.reachBound
    split_ifs at hunit_len with hu
    · omega
    · have h3 := hswf.totalBound (by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc)
      rcases h3 with hu' | ⟨hge, _⟩
      · exact absurd hu' hu
      · have hge' : sl.reach.val ≤ sl.total.val := hge; omega
  obtain ⟨inv, hinv_ok, hinv_v, hinv_l⟩ :=
    ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := sl.head } unit (by show sl.head.val ≤ unit.length; omega))
  dsimp only at hinv_v hinv_l
  have hun_le_max : unit.length ≤ Usize.max := by scalar_tac
  obtain ⟨hz_end, hhz_ok, hhz_v⟩ := ok_of_spec (Usize.add_spec (x := sl.head) (y := sl.zero) (by omega))
  obtain ⟨tail, htail_ok, htail_v, htail_l⟩ :=
    ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := sl.head, «end» := hz_end } unit
      (by show sl.head.val ≤ hz_end.val; omega) (by show hz_end.val ≤ unit.length; omega))
  dsimp only at htail_v htail_l
  have hhd_len : (slotHeadBytes bs s.reasm.data_max.val atIdx.val sl.head.val).length = sl.head.val := by
    unfold slotHeadBytes; rw [List.slice_length]
    have hsb : (atIdx.val + 1) * slotBytesNat s.reasm.data_max.val ≤ bs.length :=
      Nat.le_trans (Nat.mul_le_mul_right _ hat) hblen0
    have hceil : ceilDiv8 s.reasm.data_max.val = s.reasm.data_max.val / 8 := by unfold ceilDiv8; have := hinv.reasm.wf.dataMaxAligned; omega
    have h128 : sl.head.val ≤ 128 := hhd128
    unfold slotBase slotBytesNat at hsb ⊢; rw [Nat.add_mul, Nat.one_mul, hceil] at hsb; rw [hceil]
    simp only [Slice.length] at hsb; omega
  have hinv_eq_hd : inv.val = slotHeadBytes bs s.reasm.data_max.val atIdx.val sl.head.val := by
    rw [hinv_v, hunit_app]; unfold List.slice; rw [List.drop_zero, Nat.sub_zero, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have htail_eq_dat : tail.val = slotDataBytes bs s.reasm.data_max.val atIdx.val sl.zero.val := by
    rw [htail_v, hunit_app, hhz_v]; unfold List.slice
    rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hhd_len]), List.nil_append, hhd_len, Nat.sub_self, List.drop_zero,
      show sl.head.val + sl.zero.val - sl.head.val = sl.zero.val by omega]
    unfold slotDataBytes List.slice
    rw [List.take_take]
    have hmin : min sl.zero.val (slotBase s.reasm.data_max.val atIdx.val + 128 +
        (if sl.total = reasm.UNKNOWN then sl.reach.val else sl.total.val) -
        (slotBase s.reasm.data_max.val atIdx.val + 128)) = sl.zero.val := by
      have h1 : sl.zero.val ≤ sl.reach.val := hswf.zeroBound (by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc)
      split_ifs with hu
      · omega
      · rcases hswf.totalBound (by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc) with hu' | ⟨hge, _⟩
        · exact absurd hu' hu
        · have hge' : sl.reach.val ≤ sl.total.val := hge; omega
    rw [hmin, show slotBase s.reasm.data_max.val atIdx.val + 128 + sl.zero.val - (slotBase s.reasm.data_max.val atIdx.val + 128) = sl.zero.val by omega]
  have hzh_len : z.header.length = sl.head.val := by
    have := congrArg List.length hzh_eq; rw [List.length_set, wire_length, hhd_len] at this; exact this.symm
  have hfrag_len : (wire sl.zero_quote.val).length = 8 := by rw [wire_length]; simp
  have hzq_sl : (Array.to_slice sl.zero_quote).val = sl.zero_quote.val :=
    (fun a : Std.Array U8 8#usize => by simp only [Array.to_slice, Slice.from_val]) sl.zero_quote
  have hzinv_cat : wire (inv.val ++ (Array.to_slice sl.zero_quote).val ++ tail.val) = z.invoking := by
    rw [wire_append, wire_append, hinv_eq_hd, hzq_sl, htail_eq_dat, hinv_eq]
  have hinv_40 : 40 ≤ inv.length := by rw [hinv_l, ← hzh_len]; exact hzok.head40
  have hinv_v6_src_dst : v6Version (wire inv.val) = 6 ∧ v6Src (wire inv.val) = v6Src z.invoking ∧
      v6Dst (wire inv.val) = v6Dst z.invoking := by
    have hpre : z.invoking.take inv.length = wire inv.val := by
      rw [← hzinv_cat, List.append_assoc, wire_append, List.take_append_of_le_length (by rw [wire_length]),
        List.take_of_length_le (by rw [wire_length])]
    obtain ⟨hv, hs, hd, _, _⟩ := v6_fixed_header_prefix z.invoking inv.length hinv_40
      (by rw [← hzinv_cat, wire_length, List.length_append, List.length_append]; show inv.val.length ≤ inv.val.length + _ + _; omega)
    rw [hpre] at hv hs hd
    exact ⟨hv.trans hzok.invV6, hs, hd⟩
  obtain ⟨hdst_nl, hdst_nsc0⟩ := hzok.invDestination
  have hmono_ms : s.host.limit.last.val ≤ now.val := by rw [hnow_eq]; exact hinv.limitNow.1
  have hmono : s.host.limit.last.val / 100 ≤ now.val / 100 := Nat.div_le_div_right hmono_ms
  have htail_drop : wire tail.val = z.invoking.drop (z.header.length + 8) := by
    rw [← hzinv_cat, List.append_assoc, wire_append, wire_append,
      List.drop_append, List.drop_eq_nil_of_le (by rw [wire_length, show inv.val.length = inv.length from rfl, hinv_l, hzh_len]; omega),
      List.nil_append, wire_length, show inv.val.length = inv.length from rfl, hinv_l, hzh_len,
      show sl.head.val + 8 - sl.head.val = 8 by omega,
      List.drop_append, List.drop_eq_nil_of_le (by rw [hzq_sl, hfrag_len]),
      List.nil_append, hzq_sl, hfrag_len, Nat.sub_self, List.drop_zero]
  obtain ⟨ou, hou_ok, hou_eq⟩ := ok_of_spec (Ipv6Upper.ipv6_upper tail sl.next 0#usize (tail.length + 1) (by omega))
  have hqu_eq : quotedUpper (tail.length + 1) (wire tail.val) sl.next.val 0 =
      chainUpperAt z.nextHeader 0 (z.invoking.drop (z.header.length + 8)) := by
    rw [hnext_eq, htail_drop]
    have h1 := quotedUpper_eq_chainUpperAt (z.invoking.drop (z.header.length + 8)) (tail.length + 1) z.nextHeader 0
      (by rw [← htail_drop, wire_length]; show tail.val.length < tail.length + 1; simp [Slice.length]) (Nat.zero_le _)
    simpa [List.drop_zero] using h1
  have hqu_eq' : quotedUpper (tail.length + 1) (List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) tail.val) sl.next.val (0#usize : Usize).val =
      chainUpperAt z.nextHeader 0 (z.invoking.drop (z.header.length + 8)) := hqu_eq
  rw [hqu_eq'] at hou_eq
  -- Helper when `v6.timed_out` leaves `s.host` unchanged (`owe = none` — ALWAYS valid for `expireReasm6`!):
  have hnone_done : ∀ (h' : _) (hrun : v6.timed_out mem s.host s.reasm atIdx now = ok h')
      (hcore' : HostSameCore s.host h') (hlast : h'.limit.last.val ≤ max s.host.limit.last.val now.val)
      (howes' : Owes mem h'.icmp q.owed) (hcnt' : h'.icmp.count = s.host.icmp.count) (hsz' : h'.icmp.size = s.host.icmp.size)
      (hlim' : LimitInv h'.limit q.errors6),
      ∃ h'_ owe, v6.timed_out mem s.host s.reasm atIdx now = ok h'_ ∧
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.expireReasm6 now.val k owe)
          { q.owe q.paths owe with
            reasm := q.reasm.filter (fun p => decide (p.1 ≠ k)),
            errors6 := q.errors6 ++ (owe.map (fun _ => now.val)).toList } ∧
        IpInv mem c e4 e6 g4 g6 { s with host := h'_ }
          { q.owe q.paths owe with errors6 := q.errors6 ++ (owe.map (fun _ => now.val)).toList } ∧
        HostSameCore s.host h'_ ∧ h'_.icmp.len.val ≤ s.host.icmp.len.val + 1 ∧
        (∀ f, owe = some f → f.bytes.length ≤ 1280) := by
    intro h' hrun hcore' hlast howes' hcnt' hsz' hlim'
    have hlimNow' : h'.limit.last.val ≤ h'.now.val := by rw [hcore'.now_eq]; omega
    have hinv' := ipInv_of_hostSameCore hinv h' hcore' rfl rfl rfl howes' hcnt' hsz'
      (by rw [hostSameCore_redirOf hcore']; exact hinv.owedOk) hlim' hlimNow'
    have hlen' : h'.icmp.len.val = s.host.icmp.len.val := by
      have h1 := howes'.2.2.2.2.2.1; have h2 := hinv.owed.2.2.2.2.2.1; omega
    refine ⟨h', none, hrun, ⟨r, hmem, hk_v6, hexp, hunf, trivial, by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [Whole.State.owe, hhn]⟩, by simpa [Whole.State.owe] using hinv', hcore', by omega, fun _ h => by cases h⟩
  -- Helper when `v6.timed_out` falls through to `v6.report` with `¬ carriesIcmp6ErrorOrRedirect`:
  let rep : v6.Report6 := { error := .V6TimeExceeded 1#u8, group := false }
  have hcall_report : ¬ carriesIcmp6ErrorOrRedirect ⟨z.invoking, z.linkGroup, (hostOf c e4 e6 g4 g6).anycast6 (source6 z.header), false⟩ →
      v6.timed_out mem s.host s.reasm atIdx now =
        v6.report mem s.host now sl.cast (Array.make 3#usize [inv, Array.to_slice sl.zero_quote, tail]) rep →
      ∃ h' owe, v6.timed_out mem s.host s.reasm atIdx now = ok h' ∧
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.expireReasm6 now.val k owe)
          { q.owe q.paths owe with
            reasm := q.reasm.filter (fun p => decide (p.1 ≠ k)),
            errors6 := q.errors6 ++ (owe.map (fun _ => now.val)).toList } ∧
        IpInv mem c e4 e6 g4 g6 { s with host := h' }
          { q.owe q.paths owe with errors6 := q.errors6 ++ (owe.map (fun _ => now.val)).toList } ∧
        HostSameCore s.host h' ∧ h'.icmp.len.val ≤ s.host.icmp.len.val + 1 ∧
        (∀ f, owe = some f → f.bytes.length ≤ 1280) := by
    intro hncar hto_eq
    obtain ⟨h', owe, hrep_ok, hcore', hlast, howes', hcnt', hsz', hlim', hpost⟩ :=
      v6_report_spec_3 mem c e4 e6 g4 g6 s.host q now sl.cast hinv.memLaws hinv.cfgEq hinv.cfgOk hinv.addr6 hinv.defaults.2.2
        hinv.owed hinv.icmpSize.1 hinv.icmpCountHalf hinv.limit hmono inv (Array.to_slice sl.zero_quote) tail
        hinv_40 hinv_v6_src_dst.1 (by rw [hinv_v6_src_dst.2.2]; exact hdst_nl) rep (Or.inr (Or.inl ⟨1#u8, by decide, rfl⟩))
    rw [← hto_eq] at hrep_ok
    cases owe with
    | none =>
      exact hnone_done h' hrep_ok hcore' hlast (by simpa using howes') hcnt' hsz' (by simpa using hlim')
    | some f =>
      obtain ⟨hs_nz, hs_nl, hs_nm, hallow, hrl', hflen, hftos, hftc, hfdst_f, howed_f, hsrc_a,
        pk, x, hx_eq, henc, hmay, hexts, htail_pk, hi_enc⟩ := hpost
      rw [hinv_v6_src_dst.2.1] at hs_nz hs_nl hs_nm hfdst_f
      rw [hinv_v6_src_dst.2.2] at hallow hsrc_a
      dsimp only [rep] at hallow hx_eq
      obtain ⟨hdst_nm, huni_cast⟩ := hallow.resolve_right (by decide)
      have hlg_f : z.linkGroup = false := by rw [hlg_eq, huni_cast]; rfl
      have hnforb : ¬ Icmp6ErrorForbidden
          ⟨z.invoking, z.linkGroup, (hostOf c e4 e6 g4 g6).anycast6 (source6 z.header), false⟩ false := by
        unfold Icmp6ErrorForbidden
        rintro (hcar | hsc0 | ⟨_, hm | hlg⟩ | hs0 | hsm | hany | ⟨_, hs1⟩)
        · exact hncar hcar
        · exact hdst_nsc0 hsc0
        · rw [hdst_nm] at hm; cases hm
        · rw [hlg_f] at hlg; cases hlg
        · exact hs_nz hs0
        · rw [hs_nm] at hsm; cases hsm
        · simp [hostOf, RfcFormIpReading.ipHostOf] at hany
        · exact hs_nl hs1
      have hcat_eq : wire (inv.val ++ (Array.to_slice sl.zero_quote).val ++ tail.val) = z.invoking := hzinv_cat
      have hquote : Icmp6Quote (40 - 40) (z.invoking.take (v6ErrorInspectLength z.invoking))
          ((wire (inv.val ++ (Array.to_slice sl.zero_quote).val ++ tail.val)).take 1232) := by
        unfold Icmp6Quote ipv6MinMtu; rw [hcat_eq, hzok.invInspect, List.take_of_length_le (le_refl _)]; exact ⟨by omega, rfl⟩
      have herr_for : Icmp6ErrorFor (protocolConfig6 (hostOf c e4 e6 g4 g6)) z.invoking .reassemblyTimeout x :=
        ⟨hzok.invFragExt,
          (wire (inv.val ++ (Array.to_slice sl.zero_quote).val ++ tail.val)).take 1232, by rw [hx_eq]; rfl⟩
      have hresp : Icmp6ErrorResponse (protocolConfig6 (hostOf c e4 e6 g4 g6)) (nodeAddresses (hostOf c e4 e6 g4 g6))
          ⟨z.invoking, z.linkGroup, (hostOf c e4 e6 g4 g6).anycast6 (source6 z.header), false⟩
          .reassemblyTimeout f.bytes x := by
        refine ⟨hzok.inv40, hzok.invV6, by rw [hx_eq]; exact hnforb, (fun h => by cases h), herr_for,
          ⟨pk, 40, henc _ (fun _ => rfl), hmay, htail_pk, hi_enc, ?_⟩, hfdst_f, hsrc_a⟩
        rw [hx_eq]; exact hquote
      have hpast_le : ∀ t ∈ q.errors6.map (· / 100), t ≤ now.val / 100 := by
        intro t ht; simp only [List.mem_map] at ht; obtain ⟨x0, hx0, rfl⟩ := ht
        exact le_trans (hinv.limit.2.1 x0 hx0) hmono
      have hrep_for : Icmp6ReportFor (protocolConfig6 (hostOf c e4 e6 g4 g6)) (nodeAddresses (hostOf c e4 e6 g4 g6))
          ⟨z.invoking, z.linkGroup, (hostOf c e4 e6 g4 g6).anycast6 (source6 z.header), false⟩
          .reassemblyTimeout False ipChoices.burst ipChoices.perSecond (now.val / ipChoices.tickMs)
          (q.errors6.map (· / ipChoices.tickMs)) (some (f.bytes, x)) :=
        ⟨by decide, by decide, hpast_le, hinv.limit.2.2.1,
          by simpa [ipChoices, RfcFormIpReading.ipHostChoices, List.map_append] using hrl', hresp⟩
      have hlimNow' : h'.limit.last.val ≤ h'.now.val := by rw [hcore'.now_eq]; omega
      let q' : Whole.State := { q.owe q.paths (some f) with errors6 := q.errors6 ++ (Option.map (fun _ => now.val) (some f)).toList }
      have hinv' := ipInv_of_hostSameCore (q' := q') hinv h' hcore' rfl rfl rfl
        (by simpa [q', Whole.State.owe] using howes') hcnt' hsz'
        (fun g hg => by
          rw [hostSameCore_redirOf hcore']
          simp only [q', Whole.State.owe, Option.toList, List.mem_append, List.mem_singleton] at hg
          rcases hg with hg | rfl
          · exact hinv.owedOk g hg
          · exact howed_f) (by simpa [q'] using hlim') hlimNow'
      have hlen' : h'.icmp.len.val = s.host.icmp.len.val + 1 := by
        have h1 := howes'.2.2.2.2.2.1; have h2 := hinv.owed.2.2.2.2.2.1; simp at h1; omega
      exact ⟨h', some f, hrep_ok,
        ⟨r, hmem, hk_v6, hexp, hunf, ⟨z, some (f.bytes, x), f.bytes, x, hz, hr_nab, hrep_for, rfl, rfl, by rw [hftos, hftc]⟩, by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [Whole.State.owe, hhn]⟩,
        hinv', hcore', by omega, fun f' h => by cases h; exact hflen⟩
  have hto_eval : v6.timed_out mem s.host s.reasm atIdx now =
      match ou with
      | none => v6.report mem s.host now sl.cast (Array.make 3#usize [inv, Array.to_slice sl.zero_quote, tail]) rep
      | some (pr_u, up_u) =>
        if pr_u = 58#u8 then
          if up_u < Slice.len tail then
            do let b_up ← Slice.index_usize tail up_u
               if (b_up < 128#u8) || (b_up = 137#u8) then ok s.host
               else v6.report mem s.host now sl.cast (Array.make 3#usize [inv, Array.to_slice sl.zero_quote, tail]) rep
          else v6.report mem s.host now sl.cast (Array.make 3#usize [inv, Array.to_slice sl.zero_quote, tail]) rep
        else v6.report mem s.host now sl.cast (Array.make 3#usize [inv, Array.to_slice sl.zero_quote, tail]) rep := by
    unfold v6.timed_out
    simp only [core.slice.index.Slice.index]
    refine v6_step_bind hslot (v6_step_bind hunit (v6_step_bind hinv_ok (v6_step_bind hhz_ok (v6_step_bind htail_ok (v6_step_bind hou_ok ?_)))))
    cases ou with
    | none => simp [lift, bind_ok, rep]
    | some pr_up =>
      rcases pr_up with ⟨pr_u, up_u⟩; dsimp only
      by_cases h58 : pr_u = 58#u8
      · subst h58; rw [v6_if_t rfl]
        change (if up_u < Slice.len tail then do
            let i3 ← tail.index_usize up_u
            if (decide (i3 < 128#u8) || decide (i3 = 137#u8)) = true then ok s.host
            else do let s_1 ← lift (Array.to_slice sl.zero_quote)
                    v6.report mem s.host now sl.cast (Array.make 3#usize [inv, s_1, tail]) rep
          else do let s_1 ← lift (Array.to_slice sl.zero_quote)
                  v6.report mem s.host now sl.cast (Array.make 3#usize [inv, s_1, tail]) rep) = _
        by_cases hlt_up : up_u < Slice.len tail
        · rw [v6_if_t hlt_up, v6_if_t hlt_up]; congr 1; funext b_up
          by_cases hb : ((b_up < 128#u8) || (b_up = 137#u8)) = true <;> simp [hb, lift, bind_ok, rep]
        · rw [v6_if_f hlt_up, v6_if_f hlt_up]; simp [lift, bind_ok, rep]
      · rw [v6_if_f h58]
        change (match pr_u with
          | UScalar.mk (58#8) => _
          | _ => do let s_1 ← lift (Array.to_slice sl.zero_quote)
                    v6.report mem s.host now sl.cast (Array.make 3#usize [inv, s_1, tail]) rep) = _
        split
        · exact absurd rfl h58
        · simp [lift, bind_ok, rep]
  cases ou with
  | none =>
    have hncar : ¬ carriesIcmp6ErrorOrRedirect ⟨z.invoking, z.linkGroup, (hostOf c e4 e6 g4 g6).anycast6 (source6 z.header), false⟩ := by
      rintro ⟨off, hcu, _⟩; rw [hzok.invUpperShift, ← hou_eq] at hcu; simp at hcu
    exact hcall_report hncar hto_eval
  | some pr_up =>
    rcases pr_up with ⟨pr_u, up_u⟩; dsimp only at hto_eval
    by_cases h58 : pr_u = 58#u8
    · subst h58; rw [v6_if_t rfl] at hto_eval
      by_cases hlt_up : up_u < Slice.len tail
      · rw [v6_if_t hlt_up] at hto_eval
        have hlt_v : up_u.val < tail.length := hlt_up
        obtain ⟨b_up, hb_ok, hb_v⟩ := ok_of_spec (Slice.index_usize_spec tail up_u hlt_v)
        rw [hb_ok, bind_ok] at hto_eval
        have hb_byte : b_up.val = byteAt z.invoking (up_u.val + (z.header.length + 8)) := by
          have h1 : (wire tail.val)[up_u.val]? = some (UInt8.ofBitVec b_up.bv) := by
            unfold wire; rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa [Slice.length] using hlt_v), ← hb_v]; rfl
          have h2 : byteAt (wire tail.val) up_u.val = b_up.val := by unfold byteAt; rw [h1]; rfl
          rw [← h2, htail_drop]; unfold byteAt; rw [List.getElem?_drop, Nat.add_comm]
        by_cases hcond_i : ((b_up < 128#u8) || (b_up = 137#u8)) = true
        · rw [v6_if_t hcond_i] at hto_eval
          exact hnone_done s.host hto_eval (hostSameCore_refl s.host) (le_max_left _ _) hinv.owed rfl rfl hinv.limit
        · have hncar : ¬ carriesIcmp6ErrorOrRedirect ⟨z.invoking, z.linkGroup, (hostOf c e4 e6 g4 g6).anycast6 (source6 z.header), false⟩ := by
            rintro ⟨off, hcu, _, _, hb_bad⟩
            rw [hzok.invUpperShift, ← hou_eq] at hcu; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcu
            obtain ⟨_, hoff_eq⟩ := hcu; subst hoff_eq
            dsimp only at hb_bad; rw [Nat.add_assoc, ← hb_byte] at hb_bad
            apply hcond_i; simp only [Bool.or_eq_true, decide_eq_true_eq]
            rcases hb_bad with h1 | h2
            · exact Or.inl (by show b_up.val < (128#u8 : U8).val; exact h1)
            · exact Or.inr (UScalar.eq_of_val_eq h2)
          rw [v6_if_f hcond_i] at hto_eval
          exact hcall_report hncar hto_eval
      · have hge_v : tail.length ≤ up_u.val := Nat.le_of_not_lt hlt_up
        have hncar : ¬ carriesIcmp6ErrorOrRedirect ⟨z.invoking, z.linkGroup, (hostOf c e4 e6 g4 g6).anycast6 (source6 z.header), false⟩ := by
          rintro ⟨off, hcu, _, hlt_off, _⟩
          rw [hzok.invUpperShift, ← hou_eq] at hcu; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcu
          obtain ⟨_, hoff_eq⟩ := hcu; subst hoff_eq
          have hzinv_l : z.invoking.length = z.header.length + 8 + tail.length := by
            rw [← hzinv_cat, wire_length, List.length_append, List.length_append,
              show inv.val.length = inv.length from rfl, hinv_l, hzh_len, hzq_sl]
            have h8 : sl.zero_quote.val.length = 8 := by simp
            have htl : tail.val.length = tail.length := rfl
            omega
          dsimp only at hlt_off; omega
        rw [v6_if_f hlt_up] at hto_eval
        exact hcall_report hncar hto_eval
    · have hncar : ¬ carriesIcmp6ErrorOrRedirect ⟨z.invoking, z.linkGroup, (hostOf c e4 e6 g4 g6).anycast6 (source6 z.header), false⟩ := by
        rintro ⟨off, hcu, _, _, _⟩
        rw [hzok.invUpperShift, ← hou_eq] at hcu; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcu
        exact h58 (UScalar.eq_of_val_eq hcu.1)
      rw [v6_if_f h58] at hto_eval
      exact hcall_report hncar hto_eval

#print axioms v6_timed_out_static_spec

theorem v6_timed_out_stored_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (storedCfg : HostConfig)
    (sameProtocol : protocolConfig6 storedCfg = protocolConfig6 (hostOf c e4 e6 g4 g6))
    (hinv6 : ReasmV6Inv storedCfg q.reasm)
    (atIdx : Usize) (now : U64)
    (hnow_eq : now.val = s.host.now.val)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering)
    (hhead_pos : 0 < (ss.val[atIdx.val]'hvl).head.val)
    (hv6_sl : (ss.val[atIdx.val]'hvl).key.version = .V6)
    (k : FictionetSpec.Ip.Host.Key) (r : FictionetSpec.Ip.Host.Reassembly)
    (hmem : (k, r) ∈ q.reasm)
    (hmatch : SlotMatches (hostOf c e4 e6 g4 g6) s.reasm.data_max.val bs atIdx.val
      (ss.val[atIdx.val]'hvl) k r)
    (hexp : r.first + timeout (hostOf c e4 e6 g4 g6) k ≤ now.val)
    (hunf : ¬ ∃ n z, Finished r n z) :
    ∃ h' owe, v6.timed_out mem s.host s.reasm atIdx now = ok h' ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.expireReasm6 now.val k owe)
        { q.owe q.paths owe with
          reasm := q.reasm.filter (fun p => decide (p.1 ≠ k)),
          errors6 := q.errors6 ++ (owe.map (fun _ => now.val)).toList } ∧
      IpInv mem c e4 e6 g4 g6 { s with host := h' }
        { q.owe q.paths owe with errors6 := q.errors6 ++ (owe.map (fun _ => now.val)).toList } ∧
      HostSameCore s.host h' ∧
      h'.icmp.len.val ≤ s.host.icmp.len.val + 1 ∧
      (∀ f, owe = some f → f.bytes.length ≤ 1280) := by
  have keyV6 : ∃ source destination ident, k = .v6 source destination ident := by
    have keyed := hmatch.keyEq
    unfold keyOf at keyed
    rw [hv6_sl] at keyed
    exact ⟨_, _, _, keyed⟩
  apply v6_timed_out_static_spec mem c e4 e6 g4 g6 s q hinv atIdx now hnow_eq hat ss bs
    hss hbs hvl hgath hhead_pos hv6_sl k r hmem hmatch hexp hunf
  intro z zero
  have facts := ((hinv6 k r hmem keyV6).1 z zero).toV6ZeroStored
  exact sameProtocol ▸ facts

#print axioms v6_timed_out_stored_spec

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
