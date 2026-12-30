import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import StackProofs.Top.Glue.PollEntryIpConfigNative
import IpLayer.Lemmas.V4.Refused
import IpLayer.Top.Routes.HeldAddress4
import IpLayer.Top.Admission.Class4
import IpLayer.Top.Routes.Select4
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuRefuse
import StackProofs.Top.Glue.PollEntryIpNativePrepareV4Send
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuV6Core
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4Hop
import IpLayer.Lemmas.V4.Timeout
import IpLayer.Lemmas.V4.EndSlot
import IpLayer.Top.Routed.PathsHop
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuRefuse
import IpLayer.Top.Report4
import IpLayer.Lemmas.Reassemble.ReasmUnitMut
import IpLayer.Top.LaterClock
import IpLayer.Top.Error4.TimeExceeded

/-! What `v4.held` answers for each class of datagram, over every link MTU from 68 to 65535. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section NativeLowMtuV4FragHeldSpec

variable {im : IpMemory}

/-- How the datagram `w` stands to the host, as the configured host `hostOf c e4 ..` reads it. -/
def V4Class (host : StackHost im) (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (w : List UInt8) (cast : fictionet_interface_packets.LinkCast) : Prop :=
  ∀ source destination : U32, source.val = v4Src w → destination.val = v4Dst w →
    ∃ ac, v4.Host.addressed4 (ipMem im) host source destination cast = ok ac ∧ ac ≠ .Acquiring ∧
      (ac ≠ .Not ↔ Addressed4 (hostOf c e4 e6 g4 g6) w (castOf cast)) ∧
      (ac = .Ours ↔ Addressed4 (hostOf c e4 e6 g4 g6) w (castOf cast) ∧ IsLocal4 e4 destination ∧ cast ≠ .Broadcast) ∧
      (ac = .Broadcast ↔ Addressed4 (hostOf c e4 e6 g4 g6) w (castOf cast) ∧ IsBcast4 e4 destination ∧
        ¬ IsLocal4 e4 destination) ∧
      (ac = .Multicast ↔ Addressed4 (hostOf c e4 e6 g4 g6) w (castOf cast) ∧ IsGroup4 g4 destination ∧
        ¬ IsLocal4 e4 destination ∧ ¬ IsBcast4 e4 destination)

/-- With `any_ip` off it is the class of `addressed4_spec`. -/
theorem v4Class_off {host : StackHost im} {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32}
    {g6 : List U128} (hcfg : host.config = c) (hok : RoutedConfigOk c e4 e6 g4 g6) (off : c.any_ip = false)
    {s4 : Slice Cidr4} (hs4 : (ipMem im).coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (hs4le : host.v4_len.val ≤ s4.length) (hs4eq : s4.val.take host.v4_len.val = e4)
    (hg4le : host.groups4_len.val ≤ 8) (hg4eq : host.groups4.val.take host.groups4_len.val = g4)
    {w : List UInt8} (long : 20 ≤ w.length) (cast : fictionet_interface_packets.LinkCast) :
    V4Class host c e4 e6 g4 g6 w cast := by
  intro source destination from_ to_
  have valid := hok.at1280 (any := c.any_ip)
  obtain ⟨ac, run, is⟩ := ok_of_spec (addressed4_spec (ipMem im) _ e4 e6 g4 g6 valid host s4 hs4 hs4le hs4eq
    hg4le hg4eq (fun a => IpLayerAnyIpOff.any_ip_ours4_off _ _ a (by rw [hcfg]; exact off)) (by rw [hcfg]) source destination cast)
  have facts := addressed4_iff_spec _ e4 e6 g4 g6 valid w long source destination from_ to_ cast
  rw [← is] at facts
  exact ⟨ac, run, by rw [is]; split_ifs <;> cases cast <;> nofun, facts⟩

/-- Native `v4.held` specification across all `68..65535` device MTUs using
`RoutedConfigOk.at1280` (since `v4.held` never reads `host.config.mtu`). -/
theorem v4_held_class_spec
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (host : StackHost im) (hok : RoutedConfigOk c e4 e6 g4 g6)
    (s4 : Slice Cidr4) (hs4 : (ipMem im).coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (hs4le : host.v4_len.val ≤ s4.length) (hs4eq : s4.val.take host.v4_len.val = e4)
    (cast : fictionet_interface_packets.LinkCast) (unit : Slice U8)
    (hwh : Whole4 (wire unit.val)) (class_ : 20 ≤ (wire unit.val).length → V4Class host c e4 e6 g4 g6 (wire unit.val) cast) :
    ∃ ou, v4.held (ipMem im) host cast unit = ok ou ∧
      match ou with
      | some u => V4HeldDelivered c e4 e6 g4 g6 cast unit u
      | none =>
          (¬ Accepted4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast)) ∨
          (v4Protocol (wire unit.val) = 1 ∧
            RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) .none) := by
  let mem := ipMem im
  let c1280 : Config := { c with mtu := 1280#usize }
  have hok1280 : ConfigOk c1280 e4 e6 g4 g6 := hok.at1280
  obtain ⟨ot, hot, htaken⟩ := ok_of_spec (taken_spec unit)
  cases ot with
  | none =>
    exact ⟨none, by unfold v4.held; rw [hot, bind_ok], Or.inl (fun hacc => htaken ⟨hacc.1, hacc.2.2.2⟩)⟩
  | some h =>
    have htk : TakenPost _ _ := htaken
    have hwf := htk.well_formed
    have hclean := htk.clean
    have hmean_ex := htk.meaning
    have hhl := htk.header_len_eq
    have htl := htk.total_len_eq
    have httl := htk.ttl_eq
    have hpr := htk.protocol_eq
    have hsrc := htk.source_eq
    have hdst := htk.destination_eq
    obtain ⟨ac, hac, hac_acq, hne_not1280, hours1280, hbc1280, _⟩ := class_ hwf.1 h.source h.destination hsrc hdst
    have hmtu_addr := hostOf_with_mtu_addressed4 c 1280#usize e4 e6 g4 g6 (wire unit.val) (castOf cast)
    by_cases hac_not : ac = .Not
    · exact ⟨none, by unfold v4.held; rw [hot, bind_ok]; dsimp only; rw [hac, bind_ok]; simp [hac_not],
        Or.inl (fun hacc => hne_not1280.mpr (hmtu_addr.mpr hacc.2.2.1) hac_not)⟩
    have haddr1280 : Addressed4 (hostOf c1280 e4 e6 g4 g6) (wire unit.val) (castOf cast) := hne_not1280.mp hac_not
    have haddr : Addressed4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) := hmtu_addr.mp haddr1280
    have hacc : Accepted4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) := ⟨hwf, hwh, haddr, hclean⟩
    have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
    by_cases hp1 : h.protocol = 1#u8
    · have hp1v : v4Protocol (wire unit.val) = 1 := by rw [← hpr, hp1]; rfl
      have hlen : (wire unit.val).length = unit.length := by simp [Slice.length]
      have hhl_tl : h.header_len.val ≤ h.total_len.val := by rw [hhl, htl]; exact hwf.fields.header_le_total
      have htl_le : h.total_len.val ≤ unit.length := by rw [htl, ← hlen]; exact hwf.fields.total_le_len
      obtain ⟨msg, hmsg_op, hmsg_eq, _⟩ := ok_of_spec (show
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) unit
            { start := h.header_len, «end» := h.total_len } ⦃ sl =>
            sl.val = unit.val.slice h.header_len.val h.total_len.val ∧
            sl.length = h.total_len.val - h.header_len.val ⦄ by
        step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
      have hmsg_w : wire msg.val = payload4 (wire unit.val) := by
        rw [hmsg_eq, hhl, htl]; unfold payload4 slice v4HeaderLen; simp only [List.slice, wire_take, wire_drop]
      have hmsg_wlen : (payload4 (wire unit.val)).length = msg.length := by rw [← hmsg_w, wire_length]
      obtain ⟨csum, hcsum_op, hcsum_iff⟩ := ok_of_spec (IpCodecWire.checksum_verifies msg)
      have hcsum_cv : csum.val = 0 ↔ ChecksumVerifies (payload4 (wire unit.val)) := by rw [← hmsg_w]; exact hcsum_iff
      have hstep_icmp : v4.held mem host cast unit =
          (if (Slice.len msg < 8#usize) || (csum != 0#u16) then ok none
           else do
             let kind ← Slice.index_usize msg 0#usize
             if ((kind != 3#u8) && (kind != 11#u8)) && (kind != 12#u8) then ok none
             else v4.quoted mem host h { cast := ac, link := cast } unit) := by
        unfold v4.held; rw [hot, bind_ok]; dsimp only; rw [hac, bind_ok]
        cases hcc : ac with
        | Not => exact absurd hcc hac_not
        | Acquiring => exact absurd hcc hac_acq
        | Ours | Broadcast | Multicast =>
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hicmp_n, hp1, bne_self_eq_false, hmsg_op, hcsum_op]
      by_cases hbad : ((Slice.len msg < 8#usize) || (csum != 0#u16)) = true
      · have hnia : ¬ IcmpAccepted4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) := by
          intro hia
          obtain ⟨hcv, h8, _⟩ := hia.2.2 none
          unfold control4 at hcv h8; rw [hmsg_wlen] at h8
          have hlt8_f : ¬ (Slice.len msg < 8#usize) := by change ¬ (msg.length < 8); omega
          have hcs0 : csum = 0#u16 := UScalar.eq_of_val_eq (hcsum_cv.mpr hcv)
          simp [hlt8_f, hcs0] at hbad
        exact ⟨none, by rw [hstep_icmp, hbad]; simp only [↓reduceIte], Or.inr ⟨hp1v, fun h => hnia h.1⟩⟩
      have hbad_f' : ((Slice.len msg < 8#usize) || (csum != 0#u16)) = false := Bool.eq_false_iff.mpr hbad
      have hbad_f := hbad_f'
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq] at hbad_f
      have h8m : 8 ≤ msg.length := by have : ¬ (msg.length < 8) := hbad_f.1; omega
      have h8 : 8 ≤ (payload4 (wire unit.val)).length := by omega
      have hcv : ChecksumVerifies (payload4 (wire unit.val)) := hcsum_cv.mp (by rw [hbad_f.2]; rfl)
      obtain ⟨kind, hkind_op, hkind_eq⟩ := slice_idx_ok msg 0#usize 0 rfl (by omega)
      have hbt0 : byteAt (payload4 (wire unit.val)) 0 = kind.val := by
        rw [← hmsg_w, hkind_eq]; unfold byteAt wire
        simp [List.getElem?_eq_getElem (show 0 < msg.val.length by simpa [Slice.length] using (show 0 < msg.length by omega))]
      by_cases hkerr : kind = 3#u8 ∨ kind = 11#u8 ∨ kind = 12#u8
      · have htk : byteAt (payload4 (wire unit.val)) 0 = 3 ∨
            byteAt (payload4 (wire unit.val)) 0 = 11 ∨ byteAt (payload4 (wire unit.val)) 0 = 12 := by
          rcases hkerr with e | e | e <;> [left; (right; left); (right; right)] <;> rw [hbt0, e] <;> rfl
        have hcond_f : (((kind != 3#u8) && (kind != 11#u8)) && (kind != 12#u8)) = false := by
          rcases hkerr with rfl | rfl | rfl <;> decide
        obtain ⟨ou, hou, hq_out⟩ := ok_of_spec
          (quoted_spec mem c1280 e4 e6 g4 g6 hok1280 host h
            { cast := ac, link := cast } unit (fun _ => ⟨s4, hs4, hs4le, hs4eq⟩) (wire unit.val) rfl hwf hhl htl httl hsrc hdst
            h8 hac_not haddr1280 hours1280 hbc1280)
        cases ou with
        | none =>
          have heq4_some : errorQuote4 (icmp4Message (payload4 (wire unit.val))) = some ((payload4 (wire unit.val)).drop 8) := by
            unfold icmp4Message errorQuote4; rcases htk with h | h | h <;> simp [h]
          have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) .none := by
            refine RecvIcmp4QuotedFields.none_of fun hf => ?_
            have heq4 := hf.error_quote
            rw [heq4_some, Option.some.injEq] at heq4
            have hpr1 : hf.protocol = 1 := hq_out hf.protocol (by rw [heq4]; exact hf.quoted_protocol)
            have hup0 := hf.upper
            simp [hostOf, RfcFormIpReading.ipHostOf, hpr1] at hup0
          exact ⟨none, by rw [hstep_icmp, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte, hkind_op, bind_ok, hcond_f, hou],
            Or.inr ⟨hp1v, hri_none⟩⟩
        | some u =>
          obtain ⟨pr, spec_e, te, hqu⟩ := hq_out
          have hqp := hqu.delivered
          have hpr_ne1 := hqu.not_icmp
          have hsp_e : SpecDest (hostOf c e4 e6 g4 g6) false (destination4 (wire unit.val)) spec_e := hqu.spec_dest
          have hrup := hqu.read
          have hia : IcmpAccepted4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) := by
            refine ⟨hacc, hp1v, fun _ => ⟨hcv, h8, Or.inl ⟨?_, ?_⟩⟩⟩
            · change icmpError4 (byteAt (payload4 (wire unit.val)) 0) = true
              rcases htk with e | e | e <;> simp [icmpError4, e]
            · change byteAt (payload4 (wire unit.val)) 0 ≠ 4; omega
          have heq4_some : errorQuote4 (icmp4Message (payload4 (wire unit.val))) = some ((payload4 (wire unit.val)).drop 8) := by
            unfold icmp4Message errorQuote4; rcases htk with h | h | h <;> simp [h]
          have hri_err : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast)
              (.error pr (error4 (wire unit.val) spec_e ((payload4 (wire unit.val)).drop 8))) :=
            RecvIcmp4ErrorFields.spec {
              accepted := hia
              upper := by simp [hostOf, RfcFormIpReading.ipHostOf, hpr_ne1]
              quote := (payload4 (wire unit.val)).drop 8
              error_quote := heq4_some
              quoted_protocol := hqp
              dest_spec := spec_e
              spec_dest := hsp_e
              error_eq := rfl }
          obtain ⟨d_m, hdm, hdm_pay⟩ := hmean_ex
          obtain ⟨spec_c, hspec_c, hown_c, hdst_c⟩ :=
            specDest_choice c e4 e6 g4 g6 (wire unit.val) hwf.1 (castOf cast) haddr d_m hdm
          refine ⟨some u, by rw [hstep_icmp, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte, hkind_op, bind_ok, hcond_f, hou], {
            well_formed := hwf
            clean := hclean
            addressed := haddr
            datagram := fun _ _ heq => by rw [heq] at hrup; exact False.elim hrup
            handed_up := Or.inr {
              protocol_icmp := hp1v
              accepted := hia
              error := ⟨_, hri_err, ⟨pr, _, rfl, hrup⟩, fun t st _ _ =>
                answer4_of_error_kind c e4 e6 g4 g6 t st (wire unit.val) (castOf cast)
                  d_m hdm hdm_pay spec_c hspec_c hown_c hdst_c h8 htk⟩ } }⟩
      · have hcond_t : (((kind != 3#u8) && (kind != 11#u8)) && (kind != 12#u8)) = true := by
          have hne3 : kind ≠ 3#u8 := fun e => hkerr (Or.inl e)
          have hne11 : kind ≠ 11#u8 := fun e => hkerr (Or.inr (Or.inl e))
          have hne12 : kind ≠ 12#u8 := fun e => hkerr (Or.inr (Or.inr e))
          simp [hne3, hne11, hne12]
        have hri_none : RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) .none := by
          have hne3 : byteAt (payload4 (wire unit.val)) 0 ≠ 3 := fun e => hkerr (Or.inl (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl)))
          have hne11 : byteAt (payload4 (wire unit.val)) 0 ≠ 11 := fun e => hkerr (Or.inr (Or.inl (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))))
          have hne12 : byteAt (payload4 (wire unit.val)) 0 ≠ 12 := fun e => hkerr (Or.inr (Or.inr (UScalar.eq_of_val_eq (by rw [← hbt0, e]; rfl))))
          refine RecvIcmp4QuotedFields.none_of fun hf => ?_
          have heq4 := hf.error_quote
          rw [errorQuote4_icmp4Message_ne _ hne3 hne11 hne12] at heq4; cases heq4
        exact ⟨none, by rw [hstep_icmp, hbad_f']; simp only [Bool.false_eq_true, ↓reduceIte, hkind_op, bind_ok, hcond_t],
          Or.inr ⟨hp1v, hri_none⟩⟩
    · have hp1v : v4Protocol (wire unit.val) ≠ 1 := fun e => hp1 (UScalar.eq_of_val_eq (by rw [hpr, e]; rfl))
      have htl_le : h.total_len.val ≤ unit.length := by
        have hlen : unit.length = (wire unit.val).length := (wire_length unit.val).symm
        rw [htl, hlen]; exact hwf.fields.total_le_len
      obtain ⟨pkt, hpkt_op, hpkt_eq, _⟩ := ok_of_spec (show
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) unit
            { «end» := h.total_len } ⦃ sl => sl.val = unit.val.slice 0 h.total_len.val ∧ sl.length = h.total_len.val ⦄ by
        step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
      have hpkt_w : wire pkt.val = datagram4 (wire unit.val) := by
        rw [hpkt_eq, htl]; unfold datagram4; simp [List.slice, wire_take]
      obtain ⟨dg, hdgp⟩ :=
        datagram_spec mem c1280 e4 e6 g4 g6 hok1280 host h ac (fun _ => ⟨s4, hs4, hs4le, hs4eq⟩) cast pkt
          (wire unit.val) hwf hwh hp1v hpkt_w hhl htl hsrc hdst htk.tos_eq hac_not hac_acq haddr1280 hours1280 hbc1280
      have hdg := hdgp.run
      have hdg_pkt := hdgp.packet_eq
      have hdg_link := hdgp.link_eq
      obtain ⟨spec_d, ifaces, hrecv1280⟩ := hdgp.received
      have hsp_d : SpecDest (hostOf c e4 e6 g4 g6) false (destination4 (wire unit.val)) spec_d := hrecv1280.spec_dest
      have hif_d : InterfaceAddresses (hostOf c e4 e6 g4 g6) false ifaces := hrecv1280.interface_addresses
      have hrdg : ReadUp4 (.Upward (.Transport h.protocol dg))
          (.upward (.transport (v4Protocol (wire unit.val)) (received4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) spec_d ifaces))) :=
        ⟨hpr, hrecv1280.read⟩
      have hheld_ok : v4.held mem host cast unit = ok (some (.Upward (.Transport h.protocol dg))) := by
        unfold v4.held; rw [hot, bind_ok]; dsimp only; rw [hac, bind_ok]
        have hp1_ne : (h.protocol != 1#u8) = true := bne_iff_ne.mpr hp1
        cases hcc : ac with
        | Not => exact absurd hcc hac_not
        | Acquiring => exact absurd hcc hac_acq
        | Ours | Broadcast | Multicast =>
          rw [hcc] at hdg
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hicmp_n, hp1_ne, hpkt_op, hdg]
      refine ⟨some (.Upward (.Transport h.protocol dg)), hheld_ok, {
        well_formed := hwf
        clean := hclean
        addressed := haddr
        datagram := fun _ _ heq => by
          injection heq with heq; injection heq with _ heq; subst heq
          exact ⟨by rw [hdg_pkt]; exact hpkt_w, hdg_link⟩
        handed_up := Or.inl ⟨hp1v, .transport (v4Protocol (wire unit.val))
          (received4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) spec_d ifaces),
          Recv4TransportFields.spec {
            accepted := hacc
            protocol_eq := rfl
            protocol_ne_icmp := hp1v
            upper := by simp [hostOf, RfcFormIpReading.ipHostOf, hp1v]
            dest_spec := spec_d
            interfaces := ifaces
            spec_dest := hsp_d
            interface_addresses := hif_d
            received := rfl },
          ⟨v4Protocol (wire unit.val), received4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) spec_d ifaces, rfl, hrdg⟩⟩ }⟩

end NativeLowMtuV4FragHeldSpec

end StackGlue.Poll
