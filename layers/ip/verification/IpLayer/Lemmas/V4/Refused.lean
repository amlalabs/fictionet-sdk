import IpLayer.Lemmas.Send.OwedFrame
import IpLayer.Lemmas.V4.Deliver.Answer4OfErrorKind
import IpLayer.Lemmas.SpecFields.HostRules
import IpLayer.Lemmas.SpecFields.Ipv4Codec
import IpLayer.Lemmas.SpecFields.Deliver4
import IpLayer.Lemmas.SpecFields.Recv4
import IpLayer.Lemmas.SpecFields.WireSpec
import IpLayer.Lemmas.SpecFields.MaySend
import IpLayer.Lemmas.SpecFields.Icmp4Error
import IpLayer.Effect.Constants

/-! # IP layer proofs: V4 Refused

This file: `datagram4_header_eq`, `mayReport4Bool`, `mayReport4Bool_elim`, `v4_held_spec`, `v4_time_exceeded_witness`, `v4_expirable_of_zero`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-! ## `v4.refused` refinement (100% unconditional, zero `Refused4Ok`) -/

/-- What `datagram4 w` (the datagram cut to its total length) keeps of `w`. -/
structure Datagram4HeaderEq (w : List UInt8) : Prop where
  length_eq : (datagram4 w).length = v4TotalLength w
  well_formed : WellFormed4 (datagram4 w)
  clean : Clean4 w → Clean4 (datagram4 w)
  header_len : v4HeaderLen (datagram4 w) = v4HeaderLen w
  total_len : v4TotalLength (datagram4 w) = v4TotalLength w
  protocol : v4Protocol (datagram4 w) = v4Protocol w
  fragment_offset : v4FragmentOffset (datagram4 w) = v4FragmentOffset w
  src : v4Src (datagram4 w) = v4Src w
  dst : v4Dst (datagram4 w) = v4Dst w
  source_bytes : source4 (datagram4 w) = source4 w
  destination_bytes : destination4 (datagram4 w) = destination4 w

theorem datagram4_header_eq (w : List UInt8) (hw : WellFormed4 w) :
    Datagram4HeaderEq w := by
  have hwf := hw.fields
  have htl_le : v4TotalLength w ≤ w.length := hwf.total_le_len
  have hhl_le : v4HeaderLen w ≤ v4TotalLength w := hwf.header_le_total
  have h20 : 20 ≤ v4TotalLength w := by have := hwf.ihl_ge_5; unfold v4HeaderLen at hhl_le; omega
  have hlen_d : (datagram4 w).length = v4TotalLength w := by unfold datagram4; simp [htl_le]
  have hba : ∀ i < 20, byteAt (datagram4 w) i = byteAt w i := fun i hi => by
    unfold datagram4 byteAt; simp [show i < v4TotalLength w by omega]
  have hihl : v4Ihl (datagram4 w) = v4Ihl w := by unfold v4Ihl; rw [hba 0 (by omega)]
  have hhl : v4HeaderLen (datagram4 w) = v4HeaderLen w := by unfold v4HeaderLen; rw [hihl]
  have htl : v4TotalLength (datagram4 w) = v4TotalLength w := by
    unfold v4TotalLength be16 beNat
    simp [List.range_succ, hba 2 (by omega), hba 3 (by omega)]
  have hpr : v4Protocol (datagram4 w) = v4Protocol w := by unfold v4Protocol; rw [hba 9 (by omega)]
  have hfo : v4FragmentOffset (datagram4 w) = v4FragmentOffset w := by
    unfold v4FragmentOffset be16 beNat
    simp [List.range_succ, hba 6 (by omega), hba 7 (by omega)]
  have hsrc : v4Src (datagram4 w) = v4Src w := by
    unfold v4Src be32 beNat
    simp [List.range_succ, hba 12 (by omega), hba 13 (by omega), hba 14 (by omega), hba 15 (by omega)]
  have hdst : v4Dst (datagram4 w) = v4Dst w := by
    unfold v4Dst be32 beNat
    simp [List.range_succ, hba 16 (by omega), hba 17 (by omega), hba 18 (by omega), hba 19 (by omega)]
  have hhdr : header4 (datagram4 w) = header4 w := by
    unfold header4; rw [hihl]; unfold datagram4; unfold v4HeaderLen at hhl_le
    rw [List.take_take, Nat.min_eq_left hhl_le]
  have hsrc4 : source4 (datagram4 w) = source4 w := by
    unfold source4 datagram4 slice; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hdst4 : destination4 (datagram4 w) = destination4 w := by
    unfold destination4 datagram4 slice; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hwf_d : WellFormed4 (datagram4 w) := WellFormed4Fields.spec {
    len_ge_20 := by rw [hlen_d]; exact h20
    version_4 := by rw [hba 0 (by omega)]; exact hwf.version_4
    ihl_ge_5 := by rw [hihl]; exact hwf.ihl_ge_5
    header_le_total := by rw [hihl, htl]; exact hwf.header_le_total
    total_le_len := by rw [htl, hlen_d]
    checksum_ok := by rw [hhdr]; exact hwf.checksum_ok }
  have hcl_d : Clean4 w → Clean4 (datagram4 w) := by
    intro hc; unfold Clean4 optionsFault4 routeOpen4 at hc ⊢; rw [hhdr]; exact hc
  exact {
    length_eq := hlen_d, well_formed := hwf_d, clean := hcl_d, header_len := hhl,
    total_len := htl, protocol := hpr, fragment_offset := hfo, src := hsrc, dst := hdst,
    source_bytes := hsrc4, destination_bytes := hdst4 }

def mayReport4Bool (a : v4.Cast4) (l : fictionet_interface_packets.LinkCast) (u v : U32) : Bool :=
  (match a with | .Ours => true | _ => false) &&
  (match l with | .Unicast => true | _ => false) &&
  (u != 0#u32) && (v != 15#u32)

theorem mayReport4Bool_elim (a : v4.Cast4) (l : fictionet_interface_packets.LinkCast) (u v : U32)
    (h : mayReport4Bool a l u v = true) :
    a = .Ours ∧ l ≠ .Broadcast ∧ u ≠ 0#u32 ∧ v ≠ 15#u32 := by
  unfold mayReport4Bool at h
  cases a <;> cases l <;>
    simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, Bool.and_eq_true,
      bne_iff_ne] at h
  all_goals first | exact ⟨rfl, (fun e => by cases e), h.1, h.2⟩ | cases h

/-! ## `v4.held` and `v4.timed_out` specs (for IPv4 reassembly and `Ip.expire`) -/

/-- What `v4.held` hands up as `u` for a whole IPv4 datagram `unit` that it hands
to ICMP's error delivery. -/
structure V4HeldIcmpError
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (cast : fictionet_interface_packets.LinkCast) (unit : Slice U8)
    (u : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))) : Prop where
  protocol_icmp : v4Protocol (wire unit.val) = 1
  accepted : IcmpAccepted4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast)
  error : ∃ out, RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) out ∧
              (∃ pr e, out = .error pr e ∧ ReadUp4 u (.upward (.error pr e))) ∧
              ∀ t st, ∃ act, Answer4 (hostOf c e4 e6 g4 g6) ipChoices t st (wire unit.val) (castOf cast) act [] st

/-- What `v4.held` hands up as `u` for a whole IPv4 datagram `unit` it delivers. -/
structure V4HeldDelivered
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (cast : fictionet_interface_packets.LinkCast) (unit : Slice U8)
    (u : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))) : Prop where
  well_formed : WellFormed4 (wire unit.val)
  clean : Clean4 (wire unit.val)
  addressed : Addressed4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast)
  datagram : (∀ pr' dg', u = .Upward (.Transport pr' dg') →
            wire dg'.packet.val = datagram4 (wire unit.val) ∧ dg'.link = cast)
  handed_up : ((v4Protocol (wire unit.val) ≠ 1 ∧
            ∃ out, Recv4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) out ∧
              (∃ pr d, out = .transport pr d ∧ ReadUp4 u (.upward (.transport pr d)))) ∨
           V4HeldIcmpError c e4 e6 g4 g6 cast unit u)

/-- Exact specification of `v4.held` on a whole (rejoined) IPv4 datagram `unit`:
returns `some u` with `Recv4` (non-ICMP) or `RecvIcmp4 + Answer4` (ICMP error),
or `none` when not destined for a transport. -/
theorem v4_held_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hcfg : host.config = c) (hok : ConfigOk c e4 e6 g4 g6)
    (none4 : ∀ a, v4.Host.any_ip_ours4 mem host a = ok false)
    (s4 : Slice Cidr4) (hs4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (hs4le : host.v4_len.val ≤ s4.length) (hs4eq : s4.val.take host.v4_len.val = e4)
    (hg4le : host.groups4_len.val ≤ 8) (hg4eq : host.groups4.val.take host.groups4_len.val = g4)
    (cast : fictionet_interface_packets.LinkCast) (unit : Slice U8)
    (hwh : Whole4 (wire unit.val)) :
    ∃ ou, v4.held mem host cast unit = ok ou ∧
      match ou with
      | some u => V4HeldDelivered c e4 e6 g4 g6 cast unit u
      | none =>
          (¬ Accepted4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast)) ∨
          (v4Protocol (wire unit.val) = 1 ∧
            RecvIcmp4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) .none) := by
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
    obtain ⟨ac, hac, hac_eq⟩ := ok_of_spec
      (addressed4_spec mem c e4 e6 g4 g6 hok host s4 hs4 hs4le hs4eq hg4le hg4eq
        none4 (by rw [hcfg]) h.source h.destination cast)
    have haddr_iff := addressed4_iff_spec c e4 e6 g4 g6 hok (wire unit.val) hwf.1 h.source h.destination hsrc hdst cast
    rw [← hac_eq] at haddr_iff
    obtain ⟨hne_not, hours, hbc, _⟩ := haddr_iff
    by_cases hac_not : ac = .Not
    · exact ⟨none, by unfold v4.held; rw [hot, bind_ok]; dsimp only; rw [hac, bind_ok]; simp [hac_not],
        Or.inl (fun hacc => hne_not.mpr hacc.2.2.1 hac_not)⟩
    have hac_acq : ac ≠ .Acquiring := by
      rw [hac_eq]; split_ifs <;> cases cast <;> nofun
    have haddr : Addressed4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) := hne_not.mp hac_not
    have hacc : Accepted4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) := ⟨hwf, hwh, haddr, hclean⟩
    have hicmp_n : v4.ICMP = 1#u8 := IpEffect.v4_ICMP_eq
    by_cases hp1 : h.protocol = 1#u8
    · have hp1v : v4Protocol (wire unit.val) = 1 := by rw [← hpr, hp1]; rfl
      have hlen : (wire unit.val).length = unit.length := by simp [Slice.length]
      have hhl_tl : h.header_len.val ≤ h.total_len.val := by rw [hhl, htl]; exact (hwf.fields).header_le_total
      have htl_le : h.total_len.val ≤ unit.length := by rw [htl, ← hlen]; exact (hwf.fields).total_le_len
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
          (quoted_spec mem c e4 e6 g4 g6 hok host h
            { cast := ac, link := cast } unit (fun _ => ⟨s4, hs4, hs4le, hs4eq⟩) (wire unit.val) rfl hwf hhl htl httl hsrc hdst
            h8 hac_not haddr hours hbc)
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
          have hsp_e := hqu.spec_dest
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
              error := ⟨_, hri_err, ⟨pr, _, rfl, hrup⟩, fun t st =>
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
        rw [htl, hlen]; exact (hwf.fields).total_le_len
      obtain ⟨pkt, hpkt_op, hpkt_eq, _⟩ := ok_of_spec (show
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) unit
            { «end» := h.total_len } ⦃ sl => sl.val = unit.val.slice 0 h.total_len.val ∧ sl.length = h.total_len.val ⦄ by
        step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
      have hpkt_w : wire pkt.val = datagram4 (wire unit.val) := by
        rw [hpkt_eq, htl]; unfold datagram4; simp [List.slice, wire_take]
      obtain ⟨dg, hdgp⟩ :=
        datagram_spec mem c e4 e6 g4 g6 hok host s4 hs4 hs4le hs4eq h ac cast pkt
          (wire unit.val) hwf hwh hp1v hpkt_w hhl htl hsrc hdst htk.tos_eq hac_not hac_acq haddr hours hbc
      have hdg := hdgp.run
      have hdg_pkt := hdgp.packet_eq
      have hdg_link := hdgp.link_eq
      obtain ⟨spec_d, ifaces, hrecv⟩ := hdgp.received
      have hsp_d := hrecv.spec_dest
      have hif_d := hrecv.interface_addresses
      have hrdg := hrecv.read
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
          (received4 (hostOf c e4 e6 g4 g6) (wire unit.val) (castOf cast) spec_d ifaces), ?_, ?_⟩ }⟩
      · exact Recv4TransportFields.spec {
          accepted := hacc
          protocol_eq := rfl
          protocol_ne_icmp := hp1v
          upper := by simp [hostOf, RfcFormIpReading.ipHostOf, hp1v]
          dest_spec := spec_d
          interfaces := ifaces
          spec_dest := hsp_d
          interface_addresses := hif_d
          received := rfl }
      · have hup : ReadUp4 (.Upward (.Transport h.protocol dg))
            (.upward (.transport (v4Protocol (wire unit.val)) _)) := ⟨hpr, hrdg⟩
        exact ⟨v4Protocol (wire unit.val), _, rfl, hup⟩

/-- The ICMPv4 Time Exceeded (code 1) datagram `out`, encoded as `bout`, from `src` to `dst`
with hop limit `ttl`, quoting `quote`. -/
structure TimeExceeded4Out (src dst : U32) (ttl : U8) (quote : Bytes) (out : Ipv4Datagram)
    (bout : Bytes) : Prop where
  encodes : Ipv4Encodes out bout
  whole : Ipv4Whole out
  header_ihl : out.header.ihl.toNat = 5
  header_total_length : out.header.totalLength.toNat = 28 + quote.length
  header_tos : out.header.tos.toNat = 0
  header_df : out.header.df = true
  header_mf : out.header.mf = false
  header_fragment_offset : out.header.fragmentOffset.toNat = 0
  header_ttl : out.header.ttl.toNat = ttl.val
  header_protocol : out.header.protocol.toNat = 1
  header_src : out.header.src = src.bv
  header_dst : out.header.dst = dst.bv
  bytes_length : bout.length = 28 + quote.length
  meaning : ipv4Meaning bout false true = some out
  icmp : Icmp4Encodes (.timeExceeded 1 quote) out.payload
  version : v4Version bout = 4
  source_bytes : source4 bout = natBytes 4 src.val
  destination_bytes : destination4 bout = natBytes 4 dst.val
  tos_byte : v4Tos bout = 0

/-- Pure ICMPv4 Time Exceeded (code 1) datagram witness for `v4_expirable_of_zero`
(used in `IpInv.reasmV4Ok` for unconditional `Recoverable`). -/
theorem v4_time_exceeded_witness (src dst : U32) (ttl : U8) (quote : Bytes)
    (hq_len : 20 ≤ quote.length ∧ quote.length ≤ 68)
    (hq_v4 : v4Version quote = 4) (hq_ihl : v4Ihl quote ≥ 5) (hq_hl : quote.length ≥ v4HeaderLen quote) :
    ∃ (out : Ipv4Datagram) (bout : Bytes), TimeExceeded4Out src dst ttl quote out bout := by
  let raw : List U8 :=
    [11#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] ++ quote.map (fun b => (⟨b.toBitVec⟩ : U8))
  let csum : Nat := Wire.internetChecksum raw
  let m : List U8 :=
    [11#u8, 1#u8, Wire.byte (csum / 256), Wire.byte csum, 0#u8, 0#u8, 0#u8, 0#u8] ++
    quote.map (fun b => (⟨b.toBitVec⟩ : U8))
  have hmlen : m.length = 8 + quote.length := by dsimp only [m]; simp; omega
  have hdrop8 : (wire m).drop 8 = quote := by
    let hd8 : List U8 := [11#u8, 1#u8, Wire.byte (csum / 256), Wire.byte csum, 0#u8, 0#u8, 0#u8, 0#u8]
    have hhd_len : (wire hd8).length = 8 := by simp [hd8, wire]
    have h1 : wire m = wire hd8 ++ quote.map (fun b => UInt8.ofBitVec b.toBitVec) := by
      dsimp only [m, hd8]; simp only [wire, List.map_cons, List.map_nil, List.map_map,
        List.cons_append, List.nil_append]; rfl
    rw [h1, ← hhd_len, List.drop_left]
    exact List.map_id quote
  have hlen : (wire m).length = 8 + quote.length := by dsimp only [m]; simp [wire]; omega
  have hb0 : byteAt (wire m) 0 = 11 := rfl
  have hb1 : byteAt (wire m) 1 = 1 := rfl
  have hraw_eq : overwrite (wire m) 2 [0, 0] = wire raw := by simp [overwrite, m, raw, wire]
  have htoW : toWire (wire raw) = raw := by
    change toWire (IpCodecWire.octets raw) = raw; exact IpCodecWire.toWire_octets raw
  have hwith : withChecksum (wire m) 2 = wire m := by
    unfold withChecksum
    rw [hraw_eq]; dsimp only; rw [htoW]
    have hnat2 : natBytes 2 csum = [UInt8.ofBitVec (Wire.byte (csum / 256)).bv, UInt8.ofBitVec (Wire.byte csum).bv] := by
      have hlt : csum < 65536 := by unfold csum Wire.internetChecksum; have := Wire.foldCarries_lt (Wire.onesSum raw); omega
      unfold natBytes; rw [show List.range 2 = [0, 1] from rfl]
      simp only [List.map_cons, List.map_nil]
      congr 1
      · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (UInt8.ofNat _).toNat = (UInt8.ofBitVec _).toNat
        simp only [Nat.reduceSub, Nat.pow_one, UInt8.toNat_ofNat', UInt8.toNat_ofBitVec, UScalar.bv_toNat, Wire.byte_val]
        omega
      · congr 1; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (UInt8.ofNat _).toNat = (UInt8.ofBitVec _).toNat
        simp only [Nat.reduceSub, Nat.pow_zero, Nat.div_one, UInt8.toNat_ofNat', UInt8.toNat_ofBitVec, UScalar.bv_toNat, Wire.byte_val]
        omega
    rw [show Wire.internetChecksum raw = csum from rfl, hnat2]
    simp [overwrite, m, raw, wire]
  have hcv : ChecksumVerifies (wire m) :=
    IcmpWrite.checksum_verifies_of_withChecksum (wire m) 2 rfl (by omega) hwith.symm
  have hnoerr : ∀ e, ¬ Icmp4HasError (wire m) e := by
    intro e he
    cases e with
    | truncated =>
      unfold Icmp4HasError icmpType at he; rw [hb0, hlen] at he
      rw [show icmp4MinLength 11 = 8 by decide] at he
      omega
    | badChecksum => exact he.2 hcv
    | trailingOctets => unfold Icmp4HasError icmp4FixedLength icmpType at he; rw [hb0] at he; simp at he
    | undefinedCode => unfold Icmp4HasError icmp4CodeZeroTypes icmpType at he; rw [hb0] at he; simp at he
    | shortQuote =>
      unfold Icmp4HasError icmpType at he
      rw [hb0, hdrop8] at he
      simp only [show ¬ (11 = 12 ∧ icmpCode (wire m) = 0 ∧ byteAt (wire m) 4 = 0 ∧ v4Ihl quote = 4) by omega, ↓reduceIte] at he
      omega
  have hmean : icmp4Meaning (wire m) = some (.timeExceeded 1 quote) := by
    unfold icmp4Meaning icmpType icmpCode; dsimp only
    rw [hb0, hb1, hdrop8, show icmp4MinLength 11 = 8 by decide]
    simp only [show ¬ (wire m).length < 8 by omega, ↓reduceIte]; rfl
  have hunused : ∀ k ∈ icmp4UnusedOctets (icmpType (wire m)) (icmpCode (wire m)), byteAt (wire m) k = 0 := by
    intro k hk
    have : icmp4UnusedOctets (icmpType (wire m)) (icmpCode (wire m)) = [4, 5, 6, 7] := by
      unfold icmp4UnusedOctets icmpType icmpCode; rw [hb0, hb1]; rfl
    rw [this] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> rfl
  have hicmp_enc : Icmp4Encodes (.timeExceeded 1 quote) (wire m) := Icmp4EncodesFields.spec {
    no_error := hnoerr
    meaning := hmean
    checksummed := hwith.symm
    unused_zero := hunused
    quote_ok := ⟨hq_len.1, hq_v4, hq_ihl, hq_hl⟩
    code_known := show (1 : BitVec 8).toNat ≤ 1 by decide }
  let tot : Nat := 28 + quote.length
  let s : List U8 := (core.num.U32.to_be_bytes src).val
  let dd : List U8 := (core.num.U32.to_be_bytes dst).val
  let H := Ipv4Encode.hdrList 69#u8 0#u8 (Wire.byte (tot / 256)) (Wire.byte tot)
      0#u8 0#u8 64#u8 0#u8 ttl 1#u8 0#u8 0#u8 s dd []
  let hcsum : Nat := Wire.internetChecksum H
  have hhcsum_lt : hcsum < 65536 := by unfold hcsum Wire.internetChecksum; have := Wire.foldCarries_lt (Wire.onesSum H); omega
  let bout : Bytes := wire (Ipv4Encode.hdrList 69#u8 0#u8 (Wire.byte (tot / 256)) (Wire.byte tot)
      0#u8 0#u8 64#u8 0#u8 ttl 1#u8 (Wire.byte (hcsum / 256)) (Wire.byte hcsum) s dd []) ++ wire m
  obtain ⟨d, hef⟩ :=
    Ipv4Encode.encodes_of_fields 69#u8 0#u8 (Wire.byte (tot / 256)) (Wire.byte tot)
      0#u8 0#u8 64#u8 0#u8 ttl 1#u8 (Wire.byte (hcsum / 256)) (Wire.byte hcsum) s dd []
      (wire m) true false 0 (by simp [s]) (by simp [dd]) (by simp) (by simp) (by decide)
      (by simp only [Wire.byte_val, wire_length, hmlen, List.length_nil, Nat.add_zero]; dsimp only [tot]; omega)
      (by decide) (by omega) (fun h => by cases h)
      (by simp only [Wire.byte_val]; change (hcsum / 256) % 256 * 256 + hcsum % 256 = hcsum; omega)
      (by simp [frameIpv4Options]) (by intro k hk; simp [frameIpv4Options] at hk)
      (by simp [frameIpv4Options, Ipv4Options.walkOk])
  have henc := hef.encodes
  have htos := hef.tos_eq
  have hdf := hef.df_eq
  have hmf := hef.mf_eq
  have hfo := hef.offset_eq
  have httl := hef.ttl_eq
  have hpr := hef.protocol_eq
  have hsrc := hef.src_eq
  have hdst := hef.dst_eq
  have hpay := hef.payload_eq
  have hbe_s : beNat (wire s) 0 4 = src.val := by
    simp only [s, u32_to_be_bytes_wire, beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt src)
  have hbe_d : beNat (wire dd) 0 4 = dst.val := by
    simp only [dd, u32_to_be_bytes_wire, beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt dst)
  have hmf_f := Ipv4Write.meaning_fields (henc.fields).meaning
  have hihl5 : d.header.ihl.toNat = 5 := by
    rw [hmf_f.1, BitVec.toNat_ofNat]
    have : v4Ihl bout = 5 := by unfold v4Ihl bout; simp [Ipv4Encode.hdrList, byteAt, wire]; decide
    change v4Ihl bout % 2 ^ 4 = 5
    rw [this]
  have hblen : bout.length = 28 + quote.length := by
    simp only [bout, List.length_append, wire_length, Ipv4Encode.hdrList, List.length_cons, List.length_nil,
      show s.length = 4 by simp [s], show dd.length = 4 by simp [dd], hmlen]
    omega
  have htl_eq : d.header.totalLength.toNat = 28 + quote.length := by
    rw [hmf_f.2.1, BitVec.toNat_ofNat]
    change v4TotalLength bout % 2 ^ 16 = 28 + quote.length
    have h1 : v4TotalLength bout = bout.length := (henc.fields).length_eq.symm
    rw [h1, hblen]
    exact Nat.mod_eq_of_lt (by omega)
  have hmean_ft : ipv4Meaning bout false true = some d := by
    have hmean_t : ipv4Meaning bout true = some d := (henc.fields).meaning
    have hopt_nil : slice bout 20 (v4HeaderLen bout - 20) = [] := by
      have : v4HeaderLen bout = 20 := by
        unfold v4HeaderLen v4Ihl bout; simp [Ipv4Encode.hdrList, byteAt, wire]; decide
      rw [this]; unfold slice; simp
    unfold ipv4Meaning at hmean_t ⊢; dsimp only at hmean_t ⊢
    rw [hopt_nil] at hmean_t ⊢
    simpa [frameIpv4Options, interpretAll] using hmean_t
  have hv4_b : v4Version bout = 4 := by
    unfold v4Version bout; simp [Ipv4Encode.hdrList, byteAt, wire]; decide
  have htos_b : v4Tos bout = 0 := by
    unfold v4Tos bout; simp [Ipv4Encode.hdrList, byteAt, wire]
  have hsrc_b : source4 bout = natBytes 4 src.val := by
    unfold source4 slice bout
    simp only [Ipv4Encode.hdrList, List.cons_append, List.nil_append, wire, List.map_append, List.map_cons, List.append_assoc]
    rw [List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons,
        List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons,
        List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_zero]
    have h4 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) s).length = 4 := by simp [s]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    exact u32_to_be_bytes_wire src
  have hdst_b : destination4 bout = natBytes 4 dst.val := by
    unfold destination4 slice bout
    simp only [Ipv4Encode.hdrList, List.cons_append, List.nil_append, wire, List.map_append, List.map_cons, List.append_assoc]
    rw [List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons,
        List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons,
        List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons, List.drop_succ_cons]
    have h4 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) s).length = 4 := by simp [s]
    have h4' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) dd).length = 4 := by simp [dd]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, h4, show (4 : Nat) - 4 = 0 from rfl, List.drop_zero]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    exact u32_to_be_bytes_wire dst
  exact ⟨d, bout, {
    encodes := henc, whole := ⟨hfo, hmf⟩, header_ihl := hihl5,
    header_total_length := htl_eq, header_tos := htos, header_df := hdf, header_mf := hmf,
    header_fragment_offset := hfo, header_ttl := httl, header_protocol := hpr,
    header_src := BitVec.eq_of_toNat_eq (by rw [hsrc]; change beNat (wire s) 0 4 = src.val; exact hbe_s),
    header_dst := BitVec.eq_of_toNat_eq (by rw [hdst]; change beNat (wire dd) 0 4 = dst.val; exact hbe_d),
    bytes_length := hblen, meaning := hmean_ft, icmp := by rw [hpay]; exact hicmp_enc,
    version := hv4_b, source_bytes := hsrc_b, destination_bytes := hdst_b, tos_byte := htos_b }⟩

/-- What `v4_expirable_of_zero` needs of an IPv4 reassembly's offset-zero fragment `z`
of the datagram from `src` to `dst` with protocol `prot`. -/
structure ZeroExpirable4
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (src dst : U32) (prot : U8) (z : FictionetSpec.Ip.Host.Zero) : Prop where
  header_take : z.invoking.take (v4HeaderLen z.invoking) = z.header
  trusted : V4HeaderTrusted z.invoking
  fragment_offset_zero : v4FragmentOffset z.invoking = 0
  more_fragments : v4MF z.invoking = true
  header_ge_20 : 20 ≤ v4HeaderLen z.invoking
  header_le_60 : v4HeaderLen z.invoking ≤ 60
  total_eq_length : v4TotalLength z.invoking = z.invoking.length
  source_eq : source4 z.invoking = natBytes 4 src.val
  destination_eq : destination4 z.invoking = natBytes 4 dst.val
  destined : destined4 (hostOf c e4 e6 g4 g6) (destination4 z.invoking) = true
  protocol_eq : v4Protocol z.invoking = prot.val

/-- Unconditional `V4ExpirableWith` witness for any IPv4 reassembly entry whose
offset-zero fragment (if present) satisfies `SlotMatches` (proving `IpInv.reasmV4Ok`). -/
theorem v4_expirable_of_zero
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6)
    (r : FictionetSpec.Ip.Host.Reassembly) (src dst : U32) (prot : U8)
    (hz_inv : ∀ z, r.zero = some z → ZeroExpirable4 c e4 e6 g4 g6 src dst prot z)
    (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths) (hp : PathsInv c redir st)
    (hru : RedirUsable e4 c redir) :
    IpLayerReassemble.V4ExpirableWith (hostOf c e4 e6 g4 g6) st (OwedFrameOk c e4 e6 g4 g6 redir) r := by
  cases hz : r.zero with
  | none => exact Or.inl (Or.inl hz)
  | some z =>
    cases hab : r.abandoned with
    | true => exact Or.inl (Or.inr (Or.inl hab))
    | false =>
      have hmtu := hostOf_mtu4_ge_576 hok
      have hzi := hz_inv z hz
      have htake := hzi.header_take
      have htrust := (hzi.trusted).fields
      have hfo0 := hzi.fragment_offset_zero
      have hmf1 := hzi.more_fragments
      have hsrc4 := hzi.source_eq
      have hdst4 := hzi.destination_eq
      have hhl20 := hzi.header_ge_20
      have hhl60 := hzi.header_le_60
      have htl_len := hzi.total_eq_length
      have hdst4_hdr : destination4 z.header = natBytes 4 dst.val := by
        rw [← htake]; unfold destination4 slice
        have : (z.invoking.take (v4HeaderLen z.invoking)).drop 16 = (z.invoking.drop 16).take (v4HeaderLen z.invoking - 16) := by
          rw [List.drop_take]
        rw [this, List.take_take, Nat.min_eq_left (by omega)]
        exact hdst4
      by_cases hsupp : Icmp4ErrorSuppressed false
          (fun a => (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 a.toNat) = true)
          ⟨z.invoking, if z.linkGroup then .broadcast else .unicast, broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 z.header)⟩
      · exact Or.inl (Or.inr (Or.inr ⟨z, hz, Or.inl (Or.inl hsupp)⟩))
      by_cases own : (hostOf c e4 e6 g4 g6).rejectOwnSource4 = true ∧
          (hostOf c e4 e6 g4 g6).local4 (source4 z.invoking) = true
      · exact Or.inl (Or.inr (Or.inr ⟨z, hz, Or.inl (Or.inr own)⟩))
      by_cases hdir_d : (hostAddresses (hostOf c e4 e6 g4 g6)).directedBroadcast (addr4 (destination4 z.header))
      · exact Or.inl (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inl hdir_d)⟩))
      by_cases habout : zeroNoErrorAbout4 z
      · exact Or.inl (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inr (Or.inl habout))⟩))
      have hsrc_bv : BitVec.ofNat 32 (v4Src z.invoking) = src.bv := by
        have := congrArg addr4 hsrc4; rw [addr4_natBytes] at this
        unfold addr4 source4 at this; rw [beNat_slice4] at this; exact this
      have hdst_bv : BitVec.ofNat 32 (v4Dst z.invoking) = dst.bv := by
        have := congrArg addr4 hdst4; rw [addr4_natBytes] at this
        unfold addr4 destination4 at this; rw [beNat_slice4] at this; exact this
      by_cases hroute : ∃ (e : Cidr4) (nh : U32), e ∈ e4 ∧ hop4For c e4 redir e.address src 0#u8 = some nh
      · obtain ⟨e_src, nh, he_mem, hhop⟩ := hroute
        have hloc_s : IsLocal4 e4 e_src.address := ⟨e_src, he_mem, rfl⟩
        let quote := z.invoking.take (v4HeaderLen z.invoking + 8)
        have hq_len : 20 ≤ quote.length ∧ quote.length ≤ 68 := by
          simp only [quote, List.length_take]; have := htrust.len_ge_header; omega
        have hq_v4 : v4Version quote = 4 := by
          unfold v4Version quote byteAt; simp [show 0 < v4HeaderLen z.invoking + 8 by omega]; exact htrust.version_4
        have hq_ihl : v4Ihl quote ≥ 5 := by
          unfold v4Ihl quote byteAt; simp [show 0 < v4HeaderLen z.invoking + 8 by omega]; exact htrust.ihl_ge_5
        have hq_hl : quote.length ≥ v4HeaderLen quote := by
          have hihl_q : v4Ihl quote = v4Ihl z.invoking := by
            unfold v4Ihl quote byteAt; simp [show 0 < v4HeaderLen z.invoking + 8 by omega]
          unfold v4HeaderLen; rw [hihl_q]
          simp only [quote, List.length_take]
          have := htrust.len_ge_header; unfold v4HeaderLen at *; omega
        obtain ⟨out, bout, hte⟩ :=
          v4_time_exceeded_witness e_src.address src c.hop_limit quote hq_len hq_v4 hq_ihl hq_hl
        have henc := hte.encodes
        have hwh_o := hte.whole
        have hihl_o := hte.header_ihl
        have htl_o := hte.header_total_length
        have htos_o := hte.header_tos
        have hdf_o := hte.header_df
        have hmf_o := hte.header_mf
        have hfo_o := hte.header_fragment_offset
        have httl_o := hte.header_ttl
        have hpr_o := hte.header_protocol
        have hsrc_o := hte.header_src
        have hdst_o := hte.header_dst
        have hblen := hte.bytes_length
        have hmean_o := hte.meaning
        have hx_o := hte.icmp
        have hv4_b := hte.version
        have hsrc4_b := hte.source_bytes
        have hdst4_b := hte.destination_bytes
        have htos_v := hte.tos_byte
        let f : StackBoundary.Frame := ⟨natBytes 4 nh.val, bout, 0⟩
        have hfh_all : ∀ st', PathsInv c redir st' →
            FirstHop (hostOf c e4 e6 g4 g6) st' (Whole.key4 bout) f.nextHop ∧
            ∃ st'', CacheAfterSend (hostOf c e4 e6 g4 g6) st' (Whole.key4 bout) f.nextHop st'' ∧ PathsInv c redir st'' := by
          intro st' hp'
          have hk_b : Whole.key4 bout = ⟨false, natBytes 4 e_src.address.val, natBytes 4 src.val, 0⟩ := by
            unfold Whole.key4; rw [hsrc4_b, hdst4_b, htos_v]
          rw [hk_b]
          have hfh := firstHop4_of_hop4For c e4 e6 g4 g6 redir st' hp' e_src.address src 0#u8
          rw [hhop] at hfh; exact hfh
        have hnot6 : decide (bout.length ≥ 40 ∧ byteAt bout 0 / 16 = 6) = false := by
          have hv4 : byteAt bout 0 / 16 = 4 := hv4_b
          simp [hv4]
        have hok_f : OwedFrameOk c e4 e6 g4 g6 redir f := by
          unfold OwedFrameOk; simp only [f, hnot6, Bool.false_eq_true, ↓reduceIte]
          exact ⟨by omega, trivial, fun _ => ⟨⟨out, hmean_o, hdf_o, hmf_o, hfo_o⟩, hv4_b, clean4_of_first (first_octet hmean_o hv4_b hihl_o),
            owedHeader4_of hmean_o hv4_b hihl_o hdf_o⟩, hfh_all⟩
        obtain ⟨hnb_s, hlt14_s, hne0_s, hne127_s⟩ := local4_facts c e4 e6 g4 g6 hok e_src.address hloc_s
        have hsrc_ok : ¬ v4IsThisNetwork src.bv ∧ ¬ v4IsLoopback src.bv := by
          constructor
          · intro h0; apply hsupp; unfold Icmp4ErrorSuppressed Icmp4ErrorForbidden
            left; right; right; right; right; right; right; right; left; rw [hsrc_bv]; exact h0
          · intro h127; apply hsupp; unfold Icmp4ErrorSuppressed Icmp4ErrorForbidden
            left; right; right; right; right; right; right; right; right; left; rw [hsrc_bv]; exact h127
        have hown_src : (hostAddresses (hostOf c e4 e6 g4 g6)).ownAddress out.header.src := by
          rw [hsrc_o]; show (hostOf c e4 e6 g4 g6).local4 (natBytes 4 e_src.address.val) = true
          rw [local4_hostOf_iff]; exact hloc_s
        have hown_src_f : MaySendOwnSourceFields (hostAddresses (hostOf c e4 e6 g4 g6)) out.header.src := {
          own := hown_src
          not_this_network := by
            unfold v4IsThisNetwork; rw [hsrc_o]; change ¬ e_src.address.val / 2 ^ 24 = 0; omega
          not_limited_broadcast := by
            unfold v4IsLimitedBroadcast; rw [hsrc_o]; intro e; exact hnb_s (Or.inl (by simpa using e))
          not_directed_broadcast := by
            rw [hsrc_o]; show ¬ (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 e_src.address.val) = true
            rw [broadcast4_hostOf_iff]; intro h1; exact hnb_s (Or.inr (Or.inr h1))
          not_multicast := by
            unfold v4IsMulticast; rw [hsrc_o]; change ¬ e_src.address.val / 2 ^ 28 = 14; omega }
        have hmay_send : Ipv4HostMaySend (hostAddresses (hostOf c e4 e6 g4 g6)) false true false out :=
          Ipv4HostMaySendFields.spec {
            ttl_ne := by rw [httl_o]; have := hok.hop_limit_pos; omega
            source_ok := Or.inl hown_src_f.spec
            dest_not_this_network := by rw [hdst_o]; exact hsrc_ok.1
            loopback_off_network := fun _ => ⟨by unfold v4IsLoopback; rw [hsrc_o]; change ¬ e_src.address.val / 2 ^ 24 = 127; omega,
              by rw [hdst_o]; exact hsrc_ok.2⟩
            link_broadcast_ok := fun h => by cases h }
        have hndir_dst : ¬ (hostAddresses (hostOf c e4 e6 g4 g6)).directedBroadcast (BitVec.ofNat 32 (v4Dst z.invoking)) := by
          rw [hdst_bv]; rw [hdst4_hdr, addr4_natBytes] at hdir_d; exact hdir_d
        have hq_spec : Icmp4Quote z.invoking quote :=
          ⟨List.take_prefix _ _, by simp [quote]⟩
        have herr_resp : Icmp4ErrorResponse (errorContext4 (hostOf c e4 e6 g4 g6) (hostOf c e4 e6 g4 g6).upper4)
            ⟨z.invoking, if z.linkGroup then .broadcast else .unicast, broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 z.header)⟩
            .reassemblyTimeout out (.timeExceeded 1 quote) := Icmp4ErrorResponseFields.spec {
            trusted := Or.inl hzi.trusted
            router_short_total := fun h _ => by cases h
            not_suppressed := hsupp
            dst_not_directed_broadcast := hndir_dst
            src_own := hown_src
            may_send := hmay_send
            whole := hwh_o
            encodes := ⟨bout, henc⟩
            protocol_icmp := hpr_o
            dst_eq := by dsimp only; rw [hdst_o, hsrc_bv]
            payload_encodes := hx_o
            error_for := ⟨hfo0, hmf1, quote, rfl⟩
            quote := hq_spec }
        have hcar : Carries4Reply (min (hostOf c e4 e6 g4 g6).mtu4 (st.sendLimit (hostOf c e4 e6 g4 g6) (Whole.key4Datagram out))) out [f] := by
          left; refine ⟨f, rfl, ⟨henc, by rw [htos_o]⟩, ?_⟩
          rw [sendLimit_hostOf]
          simp only [show (Whole.key4Datagram out).ipv6 = false from rfl, Bool.false_eq_true, ↓reduceIte, hostOf, RfcFormIpReading.ipHostOf, min_self]
          dsimp only [f]; omega
        exact Or.inr ⟨[f], z, out, out, .timeExceeded 1 quote, by simp, fun f' hf' => by simp at hf'; subst hf'; exact hok_f,
          hz, hab, habout, .inl rfl, hcar, herr_resp⟩
      · -- No `e ∈ e4` has `hop4For c e4 redir e.address src 0 = some nh` → NO `FirstHop` for ANY `out`!
        refine Or.inl (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inr (Or.inr fun out x herr => ?_))⟩))
        have hown : (hostOf c e4 e6 g4 g6).local4 (natBytes 4 out.header.src.toNat) = true := (herr.fields).src_own
        let hsrc_u : U32 := UScalar.ofNat out.header.src.toNat (by have := out.header.src.isLt; change out.header.src.toNat ≤ 4294967295; omega)
        have hloc_u : IsLocal4 e4 hsrc_u := (local4_hostOf_iff c e4 e6 g4 g6 hsrc_u).mp (by simpa [hsrc_u] using hown)
        obtain ⟨e_src, he_mem, he_addr⟩ := hloc_u
        have hnone_e : hop4For c e4 redir e_src.address src 0#u8 = none := by
          cases hh : hop4For c e4 redir e_src.address src 0#u8 with
          | none => rfl
          | some nh => exact absurd ⟨e_src, nh, he_mem, hh⟩ hroute
        have hdst_o : out.header.dst = BitVec.ofNat 32 (v4Src z.invoking) := (herr.fields).dst_eq
        have hk_eq : Whole.key4Datagram out = ⟨false, natBytes 4 e_src.address.val, natBytes 4 src.val, out.header.tos.toNat⟩ := by
          unfold Whole.key4Datagram; rw [he_addr, hdst_o, hsrc_bv]; simp [hsrc_u]
        rw [hk_eq]
        exact no_firstHop4_any_tos c e4 e6 g4 g6 redir st hp hru e_src.address src 0#u8 hnone_e out.header.tos.toNat

end IpLayerV4
