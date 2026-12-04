import IpLayer.Lemmas.V4.Reasm.Ipv4ReassembledHeaderEq
import IpLayer.Lemmas.V6.Reasm.V6ReassembledStored

/-! # IPv6 reassembly (`v6.held`, `v6.timed_out`, `v6.reassembled`)

This file: `reasmV6Inv_nil`, `reasmV6Inv_append_v4`, `reasmV6Inv_append_v6`, `reasmV6Stored_nil`, `reasmV6Stored_append_v4`, `v6_timed_out_spec`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV6
open scoped Classical

theorem reasmV6Inv_nil (cfg : HostConfig) : ReasmV6Inv cfg [] := reasmV6Entries_nil _

theorem reasmV6Inv_append_v4 {cfg : HostConfig}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    (h : ReasmV6Inv cfg qr) {k : FictionetSpec.Ip.Host.Key} {r : FictionetSpec.Ip.Host.Reassembly}
    (hv4 : ∃ s d p i, k = .v4 s d p i) :
    ReasmV6Inv cfg (qr ++ [(k, r)]) := reasmV6Entries_append_v4 h hv4

theorem reasmV6Inv_append_v6 {cfg : HostConfig}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    (h : ReasmV6Inv cfg qr) {k : FictionetSpec.Ip.Host.Key} {r : FictionetSpec.Ip.Host.Reassembly}
    (hzok : ∀ z, r.zero = some z → V6ZeroOk cfg z)
    (hpos : ∀ f ∈ r.fragments, f.start < f.finish)
    (hkey : ∀ z, r.zero = some z → ∀ source destination ident,
      k = .v6 source destination ident → destination6 z.header = destination) :
    ReasmV6Inv cfg (qr ++ [(k, r)]) := reasmV6Entries_append_v6 h hzok hpos hkey

theorem reasmV6Stored_nil (protocol : FictionetSpec.Ip.Ipv6Config) : ReasmV6Stored protocol [] :=
  reasmV6Entries_nil _

theorem reasmV6Stored_append_v4 {protocol : FictionetSpec.Ip.Ipv6Config}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    (h : ReasmV6Stored protocol qr) {k : FictionetSpec.Ip.Host.Key} {r : FictionetSpec.Ip.Host.Reassembly}
    (hv4 : ∃ s d p i, k = .v4 s d p i) :
    ReasmV6Stored protocol (qr ++ [(k, r)]) := reasmV6Entries_append_v4 h hv4

theorem v6_timed_out_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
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
      (∀ f, owe = some f → f.bytes.length ≤ 1280) :=
  v6_timed_out_stored_spec mem c e4 e6 g4 g6 s q hinv (hostOf c e4 e6 g4 g6) rfl hinv6
    atIdx now hnow_eq hat ss bs hss hbs hvl hgath hhead_pos hv6_sl k r hmem hmatch hexp hunf

#print axioms v6_timed_out_spec

theorem ipv6_rejoin_eq_rebuildEcn6 (cfg : HostConfig) (unit : Slice U8) (field : Usize) (next ecn : U8)
    (hdrRaw body : Bytes) (z : FictionetSpec.Ip.Host.Zero)
    (hunit : wire unit.val = hdrRaw ++ body)
    (hzh : hdrRaw.set field.val (UInt8.ofNat next.val) = z.header)
    (hfield : field.val = z.nextHeaderField)
    (hzok : V6ZeroOk cfg z)
    (hecn : ecn.val < 4)
    (hfit : unit.length - 40 ≤ 65535) :
    ∃ unit1, fictionet_proto_ip.ipv6.rejoin unit field next ecn = ok (true, unit1) ∧
      unit1.length = unit.length ∧
      wire unit1.val = rebuildEcn6 z body ecn.val ∧
      Addressed6 cfg (wire unit1.val) ∧
      v6PayloadLength (wire unit1.val) = unit1.length - 40 := by
  obtain ⟨unit1, run, length, bytes, source, destination, payload⟩ :=
    ipv6_rejoin_eq_rebuildEcn6_static unit field next ecn hdrRaw body z hunit hzh hfield
      hzok.head40 hzok.fieldPos hecn hfit
  refine ⟨unit1, run, length, bytes, ?_, payload⟩
  have admitted := hzok.headerAddr
  unfold Addressed6 at admitted ⊢
  rw [source, destination]
  exact admitted

#print axioms ipv6_rejoin_eq_rebuildEcn6

/-! ## Direct RFC 8200 / RFC 3168 IPv6 reassembly delivery (`reasm6_delivers_rfc`) -/

/-- Internal RFC 8200 / RFC 3168 IPv6 reassembly delivery theorem (wrapped by
`IpLayerTop.reasm6_delivers_rfc` with zero `layers/ip/verification` terms in the statement). -/
theorem reasm6_delivers_internal {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (now : U64) (atIdx : Usize)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (fs : List Ipv6Fragment) (first last : Ipv6Fragment)
    (hok : ConfigOk c e4 e6 g4 g6)
    (hSl : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_SlotsSliceSlotInst
      mem.coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hRe : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_ReassemblySliceU8Inst
      mem.coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hdm_le : s.reasm.data_max.val ≤ 65472)
    (hdm_mod : s.reasm.data_max.val % 8 = 0)
    (hhold_none : s.reasm.holding = s.reasm.count)
    (hat : atIdx.val < s.reasm.count.val)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hcnt_le : s.reasm.count.val ≤ ss.length)
    (hblen : s.reasm.count.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8) ≤ bs.length)
    (hvl : atIdx.val < ss.val.length)
    (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering)
    (hv6 : (ss.val[atIdx.val]'hvl).key.version = .V6)
    (htot_ne : (ss.val[atIdx.val]'hvl).total ≠ reasm.UNKNOWN)
    (hhd_128 : (ss.val[atIdx.val]'hvl).head.val ≤ 128)
    (htot_le : (ss.val[atIdx.val]'hvl).total.val ≤ s.reasm.data_max.val)
    (h40 : 40 ≤ first.perFragment.length)
    (hhead_eq : (ss.val[atIdx.val]'hvl).head.val = first.perFragment.length)
    (hhdr_eq : wire (slotHeadBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).head.val) =
      first.perFragment)
    (hfield_eq : (ss.val[atIdx.val]'hvl).field.val = first.nhField)
    (hfield_pos : first.nhField = 6 ∨ (40 ≤ first.nhField ∧ first.nhField < first.perFragment.length))
    (hnext_eq : (ss.val[atIdx.val]'hvl).next.val = first.nextHeader)
    (hpl_fit : first.perFragment.length - 40 + last.stop ≤ U16.max)
    (hecn_fold : (ss.val[atIdx.val]'hvl).ecn.val =
      (fs.map (fun f => v6TrafficClass f.perFragment % 4)).foldl (fun acc x => acc ||| 2 ^ x) 0)
    (hecn_nomix : ¬ (0 ∈ fs.map (fun f => v6TrafficClass f.perFragment % 4) ∧
      3 ∈ fs.map (fun f => v6TrafficClass f.perFragment % 4)))
    (hfirst_in : first ∈ fs) (hfirst0 : first.offset = 0)
    (hlast_in : last ∈ fs) (hlast_more : last.more = false)
    (hlast_stop : last.stop = (ss.val[atIdx.val]'hvl).total.val)
    (hfs_same : ∀ a ∈ fs, ∀ b ∈ fs, SameIpv6Packet a b)
    (hfs_no_ov : ∀ (i j : Nat) (a b : Ipv6Fragment), i ≠ j → fs[i]? = some a → fs[j]? = some b →
      ¬ Ipv6Overlap false a b)
    (hfs_le : ∀ f ∈ fs, f.stop ≤ last.stop)
    (hfs_last_eq : ∀ f ∈ fs, f.more = false → f.stop = last.stop)
    (hfs_cov : ∀ k < last.stop, ∃ f ∈ fs, f.start ≤ k ∧ k < f.stop)
    (hfs_win : ∀ a ∈ fs, ∀ b ∈ fs, b.arrival ≤ a.arrival + 60)
    (hbody_match : ∀ f ∈ fs,
      slice (wire (slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val))
        f.start f.data.length = f.data)
    (hdeliver : ∀ code < 4,
      let plOrig := first.perFragment.length - 40 + last.stop
      let base := overwrite (overwrite first.perFragment first.nhField [UInt8.ofNat first.nextHeader]) 4
        (natBytes 2 plOrig)
      let hdr := overwrite base 1
        [UInt8.ofNat (byteAt base 1 / 64 * 64 + code * 16 + byteAt base 1 % 16)]
      let full := hdr ++ wire (slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val)
      ∃ pr pos, Accepted6 (hostOf c e4 e6 g4 g6) full pr pos ∧
        pr ≠ 58 ∧ pr ≠ 50 ∧ pr ≠ 51 ∧ (hostOf c e4 e6 g4 g6).upper6 pr = true) :
    ∃ s' pr dg,
      v6.reassembled mem s now atIdx = ok (.Held, s') ∧
      Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held mem s' =
        ok (some (.Upward (.Transport pr dg))) ∧
      Ipv6Reassembly false fs (wire dg.packet.val) := by
  let sl := ss.val[atIdx.val]'hvl
  have hhead_sl : sl.head.val = first.perFragment.length := hhead_eq
  have hfield_sl : sl.field.val = first.nhField := hfield_eq
  have hnext_sl : sl.next.val = first.nextHeader := hnext_eq
  have htot_last : last.stop = sl.total.val := hlast_stop
  have htot_le_sl : sl.total.val ≤ s.reasm.data_max.val := htot_le
  have hhd_128_sl : sl.head.val ≤ 128 := hhd_128
  have hecn_sl : sl.ecn.val =
      (fs.map (fun f => v6TrafficClass f.perFragment % 4)).foldl (fun acc x => acc ||| 2 ^ x) 0 := hecn_fold
  obtain ⟨unit, backU, hslot, humut, hu_val, hu_len, hbackU⟩ :=
    reasm_unit_mut_local mem s.reasm atIdx ss bs hRe hdm_le hdm_mod hat hss hbs hcnt_le hblen hvl
      hhd_128 htot_ne htot_le
  have hceil : ceilDiv8 s.reasm.data_max.val = s.reasm.data_max.val / 8 := by unfold ceilDiv8; omega
  have hsb : (atIdx.val + 1) * slotBytesNat s.reasm.data_max.val ≤ bs.length := by
    unfold slotBytesNat; rw [hceil]; exact Nat.le_trans (Nat.mul_le_mul_right _ hat) hblen
  have hlen_bs : slotBase s.reasm.data_max.val atIdx.val + 128 + sl.total.val ≤ bs.val.length := by
    unfold slotBase slotBytesNat at hsb ⊢; rw [Nat.add_mul, Nat.one_mul, hceil] at hsb; rw [hceil]
    simpa [Slice.length] using (show _ ≤ bs.length by omega)
  let body := wire (slotDataBytes bs s.reasm.data_max.val atIdx.val sl.total.val)
  have hunit_app : wire unit.val = first.perFragment ++ body := by
    rw [hu_val, slotUnitBytes_eq_append bs s.reasm.data_max.val atIdx.val sl.head.val sl.total.val hhd_128_sl hlen_bs,
      wire_append, hhdr_eq]
  have hbody_len : body.length = sl.total.val := by
    unfold body slotDataBytes; rw [wire_length, List.slice_length]; omega
  have h40_u : 40 ≤ unit.length := by omega
  obtain ⟨ecn0, hecn0_ok, hecn0_v, _⟩ := ok_of_spec (Ipv6Write.ipv6_ecn_read unit (by omega))
  have hecn0_eq : ecn0.val % 4 = v6TrafficClass first.perFragment % 4 := by
    rw [hecn0_v]; unfold ecnField v6TrafficClass be16 beNat
    rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero, ↓reduceIte]
    have hb1 : byteAt (wire unit.val) 1 = byteAt first.perFragment 1 := by
      rw [hunit_app]; unfold byteAt; rw [List.getElem?_append_left (by omega)]
    change byteAt (wire unit.val) 1 / 16 % 4 % 4 = _
    rw [hb1]; omega
  have hecn0_in : ecn0.val % 4 ∈ fs.map (fun f => v6TrafficClass f.perFragment % 4) := by
    rw [hecn0_eq]; exact List.mem_map.mpr ⟨first, hfirst_in, rfl⟩
  have hcode_ex : ∃ code, reasm.ecn_of sl.ecn ecn0 = ok code ∧
      EcnReassembly (fs.map (fun f => v6TrafficClass f.perFragment % 4)) code.val := by
    generalize hcodes : fs.map (fun f => v6TrafficClass f.perFragment % 4) = codes at hecn_sl hecn0_in hecn_nomix ⊢
    exact ecn_rfc codes sl.ecn ecn0 hecn_sl hecn0_in hecn_nomix
  obtain ⟨code, hcode_ok, hcode_rfc⟩ := hcode_ex
  have hpl_u : unit.length - 40 ≤ 65535 := by
    have : U16.max = 65535 := by simp [U16.max, U16.numBits]
    omega
  have hfld_lt_pf : first.nhField < first.perFragment.length := by
    rcases hfield_pos with h6 | ⟨_, hlt⟩ <;> omega
  have hfld_lt_u : sl.field.val < unit.length := by omega
  obtain ⟨⟨rb, unit1⟩, hrej_ok, hrb_iff, _, hrb_bytes⟩ :=
    ok_of_spec (Ipv6Write.ipv6_rejoin unit sl.field sl.next code)
  have hrb_t : rb = true := hrb_iff.mpr ⟨h40_u, hpl_u, hfld_lt_u⟩
  subst hrb_t
  let plOrig := first.perFragment.length - 40 + last.stop
  let base := overwrite (overwrite first.perFragment first.nhField [UInt8.ofNat first.nextHeader]) 4
    (natBytes 2 plOrig)
  let hdr := overwrite base 1
    [UInt8.ofNat (byteAt base 1 / 64 * 64 + code.val * 16 + byteAt base 1 % 16)]
  have hbase_len : base.length = first.perFragment.length := by
    unfold base overwrite; simp; omega
  have hhdr_len : hdr.length = first.perFragment.length := by
    unfold hdr overwrite; simp [hbase_len]; omega
  have hfull_eq : wire unit1.val = hdr ++ body := by
    have hbytes := hrb_bytes rfl
    unfold wire; rw [hbytes]
    rw [show List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) unit.val = wire unit.val from rfl,
        hunit_app]
    have hulen_eq : unit.length = first.perFragment.length + last.stop := by omega
    have hpl_eq : unit.length - 40 = plOrig := by omega
    have hset_nh : overwrite (first.perFragment ++ body) sl.field.val [UInt8.ofNat sl.next.val] =
        overwrite first.perFragment first.nhField [UInt8.ofNat first.nextHeader] ++ body := by
      rw [hfield_sl, hnext_sl,
          overwrite_singleton_eq_set _ _ _ (by rw [List.length_append]; omega),
          overwrite_singleton_eq_set _ _ _ hfld_lt_pf,
          List.set_append_left _ _ hfld_lt_pf]
    have hov_pf_len : (overwrite first.perFragment first.nhField [UInt8.ofNat first.nextHeader]).length =
        first.perFragment.length := by unfold overwrite; simp; omega
    have hset_pl : overwrite (overwrite first.perFragment first.nhField [UInt8.ofNat first.nextHeader] ++ body) 4
        (natBytes 2 (unit.length - 40)) = base ++ body := by
      rw [hpl_eq]; unfold base
      generalize hpf1 : overwrite first.perFragment first.nhField [UInt8.ofNat first.nextHeader] = pf1
      have hpf1_len : pf1.length = first.perFragment.length := by rw [← hpf1]; exact hov_pf_len
      unfold overwrite
      rw [List.take_append_of_le_length (by omega),
          List.drop_append_of_le_length (by simp [natBytes]; omega)]
      simp only [List.append_assoc]
    have hb1_bb : byteAt (base ++ body) 1 = byteAt base 1 := by
      unfold byteAt; rw [List.getElem?_append_left (by omega)]
    rw [hset_nh, hset_pl, hb1_bb,
        overwrite_singleton_eq_set _ _ _ (by rw [List.length_append, hbase_len]; omega)]
    unfold hdr
    rw [overwrite_singleton_eq_set _ _ _ (by omega),
        List.set_append_left _ _ (by omega), Nat.mod_eq_of_lt hcode_rfc.1]
  have hlen1 : unit1.length = unit.length := by
    have hu1l : unit1.val.length = unit1.length := rfl
    have := congrArg List.length hfull_eq; rw [wire_length, List.length_append, hhdr_len, hbody_len] at this
    omega
  obtain ⟨pr_u, pos_u, hacc_u, hne58, hne50, hne51, hup6⟩ := hdeliver code.val hcode_rfc.1
  rw [← hfull_eq] at hacc_u
  let r_mut := backU unit1
  obtain ⟨hslots_m, hcnt_m, _, hhold_m, hunit_m⟩ := hbackU unit1 hlen1
  obtain ⟨ou, hheld_op, hheld_post⟩ := v6_held_spec c e4 e6 g4 g6 hok sl.cast unit1 hacc_u.2.1
  have hlim_le32 : limit6 (wire unit1.val) ≤ U32.max := by
    have hfit_w : limit6 (wire unit1.val) ≤ (wire unit1.val).length := hacc_u.1.2.2
    have hwl : (wire unit1.val).length = unit1.length := wire_length unit1.val
    have h32 : (65575 : Nat) ≤ U32.max := by simp [U32.max, U32.numBits]
    omega
  cases ou with
  | none =>
    exfalso; exact (hheld_post hlim_le32).1 ⟨pr_u, pos_u, hacc_u, hne58, hne50, hne51, hup6⟩
  | some u =>
    rcases hheld_post with ⟨pr_r, rec6, _, _, hru, htr_eq, _⟩ | ⟨pos58, _, _, _, hacc58, _⟩
    · cases u with
      | ProbeDue _ _ => exact False.elim hru
      | Upward up =>
        cases up with
        | Error _ _ => exact False.elim hru
        | Transport pr dg =>
          obtain ⟨hdg_w, _, _⟩ := htr_eq pr dg rfl
          have hlim_eq : limit6 (wire unit1.val) = (wire unit1.val).length := by
            have hnat2 : natBytes 2 plOrig = [UInt8.ofNat (plOrig / 256 % 256), UInt8.ofNat (plOrig % 256)] := by
              unfold natBytes; rw [show List.range 2 = [0, 1] from rfl]; simp
            have hb4 : byteAt (wire unit1.val) 4 = plOrig / 256 := by
              rw [hfull_eq]; unfold byteAt
              rw [List.getElem?_append_left (by omega)]
              unfold hdr; rw [overwrite_singleton_eq_set _ _ _ (by omega), List.getElem?_set_ne (by decide)]
              have hov_pf_len : (overwrite first.perFragment first.nhField [UInt8.ofNat first.nextHeader]).length =
                  first.perFragment.length := by unfold overwrite; simp; omega
              unfold base
              generalize hpf1 : overwrite first.perFragment first.nhField [UInt8.ofNat first.nextHeader] = pf1
              have hpf1_len : pf1.length = first.perFragment.length := by rw [← hpf1]; exact hov_pf_len
              unfold overwrite; rw [hnat2]
              have htk4 : (pf1.take 4).length = 4 := by rw [List.length_take]; omega
              rw [List.getElem?_append_left (by simp [htk4]), List.getElem?_append_right (by omega), htk4]
              simp only [Nat.sub_self, List.getElem?_cons_zero, Option.map_some, Option.getD_some, UInt8.toNat_ofNat']
              have : U16.max = 65535 := by simp [U16.max, U16.numBits]
              omega
            have hb5 : byteAt (wire unit1.val) 5 = plOrig % 256 := by
              rw [hfull_eq]; unfold byteAt
              rw [List.getElem?_append_left (by omega)]
              unfold hdr; rw [overwrite_singleton_eq_set _ _ _ (by omega), List.getElem?_set_ne (by decide)]
              have hov_pf_len : (overwrite first.perFragment first.nhField [UInt8.ofNat first.nextHeader]).length =
                  first.perFragment.length := by unfold overwrite; simp; omega
              unfold base
              generalize hpf1 : overwrite first.perFragment first.nhField [UInt8.ofNat first.nextHeader] = pf1
              have hpf1_len : pf1.length = first.perFragment.length := by rw [← hpf1]; exact hov_pf_len
              unfold overwrite; rw [hnat2]
              have htk4 : (pf1.take 4).length = 4 := by rw [List.length_take]; omega
              rw [List.getElem?_append_left (by simp [htk4]), List.getElem?_append_right (by omega), htk4]
              simp only [show 5 - 4 = 1 from rfl, List.getElem?_cons_succ, List.getElem?_cons_zero,
                Option.map_some, Option.getD_some, UInt8.toNat_ofNat', Nat.mod_mod]
            have hpl1 : v6PayloadLength (wire unit1.val) = plOrig := by
              unfold v6PayloadLength be16 beNat
              rw [show List.range 2 = [0, 1] from rfl]
              simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
              rw [hb4, hb5]; omega
            have hpl_pkt : v6PacketPayloadLength (wire unit1.val) = plOrig := by
              unfold v6PacketPayloadLength
              by_cases h0 : v6PayloadLength (wire unit1.val) = 0
              · rw [v6_if_t h0]
                have hlen40 : (wire unit1.val).length = 40 := by
                  rw [hfull_eq, List.length_append, hhdr_len, hbody_len]; omega
                have hj_none : v6ValidJumboField (wire unit1.val) = none := by
                  unfold v6ValidJumboField v6JumboField; rw [v6_if_f (fun h => by have := h.2; omega)]; rfl
                rw [hj_none]; simp [hpl1.symm.trans h0]
              · rw [v6_if_f h0, hpl1]
            unfold limit6 payloadLength6
            rw [hpl_pkt, hfull_eq, List.length_append, hhdr_len, hbody_len]; omega
          rw [hlim_eq, List.take_length] at hdg_w
          obtain ⟨r1, ss1, hvl1', hhold_ok, hcnt1, hholding1, hss1, hk1, hcast1, hunit1⟩ :=
            reasm_hold_unit mem r_mut atIdx unit1 hSl (by rw [hcnt_m]; exact hat)
              (by rw [hhold_m, hcnt_m]; exact hhold_none) ss (by rw [hslots_m]; exact hss)
              (by rw [hcnt_m]; exact hcnt_le) hvl hunit_m
          have hrun : v6.reassembled mem s now atIdx = ok (.Held, { s with reasm := r1 }) := by
            unfold v6.reassembled
            refine v6_step_bind hslot (v6_step_bind humut (v6_step_bind hecn0_ok (v6_step_bind hcode_ok (v6_step_bind hrej_ok ?_))))
            change (if true = true then _ else _) = _; simp only [↓reduceIte]
            refine v6_step_bind hunit_m (v6_step_bind hheld_op ?_)
            simp only [core.option.Option.is_some, ↓reduceIte]
            exact v6_step_bind hhold_ok rfl
          have hidx1_ok : Slice.index_usize ss1 atIdx = ok (ss1.val[atIdx.val]'hvl1') := by
            obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec ss1 atIdx (by simpa [Slice.length] using hvl1'))
            rw [hx, hxv]
          have hheld_top :
              Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held
                mem { s with reasm := r1 } = ok (some (.Upward (.Transport pr dg))) := by
            unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held
            have hnge : ¬ (atIdx >= r1.count) := by rw [hcnt1, hcnt_m]; scalar_tac
            have hv6_1 : (ss1.val[atIdx.val]'hvl1').key.version = .V6 := by rw [hk1]; exact hv6
            have hcast_1 : (ss1.val[atIdx.val]'hvl1').cast = sl.cast := hcast1
            simp only [hholding1, hnge, ↓reduceIte, hss1, bind_ok, hidx1_ok, hunit1, hv6_1, hcast_1, hheld_op]
          have htc_eq : v6TrafficClass (wire unit1.val) % 4 = code.val := by
            rw [hfull_eq]; unfold v6TrafficClass be16 beNat
            rw [show List.range 2 = [0, 1] from rfl]
            simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
            have hb1_full : byteAt (hdr ++ body) 1 = byteAt base 1 / 64 * 64 + code.val * 16 + byteAt base 1 % 16 := by
              unfold byteAt; rw [List.getElem?_append_left (by omega)]
              unfold hdr; rw [overwrite_singleton_eq_set _ _ _ (by omega), List.getElem?_set_self (by omega)]
              have hlt256 : byteAt base 1 < 256 := by
                unfold byteAt; cases h : base[1]? with
                | none => simp
                | some b => simp; exact UInt8.toNat_lt b
              simp only [Option.map_some, Option.getD_some, UInt8.toNat_ofNat']
              exact Nat.mod_eq_of_lt (by have := hcode_rfc.1; omega)
            rw [hb1_full]; have := hcode_rfc.1; omega
          refine ⟨{ s with reasm := r1 }, pr, dg, hrun, hheld_top, ?_⟩
          refine ⟨first, last, hfirst_in, hfirst0, hlast_in, hlast_more, hfs_same, hfs_no_ov,
            hfs_le, hfs_last_eq, hfs_cov, hfs_win,
            by rw [hdg_w, htc_eq]; exact hcode_rfc,
            (by have : U16.max = 65535 := by simp [U16.max, U16.numBits]
                omega),
            ?_, ?_, ?_⟩
          · rw [hdg_w, htc_eq, hfull_eq, List.take_left' hhdr_len]
          · rw [hdg_w, hfull_eq, List.length_append, hhdr_len, hbody_len, htot_last]
          · intro f hf
            rw [hdg_w, hfull_eq]; unfold slice
            rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hhdr_len, Nat.add_sub_cancel_left]
            exact hbody_match f hf
    · exfalso; have hw := hacc_u.2.2; rw [hacc58.2.2] at hw; injection hw with hp _; exact hne58 hp.symm

#print axioms v6_reassembled_static_spec

theorem v6_reassembled_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (now : U64) (hnow_eq : now.val = s.host.now.val) (atIdx : Usize)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering)
    (hv6_sl : (ss.val[atIdx.val]'hvl).key.version = .V6)
    (k : FictionetSpec.Ip.Host.Key) (r : FictionetSpec.Ip.Host.Reassembly)
    (z : FictionetSpec.Ip.Host.Zero)
    (hmem : (k, r) ∈ q.reasm)
    (hmatch : SlotMatches (hostOf c e4 e6 g4 g6) s.reasm.data_max.val bs atIdx.val
      (ss.val[atIdx.val]'hvl) k r)
    (htot_ne : (ss.val[atIdx.val]'hvl).total ≠ reasm.UNKNOWN)
    (hfin : Finished r (ss.val[atIdx.val]'hvl).total.val z)
    (hreasm : Reassembles r.fragments (ss.val[atIdx.val]'hvl).total.val
      (wire (slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val))) :
    ∃ a s', v6.reassembled mem s now atIdx = ok (a, s') ∧
      HostSameCore s.host { s'.host with pmtu6 := s.host.pmtu6 } ∧
      ((a = .Held ∧ Nonempty (V6HeldData mem c e4 e6 g4 g6 s' { q with held := some k })) ∨
       (a = .Done ∧ ∃ ev q',
         Whole.Step (hostOf c e4 e6 g4 g6) ipChoices { q with held := some k } ev q' ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below ev = [] ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above ev = [] ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev = [] ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down ev = [] ∧
         ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = none ∨
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = some now.val) ∧
         IpInv mem c e4 e6 g4 g6 s' q' ∧
         ReasmV6Inv (hostOf c e4 e6 g4 g6) q'.reasm ∧
         q'.sent4 = q.sent4)) := by
  have keyV6 : ∃ source destination ident, k = .v6 source destination ident := by
    have keyed := hmatch.keyEq
    unfold keyOf at keyed
    rw [hv6_sl] at keyed
    exact ⟨_, _, _, keyed⟩
  have zeroOk := (hinv6 k r hmem keyV6).1 z hfin.2.2
  exact v6_reassembled_stored_spec mem c e4 e6 g4 g6 s q hinv (hostOf c e4 e6 g4 g6) hinv6
    now hnow_eq atIdx hat ss bs hss hbs hvl hgath hv6_sl k r z hmem hmatch htot_ne hfin hreasm
    z.header zeroOk.headerAddr
    (fun source destination ident keyed =>
      (hinv6 k r hmem ⟨source, destination, ident, keyed⟩).2.2 z hfin.2.2 source destination ident keyed)

#print axioms v6_reassembled_spec

end IpLayerV6
