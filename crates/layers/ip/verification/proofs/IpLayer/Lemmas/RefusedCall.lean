import IpLayer.Lemmas.V4.Base.Taken
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8Err_c873db1dfe7c0568

/-! # Read the version and dispatch a native hand-back -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

abbrev ipCompletionNativeLayer (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :=
  Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused mem

/-! ## `Ip.refused` helpers (for IPv4 and IPv6 upward records) -/

/-- `Ip.refused` reads the version of the refused packet `pkt`: not empty, first octet `b0`, its upper four
bits `ver`, the packet's IP version. -/
structure RefusedVersion (pkt : Slice U8) (b0 ver : U8) : Prop where
  not_empty : core.slice.Slice.is_empty pkt = ok false
  first_eq : Slice.index_usize pkt 0#usize = ok b0
  shift_eq : (b0 >>> 4#i32) = ok ver
  ver_val : ver.val = byteAt (wire pkt.val) 0 / 16

theorem ip_refused_version (pkt : Slice U8) (hne : 0 < pkt.length) :
    ∃ (b0 ver : U8), RefusedVersion pkt b0 ver := by
  have hempty : core.slice.Slice.is_empty pkt = ok false := by
    unfold core.slice.Slice.is_empty
    have h0 : pkt.length ≠ 0 := by omega
    simp [h0]
  obtain ⟨b0, hb0_ok, hb0_eq⟩ := slice_idx_ok pkt 0#usize 0 rfl hne
  obtain ⟨ver, hver_ok, hver_val, _⟩ := ok_of_spec
    (U8.ShiftRight_IScalar_spec (x := b0) (y := 4#i32) (by decide) (by decide))
  refine ⟨b0, ver, { not_empty := hempty, first_eq := hb0_ok, shift_eq := hver_ok, ver_val := ?_ }⟩
  rw [hver_val, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ (4#i32).toNat = 16 by decide]
  have hba0 : byteAt (wire pkt.val) 0 = b0.val := by
    have hlt0 : 0 < pkt.val.length := by simpa [Slice.length] using hne
    unfold byteAt wire
    rw [List.getElem?_map, List.getElem?_eq_getElem hlt0]
    simp only [Option.map_some, Option.getD_some, hb0_eq, UInt8.toNat_ofBitVec, UScalar.bv_toNat]
  rw [hba0]

/-- An ICMP error the layer above hands back changes nothing. -/
theorem refused_error (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (now : U64) (protocol : U8) (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.refused
      mem s now (.Neither (.Upward (.Error protocol e))) = ok s := by
  unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.refused
  simp only [refusal_of, bind_ok]

theorem ip_refused_step
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now eff : U64)
    (h_tick h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (why : fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))
    (d : fictionet_interface_datagrams.Datagram (Slice U8)) (which : Refused) (b0 ver : U8)
    (href : refusal_of why = ok (some (d, which)))
    (htick : Host.tick mem s.host now = ok (eff, h_tick))
    (hempty : core.slice.Slice.is_empty d.packet = ok false)
    (hb0 : Slice.index_usize d.packet 0#usize = ok b0)
    (hver : (b0 >>> 4#i32) = ok ver)
    (hcall : (if ver = 6#u8 then v6.refused mem h_tick eff d.link d.packet which
              else v4.refused mem h_tick eff d.link false d.packet which) = ok h') :
    Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.refused
      mem s now why = ok { s with host := h' } := by
  have hspec : Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.refused
      mem s now why ⦃ res => res = { s with host := h' } ⦄ := by
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32LeadingFrameU32SendRefusalOptionRefused.refused
    have hr : refusal_of why ⦃ o => o = some (d, which) ⦄ := by rw [href]; simp
    have ht : Host.tick mem s.host now ⦃ p => p = (eff, h_tick) ⦄ := by rw [htick]; simp
    have he : core.slice.Slice.is_empty d.packet ⦃ b => b = false ⦄ := by rw [hempty]; simp
    have hb : Slice.index_usize d.packet 0#usize ⦃ x => x = b0 ⦄ := by rw [hb0]; simp
    have hv : (b0 >>> 4#i32) ⦃ v => v = ver ⦄ := by rw [hver]; simp
    step with hr as ⟨o, ho⟩; subst ho
    step with ht as ⟨now1, h1, h1e, h2e⟩; subst h1e; subst h2e
    step with he as ⟨b, hb_eq⟩; subst hb_eq
    simp only [Bool.false_eq_true, ↓reduceIte]
    step with hb as ⟨i, hi_eq⟩; subst hi_eq
    step with hv as ⟨v, hv_eq⟩; subst hv_eq
    split_ifs at hcall ⊢
    · have hc : v6.refused mem h1 now1 d.link d.packet which ⦃ x => x = h' ⦄ := by rw [hcall]; simp
      step with hc as ⟨x, hx⟩; subst hx; simp
    · have hc : v4.refused mem h1 now1 d.link false d.packet which ⦃ x => x = h' ⦄ := by rw [hcall]; simp
      step with hc as ⟨x, hx⟩; subst hx; simp
  obtain ⟨res, hres, rfl⟩ := ok_of_spec hspec
  exact hres

end IpLayerTop
