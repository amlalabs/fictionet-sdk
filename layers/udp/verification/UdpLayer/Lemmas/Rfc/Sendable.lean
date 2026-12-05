import UdpLayer.Lemmas.Rfc.Sources

/-! # Send: the source of a queued datagram

`resolved_spec` and `source_ok_ok` state `resolved` and `source_ok`;
`bootSendOf` and its facts read the bootstrap exemption for a send from the
unspecified address (`bootstrap_send`, `unspecified_source`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerRfc

theorem resolved_spec (a : fictionet_core.addresses.Address) (s4 : U32) (s6 : U128) :
    ∃ x, resolved a s4 s6 = ok x := by
  unfold resolved fictionet_core.addresses.Address.v4 fictionet_core.addresses.Address.v6
  rcases a with ⟨x⟩ | ⟨x⟩
  · by_cases h : core.num.U32.from_be_bytes x = 0#u32 <;> simp [h, lift]
  · by_cases h : core.num.U128.from_be_bytes x = 0#u128 <;> simp [h, lift]

theorem source_ok_ok (l r : fictionet_core.addresses.Address) (s4 : U32) (s6 : U128) :
    ∃ b, source_ok l r s4 s6 = ok b := by
  unfold source_ok
  rcases l with x | x <;> rcases r with y | y
  · obtain ⟨g, hg, -⟩ := group4_spec s4
    exact ⟨_, by simp only [lift, bind_ok, hg]; rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · obtain ⟨g, hg, -⟩ := group6_spec s6
    exact ⟨_, by simp only [lift, bind_ok, hg]; rfl⟩

/-- Whether a queued entry names the unspecified address under its socket's
bootstrap permission (`Entry::Outbound`'s `source`, `SourceCheck::Unspecified`). -/
def unspecOf : Entry → Bool
  | .Outbound _ .Unspecified _ _ _ => true
  | _ => false

/-- Whether a memory's bound lets a socket hold the bootstrap permission. -/
def acquiringOf : Bootstrap → Bool
  | .Acquiring => true
  | .Off => false

/-- The captured mode respects the memory's bootstrap bound. -/
theorem bootstrap_acquiring_spec {X M P R A : Type} (b : Bootstrap)
    (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    (rowsI : fictionet_core.layer.Rows R (Socket M P)) (refA : core.convert.AsRef A memory.Addresses)
    (mode : BootstrapMode X) (hmode : mode.mode = b) :
    BootstrapMode.acquiring (⟨ok b, refM, mutM, refP, mutP, rowsI, refA⟩ : memory.Memory X M P R A) mode =
      ok (acquiringOf b) := by
  cases b <;> simp [BootstrapMode.acquiring, hmode, acquiringOf]

/-- A queued source may be unspecified only while its memory supports acquisition. -/
theorem unspecified_source_spec {X M P R A : Type} (b : Bootstrap)
    (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    (rowsI : fictionet_core.layer.Rows R (Socket M P)) (refA : core.convert.AsRef A memory.Addresses)
    (m : Meta) (mode : BootstrapMode X) (hmode : mode.mode = b) :
    unspecified_source (⟨ok b, refM, mutM, refP, mutP, rowsI, refA⟩ : memory.Memory X M P R A) m mode =
      ok (unspecOf m.entry && acquiringOf b) := by
  have acquiring := bootstrap_acquiring_spec b refM mutM refP mutP rowsI refA mode hmode
  unfold unspecified_source
  rcases hm : m.entry with ⟨sp, sc, t, hl, df⟩ | ⟨a, d, k⟩
  · cases sc <;> simp [unspecOf, acquiring]
  · simp [unspecOf]

/-- What `bootstrap_send` answers: the socket holds the permission, the
datagram was queued from 0.0.0.0, and it goes to 255.255.255.255. -/
def bootSendOf (bs : Bootstrap) (l r : fictionet_core.addresses.Address) : Bool :=
  match bs, l, r with
  | .Acquiring, .V4 s, .V4 d =>
      decide (core.num.U32.from_be_bytes s = 0#u32) &&
        decide (core.num.U32.from_be_bytes d = core.num.U32.MAX)
  | _, _, _ => false

theorem bootstrap_send_eq (bs : Bootstrap) (l r : fictionet_core.addresses.Address) :
    bootstrap_send bs l r = ok (bootSendOf bs l r) := by
  unfold bootstrap_send bootSendOf
  cases bs <;> rcases l with s | s <;> rcases r with d | d <;> simp [lift]

/-- A datagram `bootstrap_send` lets go from 0.0.0.0: from the IPv4
unspecified address, to the limited broadcast address. -/
theorem bootSendOf_true {bs : Bootstrap} {l r : fictionet_core.addresses.Address}
    (h : bootSendOf bs l r = true) :
    bs = .Acquiring ∧ (toAddress l).isV4 = true ∧ (toAddress l).zero = true ∧
      (toAddress r).limitedBroadcast = true ∧ ∃ A, SameIp l r A := by
  unfold bootSendOf at h
  rcases bs with _ | _ <;> rcases l with s | s <;> rcases r with d | d <;> simp at h
  obtain ⟨hs, hd⟩ := h
  refine ⟨rfl, rfl, ?_, ?_, ⟨.v4 (octs s.val) (octs d.val) (by simp) (by simp), rfl, rfl⟩⟩
  · have hsv : s.val = List.replicate 4 0#u8 := by
      obtain ⟨b0, b1, b2, b3, hl⟩ := v4_list s
      have hn := v4_num s b0 b1 b2 b3 hl
      have h0 : (core.num.U32.from_be_bytes s).val = 0 := by rw [hs]; rfl
      have hb0 : b0.val < 256 := b0.bv.isLt
      have hb1 : b1.val < 256 := b1.bv.isLt
      have hb2 : b2.val < 256 := b2.bv.isLt
      have hb3 : b3.val < 256 := b3.bv.isLt
      rw [hl]
      have e0 : b0 = 0#u8 := UScalar.eq_of_val_eq (by simp; omega)
      have e1 : b1 = 0#u8 := UScalar.eq_of_val_eq (by simp; omega)
      have e2 : b2 = 0#u8 := UScalar.eq_of_val_eq (by simp; omega)
      have e3 : b3 = 0#u8 := UScalar.eq_of_val_eq (by simp; omega)
      subst e0 e1 e2 e3; rfl
    simp [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets, hsv]
  · have hdv : d.val = List.replicate 4 255#u8 := by
      obtain ⟨b0, b1, b2, b3, hl⟩ := v4_list d
      have hn := v4_num d b0 b1 b2 b3 hl
      have h0 : (core.num.U32.from_be_bytes d).val = 4294967295 := by rw [hd]; rfl
      have hb0 : b0.val < 256 := b0.bv.isLt
      have hb1 : b1.val < 256 := b1.bv.isLt
      have hb2 : b2.val < 256 := b2.bv.isLt
      have hb3 : b3.val < 256 := b3.bv.isLt
      rw [hl]
      have e0 : b0 = 255#u8 := UScalar.eq_of_val_eq (by simp; omega)
      have e1 : b1 = 255#u8 := UScalar.eq_of_val_eq (by simp; omega)
      have e2 : b2 = 255#u8 := UScalar.eq_of_val_eq (by simp; omega)
      have e3 : b3 = 255#u8 := UScalar.eq_of_val_eq (by simp; omega)
      subst e0 e1 e2 e3; rfl
    simp [toAddress, Udp.Host.Address.limitedBroadcast, hdv]
    decide

theorem fits_family_ok (r : fictionet_core.addresses.Address) (len s4 s6 : Usize) :
    ∃ b, fits_family r len s4 s6 = ok b ∧
      (b = true → len.val + 8 ≤ Udp.maxLength) := by
  unfold fits_family
  rcases r with y | y
  · obtain ⟨b, hb, hbv⟩ := UdpLayerSend.fits_spec len LENGTH4_MAX s4
      (by rw [UdpLayerSend.length4_val]; omega)
    refine ⟨b, hb, fun h => ?_⟩
    have := (hbv.1 h).1
    rw [UdpLayerSend.length4_val] at this
    show _ ≤ 65535; omega
  · obtain ⟨b, hb, hbv⟩ := UdpLayerSend.fits_spec len LENGTH6_MAX s6
      (by rw [UdpLayerSend.length6_val]; omega)
    refine ⟨b, hb, fun h => ?_⟩
    have := (hbv.1 h).1
    rw [UdpLayerSend.length6_val] at this
    show _ ≤ 65535; omega

end UdpLayerRfc
