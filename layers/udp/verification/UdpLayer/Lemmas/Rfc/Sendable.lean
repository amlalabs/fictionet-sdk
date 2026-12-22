import UdpLayer.Effect.SourceOk
import UdpLayer.Effect.Resolved
import UdpLayer.Lemmas.Rfc.Sources
import UdpLayer.Effect.BootstrapModeAcquiring
import CoreProofs.Effect.Addresses.V4
import CoreProofs.Effect.Addresses.V6

/-! # Send: the source of a queued datagram

`resolved_spec` and `source_ok_ok` state `resolved` and `source_ok`;
`bootSendOf` and its facts read the bootstrap exemption for a send from the
unspecified address (`bootstrap_send`, `unspecified_source`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerRfc

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

theorem resolved_spec (a : fictionet_core.addresses.Address) (s4 : U32) (s6 : U128) :
    ∃ x, resolved a s4 s6 = ok x := by
  rcases a with ⟨x⟩ | ⟨x⟩
  · by_cases h : core.num.U32.from_be_bytes x = 0#u32
    · exact ⟨_, UdpEffect.resolved_unspecified4 s4 s6 h⟩
    · exact ⟨_, UdpEffect.resolved_specified4 s4 s6 h⟩
  · by_cases h : core.num.U128.from_be_bytes x = 0#u128
    · exact ⟨_, UdpEffect.resolved_unspecified6 s4 s6 h⟩
    · exact ⟨_, UdpEffect.resolved_specified6 s4 s6 h⟩

theorem source_ok_ok (l r : fictionet_core.addresses.Address) (s4 : U32) (s6 : U128) :
    ∃ b, source_ok l r s4 s6 = ok b := by
  rcases l with x | x <;> rcases r with y | y
  · exact (UdpEffect.source_ok_v4 x y s4 s6).imp fun _ h => h.1
  · exact ⟨_, UdpEffect.source_ok_mixed46 x y s4 s6⟩
  · exact ⟨_, UdpEffect.source_ok_mixed64 x y s4 s6⟩
  · exact (UdpEffect.source_ok_v6 x y s4 s6).imp fun _ h => h.1

/-- Whether a queued entry names the unspecified address under its socket's
bootstrap permission, or under one that has since ended (`Entry::Outbound`'s
`source`, `SourceCheck::Unspecified` or `SourceCheck::Revoked`). -/
def unspecOf : Entry → Bool
  | .Outbound _ .Unspecified _ _ _ => true
  | .Outbound _ .Revoked _ _ _ => true
  | _ => false

/-- Whether a queued entry names the unspecified address under its socket's
bootstrap permission that has not ended (`SourceCheck::Unspecified`): the
only entry `boots` may let go from 0.0.0.0. -/
def bootOf : Entry → Bool
  | .Outbound _ .Unspecified _ _ _ => true
  | _ => false

/-- An entry under a permission that has not ended names the unspecified address. -/
theorem unspecOf_of_bootOf_eq {e : Entry} (h : bootOf e = true) : unspecOf e = true := by
  rcases e with ⟨_, sc, _, _, _⟩ | _ <;> (try cases sc) <;> simp_all [bootOf, unspecOf]

/-- An entry under a permission that has not ended, read with the memory's bound. -/
theorem unspecOf_of_bootOf {e : Entry} {a : Bool} (h : (bootOf e && a) = true) :
    (unspecOf e && a) = true := by
  rcases e with ⟨_, sc, _, _, _⟩ | _ <;> (try cases sc) <;> simp_all [bootOf, unspecOf]

/-- Whether a memory's bound lets a socket hold the bootstrap permission. -/
def acquiringOf : Bootstrap → Bool
  | .Acquiring => true
  | .Off => false

/-- The captured mode respects the memory's bootstrap bound. -/
theorem bootstrap_acquiring_spec (b : Bootstrap)
    (mode : BootstrapMode X) (hmode : mode.mode = b) :
    BootstrapMode.acquiring ({ mem with BOOTSTRAP := ok b } : memory.Memory X M P R AD) mode =
      ok (acquiringOf b) := by
  cases b with
  | Off => exact UdpEffect.bootstrap_mode_acquiring_of_run (.disabled rfl)
  | Acquiring =>
    have h := UdpEffect.bootstrap_mode_acquiring_of_run (self := mode)
      (.enabled (mem := ({ mem with BOOTSTRAP := ok .Acquiring } : memory.Memory X M P R AD)) rfl)
    simpa [hmode, UdpEffect.isBootstrapAcquiring, acquiringOf] using h

/-- A queued source may be unspecified only while its memory supports acquisition. -/
theorem unspecified_source_spec (b : Bootstrap)
    (m : Meta) (mode : BootstrapMode X) (hmode : mode.mode = b) :
    unspecified_source ({ mem with BOOTSTRAP := ok b } : memory.Memory X M P R AD) m mode =
      ok (unspecOf m.entry && acquiringOf b) := by
  have acquiring := bootstrap_acquiring_spec mem b mode hmode
  unfold unspecified_source
  cases hm : m.entry with
  | Outbound _ sc _ _ _ => cases sc <;> simp [unspecOf, acquiring]
  | Datagram _ _ _ => simp [unspecOf]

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

/-- A datagram from `l` to `r` that the socket's permission `bs` lets go
from 0.0.0.0. -/
structure BootSend (bs : Bootstrap) (l r : fictionet_core.addresses.Address) : Prop where
  /-- The socket holds the permission. -/
  acquiring : bs = .Acquiring
  /-- The source is IPv4. -/
  v4 : (toAddress l).isV4 = true
  /-- It is the unspecified address. -/
  zero : (toAddress l).zero = true
  /-- The destination is the limited broadcast address. -/
  broadcast : (toAddress r).limitedBroadcast = true
  /-- Both are IP addresses of one family. -/
  same_ip : ∃ A, SameIp l r A

/-- A datagram `bootstrap_send` lets go from 0.0.0.0: from the IPv4
unspecified address, to the limited broadcast address. -/
theorem bootSendOf_true {bs : Bootstrap} {l r : fictionet_core.addresses.Address}
    (h : bootSendOf bs l r = true) : BootSend bs l r := by
  unfold bootSendOf at h
  rcases bs with _ | _ <;> rcases l with s | s <;> rcases r with d | d <;> simp at h
  obtain ⟨hs, hd⟩ := h
  refine {
    acquiring := rfl, v4 := rfl, zero := ?_, broadcast := ?_,
    same_ip := ⟨.v4 (octs s.val) (octs d.val) (by simp) (by simp), rfl, rfl⟩ }
  · have hsv : s.val = List.replicate 4 0#u8 := by
      obtain ⟨o, hl⟩ := v4_list s
      have hn := v4_num s o.b0 o.b1 o.b2 o.b3 hl
      have h0 : (core.num.U32.from_be_bytes s).val = 0 := by rw [hs]; rfl
      have hb0 : o.b0.val < 256 := o.b0.bv.isLt
      have hb1 : o.b1.val < 256 := o.b1.bv.isLt
      have hb2 : o.b2.val < 256 := o.b2.bv.isLt
      have hb3 : o.b3.val < 256 := o.b3.bv.isLt
      rw [hl]
      have e0 : o.b0 = 0#u8 := UScalar.eq_of_val_eq (by simp; omega)
      have e1 : o.b1 = 0#u8 := UScalar.eq_of_val_eq (by simp; omega)
      have e2 : o.b2 = 0#u8 := UScalar.eq_of_val_eq (by simp; omega)
      have e3 : o.b3 = 0#u8 := UScalar.eq_of_val_eq (by simp; omega)
      rw [e0, e1, e2, e3]; rfl
    simp [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets, hsv]
  · have hdv : d.val = List.replicate 4 255#u8 := by
      obtain ⟨o, hl⟩ := v4_list d
      have hn := v4_num d o.b0 o.b1 o.b2 o.b3 hl
      have h0 : (core.num.U32.from_be_bytes d).val = 4294967295 := by rw [hd]; rfl
      have hb0 : o.b0.val < 256 := o.b0.bv.isLt
      have hb1 : o.b1.val < 256 := o.b1.bv.isLt
      have hb2 : o.b2.val < 256 := o.b2.bv.isLt
      have hb3 : o.b3.val < 256 := o.b3.bv.isLt
      rw [hl]
      have e0 : o.b0 = 255#u8 := UScalar.eq_of_val_eq (by simp; omega)
      have e1 : o.b1 = 255#u8 := UScalar.eq_of_val_eq (by simp; omega)
      have e2 : o.b2 = 255#u8 := UScalar.eq_of_val_eq (by simp; omega)
      have e3 : o.b3 = 255#u8 := UScalar.eq_of_val_eq (by simp; omega)
      rw [e0, e1, e2, e3]; rfl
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
