import Ipv6EncodeSend
import Ipv6EncodeOptions
import Ipv6EncodeChain
import Ipv6EncodeWrite
import Ipv6EncodeWalk
import Ipv6Walk.Constants

/-! # The octet and fragment checks of `ipv6::valid`

The octet helpers the header checks use (`seg_mid`, `drop_mid`, `byte_mid`,
the length octets of the headers `headerOctets` writes) and `ipv6::fragment_valid`
against the Fragment rule of `hdrSeen`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip
open Ipv6EncodeDefs Ipv6EncodeSend Ipv6EncodeWalk Ipv6Walk

set_option autoImplicit false

namespace Ipv6EncodeValidFragment

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-! ## Octets, lists and scalars -/

theorem wire_len (p : Slice U8) : (wire p.val).length = p.length := by
  simp [Slice.length]

theorem ueq_iff {ty : UScalarTy} (x y : UScalar ty) : x = y ↔ x.val = y.val :=
  ⟨fun h => by rw [h], UScalar.eq_of_val_eq⟩

theorem len_lt64 (p : Slice U8) : p.length < 2 ^ 64 := by
  have h := usize_max p
  rcases System.Platform.numBits_eq with e | e <;>
    simp only [UScalarTy.Usize_numBits_eq, e] at h <;> omega

theorem seg_mid (pre X rest : Bytes) :
    seg (pre ++ X ++ rest) pre.length (pre.length + X.length) = X := by
  rw [← slice_seg]
  exact slice_prefix pre X rest

/-- The octets `seg` picks from a packet laid out as `pre`, `A`, `X`, `rest`. -/
theorem seg_mid' (pre A X rest : Bytes) (a e : Nat) (ha : a = pre.length + A.length)
    (he : e = a + X.length) : seg (pre ++ A ++ X ++ rest) a e = X := by
  subst ha he
  have h := seg_mid (pre ++ A) X rest
  rw [List.length_append] at h
  exact h

theorem drop_mid (pre X rest : Bytes) :
    (pre ++ X ++ rest).drop (pre.length + X.length) = rest := by
  have h : (pre ++ X).length = pre.length + X.length := by simp
  rw [← h]
  exact List.drop_left' rfl

/-- A byte of the packet, at `pre.length + k`, is the byte `k` of the layout `X`. -/
theorem byte_mid (p : Slice U8) (pre X rest : Bytes) (hlay : (wire p.val) = pre ++ X ++ rest)
    (k : Nat) (hk : k < X.length) :
    byteAt (wire p.val) (pre.length + k) = byteAt X k := by
  have hle : pre.length + X.length ≤ (wire p.val).length := by
    rw [hlay]; simp only [List.length_append]; omega
  have h1 : seg (wire p.val) pre.length (pre.length + X.length) = X := by
    rw [hlay]; exact seg_mid pre X rest
  have h2 := byteAt_segk (wire p.val) pre.length (pre.length + X.length) k (by omega)
  rw [h1] at h2
  exact h2.symm

theorem imo8 (x : Usize) :
    core.num.Usize.is_multiple_of x 8#usize ⦃ b => (b = true ↔ x.val % 8 = 0) ⦄ := by
  unfold core.num.Usize.is_multiple_of UScalar.is_multiple_of
  rw [WP.spec_ok]
  have h8 : (8#usize).val = 8 := rfl
  simp [h8]

/-- The length octet of a Hop-by-Hop or Destination Options header. -/
theorem octet1_opts (nh : U8) (sp : fictionet_codec.parse.Span) (d : Bytes)
    (hm : 2 + d.length ≤ 2048) :
    byteAt (headerOctets (.HopByHop nh sp) d) 1 = (2 + d.length) / 8 - 1 := by
  show byteAt (UInt8.ofNat nh.val :: UInt8.ofNat ((2 + d.length) / 8 - 1) :: d) 1 = _
  rw [byteAt_one, toNat_ofNat_lt _ (by omega)]

theorem octet1_dest (nh : U8) (sp : fictionet_codec.parse.Span) (d : Bytes)
    (hm : 2 + d.length ≤ 2048) :
    byteAt (headerOctets (.DestinationOptions nh sp) d) 1 = (2 + d.length) / 8 - 1 := by
  show byteAt (UInt8.ofNat nh.val :: UInt8.ofNat ((2 + d.length) / 8 - 1) :: d) 1 = _
  rw [byteAt_one, toNat_ofNat_lt _ (by omega)]

theorem octet1_rout (nh rt sl : U8) (sp : fictionet_codec.parse.Span) (d : Bytes)
    (hm : 4 + d.length ≤ 2048) :
    byteAt (headerOctets (.Routing nh rt sl sp) d) 1 = (4 + d.length) / 8 - 1 := by
  show byteAt (UInt8.ofNat nh.val :: UInt8.ofNat ((4 + d.length) / 8 - 1) ::
    UInt8.ofNat rt.val :: UInt8.ofNat sl.val :: d) 1 = _
  rw [byteAt_one, toNat_ofNat_lt _ (by omega)]

/-- The size of a header with a layout: its length octet gives back its size. -/
theorem size_opts (nh : U8) (sp : fictionet_codec.parse.Span) (d : Bytes)
    (hsh : Shaped (.HopByHop nh sp) d) :
    8 + 8 * ((2 + d.length) / 8 - 1) = (headerOctets (.HopByHop nh sp) d).length := by
  have h8 : (2 + d.length) % 8 = 0 := hsh.1
  have hp : 2 ≤ 2 + d.length := by omega
  simp [headerOctets]
  omega

theorem size_dest (nh : U8) (sp : fictionet_codec.parse.Span) (d : Bytes)
    (hsh : Shaped (.DestinationOptions nh sp) d) :
    8 + 8 * ((2 + d.length) / 8 - 1) = (headerOctets (.DestinationOptions nh sp) d).length := by
  have h8 : (2 + d.length) % 8 = 0 := hsh.1
  have hp : 2 ≤ 2 + d.length := by omega
  simp [headerOctets]
  omega

theorem size_rout (nh rt sl : U8) (sp : fictionet_codec.parse.Span) (d : Bytes)
    (hsh : Shaped (.Routing nh rt sl sp) d) :
    8 + 8 * ((4 + d.length) / 8 - 1) = (headerOctets (.Routing nh rt sl sp) d).length := by
  have h8 : (4 + d.length) % 8 = 0 := hsh.1
  have hp : 4 ≤ 4 + d.length := by omega
  simp [headerOctets]
  omega

theorem size_frag (nh : U8) (o : U16) (m : Bool) (i : U32) :
    (headerOctets (.Fragment nh o m i) []).length = 8 := by
  simp [headerOctets, FictionetSpec.Ip.Host.Witness.natBytes_length]

/-! ## `ipv6::fragment_valid` -/

/-- `ipv6::fragment_valid` against the Fragment rule of `hdrSeen`: the Fragment
at `at'`, the last header when `last`, with the data `body` after the chain. -/
theorem fragment_valid_spec {R : Type} (inst : ipv6.Recognizes R) (cfg : Ipv6Config)
    (hrep : Represents inst cfg) (p : Slice U8) (at' : Usize) (last : Bool)
    (fr : ipv6.Fragment) (sizes : ipv6.Sizes) (body : Bytes)
    (h40 : 40 ≤ at'.val) (hle : at'.val + 8 ≤ p.length)
    (hplen : p.length = 40 + sizes.payload.val)
    (hlast : last = true → (wire p.val).drop (at'.val + 8) = body) :
    ipv6.fragment_valid inst p at' last fr sizes ⦃ r =>
      r = (if sizes.payload.val ≤ 65535 ∧ ¬ (fr.offset.val = 0 ∧ fr.next_header.val = 0) ∧
          (¬ (fr.offset.val = 0 ∧ fr.more = false) → last = true ∧
            ¬ (fr.more = true ∧ body.length % 8 ≠ 0) ∧
            (at'.val - 40) + 8 * fr.offset.val + body.length ≤ 65535 ∧
            (fr.offset.val = 0 → chainComplete cfg fr.next_header.val body = true))
        then some (decide (¬ (fr.offset.val = 0 ∧ fr.more = false))) else none) ⦄ := by
  have hmax := len_lt64 p
  have hoffv : (UScalar.cast .Usize fr.offset : Usize).val = fr.offset.val :=
    U16.cast_Usize_val_eq _
  have hhbh : ipv6.HOP_BY_HOP.val = 0 := by rw [ProtoIp.ipv6_HOP_BY_HOP_eq]; rfl
  have hz : (0#usize).val = 0 := rfl
  unfold ipv6.fragment_valid
  rw [ProtoIp.ipv6_PAYLOAD_MAX_eq]
  simp only [lift, bind_ok]
  split
  · rename_i hp
    have hp' : ¬ sizes.payload.val ≤ 65535 := by scalar_tac
    simp only [WP.spec_ok]
    split
    · rename_i hc
      exact absurd hc.1 hp'
    · rfl
  · rename_i hp
    have hp' : sizes.payload.val ≤ 65535 := by scalar_tac
    split
    · rename_i h1
      have h1' : fr.offset.val = 0 ∧ fr.next_header.val = 0 := by
        simp [ueq_iff, hoffv, hhbh] at h1
        constructor <;> omega
      simp only [WP.spec_ok]
      split
      · rename_i hc
        exact absurd ⟨h1'.1, h1'.2⟩ hc.2.1
      · rfl
    · rename_i h1
      have hn : ¬ (fr.offset.val = 0 ∧ fr.next_header.val = 0) := by
        intro hc
        apply h1
        simp [ueq_iff, hoffv, hhbh]
        exact hc
      split
      · rename_i h2
        have hat : fr.offset.val = 0 ∧ fr.more = false := by
          simp [ueq_iff, hoffv] at h2
          exact ⟨h2.1, h2.2⟩
        simp only [WP.spec_ok]
        split
        · rename_i hc
          have hd : decide (¬ (fr.offset.val = 0 ∧ fr.more = false)) = false := by
            simp [hat]
          rw [hd]
        · rename_i hc
          exact absurd ⟨hp', hn, fun h => absurd hat h⟩ hc
      · rename_i h2
        -- not atomic: the Fragment ends the chain and its data follows (last only)
        have hnat : ¬ (fr.offset.val = 0 ∧ fr.more = false) := by
          intro hat
          apply h2
          simp [ueq_iff, hoffv, hz, hat.1, hat.2]
        have hH40 : ipv6.HEADER.val = 40 := by rw [ProtoIp.ipv6_HEADER_eq]; rfl
        have hpm : (65535#usize).val = 65535 := rfl
        split
        · rename_i hl
          have hbl : body.length + (at'.val + 8) = p.length := by
            have h := congrArg List.length (hlast hl)
            rw [List.length_drop, wire_len] at h
            omega
          have hplen : (Slice.len p).val = p.length := Slice.len_val p
          have hseg : seg (wire p.val) (at'.val + 8) p.length = body := by
            rw [← wire_len]
            unfold seg
            rw [List.take_length]
            exact hlast hl
          step as ⟨i, hi⟩
          step as ⟨i1, hi1⟩
          step as ⟨ln, hln⟩
          have hlv : i1.val = body.length := by omega
          have hlnk : ln = true ↔ body.length % 8 = 0 := by rw [hln, hlv]
          split
          · rename_i hmb
            simp only [WP.spec_ok]
            split
            · rename_i hc
              exfalso
              have hm' : fr.more = true ∧ ¬ ln = true := by simpa using hmb
              exact absurd ⟨hm'.1, fun h0 => hm'.2 (hlnk.mpr h0)⟩ (hc.2.2 hnat).2.1
            · rfl
          · rename_i hmb
            have hok : fr.more = true → ln = true := by
              intro hm
              simpa [hm] using hmb
            step as ⟨i2, hi2⟩
            step as ⟨i3, hi3⟩
            step as ⟨i4, hi4⟩
            have hsum5 : i4.val + i1.val ≤ Usize.max := by scalar_tac
            step as ⟨i5, hi5⟩
            split
            · rename_i hbig
              have hbig' : 65535 < i5.val := by scalar_tac
              simp only [WP.spec_ok]
              split
              · rename_i hc
                exfalso
                have h5 := (hc.2.2 hnat).2.2.1
                omega
              · rfl
            · rename_i hsmall
              have hsmall' : i5.val ≤ 65535 := by scalar_tac
              step as ⟨i6, hi6⟩
              have hslen : (Slice.len p).val = p.length := Slice.len_val p
              step with Ipv6Walk.chain_complete_spec inst cfg hrep p fr.next_header i6 (Slice.len p)
                (by scalar_tac) (by scalar_tac) (by scalar_tac) as ⟨b1, hb1⟩
              have hi6v : i6.val = at'.val + 8 := by scalar_tac
              rw [hi6v, hslen, hseg] at hb1
              split
              · rename_i hbad
                have hb' : fr.offset.val = 0 ∧ b1 = false := by
                  simpa [ueq_iff, hoffv, hz] using hbad
                simp only [WP.spec_ok]
                split
                · rename_i hc
                  exfalso
                  have h0 := (hc.2.2 hnat).2.2.2 hb'.1
                  rw [← hb1, hb'.2] at h0
                  simp at h0
                · rfl
              · rename_i hgood
                have hb1t : fr.offset.val = 0 → b1 = true := by
                  intro h0
                  simpa [ueq_iff, hoffv, hz, h0] using hgood
                simp only [WP.spec_ok]
                split
                · rename_i hc
                  simp [hnat]
                · rename_i hc
                  exact absurd ⟨hp', hn, fun _ => ⟨hl, fun ⟨hm, hne⟩ => hne (hlnk.mp (hok hm)),
                    by omega, fun h0 => by rw [← hb1]; exact hb1t h0⟩⟩ hc
        · rename_i hnl
          simp only [WP.spec_ok]
          split
          · rename_i hc
            have hnat : ¬ (fr.offset.val = 0 ∧ fr.more = false) := by
              intro hat
              apply h2
              simp [ueq_iff, hoffv, hz, hat.1, hat.2]
            exact absurd (hc.2.2 hnat).1 hnl
          · rfl

end Ipv6EncodeValidFragment
