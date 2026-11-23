import IpProtoSpec
import IpReassemble4

/-!
# RFC 791 §3.2 IPv4 TX Fragmentation Positive & Negative Witnesses

Concrete machine-checked **positive** and **negative** witnesses for
`Ipv4Fragmentation` and `Ipv4MustNotFragment` (RFC 791 section 3.2):

* Positive 1: 2-fragment split of a 60-byte payload over MTU 68 (`chunk = 48`,
  frag 0 = 48 bytes at offset 0 with `MF = true`, frag 1 = 12 bytes at offset
  6 with `MF = false`, both sharing `identification = 42`, `DF = false`).
* Positive 2: 3-fragment split of a 100-byte payload over MTU 68 (`48 + 48 + 4`,
  offsets `0, 6, 12`, `MF = true, true, false`).
* Positive 3: `Ipv4MustNotFragment` holds when `DF = true` and `totalLength > mtu`.
* Negative 1: `DF = true` is rejected by `Ipv4Fragmentation`.
* Negative 2: Non-final fragment with `MF = false` is rejected.
* Negative 3: Non-final fragment whose payload is not 8-byte aligned (50 bytes)
  is rejected.
* Negative 4: Fragment with mismatched `identification` is rejected.
* Negative 5: Fragment exceeding `mtu` is rejected.
* Negative 6: `mtu < 68` (below RFC 791 section 3.2 minimum) is rejected.
-/

set_option autoImplicit false

namespace FictionetSpec.Ip.TxFragWitnesses

open FictionetSpec.Ip
open FictionetSpec.Ip.Witness

/-- Build a 20-octet no-options IPv4 datagram wire representation with valid
checksum from `(id, df, mf, fragOffUnits, payload)`. -/
def mkV4Wire (id : Nat) (df mf : Bool) (offUnits : Nat) (payload : Bytes) : Bytes :=
  let total := 20 + payload.length
  let flags : Nat :=
    (if df then 0x4000 else 0) + (if mf then 0x2000 else 0) + (offUnits % 8192)
  let hdr := withChecksum
    [0x45, 0, UInt8.ofNat (total / 256), UInt8.ofNat (total % 256),
     UInt8.ofNat (id / 256), UInt8.ofNat (id % 256),
     UInt8.ofNat (flags / 256), UInt8.ofNat (flags % 256),
     64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2] 10
  hdr ++ payload

def mkV4Dg (id : Nat) (df mf : Bool) (offUnits : Nat) (payload : Bytes) : Ipv4Datagram :=
  Witness.meaningOf (mkV4Wire id df mf offUnits payload)

private theorem mkV4Wire_encodes (id : Nat) (df mf : Bool) (offUnits : Nat) (payload : Bytes)
    (hp : plainValid (mkV4Wire id df mf offUnits payload) = true)
    (hlen : (mkV4Wire id df mf offUnits payload).length =
      v4TotalLength (mkV4Wire id df mf offUnits payload))
    (hsum : (mkV4Wire id df mf offUnits payload).take
        (v4HeaderLen (mkV4Wire id df mf offUnits payload)) =
      withChecksum ((mkV4Wire id df mf offUnits payload).take
        (v4HeaderLen (mkV4Wire id df mf offUnits payload))) 10)
    (hm : ipv4Meaning (mkV4Wire id df mf offUnits payload) true =
      some (mkV4Dg id df mf offUnits payload))
    (hopts : (mkV4Dg id df mf offUnits payload).header.options = []) :
    Ipv4Encodes (mkV4Dg id df mf offUnits payload) (mkV4Wire id df mf offUnits payload) := by
  refine ⟨plainValid_valid hp true, hlen, hsum, ?_, hm⟩
  rw [hopts]; intro o ho; cases ho

def pay60 : Bytes := List.replicate 60 0x41
def pay48 : Bytes := List.replicate 48 0x41
def pay12 : Bytes := List.replicate 12 0x41
def pay50 : Bytes := List.replicate 50 0x41
def pay10 : Bytes := List.replicate 10 0x41
def pay100 : Bytes := List.replicate 100 0x42
def pay48b : Bytes := List.replicate 48 0x42
def pay4b : Bytes := List.replicate 4 0x42

def orig60 : Ipv4Datagram := mkV4Dg 42 false false 0 pay60
def orig60Df : Ipv4Datagram := mkV4Dg 42 true false 0 pay60
def frag0_48 : Ipv4Datagram := mkV4Dg 42 false true 0 pay48
def frag1_12 : Ipv4Datagram := mkV4Dg 42 false false 6 pay12

def orig100 : Ipv4Datagram := mkV4Dg 99 false false 0 pay100
def f3_0 : Ipv4Datagram := mkV4Dg 99 false true 0 pay48b
def f3_1 : Ipv4Datagram := mkV4Dg 99 false true 6 pay48b
def f3_2 : Ipv4Datagram := mkV4Dg 99 false false 12 pay4b

private theorem orig60_enc : Ipv4Encodes orig60 (mkV4Wire 42 false false 0 pay60) :=
  mkV4Wire_encodes 42 false false 0 pay60
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem frag0_48_enc : Ipv4Encodes frag0_48 (mkV4Wire 42 false true 0 pay48) :=
  mkV4Wire_encodes 42 false true 0 pay48
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem frag1_12_enc : Ipv4Encodes frag1_12 (mkV4Wire 42 false false 6 pay12) :=
  mkV4Wire_encodes 42 false false 6 pay12
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Positive witness 1 (RFC 791 §3.2): valid 2-fragment split of a 60-byte
payload over MTU 68 (`48 + 12`, offsets `0` and `6`, `MF = true` then `false`). -/
theorem tx_frag_pos_two_fragments_mtu68 :
    Ipv4Fragmentation 68 orig60 [frag0_48, frag1_12] := by
  refine ⟨by decide +kernel, by decide, by decide, ⟨_, orig60_enc⟩, by decide +kernel, ?_⟩
  intro i f hi
  match i with
  | 0 =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    refine ⟨⟨_, frag0_48_enc⟩, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  | 1 =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    refine ⟨⟨_, frag1_12_enc⟩, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  | n + 2 => simp at hi

/-- Positive witness 2 (RFC 791 §3.2): valid 3-fragment split of a 100-byte
payload over MTU 68 (`48 + 48 + 4`, offsets `0, 6, 12`, `MF = true, true, false`). -/
theorem tx_frag_pos_three_fragments_mtu68 :
    Ipv4Fragmentation 68 orig100 [f3_0, f3_1, f3_2] := by
  have heOrig : Ipv4Encodes orig100 (mkV4Wire 99 false false 0 pay100) :=
    mkV4Wire_encodes 99 false false 0 pay100
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have he0 : Ipv4Encodes f3_0 (mkV4Wire 99 false true 0 pay48b) :=
    mkV4Wire_encodes 99 false true 0 pay48b
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have he1 : Ipv4Encodes f3_1 (mkV4Wire 99 false true 6 pay48b) :=
    mkV4Wire_encodes 99 false true 6 pay48b
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have he2 : Ipv4Encodes f3_2 (mkV4Wire 99 false false 12 pay4b) :=
    mkV4Wire_encodes 99 false false 12 pay4b
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨by decide +kernel, by decide, by decide, ⟨_, heOrig⟩, by decide +kernel, ?_⟩
  intro i f hi
  match i with
  | 0 =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
    refine ⟨⟨_, he0⟩, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  | 1 =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
    refine ⟨⟨_, he1⟩, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  | 2 =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
    refine ⟨⟨_, he2⟩, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  | n + 3 => simp at hi

/-- Positive witness 3 (RFC 791 §3.2 / RFC 792): an 80-byte datagram with
`DF = true` over MTU 68 satisfies `Ipv4MustNotFragment`. -/
theorem tx_frag_pos_df_must_not_fragment :
    Ipv4MustNotFragment 68 orig60Df := by
  unfold Ipv4MustNotFragment orig60Df; decide +kernel

/-- Negative witness 1 (RFC 791 §3.2): `DF = true` forbids fragmentation for
any fragment list. -/
theorem tx_frag_neg_df_forbids_fragmentation (frags : List Ipv4Datagram) :
    ¬ Ipv4Fragmentation 68 orig60Df frags := by
  intro h
  have h1 : orig60Df.header.df = false := h.1
  have hdf : orig60Df.header.df = true := by unfold orig60Df; decide +kernel
  rw [hdf] at h1
  cases h1

/-- Negative witness 2 (RFC 791 §3.2): omitting `MF = true` on a non-final
fragment is rejected by `Ipv4Fragmentation`. -/
theorem tx_frag_neg_missing_mf_rejected :
    ¬ Ipv4Fragmentation 68 orig60 [mkV4Dg 42 false false 0 pay48, frag1_12] := by
  intro h
  have h0 := h.2.2.2.2.2 0 (mkV4Dg 42 false false 0 pay48) rfl
  have hmf : (mkV4Dg 42 false false 0 pay48).header.mf = true := (h0.2.2.2.2.1 (by decide)).1
  have hf : (mkV4Dg 42 false false 0 pay48).header.mf = false := by decide +kernel
  rw [hf] at hmf; cases hmf

/-- Negative witness 3 (RFC 791 §3.2): non-8-byte-aligned non-final fragment
(50 bytes) is rejected by `Ipv4Fragmentation`. -/
theorem tx_frag_neg_unaligned_chunk_rejected :
    ¬ Ipv4Fragmentation 100 orig60
        [mkV4Dg 42 false true 0 pay50, mkV4Dg 42 false false 6 pay10] := by
  intro h
  have h0 := h.2.2.2.2.2 0 (mkV4Dg 42 false true 0 pay50) rfl
  have hal := (h0.2.2.2.2.1 (by decide)).2
  revert hal; decide +kernel

/-- Negative witness 4 (RFC 791 §3.2): changing the `identification` field on
fragment 1 (`43 ≠ 42`) is rejected by `Ipv4Fragmentation`. -/
theorem tx_frag_neg_mismatched_id_rejected :
    ¬ Ipv4Fragmentation 68 orig60 [frag0_48, mkV4Dg 43 false false 6 pay12] := by
  intro h
  have h1 := h.2.2.2.2.2 1 (mkV4Dg 43 false false 6 pay12) rfl
  have hid := h1.2.2.2.2.2.2.2.2.2.1
  revert hid; decide +kernel

/-- Negative witness 5 (RFC 791 §3.2): a single unfragmented 80-byte datagram
exceeding `mtu = 68` is rejected by `Ipv4Fragmentation`. -/
theorem tx_frag_neg_exceeds_mtu_rejected :
    ¬ Ipv4Fragmentation 68 orig60 [orig60] := by
  intro h
  have h0 := h.2.2.2.2.2 0 orig60 rfl
  have hle := h0.2.2.2.2.2.2.1
  revert hle; decide +kernel

/-- Negative witness 6 (RFC 791 §3.2): MTU below 68 octets is rejected by
`Ipv4Fragmentation`. -/
theorem tx_frag_neg_mtu_below_68_rejected (frags : List Ipv4Datagram) :
    ¬ Ipv4Fragmentation 60 orig60 frags := by
  intro h
  have := h.2.2.1
  omega

end FictionetSpec.Ip.TxFragWitnesses
