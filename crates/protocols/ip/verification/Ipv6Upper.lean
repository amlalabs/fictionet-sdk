import FictionetProtoIp
import Ip.Facts.HostRules
import Ipv6Walk
import Ipv6Walk.Constants

/-! # Walking a quoted or rejected IPv6 packet's header chain (RFC 4443 2.4(d)-(e))

`ipv6::upper` walks the IPv6 extension-header chain from `(next, at)` without
applying option or routing-header receive checks, stopping at the first
upper-layer protocol, or returning `none` on ESP, No Next Header, a non-initial
fragment, a misaligned AH header, or truncation.

This is `rfc/ip`'s `FictionetSpec.Ip.Host.quotedUpper` (used by
`quotedProtocol6` for RFC 4443 2.4(d) error demultiplexing and `icmpErrorPacket`
for RFC 4443 2.4(e.1)-(e.2) error suppression). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace Ipv6Upper

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

private theorem fragment_offset_spec (q : Slice U8) (at' : Usize) (hle : at'.val ≤ q.length) :
    ipv6.fragment_offset q at' ⦃ o => o.val = be16 (wire q.val) (at'.val + 2) / 8 ⦄ := by
  have hlen : (wire q.val).length = q.length := by simp [Slice.length]
  unfold ipv6.fragment_offset
  step with Ipv6Walk.bounded_spec q at' 2#usize (Slice.len q) hle (by simp [Slice.len, Slice.length]) as ⟨b2, hb2⟩
  step as ⟨hi, hhi⟩
  step with Ipv6Walk.bounded_spec q at' 3#usize (Slice.len q) hle (by simp [Slice.len, Slice.length]) as ⟨b3, hb3⟩
  step as ⟨lo, hlo⟩
  step as ⟨sh, hsh, _⟩
  step as ⟨orv, horv⟩
  step as ⟨res, hres⟩
  have hb2' : b2.val = byteAt (wire q.val) (at'.val + 2) := by
    rw [hb2, Ipv6Walk.byteAt_seg _ _ _ _]
    have hql : q.len.val = q.length := by simp [Slice.len, Slice.length]
    rw [hql]
    by_cases h : at'.val + 2 < q.length
    · simp [h]
    · simp only [h, ↓reduceIte]
      unfold byteAt
      rw [List.getElem?_eq_none (by rw [hlen]; omega)]
      rfl
  have hb3' : b3.val = byteAt (wire q.val) (at'.val + 3) := by
    rw [hb3, Ipv6Walk.byteAt_seg _ _ _ _]
    have hql : q.len.val = q.length := by simp [Slice.len, Slice.length]
    rw [hql]
    by_cases h : at'.val + 3 < q.length
    · simp [h]
    · simp only [h, ↓reduceIte]
      unfold byteAt
      rw [List.getElem?_eq_none (by rw [hlen]; omega)]
      rfl
  have h2lt : b2.val < 256 := Ipv6Walk.bits_lt b2
  have h3lt : b3.val < 256 := Ipv6Walk.bits_lt b3
  have hshv : sh.val = b2.val * 256 := by
    rw [hsh, hhi, U8.cast_U16_val_eq, Nat.shiftLeft_eq]
    rw [show (2 : Nat) ^ 8 = 256 from rfl]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  have hlov : lo.val = b3.val := by rw [hlo, U8.cast_U16_val_eq]
  have horval : orv.val = b2.val * 256 + b3.val := by
    rw [horv, UScalar.val_or, hshv, hlov]
    exact Ipv6Walk.lor_eq_add (b2.val * 256) b3.val 8 (by omega) h3lt
  rw [hres, horval, Ipv6Walk.be16_eq, hb2', hb3']

/-- Whether the walk goes on past an Authentication Header of a length IPv6
does not allow. -/
def past : ipv6.OddAh → Bool
  | .Ends => false
  | .Skipped => true

/-- The walk's own test of `odd`. -/
private def ends (odd : ipv6.OddAh) : Result Bool :=
  match odd with
  | .Ends => ok true
  | .Skipped => ok false

private theorem ends_eq (odd : ipv6.OddAh) : ends odd = ok (!past odd) := by
  cases odd <;> rfl

private theorem walk_loop_spec (q : Slice U8) (odd : ipv6.OddAh) :
    ∀ n (next : U8) (at' : Usize) (fuel : Nat),
      q.length - at'.val ≤ n →
      q.length - at'.val < fuel →
      ipv6.walk_to_upper_loop q odd next at' ⦃ r =>
        (match r with
         | some (nh, pos) => some (nh.val, pos.val)
         | none => none) =
        quotedUpperBy (past odd) fuel (wire q.val) next.val at'.val ⦄ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro next at' fuel hle hfuel
    cases fuel with
    | zero => omega
    | succ f =>
      have hwl : (wire q.val).length = q.length := by simp [Slice.length]
      rw [ipv6.walk_to_upper_loop.eq_def]
      rw [ProtoIp.ipv6_NO_NEXT_eq, ProtoIp.ipv6_ESP_eq]
      by_cases hstop : (next = 59#u8) || (next = 50#u8)
      · simp only [hstop, ↓reduceIte, WP.spec_ok]
        have hv : next.val = 59 ∨ next.val = 50 := by
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hstop
          rcases hstop with h | h <;> [left; right] <;> rw [h] <;> rfl
        unfold quotedUpperBy
        rcases hv with h | h <;> simp [h]
      · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
        have hne59 : next.val ≠ 59 := fun h => hstop (by simp [UScalar.eq_of_val_eq (by rw [h]; rfl : next.val = (59#u8 : U8).val)])
        have hne50 : next.val ≠ 50 := fun h => hstop (by simp [UScalar.eq_of_val_eq (by rw [h]; rfl : next.val = (50#u8 : U8).val)])
        rw [Ipv6Walk.chained_eq next, bind_ok]
        by_cases hch : next.val = 0 ∨ next.val = 43 ∨ next.val = 60 ∨ next.val = 44 ∨ next.val = 51
        · have hch_t : decide (next.val = 0 ∨ next.val = 43 ∨ next.val = 60 ∨ next.val = 44 ∨ next.val = 51) = true :=
            decide_eq_true hch
          simp only [hch_t, ↓reduceIte, lift, bind_ok]
          set rest : Usize := core.num.Usize.saturating_sub (Slice.len q) at'
          have hrestv : rest.val = q.length - at'.val := by
            have h1 : rest.val = (Slice.len q).val - at'.val := by
              change (BitVec.ofNat System.Platform.numBits ((Slice.len q).val - at'.val)).toNat =
                (Slice.len q).val - at'.val
              rw [BitVec.toNat_ofNat]
              exact Nat.mod_eq_of_lt (by have := (Slice.len q).hBounds; scalar_tac)
            rw [h1]; simp [Slice.len, Slice.length]
          by_cases hlt2 : rest < 2#usize
          · simp only [hlt2, ↓reduceIte, WP.spec_ok]
            have hshort : ¬ at'.val + 2 ≤ q.length := by scalar_tac
            have hshort8 : ¬ at'.val + 8 ≤ q.length := by omega
            unfold quotedUpperBy
            rw [hwl]
            rcases hch with h | h | h | h | h <;> simp [h, hshort, hshort8]
          · simp only [hlt2, ↓reduceIte]
            have hge2 : at'.val + 2 ≤ q.length := by scalar_tac
            have hat_le : at'.val ≤ q.length := by omega
            step with fragment_offset_spec q at' hat_le as ⟨fo, hfo⟩
            rw [ProtoIp.ipv6_FRAGMENT_eq]
            by_cases hf_nz : (next = 44#u8) && (fo != 0#u16)
            · simp only [hf_nz, ↓reduceIte, WP.spec_ok]
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hf_nz
              have h44 : next.val = 44 := by rw [hf_nz.1]; rfl
              have hfonz : be16 (wire q.val) (at'.val + 2) / 8 ≠ 0 := fun e =>
                hf_nz.2 (UScalar.eq_of_val_eq (by rw [hfo, e]; rfl))
              unfold quotedUpperBy
              simp [h44, hfonz]
            · simp only [hf_nz, Bool.false_eq_true, ↓reduceIte]
              step as ⟨at1, hat1⟩
              step with Ipv6Walk.idx_spec q at1 (by scalar_tac) as ⟨b1, hb1⟩
              step with Ipv6Walk.extsize_spec next b1 as ⟨sz, hsz⟩
              step with Ipv6Walk.ahmis_eq next sz as ⟨mis, hmis⟩
              have hsz_val : sz.val =
                  if next.val = 44 then 8
                  else if next.val = 51 then 4 * (byteAt (wire q.val) (at'.val + 1) + 2)
                  else 8 * (byteAt (wire q.val) (at'.val + 1) + 1) := by
                rw [hsz, hb1, hat1]
                unfold extSize nhFragment nhAuth
                by_cases h44 : next.val = 44
                · simp [h44]
                · by_cases h51 : next.val = 51
                  · simp [h51]; omega
                  · simp [h44, h51]; omega
              change Std.bind (ends odd) _ ⦃ _ ⦄
              rw [ends_eq, bind_ok]
              by_cases hmis_t : (mis && !past odd) = true
              · simp only [hmis_t, ↓reduceIte, WP.spec_ok]
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmis_t
                obtain ⟨hmis_t, hends⟩ := hmis_t
                rw [hmis, decide_eq_true_eq] at hmis_t
                obtain ⟨h51, hbad⟩ := hmis_t
                rw [hsz_val] at hbad
                simp only [show ¬ (51 = 44) by omega, h51, ↓reduceIte] at hbad
                unfold quotedUpperBy
                rw [hwl]
                simp [h51, hge2, hbad, hends]
              · simp only [hmis_t]
                have hmis_f : ¬ (past odd = false ∧ next.val = 51 ∧ (sz.val < 12 ∨ sz.val % 8 ≠ 0)) := by
                  intro h; exact hmis_t (by rw [hmis, h.1, decide_eq_true h.2]; rfl)
                by_cases hbig : sz > rest
                · simp only [hbig, ↓reduceIte]
                  have hgt : ¬ at'.val + sz.val ≤ q.length := by scalar_tac
                  unfold quotedUpperBy
                  rw [hwl]
                  rcases hch with h | h | h | h | h
                  · have hsz' : sz.val = 8 * (byteAt (wire q.val) (at'.val + 1) + 1) := by
                      rw [hsz_val]; simp [h]
                    rw [hsz'] at hgt
                    simp [h, hge2, hgt]
                  · have hsz' : sz.val = 8 * (byteAt (wire q.val) (at'.val + 1) + 1) := by
                      rw [hsz_val]; simp [h]
                    rw [hsz'] at hgt
                    simp [h, hge2, hgt]
                  · have hsz' : sz.val = 8 * (byteAt (wire q.val) (at'.val + 1) + 1) := by
                      rw [hsz_val]; simp [h]
                    rw [hsz'] at hgt
                    simp [h, hge2, hgt]
                  · have hsz' : sz.val = 8 := by rw [hsz_val]; simp [h]
                    rw [hsz'] at hgt
                    simp [h, hgt]
                  · have hsz' : sz.val = 4 * (byteAt (wire q.val) (at'.val + 1) + 2) := by
                      rw [hsz_val]; simp [h]
                    rw [hsz'] at hgt hmis_f
                    cases hpast : past odd with
                    | true => simp [h, hge2, hgt]
                    | false =>
                      have hok : ¬ (4 * (byteAt (wire q.val) (at'.val + 1) + 2) < 12 ∨
                          4 * (byteAt (wire q.val) (at'.val + 1) + 2) % 8 ≠ 0) :=
                        fun hc => hmis_f ⟨hpast, h, hc⟩
                      simp [h, hge2, hok, hgt]
                · simp only [hbig, Bool.false_eq_true, ↓reduceIte]
                  have hfit : at'.val + sz.val ≤ q.length := by scalar_tac
                  have hsz_ge8 : 8 ≤ sz.val := by
                    rw [hsz_val]
                    split_ifs <;> omega
                  step with Ipv6Walk.idx_spec q at' (by omega) as ⟨nx1, hnx1⟩
                  step as ⟨at_next, hat_next⟩
                  have hlt_n : q.length - at_next.val < n := by omega
                  have hlt_f : q.length - at_next.val < f := by omega
                  have hrec := ih (q.length - at_next.val) hlt_n nx1 at_next f (le_refl _) hlt_f
                  apply WP.spec_mono hrec
                  intro r hr
                  rw [hr, hnx1, hat_next]
                  conv_rhs => unfold quotedUpperBy
                  rw [hwl]
                  rcases hch with h | h | h | h | h
                  · have hsz' : sz.val = 8 * (byteAt (wire q.val) (at'.val + 1) + 1) := by
                      rw [hsz_val]; simp [h]
                    rw [hsz'] at hfit ⊢
                    simp [h, hge2, hfit]
                  · have hsz' : sz.val = 8 * (byteAt (wire q.val) (at'.val + 1) + 1) := by
                      rw [hsz_val]; simp [h]
                    rw [hsz'] at hfit ⊢
                    simp [h, hge2, hfit]
                  · have hsz' : sz.val = 8 * (byteAt (wire q.val) (at'.val + 1) + 1) := by
                      rw [hsz_val]; simp [h]
                    rw [hsz'] at hfit ⊢
                    simp [h, hge2, hfit]
                  · have hsz' : sz.val = 8 := by rw [hsz_val]; simp [h]
                    have hfo0 : be16 (wire q.val) (at'.val + 2) / 8 = 0 := by
                      by_contra hnz
                      apply hf_nz
                      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
                      exact ⟨UScalar.eq_of_val_eq (by rw [h]; rfl),
                        fun e => hnz (by rw [← hfo, e]; rfl)⟩
                    rw [hsz'] at hfit ⊢
                    simp [h, hfit, hfo0]
                  · have hsz' : sz.val = 4 * (byteAt (wire q.val) (at'.val + 1) + 2) := by
                      rw [hsz_val]; simp [h]
                    rw [hsz'] at hfit hmis_f ⊢
                    cases hpast : past odd with
                    | true => simp [h, hge2, hfit]
                    | false =>
                      have hok : ¬ (4 * (byteAt (wire q.val) (at'.val + 1) + 2) < 12 ∨
                          4 * (byteAt (wire q.val) (at'.val + 1) + 2) % 8 ≠ 0) :=
                        fun hc => hmis_f ⟨hpast, h, hc⟩
                      simp [h, hge2, hok, hfit]
        · have hch_f : decide (next.val = 0 ∨ next.val = 43 ∨ next.val = 60 ∨ next.val = 44 ∨ next.val = 51) = false :=
            decide_eq_false hch
          simp only [hch_f, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          push Not at hch
          obtain ⟨h0, h43, h60, h44, h51⟩ := hch
          unfold quotedUpperBy
          simp [h0, h43, h60, h44, h51, hne50, hne59]

/-- **RFC 4443 2.4(d)-(e): structural walk to the upper-layer protocol.**
`ipv6::upper` starting at `(next, at)` returns exactly `rfc/ip`'s `quotedUpper`
for any fuel strictly larger than `q.length - at`. -/
theorem ipv6_upper (q : Slice U8) (next : U8) (at' : Usize) (fuel : Nat)
    (hf : q.length - at'.val < fuel) :
    ipv6.upper q next at' ⦃ r =>
      (match r with
       | some (nh, pos) => some (nh.val, pos.val)
       | none => none) =
      quotedUpper fuel (wire q.val) next.val at'.val ⦄ :=
  walk_loop_spec q .Ends (q.length - at'.val) next at' fuel (le_refl _) hf

/-- **RFC 4443 2.4 (e.1), (e.2): the walk that looks for an ICMPv6 error.**
`ipv6::upper_skipping_ah` returns exactly `quotedUpperBy true`: an
Authentication Header of any length is stepped over by its length octet. -/
theorem ipv6_upper_skipping_ah (q : Slice U8) (next : U8) (at' : Usize) (fuel : Nat)
    (hf : q.length - at'.val < fuel) :
    ipv6.upper_skipping_ah q next at' ⦃ r =>
      (match r with
       | some (nh, pos) => some (nh.val, pos.val)
       | none => none) =
      quotedUpperBy true fuel (wire q.val) next.val at'.val ⦄ :=
  walk_loop_spec q .Skipped (q.length - at'.val) next at' fuel (le_refl _) hf

/-- **RFC 4443 2.4(d): protocol of a quoted IPv6 packet.** For a quoted IPv6
packet (`q.length ≥ 40` and version 6), `ipv6::upper` from the Next Header
octet at offset 40 gives `quotedProtocol6`. -/
theorem ipv6_quoted_protocol (q : Slice U8) (h40 : 40 ≤ q.length)
    (hv6 : byteAt (wire q.val) 0 / 16 = 6) (nh : U8) (hnh : nh.val = byteAt (wire q.val) 6) :
    ipv6.upper q nh 40#usize ⦃ r =>
      (match r with
       | some (p, pos) => some (p.val, pos.val)
       | none => none) =
      quotedProtocol6 (wire q.val) ⦄ := by
  have hlen : (wire q.val).length = q.length := by simp [Slice.length]
  have h := ipv6_upper q nh 40#usize q.length (by change q.length - 40 < q.length; omega)
  apply WP.spec_mono h
  intro r hr
  rw [hr, hnh]
  unfold quotedProtocol6
  simp [hlen, h40, hv6]

end Ipv6Upper
