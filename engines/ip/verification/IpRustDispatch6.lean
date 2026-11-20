import IpRustWalk6
import IpRustReassembly6
import IpRustPortUnreachable6

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

set_option linter.unusedSimpArgs false

namespace IpRust

open FictionetSpec.Ip (byteAt)

/-- `error_limit6` is `IpSpec.errorLimit6` (RFC 2675 3). -/
theorem error_limit6_spec (p : Slice U8) (limit : Usize) :
    ∃ n, walk6.error_limit6 p limit = ok n ∧ n.val = IpSpec.errorLimit6 (octets p.val) limit.val := by
  have jumbo : walk6.jumbo_unbounded p =
      ok (FictionetSpec.Ip.v6PayloadLength (octets p.val) == 0 &&
        (IpSpec.validJumbo6 (octets p.val)).isNone) := by
    simpa [walk6.missing_jumbo, missingJumbo, orderFirst] using
      missing_jumbo_spec p 0#u8 .First
  obtain ⟨nh, hnh, nhv⟩ := byte_at_spec p 6#usize
  have nhv' : nh.val = byteAt (octets p.val) 6 := by simpa using nhv
  unfold walk6.error_limit6
  rw [hnh, bind_ok]
  by_cases nz : nh != 0#u8
  · have nonzero : byteAt (octets p.val) 6 ≠ 0 := by
      rw [← nhv']; simpa [u_eq] using nz
    exact ⟨limit, by simp [nz], by simp [IpSpec.errorLimit6, nonzero]⟩
  · have zero : byteAt (octets p.val) 6 = 0 := by
      rw [← nhv']; simpa [u_eq] using nz
    by_cases base : FictionetSpec.Ip.v6PayloadLength (octets p.val) = 0 <;>
      cases j : IpSpec.validJumbo6 (octets p.val) <;>
      simp [nz, jumbo, IpSpec.errorLimit6, zero, base, j,
        octets_length]

set_option linter.unusedVariables false in
/-- The specific destination of an IPv6 packet (`IpSpec.SpecDest`, RFC 1122 3.2.1.3
with RFC 4291 2.7): the destination itself, or for a multicast destination this
node's first unicast address, if any. -/
theorem spec_dest6_spec {B Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (valid : (conf s.config Q S F H).Valid) (dst : U128) :
    ∃ o, receive.Ip.spec_dest6 inst s dst = ok o ∧
      IpSpec.SpecDest (conf s.config Q S F H) true (a16 dst) (optAddr o) ∧
      ∀ a, o = some a → ∃ x, a = .V6 x := by
  unfold receive.Ip.spec_dest6
  rw [multicast6_spec, bind_ok]
  unfold IpSpec.SpecDest
  cases g : IpSpec.multicast6 (a16 dst)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨some (.V6 dst), rfl, by simp [optAddr, addr], fun a e => ⟨dst, ?_⟩⟩
    simp only [Option.some.injEq] at e
    exact e.symm
  · simp only [↓reduceIte]
    obtain ⟨n, hn, hnv⟩ := count_spec core.marker.CopyU128 s.config.own6
    have hl := min_len_eq s.config.own6 n hnv
    rw [hn, bind_ok]
    by_cases zero : n = 0#usize
    · simp only [zero, ↓reduceIte]
      have empty : listed s.config.own6 = [] := by rw [hl, zero]; simp
      refine ⟨none, rfl, ?_, ?_⟩
      · simp [optAddr, conf, empty]
      · intro a e; cases e
    · have pos : 0 < n.val := by
        have : n.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq (by simpa using h))
        omega
      simp only [zero, ↓reduceIte]
      obtain ⟨x, hx, hxv⟩ := index_ok s.config.own6.items 0#usize (by simp)
      rw [hx, bind_ok]
      have mem : x ∈ listed s.config.own6 := by
        rw [hl]
        have e : (s.config.own6.items.val.take n.val)[0]? = some x := by
          rw [List.getElem?_take]
          simp only [pos, ↓reduceIte]
          simpa using hxv
        exact List.mem_of_getElem? e
      have own : (conf s.config Q S F H).own6 (a16 x) = true :=
        (own6_listed s.config Q S F H x).mpr mem
      refine ⟨some (.V6 x), rfl, ⟨fun a e => ?_, fun e => ?_⟩,
        fun a e => ⟨x, ?_⟩⟩
      · simp only [optAddr, addr, Option.some.injEq] at e
        subst e
        exact own
      · simp [optAddr] at e
      · simp only [Option.some.injEq] at e
        exact e.symm

/-- RFC 4443 2.4: the ICMPv6 types taken here. -/
theorem known_icmp6_spec (kind : U8) :
    receive6.known_icmp6 kind = ok (decide (kind.val < 128 ∨ kind.val = 128 ∨ kind.val = 129 ∨
      kind.val = 130 ∨ kind.val = 131 ∨ kind.val = 132 ∨ kind.val = 143)) := by
  unfold receive6.known_icmp6
  by_cases small : kind < 128#u8
  · have h : kind.val < 128 := small
    simp [small, h]
  · have h : ¬ kind.val < 128 := small
    simp only [small, ↓reduceIte]
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq, u_eq]
    simp only [h, false_or]
    tauto

private theorem checksum_head_loop (src dst : U128) (n : Nat) :
    ∀ (i : Usize) (head : Array U8 40#usize), i.val ≤ 16 → 16 - i.val = n →
    (∀ j, (head.val[j]?).map UScalar.val =
      if j < i.val then some (src.val / 256 ^ (15 - j) % 256)
      else if 16 ≤ j ∧ j < 16 + i.val then some (dst.val / 256 ^ (31 - j) % 256)
      else if j < 40 then some 0 else none) →
    ∃ out, receive.icmp_checksum_ok_loop src dst head i = ok out ∧
      ∀ j, (out.val[j]?).map UScalar.val =
        if j < 16 then some (src.val / 256 ^ (15 - j) % 256)
        else if j < 32 then some (dst.val / 256 ^ (31 - j) % 256)
        else if j < 40 then some 0 else none := by
  induction n with
  | zero =>
    intro i head hi hn inv
    have iv : i.val = 16 := by omega
    refine ⟨head, ?_, ?_⟩
    · rw [receive.icmp_checksum_ok_loop]
      simp [UScalar.lt_equiv, iv]
    · intro j
      rw [inv j, iv]
      split_ifs <;> simp_all
  | succ n ih =>
    intro i head hi hn inv
    have ilt : i.val < 16 := by omega
    obtain ⟨m, hm, hmv⟩ := ok_of_spec
      (UScalar.mul_spec (x := 8#usize) (y := i) (by scalar_tac))
    have mv : m.val = 8 * i.val := by simpa using hmv
    obtain ⟨k, hk, hkv⟩ := ok_of_spec
      (UScalar.sub_spec (x := 120#usize) (y := m) (by simp [mv]; omega))
    have kv : k.val = 120 - 8 * i.val := by simpa [mv] using hkv.1
    have klt : k.val < 128 := by omega
    obtain ⟨s, hs, hsv, _⟩ := ok_of_spec
      (UScalar.ShiftRight_spec src k (by simpa using klt))
    obtain ⟨d, hd, hdv, _⟩ := ok_of_spec
      (UScalar.ShiftRight_spec dst k (by simpa using klt))
    have poweq : 2 ^ k.val = 256 ^ (15 - i.val) := by
      rw [kv, show 120 - 8 * i.val = 8 * (15 - i.val) by omega, Nat.pow_mul]
    have sv : (UScalar.cast .U8 s).val = src.val / 256 ^ (15 - i.val) % 256 := by
      rw [cast8_val, hsv, Nat.shiftRight_eq_div_pow, poweq]
    have dv : (UScalar.cast .U8 d).val = dst.val / 256 ^ (15 - i.val) % 256 := by
      rw [cast8_val, hdv, Nat.shiftRight_eq_div_pow, poweq]
    obtain ⟨j, hj, hjv⟩ := ok_of_spec
      (UScalar.add_spec (x := 16#usize) (y := i) (by scalar_tac))
    have jv : j.val = 16 + i.val := by simpa using hjv
    obtain ⟨next, hnext, hnextv⟩ := ok_of_spec
      (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have nextv : next.val = i.val + 1 := by simpa using hnextv
    let head1 := head.set i (UScalar.cast .U8 s)
    let head2 := head1.set j (UScalar.cast .U8 d)
    have inv2 : ∀ x, (head2.val[x]?).map UScalar.val =
        if x < next.val then some (src.val / 256 ^ (15 - x) % 256)
        else if 16 ≤ x ∧ x < 16 + next.val then some (dst.val / 256 ^ (31 - x) % 256)
        else if x < 40 then some 0 else none := by
      intro x
      have hlen : head.val.length = 40 := by simp
      by_cases xs : x = i.val
      · subst x
        simp [head2, head1, Array.set_val_eq, List.getElem?_set, hlen, jv, nextv, sv,
          show i.val < 40 by omega,
          show ¬ 16 + i.val = i.val by omega]
      · by_cases xd : x = 16 + i.val
        · subst x
          simp [head2, head1, Array.set_val_eq, List.getElem?_set, hlen, jv, nextv, dv,
            show 16 + i.val < 40 by omega,
            show ¬ 16 + i.val < i.val + 1 by omega,
            show 31 - (16 + i.val) = 15 - i.val by omega]
        · simp only [head2, head1, Array.set_val_eq, List.getElem?_set]
          simp only [jv, show ¬ i.val = x by omega,
            show ¬ 16 + i.val = x by omega, ↓reduceIte, inv x, nextv]
          split_ifs <;> simp_all <;> omega
    obtain ⟨out, hout, outv⟩ := ih next head2 (by omega) (by omega) inv2
    refine ⟨out, ?_, outv⟩
    rw [receive.icmp_checksum_ok_loop]
    simp only [show i < 16#usize from (UScalar.lt_equiv _ _).mpr (by simpa using ilt),
      ↓reduceIte, hm, bind_ok, hk, hs, lift, hd, hj, hnext]
    rw [update_ok head i _ (by simp; omega), bind_ok,
      update_ok head1 j _ (by simp; omega), bind_ok]
    exact hout

/-- RFC 4443 2.3 and RFC 8200 8.1: the ICMPv6 checksum over the pseudo header. -/
theorem icmp_checksum6_spec (sl : Slice U8) (src dst : U128) :
    ∃ b, receive.icmp_checksum_ok sl (some (src, dst)) = ok b ∧
      (b = true ↔ FictionetSpec.Ip.ChecksumVerifies
        (a16 src ++ a16 dst ++ FictionetSpec.Ip.natBytes 4 sl.val.length ++
          [0, 0, 0, 58] ++ octets sl.val)) := by
  obtain ⟨head, hhead, headv⟩ := checksum_head_loop src dst 16 0#usize
    (Array.repeat 40#usize 0#u8) (by simp) (by simp) (by
      intro j
      change ((List.replicate 40 0#u8)[j]?).map UScalar.val = _
      rw [List.getElem?_replicate]
      by_cases hj : j < 40 <;>
        simp [hj, show ¬ (16 ≤ j ∧ j < 16) by omega])
  let length : U32 := UScalar.cast .U32 (Slice.len sl)
  have lengthv : length.val = sl.val.length % 4294967296 := by
    simp [length, cast32_val, Slice.length]
  obtain ⟨r24, h24, v24⟩ := shr32 length 24#i32 (by simp) (by simp)
  obtain ⟨r16, h16, v16⟩ := shr32 length 16#i32 (by simp) (by simp)
  obtain ⟨r8, h8, v8⟩ := shr32 length 8#i32 (by simp) (by simp)
  let head2 := head.set 32#usize (UScalar.cast .U8 r24)
  let head3 := head2.set 33#usize (UScalar.cast .U8 r16)
  let head4 := head3.set 34#usize (UScalar.cast .U8 r8)
  let head5 := head4.set 35#usize (UScalar.cast .U8 length)
  let head6 := head5.set 39#usize 58#u8
  have hz (j : Nat) (hj : 32 ≤ j) (hjl : j < 40) :
      (head.val[j]'(by simpa using hjl)).val = 0 := by
    have h := headv j
    simpa [show ¬ j < 16 by omega, show ¬ j < 32 by omega, hjl,
      List.getElem?_eq_getElem (show j < head.val.length by simpa using hjl)] using h
  have hp : octets head6.val = a16 src ++ a16 dst ++
      FictionetSpec.Ip.natBytes 4 sl.val.length ++ [0, 0, 0, 58] := by
    have modlen := natBytes_mod 4 sl.val.length
    norm_num at modlen
    rw [← modlen, ← lengthv]
    apply List.ext_getElem?
    intro j
    rw [octets_getElem?]
    simp only [head6, head5, head4, head3, head2, Array.set_val_eq, List.getElem?_set]
    have len : head.val.length = 40 := by simp
    simp only [a16, List.getElem?_append, List.length_append, natBytes_length,
      natBytes_getElem?]
    by_cases a : j < 16
    · simp [a, len, show j < 32 by omega, show j < 36 by omega,
        show j ≠ 32 by omega, show j ≠ 33 by omega, show j ≠ 34 by omega,
        show j ≠ 35 by omega, show j ≠ 39 by omega, headv j]
    · by_cases b : j < 32
      · simp [a, b, len, show j < 36 by omega, show j - 16 < 16 by omega,
          show j ≠ 32 by omega, show j ≠ 33 by omega, show j ≠ 34 by omega,
          show j ≠ 35 by omega, show j ≠ 39 by omega, headv j,
          show 15 - (j - 16) = 31 - j by omega]
      · by_cases c : j < 40
        · rcases (by omega : j = 32 ∨ j = 33 ∨ j = 34 ∨ j = 35 ∨
              j = 36 ∨ j = 37 ∨ j = 38 ∨ j = 39) with e | e | e | e | e | e | e | e <;>
            subst j <;>
            simp [len, headv, cast8_val, v24, v16, v8, hz]
        · simp [len, headv j, a, b, c, show ¬ j - 16 < 16 by omega,
            show ¬ j - 16 - 16 < 4 by omega,
            show ¬ j < 36 by omega,
            List.getElem?_eq_none
              (show ([0, 0, 0, 58] : List UInt8).length ≤ j - 36 by simp; omega),
            show j ≠ 32 by omega, show j ≠ 33 by omega, show j ≠ 34 by omega,
            show j ≠ 35 by omega, show j ≠ 39 by omega]
  obtain ⟨k1, t1, hr1, hold1⟩ := holds_slice { sum := 0#u16, odd := none }
    (Array.to_slice head6)
  obtain ⟨k2, t2, hr2, hold2⟩ := holds_slice t1 sl
  have H1 : CodecMeaning.Holds t1 head6.val := by
    simpa using hold1 [] CodecMeaning.holds_new
  have H2 := hold2 head6.val H1
  obtain ⟨v, hv, hvv⟩ := ok_of_spec
    (CodecMeaning.value_holds t2 (head6.val ++ sl.val) H2)
  refine ⟨decide (v = 0#u16), ?_, ?_⟩
  · change (do
      let head1 ← receive.icmp_checksum_ok_loop src dst (Array.repeat 40#usize 0#u8) 0#usize
      let len ← lift length
      let i1 ← len >>> 24#i32
      let b2 ← lift (UScalar.cast .U8 i1)
      let h2 ← Array.update head1 32#usize b2
      let i3 ← len >>> 16#i32
      let b3 ← lift (UScalar.cast .U8 i3)
      let h3 ← Array.update h2 33#usize b3
      let i5 ← len >>> 8#i32
      let b4 ← lift (UScalar.cast .U8 i5)
      let h4 ← Array.update h3 34#usize b4
      let b5 ← lift (UScalar.cast .U8 len)
      let h5 ← Array.update h4 35#usize b5
      let h6 ← Array.update h5 39#usize 58#u8
      let sum ← fictionet_codec.checksum.Internet.new
      let bytes ← lift (Array.to_slice h6)
      let (_, sum1) ←
        fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.run sum bytes
      let (_, sum2) ←
        fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.run sum1 sl
      let value ← fictionet_codec.checksum.Internet.value sum2
      ok (decide (value = 0#u16))) = ok (decide (v = 0#u16))
    simp only [hhead, bind_ok, lift, h24, h16, h8,
      update_ok (n := 40#usize) _ 32#usize _ (by simp),
      update_ok (n := 40#usize) _ 33#usize _ (by simp),
      update_ok (n := 40#usize) _ 34#usize _ (by simp),
      update_ok (n := 40#usize) _ 35#usize _ (by simp),
      update_ok (n := 40#usize) _ 39#usize _ (by simp), CodecMeaning.new_spec]
    change (do
      let (_, sum1) ←
        fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.run
          { sum := 0#u16, odd := none } (Array.to_slice head6)
      let (_, sum2) ←
        fictionet_codec.checksum.Internet.Insts.Fictionet_codecParseBytewise.run sum1 sl
      let value ← fictionet_codec.checksum.Internet.value sum2
      ok (decide (value = 0#u16))) = ok (decide (v = 0#u16))
    rw [hr1, pair_ok, hr2, pair_ok, hv, bind_ok]
  · have verifies : v.val = 0 ↔ FictionetSpec.Ip.ChecksumVerifies
        (a16 src ++ a16 dst ++ FictionetSpec.Ip.natBytes 4 sl.val.length ++
          [0, 0, 0, 58] ++ octets sl.val) := by
      rw [hvv, FictionetSpec.Ip.ChecksumVerifies,
        ← hp, toWire_append, toWire_octets, toWire_octets]
      unfold Wire.internetChecksum
      have range : Wire.onesSum (head6.val ++ sl.val) < 65536 := Wire.foldCarries_lt _
      omega
    change (decide (v = 0#u16) = true ↔ _)
    rw [decide_eq_true_eq]
    have zero : (v = 0#u16) ↔ v.val = 0 := by
      exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
    exact zero.trans verifies

/-! ## May an error be sent (RFC 4443 2.4(e)) -/

/-- An octet the translation reads by index inside the slice is `byteAt`. -/
theorem index_byte (p : Slice U8) (i : Usize) (h : i.val < p.val.length) :
    ∃ b, Slice.index_usize p i = ok b ∧ b.val = byteAt (octets p.val) i.val := by
  obtain ⟨b, hb, bv⟩ := ok_of_spec (Slice.index_usize_spec p i h)
  refine ⟨b, hb, ?_⟩
  have hget : (octets p.val)[i.val]? = some (octet b) := by
    simp [octets, List.getElem?_map, List.getElem?_eq_getElem h, bv]
  simp [byteAt, hget, octet_toNat]

/-- The structural walk passes headers of at least eight octets that end
inside `p`, so any fuel past `(p.length - pos) / 8` gives the same walk. -/
theorem quotedUpper_fuel (p : List UInt8) :
    ∀ (f g nh pos : Nat), (p.length - pos) / 8 < f → (p.length - pos) / 8 < g →
      IpSpec.quotedUpper f p nh pos = IpSpec.quotedUpper g p nh pos
  | 0, _, _, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, _, hg => absurd hg (Nat.not_lt_zero _)
  | f + 1, g + 1, nh, pos, hf, hg => by
    have key : ∀ n, 8 ≤ n → pos + n ≤ p.length → ∀ nh',
        IpSpec.quotedUpper f p nh' (pos + n) = IpSpec.quotedUpper g p nh' (pos + n) :=
      fun n hn hle nh' => quotedUpper_fuel p f g nh' (pos + n) (by omega) (by omega)
    simp only [IpSpec.quotedUpper]
    by_cases e : nh = 0 ∨ nh = 43 ∨ nh = 60 ∨ nh = 51
    · simp only [e, ↓reduceIte]
      by_cases two : pos + 2 ≤ p.length
      · simp only [two, ↓reduceIte]
        by_cases a : nh = 51
        · simp only [a, ↓reduceIte, true_and]
          by_cases bad : 4 * (byteAt p (pos + 1) + 2) < 12 ∨ 4 * (byteAt p (pos + 1) + 2) % 8 ≠ 0
          · simp only [bad, ↓reduceIte]
          · simp only [bad, ↓reduceIte]
            by_cases fit : pos + 4 * (byteAt p (pos + 1) + 2) ≤ p.length
            · simp only [fit, ↓reduceIte]
              exact key _ (by omega) fit _
            · simp only [fit, ↓reduceIte]
        · simp only [a, ↓reduceIte, false_and]
          by_cases fit : pos + 8 * (byteAt p (pos + 1) + 1) ≤ p.length
          · simp only [fit, ↓reduceIte]
            exact key _ (by omega) fit _
          · simp only [fit, ↓reduceIte]
      · simp only [two, ↓reduceIte]
    · simp only [e, ↓reduceIte]
      by_cases f44 : nh = 44
      · simp only [f44, ↓reduceIte]
        by_cases ok8 : pos + 8 ≤ p.length ∧ FictionetSpec.Ip.be16 p (pos + 2) / 8 = 0
        · simp only [ok8, and_self, ↓reduceIte]
          exact key 8 le_rfl ok8.1 _
        · simp only [ok8, ↓reduceIte]
      · simp only [f44, ↓reduceIte]

set_option maxHeartbeats 2000000 in
/-- `quoted_upper`'s loop with `left` steps after this one is
`IpSpec.quotedUpper` with `left + 1` fuel: every bound is tested against the
octets left after `position`, so no sum passes `usize::MAX`. -/
theorem quoted_upper_loop_spec (p : Slice U8) :
    ∀ (n : Nat) (left : Usize) (nh : U8) (position : Usize), left.val = n →
      ∃ o, receive.quoted_upper_loop p nh position left = ok o ∧
        o.map (fun x => (x.1.val, x.2.val)) =
          IpSpec.quotedUpper (n + 1) (octets p.val) nh.val position.val
  | n, left, nh, position, hn => by
    have lenb : p.val.length ≤ Usize.max := by scalar_tac
    have ol : (octets p.val).length = p.val.length := octets_length _
    -- The octets left after `position`, 0 past the end.
    obtain ⟨room, hroom, roomv⟩ : ∃ room : Usize,
        (if position > Slice.len p then ok 0#usize else Slice.len p - position) = ok room ∧
          room.val = p.val.length - position.val := by
      by_cases past : position > Slice.len p
      · have : p.val.length < position.val := past
        exact ⟨0#usize, by simp [past], by simp; omega⟩
      · have : ¬ p.val.length < position.val := past
        obtain ⟨r, hr, rv⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len p) (y := position)
          (by simp; omega))
        exact ⟨r, by simp [past, hr], by simp at rv; omega⟩
    -- The recursive call with one step fewer.
    have next : ∀ (nh1 : U8) (position1 : Usize),
        ∃ o, (if left = 0#usize then ok none
            else do
              let left1 ← left - 1#usize
              receive.quoted_upper_loop p nh1 position1 left1) = ok o ∧
          o.map (fun x => (x.1.val, x.2.val)) =
            IpSpec.quotedUpper n (octets p.val) nh1.val position1.val := by
      intro nh1 position1
      by_cases z : left = 0#usize
      · have nz : n = 0 := by rw [← hn, z]; rfl
        subst nz
        exact ⟨none, by simp [z], by simp [IpSpec.quotedUpper]⟩
      · have lp : 0 < left.val := by
          have : left.val ≠ 0 := fun h => z (UScalar.eq_of_val_eq h)
          omega
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        obtain ⟨l1, hl1, l1v⟩ := ok_of_spec (Usize.sub_spec (x := left) (y := 1#usize)
          (by simp; omega))
        obtain ⟨o, ho, ov⟩ := quoted_upper_loop_spec p m l1 nh1 position1 (by simp at l1v; omega)
        exact ⟨o, by simp [z, hl1, ho], ov⟩
    rw [receive.quoted_upper_loop]
    simp only [hroom, bind_ok]
    rw [IpSpec.quotedUpper]
    have e0 : (nh = 0#u8) = (nh.val = 0) := u_eq _ _
    have e43 : (nh = 43#u8) = (nh.val = 43) := u_eq _ _
    have e60 : (nh = 60#u8) = (nh.val = 60) := u_eq _ _
    have e51 : (nh = 51#u8) = (nh.val = 51) := u_eq _ _
    have e44 : (nh = 44#u8) = (nh.val = 44) := u_eq _ _
    have e50 : (nh = 50#u8) = (nh.val = 50) := u_eq _ _
    have e59 : (nh = 59#u8) = (nh.val = 59) := u_eq _ _
    simp only [e0, e43, e60, e51, e44, e50, e59]
    by_cases ext : nh.val = 0 ∨ nh.val = 43 ∨ nh.val = 60 ∨ nh.val = 51
    · have extb : ((decide (nh.val = 0) || decide (nh.val = 43)) || decide (nh.val = 60) ||
          decide (nh.val = 51)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; tauto
      simp only [extb, ext, ↓reduceIte]
      by_cases short : room < 2#usize
      · have : ¬ position.val + 2 ≤ (octets p.val).length := by
          have : room.val < 2 := short
          omega
        exact ⟨none, by simp [short], by simp [this]⟩
      have two : position.val + 2 ≤ (octets p.val).length := by
        have : ¬ room.val < 2 := short
        omega
      simp only [short, ↓reduceIte, two]
      obtain ⟨i1, hi1, i1v⟩ := ok_of_spec (Usize.add_spec (x := position) (y := 1#usize)
        (by simp; omega))
      have i1v' : i1.val = position.val + 1 := by simpa using i1v
      obtain ⟨u, hu, uv⟩ := index_byte p i1 (by omega)
      rw [i1v'] at uv
      have ub : u.val < 256 := by have := u.hBounds; simpa using this
      obtain ⟨nh1, hnh1, nh1v⟩ := index_byte p position (by omega)
      simp only [hi1, hu, bind_ok, lift]
      have uc : (UScalar.cast .Usize u).val = u.val := U8.cast_Usize_val_eq u
      by_cases ah : nh.val = 51
      · obtain ⟨i3, hi3, i3v⟩ := ok_of_spec (Usize.add_spec (x := UScalar.cast .Usize u)
          (y := 2#usize) (by rw [uc]; scalar_tac))
        obtain ⟨size, hsize, sizev⟩ := ok_of_spec (Usize.mul_spec (x := 4#usize) (y := i3)
          (by rw [i3v, uc]; scalar_tac))
        have sv : size.val = 4 * (byteAt (octets p.val) (position.val + 1) + 2) := by
          rw [sizev, i3v, uc, uv]; rfl
        simp only [ah, ↓reduceIte, hi3, hsize, bind_ok, true_and]
        by_cases small : size < 12#usize
        · have : 4 * (byteAt (octets p.val) (position.val + 1) + 2) < 12 := by
            rw [← sv]; exact small
          exact ⟨none, by simp [small], by simp [this]⟩
        have nsmall : ¬ 4 * (byteAt (octets p.val) (position.val + 1) + 2) < 12 := by
          rw [← sv]; exact small
        obtain ⟨i4, hi4, i4v⟩ := ok_of_spec (Usize.rem_spec (x := size) (y := 8#usize) (by simp))
        have i4v' : i4.val = size.val % 8 := by simpa using i4v
        simp only [small, ↓reduceIte, hi4, bind_ok]
        by_cases odd : i4 != 0#usize
        · have : 4 * (byteAt (octets p.val) (position.val + 1) + 2) % 8 ≠ 0 := by
            rw [← sv, ← i4v']
            simpa [u_eq] using odd
          exact ⟨none, by simp [odd], by simp [this]⟩
        have even : 4 * (byteAt (octets p.val) (position.val + 1) + 2) % 8 = 0 := by
          rw [← sv, ← i4v']
          simpa [u_eq] using odd
        simp only [odd, Bool.false_eq_true, ↓reduceIte, nsmall, even, ne_eq, not_true_eq_false,
          or_self]
        by_cases over : size > room
        · have : ¬ position.val + 4 * (byteAt (octets p.val) (position.val + 1) + 2) ≤
              (octets p.val).length := by
            have : room.val < size.val := over
            omega
          exact ⟨none, by simp [over], by simp [this]⟩
        have fit : position.val + 4 * (byteAt (octets p.val) (position.val + 1) + 2) ≤
            (octets p.val).length := by
          have : ¬ room.val < size.val := over
          omega
        obtain ⟨p1, hp1, p1v⟩ := ok_of_spec (Usize.add_spec (x := position) (y := size)
          (by omega))
        obtain ⟨o, ho, ov⟩ := next nh1 p1
        refine ⟨o, by simp only [over, ↓reduceIte, hnh1, hp1, bind_ok]; exact ho, ?_⟩
        have p1e : p1.val = position.val + size.val := by simpa using p1v
        rw [ov, nh1v, p1e, sv]
        simp [fit]
      · obtain ⟨i3, hi3, i3v⟩ := ok_of_spec (Usize.add_spec (x := UScalar.cast .Usize u)
          (y := 1#usize) (by rw [uc]; scalar_tac))
        obtain ⟨size, hsize, sizev⟩ := ok_of_spec (Usize.mul_spec (x := 8#usize) (y := i3)
          (by rw [i3v, uc]; scalar_tac))
        have sv : size.val = 8 * (byteAt (octets p.val) (position.val + 1) + 1) := by
          rw [sizev, i3v, uc, uv]; rfl
        simp only [ah, ↓reduceIte, hi3, hsize, bind_ok, false_and]
        by_cases over : size > room
        · have : ¬ position.val + 8 * (byteAt (octets p.val) (position.val + 1) + 1) ≤
              (octets p.val).length := by
            have : room.val < size.val := over
            omega
          exact ⟨none, by simp [over], by simp [this]⟩
        have fit : position.val + 8 * (byteAt (octets p.val) (position.val + 1) + 1) ≤
            (octets p.val).length := by
          have : ¬ room.val < size.val := over
          omega
        obtain ⟨p1, hp1, p1v⟩ := ok_of_spec (Usize.add_spec (x := position) (y := size)
          (by omega))
        obtain ⟨o, ho, ov⟩ := next nh1 p1
        refine ⟨o, by simp only [over, ↓reduceIte, hnh1, hp1, bind_ok]; exact ho, ?_⟩
        have p1e : p1.val = position.val + size.val := by simpa using p1v
        rw [ov, nh1v, p1e, sv]
        simp [fit]
    · have extb : ((decide (nh.val = 0) || decide (nh.val = 43)) || decide (nh.val = 60) ||
          decide (nh.val = 51)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [extb, ext, Bool.false_eq_true, ↓reduceIte]
      by_cases frag : nh.val = 44
      · simp only [frag, decide_true, ↓reduceIte]
        by_cases short : room < 8#usize
        · have : ¬ (position.val + 8 ≤ (octets p.val).length ∧
              FictionetSpec.Ip.be16 (octets p.val) (position.val + 2) / 8 = 0) := by
            have : room.val < 8 := short
            omega
          exact ⟨none, by simp [short], by simp only [this, ↓reduceIte, Option.map_none]⟩
        have eight : position.val + 8 ≤ (octets p.val).length := by
          have : ¬ room.val < 8 := short
          omega
        obtain ⟨i1, hi1, i1v⟩ := ok_of_spec (Usize.add_spec (x := position) (y := 2#usize)
          (by simp; omega))
        have i1v' : i1.val = position.val + 2 := by simpa using i1v
        obtain ⟨i2, hi2, i2v⟩ := ok_of_spec (be16_at p i1 (by omega))
        obtain ⟨i3, hi3, i3v⟩ := UScalar.div_spec i2 (y := 8#u16) (by decide)
        have q : i3.val = FictionetSpec.Ip.be16 (octets p.val) (position.val + 2) / 8 := by
          rw [i3v, i2v, i1v']; rfl
        simp only [short, ↓reduceIte, hi1, hi2, hi3, bind_ok]
        by_cases bad : i3 != 0#u16
        · have : ¬ (position.val + 8 ≤ (octets p.val).length ∧
              FictionetSpec.Ip.be16 (octets p.val) (position.val + 2) / 8 = 0) := by
            have : i3.val ≠ 0 := by simpa [u_eq] using bad
            rw [q] at this
            exact fun h => this h.2
          exact ⟨none, by simp [bad], by simp only [this, ↓reduceIte, Option.map_none]⟩
        have good : position.val + 8 ≤ (octets p.val).length ∧
            FictionetSpec.Ip.be16 (octets p.val) (position.val + 2) / 8 = 0 := by
          have : i3.val = 0 := by simpa [u_eq] using bad
          rw [q] at this
          exact ⟨eight, this⟩
        obtain ⟨nh1, hnh1, nh1v⟩ := index_byte p position (by omega)
        obtain ⟨p1, hp1, p1v⟩ := ok_of_spec (Usize.add_spec (x := position) (y := 8#usize)
          (by simp; omega))
        obtain ⟨o, ho, ov⟩ := next nh1 p1
        refine ⟨o, by simp only [bad, Bool.false_eq_true, ↓reduceIte, hnh1, hp1, bind_ok]; exact ho,
          ?_⟩
        have p1e : p1.val = position.val + 8 := by simpa using p1v
        rw [ov, nh1v, p1e]
        simp [good]
      · simp only [frag, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases stop : nh.val = 50 ∨ nh.val = 59
        · have sb : (decide (nh.val = 50) || decide (nh.val = 59)) = true := by
            simp only [Bool.or_eq_true, decide_eq_true_eq]; exact stop
          exact ⟨none, by simp [sb], by simp [stop]⟩
        · have sb : (decide (nh.val = 50) || decide (nh.val = 59)) = false := by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
          exact ⟨some (nh, position), by simp [sb], by simp [stop]⟩
  termination_by n => n
  decreasing_by omega

/-- `quoted_upper` of a slice is `IpSpec.quotedUpper` with one step more than
the slice has octets. -/
theorem quoted_upper_spec (p : Slice U8) (first : U8) (start : Usize) :
    ∃ o, receive.quoted_upper p first start = ok o ∧
      o.map (fun x => (x.1.val, x.2.val)) =
        IpSpec.quotedUpper (p.val.length + 1) (octets p.val) first.val start.val := by
  unfold receive.quoted_upper
  exact quoted_upper_loop_spec p p.val.length (Slice.len p) first start (by simp)

theorem anycast6_spec (c : config.Config) (Q S F H : Usize) (x : U128) :
    engine.Config.anycast6 c x = ok ((conf c Q S F H).anycast6 (a16 x)) := by
  unfold engine.Config.anycast6
  rw [has128_spec]
  congr 1
  cases h : (conf c Q S F H).anycast6 (a16 x)
  · have : x ∉ listed c.anycast6 := fun m => by
      rw [(anycast6_listed c Q S F H x).mpr m] at h; cases h
    simp [this]
  · simp [(anycast6_listed c Q S F H x).mp h]

set_option maxHeartbeats 1000000 in
/-- RFC 4443 2.4(e): `may_report6`, given the packet's error limit
(`error_limit6`, `IpSpec.errorLimit6`), is `IpSpec.mayReport6`. -/
theorem may_report6_spec {B Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (p : Slice U8) (limit L : Usize) (group exempt : Bool)
    (long : 40 ≤ p.val.length)
    (hL : L.val = IpSpec.errorLimit6 (octets p.val) limit.val) :
    receive.Ip.may_report6 inst s p L group exempt =
      ok (IpSpec.mayReport6 (conf s.config Q S F H) (octets p.val) limit.val group exempt) := by
  -- The quotation: the packet up to `L`.
  obtain ⟨q, hq, qv⟩ : ∃ q : Slice U8, (if L ≤ Slice.len p then
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p
        { «end» := L } else ok p) = ok q ∧ q.val = p.val.take L.val := by
    by_cases inside : L ≤ Slice.len p
    · have i' : L.val ≤ p.val.length := inside
      obtain ⟨area, harea, hareav, -⟩ := ok_of_spec
        (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := L } p
          (by simp [Slice.length]; omega))
      refine ⟨area, by simpa [inside, core.slice.index.Slice.index] using harea, ?_⟩
      simpa using hareav
    · have i' : ¬ L.val ≤ p.val.length := inside
      exact ⟨p, by simp [inside], by rw [List.take_of_length_le (by omega)]⟩
  have qo : octets q.val = (octets p.val).take L.val := by simp [qv, octets, List.map_take]
  obtain ⟨b6, hb6, b6v⟩ := byte_at_spec p 6#usize
  obtain ⟨o, ho, ov⟩ := quoted_upper_spec q b6 40#usize
  rw [qo, b6v] at ov
  simp only [show (6#usize).val = 6 from rfl, show (40#usize).val = 40 from rfl] at ov
  have ql : q.val.length = ((octets p.val).take L.val).length := by
    rw [qv]; simp [octets]
  -- The Rust test on the walk's end is the spec's `icmpErrorPacket`.
  have qlen : q.val.length ≤ L.val := by rw [qv]; exact List.length_take_le _ _
  have walk : ∀ nh pos, o = some (nh, pos) →
      IpSpec.icmpErrorPacket (conf s.config Q S F H) (octets p.val)
          (IpSpec.errorLimit6 (octets p.val) limit.val) =
        (nh.val == 58 && decide (pos.val < L.val) &&
          (decide (byteAt (octets p.val) pos.val < 128) ||
            byteAt (octets p.val) pos.val == 137)) := by
    intro nh pos e
    rw [e] at ov
    unfold IpSpec.icmpErrorPacket
    rw [← hL]
    by_cases zero : L.val = 0
    · have none_ : IpSpec.quotedUpper L.val ((octets p.val).take L.val) (byteAt (octets p.val) 6)
          40 = none := by rw [zero]; rfl
      rw [none_]
      simp [zero]
    · have same : IpSpec.quotedUpper (q.val.length + 1) ((octets p.val).take L.val)
          (byteAt (octets p.val) 6) 40 =
          IpSpec.quotedUpper L.val ((octets p.val).take L.val) (byteAt (octets p.val) 6) 40 := by
        apply quotedUpper_fuel
        · omega
        · have : ((octets p.val).take L.val).length ≤ L.val := List.length_take_le _ _
          omega
      rw [← same, ← ov]
      simp
  have none_walk : o = none →
      IpSpec.icmpErrorPacket (conf s.config Q S F H) (octets p.val)
          (IpSpec.errorLimit6 (octets p.val) limit.val) = false := by
    intro e
    rw [e] at ov
    unfold IpSpec.icmpErrorPacket
    rw [← hL]
    by_cases zero : L.val = 0
    · have none_ : IpSpec.quotedUpper L.val ((octets p.val).take L.val) (byteAt (octets p.val) 6)
          40 = none := by rw [zero]; rfl
      rw [none_]
    · have same : IpSpec.quotedUpper (q.val.length + 1) ((octets p.val).take L.val)
          (byteAt (octets p.val) 6) 40 =
          IpSpec.quotedUpper L.val ((octets p.val).take L.val) (byteAt (octets p.val) 6) 40 := by
        apply quotedUpper_fuel
        · omega
        · have : ((octets p.val).take L.val).length ≤ L.val := List.length_take_le _ _
          omega
      rw [← same, ← ov]
      rfl
  -- The addresses.
  obtain ⟨dst, hdst, dstv⟩ := be128_spec p 24#usize (by simp) (by simp; omega)
  obtain ⟨src, hsrc, srcv⟩ := be128_spec p 8#usize (by simp) (by simp; omega)
  have hd : IpSpec.destination6 (octets p.val) = a16 dst := by rw [dstv]; rfl
  have hs : IpSpec.source6 (octets p.val) = a16 src := by rw [srcv]; rfl
  have un : IpSpec.unspecified6 (a16 src) = decide (src = 0#u128) := by
    unfold IpSpec.unspecified6
    rw [Bool.eq_iff_iff, a16_zero, decide_eq_true_eq, u_eq]
    rfl
  -- The checks after the walk, the same on every path.
  have tail : (do
      let destination ← wire.be128 p 24#usize
      if exempt then do
        let source ← wire.be128 p 8#usize
        if source = 0#u128 then ok false
        else do
          let b ← engine.multicast6 source
          if b then ok false
          else do
            let b1 ← engine.Config.anycast6 s.config source
            ok (¬ b1 : Bool)
      else do
        let b ← engine.multicast6 destination
        if b || group then ok false
        else do
          let source ← wire.be128 p 8#usize
          if source = 0#u128 then ok false
          else do
            let b1 ← engine.multicast6 source
            if b1 then ok false
            else do
              let b2 ← engine.Config.anycast6 s.config source
              ok (¬ b2 : Bool)) =
      ok ((exempt || (!IpSpec.multicast6 (IpSpec.destination6 (octets p.val)) && !group)) &&
        !IpSpec.unspecified6 (IpSpec.source6 (octets p.val)) &&
        !IpSpec.multicast6 (IpSpec.source6 (octets p.val)) &&
        !(conf s.config Q S F H).anycast6 (IpSpec.source6 (octets p.val))) := by
    simp only [hdst, hsrc, bind_ok, multicast6_spec, anycast6_spec s.config Q S F H, hd, hs, un]
    cases exempt <;> cases group <;> cases IpSpec.multicast6 (a16 dst) <;>
      cases IpSpec.multicast6 (a16 src) <;> cases (conf s.config Q S F H).anycast6 (a16 src) <;>
      by_cases z : src = 0#u128 <;> simp [z]
  unfold receive.Ip.may_report6 IpSpec.mayReport6
  simp only [hq, hb6, bind_ok, ho]
  cases o with
  | none =>
    rw [none_walk rfl]
    refine tail.trans ?_
    simp
  | some x =>
    obtain ⟨nh, pos⟩ := x
    rw [walk nh pos rfl]
    simp only [uncurry_apply_pair]
    by_cases n58 : nh = 58#u8
    · have nv : nh.val = 58 := by rw [n58]; rfl
      rw [ite_eq_left n58]
      by_cases inside : pos < L
      · have iv : pos.val < L.val := inside
        obtain ⟨k, hk, kv⟩ := byte_at_spec p pos
        rw [ite_eq_left inside, hk, bind_ok]
        by_cases err : ((k < 128#u8) || (k = 137#u8)) = true
        · have : (decide (byteAt (octets p.val) pos.val < 128) ||
              byteAt (octets p.val) pos.val == 137) = true := by
            rw [← kv]
            simpa [u_eq] using err
          rw [ite_eq_left err]
          simp [nv, iv, this]
        · have : (decide (byteAt (octets p.val) pos.val < 128) ||
              byteAt (octets p.val) pos.val == 137) = false := by
            rw [← kv]
            simpa [u_eq] using err
          rw [ite_eq_right err]
          refine tail.trans ?_
          simp [this]
      · have iv : ¬ pos.val < L.val := inside
        rw [ite_eq_right inside]
        refine tail.trans ?_
        simp [iv]
    · have nv : nh.val ≠ 58 := fun h => n58 (UScalar.eq_of_val_eq h)
      rw [ite_eq_right n58]
      refine tail.trans ?_
      have nb : (nh.val == 58) = false := by simpa using nv
      simp [nb]

/-! ## The walk's silent ends -/

section Steps

variable {B : Type} (bytes : B → List U8)

theorem orderFirst_firstOf (o : walk6.Order) : orderFirst o = firstOf o := by
  cases o <;> rfl

/-- RFC 8200 4 and 4.7: a header walk that ends with No Next Header, a
silent discard or a header running past the packet frees the released rows
and takes the packet; the whole packet is the spec's `LowerStep`. -/
theorem step6_quiet {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (p0 : List UInt8) (lm : Bool) (packet : B) (at_ : receive6.Walking)
    (released : receive6.Released S)
    (w : Walk6 (conf s.config Q S F H) m p0 lm m1 (octets (bytes packet)) at_)
    (rs : Released6 s m released m1)
    (quiet : IpSpec.walkFrom (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val
        at_.nh.val at_.position.val at_.field.val (firstOf at_.order) = .noNext ∨
      IpSpec.walkFrom (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val
        at_.nh.val at_.position.val at_.field.val (firstOf at_.order) = .discard ∨
      IpSpec.walkFrom (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val
        at_.nh.val at_.position.val at_.field.val (firstOf at_.order) = .truncated) :
    ∃ s', receive6.Ip.step6 inst s packet at_ released = ok (.Done, s') ∧
      LowerStep bytes s m (.packet6 p0 lm) s' := by
  obtain ⟨sl, hsl, slv⟩ := laws.read packet
  obtain ⟨wk, hwk, wkv⟩ := walk6_spec s.config Q S F H sl at_.limit at_.nh at_.position
    at_.field at_.order
  rw [slv, orderFirst_firstOf] at wkv
  obtain ⟨s', hfree, rel', freed⟩ := free_released_spec bytes inst s m rel released rs.1 m1
    (rs.frees bytes inst rel)
  have here : ReceiveAt (conf s.config Q S F H) m1 (octets (bytes packet)) at_ m1 := by
    rcases quiet with h | h | h
    · exact .noNext _ _ _ _ _ _ _ _ _ h
    · exact .discard _ _ _ _ _ _ _ _ _ (.inl h)
    · exact .discard _ _ _ _ _ _ _ _ _ (.inr h)
  refine ⟨s', ?_, walk6_drop bytes w here rel' freed⟩
  unfold receive6.Ip.step6
  simp only [hsl, hwk, bind_ok]
  rcases quiet with h | h | h <;> rw [h] at wkv <;> cases wk <;> simp [walkOf] at wkv <;>
    simp [hfree]

/-- What `dispatch6` is given: the packet holds its IPv6 header and the walk's
`limit`, the upper-layer header starts inside it, and the packet is one IPv6
packet (Payload Length is 16 bits, a Jumbo Payload Length 32, RFC 2675 2). -/
structure Input6 (packet : B) (at_ : receive6.Walking) (position : Usize) : Prop where
  long : 40 ≤ (bytes packet).length
  inside : at_.limit.val ≤ (bytes packet).length
  header : 40 ≤ position.val
  upper : position.val ≤ at_.limit.val
  bounded : at_.limit.val ≤ 2 ^ 32 + 39

set_option maxRecDepth 4096

/-- What `dispatch6` returns from `s`, against `IpSpec.Dispatch6` from `m1`
(the machine with the released reassemblies removed) with no ICMP work:
taken, a dispatch and its drain that fit, related to the engine after;
refused, the engine unchanged while a dispatch and its drain exist and none of
them fits (the spec's congested case). -/
def Dispatched6 {Q S F H : Usize} (s : engine.Ip B Q S F H) (m1 : IpSpec.Machine)
    (p : List UInt8) (limit protocol position : Nat) (fragmented lm : Bool)
    (r : Bool) (s' : engine.Ip B Q S F H) : Prop :=
  s'.config = s.config ∧ HandlesStep s s' ∧
    if r = true then
      ∃ mid after, IpSpec.Dispatch6 (conf s.config Q S F H) p limit protocol position fragmented
          lm m1 mid ∧ IpSpec.IcmpDrain (conf s.config Q S F H) mid after ∧
        after.Fits (conf s.config Q S F H) ∧ Rel bytes s' after
    else s' = s ∧
      (∃ mid after, IpSpec.Dispatch6 (conf s.config Q S F H) p limit protocol position fragmented
          lm m1 mid ∧ IpSpec.IcmpDrain (conf s.config Q S F H) mid after) ∧
      ¬ ∃ mid after, IpSpec.Dispatch6 (conf s.config Q S F H) p limit protocol position fragmented
          lm m1 mid ∧ IpSpec.IcmpDrain (conf s.config Q S F H) mid after ∧
        after.Fits (conf s.config Q S F H)

/-- With fewer than two released rows nothing is set aside or settled, and
the row the action frees is the one `Frees` names for `m1`. -/
theorem released_small {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (released : receive6.Released S) (rs : Released6 s m released m1)
    (small : released.count.val < 2) :
    receive6.Ip.lend inst s released = ok (0#u64, s) ∧
      (∀ (t : engine.Ip B Q S F H) (taken : Bool) (lent : U64),
        receive6.Ip.settle inst t taken lent released = ok t) ∧
      ∃ row, receive6.Released.alone released = ok row ∧ Frees s m row m1 := by
  have lt : released.count < 2#usize := by simpa using small
  refine ⟨by simp [receive6.Ip.lend, lt],
    fun t taken lent => by simp [receive6.Ip.settle, lt], ?_⟩
  have all := rs.frees bytes inst rel
  by_cases zero : released.count = 0#usize
  · have rows : releasedRows released = [] := by simp [releasedRows, zero]
    rw [rows] at all
    exact ⟨types.END, by simp [receive6.Released.alone, zero], .inl ⟨rfl, all⟩⟩
  · have one : released.count.val = 1 := by
      have nz : released.count.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
      omega
    have room : 0 < S.val := by have := rs.1; omega
    obtain ⟨row, hrow, rowv⟩ := index_ok released.rows 0#usize (by simpa using room)
    have rows : releasedRows released = [row] := by
      unfold releasedRows
      rw [one, List.take_one, List.head?_eq_getElem?]
      rw [show (released.rows.val)[0]? = some row from rowv]
      rfl
    rw [rows] at all
    obtain ⟨mid, fr, rest⟩ := all
    obtain ⟨s1, freed, -⟩ := frees_rel bytes inst s m rel row mid fr
    have same : m1 = mid := rest s1 freed
    refine ⟨row, ?_, by simpa [same] using fr⟩
    unfold receive6.Released.alone
    have isOne : released.count = 1#usize := UScalar.eq_of_val_eq one
    have nonzero : S ≠ 0#usize := fun h => by
      have : S.val = 0 := by rw [h]; rfl
      omega
    simp [isOne, nonzero, hrow]

/-- Every allowed IPv6 specific destination has the same storage. -/
theorem specDest6_storage {cfg : IpSpec.Config} (valid : cfg.Valid) {d : List UInt8}
    {spec spec' : Option (List UInt8)} (h : IpSpec.SpecDest cfg true d spec)
    (h' : IpSpec.SpecDest cfg true d spec') :
    IpSpec.storageAddress spec = IpSpec.storageAddress spec' := by
  unfold IpSpec.SpecDest at h h'
  by_cases g : IpSpec.multicast6 d = true
  · simp only [↓reduceIte, g] at h h'
    obtain ⟨mine, none_⟩ := h
    obtain ⟨mine', none'⟩ := h'
    cases spec with
    | none =>
      cases spec' with
      | none => rfl
      | some a =>
        have := none_ rfl a
        rw [mine' a rfl] at this
        cases this
    | some a =>
      cases spec' with
      | none =>
        have := none' rfl a
        rw [mine a rfl] at this
        cases this
      | some a' =>
        simp [IpSpec.storageAddress, (valid.own6 a (mine a rfl)).1,
          (valid.own6 a' (mine' a' rfl)).1]
  · simp only [↓reduceIte, g] at h h'
    rw [h, h']

/-- The choice of specific destination preserves an IPv6 delivery's storage. -/
theorem delivery6_choice {cfg : IpSpec.Config} (valid : cfg.Valid)
    {p : List UInt8} {limit protocol position : Nat} {lm : Bool}
    {spec spec' : Option (List UInt8)}
    (h : IpSpec.SpecDest cfg true (IpSpec.destination6 p) spec)
    (h' : IpSpec.SpecDest cfg true (IpSpec.destination6 p) spec') :
    (IpSpec.delivery6 cfg p limit protocol position lm spec).storage =
      (IpSpec.delivery6 cfg p limit protocol position lm spec').storage := by
  simp only [IpSpec.Delivery.storage, IpSpec.delivery6, specDest6_storage valid h h']

/-- The choice of specific destination preserves an IPv6 control's storage. -/
theorem control6_choice {cfg : IpSpec.Config} (valid : cfg.Valid)
    {p : List UInt8} {limit position : Nat} {fragmented : Bool}
    {spec spec' : Option (List UInt8)}
    (h : IpSpec.SpecDest cfg true (IpSpec.destination6 p) spec)
    (h' : IpSpec.SpecDest cfg true (IpSpec.destination6 p) spec') :
    (IpSpec.control6 p limit position fragmented spec).storage =
      (IpSpec.control6 p limit position fragmented spec').storage := by
  simp only [IpSpec.Control.storage, IpSpec.control6, specDest6_storage valid h h']

/-- The control built by the IPv6 dispatch arm. -/
def builtControl6 (packet : B) (at_ : receive6.Walking) (position : Usize)
    (src dst : U128) (hop : U8) (spec : Option fictionet_core.net.header.Address) : engine.Control B :=
  { source := .V6 src, destination := .V6 dst, hop_limit := hop,
    fragment_header := at_.fragmented, spec_dest := spec,
    header := { buf := packet, span := { start := 0#usize, «end» := position } },
    bytes := { buf := packet, span := { start := position, «end» := at_.limit } } }

/-- The fixed IPv6 header, specific destination and cloned control view. -/
theorem dispatch6_control_front {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (packet : B) (at_ : receive6.Walking) (position : Usize)
    (inp : Input6 bytes packet at_ position) :
    ∃ sl src dst spec cloned hop,
      inst.coreconvertAsRefSelfSliceU8Inst.as_ref packet = ok sl ∧
      wire.be128 sl 8#usize = ok src ∧ wire.be128 sl 24#usize = ok dst ∧
      receive.Ip.spec_dest6 inst s dst = ok spec ∧
      inst.corecloneCloneInst.clone packet = ok cloned ∧
      wire.byte_at sl 7#usize = ok hop ∧
      IpSpec.SpecDest (conf s.config Q S F H) true
        (IpSpec.destination6 (octets (bytes packet))) (optAddr spec) ∧
      ControlIn bytes (builtControl6 cloned at_ position src dst hop spec) ∧
      control bytes (builtControl6 cloned at_ position src dst hop spec) =
        IpSpec.control6 (octets (bytes packet)) at_.limit.val position.val at_.fragmented
          (optAddr spec) ∧
      (control bytes (builtControl6 cloned at_ position src dst hop spec)).storage + 1 < 2 ^ 64 := by
  obtain ⟨sl, hsl, slv⟩ := laws.read packet
  obtain ⟨src, hsrc, srcv⟩ := be128_spec sl 8#usize (by simp)
    (by simp only [slv, show (8#usize).val = 8 from rfl]; have := inp.long; omega)
  obtain ⟨dst, hdst, dstv⟩ := be128_spec sl 24#usize (by simp)
    (by simp only [slv]; exact inp.long)
  obtain ⟨spec, hspec, specific, v6⟩ := spec_dest6_spec inst s rel.valid dst
  obtain ⟨cloned, hclone, clonev⟩ := laws.clone packet
  obtain ⟨hop, hhop, hopv⟩ := byte_at_spec sl 7#usize
  have hin : ControlIn bytes (builtControl6 cloned at_ position src dst hop spec) := by
    exact ⟨⟨by simp [builtControl6], by simpa [builtControl6, clonev] using
      (Nat.le_trans inp.upper inp.inside)⟩,
      ⟨inp.upper, by simpa [builtControl6, clonev] using inp.inside⟩⟩
  have view : control bytes (builtControl6 cloned at_ position src dst hop spec) =
      IpSpec.control6 (octets (bytes packet)) at_.limit.val position.val at_.fragmented
        (optAddr spec) := by
    simp [control, builtControl6, IpSpec.control6, held, isV6, addr, srcv, dstv, hopv, slv,
      clonev, IpSpec.source6, IpSpec.destination6, FictionetSpec.Ip.slice, octets,
      List.map_take, List.map_drop]
  refine ⟨sl, src, dst, spec, cloned, hop, hsl, hsrc, hdst, hspec, hclone, hhop,
    ?_, hin, view, ?_⟩
  · simpa [IpSpec.destination6, ← slv, dstv] using specific
  · have sa : IpSpec.storageAddress (optAddr spec) ≤ 16 := by
      cases spec with
      | none => simp [optAddr, IpSpec.storageAddress]
      | some a =>
        obtain ⟨x, rfl⟩ := v6 a rfl
        simp [optAddr, addr, IpSpec.storageAddress, length_a16]
    have hh := held_length bytes _ hin.1
    have hb := held_length bytes _ hin.2
    simp only [control_storage_eq, builtControl6, addr, length_a16] at hh hb ⊢
    simp only [hh, hb, show (0#usize).val = 0 from rfl, Nat.sub_zero]
    have := inp.upper
    have := inp.bounded
    omega

/-- A Neighbor Discovery output with at most one released reassembly is an
emission from the machine with that reassembly removed. -/
theorem emit_neighbor_released {Draft : Type} {Q S F H : Usize}
    (inst : buffer.Buffer B Draft) (s : engine.Ip B Q S F H) (m m1 : IpSpec.Machine)
    (rel : Rel bytes s m) (released : receive6.Released S) (rs : Released6 s m released m1)
    (small : released.count.val < 2) (c : engine.Control B) (hin : ControlIn bytes c)
    (bound : (control bytes c).storage + 1 < 2 ^ 64) :
    ∃ r s', receive6.Ip.emit_released inst s (.Neighbor c) released = ok (r, s') ∧
      s'.config = s.config ∧ HandlesStep s s' ∧
      if r = true then
        (m1.emit (.neighbor (control bytes c))).Fits (conf s.config Q S F H) ∧
          Rel bytes s' (m1.emit (.neighbor (control bytes c)))
      else s' = s ∧ ¬ (m1.emit (.neighbor (control bytes c))).Fits (conf s.config Q S F H) := by
  obtain ⟨lend, settle, row, inner, fr⟩ := released_small bytes inst s m m1 rel released rs small
  obtain ⟨s1, freed, rel1⟩ := frees_rel bytes inst s m rel row m1 fr
  have fcfg := (Freed.of_freedAt freed).config
  obtain ⟨charge, charged, cv⟩ := control_charge bytes inst.coreconvertAsRefSelfSliceU8Inst c hin
    (by omega)
  obtain ⟨r, t, run, cfg, hs, out⟩ := emit_spec bytes inst s1 m1 rel1 (.Neighbor c) charge
    charged cv (by omega) hin (by trivial)
  have comm := emit_freeing_freed bytes inst s s1 m m1 rel rel1 row freed (.Neighbor c)
  change engine.Ip.emit_freeing inst s (.Neighbor c) row =
    fromFreed s (engine.Ip.emit inst s1 (.Neighbor c)) at comm
  rw [run, fromFreed_ok] at comm
  refine ⟨r, if r then t else s, ?_, ?_⟩
  · simp only [receive6.Ip.emit_released, settle, bind_ok]
    rw [lend, pair_ok, inner, bind_ok, comm, bind_ok]
    rfl
  · cases r with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at out ⊢
      exact ⟨by trivial, HandlesStep.refl s, by trivial,
        by simpa only [fcfg, output] using out.2⟩
    | true =>
      simp only [↓reduceIte] at out ⊢
      obtain ⟨l, ch, f, v, eq⟩ := Freed.of_freedAt freed
      have handles : HandlesStep s t := by
        rw [eq] at hs
        exact hs
      exact ⟨cfg.trans fcfg, handles, by simpa only [fcfg, output] using out⟩

/-- RFC 4861 and RFC 6980 5, `Dispatch6.neighbor`: Neighbor Discovery (133 to
137) not behind a Fragment header goes to the link service. -/
theorem dispatch6_neighbor {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (packet : B) (at_ : receive6.Walking) (protocol : U8) (position : Usize)
    (released : receive6.Released S) (rs : Released6 s m released m1)
    (small : released.count.val < 2) (inp : Input6 bytes packet at_ position)
    (icmp : protocol.val = 58)
    (kind : 133 ≤ byteAt (FictionetSpec.Ip.slice (octets (bytes packet)) position.val
        (at_.limit.val - position.val)) 0 ∧
      byteAt (FictionetSpec.Ip.slice (octets (bytes packet)) position.val
        (at_.limit.val - position.val)) 0 ≤ 137)
    (unfragmented : at_.fragmented = false) :
    ∃ r s', receive6.Ip.dispatch6 inst s packet at_ protocol position released = ok (r, s') ∧
      Dispatched6 bytes s m1 (octets (bytes packet)) at_.limit.val protocol.val position.val
        at_.fragmented at_.group r s' := by
  obtain ⟨sl, src, dst, spec, cloned, hop, hsl, hsrc, hdst, hspec, hclone, hhop,
    specific, hin, view, bound⟩ := dispatch6_control_front bytes laws s m rel packet at_ position inp
  let c := builtControl6 cloned at_ position src dst hop spec
  obtain ⟨payload, hpayload, pv⟩ := held_bytes bytes laws c.bytes hin.2
  obtain ⟨k, hk, kv⟩ := byte_at_spec payload 0#usize
  have cb : held bytes c.bytes = FictionetSpec.Ip.slice (octets (bytes packet)) position.val
      (at_.limit.val - position.val) := congrArg IpSpec.Control.bytes view
  have kval : k.val = byteAt (FictionetSpec.Ip.slice (octets (bytes packet)) position.val
      (at_.limit.val - position.val)) 0 := by simpa [pv, cb] using kv
  have nd : ((k >= 133#u8) && (k <= 137#u8)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.le_equiv]
    simpa [kval] using kind
  obtain ⟨row, inner, fr⟩ := (released_small bytes inst s m m1 rel released rs small).2.2
  obtain ⟨s1, freed, rel1⟩ := frees_rel bytes inst s m rel row m1 fr
  have fcfg := (Freed.of_freedAt freed).config
  have controls : m1.controls = [] := rel1.controls
  have errors : m1.errors = [] := rel1.errors
  obtain ⟨r, s', run, cfg, hs, out⟩ := emit_neighbor_released bytes inst s m m1 rel released rs
    small c hin bound
  have mine := IpSpec.Dispatch6.neighbor (cfg := conf s.config Q S F H)
    (p := octets (bytes packet)) (limit := at_.limit.val) (position := position.val)
    (linkGroup := at_.group) m1 (optAddr spec) icmp kind specific unfragmented
  have idle : ∀ x, IpSpec.IcmpDrain (conf s.config Q S F H) (m1.emit (.neighbor x))
      (m1.emit (.neighbor x)) := fun x => .done _
        (by simpa [IpSpec.Machine.emit] using controls)
        (by simpa [IpSpec.Machine.emit] using errors)
  refine ⟨r, s', ?_, cfg, hs, ?_⟩
  · have pe : protocol = 58#u8 := UScalar.eq_of_val_eq icmp
    unfold receive6.Ip.dispatch6
    simp only [hsl, hsrc, hdst, hspec, hclone, hhop, pe, ↓reduceIte, bind_ok]
    change receive6.Ip.control6 inst s c src dst released = _
    unfold receive6.Ip.control6
    simp only [hpayload, hk, nd, bind_ok, ↓reduceIte]
    have cf : c.fragment_header = false := unfragmented
    simpa only [cf, Bool.false_eq_true, ↓reduceIte] using run
  · rw [view] at out
    cases r with
    | true =>
      simp only [↓reduceIte] at out ⊢
      exact ⟨_, _, mine, idle _, out⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at out ⊢
      refine ⟨out.1, ⟨_, _, mine, idle _⟩, ?_⟩
      rintro ⟨mid, after, step, drain, fit⟩
      cases step with
      | ipsec _ security => omega
      | upper _ other => exact other.1 icmp
      | neighborBad _ _ _ _ fragment => simp_all
      | icmp _ _ other => exact other kind
      | icmpBad _ _ other => exact other kind
      | neighbor spec' _ _ specific' _ =>
        have e := drain_idle (by simpa [IpSpec.Machine.emit] using controls)
          (by simpa [IpSpec.Machine.emit] using errors) drain
        rw [e] at fit
        apply out.2
        refine (emit_fits_iff ?_).mpr fit
        exact control6_choice rel.valid specific specific'

set_option linter.unusedVariables false in
/-- RFC 6980 5, `Dispatch6.neighborBad`: Neighbor Discovery behind a Fragment
header is dropped (the released rows go). -/
theorem dispatch6_neighbor_bad {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (packet : B) (at_ : receive6.Walking) (protocol : U8) (position : Usize)
    (released : receive6.Released S) (rs : Released6 s m released m1)
    (small : released.count.val < 2) (inp : Input6 bytes packet at_ position)
    (icmp : protocol.val = 58)
    (kind : 133 ≤ byteAt (FictionetSpec.Ip.slice (octets (bytes packet)) position.val
        (at_.limit.val - position.val)) 0 ∧
      byteAt (FictionetSpec.Ip.slice (octets (bytes packet)) position.val
        (at_.limit.val - position.val)) 0 ≤ 137)
    (hasFragment : at_.fragmented = true) :
    ∃ r s', receive6.Ip.dispatch6 inst s packet at_ protocol position released = ok (r, s') ∧
      Dispatched6 bytes s m1 (octets (bytes packet)) at_.limit.val protocol.val position.val
        at_.fragmented at_.group r s' := by
  obtain ⟨sl, src, dst, spec, cloned, hop, hsl, hsrc, hdst, hspec, hclone, hhop,
    specific, hin, view, bound⟩ := dispatch6_control_front bytes laws s m rel packet at_ position inp
  let c := builtControl6 cloned at_ position src dst hop spec
  obtain ⟨payload, hpayload, pv⟩ := held_bytes bytes laws c.bytes hin.2
  obtain ⟨k, hk, kv⟩ := byte_at_spec payload 0#usize
  have cb : held bytes c.bytes = FictionetSpec.Ip.slice (octets (bytes packet)) position.val
      (at_.limit.val - position.val) := congrArg IpSpec.Control.bytes view
  have kval : k.val = byteAt (FictionetSpec.Ip.slice (octets (bytes packet)) position.val
      (at_.limit.val - position.val)) 0 := by simpa [pv, cb] using kv
  have nd : ((k >= 133#u8) && (k <= 137#u8)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.le_equiv]
    simpa [kval] using kind
  obtain ⟨s', hfree, rel', freed⟩ := free_released_spec bytes inst s m rel released rs.1 m1
    (rs.frees bytes inst rel)
  refine ⟨true, s', ?_, freed.config, freed.handles, ?_⟩
  · have pe : protocol = 58#u8 := UScalar.eq_of_val_eq icmp
    unfold receive6.Ip.dispatch6
    simp only [hsl, hsrc, hdst, hspec, hclone, hhop, pe, ↓reduceIte, bind_ok]
    change receive6.Ip.control6 inst s c src dst released = _
    unfold receive6.Ip.control6
    simp only [hpayload, hk, nd, bind_ok, ↓reduceIte]
    have cf : c.fragment_header = true := hasFragment
    simp only [cf, ↓reduceIte, hfree, bind_ok]
  · simp only [↓reduceIte]
    exact ⟨m1, m1, IpSpec.Dispatch6.neighborBad m1 (optAddr spec) icmp kind specific
      hasFragment, .done _ rel'.controls rel'.errors, by simpa [freed.config] using rel'.fits,
      rel'⟩

set_option linter.unusedVariables false in
/-- RFC 4443 2.4, `Dispatch6.icmpBad`: an ICMPv6 message that fails the checks
(short, unknown informational type, bad checksum) is dropped. -/
theorem dispatch6_icmp_bad {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (packet : B) (at_ : receive6.Walking) (protocol : U8) (position : Usize)
    (released : receive6.Released S) (rs : Released6 s m released m1)
    (small : released.count.val < 2) (inp : Input6 bytes packet at_ position)
    (icmp : protocol.val = 58)
    (kind : ¬ (133 ≤ byteAt (FictionetSpec.Ip.slice (octets (bytes packet)) position.val
        (at_.limit.val - position.val)) 0 ∧
      byteAt (FictionetSpec.Ip.slice (octets (bytes packet)) position.val
        (at_.limit.val - position.val)) 0 ≤ 137))
    (bad : ∀ spec, ¬ IpSpec.ValidIcmp (IpSpec.control6 (octets (bytes packet)) at_.limit.val
      position.val at_.fragmented spec)) :
    ∃ r s', receive6.Ip.dispatch6 inst s packet at_ protocol position released = ok (r, s') ∧
      Dispatched6 bytes s m1 (octets (bytes packet)) at_.limit.val protocol.val position.val
        at_.fragmented at_.group r s' := by
  obtain ⟨sl, src, dst, spec, cloned, hop, hsl, hsrc, hdst, hspec, hclone, hhop,
    specific, hin, view, bound⟩ := dispatch6_control_front bytes laws s m rel packet at_ position inp
  let c := builtControl6 cloned at_ position src dst hop spec
  obtain ⟨payload, hpayload, pv⟩ := held_bytes bytes laws c.bytes hin.2
  obtain ⟨k, hk, kv⟩ := byte_at_spec payload 0#usize
  obtain ⟨n, hn, nv⟩ := held_len bytes inst.coreconvertAsRefSelfSliceU8Inst c.bytes hin.2
  have cb : held bytes c.bytes = FictionetSpec.Ip.slice (octets (bytes packet)) position.val
      (at_.limit.val - position.val) := congrArg IpSpec.Control.bytes view
  have kval : k.val = byteAt (held bytes c.bytes) 0 := by simpa [pv] using kv
  have nd : ((k >= 133#u8) && (k <= 137#u8)) = false := by
    apply Bool.eq_false_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.le_equiv]
    simpa [kval, cb] using kind
  obtain ⟨checked, hchecked, iff⟩ := icmp_checksum6_spec payload src dst
  have checksum : checked = true → IpSpec.ValidChecksum (control bytes c) := by
    intro good
    have h := iff.mp good
    change FictionetSpec.Ip.ChecksumVerifies
      (a16 src ++ a16 dst ++ FictionetSpec.Ip.natBytes 4 (held bytes c.bytes).length ++
        [0, 0, 0, 58] ++ held bytes c.bytes)
    rw [← pv, octets_length]
    exact h
  have invalid : ¬ ((n >= 8#u64) &&
      decide (k.val < 128 ∨ k.val = 128 ∨ k.val = 129 ∨ k.val = 130 ∨ k.val = 131 ∨
        k.val = 132 ∨ k.val = 143)) = true ∨ checked = false := by
    by_cases tests : ((n >= 8#u64) &&
        decide (k.val < 128 ∨ k.val = 128 ∨ k.val = 129 ∨ k.val = 130 ∨ k.val = 131 ∨
          k.val = 132 ∨ k.val = 143)) = true
    · right
      apply Bool.eq_false_iff.mpr
      intro good
      apply bad (optAddr spec)
      rw [← view]
      refine ⟨checksum good, ?_, ?_⟩
      · have hn8 : 8 ≤ n.val := by
          have both := tests
          simp only [Bool.and_eq_true] at both
          simpa using both.1
        simpa only [control, nv] using hn8
      · have both := tests
        simp only [Bool.and_eq_true] at both
        have known := both.2
        simpa [control, c, builtControl6, isV6, kval] using known
    · exact .inl tests
  obtain ⟨s', hfree, rel', freed⟩ := free_released_spec bytes inst s m rel released rs.1 m1
    (rs.frees bytes inst rel)
  refine ⟨true, s', ?_, freed.config, freed.handles, ?_⟩
  · have pe : protocol = 58#u8 := UScalar.eq_of_val_eq icmp
    unfold receive6.Ip.dispatch6
    simp only [hsl, hsrc, hdst, hspec, hclone, hhop, pe, ↓reduceIte, bind_ok]
    change receive6.Ip.control6 inst s c src dst released = _
    unfold receive6.Ip.control6
    simp only [hpayload, hk, nd, Bool.false_eq_true, ↓reduceIte, hn, known_icmp6_spec, bind_ok]
    rcases invalid with tests | fail
    · have no : ((n >= 8#u64) &&
          decide (k.val < 128 ∨ k.val = 128 ∨ k.val = 129 ∨ k.val = 130 ∨ k.val = 131 ∨
            k.val = 132 ∨ k.val = 143)) = false := Bool.eq_false_iff.mpr tests
      simp only [no, Bool.false_eq_true, ↓reduceIte, hfree, bind_ok]
    · simp [hchecked, fail, hfree]
  · simp only [↓reduceIte]
    exact ⟨m1, m1, IpSpec.Dispatch6.icmpBad m1 (optAddr spec) icmp kind specific
      (bad (optAddr spec)), .done _ rel'.controls rel'.errors,
      by simpa [freed.config] using rel'.fits, rel'⟩

/-- The delivery the IPv6 dispatch arm builds (for IPsec or a transport). -/
def builtDelivery6 (packet cloned : B) (at_ : receive6.Walking) (protocol : U8)
    (position : Usize) (src dst : U128) (spec : Option fictionet_core.net.header.Address) (rep : Bool) :
    engine.Delivery B :=
  { source := .V6 src, destination := .V6 dst, protocol := protocol, spec_dest := spec,
    reportable := rep,
    header := { buf := cloned, span := { start := 0#usize, «end» := position } },
    payload := { buf := cloned, span := { start := position, «end» := at_.limit } },
    invoking := { buf := packet, span := { start := 0#usize, «end» := at_.limit } } }

/-- The fixed IPv6 header, specific destination, reportability and the
delivery view for a non-ICMPv6 upper header. -/
theorem dispatch6_delivery_front {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (packet : B) (at_ : receive6.Walking) (protocol : U8) (position : Usize)
    (inp : Input6 bytes packet at_ position) :
    ∃ sl src dst spec cloned lim rep,
      inst.coreconvertAsRefSelfSliceU8Inst.as_ref packet = ok sl ∧
      wire.be128 sl 8#usize = ok src ∧ wire.be128 sl 24#usize = ok dst ∧
      receive.Ip.spec_dest6 inst s dst = ok spec ∧
      inst.corecloneCloneInst.clone packet = ok cloned ∧
      walk6.error_limit6 sl at_.limit = ok lim ∧
      receive.Ip.may_report6 inst s sl lim at_.group false = ok rep ∧
      IpSpec.SpecDest (conf s.config Q S F H) true
        (IpSpec.destination6 (octets (bytes packet))) (optAddr spec) ∧
      DeliveryIn bytes (builtDelivery6 packet cloned at_ protocol position src dst spec rep) ∧
      delivery bytes (builtDelivery6 packet cloned at_ protocol position src dst spec rep) =
        IpSpec.delivery6 (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val
          protocol.val position.val at_.group (optAddr spec) ∧
      2 * (1 + (delivery bytes
        (builtDelivery6 packet cloned at_ protocol position src dst spec rep)).storage) <
        2 ^ 64 := by
  obtain ⟨sl, hsl, slv⟩ := laws.read packet
  obtain ⟨src, hsrc, srcv⟩ := be128_spec sl 8#usize (by simp)
    (by simp only [slv, show (8#usize).val = 8 from rfl]; have := inp.long; omega)
  obtain ⟨dst, hdst, dstv⟩ := be128_spec sl 24#usize (by simp)
    (by simp only [slv]; exact inp.long)
  obtain ⟨spec, hspec, specific, v6⟩ := spec_dest6_spec inst s rel.valid dst
  obtain ⟨cloned, hclone, clonev⟩ := laws.clone packet
  obtain ⟨lim, hlim, limv⟩ := error_limit6_spec sl at_.limit
  have rep := may_report6_spec inst s sl at_.limit lim at_.group false
    (by rw [slv]; exact inp.long) limv
  have hin : DeliveryIn bytes (builtDelivery6 packet cloned at_ protocol position src dst spec
      (IpSpec.mayReport6 (conf s.config Q S F H) (octets sl.val) at_.limit.val at_.group false)) := by
    refine ⟨⟨by simp [builtDelivery6], by simpa [builtDelivery6, clonev] using
      (Nat.le_trans inp.upper inp.inside)⟩,
      ⟨inp.upper, by simpa [builtDelivery6, clonev] using inp.inside⟩,
      ⟨by simp [builtDelivery6], by simpa [builtDelivery6] using inp.inside⟩⟩
  have view : delivery bytes (builtDelivery6 packet cloned at_ protocol position src dst spec
      (IpSpec.mayReport6 (conf s.config Q S F H) (octets sl.val) at_.limit.val at_.group false)) =
      IpSpec.delivery6 (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val
        protocol.val position.val at_.group (optAddr spec) := by
    simp [delivery, builtDelivery6, IpSpec.delivery6, held, isV6, addr, srcv, dstv, slv,
      clonev, IpSpec.source6, IpSpec.destination6, FictionetSpec.Ip.slice, octets,
      List.map_take, List.map_drop]
  refine ⟨sl, src, dst, spec, cloned, lim, _, hsl, hsrc, hdst, hspec, hclone, hlim, rep,
    ?_, hin, view, ?_⟩
  · simpa [IpSpec.destination6, ← slv, dstv] using specific
  · have sa : IpSpec.storageAddress (optAddr spec) ≤ 16 := by
      cases spec with
      | none => simp [optAddr, IpSpec.storageAddress]
      | some a =>
        obtain ⟨x, rfl⟩ := v6 a rfl
        simp [optAddr, addr, IpSpec.storageAddress, length_a16]
    generalize hd0 : builtDelivery6 packet cloned at_ protocol position src dst spec
        (IpSpec.mayReport6 (conf s.config Q S F H) (octets sl.val) at_.limit.val at_.group
          false) = d0 at hin ⊢
    have hh := held_length bytes _ hin.1
    have hp := held_length bytes _ hin.2.1
    have hi := held_length bytes _ hin.2.2
    have e : (delivery bytes d0).storage =
        (addr d0.source).length + (addr d0.destination).length + (held bytes d0.header).length +
          IpSpec.storageAddress (optAddr d0.spec_dest) + (held bytes d0.payload).length +
          (held bytes d0.invoking).length := rfl
    rw [e, hh, hp, hi, ← hd0]
    simp only [builtDelivery6, addr, length_a16, show (0#usize).val = 0 from rfl, Nat.sub_zero]
    have := inp.upper
    have := inp.bounded
    omega

/-- An output with at most one released reassembly: the emission from the
machine with that reassembly removed. -/
theorem emit_released_spec {Draft : Type} {Q S F H : Usize}
    (inst : buffer.Buffer B Draft) (s : engine.Ip B Q S F H) (m m1 : IpSpec.Machine)
    (rel : Rel bytes s m) (released : receive6.Released S) (rs : Released6 s m released m1)
    (small : released.count.val < 2) (o : engine.Output B) (c : U64)
    (charge : engine.output_storage inst.coreconvertAsRefSelfSliceU8Inst o = ok c)
    (cv : c.val = (output bytes o).storage) (bound : c.val + 1 < 2 ^ 64)
    (inside : OutputIn bytes o) (fresh : ∀ t : engine.Ip B Q S F H, HandleFresh bytes t o) :
    ∃ r s', receive6.Ip.emit_released inst s o released = ok (r, s') ∧
      s'.config = s.config ∧ HandlesStep s s' ∧
      if r = true then
        (m1.emit (output bytes o)).Fits (conf s.config Q S F H) ∧
          Rel bytes s' (m1.emit (output bytes o))
      else s' = s ∧ ¬ (m1.emit (output bytes o)).Fits (conf s.config Q S F H) := by
  obtain ⟨lend, settle, row, inner, fr⟩ := released_small bytes inst s m m1 rel released rs small
  obtain ⟨s1, freed, rel1⟩ := frees_rel bytes inst s m rel row m1 fr
  have fcfg := (Freed.of_freedAt freed).config
  obtain ⟨r, t, run, cfg, hs, out⟩ := emit_spec bytes inst s1 m1 rel1 o c charge cv bound inside
    (fresh s1)
  have comm := emit_freeing_freed bytes inst s s1 m m1 rel rel1 row freed o
  change engine.Ip.emit_freeing inst s o row =
    fromFreed s (engine.Ip.emit inst s1 o) at comm
  rw [run, fromFreed_ok] at comm
  refine ⟨r, if r then t else s, ?_, ?_⟩
  · simp only [receive6.Ip.emit_released, settle, bind_ok]
    rw [lend, pair_ok, inner, bind_ok, comm, bind_ok]
    rfl
  · cases r with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at out ⊢
      exact ⟨by trivial, HandlesStep.refl s, by trivial, by simpa only [fcfg] using out.2⟩
    | true =>
      simp only [↓reduceIte] at out ⊢
      obtain ⟨l, ch, f, v, eq⟩ := Freed.of_freedAt freed
      have handles : HandlesStep s t := by
        rw [eq] at hs
        exact hs
      exact ⟨cfg.trans fcfg, handles, by simpa only [fcfg] using out⟩

/-- RFC 4301 and RFC 8200 4, `Dispatch6.ipsec`: a packet whose walk ends at
AH or ESP goes to IPsec with its delivery; it is taken exactly when the
output fits, for any choice of specific destination. -/
theorem dispatch6_ipsec {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (packet : B) (at_ : receive6.Walking) (protocol : U8) (position : Usize)
    (released : receive6.Released S) (rs : Released6 s m released m1)
    (small : released.count.val < 2) (inp : Input6 bytes packet at_ position)
    (security : protocol.val = 50 ∨ protocol.val = 51) :
    ∃ r s', receive6.Ip.dispatch6 inst s packet at_ protocol position released = ok (r, s') ∧
      Dispatched6 bytes s m1 (octets (bytes packet)) at_.limit.val protocol.val position.val
        at_.fragmented at_.group r s' := by
  obtain ⟨sl, src, dst, spec, cloned, lim, rep, hsl, hsrc, hdst, hspec, hclone, hlim, hrep,
    specific, hin, view, bound⟩ :=
    dispatch6_delivery_front bytes laws s m rel packet at_ protocol position inp
  obtain ⟨charge, charged, cv⟩ := delivery_charge bytes inst.coreconvertAsRefSelfSliceU8Inst
    (builtDelivery6 packet cloned at_ protocol position src dst spec rep) hin (by omega)
  obtain ⟨r, s', run, cfg, hs, out⟩ := emit_released_spec bytes inst s m m1 rel released rs
    small (.Ipsec (builtDelivery6 packet cloned at_ protocol position src dst spec rep)) charge
    charged cv (by omega) hin (fun _ => trivial)
  have n58 : ¬ protocol = 58#u8 := by
    intro e; rw [e] at security; simp at security
  have p50 : ((protocol = 50#u8) || (protocol = 51#u8)) = true := by
    rcases security with h | h
    · simp [u_eq, h]
    · simp [u_eq, h]
  obtain ⟨row, -, fr⟩ := (released_small bytes inst s m m1 rel released rs small).2.2
  obtain ⟨s1, -, rel1⟩ := frees_rel bytes inst s m rel row m1 fr
  have controls : m1.controls = [] := rel1.controls
  have errors : m1.errors = [] := rel1.errors
  have mine := IpSpec.Dispatch6.ipsec (cfg := conf s.config Q S F H)
    (p := octets (bytes packet)) (limit := at_.limit.val) (protocol := protocol.val)
    (position := position.val) (fragmented := at_.fragmented) (linkGroup := at_.group)
    m1 (optAddr spec) security specific
  have idle : ∀ x, IpSpec.IcmpDrain (conf s.config Q S F H) (m1.emit (.ipsec x))
      (m1.emit (.ipsec x)) := fun x => .done _
        (by simpa [IpSpec.Machine.emit] using controls)
        (by simpa [IpSpec.Machine.emit] using errors)
  refine ⟨r, s', ?_, cfg, hs, ?_⟩
  · unfold receive6.Ip.dispatch6
    simp only [hsl, hsrc, hdst, hspec, hclone, n58, ↓reduceIte, bind_ok, hlim, hrep, p50]
    exact run
  · simp only [output, view] at out
    cases r with
    | true =>
      simp only [↓reduceIte] at out ⊢
      exact ⟨_, _, mine, idle _, out⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at out ⊢
      refine ⟨out.1, ⟨_, _, mine, idle _⟩, ?_⟩
      rintro ⟨mid, after, step, drain, fit⟩
      cases step with
      | neighbor _ icmp => omega
      | neighborBad _ icmp => omega
      | icmp _ icmp => omega
      | icmpBad _ icmp => omega
      | upper _ other => omega
      | ipsec spec' _ specific' =>
        have e := drain_idle (by simpa [IpSpec.Machine.emit] using controls)
          (by simpa [IpSpec.Machine.emit] using errors) drain
        rw [e] at fit
        apply out.2
        refine (emit_fits_iff ?_).mpr fit
        exact delivery6_choice rel.valid specific specific'

/-- RFC 8200 4 and RFC 1122 3.2.1.3, `Dispatch6.upper`: an upper-layer
header other than ICMPv6, AH and ESP goes to the transport with the released
row freed; the engine takes it when the delivery fits, else it is unchanged
and no choice of specific destination fits. -/
theorem dispatch6_upper {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (packet : B) (at_ : receive6.Walking) (protocol : U8) (position : Usize)
    (released : receive6.Released S) (rs : Released6 s m released m1)
    (small : released.count.val < 2) (inp : Input6 bytes packet at_ position)
    (other : protocol.val ≠ 58 ∧ protocol.val ≠ 50 ∧ protocol.val ≠ 51)
    (serial : s.next_serial.val + 1 < 2 ^ 64) :
    ∃ r s', receive6.Ip.dispatch6 inst s packet at_ protocol position released = ok (r, s') ∧
      Dispatched6 bytes s m1 (octets (bytes packet)) at_.limit.val protocol.val position.val
        at_.fragmented at_.group r s' := by
  obtain ⟨sl, src, dst, spec, cloned, lim, rep, hsl, hsrc, hdst, hspec, hclone, hlim, hrep,
    specific, hin, view, bound⟩ :=
    dispatch6_delivery_front bytes laws s m rel packet at_ protocol position inp
  obtain ⟨lend, settle, row, inner, fr⟩ := released_small bytes inst s m m1 rel released rs small
  obtain ⟨s1, freed, rel1⟩ := frees_rel bytes inst s m rel row m1 fr
  obtain ⟨l, ch, f, v, eq⟩ := Freed.of_freedAt freed
  have fcfg := (Freed.of_freedAt freed).config
  have serial1 : s1.next_serial.val + 1 < 2 ^ 64 := by rw [eq]; exact serial
  obtain ⟨r, t, run, cfg, hs, out⟩ := deliver_spec bytes inst s1 m1 rel1
    (builtDelivery6 packet cloned at_ protocol position src dst spec rep) hin bound serial1
  have comm := deliver_freed bytes inst s s1 m m1 rel rel1 row freed
    (builtDelivery6 packet cloned at_ protocol position src dst spec rep)
  rw [run, fromFreed_ok] at comm
  have n58 : ¬ protocol = 58#u8 := fun e => other.1 (by rw [e]; rfl)
  have p50 : ((protocol = 50#u8) || (protocol = 51#u8)) = false := by
    have a : ¬ protocol = 50#u8 := fun e => other.2.1 (by rw [e]; rfl)
    have b : ¬ protocol = 51#u8 := fun e => other.2.2 (by rw [e]; rfl)
    simp [a, b]
  have controls : m1.controls = [] := rel1.controls
  have errors : m1.errors = [] := rel1.errors
  have mine := IpSpec.Dispatch6.upper (cfg := conf s.config Q S F H)
    (p := octets (bytes packet)) (limit := at_.limit.val) (protocol := protocol.val)
    (position := position.val) (fragmented := at_.fragmented) (linkGroup := at_.group)
    m1 (optAddr spec) other specific
  have idle : ∀ x, IpSpec.IcmpDrain (conf s.config Q S F H) (m1.deliver x) (m1.deliver x) :=
    fun x => .done _ (by simpa [IpSpec.Machine.deliver] using controls)
      (by simpa [IpSpec.Machine.deliver] using errors)
  refine ⟨r, if r then t else s, ?_, ?_⟩
  · unfold receive6.Ip.dispatch6
    simp only [hsl, hsrc, hdst, hspec, hclone, n58, ↓reduceIte, bind_ok, hlim, hrep, p50,
      Bool.false_eq_true]
    simp only [lend, inner, bind_ok]
    simp only [builtDelivery6] at comm
    simp only [comm, bind_ok, settle]
    simp only [uncurry_apply_pair]
    simp [comm]
  · rw [view] at out
    cases r with
    | true =>
      simp only [↓reduceIte] at out ⊢
      obtain ⟨fit, rel', -⟩ := out
      have handles : HandlesStep s t := by
        rw [eq] at hs
        exact hs
      exact ⟨cfg.trans fcfg, handles, _, _, mine, idle _, by simpa only [fcfg] using fit,
        rel'⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at out ⊢
      refine ⟨rfl, HandlesStep.refl s, rfl, ⟨_, _, mine, idle _⟩, ?_⟩
      rintro ⟨mid, after, step, drain, fit⟩
      cases step with
      | ipsec _ security => omega
      | neighbor _ icmp => exact other.1 icmp
      | neighborBad _ icmp => exact other.1 icmp
      | icmp _ icmp => exact other.1 icmp
      | icmpBad _ icmp => exact other.1 icmp
      | upper spec' _ specific' =>
        have e := drain_idle (by simpa [IpSpec.Machine.deliver] using controls)
          (by simpa [IpSpec.Machine.deliver] using errors) drain
        rw [e] at fit
        apply out.2
        refine (deliver_fits_iff ?_).mpr (by simpa only [fcfg] using fit)
        exact delivery6_choice rel.valid specific specific'

/-! ## Raising an IPv6 report -/

set_option maxHeartbeats 1000000 in
/-- RFC 4443 2.4, `Admitted`: `report` of an IPv6 report the engine raises,
with no reassembly to release (`END`), from a state under `Rel`. It takes
the report (`true`) exactly when some drain of the report fits, and then
returns a state related to a fitting drain; otherwise it changes nothing,
while a drain exists (the spec's congested case). The IPv6 quote is one
length (as much as fits the minimum MTU, RFC 4443 2.4(c)), so both quote
choices `report` tries are the same. -/
theorem report6_spec {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (r : engine.Report B)
    (v6 : r.ipv6 = true) (hin : HeldIn bytes r.invoking)
    (long : 40 ≤ (held bytes r.invoking).length) :
    ∃ b s', receive.Ip.report inst s r types.END = ok (b, s') ∧ s'.config = s.config ∧
      HandlesStep s s' ∧
      if b then ∃ after, IpSpec.IcmpDrain (conf s.config Q S F H)
          { m with errors := [reportView bytes r] } after ∧
          after.Fits (conf s.config Q S F H) ∧ Rel bytes s' after
      else s' = s ∧
        (∃ after, IpSpec.IcmpDrain (conf s.config Q S F H)
          { m with errors := [reportView bytes r] } after) ∧
        ¬ ∃ after, IpSpec.IcmpDrain (conf s.config Q S F H)
          { m with errors := [reportView bytes r] } after ∧ after.Fits (conf s.config Q S F H) := by
  have rv6 : (reportView bytes r).ipv6 = true := by simp [reportView, v6]
  obtain ⟨effL, goesL, actL, hgoesL, iffL, storL, -, sendL, fitL⟩ :=
    error_action6_spec bytes laws s m rel r v6 hin long .Longest
  have hgoesS : engine.Ip.error_goes inst s r s.error_credit .Shortest = ok goesL := by
    rw [error_goes6_quote bytes laws s r v6 hin long s.error_credit .Shortest .Longest]
    exact hgoesL
  unfold receive.Ip.report
  rw [slot_charge_end bytes inst s m rel, bind_ok, hgoesL, bind_ok]
  cases goesL with
  | none =>
    have e : effL = {} := iffL.mp rfl
    subst e
    simp only [free_slot_end bytes inst s m rel, bind_ok]
    refine ⟨true, s, rfl, rfl, HandlesStep.refl s, ?_⟩
    simp only [↓reduceIte]
    refine ⟨m, ?_, rel.fits, rel⟩
    have d := drain_one rel.controls rel.errors actL
    rwa [empty_apply] at d
  | some L =>
    have ne : effL ≠ {} := fun h => by have := iffL.mpr h; simp at this
    obtain ⟨a, valid, applyL⟩ := sendL ne
    have storL' := storL L rfl
    rw [applyL] at storL'
    have source_length : ∀ a, IpSpec.ErrorSource (conf s.config Q S F H) (reportView bytes r) a →
        a.length = 16 := by
      intro a valid
      unfold IpSpec.ErrorSource at valid
      simp only [rv6, ↓reduceIte] at valid
      exact valid.1
    have loud : ((reportView bytes r).kind = 1 → (conf s.config Q S F H).unreachable6 = true) ∧
        1000 ≤ m.errorCredit := by
      cases actL with
      | send source quote valid enabled credit quoted bounded =>
        exact ⟨fun k => enabled ⟨rv6, k⟩, credit rv6⟩
      | limited => exact (ne rfl).elim
      | disabled => exact (ne rfl).elim
      | noSource => exact (ne rfl).elim
    have drains : ∀ t, IpSpec.IcmpDrain (conf s.config Q S F H)
        { m with errors := [reportView bytes r] } t →
        ∃ src, IpSpec.ErrorSource (conf s.config Q S F H) (reportView bytes r) src ∧
          t = sent6 m (reportView bytes r) src := by
      intro t d
      rcases IpSpec.drain_report6 _ _ t _ rv6 rel.controls rel.errors d with
        ⟨_, ⟨k, disabled⟩ | low | absent⟩ | ⟨src, valid', -, -, ht⟩
      · rw [loud.1 k] at disabled
        simp at disabled
      · have := loud.2
        omega
      · exact absurd valid (absent a)
      · refine ⟨src, valid', ?_⟩
        rw [ht]
        rfl
    obtain ⟨xs, ring, hm, -⟩ := rel.icmp
    have lenv : s.icmp.len.val = xs.length := ring.1
    have enabled : ∃ after, IpSpec.IcmpDrain (conf s.config Q S F H)
        { m with errors := [reportView bytes r] } after :=
      ⟨_, drain_one rel.controls rel.errors actL⟩
    -- Any fitting drain queues one more ICMP message, which needs a row.
    have rows : ∀ after, IpSpec.IcmpDrain (conf s.config Q S F H)
        { m with errors := [reportView bytes r] } after → after.Fits (conf s.config Q S F H) →
        xs.length < Q.val := by
      intro after d f
      obtain ⟨src, -, rfl⟩ := drains after d
      have := f.2.2.2.1
      simp only [sent6, List.length_append, List.length_singleton, hm,
        List.length_map, conf] at this
      omega
    simp only [fictionet_core.deque.Deque.impl.len, bind_ok]
    by_cases full : s.icmp.len ≥ Q
    · have fullv : Q.val ≤ xs.length := by have := (UScalar.le_equiv _ _).mp full; omega
      simp only [full, ↓reduceIte]
      refine ⟨false, s, rfl, rfl, HandlesStep.refl s, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨by trivial, enabled, fun ⟨after, d, f⟩ => ?_⟩
      have := rows after d f
      omega
    · have roomv : xs.length < Q.val := by
        have : ¬ Q.val ≤ s.icmp.len.val := fun h => full ((UScalar.le_equiv _ _).mpr h)
        omega
      have row : m.icmpTransmitted.length + 1 ≤ (conf s.config Q S F H).outgoingRows := by
        simp only [hm, List.length_map, conf]; omega
      simp only [full, ↓reduceIte, fits_after_none bytes inst s m rel]
      by_cases fitsL : s.storage.val + L.val ≤ s.config.state_budget.val
      · simp only [fitsL, decide_true, ↓reduceIte, free_slot_end bytes inst s m rel, bind_ok]
        have fit : (effL.apply m).Fits (conf s.config Q S F H) := by
          rw [applyL]
          refine sent6_fits rel.fits ?_ row
          rw [storL', rel.storage]; simp only [conf]; exact fitsL
        obtain ⟨s', run, cfg', hs, rel'⟩ := fitL fit
        refine ⟨true, s', by rw [run, bind_ok], cfg', hs, ?_⟩
        simp only [↓reduceIte]
        exact ⟨_, drain_one rel.controls rel.errors actL, fit, rel'⟩
      · simp only [fitsL, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [hgoesS, bind_ok]
        simp only [fits_after_none bytes inst s m rel, fitsL, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        refine ⟨false, s, by simp [fitsL], rfl, HandlesStep.refl s, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨by trivial, enabled, fun ⟨t, d, f⟩ => ?_⟩
        obtain ⟨src, valid', rfl⟩ := drains t d
        have same : (sent6 m (reportView bytes r) src).storage =
            (sent6 m (reportView bytes r) a).storage := by
          rw [sent6_storage, sent6_storage, source_length src valid', source_length a valid]
        have st := f.1
        rw [same, storL', rel.storage] at st
        simp only [conf] at st
        exact fitsL st

set_option maxHeartbeats 1000000 in
/-- RFC 4443 3.4 and 2.4(e), `IpSpec.problem6`: `problem6` drops the packet
with the released rows freed, and raises a Parameter Problem of `code` at
`pointer` quoting the packet up to its error limit when `mayReport6` allows.
Either the engine is related to a fitting drain of `m1` with the report
raised (or with nothing raised, when none is allowed), or it is unchanged,
that machine has a drain and none fits (the spec's congested case). -/
abbrev Reported6 {Q S F H : Usize} (s : engine.Ip B Q S F H) (m1 : IpSpec.Machine) (packet : B)
    (at_ : receive6.Walking) (code : U8) (pointer : Usize) (exempt : Bool) (r : Bool)
    (s' : engine.Ip B Q S F H) : Prop :=
  s'.config = s.config ∧ HandlesStep s s' ∧
    ((r = true ∧ ∃ after, IpSpec.IcmpDrain (conf s.config Q S F H)
        (m1.report (IpSpec.mayReport6 (conf s.config Q S F H) (octets (bytes packet))
          at_.limit.val at_.group exempt)
          (IpSpec.problem6 (octets (bytes packet)) at_.limit.val code.val pointer.val)) after ∧
        after.Fits (conf s.config Q S F H) ∧ Rel bytes s' after) ∨
     (r = false ∧ s' = s ∧
      (∃ after, IpSpec.IcmpDrain (conf s.config Q S F H)
        (m1.report (IpSpec.mayReport6 (conf s.config Q S F H) (octets (bytes packet))
          at_.limit.val at_.group exempt)
          (IpSpec.problem6 (octets (bytes packet)) at_.limit.val code.val pointer.val)) after) ∧
      ¬ ∃ after, IpSpec.IcmpDrain (conf s.config Q S F H)
        (m1.report (IpSpec.mayReport6 (conf s.config Q S F H) (octets (bytes packet))
          at_.limit.val at_.group exempt)
          (IpSpec.problem6 (octets (bytes packet)) at_.limit.val code.val pointer.val)) after ∧
        after.Fits (conf s.config Q S F H)))

/-- What `problem6` gives at a point of the walk, for every code, pointer
and exemption: the run and `Reported6`. -/
def Problem6Goes {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m1 : IpSpec.Machine) (packet : B) (at_ : receive6.Walking)
    (released : receive6.Released S) : Prop :=
  ∀ (code : U8) (pointer : Usize) (exempt : Bool), 40 ≤ at_.limit.val →
    at_.limit.val ≤ (bytes packet).length →
    ∃ r s', receive6.Ip.problem6 inst s packet at_ code pointer exempt released = ok (r, s') ∧
      Reported6 bytes s m1 packet at_ code pointer exempt r s'

theorem problem6_spec {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (packet : B) (at_ : receive6.Walking) (code : U8) (pointer : Usize) (exempt : Bool)
    (released : receive6.Released S) (rs : Released6 s m released m1)
    (small : released.count.val < 2)
    (header : 40 ≤ at_.limit.val) (inside : at_.limit.val ≤ (bytes packet).length) :
    ∃ r s', receive6.Ip.problem6 inst s packet at_ code pointer exempt released = ok (r, s') ∧
      Reported6 bytes s m1 packet at_ code pointer exempt r s' := by
  unfold Reported6
  obtain ⟨sl, hsl, slv⟩ := laws.read packet
  have long : 40 ≤ sl.val.length := by rw [slv]; omega
  obtain ⟨lim, hlim, limv⟩ := error_limit6_spec sl at_.limit
  have mr := may_report6_spec inst s sl at_.limit lim at_.group exempt long limv
  rw [slv] at mr limv
  have limLe : lim.val ≤ (bytes packet).length := by
    rw [limv]
    unfold IpSpec.errorLimit6
    split
    · rw [octets_length]
    · exact inside
  have lim40 : 40 ≤ lim.val := by
    rw [limv]
    unfold IpSpec.errorLimit6
    split
    · rw [octets_length]; omega
    · exact header
  unfold receive6.Ip.problem6
  simp only [hsl, bind_ok, hlim, mr]
  cases allowed : IpSpec.mayReport6 (conf s.config Q S F H) (octets (bytes packet))
      at_.limit.val at_.group exempt with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨s', hfree, rel', freed⟩ := free_released_spec bytes inst s m rel released rs.1 m1
      (rs.frees bytes inst rel)
    refine ⟨true, s', by simp [hfree], freed.config, freed.handles, .inl ⟨rfl, m1, ?_,
      by simpa [freed.config] using rel'.fits, rel'⟩⟩
    simp only [IpSpec.Machine.report, Bool.false_eq_true, ↓reduceIte]
    exact .done m1 rel'.controls rel'.errors
  | true =>
    simp only [↓reduceIte]
    have cast : (UScalar.cast .U32 pointer).val = pointer.val % 2 ^ 32 := by
      rw [UScalar.cast_val_eq]; rfl
    let r : engine.Report B :=
      { ipv6 := true, kind := 4#u8, code := code, pointer := UScalar.cast .U32 pointer,
        invoking := { buf := packet, span := { start := 0#usize, «end» := lim } } }
    have hin : HeldIn bytes r.invoking := ⟨by simp [r], by simp only [r]; omega⟩
    have heldv : held bytes r.invoking =
        (octets (bytes packet)).take (IpSpec.errorLimit6 (octets (bytes packet)) at_.limit.val) := by
      rw [← limv]
      simp [r, held, octets, List.map_take]
    have longR : 40 ≤ (held bytes r.invoking).length := by
      rw [heldv, List.length_take, octets_length, ← limv]; omega
    have view : reportView bytes r =
        IpSpec.problem6 (octets (bytes packet)) at_.limit.val code.val pointer.val := by
      simp only [reportView, r, cast, heldv, IpSpec.problem6]
      rfl
    obtain ⟨lend, settle, row, inner, fr⟩ :=
      released_small bytes inst s m m1 rel released rs small
    obtain ⟨s1, freed, rel1⟩ := frees_rel bytes inst s m rel row m1 fr
    obtain ⟨l, ch, f, v, eq⟩ := Freed.of_freedAt freed
    have fcfg := (Freed.of_freedAt freed).config
    have mid : m1.report true
        (IpSpec.problem6 (octets (bytes packet)) at_.limit.val code.val pointer.val) =
        { m1 with errors := [reportView bytes r] } := by
      rw [view]; simp [IpSpec.Machine.report, rel1.errors]
    obtain ⟨b, t, run, cfg', hs, cases⟩ := report6_spec bytes laws s1 m1 rel1 r rfl hin longR
    have comm := report_freed bytes inst s s1 m m1 rel rel1 row freed r
    rw [run, fromFreed_ok] at comm
    simp only [r] at comm
    have handles : HandlesStep s t := by
      rw [eq] at hs
      exact hs
    rw [mid]
    simp only [lift, bind_ok, lend, inner, uncurry_apply_pair, comm, settle]
    refine ⟨b, if b then t else s, rfl, ?_, ?_, ?_⟩
    · cases b
      · rfl
      · simpa only [↓reduceIte, fcfg] using cfg'
    · cases b
      · exact HandlesStep.refl s
      · exact handles
    · rw [fcfg] at cases
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at cases ⊢
        obtain ⟨-, enabled, none⟩ := cases
        exact .inr ⟨trivial, by trivial, enabled, none⟩
      · simp only [↓reduceIte] at cases ⊢
        exact .inl ⟨trivial, cases⟩


/-! ## The arms `dispatch6` is given, and the walk's upper and problem ends -/

/-- What an ICMPv6 arm of `dispatch6` gives, for the messages `kindOk`
names (the `Icmp4Arm` form): a checked ICMPv6 message (valid for every
specific destination) whose octets `kindOk` accepts is `Dispatched6` from
the machine with the released reassemblies removed. -/
def Icmp6Arm {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (kindOk : List UInt8 → Prop) : Prop :=
  ∀ m1 (released : receive6.Released S), Released6 s m released m1 →
    released.count.val < 2 →
    ∀ (packet : B) (at_ : receive6.Walking) (protocol : U8) (position : Usize),
    Input6 bytes packet at_ position → protocol.val = 58 →
    (∀ spec, IpSpec.ValidIcmp (IpSpec.control6 (octets (bytes packet)) at_.limit.val
      position.val at_.fragmented spec)) →
    kindOk (FictionetSpec.Ip.slice (octets (bytes packet)) position.val
      (at_.limit.val - position.val)) →
    ∃ r s', receive6.Ip.dispatch6 inst s packet at_ protocol position released = ok (r, s') ∧
      Dispatched6 bytes s m1 (octets (bytes packet)) at_.limit.val protocol.val position.val
        at_.fragmented at_.group r s'

/-- What `dispatch6` gives from `s` (the `Dispatch4Arms` form): with fewer
than two released rows, for every upper-layer header the walk can reach,
`Dispatched6` from the machine with the released reassemblies removed. -/
def Dispatch6Arms {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) : Prop :=
  ∀ m1 (released : receive6.Released S), Released6 s m released m1 →
    released.count.val < 2 →
    ∀ (packet : B) (at_ : receive6.Walking) (protocol : U8) (position : Usize),
    Input6 bytes packet at_ position →
    ∃ r s', receive6.Ip.dispatch6 inst s packet at_ protocol position released = ok (r, s') ∧
      Dispatched6 bytes s m1 (octets (bytes packet)) at_.limit.val protocol.val position.val
        at_.fragmented at_.group r s'

/-- An upper-layer header the walk reaches lies between where it starts and
the packet's limit. -/
theorem walk_upper (cfg : IpSpec.Config) (p : List UInt8) (limit : Nat) (mc : Bool)
    {pr fp : Nat} :
    ∀ (fuel nh position field : Nat) (first : Bool), position ≤ limit →
      IpSpec.walk cfg p limit mc fuel nh position field first = .upper pr fp →
      position ≤ fp ∧ fp ≤ limit := by
  intro fuel
  induction fuel with
  | zero =>
    intro nh position field first _ h
    simp only [IpSpec.walk] at h
    cases h
  | succ fuel ih =>
    intro nh position field first le h
    simp only [IpSpec.walk] at h
    repeat' split at h
    all_goals (try (cases h; done))
    all_goals first
      | (cases h; done)
      | (injection h with h1 h2; subst h1 h2; exact ⟨Nat.le_refl _, le⟩)
      | (have hb : position + (8 + 8 * byteAt p (position + 1)) ≤ limit := (by omega)
         obtain ⟨a, b⟩ := ih _ _ _ _ hb h
         exact ⟨by omega, b⟩)
      | simp_all

theorem findJumbo_lt : ∀ (n : Nat) (l : List UInt8) (pos : Nat) (j : Nat × Nat),
    l.length ≤ n → FictionetSpec.Ip.findJumboPayload pos l = some j → j.2 < 2 ^ 32
  | 0, [], pos, j, _, h => by simp [FictionetSpec.Ip.findJumboPayload] at h
  | 0, _ :: _, _, _, hl, _ => by simp at hl
  | n, [], pos, j, _, h => by simp [FictionetSpec.Ip.findJumboPayload] at h
  | n + 1, t :: rest, pos, j, hl, h => by
    rw [FictionetSpec.Ip.findJumboPayload.eq_def] at h
    try dsimp only at h
    split at h
    · exact findJumbo_lt n rest (pos + 1) j (by simp at hl; omega) h
    · cases rest with
      | nil => cases h
      | cons len data =>
        try dsimp only at h
        split at h
        · cases h
        · split at h
          · cases h
            exact be32_lt data 0
          · exact findJumbo_lt n _ _ j (by simp at hl ⊢; omega) h

/-- RFC 8200 3 and RFC 2675 2: the Payload Length is 16 bits and a Jumbo
Payload Length 32. -/
theorem payloadLength6_lt (p : List UInt8) : IpSpec.payloadLength6 p < 2 ^ 32 := by
  unfold IpSpec.payloadLength6 FictionetSpec.Ip.v6PacketPayloadLength
  split
  · cases j : FictionetSpec.Ip.v6JumboField p with
    | none => simp
    | some x =>
      simp only [Option.map_some, Option.getD_some]
      unfold FictionetSpec.Ip.v6JumboField at j
      split at j
      · exact findJumbo_lt _ _ _ x le_rfl j
      · cases j
  · have a := byteAt_lt256 p 4
    have b := byteAt_lt256 p 5
    simp [FictionetSpec.Ip.v6PayloadLength, FictionetSpec.Ip.be16, FictionetSpec.Ip.beNat,
      List.range_succ]
    omega

/-- `Receive6` at a walk that reaches an upper-layer header is that header's
dispatch. -/
theorem receive6_upper_inv {cfg : IpSpec.Config} {s mid : IpSpec.Machine} {p : List UInt8}
    {limit nh position field : Nat} {first lm fragmented : Bool} {pr fp : Nat}
    (h : IpSpec.Receive6 cfg s p limit nh position field first lm fragmented mid)
    (walked : IpSpec.walkFrom cfg p limit nh position field first = .upper pr fp) :
    IpSpec.Dispatch6 cfg p limit pr fp fragmented lm s mid := by
  cases h
  all_goals simp_all

/-- RFC 8200 4: a walk that reaches an upper-layer header goes to
`dispatch6` (`Receive6.upper`); with the arms, `step6` ends the packet as the
spec's `LowerStep`: taken when a dispatch and its drain fit, else the engine
unchanged and the packet refused (`Admitted.congested`). -/
theorem step6_upper {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (p0 : List UInt8) (lm : Bool) (packet : B) (at_ : receive6.Walking)
    (released : receive6.Released S)
    (w : Walk6 (conf s.config Q S F H) m p0 lm m1 (octets (bytes packet)) at_)
    (protocol fp : Nat)
    (walked : IpSpec.walkFrom (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val
      at_.nh.val at_.position.val at_.field.val (firstOf at_.order) = .upper protocol fp)
    (go : ∀ (pr : U8) (pos : Usize), Input6 bytes packet at_ pos →
      ∃ r s', receive6.Ip.dispatch6 inst s packet at_ pr pos released = ok (r, s') ∧
        Dispatched6 bytes s m1 (octets (bytes packet)) at_.limit.val pr.val pos.val
          at_.fragmented at_.group r s') :
    ∃ s', receive6.Ip.step6 inst s packet at_ released = ok (.Done, s') ∧
      LowerStep bytes s m (.packet6 p0 lm) s' := by
  obtain ⟨sl, hsl, slv⟩ := laws.read packet
  obtain ⟨wk, hwk, wkv⟩ := walk6_spec s.config Q S F H sl at_.limit at_.nh at_.position
    at_.field at_.order
  rw [slv, orderFirst_firstOf, walked] at wkv
  cases wk with
  | Upper pr pos =>
    simp only [walkOf, IpSpec.Walk.upper.injEq] at wkv
    obtain ⟨prv, posv⟩ := wkv
    obtain ⟨lo, hi⟩ := walk_upper _ _ _ _ _ _ _ _ _ w.bounded walked
    have inside := w.inside
    rw [octets_length] at inside
    have inp : Input6 bytes packet at_ pos := by
      refine ⟨by have := w.header; omega, inside, by have := w.header; omega, by omega, ?_⟩
      rw [w.limit]
      have := payloadLength6_lt (octets (bytes packet))
      omega
    obtain ⟨r, s', run, cfg', hs, out⟩ := go pr pos inp
    refine ⟨s', ?_, cfg', hs, ?_⟩
    · unfold receive6.Ip.step6
      simp [hsl, hwk, run]
    · rw [prv, posv] at out
      cases r with
      | true =>
        simp only [↓reduceIte] at out
        obtain ⟨mid, after, d, drain, fits, rel'⟩ := out
        have here : ReceiveAt (conf s.config Q S F H) m1 (octets (bytes packet)) at_ mid :=
          .upper _ _ _ _ _ _ _ _ _ _ _ _ walked d
        exact ⟨after, .accept (.packet6 m mid after p0 lm w.wf w.addressed (w.into mid here)
          drain) (cfg' ▸ fits), rel'⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at out
        obtain ⟨hss, ⟨mid, after, d, drain⟩, none⟩ := out
        have here : ReceiveAt (conf s.config Q S F H) m1 (octets (bytes packet)) at_ mid :=
          .upper _ _ _ _ _ _ _ _ _ _ _ _ walked d
        refine ⟨m, .congested trivial ⟨after, .packet6 m mid after p0 lm w.wf w.addressed
          (w.into mid here) drain⟩ ?_, hss ▸ rel⟩
        rintro ⟨after', tr, fits'⟩
        cases tr with
        | malformed6 => exact absurd w.wf ‹¬ IpSpec.WellFormed6 p0›
        | misaddressed6 => exact absurd w.addressed ‹¬ IpSpec.Addressed6 _ p0›
        | packet6 mid' _ _ _ _ _ receive drain' =>
          have d' := receive6_upper_inv (w.back mid' receive) walked
          exact none ⟨mid', after', d', drain', fits'⟩
  | _ => simp [walkOf] at wkv

/-- RFC 8200 4 and RFC 4443 3.4 (`Receive6.problem`): a walk that ends with
a Parameter Problem raises it through `problem6`, with the released rows
freed; `step6` ends the packet as the spec's `LowerStep`. -/
theorem step6_problem {Draft : Type} {draft : Draft → List U8} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (p0 : List UInt8) (lm : Bool) (packet : B) (at_ : receive6.Walking)
    (released : receive6.Released S)
    (w : Walk6 (conf s.config Q S F H) m p0 lm m1 (octets (bytes packet)) at_)
    (reports : Problem6Goes bytes inst s m1 packet at_ released)
    (code pointer : Nat) (exempt : Bool)
    (walked : IpSpec.walkFrom (conf s.config Q S F H) (octets (bytes packet)) at_.limit.val
      at_.nh.val at_.position.val at_.field.val (firstOf at_.order) = .problem code pointer exempt) :
    ∃ s', receive6.Ip.step6 inst s packet at_ released = ok (.Done, s') ∧
      LowerStep bytes s m (.packet6 p0 lm) s' := by
  obtain ⟨sl, hsl, slv⟩ := laws.read packet
  obtain ⟨wk, hwk, wkv⟩ := walk6_spec s.config Q S F H sl at_.limit at_.nh at_.position
    at_.field at_.order
  rw [slv, orderFirst_firstOf, walked] at wkv
  cases wk with
  | Problem c pt ex =>
    simp only [walkOf, IpSpec.Walk.problem.injEq] at wkv
    obtain ⟨cv, ptv, exv⟩ := wkv
    have inside := w.inside
    rw [octets_length] at inside
    obtain ⟨r, s', run, cfg', hs, out⟩ := reports c pt ex
      (by have := w.header; have := w.bounded; omega) inside
    refine ⟨s', ?_, cfg', hs, ?_⟩
    · unfold receive6.Ip.step6
      simp [hsl, hwk, run]
    · rw [cv, ptv, exv] at out
      have here : ∀ mid, mid = (m1.report (IpSpec.mayReport6 (conf s.config Q S F H)
          (octets (bytes packet)) at_.limit.val at_.group exempt)
          (IpSpec.problem6 (octets (bytes packet)) at_.limit.val code pointer)) →
          ReceiveAt (conf s.config Q S F H) m1 (octets (bytes packet)) at_ mid := by
        rintro mid rfl
        exact .problem _ _ _ _ _ _ _ _ _ _ _ _ walked
      rcases out with ⟨-, after, drain, fits, rel'⟩ | ⟨-, hss, ⟨after, drain⟩, none⟩
      · exact ⟨after, .accept (.packet6 m _ after p0 lm w.wf w.addressed
          (w.into _ (here _ rfl)) drain) (cfg' ▸ fits), rel'⟩
      · refine ⟨m, .congested trivial ⟨after, .packet6 m _ after p0 lm w.wf w.addressed
          (w.into _ (here _ rfl)) drain⟩ ?_, hss ▸ rel⟩
        rintro ⟨after', tr, fits'⟩
        cases tr with
        | malformed6 => exact absurd w.wf ‹¬ IpSpec.WellFormed6 p0›
        | misaddressed6 => exact absurd w.addressed ‹¬ IpSpec.Addressed6 _ p0›
        | packet6 mid' _ _ _ _ _ receive drain' =>
          have back := w.back mid' receive
          unfold ReceiveAt at back
          have e : mid' = m1.report (IpSpec.mayReport6 (conf s.config Q S F H)
              (octets (bytes packet)) at_.limit.val at_.group exempt)
              (IpSpec.problem6 (octets (bytes packet)) at_.limit.val code pointer) := by
            cases back
            all_goals simp_all [IpSpec.Machine.drop]
          rw [e] at drain'
          exact none ⟨after', drain', fits'⟩
  | _ => simp [walkOf] at wkv

end Steps

end IpRust

#print axioms IpRust.known_icmp6_spec
#print axioms IpRust.error_limit6_spec
#print axioms IpRust.spec_dest6_spec
#print axioms IpRust.icmp_checksum6_spec
#print axioms IpRust.step6_quiet
#print axioms IpRust.released_small
#print axioms IpRust.specDest6_storage
#print axioms IpRust.delivery6_choice
#print axioms IpRust.control6_choice
#print axioms IpRust.dispatch6_control_front
#print axioms IpRust.dispatch6_neighbor_bad
#print axioms IpRust.dispatch6_icmp_bad
#print axioms IpRust.emit_neighbor_released
#print axioms IpRust.dispatch6_neighbor
#print axioms IpRust.quotedUpper_fuel
#print axioms IpRust.quoted_upper_loop_spec
#print axioms IpRust.quoted_upper_spec
#print axioms IpRust.anycast6_spec
#print axioms IpRust.may_report6_spec
#print axioms IpRust.dispatch6_delivery_front
#print axioms IpRust.emit_released_spec
#print axioms IpRust.dispatch6_ipsec
#print axioms IpRust.dispatch6_upper
#print axioms IpRust.report6_spec
#print axioms IpRust.problem6_spec
#print axioms IpRust.walk_upper
#print axioms IpRust.findJumbo_lt
#print axioms IpRust.payloadLength6_lt
#print axioms IpRust.receive6_upper_inv
#print axioms IpRust.step6_upper
#print axioms IpRust.step6_problem
