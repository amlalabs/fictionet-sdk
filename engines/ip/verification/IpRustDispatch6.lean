import IpRustWalk6
import IpRustReassembly6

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

/-- A maximum-length quotation overflows the Rust walk's initial fuel. -/
theorem quoted_upper_max_overflow (p : Slice U8) (nh : U8) (start : Usize)
    (full : p.val.length = Usize.max) :
    receive.quoted_upper p nh start = fail .integerOverflow := by
  have outside : ¬ UScalar.check_bounds .Usize (Usize.max + 1) := by
    simp only [UScalar.check_bounds, decide_eq_true_eq, Usize.max, Usize.numBits]
    omega
  have overflow : Slice.len p + 1#usize = (fail .integerOverflow : Result Usize) := by
    change UScalar.tryMk .Usize ((Slice.len p).val + (1#usize).val) = _
    simp only [Slice.len_val, full, show (1#usize).val = 1 from rfl]
    unfold UScalar.tryMk UScalar.tryMkOpt
    rw [dite_eq_right outside]
    rfl
  simp [receive.quoted_upper, overflow]

/-- The receive guard reaches that overflow before inspecting the packet. -/
theorem may_report6_max_overflow {B Draft : Type} {Q S F H : Usize}
    (inst : buffer.Buffer B Draft) (s : engine.Ip B Q S F H)
    (p : Slice U8) (limit : Usize) (group exempt : Bool)
    (full : p.val.length = Usize.max) (bound : limit.val = Usize.max) :
    receive.Ip.may_report6 inst s p limit group exempt = fail .integerOverflow := by
  have within : limit ≤ Slice.len p := by
    change limit.val ≤ p.val.length
    omega
  obtain ⟨quoted, taken, _bytes, size⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      (α := U8) { «end» := limit } p (by simpa using within))
  have quoted_full : quoted.val.length = Usize.max := by
    change quoted.length = Usize.max
    rw [size, bound]
  obtain ⟨nh, read, _value⟩ := byte_at_spec p 6#usize
  unfold receive.Ip.may_report6
  dsimp only
  rw [ite_eq_left within, Slice.index_SliceIndexRangeToUsizeSliceInst, taken, bind_ok,
    read, bind_ok, quoted_upper_max_overflow quoted nh 40#usize quoted_full]
  simp

/-- A concrete maximum-length packet makes the receive guard overflow,
while the specification forbids a report for its link classification. -/
theorem may_report6_overflow_example {B Draft : Type} {Q S F H : Usize}
    (inst : buffer.Buffer B Draft) (s : engine.Ip B Q S F H) :
    let p := Slice.from (List.replicate Usize.max 17#u8) (by simp)
    40 ≤ p.val.length ∧ core.num.Usize.MAX.val ≤ p.val.length ∧
      walk6.error_limit6 p core.num.Usize.MAX = ok core.num.Usize.MAX ∧
      receive.Ip.may_report6 inst s p core.num.Usize.MAX true false = fail .integerOverflow ∧
      IpSpec.mayReport6 (conf s.config Q S F H) (octets p.val) Usize.max true false = false := by
  intro p
  have full : p.val.length = Usize.max := by simp [p]
  have six : 6 < Usize.max := by scalar_tac
  obtain ⟨nh, hnh, nhv⟩ := byte_at_spec p 6#usize
  have nv : nh = 17#u8 := by
    apply UScalar.eq_of_val_eq
    rw [nhv]
    simp only [p, Slice.from_val, octets, List.map_replicate, byteAt,
      show (6#usize).val = 6 from rfl, List.getElem?_replicate, six, ↓reduceIte,
      Option.map_some, Option.getD_some, octet_toNat]
  refine ⟨by rw [full]; scalar_tac, by simp [full], ?_, ?_, ?_⟩
  · unfold walk6.error_limit6
    rw [hnh, nv, bind_ok]
    rfl
  · exact may_report6_max_overflow inst s p core.num.Usize.MAX true false full (by simp)
  · simp [IpSpec.mayReport6]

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
    (by_limit : at_.position.val ≤ at_.limit.val) (room : at_.limit.val + 2400 ≤ Usize.max)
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
    at_.field at_.order by_limit room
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

end Steps

end IpRust

#print axioms IpRust.known_icmp6_spec
#print axioms IpRust.error_limit6_spec
#print axioms IpRust.spec_dest6_spec
#print axioms IpRust.icmp_checksum6_spec
#print axioms IpRust.may_report6_overflow_example
#print axioms IpRust.step6_quiet
