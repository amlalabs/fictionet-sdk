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

/-- What `dispatch6` is given: the packet holds its IPv6 header and the walk's
`limit`, the upper-layer header starts inside it, and the packet is one IPv6
packet (Payload Length is 16 bits, a Jumbo Payload Length 32, RFC 2675 2).
`short` is the length `may_report6` needs until `quoted_upper` stops forming
`len + 1` (ledger 03:44). -/
structure Input6 (packet : B) (at_ : receive6.Walking) (position : Usize) : Prop where
  long : 40 ≤ (bytes packet).length
  inside : at_.limit.val ≤ (bytes packet).length
  header : 40 ≤ position.val
  upper : position.val ≤ at_.limit.val
  bounded : at_.limit.val ≤ 2 ^ 32 + 39
  short : (bytes packet).length < Usize.max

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

/-- With fewer than two released rows nothing is set aside or settled, and the
innermost row is the one `Frees` names for `m1`. -/
theorem released_small {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (released : receive6.Released S) (rs : Released6 s m released m1)
    (small : released.count.val < 2) :
    receive6.Ip.lend inst s released = ok (0#u64, s) ∧
      (∀ (t : engine.Ip B Q S F H) (taken : Bool) (lent : U64),
        receive6.Ip.settle inst t taken lent released = ok t) ∧
      ∃ row, receive6.Released.innermost released = ok row ∧ Frees s m row m1 := by
  have lt : released.count < 2#usize := by simpa using small
  refine ⟨by simp [receive6.Ip.lend, lt],
    fun t taken lent => by simp [receive6.Ip.settle, lt], ?_⟩
  have all := rs.frees bytes inst rel
  by_cases zero : released.count = 0#usize
  · have rows : releasedRows released = [] := by simp [releasedRows, zero]
    rw [rows] at all
    exact ⟨types.END, by simp [receive6.Released.innermost, zero], .inl ⟨rfl, all⟩⟩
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
    unfold receive6.Released.innermost
    have within : ¬ released.count > S := by
      intro h
      have := rs.1
      change S.val < released.count.val at h
      omega
    have sub : released.count - 1#usize = ok 0#usize := by
      obtain ⟨n, hn, hv⟩ := ok_of_spec
        (Usize.sub_spec (x := released.count) (y := 1#usize) (by scalar_tac))
      have nzero : n = 0#usize := UScalar.eq_of_val_eq (by simpa [one] using hv.1)
      simpa [nzero] using hn
    simp [zero, within, sub, hrow]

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
    (src dst : U128) (hop : U8) (spec : Option types.Address) : engine.Control B :=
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

end Steps

end IpRust

#print axioms IpRust.known_icmp6_spec
#print axioms IpRust.error_limit6_spec
#print axioms IpRust.spec_dest6_spec
#print axioms IpRust.icmp_checksum6_spec
#print axioms IpRust.may_report6_overflow_example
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
