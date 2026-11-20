import IpRustSend6
import IpRustFragmentable6
import IpRustTransmitFragments4

/-! # The plan, frames and commit loops of `transmit_fragments6`

The Rust side of an IPv6 packet in fragments (RFC 8200 4.5), as
`transmit_fragments6` and `commit_fragments6` (`src/send6.rs`) build it:

* `plan_for6_icmp_spec`: the plan of an ICMPv6 message, eight octets of
  ICMP header before its data: no Per-Fragment headers, and RFC 8200 4.5's
  plan of the whole message at EMTU_S (`IpSpec.fragmentPlan6`).
* `fragHead6` and `frag_head6_spec`: the 48 octets of a fragment's
  headers, the IPv6 header with Next Header 44 and the Fragment header,
  as `write_head6` with `Ext6.Fragment` and the offset word write them.
* `fragment_frame6_plain_spec`: frame `k` of a plan with no Per-Fragment
  headers: those headers, then octets `start` to `end` of the ICMP header
  (if any) and the body.
* `commit_fragments6_loop0_spec`: the charge of the fragments, each
  `fragment_charge` with the IPv6 quote room.
* `commit_fragments6_loop1_spec`: the frames on the transmit queue and the
  prefixes the history keeps. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)
open FictionetSpec.Ip (natBytes slice byteAt)

set_option linter.unusedSimpArgs false

namespace IpRust

section Plan6

/-- `Plan6.start`: fragment `k` starts `k` chunks in. -/
theorem plan6_start_spec (pl : send6.Plan6) (k : U64) (small : k.val * pl.chunk.val < 2 ^ 64) :
    ∃ a, send6.Plan6.start pl k = ok a ∧ a.val = k.val * pl.chunk.val := by
  obtain ⟨a, ha, hav⟩ := ok_of_spec (U64.mul_spec (x := k) (y := pl.chunk) (by scalar_tac))
  exact ⟨a, ha, by simpa using hav⟩

/-- `Plan6.end`: fragment `k` ends a chunk later, the last at the end of
the octets. -/
theorem plan6_end_spec (pl : send6.Plan6) (k : U64) (hk : k.val + 1 < 2 ^ 64)
    (small : (k.val + 1) * pl.chunk.val < 2 ^ 64) :
    ∃ b, send6.Plan6.«end» pl k = ok b ∧
      b.val = if k.val + 1 = pl.count.val then pl.length.val else (k.val + 1) * pl.chunk.val := by
  unfold send6.Plan6.«end»
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.add_spec (x := k) (y := 1#u64) (by scalar_tac))
  have iv : i.val = k.val + 1 := by simpa using hiv
  simp only [hi, bind_ok]
  by_cases e : k.val + 1 = pl.count.val
  · have c : i = pl.count := UScalar.eq_of_val_eq (by rw [iv, e])
    exact ⟨pl.length, by rw [ite_yes c], by rw [ite_yes e]⟩
  · have c : ¬ i = pl.count := fun h => e (by rw [← iv, h])
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (U64.mul_spec (x := i) (y := pl.chunk) (by
      rw [iv]; scalar_tac))
    exact ⟨b, by rw [ite_no c]; exact hb, by rw [ite_no e]; simpa [iv] using hbv⟩

/-- `per_fragment6` with Next Header 58 (ICMPv6): no Per-Fragment headers. -/
theorem per_fragment6_icmp (body : Slice U8) (hl : body.val.length ≤ 65535) :
    send6.per_fragment6 body 58#u8 = ok (some (0#usize, 0#usize)) := by
  obtain ⟨o, ho, hov⟩ := per_fragment6_spec body 58#u8 hl
  have walk : IpSpec.perFragment6 (octets body.val) (body.val.length + 1) (58#u8 : U8).val 0 0 0 =
      some (0, 0) := by
    simp [IpSpec.perFragment6]
  rw [walk] at hov
  rcases o with _ | ⟨pre, fld⟩
  · cases hov
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hov
    have e1 : pre = 0#usize := UScalar.eq_of_val_eq (by simpa using hov.1)
    have e2 : fld = 0#usize := UScalar.eq_of_val_eq (by simpa using hov.2)
    rw [ho, e1, e2]

/-- `plan_for6` for an ICMPv6 message, eight octets of ICMP header before
`body`: RFC 8200 4.5's plan of all `8 + body` octets at EMTU_S, with no
Per-Fragment headers (the ICMP header holds the upper-layer header, so
there is no walk). -/
theorem plan_for6_icmp_spec (body : Slice U8) (emtu : U64) (hl : 8 + body.val.length ≤ 65535) :
    ∃ o, send6.plan_for6 58#u8 body 8#u64 emtu = ok o ∧
      (o.isSome = true ↔ (48 < emtu.val ∧ 8 ≤ (emtu.val - 48) / 8 * 8)) ∧
      ∀ pl, o = some pl → pl.«prefix».val = 0 ∧ pl.field.val = 0 ∧
        pl.length.val = 8 + body.val.length ∧
        pl.chunk.val = (emtu.val - 48) / 8 * 8 ∧
        pl.count.val = (IpSpec.fragmentPlan6 emtu.val 0 (8 + body.val.length)).length := by
  unfold send6.plan_for6
  rw [per_fragment6_icmp body (by omega)]
  have bl : (UScalar.cast .U64 (Slice.len body)).val = body.val.length := by
    rw [UScalar.cast_val_eq, Slice.len_val, Nat.mod_eq_of_lt (by scalar_tac)]
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (U64.add_spec (x := 8#u64)
    (y := UScalar.cast .U64 (Slice.len body)) (by rw [bl]; scalar_tac))
  have i2v : i2.val = 8 + body.val.length := by rw [hi2v, bl]; rfl
  have z : (UScalar.cast .U64 (0#usize : Usize)) = 0#u64 := by
    apply UScalar.eq_of_val_eq; simp
  obtain ⟨len, hlen, hlenv⟩ := ok_of_spec (U64.sub_spec (x := i2) (y := 0#u64) (by simp))
  have lenv : len.val = 8 + body.val.length := by rw [hlenv.1, i2v]; simp
  obtain ⟨o, ho, iff, each⟩ := plan6_spec emtu 0#u64 0#u64 len (by omega) (by simp)
  simp only [lift, hi2, z, hlen, bind_ok, ho]
  have l8 : ¬ ((8#u64 : U64) = 0#u64) := by decide
  refine ⟨o, ?_, ?_, ?_⟩
  · rcases o with _ | pl <;> simp [l8, z, hlen, ho]
  · rw [iff]; simp only [show (0#u64 : U64).val = 0 from rfl, Nat.add_zero, Nat.sub_zero]
    constructor
    · intro h; exact ⟨h.1, h.2.1⟩
    · intro h; exact ⟨h.1, h.2, by omega⟩
  · intro pl hpl
    obtain ⟨e1, e2, e3, e4, e5, -⟩ := each pl hpl
    refine ⟨by rw [e1]; rfl, by rw [e2]; rfl, by rw [e3, lenv], by rw [e4]; rfl, ?_⟩
    rw [e5, lenv]; rfl

end Plan6

section Head6

/-- The 48 octets of an IPv6 fragment's headers (RFC 8200 3 and 4.5), as
`write_head6` with `Ext6.Fragment id` and the offset word write them:
version and Traffic Class (`b0`, `b1`), a zero Flow Label, Payload Length
`8 + len`, Next Header 44, the Hop Limit, the two addresses, then the
Fragment header: Next Header `proto`, a zero Reserved octet, the offset
word `off` (Fragment Offset, Res and M) and the Identification. -/
def fragHead6 (b0 b1 hop proto : UInt8) (src dst : U128) (len off id : Nat) : List UInt8 :=
  [b0, b1, 0, 0] ++ natBytes 2 (8 + len) ++ [44, hop] ++ a16 src ++ a16 dst ++ [proto, 0] ++
    natBytes 2 off ++ natBytes 4 id

theorem fragHead6_length (b0 b1 hop proto : UInt8) (src dst : U128) (len off id : Nat) :
    (fragHead6 b0 b1 hop proto src dst len off id).length = 48 := by
  simp [fragHead6, natBytes_length, length_a16]

/-- The octets `write_head6` leaves for a fragment, once the offset word
is put at 42. -/
theorem frag6_octets (o0 o6 o7 o8 o11 o12 o13 o14 : Array U8 72#usize) (b0 b1 hop proto : U8)
    (src dst : U128) (len : U16) (id : U32) (off : U16)
    (p6 : Put (((((o0.set 0#usize b0).set 1#usize b1).set 2#usize 0#u8).set 3#usize 0#u8).set
      7#usize hop).val o6.val 8 16 src.val)
    (p7 : Put o6.val o7.val 24 16 dst.val) (p8 : Put o7.val o8.val 4 2 len.val)
    (h11 : o11 = ((o8.set 6#usize 44#u8).set 40#usize proto).set 41#usize 0#u8)
    (p12 : Put o11.val o12.val 42 2 0) (p13 : Put o12.val o13.val 44 4 id.val)
    (p14 : Put o13.val o14.val 42 2 off.val) :
    (octets o14.val).take 48 =
      [octet b0, octet b1, 0, 0] ++ natBytes 2 len.val ++ [44, octet hop] ++ a16 src ++
        a16 dst ++ [octet proto, 0] ++ natBytes 2 off.val ++ natBytes 4 id.val := by
  have common := common6_octets o0 o6 o7 b0 b1 hop src dst p6 p7
  subst h11
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, octets_getElem?]
  by_cases hi : i < 48
  · rw [ite_yes hi, p14 i]
    by_cases ho : 42 ≤ i ∧ i < 42 + 2
    · rw [ite_yes ho]
      rcases (by omega : i = 42 ∨ i = 43) with e | e <;> subst e <;>
        simp [a16, List.getElem?_append, natBytes_length, natBytes_getElem?,
          FictionetSpec.Ip.natBytes]
    rw [ite_no ho, p13 i]
    by_cases hw : 44 ≤ i ∧ i < 44 + 4
    · rw [ite_yes hw]
      rcases (by omega : i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47) with e | e | e | e <;> subst e <;>
        simp [a16, List.getElem?_append, natBytes_length, natBytes_getElem?,
          FictionetSpec.Ip.natBytes]
    rw [ite_no hw, p12 i, ite_no ho, set_get_val _ 41#usize _ i (by simp),
      set_get_val _ 40#usize _ i (by simp), set_get_val _ 6#usize _ i (by simp)]
    by_cases e40 : 40 ≤ i
    · rcases (by omega : i = 40 ∨ i = 41) with e | e <;> subst e <;>
        simp [a16, List.getElem?_append, natBytes_length, octet_eq]
    by_cases e6 : i = 6
    · subst e6; simp [List.getElem?_append, natBytes_length]
    simp only [show ¬ (41#usize).val = i by simp; omega, show ¬ (40#usize).val = i by simp; omega,
      show ¬ (6#usize).val = i by simp; omega, ↓reduceIte]
    rw [p8 i]
    by_cases e45 : 4 ≤ i ∧ i < 4 + 2
    · rw [ite_yes e45]
      rcases (by omega : i = 4 ∨ i = 5) with e | e <;> subst e <;>
        simp [List.getElem?_append, natBytes_length, natBytes_getElem?,
          FictionetSpec.Ip.natBytes]
    rw [ite_no e45, common i]
    simp only [a16, List.getElem?_append, List.length_append, natBytes_length,
      natBytes_getElem?, List.length_cons, List.length_nil]
    by_cases a : i < 8
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 7) with e | e | e | e | e <;>
        subst e <;> simp [octet_eq]
    by_cases b : i < 24
    · simp [a, b, show 8 ≤ i by omega, show i - 8 < 16 by omega,
        show 16 - 1 - (i - 8) = 23 - i by omega, show ¬ i = 0 by omega, show ¬ i = 1 by omega,
        show ¬ i = 2 by omega, show ¬ i = 3 by omega, show ¬ i = 7 by omega,
        show i < 40 by omega, show i < 42 by omega, show i < 44 by omega,
        show i - 4 - 2 - 2 < 16 by omega,
        show 16 - 1 - (i - 4 - 2 - 2) = 23 - i by omega, show ¬ i < 4 by omega,
        show ¬ i - 4 < 2 by omega, show ¬ i - 4 - 2 < 2 by omega]
    · simp [a, b, show 24 ≤ i by omega, show i - 8 - 16 < 16 by omega,
        show 16 - 1 - (i - 8 - 16) = 39 - i by omega, show ¬ i = 0 by omega,
        show ¬ i = 1 by omega, show ¬ i = 2 by omega, show ¬ i = 3 by omega,
        show ¬ i = 7 by omega, show i < 40 by omega, show i < 42 by omega,
        show i < 44 by omega, show i - 24 < 16 by omega, show 15 - (i - 24) = 39 - i by omega,
        show ¬ i < 4 by omega, show ¬ i - 4 < 2 by omega, show ¬ i - 4 - 2 < 2 by omega,
        show ¬ i - 4 - 2 - 2 < 16 by omega, show i - 4 - 2 - 2 - 16 < 16 by omega,
        show 16 - 1 - (i - 4 - 2 - 2 - 16) = 39 - i by omega]
  · rw [ite_no hi]
    symm
    apply List.getElem?_eq_none
    simp [a16, natBytes_length]
    omega

/-- `write_head6` with `Ext6.Fragment id` for `len` octets of fragment
data, then the offset word `off` at 42 (`fragment_frame6`): the 48 octets
of `fragHead6`. -/
theorem frag_head6_spec (out : Array U8 72#usize) (h : send.Head) (src dst : U128) (id : U32)
    (hext : h.ext6 = .Fragment id) (len : Usize) (small : 8 + len.val < 65536) (off : U16) :
    ∃ o1 o2, send6.write_head6 out h src dst len = ok (48#usize, o1) ∧
      wire.put16 o1 42#usize off = ok o2 ∧
      (octets o2.val).take 48 =
        fragHead6 (UInt8.ofNat (96 + h.tos.val / 16)) (UInt8.ofNat (h.tos.val % 16 * 16))
          (octet h.hop_limit) (octet h.protocol) src dst len.val off.val id.val := by
  obtain ⟨i, i1, i2, i3, hi, hi1, hi2, hi3, i1v, i3v⟩ := tos_octets h.tos
  let o5 := ((((out.set 0#usize i1).set 1#usize i3).set 2#usize 0#u8).set 3#usize 0#u8).set
    7#usize h.hop_limit
  obtain ⟨o6, h6, p6⟩ := put128_spec o5 8#usize src (by simp)
  obtain ⟨o7, h7, p7⟩ := put128_spec o6 24#usize dst (by simp)
  obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Usize.add_spec (x := 8#usize) (y := len) (by scalar_tac))
  have i4v : i4.val = 8 + len.val := by simpa using hi4v
  let w : U16 := UScalar.cast .U16 i4
  have wv : w.val = 8 + len.val := by
    simp only [w, cast16_val, i4v]; apply Nat.mod_eq_of_lt; omega
  obtain ⟨o8, h8, p8⟩ := put16_spec o7 4#usize w (by simp)
  let o11 := ((o8.set 6#usize 44#u8).set 40#usize h.protocol).set 41#usize 0#u8
  obtain ⟨o12, h12, p12⟩ := put16_spec o11 42#usize 0#u16 (by simp)
  obtain ⟨o13, h13, p13⟩ := put32_spec o12 44#usize id (by simp)
  obtain ⟨o14, h14, p14⟩ := put16_spec o13 42#usize off (by simp)
  refine ⟨o13, o14, ?_, h14, ?_⟩
  · unfold send6.write_head6
    simp only [hi, hi1, hi2, hi3, bind_ok]
    simp (disch := simp) only [update_ok, bind_ok]
    simp only [o5] at h6
    rw [h6, bind_ok, h7, bind_ok]
    simp only [hext, hi4, lift, bind_ok]
    rw [show UScalar.cast .U16 i4 = w from rfl, h8, bind_ok]
    simp only [o11] at h12
    rw [h12, bind_ok, h13, bind_ok]
  · have oct := frag6_octets out o6 o7 o8 o11 o12 o13 o14 i1 i3 h.hop_limit h.protocol src dst w
      id off p6 p7 p8 rfl (by simpa using p12) p13 p14
    rw [oct, wv]
    simp only [fragHead6, octet_eq, i1v, i3v]

/-- The loop that copies the ICMP header after a fragment's headers. -/
theorem fragment_frame6_loop_spec (bs : Array U8 8#usize) (header : Usize)
    (h64 : header.val + 8 ≤ 72) :
    ∀ n (i : Usize) (head : Array U8 72#usize), 8 - i.val = n → i.val ≤ 8 →
      ∃ head', send6.fragment_frame6_loop head header bs i = ok head' ∧
        octets head'.val = FictionetSpec.Ip.overwrite (octets head.val) (header.val + i.val)
          (octets (bs.val.drop i.val))
  | n, i, head, hn, hi => by
    rw [send6.fragment_frame6_loop]
    by_cases lt : i < 8#usize
    · have lt' : i.val < 8 := by simpa using (UScalar.lt_equiv _ _).mp lt
      have bl : bs.val.length = 8 := by simp
      obtain ⟨x, hx, hxv⟩ := index_ok bs i (by simpa using lt')
      obtain ⟨j, hj, hjv⟩ := ok_of_spec (Usize.add_spec (x := header) (y := i) (by scalar_tac))
      have jv : j.val = header.val + i.val := by simpa using hjv
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have i2v : i2.val = i.val + 1 := by simpa using hi2v
      obtain ⟨head', h', hv'⟩ := fragment_frame6_loop_spec bs header h64 (n - 1) i2
        (head.set j x) (by omega) (by omega)
      refine ⟨head', ?_, ?_⟩
      · have hu := update_ok head j x (show j.val < (72#usize).val by simp; omega)
        simp [lt, hx, hj, hu, hi2, h']
      · rw [hv', i2v, Array.set_val_eq, octets_set, jv]
        have drop_i : octets (bs.val.drop i.val) = octet x :: octets (bs.val.drop (i.val + 1)) := by
          rw [List.drop_eq_getElem_cons (by omega)]
          simp only [octets, List.map_cons]
          congr 2
          have := hxv
          rw [List.getElem?_eq_getElem (by omega)] at this
          exact Option.some.inj this
        rw [drop_i, overwrite_cons _ _ _ _ (by simp [octets_length]; omega), Nat.add_assoc]
    · have ge : i.val = 8 := by
        have : ¬ i.val < 8 := fun e => lt ((UScalar.lt_equiv _ _).mpr (by simpa using e))
        omega
      refine ⟨head, by simp only [lt, ↓reduceIte], ?_⟩
      rw [ge, List.drop_eq_nil_of_le (by simp)]
      simp [FictionetSpec.Ip.overwrite, octets]

/-- The offset word of fragment data starting at `start`, a multiple of
eight below 65,536, with M `more` (RFC 8200 4.5: Fragment Offset in
8-octet units, two reserved bits, then M). -/
theorem offset_word_spec (start : U64) (more : Bool) (small : start.val < 65536)
    (eight : start.val % 8 = 0) :
    ∃ off : U16, (do
        let i1 ← lift (UScalar.cast .U16 start)
        let i2 ← lift (i1 &&& 65528#u16)
        lift (i2 ||| (if more then 1#u16 else 0#u16)) : Result U16) = ok off ∧
      off.val = start.val + (if more then 1 else 0) := by
  have c16 : (UScalar.cast .U16 start).val = start.val := by
    rw [cast16_val]; exact Nat.mod_eq_of_lt (by omega)
  have land : ((UScalar.cast .U16 start) &&& 65528#u16).val = start.val := by
    rw [UScalar.val_and, c16, show (65528#u16 : U16).val = 8191 <<< 3 from rfl]
    obtain ⟨q, hq⟩ : ∃ q, start.val = q <<< 3 := ⟨start.val / 8, by rw [Nat.shiftLeft_eq]; omega⟩
    rw [hq, ← Nat.shiftLeft_and_distrib, show (8191 : Nat) = 2 ^ 13 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt]
    rw [Nat.shiftLeft_eq] at hq
    omega
  refine ⟨((UScalar.cast .U16 start) &&& 65528#u16) ||| (if more then 1#u16 else 0#u16),
    by simp [lift], ?_⟩
  rw [UScalar.val_or, land]
  obtain ⟨q, hq⟩ : ∃ q, start.val = q <<< 3 := ⟨start.val / 8, by rw [Nat.shiftLeft_eq]; omega⟩
  cases more
  · simp
  · simp only [↓reduceIte, show (1#u16 : U16).val = 1 from rfl]
    rw [hq, shift_or q 1 3 (by norm_num), Nat.shiftLeft_eq]

end Head6

section Frame6

variable {B : Type} (bytes : B → List U8)

/-- Frame `k` of a plan with no Per-Fragment headers (`fragment_frame6`
with `prefix` zero): `fragHead6` for octets `start` to `end` with the
offset word of `start` and M set but on the last, then those octets of
the ICMP header (if any) and the body. -/
theorem fragment_frame6_plain_spec {Draft : Type} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (first : send.Head) (src dst : U128) (hs : first.source = .V6 src)
    (hd : first.destination = .V6 dst) (id : U32) (hext : first.ext6 = .Fragment id)
    (next : fictionet_core.net.header.Address) (icmp : Option (Array U8 8#usize)) (body : types.Held B)
    (hb : HeldIn bytes body) (plan : send6.Plan6) (k a b : U64) (p0 : plan.«prefix».val = 0)
    (hst : send6.Plan6.start plan k = ok a) (hen : send6.Plan6.«end» plan k = ok b)
    (hk : k.val + 1 < 2 ^ 64) (ab : a.val ≤ b.val)
    (bL : b.val ≤ (leadOf icmp).length + (held bytes body).length)
    (zero : k.val = 0 → a.val = 0) (lead : k.val ≠ 0 → (leadOf icmp).length ≤ a.val)
    (first8 : k.val = 0 → (leadOf icmp).length ≤ b.val)
    (tot : 8 + (b.val - a.val) < 65536) (a16k : a.val < 65536) (a8 : a.val % 8 = 0)
    (small : b.val < 2 ^ 32) :
    ∃ fr, send6.fragment_frame6 inst first next icmp body plan k = ok fr ∧
      FrameIn bytes fr ∧ fr.next_hop = next ∧
      frameBytes bytes fr =
        fragHead6 (UInt8.ofNat (96 + first.tos.val / 16)) (UInt8.ofNat (first.tos.val % 16 * 16))
          (octet first.hop_limit) (octet first.protocol) src dst (b.val - a.val)
          (a.val + (if k.val + 1 < plan.count.val then 1 else 0)) id.val ++
        slice (leadOf icmp ++ held bytes body) a.val (b.val - a.val) := by
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.add_spec (x := k) (y := 1#u64) (by scalar_tac))
  have iv : i.val = k.val + 1 := by simpa using hiv
  have more : (i < plan.count) ↔ k.val + 1 < plan.count.val := by
    rw [← iv]; exact UScalar.lt_equiv _ _
  have flags : (if i < plan.count then ok 1#u16 else ok 0#u16 : Result U16) =
      ok (if decide (k.val + 1 < plan.count.val) then 1#u16 else 0#u16) := by
    by_cases m : k.val + 1 < plan.count.val
    · simp [more.mpr m, m]
    · simp [show ¬ i < plan.count from fun h => m (more.mp h), m]
  obtain ⟨off, hoff, offv⟩ := offset_word_spec a (decide (k.val + 1 < plan.count.val)) a16k a8
  have pz : ¬ plan.«prefix» > 0#u64 := by
    show ¬ (0#u64 : U64).val < plan.«prefix».val; rw [p0]; simp
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (U64.sub_spec (x := b) (y := a) ab)
  have i3v : i3.val = b.val - a.val := hi3v.1
  have c3 : (UScalar.cast .Usize i3).val = b.val - a.val := by
    rw [cast_usize_small i3 (by omega), i3v]
  obtain ⟨o1, o2, hw, hp, oct⟩ := frag_head6_spec (Array.repeat 72#usize 0#u8) first src dst id
    hext (UScalar.cast .Usize i3) (by rw [c3]; omega) off
  rw [c3, offv] at oct
  have kz : (k = 0#u64) ↔ k.val = 0 := by
    constructor
    · intro e; rw [e]; rfl
    · intro e; exact UScalar.eq_of_val_eq (by simpa using e)
  have offEq : a.val + (if decide (k.val + 1 < plan.count.val) = true then 1 else 0) =
      a.val + (if k.val + 1 < plan.count.val then 1 else 0) := by
    by_cases m : k.val + 1 < plan.count.val <;> simp [m]
  rw [offEq] at oct
  have h48 : (UScalar.cast .U8 (48#usize : Usize)).val = 48 := by
    rw [cast_u8_small _ (by simp)]; rfl
  unfold send6.fragment_frame6
  simp only [hst, hen, hi, hs, hd, bind_ok, flags]
  simp only [lift, bind_ok] at hoff
  simp only [lift, bind_ok, pz, ↓reduceIte, hi3, hw, hp]
  rw [show (UScalar.cast .U16 a &&& 65528#u16 ||| (if decide (k.val + 1 < plan.count.val) = true
    then 1#u16 else 0#u16)) = off by simpa using hoff]
  cases icmp with
  | none =>
    rw [show (leadOf none).length = 0 from rfl] at bL
    obtain ⟨fr0, hfr0, fr0v⟩ := sat_sub_spec a 0#u64
    obtain ⟨to0, hto0, to0v⟩ := sat_sub_spec b 0#u64
    simp only [show (0#u64 : U64).val = 0 from rfl, Nat.sub_zero] at fr0v to0v
    obtain ⟨t, i4, i6, ht, hi4, hi6, hin, hheld⟩ := body_part bytes inst laws body hb fr0 to0
      (by omega) (by omega) (by omega)
    refine ⟨engine.Frame.mk next o2 (UScalar.cast .U8 (48#usize : Usize))
      { buf := t, span := { start := i4, «end» := i6 } }, ?_,
      ⟨by rw [h48]; omega, hin⟩, rfl, ?_⟩
    · simp at hfr0 hto0
      simp [hw, hp, ht, hfr0, hto0, hi4, hi6]
    · show octets (o2.val.take (UScalar.cast .U8 (48#usize : Usize)).val) ++ held bytes _ = _
      rw [h48, show octets (o2.val.take 48) = (octets o2.val).take 48 by
        simp [octets, List.map_take], oct, hheld, fr0v, to0v]
      simp [leadOf]
  | some bs =>
    have l8 : (leadOf (some bs)).length = 8 := by simp [leadOf, octets]
    rw [l8] at bL lead first8
    have lb : (octets bs.val).length = 8 := by simp [octets]
    by_cases k0 : k.val = 0
    · have kk : k = 0#u64 := kz.mpr k0
      have a0 := zero k0
      have b8 := first8 k0
      obtain ⟨head2, hl2, hv2⟩ := fragment_frame6_loop_spec bs 48#usize (by simp) 8 0#usize o2
        (by simp) (by simp)
      obtain ⟨fr0, hfr0, fr0v⟩ := sat_sub_spec a 8#u64
      obtain ⟨to0, hto0, to0v⟩ := sat_sub_spec b 8#u64
      simp only [show (8#u64 : U64).val = 8 from rfl] at fr0v to0v
      obtain ⟨t, i4, i6, ht, hi4, hi6, hin, hheld⟩ := body_part bytes inst laws body hb fr0 to0
        (by omega) (by omega) (by omega)
      have h56 : (48#usize : Usize) + 8#usize = ok (56#usize) := by
        obtain ⟨x, hx, hxv⟩ := ok_of_spec (Usize.add_spec (x := 48#usize) (y := 8#usize)
          (by scalar_tac))
        rw [hx]; congr 1; apply UScalar.eq_of_val_eq; simpa using hxv
      have c56 : (UScalar.cast .U8 (56#usize : Usize)).val = 56 := by
        rw [cast_u8_small _ (by simp)]; rfl
      refine ⟨engine.Frame.mk next head2 (UScalar.cast .U8 (56#usize : Usize))
        { buf := t, span := { start := i4, «end» := i6 } }, ?_,
        ⟨by rw [c56]; omega, hin⟩, rfl, ?_⟩
      · simp at hfr0 hto0
        simp [hw, hp, kk, hl2, h56, ht, hfr0, hto0, hi4, hi6]
      · show octets (head2.val.take (UScalar.cast .U8 (56#usize : Usize)).val) ++ held bytes _ = _
        have l1 : (octets o2.val).length = 72 := by simp [octets]
        have ht2 : octets (head2.val.take 56) = (octets o2.val).take 48 ++ octets bs.val := by
          have tk : octets (head2.val.take 56) = (octets head2.val).take 56 := by
            simp [octets, List.map_take]
          rw [tk, hv2]
          simp only [show (0#usize : Usize).val = 0 from rfl, Nat.add_zero, List.drop_zero,
            FictionetSpec.Ip.overwrite, lb]
          rw [List.take_left' (by simp [l1, octets])]
          simp [octets, List.map_take]
        rw [c56, ht2, oct, hheld, fr0v, to0v, a0]
        simp only [Nat.zero_sub, Nat.sub_zero]
        simp only [leadOf, Option.map_some, Option.getD_some, slice, List.drop_zero,
          List.append_assoc]
        congr 1
        rw [List.take_append,
          List.take_of_length_le (show (octets bs.val).length ≤ b.val by rw [lb]; omega), lb]
    · have kn : ¬ k = 0#u64 := fun h => k0 (kz.mp h)
      have a8' := lead k0
      obtain ⟨fr0, hfr0, fr0v⟩ := sat_sub_spec a 8#u64
      obtain ⟨to0, hto0, to0v⟩ := sat_sub_spec b 8#u64
      simp only [show (8#u64 : U64).val = 8 from rfl] at fr0v to0v
      obtain ⟨t, i4, i6, ht, hi4, hi6, hin, hheld⟩ := body_part bytes inst laws body hb fr0 to0
        (by omega) (by omega) (by omega)
      refine ⟨engine.Frame.mk next o2 (UScalar.cast .U8 (48#usize : Usize))
        { buf := t, span := { start := i4, «end» := i6 } }, ?_,
        ⟨by rw [h48]; omega, hin⟩, rfl, ?_⟩
      · simp at hfr0 hto0
        simp [hw, hp, kn, ht, hfr0, hto0, hi4, hi6]
      · show octets (o2.val.take (UScalar.cast .U8 (48#usize : Usize)).val) ++ held bytes _ = _
        rw [h48, show octets (o2.val.take 48) = (octets o2.val).take 48 by
          simp [octets, List.map_take], oct, hheld, fr0v, to0v]
        simp only [leadOf, Option.map_some, Option.getD_some, slice]
        rw [show b.val - 8 - (a.val - 8) = b.val - a.val by omega]
        congr 1
        rw [List.drop_append,
          List.drop_eq_nil_of_le (show (octets bs.val).length ≤ a.val by rw [lb]; omega), lb,
          List.nil_append]

end Frame6


section Commit6

variable {B : Type} (bytes : B → List U8)

/-- Where fragment `j` of a plan of `L` octets in chunks of `Ch`, `C`
fragments, ends (`Plan6.end`). -/
def planEnd6 (L Ch C j : Nat) : Nat := if j + 1 = C then L else (j + 1) * Ch

/-- The charge of fragment `j` (`fragment_charge` with the IPv6 quote
room): its transmit queue row of `48 + P` header octets and its data,
and, when the history keeps it, the prefix a quote covers. -/
def cost6 (hop P L Ch C : Nat) (keeps : Nat → Prop) [DecidablePred keeps] (j : Nat) : Nat :=
  1 + hop + (48 + P + (planEnd6 L Ch C j - j * Ch)) +
    (if keeps j then 1 + min (48 + P + (planEnd6 L Ch C j - j * Ch)) (IpSpec.quoteRoom true)
      else 0)

/-- The charge loop of `commit_fragments6` from fragment `k`: the dropped
rows pass through and every fragment `j` from `k` on adds `cost6`. -/
theorem commit_fragments6_loop0_spec (next : fictionet_core.net.header.Address) (P Fd L Ch C : U64) (history : Bool)
    (d : send.Dropped) (hC : C.val < 2 ^ 16) (hCh : Ch.val < 2 ^ 32) (hP : P.val ≤ 65535)
    (ends : ∀ j, j < C.val → j * Ch.val ≤ planEnd6 L.val Ch.val C.val j ∧
      planEnd6 L.val Ch.val C.val j ≤ L.val) (hL : L.val ≤ 65535) :
    ∀ (k : U64) (charge : U64), k.val ≤ C.val →
      charge.val + ((List.range' k.val (C.val - k.val)).map
        (cost6 (addr next).length P.val L.val Ch.val C.val
          (fun j => history = true ∧ d.new.val ≤ j))).sum < 2 ^ 64 →
      ∃ charge', send6.Ip.commit_fragments6_loop0 next P Fd L Ch C history d charge k =
          ok (d, charge') ∧
        charge'.val = charge.val + ((List.range' k.val (C.val - k.val)).map
          (cost6 (addr next).length P.val L.val Ch.val C.val
            (fun j => history = true ∧ d.new.val ≤ j))).sum := by
  intro k charge hk small
  induction rem : C.val - k.val using Nat.strong_induction_on generalizing k charge with
  | h rem ih =>
    rw [← rem]
    rw [send6.Ip.commit_fragments6_loop0]
    have cmp : (k < C) ↔ k.val < C.val := UScalar.lt_equiv _ _
    by_cases lt : k.val < C.val
    · have range : List.range' k.val (C.val - k.val) =
          k.val :: List.range' (k.val + 1) (C.val - (k.val + 1)) := by
        conv_lhs => rw [show C.val - k.val = (C.val - (k.val + 1)) + 1 by omega]
        rw [List.range'_succ]
      rw [range] at small ⊢
      simp only [List.map_cons, List.sum_cons] at small ⊢
      let p : send6.Plan6 := { «prefix» := P, field := Fd, length := L, chunk := Ch, count := C }
      have mulBound : (k.val + 1) * Ch.val < 2 ^ 64 := by
        have := Nat.mul_le_mul (show k.val + 1 ≤ 2 ^ 16 by omega) (show Ch.val ≤ 2 ^ 32 by omega)
        omega
      obtain ⟨en, hen, env⟩ := plan6_end_spec p k (by omega) mulBound
      obtain ⟨st, hst, stv⟩ := plan6_start_spec p k (by
        have := Nat.mul_le_mul_right Ch.val (show k.val ≤ k.val + 1 by omega)
        show k.val * Ch.val < 2 ^ 64
        omega)
      dsimp only [p] at hen env hst stv
      have bounds := ends k.val lt
      have env' : en.val = planEnd6 L.val Ch.val C.val k.val := by
        rw [env]; rfl
      obtain ⟨i5, hi5, i5v⟩ := add_ok 48#u64 P (by simp; omega)
      obtain ⟨i7, hi7, i7v⟩ := add_ok i5 en (by simp at i5v; omega)
      obtain ⟨wire, hwire, wirev⟩ := ok_of_spec (U64.sub_spec (x := i7) (y := st) (by
        simp at i5v i7v ⊢; omega))
      have wv : wire.val = 48 + P.val + (planEnd6 L.val Ch.val C.val k.val - k.val * Ch.val) := by
        rw [wirev.1, i7v, i5v, env', stv]; simp; omega
      obtain ⟨cost, hcost, cv⟩ := fragment_charge_any next wire (history && (k >= d.new)) true
        (by rw [wv]; omega)
      have kept : (history && (k >= d.new)) = true ↔ history = true ∧ d.new.val ≤ k.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UScalar.le_equiv]
      have cv' : cost.val = cost6 (addr next).length P.val L.val Ch.val C.val
          (fun j => history = true ∧ d.new.val ≤ j) k.val := by
        rw [cv, wv]
        unfold cost6
        by_cases kk : history = true ∧ d.new.val ≤ k.val
        · rw [ite_yes (kept.mpr kk), ite_yes kk]
        · rw [ite_no (fun h => kk (kept.mp h)), ite_no kk]
      obtain ⟨charge1, hcharge, chargev⟩ := add_ok charge cost (by omega)
      obtain ⟨k1, hk1, k1v⟩ := ok_of_spec (U64.add_spec (x := k) (y := 1#u64) (by scalar_tac))
      have kv : k1.val = k.val + 1 := by simpa using k1v
      obtain ⟨out, hout, outv⟩ := ih (C.val - k1.val) (by omega) k1 charge1 (by omega)
        (by rw [chargev, cv', kv]; omega) rfl
      refine ⟨out, ?_, ?_⟩
      · simp only [cmp, lt, ↓reduceIte, fragment_headers_eq, hi5, hen, hi7, hst, hwire, hcost,
          hcharge, hk1, bind_ok]
        exact hout
      · rw [outv, chargev, cv', kv]; omega
    · have eq : k.val = C.val := by omega
      refine ⟨charge, ?_, ?_⟩
      · simp only [cmp, lt, ↓reduceIte]
      · simp [eq]

/-- A loop that, for each fragment `k` below `c`, keeps the frame's prefix
in the sent history when `history` holds from `new` on (`keep_sent`),
then puts the frame on the transmit queue: the commit loop of
`transmit_fragments` and of `commit_fragments6`, given by its step. Each
fragment's frame goes on the queue, the prefixes into the history, the
oldest going when it is full, and nothing else changes. -/
theorem frame_loop_spec {Draft : Type} {Q S F H : Usize}
    (inst : buffer.Buffer B Draft) {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (ipv6 history : Bool) (new c : U64) (frs : Nat → engine.Frame B)
    (fin : ∀ j, j < c.val → FrameIn bytes (frs j))
    (L : U64 → engine.Ip B Q S F H → Result (engine.Ip B Q S F H))
    (step : ∀ k s, k.val < c.val → L k s = (do
      let self1 ← if history && (k >= new) then send.Ip.keep_sent inst s (frs k.val) ipv6
        else ok s
      let (_, q) ← fictionet_core.queue.Queue.push self1.transmitted (frs k.val)
      let k1 ← k + 1#u64
      L k1 { self1 with transmitted := q }))
    (stop : ∀ k s, ¬ k.val < c.val → L k s = ok s) :
    ∀ n (k : U64) (s : engine.Ip B Q S F H) (txs : List (engine.Frame B))
      (ys : List (engine.Sent B)), c.val - k.val = n → k.val ≤ c.val →
      QueueProofs.Holds s.transmitted txs → txs.length + (c.val - k.val) ≤ Q.val →
      DequeProofs.Holds s.sent ys →
      ∃ q D ps, L k s = ok { s with transmitted := q, sent := D } ∧
        QueueProofs.Holds q (txs ++ (List.range' k.val (c.val - k.val)).map frs) ∧
        DequeProofs.Holds D (IpSpec.keepNewest H.val (ys ++ ps)) ∧
        (∀ p ∈ ps, SentIn bytes p ∧ p.at = s.now ∧ p.ipv6 = ipv6) ∧
        ps.map (sentBytes bytes) = ((List.range' k.val (c.val - k.val)).filter
          (fun j => history && decide (new.val ≤ j))).map
            (fun j => (frameBytes bytes (frs j)).take (IpSpec.quoteRoom ipv6))
  | n, k, s, txs, ys, hn, hk, htx, room, hys => by
    by_cases lt' : k.val < c.val
    · rw [step k s lt']
      obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (U64.add_spec (x := k) (y := 1#u64)
        (by have := c.hBounds; scalar_tac))
      have k1v : k1.val = k.val + 1 := by simpa using hk1v
      have ge : (k >= new) ↔ new.val ≤ k.val := UScalar.le_equiv _ _
      have range : List.range' k.val (c.val - k.val) =
          k.val :: List.range' k1.val (c.val - k1.val) := by
        rw [k1v, show c.val - k.val = (c.val - (k.val + 1)) + 1 by omega, List.range'_succ]
      obtain ⟨snt, hs1, ys1, hys1, p1, hp1, inp1, bp1⟩ :
          ∃ snt : fictionet_core.deque.Deque (engine.Sent B) H,
          (if (history && decide (k >= new)) = true then
            send.Ip.keep_sent inst s (frs k.val) ipv6 else ok s) = ok { s with sent := snt } ∧
          ∃ ys1,
          DequeProofs.Holds snt ys1 ∧
          ∃ p1 : List (engine.Sent B), ys1 = IpSpec.keepNewest H.val (ys ++ p1) ∧
            (∀ p ∈ p1, SentIn bytes p ∧ p.at = s.now ∧ p.ipv6 = ipv6) ∧
            p1.map (sentBytes bytes) = (if (history && decide (new.val ≤ k.val)) = true then
              [(frameBytes bytes (frs k.val)).take (IpSpec.quoteRoom ipv6)] else []) := by
        by_cases kept : (history && decide (new.val ≤ k.val)) = true
        · obtain ⟨snt, p, hk', hd, pin, pat, pv6, pb⟩ := keep_sent_spec bytes inst laws s ys hys
            (frs k.val) (fin _ lt') ipv6
          have kk : (history && decide (k >= new)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at kept ⊢
            exact ⟨kept.1, ge.mpr kept.2⟩
          refine ⟨snt, by simp only [kk, ↓reduceIte, hk'], _, hd,
            [p], by simp [IpSpec.keepNewest], ?_, ?_⟩
          · intro q hq; rw [List.mem_singleton.mp hq]; exact ⟨pin, pat, pv6⟩
          · simp only [kept, ↓reduceIte, List.map_cons, List.map_nil, pb]
        · have kk : ¬ (history && decide (k >= new)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at kept ⊢
            exact fun h g => kept h (ge.mp g)
          refine ⟨s.sent, by simp only [show (history && decide (k >= new)) = false from
              by simpa using kk,
              Bool.false_eq_true, ↓reduceIte], ys, hys, [],
            ?_, by simp, by simp only [kept, Bool.false_eq_true, ↓reduceIte, List.map_nil]⟩
          simp only [List.append_nil, IpSpec.keepNewest]
          rw [Nat.sub_eq_zero_of_le hys.2.1, List.drop_zero]
      have htx1 : QueueProofs.Holds { s with sent := snt }.transmitted txs := htx
      obtain ⟨r0, q0, hpush, cases⟩ := QueueProofs.push_spec { s with sent := snt }.transmitted
        txs htx1 (frs k.val)
      rcases cases with ⟨_, rfl, hq0⟩ | ⟨full, -, -⟩
      swap; · omega
      obtain ⟨q, D, ps, hrec, hq, hD, inps, bps⟩ := frame_loop_spec inst laws ipv6 history new c
        frs fin L step stop (n - 1) k1 { { s with sent := snt } with transmitted := q0 }
        (txs ++ [frs k.val]) ys1 (by omega) (by omega) hq0
        (by simp only [List.length_append, List.length_singleton]; omega) hys1
      refine ⟨q, D, p1 ++ ps, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [hs1, hpush, hk1, bind_ok]
        exact hrec
      · rw [range, List.map_cons]
        simpa using hq
      · rw [hp1, IpSpec.keepNewest_append, List.append_assoc] at hD; exact hD
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact inp1 p hp
        · simpa using inps p hp
      · rw [List.map_append, bp1, bps, range, List.filter_cons]
        by_cases kept : (history && decide (new.val ≤ k.val)) = true <;> simp [kept]
    · have ge : k.val = c.val := by omega
      refine ⟨s.transmitted, s.sent, [], ?_, ?_, ?_, by simp, by simp [ge]⟩
      · rw [stop k s lt']
      · rw [ge, Nat.sub_self]; simpa using htx
      · simp only [List.append_nil, IpSpec.keepNewest]
        rw [Nat.sub_eq_zero_of_le hys.2.1, List.drop_zero]; exact hys
  termination_by n => n
  decreasing_by omega

/-- The frame loop of `commit_fragments6`, from fragment `k`: `frame_loop_spec`
with the frames `fragment_frame6` builds for the fragment head `first`. -/
theorem commit_fragments6_loop1_spec {Draft : Type} {Q S F H : Usize}
    (inst : buffer.Buffer B Draft) {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (next : fictionet_core.net.header.Address) (body : types.Held B) (icmp : Option (Array U8 8#usize))
    (P Fd L Ch C : U64) (history : Bool) (new : U64) (a1 a2 : fictionet_core.net.header.Address)
    (i6 i7 i8 : U8) (b : Bool) (i9 : U16) (i10 : U32) (a3 : Array U8 40#usize) (i11 : Usize)
    (id : U32) (frs : Nat → engine.Frame B)
    (hfr : ∀ (j : U64), j.val < C.val →
      send6.fragment_frame6 inst
        { source := a1, destination := a2, protocol := i6, tos := i7, hop_limit := i8,
          dont_fragment := b, id := i9, draws := i10, options := a3, options_len := i11,
          ext6 := send.Ext6.Fragment id } next icmp body
        { «prefix» := P, field := Fd, length := L, chunk := Ch, count := C } j = ok (frs j.val))
    (fin : ∀ j, j < C.val → FrameIn bytes (frs j)) :
    ∀ (s : engine.Ip B Q S F H) (txs : List (engine.Frame B)) (ys : List (engine.Sent B)),
      QueueProofs.Holds s.transmitted txs → txs.length + C.val ≤ Q.val →
      DequeProofs.Holds s.sent ys →
      ∃ q D ps, send6.Ip.commit_fragments6_loop1 inst s next body icmp P Fd L Ch C history new
          a1 a2 i6 i7 i8 b i9 i10 a3 i11 id 0#u64 = ok { s with transmitted := q, sent := D } ∧
        QueueProofs.Holds q (txs ++ (List.range C.val).map frs) ∧
        DequeProofs.Holds D (IpSpec.keepNewest H.val (ys ++ ps)) ∧
        (∀ p ∈ ps, SentIn bytes p ∧ p.at = s.now ∧ p.ipv6 = true) ∧
        ps.map (sentBytes bytes) = ((List.range C.val).filter
          (fun j => history && decide (new.val ≤ j))).map
            (fun j => (frameBytes bytes (frs j)).take (IpSpec.quoteRoom true)) := by
  intro s txs ys htx room hys
  have := frame_loop_spec bytes inst laws true history new C frs fin
    (fun k t => send6.Ip.commit_fragments6_loop1 inst t next body icmp P Fd L Ch C history new
      a1 a2 i6 i7 i8 b i9 i10 a3 i11 id k)
    (fun k t lt => by
      rw [send6.Ip.commit_fragments6_loop1]
      have lt' : k < C := (UScalar.lt_equiv _ _).mpr lt
      simp only [lt', ↓reduceIte, hfr k lt, bind_ok])
    (fun k t nlt => by
      rw [send6.Ip.commit_fragments6_loop1]
      have nlt' : ¬ k < C := fun h => nlt ((UScalar.lt_equiv _ _).mp h)
      simp only [nlt', ↓reduceIte])
    C.val 0#u64 s txs ys (by simp) (by simp) htx (by simpa using room) hys
  simpa only [UScalar.ofNatCore_val_eq, Nat.sub_zero, ← List.range_eq_range'] using this

end Commit6

end IpRust

#print axioms IpRust.plan6_start_spec
#print axioms IpRust.plan6_end_spec
#print axioms IpRust.plan_for6_icmp_spec
#print axioms IpRust.frag6_octets
#print axioms IpRust.frag_head6_spec
#print axioms IpRust.offset_word_spec
#print axioms IpRust.fragment_frame6_loop_spec
#print axioms IpRust.fragment_frame6_plain_spec
#print axioms IpRust.commit_fragments6_loop0_spec
#print axioms IpRust.frame_loop_spec
#print axioms IpRust.commit_fragments6_loop1_spec
