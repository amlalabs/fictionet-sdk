import DnsEncBackWalk
import Dns.Facts.Profiles

/-! # The encoder's pass over RDATA, read backwards, per format

`walkPath_decode`: when the encoder's pass takes a `WalkPath` over RDATA
`[s, e)` under the rule `DataRule::new` gives for its TYPE and CLASS, the
RFC spec reads the RDATA (`Dns.decodeRData`, sender profile, no table) and
its octets are that RDATA written in full (`Dns.flatRData`). It is the
converse of `DnsEncWalk.walkPath_all`. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncBack

open DnsEncWalk

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)

/-! ## Octets -/

theorem spec_length (bytes : Slice U8) : (spec bytes).length = bytes.length := by
  simp [spec, Slice.length]

theorem octs_wire (bytes : Slice U8) (a n : Nat) :
    wire(octs bytes a n) = Dns.slice (spec bytes) a n := by
  simp [octs, spec, Dns.slice, List.map_take, List.map_drop]

theorem slice_split (M : Dns.Bytes) {p q r : Nat} (h1 : p ≤ q) (h2 : q ≤ r) :
    Dns.slice M p (r - p) = Dns.slice M p (q - p) ++ Dns.slice M q (r - q) :=
  DnsEncFlatRData.slice_append_split M h1 h2

theorem slice_zero (M : Dns.Bytes) (p : Nat) : Dns.slice M p 0 = [] := by
  simp [Dns.slice]

/-- Big-endian octets read back: the octets of a number read from `x` are `x`. -/
theorem beBytes_beNat : ∀ (x : Dns.Bytes), Dns.beBytes x.length (Dns.beNat x) = x := by
  intro x
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    have hb : b.toNat < 256 := UInt8.toNat_lt _
    have hn : Dns.beNat (xs ++ [b]) = Dns.beNat xs * 256 + b.toNat := by
      simp [Dns.beNat, List.foldl_append]
    rw [List.length_append, List.length_singleton, hn, Dns.beBytes]
    have h1 : (Dns.beNat xs * 256 + b.toNat) / 256 = Dns.beNat xs := by omega
    have h2 : (Dns.beNat xs * 256 + b.toNat) % 256 = b.toNat := by omega
    rw [h1, h2, ih]
    simp [Nat.toUInt8, UInt8.ofNat_toNat]

theorem slice_length (M : Dns.Bytes) {p n : Nat} (h : p + n ≤ M.length) :
    (Dns.slice M p n).length = n := DnsEncFlatRData.slice_length M h

theorem bits_beNat (M : Dns.Bytes) (p k : Nat) (h : p + k ≤ M.length) :
    (Dns.bits (8 * k) (Dns.beNat (Dns.slice M p k))).val = Dns.beNat (Dns.slice M p k) := by
  have hl := slice_length M h
  have hlt := DnsEncFlatRData.beNat_lt (Dns.slice M p k)
  rw [hl] at hlt
  have : (256 : Nat) ^ k = 2 ^ (8 * k) := by rw [pow_mul]; rfl
  simp only [Dns.bits]
  exact Nat.mod_eq_of_lt (by omega)

/-- `k` big-endian octets read as a `8k`-bit field and written back. -/
theorem beBytes_bits (M : Dns.Bytes) (p k : Nat) (h : p + k ≤ M.length) :
    Dns.beBytes k (Dns.bits (8 * k) (Dns.beNat (Dns.slice M p k))).val = Dns.slice M p k := by
  rw [bits_beNat M p k h]
  have := beBytes_beNat (Dns.slice M p k)
  rwa [slice_length M h] at this

/-! ## Fixed tails and name fields -/

theorem fixed_tail : ∀ (xs : List U8) (t tl' : dns_message.TailRule) (k : U8),
    t = .Fixed k → TailFold t xs tl' → dns_message.TailRule.finish tl' = ok (.Ok ()) →
    xs.length = k.val
  | [], t, tl', k, ht, hf, hfin => by
    subst ht
    have : tl' = .Fixed k := by
      unfold TailFold at hf; simp only [List.foldlM_nil, pure, ok.injEq] at hf
      cases hf; rfl
    subst this
    simp only [DnsTail.tailRule_finish_eq, DnsTail.whole_eq] at hfin
    by_cases h : k = 0#u8
    · subst h; rfl
    · simp [h] at hfin
  | b :: xs, t, tl', k, ht, hf, hfin => by
    subst ht
    unfold TailFold at hf
    rw [List.foldlM_cons] at hf
    obtain ⟨st, hst, hf⟩ := DnsNameRun.bind_ok_inv hf
    by_cases h : k = 0#u8
    · subst h
      simp [DnsTail.tstep, DnsTail.tailRule_byte_eq] at hst
      subst hst
      rw [DnsTail.fold_err] at hf
      simp at hf
    · obtain ⟨k1, hk1, hk1v⟩ := Library.ok_of_spec (U8.sub_spec (x := k) (y := 1#u8) (by
        have : k.val ≠ 0 := fun h0 => h (UScalar.eq_of_val_eq (by simp [h0]))
        simp; omega))
      simp [DnsTail.tstep, DnsTail.tailRule_byte_eq, h, hk1] at hst
      subst hst
      have := fixed_tail xs _ tl' k1 rfl hf hfin
      simp only [List.length_cons, this]
      have h1 := hk1v.1
      simp at h1
      have : k.val ≠ 0 := fun h0 => h (UScalar.eq_of_val_eq (by simp [h0]))
      omega

theorem namesAt_nil {bytes : Slice U8} {e p q : Nat} (h : NamesAt bytes e p q []) : q = p := by
  cases h; rfl

theorem namesAt_one {bytes : Slice U8} {e p q : Nat} {ns : List Dns.Name} (h : NamesAt bytes e p q ns)
    (hl : ns.length = 1) :
    ∃ n t, ns = [n] ∧ Dns.decodeName (spec bytes) [] e p = .ok (n, q, t) := by
  cases h with
  | nil => simp at hl
  | cons _ p1 _ n t ns' hd h =>
    have : ns' = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst this
    have := namesAt_nil h
    subst this
    exact ⟨n, t, rfl, hd⟩

theorem namesAt_two {bytes : Slice U8} {e p q : Nat} {ns : List Dns.Name} (h : NamesAt bytes e p q ns)
    (hl : ns.length = 2) :
    ∃ n1 n2 p1 t1 t2, ns = [n1, n2] ∧ Dns.decodeName (spec bytes) [] e p = .ok (n1, p1, t1) ∧
      Dns.decodeName (spec bytes) [] e p1 = .ok (n2, q, t2) := by
  cases h with
  | nil => simp at hl
  | cons _ p1 _ n t ns' hd h =>
    obtain ⟨n2, t2, rfl, hd2⟩ := namesAt_one h (by simpa using hl)
    exact ⟨n, n2, p1, t, t2, rfl, hd, hd2⟩

/-- The spec's name list read with `compressed` off, from name fields written
in full: the same names, ending where the fields end. -/
theorem namesAt_rdn {bytes : Slice U8} {e p q : Nat} {ns : List Dns.Name}
    (h : NamesAt bytes e p q ns) :
    ∀ tbl, ∃ tbl', Dns.decodeRDataNames (spec bytes) false e ns.length p tbl = .ok (ns, q, tbl') := by
  induction h with
  | nil p => intro tbl; exact ⟨tbl, rfl⟩
  | cons p p1 q n t ns hd h ih =>
    intro tbl
    obtain ⟨tbl', h'⟩ := ih (t ++ tbl)
    refine ⟨tbl', ?_⟩
    simp only [List.length_cons, Dns.decodeRDataNames, Bool.false_eq_true, ↓reduceIte, hd,
      Bind.bind, Except.bind, h', pure, Except.pure]

/-- Name fields written in full are their names' `Name.flat`, one after another. -/
theorem namesAt_flat {bytes : Slice U8} {e p q : Nat} {ns : List Dns.Name}
    (h : NamesAt bytes e p q ns) (he : e ≤ bytes.length) (hpe : p ≤ e) :
    p ≤ q ∧ q ≤ e ∧ Dns.slice (spec bytes) p (q - p) = ns.flatMap Dns.Name.flat := by
  have he' : e ≤ (spec bytes).length := by rw [spec_length]; exact he
  induction h with
  | nil p => exact ⟨le_refl _, hpe, by simp [slice_zero]⟩
  | cons p p1 q n t ns hd h ih =>
    obtain ⟨hp1, hp1e, hsl, -⟩ := DnsEncFlat.decodeName_nil (spec bytes) e p hd he'
    obtain ⟨hq, hqe, hsl2⟩ := ih hp1e
    refine ⟨by omega, hqe, ?_⟩
    rw [slice_split _ (q := p1) (by omega) hq, hsl, hsl2, List.flatMap_cons]

/-! ## The spec's reading, per layout -/

theorem expectEnd_self (p : Nat) : Dns.expectEnd p p = .ok () := by
  simp [Dns.expectEnd, pure, Except.pure]

/-- One name filling the RDATA (NS, MD, MF, CNAME, MB, MG, MR, PTR). -/
theorem spec_oneName (bytes : Slice U8) (s e : Nat) (F : Dns.RDataFormat) (mk : Dns.Name → Dns.RData)
    (hdec : ∀ M tbl, Dns.decodeRData M false tbl F s e = (do
      let (n, p, tbl') ← Dns.decodeName M tbl e s
      Dns.expectEnd p e
      pure (mk n, tbl')))
    (hflat : ∀ n, Dns.flatRData (mk n) = n.flat)
    {ns : List Dns.Name} (hns : NamesAt bytes e s e ns) (hl : ns.length = 1)
    (he : e ≤ bytes.length) (hse : s ≤ e) :
    ∃ rd t, Dns.decodeRData (spec bytes) false [] F s e = .ok (rd, t) ∧
      Dns.slice (spec bytes) s (e - s) = Dns.flatRData rd := by
  obtain ⟨n, t, rfl, hd⟩ := namesAt_one hns hl
  obtain ⟨-, -, hsl⟩ := namesAt_flat hns he hse
  refine ⟨mk n, t, ?_, ?_⟩
  · rw [hdec]
    simp [hd, Bind.bind, Except.bind, expectEnd_self, pure, Except.pure]
  · rw [hsl, hflat]; simp

/-- Two names, then twenty octets: SOA (RFC 1035 3.3.13). -/
theorem spec_soa (bytes : Slice U8) (s e q : Nat) {ns : List Dns.Name}
    (hns : NamesAt bytes e s q ns) (hl : ns.length = 2) (hq : e - q = 20)
    (he : e ≤ bytes.length) (hse : s ≤ e) :
    ∃ rd t, Dns.decodeRData (spec bytes) false [] .soa s e = .ok (rd, t) ∧
      Dns.slice (spec bytes) s (e - s) = Dns.flatRData rd := by
  obtain ⟨n1, n2, p1, t1, t2, rfl, hd1, hd2⟩ := namesAt_two hns hl
  obtain ⟨hsq, hqe, hsl⟩ := namesAt_flat hns he hse
  have hd2' := Dns.Profiles.decodeName_empty t1 hd2
  have hM : e ≤ (spec bytes).length := by rw [spec_length]; exact he
  refine ⟨.soa n1 n2 (Dns.bits 32 (Dns.be32 (spec bytes) q))
    (Dns.bits 32 (Dns.be32 (spec bytes) (q + 4))) (Dns.bits 32 (Dns.be32 (spec bytes) (q + 8)))
    (Dns.bits 32 (Dns.be32 (spec bytes) (q + 12))) (Dns.bits 32 (Dns.be32 (spec bytes) (q + 16))),
    t2 ++ t1, ?_, ?_⟩
  · unfold Dns.decodeRData
    simp only [hd1, hd2', Bind.bind, Except.bind]
    rw [show q + 20 = e by omega, expectEnd_self]
    rfl
  · simp only [Dns.flatRData, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hsl ⊢
    rw [slice_split _ (q := q) hsq hqe, hsl]
    simp only [List.append_assoc]
    congr 2
    rw [show e - q = 4 + (4 + (4 + (4 + 4))) by omega]
    rw [DnsEncFlatRData.slice_add, DnsEncFlatRData.slice_add, DnsEncFlatRData.slice_add,
      DnsEncFlatRData.slice_add]
    simp only [Dns.be32]
    rw [beBytes_bits _ q 4 (by omega), beBytes_bits _ (q + 4) 4 (by omega),
      beBytes_bits _ (q + 4 + 4) 4 (by omega), beBytes_bits _ (q + 4 + 4 + 4) 4 (by omega),
      beBytes_bits _ (q + 4 + 4 + 4 + 4) 4 (by omega)]

/-- Two names filling the RDATA: MINFO (RFC 1035 3.3.7). -/
theorem spec_minfo (bytes : Slice U8) (s e : Nat) {ns : List Dns.Name}
    (hns : NamesAt bytes e s e ns) (hl : ns.length = 2) (he : e ≤ bytes.length) (hse : s ≤ e) :
    ∃ rd t, Dns.decodeRData (spec bytes) false [] .minfo s e = .ok (rd, t) ∧
      Dns.slice (spec bytes) s (e - s) = Dns.flatRData rd := by
  obtain ⟨n1, n2, p1, t1, t2, rfl, hd1, hd2⟩ := namesAt_two hns hl
  obtain ⟨-, -, hsl⟩ := namesAt_flat hns he hse
  have hd2' := Dns.Profiles.decodeName_empty t1 hd2
  refine ⟨.minfo n1 n2, t2 ++ t1, ?_, ?_⟩
  · unfold Dns.decodeRData
    simp only [hd1, hd2', Bind.bind, Except.bind]
    rw [expectEnd_self]
    rfl
  · rw [hsl]; simp [Dns.flatRData]

/-- A 16-bit preference, then one name filling the RDATA: MX (RFC 1035 3.3.9). -/
theorem spec_mx (bytes : Slice U8) (s e : Nat) {ns : List Dns.Name}
    (hns : NamesAt bytes e (s + 2) e ns) (hl : ns.length = 1) (he : e ≤ bytes.length)
    (hse : s + 2 ≤ e) :
    ∃ rd t, Dns.decodeRData (spec bytes) false [] .mx s e = .ok (rd, t) ∧
      Dns.slice (spec bytes) s (e - s) = Dns.flatRData rd := by
  obtain ⟨n, t, rfl, hd⟩ := namesAt_one hns hl
  obtain ⟨-, -, hsl⟩ := namesAt_flat hns he hse
  have hM : e ≤ (spec bytes).length := by rw [spec_length]; exact he
  refine ⟨.mx (Dns.bits 16 (Dns.be16 (spec bytes) s)) n, t, ?_, ?_⟩
  · unfold Dns.decodeRData
    have hn : ¬ (s + 2 > e) := by omega
    simp only [hn, ↓reduceIte, hd, Bind.bind, Except.bind]
    rw [expectEnd_self]
    rfl
  · rw [slice_split _ (q := s + 2) (by omega) hse, hsl]
    simp only [Dns.flatRData, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show s + 2 - s = 2 by omega]
    congr 1
    simp only [Dns.be16]
    exact (beBytes_bits _ s 2 (by omega)).symm

/-- Extension RDATA written in full is its `fields`: the fixed octets, the
name fields, the octets after them. -/
theorem ext_flat (bytes : Slice U8) (s e sk q : Nat) {ns : List Dns.Name}
    (hse : s + sk ≤ e) (hns : NamesAt bytes e (s + sk) q ns) (he : e ≤ bytes.length) :
    q ≤ e ∧ Dns.slice (spec bytes) s (e - s) =
      Dns.flatRData (.fields (Dns.slice (spec bytes) s sk) ns (Dns.slice (spec bytes) q (e - q))) := by
  obtain ⟨hsq, hqe, hsl⟩ := namesAt_flat hns he hse
  refine ⟨hqe, ?_⟩
  rw [slice_split _ (q := s + sk) (by omega) (by omega), slice_split _ (q := q) hsq hqe, hsl]
  simp [Dns.flatRData]

/-- The extension formats whose name fields fill the RDATA (RP, AFSDB, RT, PX,
SRV, KX, DNAME). -/
theorem spec_ext_end (bytes : Slice U8) (fmt : Dns.RDataFormat) (s e sk : Nat) {ns : List Dns.Name}
    (hF : fmt = .rp ∨ fmt = .afsdb ∨ fmt = .rt ∨ fmt = .px ∨ fmt = .srv ∨ fmt = .kx ∨
      fmt = .dname ∨ fmt = .naptr ∨ fmt = .a6)
    (hlay : Dns.extensionLayout (spec bytes) fmt s e = .ok (sk, ns.length))
    (hse : s + sk ≤ e) (hns : NamesAt bytes e (s + sk) e ns) (he : e ≤ bytes.length) :
    ∃ rd t, Dns.decodeRData (spec bytes) false [] fmt s e = .ok (rd, t) ∧
      Dns.slice (spec bytes) s (e - s) = Dns.flatRData rd := by
  obtain ⟨-, hfl⟩ := ext_flat bytes s e sk e hse hns he
  obtain ⟨tbl', hrdn⟩ := namesAt_rdn hns []
  have hn : ¬ (s + sk > e) := by omega
  refine ⟨_, tbl', ?_, hfl⟩
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · unfold Dns.decodeRData Dns.decodeExtension
    simp only [hlay, Bind.bind, Except.bind, hn, ↓reduceIte, Bool.false_and, hrdn,
      expectEnd_self, pure, Except.pure]

/-- The extension formats whose tail is any octets (SIG, RRSIG, KEY, DS). -/
theorem spec_ext_rest (bytes : Slice U8) (fmt : Dns.RDataFormat) (s e sk q : Nat)
    {ns : List Dns.Name}
    (hF : fmt = .sig ∨ fmt = .rrsig ∨ fmt = .key ∨ fmt = .ds)
    (hlay : Dns.extensionLayout (spec bytes) fmt s e = .ok (sk, ns.length))
    (hse : s + sk ≤ e) (hns : NamesAt bytes e (s + sk) q ns) (he : e ≤ bytes.length) :
    ∃ rd t, Dns.decodeRData (spec bytes) false [] fmt s e = .ok (rd, t) ∧
      Dns.slice (spec bytes) s (e - s) = Dns.flatRData rd := by
  obtain ⟨-, hfl⟩ := ext_flat bytes s e sk q hse hns he
  obtain ⟨tbl', hrdn⟩ := namesAt_rdn hns []
  have hn : ¬ (s + sk > e) := by omega
  refine ⟨_, tbl', ?_, hfl⟩
  rcases hF with rfl | rfl | rfl | rfl <;>
  · unfold Dns.decodeRData Dns.decodeExtension
    simp only [hlay, Bind.bind, Except.bind, hn, ↓reduceIte, Bool.false_and, hrdn, pure,
      Except.pure]

/-- NXT (RFC 2535 5.2): the name, then a type bit map the spec's check accepts. -/
theorem spec_ext_nxt (bytes : Slice U8) (s e q : Nat) {ns : List Dns.Name}
    (hlay : Dns.extensionLayout (spec bytes) .nxt s e = .ok (0, ns.length))
    (hse : s ≤ e) (hns : NamesAt bytes e s q ns) (he : e ≤ bytes.length)
    (hne : q ≠ e)
    (hbits : Dns.octet (spec bytes) q < 128 → 4 ≤ e - q ∧ e - q ≤ 16 ∧
      Dns.octet (spec bytes) (e - 1) ≠ 0 ∧ Dns.octet (spec bytes) (q + 3) / 2 % 2 = 1) :
    ∃ rd t, Dns.decodeRData (spec bytes) false [] .nxt s e = .ok (rd, t) ∧
      Dns.slice (spec bytes) s (e - s) = Dns.flatRData rd := by
  obtain ⟨-, hfl⟩ := ext_flat bytes s e 0 q (by omega) (by simpa using hns) he
  obtain ⟨tbl', hrdn⟩ := namesAt_rdn hns []
  have hn : ¬ (s > e) := by omega
  refine ⟨_, tbl', ?_, hfl⟩
  unfold Dns.decodeRData Dns.decodeExtension
  simp only [hlay, Bind.bind, Except.bind, Nat.add_zero, hn, ↓reduceIte, Bool.false_and]
  rw [hrdn]
  simp only [hne, ↓reduceIte]
  by_cases hb : Dns.octet (spec bytes) q < 128
  · obtain ⟨h1, h2, h3, h4⟩ := hbits hb
    have hc : ¬ (e - q < 4 ∨ e - q > 16 ∨ Dns.octet (spec bytes) (e - 1) = 0 ∨
        Dns.octet (spec bytes) (q + 3) / 2 % 2 ≠ 1) := by omega
    simp only [hb, hc, ↓reduceIte, pure, Except.pure]
  · simp only [hb, ↓reduceIte, pure, Except.pure]

/-- NSEC (RFC 4034 4.1): the name, then type bit maps the spec's check accepts. -/
theorem spec_ext_nsec (bytes : Slice U8) (s e q : Nat) {ns : List Dns.Name}
    (hlay : Dns.extensionLayout (spec bytes) .nsec s e = .ok (0, ns.length))
    (hse : s ≤ e) (hns : NamesAt bytes e s q ns) (he : e ≤ bytes.length)
    (hne : q ≠ e) (hbm : Dns.typeBitmaps (spec bytes) e q = true) :
    ∃ rd t, Dns.decodeRData (spec bytes) false [] .nsec s e = .ok (rd, t) ∧
      Dns.slice (spec bytes) s (e - s) = Dns.flatRData rd := by
  obtain ⟨-, hfl⟩ := ext_flat bytes s e 0 q (by omega) (by simpa using hns) he
  obtain ⟨tbl', hrdn⟩ := namesAt_rdn hns []
  have hn : ¬ (s > e) := by omega
  refine ⟨_, tbl', ?_, hfl⟩
  unfold Dns.decodeRData Dns.decodeExtension
  simp only [hlay, Bind.bind, Except.bind, Nat.add_zero, hn, ↓reduceIte, Bool.false_and]
  rw [hrdn]
  simp [hne, hbm, pure, Except.pure]

/-- SVCB and HTTPS (RFC 9460 2.2): priority, the target, then SvcParams the
spec's check accepts. -/
theorem spec_ext_svcb (bytes : Slice U8) (s e q : Nat) {ns : List Dns.Name}
    (hlay : Dns.extensionLayout (spec bytes) .svcb s e = .ok (2, ns.length))
    (hse : s + 2 ≤ e) (hns : NamesAt bytes e (s + 2) q ns) (he : e ≤ bytes.length)
    (hsv : Dns.svcParams (spec bytes) e q = true) :
    ∃ rd t, Dns.decodeRData (spec bytes) false [] .svcb s e = .ok (rd, t) ∧
      Dns.slice (spec bytes) s (e - s) = Dns.flatRData rd := by
  obtain ⟨-, hfl⟩ := ext_flat bytes s e 2 q hse hns he
  obtain ⟨tbl', hrdn⟩ := namesAt_rdn hns []
  have hn : ¬ (s + 2 > e) := by omega
  refine ⟨_, tbl', ?_, hfl⟩
  unfold Dns.decodeRData Dns.decodeExtension
  simp only [hlay, Bind.bind, Except.bind, hn, ↓reduceIte, Bool.false_and]
  rw [hrdn]
  simp [hsv, pure, Except.pure]

/-- TSIG (RFC 8945 4.2): the algorithm name, then fields whose lengths fill
the RDATA. -/
theorem spec_ext_tsig (bytes : Slice U8) (s e q : Nat) {ns : List Dns.Name}
    (hlay : Dns.extensionLayout (spec bytes) .tsig s e = .ok (0, ns.length))
    (hse : s ≤ e) (hns : NamesAt bytes e s q ns) (he : e ≤ bytes.length)
    (h1 : q + 10 ≤ e) (h2 : q + 10 + Dns.be16 (spec bytes) (q + 8) + 6 ≤ e)
    (h3 : q + 10 + Dns.be16 (spec bytes) (q + 8) + 6 +
      Dns.be16 (spec bytes) (q + 10 + Dns.be16 (spec bytes) (q + 8) + 4) = e) :
    ∃ rd t, Dns.decodeRData (spec bytes) false [] .tsig s e = .ok (rd, t) ∧
      Dns.slice (spec bytes) s (e - s) = Dns.flatRData rd := by
  obtain ⟨-, hfl⟩ := ext_flat bytes s e 0 q (by omega) (by simpa using hns) he
  obtain ⟨tbl', hrdn⟩ := namesAt_rdn hns []
  have hn : ¬ (s > e) := by omega
  refine ⟨_, tbl', ?_, hfl⟩
  unfold Dns.decodeRData Dns.decodeExtension
  simp only [hlay, Bind.bind, Except.bind, Nat.add_zero, hn, ↓reduceIte, Bool.false_and]
  rw [hrdn]
  have hc1 : ¬ (q + 10 > e) := by omega
  have hc2 : ¬ (q + 10 + Dns.be16 (spec bytes) (q + 8) + 6 > e) := by omega
  simp only [hc1, hc2, ↓reduceIte, h3, expectEnd_self, pure, Except.pure]

/-! ## Tails: what the tail's fold says of the octets -/

theorem slice_slice (M : Dns.Bytes) (q n i k : Nat) (h : i + k ≤ n) :
    Dns.slice (Dns.slice M q n) i k = Dns.slice M (q + i) k := by
  simp only [Dns.slice, List.drop_take, List.drop_drop, List.take_take]
  rw [Nat.min_eq_left (by omega)]

theorem octet_slice (M : Dns.Bytes) (q n i : Nat) (h : i < n) :
    Dns.octet (Dns.slice M q n) i = Dns.octet M (q + i) := by
  simp only [Dns.octet, Dns.slice, List.getD_eq_getElem?_getD, List.getElem?_take, h, ↓reduceIte,
    List.getElem?_drop]

theorem be16_slice (M : Dns.Bytes) (q n i : Nat) (h : i + 2 ≤ n) :
    Dns.be16 (Dns.slice M q n) i = Dns.be16 M (q + i) := by
  simp only [Dns.be16, slice_slice M q n i 2 h]

theorem accepts_of_fold {t tl' : dns_message.TailRule} {xs : List U8}
    {fin : core.result.Result dns_message.TailRule dns_message.Error}
    (hf : TailFold t xs tl') (hfin : dns_message.TailRule.finish tl' = ok (.Ok ()))
    (h : List.foldlM DnsTail.tstep (.Ok t) xs = ok fin) : DnsTail.Accepts fin := by
  unfold TailFold at hf
  rw [hf] at h
  have : fin = .Ok tl' := by simpa using h.symm
  exact ⟨tl', this, hfin⟩

/-- A TSIG tail the fold accepts: its lengths fill it (RFC 8945 4.2). -/
theorem tail_tsig (bytes : Slice U8) (q e : Nat) (tl' : dns_message.TailRule)
    (hf : TailFold (.Tsig ⟨.Head, 0#u8, 0#u16⟩) (octs bytes q (e - q)) tl')
    (hfin : dns_message.TailRule.finish tl' = ok (.Ok ())) (hq : q ≤ e) (he : e ≤ bytes.length) :
    q + 10 ≤ e ∧ q + 10 + Dns.be16 (spec bytes) (q + 8) + 6 ≤ e ∧
      q + 10 + Dns.be16 (spec bytes) (q + 8) + 6 +
        Dns.be16 (spec bytes) (q + 10 + Dns.be16 (spec bytes) (q + 8) + 4) = e := by
  obtain ⟨fin, hfold, hacc⟩ := DnsRData.tsig_fold_spec (octs bytes q (e - q))
  have hA := hacc.mp (accepts_of_fold hf hfin hfold)
  have hl : (octs bytes q (e - q)).length = e - q := octs_len_le bytes q (e - q) (by
    have : e ≤ bytes.val.length := he; omega)
  rw [octs_wire, hl] at hA
  obtain ⟨h1, h2, h3⟩ := hA
  rw [be16_slice _ q (e - q) 8 (by omega)] at h2 h3
  rw [be16_slice _ q (e - q) _ (by omega)] at h3
  refine ⟨by omega, by omega, ?_⟩
  rw [show q + (10 + Dns.be16 (spec bytes) (q + 8) + 4) =
    q + 10 + Dns.be16 (spec bytes) (q + 8) + 4 by omega] at h3
  omega

/-- An NXT tail the fold accepts (RFC 2535 5.2). -/
theorem tail_nxt (bytes : Slice U8) (q e : Nat) (tl' : dns_message.TailRule)
    (hf : TailFold (.Nxt ⟨0#u16, 0#u8, 0#u8, 0#u8⟩) (octs bytes q (e - q)) tl')
    (hfin : dns_message.TailRule.finish tl' = ok (.Ok ())) (hq : q ≤ e) (he : e ≤ bytes.length) :
    q ≠ e ∧ (Dns.octet (spec bytes) q < 128 → 4 ≤ e - q ∧ e - q ≤ 16 ∧
      Dns.octet (spec bytes) (e - 1) ≠ 0 ∧ Dns.octet (spec bytes) (q + 3) / 2 % 2 = 1) := by
  obtain ⟨fin, hfold, hacc⟩ := DnsRData.nxt_fold_spec (octs bytes q (e - q))
  have hA := hacc.mp (accepts_of_fold hf hfin hfold)
  have hl : (octs bytes q (e - q)).length = e - q := octs_len_le bytes q (e - q) (by
    have : e ≤ bytes.val.length := he; omega)
  obtain ⟨hne, hb⟩ := hA
  have hne' : q ≠ e := by
    intro h; subst h; simp [octs] at hne
  rw [octs_wire, hl] at hb
  refine ⟨hne', fun h0 => ?_⟩
  rw [octet_slice _ q (e - q) 0 (by omega), Nat.add_zero] at hb
  obtain ⟨h1, h2, h3, h4⟩ := hb h0
  rw [octet_slice _ q (e - q) _ (by omega), show q + (e - q - 1) = e - 1 by omega] at h3
  rw [octet_slice _ q (e - q) 3 (by omega)] at h4
  exact ⟨h1, h2, h3, h4⟩

/-- NSEC type bit maps the fold accepts (RFC 4034 4.1.2). -/
theorem tail_nsec (bytes : Slice U8) (q e : Nat) (tl' : dns_message.TailRule) (t0 : dns_message.TailRule)
    (ht0 : dns_message.TailRule.new .Bitmaps = ok t0)
    (hf : TailFold t0 (octs bytes q (e - q)) tl')
    (hfin : dns_message.TailRule.finish tl' = ok (.Ok ())) (hq : q ≤ e) (he : e ≤ bytes.length) :
    q ≠ e ∧ Dns.typeBitmaps (spec bytes) e q = true := by
  have hl : (octs bytes q (e - q)).length = e - q := octs_len_le bytes q (e - q) (by
    have : e ≤ bytes.val.length := he; omega)
  have hm : (spec bytes).drop q = wire(octs bytes q (e - q)) ++ (spec bytes).drop e := by
    rw [octs_wire]
    simp only [Dns.slice]
    conv_lhs => rw [← List.take_append_drop (e - q) (List.drop q (spec bytes))]
    rw [List.drop_drop, Nat.add_sub_cancel' hq]
  obtain ⟨t1, ht1, fin, hfold, hacc⟩ := DnsTail.bitmaps_rfc (octs bytes q (e - q)) (spec bytes) q _ hm
  rw [ht0, ok.injEq] at ht1
  subst ht1
  rw [← DnsTail.tstep_eq] at hfold
  have hA := hacc.mp (accepts_of_fold hf hfin hfold)
  rw [hl, Nat.add_sub_cancel' hq] at hA
  exact hA

/-- SvcParams the fold accepts (RFC 9460 2.2). -/
theorem tail_svcb (bytes : Slice U8) (q e : Nat) (tl' : dns_message.TailRule) (t0 : dns_message.TailRule)
    (ht0 : dns_message.TailRule.new .SvcParams = ok t0)
    (hf : TailFold t0 (octs bytes q (e - q)) tl')
    (hfin : dns_message.TailRule.finish tl' = ok (.Ok ())) (hq : q ≤ e) (he : e ≤ bytes.length) :
    Dns.svcParams (spec bytes) e q = true := by
  have hl : (octs bytes q (e - q)).length = e - q := octs_len_le bytes q (e - q) (by
    have : e ≤ bytes.val.length := he; omega)
  have hm : (spec bytes).drop q = wire(octs bytes q (e - q)) ++ (spec bytes).drop e := by
    rw [octs_wire]
    simp only [Dns.slice]
    conv_lhs => rw [← List.take_append_drop (e - q) (List.drop q (spec bytes))]
    rw [List.drop_drop, Nat.add_sub_cancel' hq]
  obtain ⟨t1, ht1, fin, hfold, hacc⟩ := DnsTail.svc_params_rfc (octs bytes q (e - q)) (spec bytes) q _ hm
  rw [ht0, ok.injEq] at ht1
  subst ht1
  rw [← DnsTail.tstep_eq] at hfold
  have hA := hacc.mp (accepts_of_fold hf hfin hfold)
  rw [hl, Nat.add_sub_cancel' hq] at hA
  exact hA

/-- CAA (RFC 8659 4.1): flags, a tag of ASCII letters and digits, the value. -/
theorem spec_caa (bytes : Slice U8) (s e : Nat) (tl' : dns_message.TailRule)
    (hf : TailFold (.Caa ⟨0#u8, 0#u8⟩) (octs bytes s (e - s)) tl')
    (hfin : dns_message.TailRule.finish tl' = ok (.Ok ())) (hse : s ≤ e) (he : e ≤ bytes.length) :
    ∃ rd t, Dns.decodeRData (spec bytes) false [] .caa s e = .ok (rd, t) ∧
      Dns.slice (spec bytes) s (e - s) = Dns.flatRData rd := by
  obtain ⟨fin, hfold, hacc⟩ := DnsRData.caa_fold_spec (octs bytes s (e - s))
  have hA := hacc.mp (accepts_of_fold hf hfin hfold)
  have hl : (octs bytes s (e - s)).length = e - s := octs_len_le bytes s (e - s) (by
    have : e ≤ bytes.val.length := he; omega)
  rw [octs_wire, hl] at hA
  obtain ⟨h1, h2, h3, h4⟩ := hA
  rw [octet_slice _ s (e - s) 1 (by omega)] at h2 h3 h4
  rw [slice_slice _ s (e - s) 2 _ (by omega)] at h4
  set k := Dns.octet (spec bytes) (s + 1) with hk
  refine ⟨.fields (Dns.slice (spec bytes) s (2 + k)) [] (Dns.slice (spec bytes) (s + (2 + k))
    (e - (s + (2 + k)))), [], ?_, ?_⟩
  · unfold Dns.decodeRData Dns.decodeExtension Dns.extensionLayout
    have hc1 : ¬ (s + 2 > e ∨ k = 0) := by omega
    have hc2 : ¬ (s + (2 + k) > e) := by omega
    simp only [Bind.bind, Except.bind, ← hk, hc1, ↓reduceIte, pure, Except.pure, hc2,
      Dns.decodeRDataNames, show 2 + k - 2 = k by omega, h4, Bool.not_true, Bool.false_eq_true]
  · simp only [Dns.flatRData, List.flatMap_nil, List.append_nil]
    rw [slice_split _ (q := s + (2 + k)) (by omega) (by omega), show s + (2 + k) - s = 2 + k by omega]

/-! ## Rules with no name field: the path is one clean run -/

theorem mk_val (n : Nat) (h : n ≤ Usize.max) : (⟨BitVec.ofNat _ n⟩ : Usize).val = n :=
  DnsRData.mkUsize_val n h

/-- A path under a rule that is never at a name field is a clean run over
the whole RDATA that the rule accepts at the end. -/
theorem walk_nonames (bytes : Slice U8) (s e : Nat) (r0 : dns_message.DataRule)
    (hno : ∀ a xs r, Clean r0 a xs r → dns_message.DataRule.at_name r = ok false)
    (hw : WalkPath bytes s e r0) :
    ∃ r1, Clean r0 ⟨BitVec.ofNat _ s⟩ (octs bytes s (e - s)) r1 ∧
      dns_message.DataRule.finish r1 = ok (.Ok ()) := by
  obtain ⟨p, q, k, r1, r2, r3, hk, hsp, hqe, hc1, hpe, hnp, hk2, hc2, hfin⟩ := hw
  have hn1 := hno _ _ _ hc1
  have hpe' : p = e := by
    rcases hpe with h | h
    · exact h
    · rw [hn1] at h; simp at h
  subst hpe'
  cases hnp with
  | nil =>
    simp only [Nat.sub_self, octs_nil] at hc2
    have := DnsEncWalk.clean_nil_eq hc2
    subst this
    exact ⟨_, hc1, hfin⟩
  | cons _ _ _ _ _ _ _ _ _ hat =>
    rw [hn1] at hat; simp at hat

theorem pb_chars (l : U8) (c : Usize) (pr : Bool) (b : U8) (a : Usize) res r1
    (h : dns_message.DataRule.plain_byte (.Characters l c pr) b a = ok (res, r1)) :
    ∃ l' c', r1 = .Characters l' c' pr := by
  rw [DnsChars.dataRule_plain_byte_eq] at h
  dsimp only at h
  by_cases hl : l != 0#u8
  · simp only [hl, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h; exact ⟨_, _, h.2.symm⟩
  · simp only [hl] at h
    obtain ⟨rr, -, h⟩ := DnsNameRun.bind_ok_inv h
    obtain ⟨cf, -, h⟩ := DnsNameRun.bind_ok_inv h
    cases cf with
    | Continue val =>
      dsimp only at h
      split at h <;> (simp only [ok.injEq, Prod.mk.injEq] at h; exact ⟨_, _, h.2.symm⟩)
    | Break residual =>
      obtain ⟨r2, -, h⟩ := DnsNameRun.bind_ok_inv h
      simp only [ok.injEq, Prod.mk.injEq] at h; exact ⟨_, _, h.2.symm⟩

theorem clean_chars : ∀ (xs : List U8) (l : U8) (c : Usize) (pr : Bool) (a : Usize)
    (r : dns_message.DataRule), Clean (.Characters l c pr) a xs r →
    ∃ l' c', r = .Characters l' c' pr
  | [], l, c, pr, a, r, h => ⟨l, c, DnsEncWalk.clean_nil_eq h⟩
  | b :: xs, l, c, pr, a, r, h => by
    obtain ⟨-, -, r1, a1, hp, -, h1⟩ := DnsEncWalk.clean_head h
    obtain ⟨l1, c1, rfl⟩ := pb_chars l c pr b a _ r1 hp
    exact clean_chars xs l1 c1 pr a1 r h1

/-- A clean run is the reader's octet-by-octet fold (`DataRule::byte`). -/
theorem clean_step_fold (L : Std.Array U8 16384#usize) (B : Std.Array (U16 × U8) 128#usize) :
    ∀ (xs : List U8) (r : dns_message.DataRule) (a : Usize) (r' : dns_message.DataRule),
    Clean r a xs r' → a.val + xs.length ≤ Usize.max →
    ∃ a' : Usize, a'.val = a.val + xs.length ∧ List.foldlM DnsChars.step (r, L, B, a) xs = ok (r', L, B, a')
  | [], r, a, r', h, _ => ⟨a, by simp, by rw [DnsEncWalk.clean_nil_eq h]; rfl⟩
  | b :: xs, r, a, r', h, hm => by
    obtain ⟨hn, hnf, r1, a1, hp, ha1, h1⟩ := DnsEncWalk.clean_head h
    have hb := DnsRData.data_byte_of_plain r r1 b a L B hnf hn _ hp
    obtain ⟨o', ho', hst⟩ := DnsChars.step_eq r b a L B r1 hb (by simp at hm; omega)
    have ho1 : o' = a1 := UScalar.eq_of_val_eq (by omega)
    subst ho1
    obtain ⟨a', ha', hf⟩ := clean_step_fold L B xs r1 o' r' h1 (by simp at hm; omega)
    refine ⟨a', by simp; omega, ?_⟩
    rw [List.foldlM_cons, hst]
    simpa using hf

/-- Character-strings filling `[p, lim)` are written in full: their octets
are each string's length octet and the string. -/
theorem decodeCharStrings_flat (M : Dns.Bytes) (n : Nat) :
    ∀ (lim p : Nat) {xs : List Dns.Bytes}, lim - p ≤ n → p ≤ lim → lim ≤ M.length →
    Dns.decodeCharStrings M lim p = .ok xs →
    Dns.slice M p (lim - p) = xs.flatMap (fun x => x.length.toUInt8 :: x) := by
  induction n with
  | zero =>
    intro lim p xs hn hp hlim h
    rw [show lim - p = 0 by omega, slice_zero]
    rw [Dns.decodeCharStrings] at h
    split at h
    · omega
    · simp only [Except.ok.injEq] at h; subst h; rfl
  | succ n ih =>
    intro lim p xs hn hp hlim h
    rw [Dns.decodeCharStrings] at h
    split at h
    · rename_i hlt
      split at h
      · rename_i hc
        cases hrec : Dns.decodeCharStrings M lim (p + 1 + Dns.octet M p) with
        | error err => simp [hrec] at h
        | ok rest =>
          simp only [hrec, Except.ok.injEq] at h
          subst h
          have h1 := ih lim (p + 1 + Dns.octet M p) (by omega) hc hlim hrec
          have hl : (Dns.slice M (p + 1) (Dns.octet M p)).length = Dns.octet M p :=
            slice_length M (by omega)
          rw [slice_split M (q := p + 1 + Dns.octet M p) (by omega) hc, h1,
            show p + 1 + Dns.octet M p - p = 1 + Dns.octet M p by omega,
            DnsEncFlatRData.slice_add, DnsEncFlatRData.slice_one M (by omega), List.flatMap_cons, hl,
            ← DnsEncFlatRData.octet_toUInt8]
          rfl
      · cases h
    · simp only [Except.ok.injEq] at h; subst h
      rw [show lim - p = 0 by omega, slice_zero]; rfl

/-- TXT and HINFO (RFC 1035 3.3.14, 3.3.2) under the `Characters` rule. -/
theorem spec_chars (kind cls : U16) (bytes : Slice U8) (s e : Nat) (r0 : dns_message.DataRule)
    (hk : kind = 16#u16 ∨ kind = 13#u16)
    (hnew : dns_message.DataRule.new kind cls ⟨BitVec.ofNat _ (e - s)⟩ ⟨BitVec.ofNat _ s⟩ =
      ok (.Ok r0))
    (hw : WalkPath bytes s e r0) (hse : s ≤ e) (he : e ≤ bytes.length)
    (hmax : bytes.length + 32 ≤ Usize.max) :
    ∃ rd t, Dns.decodeRData (spec bytes) false [] (Dns.rdataFormat kind.val cls.val) s e = .ok (rd, t) ∧
      Dns.slice (spec bytes) s (e - s) = Dns.flatRData rd := by
  rw [DnsChars.new_chars kind cls _ _ hk, ok.injEq, core.result.Result.Ok.injEq] at hnew
  subst hnew
  obtain ⟨r1, hc, hfin⟩ := walk_nonames bytes s e _ (fun a xs r h => by
    obtain ⟨l', c', rfl⟩ := clean_chars xs _ _ _ a r h; rw [DnsChars.dataRule_at_name_eq]) hw
  have hle : e ≤ bytes.val.length := he
  have hl : (octs bytes s (e - s)).length = e - s := octs_len_le bytes s (e - s) (by omega)
  have hsv : (⟨BitVec.ofNat _ s⟩ : Usize).val = s := mk_val s (by scalar_tac)
  have hM : e ≤ (spec bytes).length := by rw [spec_length]; exact he
  have hm : (spec bytes).drop s = wire(octs bytes s (e - s)) ++ (spec bytes).drop e := by
    rw [octs_wire]
    simp only [Dns.slice]
    conv_lhs => rw [← List.take_append_drop (e - s) (List.drop s (spec bytes))]
    rw [List.drop_drop, Nat.add_sub_cancel' hse]
  obtain ⟨a', -, hfold⟩ := clean_step_fold (Std.Array.repeat 16384#usize 0#u8)
    (Std.Array.repeat 128#usize (0#u16, 0#u8)) _ _ _ r1 hc (by rw [hsv, hl]; scalar_tac)
  rcases hk with rfl | rfl
  · obtain ⟨rule, hrule, st, hst, hiff⟩ := DnsChars.txt_rfc (octs bytes s (e - s)) (spec bytes) s
      ((spec bytes).drop e) hm cls ⟨BitVec.ofNat _ (e - s)⟩ ⟨BitVec.ofNat _ s⟩
      (Std.Array.repeat 16384#usize 0#u8) (Std.Array.repeat 128#usize (0#u16, 0#u8)) false []
      (by rw [hl]; scalar_tac) (by rw [hsv, hl]; scalar_tac)
    rw [DnsChars.new_chars 16#u16 cls _ _ (Or.inl rfl), ok.injEq, core.result.Result.Ok.injEq] at hrule
    subst hrule
    rw [← DnsChars.step_eq_fun, hfold, ok.injEq] at hst
    subst hst
    obtain ⟨⟨rd, t⟩, hv⟩ := hiff.mp hfin
    rw [hl, Nat.add_sub_cancel' hse] at hv
    refine ⟨rd, t, hv, ?_⟩
    have hf16 : Dns.rdataFormat 16 cls.val = .txt := DnsChars.fmt_txt _
    rw [hf16] at hv
    have hv' := hv
    simp only [Dns.decodeRData] at hv'
    split at hv'
    · simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hv'
    · cases hd : Dns.decodeCharStrings (spec bytes) e s with
      | error err => simp [hd, Bind.bind, Except.bind] at hv'
      | ok strs =>
        simp only [hd, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq] at hv'
        rw [← hv'.1, decodeCharStrings_flat _ (e - s) e s (le_refl _) hse hM hd]
        rfl
  · obtain ⟨rule, hrule, st, hst, hiff⟩ := DnsChars.hinfo_rfc (octs bytes s (e - s)) (spec bytes) s
      ((spec bytes).drop e) hm cls ⟨BitVec.ofNat _ (e - s)⟩ ⟨BitVec.ofNat _ s⟩
      (Std.Array.repeat 16384#usize 0#u8) (Std.Array.repeat 128#usize (0#u16, 0#u8)) false []
      (by rw [hl]; scalar_tac) (by rw [hsv, hl]; scalar_tac)
    rw [DnsChars.new_chars 13#u16 cls _ _ (Or.inr rfl), ok.injEq, core.result.Result.Ok.injEq] at hrule
    subst hrule
    rw [← DnsChars.step_eq_fun, hfold, ok.injEq] at hst
    subst hst
    obtain ⟨⟨rd, t⟩, hv⟩ := hiff.mp hfin
    rw [hl, Nat.add_sub_cancel' hse] at hv
    refine ⟨rd, t, hv, ?_⟩
    have hf13 : Dns.rdataFormat 13 cls.val = .hinfo := DnsChars.fmt_hinfo _
    rw [hf13] at hv
    have hv' := hv
    simp only [Dns.decodeRData] at hv'
    cases h1 : Dns.decodeCharString (spec bytes) e s with
    | error err => simp [h1, Bind.bind, Except.bind] at hv'
    | ok r1 =>
      obtain ⟨a, p⟩ := r1
      cases h2 : Dns.decodeCharString (spec bytes) e p with
      | error err => simp [h1, h2, Bind.bind, Except.bind] at hv'
      | ok r2 =>
        obtain ⟨b, p'⟩ := r2
        simp only [h1, h2, Bind.bind, Except.bind] at hv'
        split at hv'
        · cases hv'
        · rename_i u hx
          have hp' := DnsEncWalk.expectEnd_ok hx
          subst hp'
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hv'
          rw [← hv'.1]
          obtain ⟨-, hsp, hpe, hs1⟩ := DnsEncFlatRData.decodeCharString_spec hM h1
          obtain ⟨-, -, -, hs2⟩ := DnsEncFlatRData.decodeCharString_spec hM h2
          rw [slice_split _ (q := p) (by omega) (by omega), hs1, hs2]
          rfl

/-! ## The rule `DataRule::new` gives a TYPE with a layout -/

theorem tail_new_ok (tl : dns_message.Tail) : ∃ tr, dns_message.TailRule.new tl = ok tr := by
  cases tl <;> exact ⟨_, DnsTail.tailRule_new_eq _⟩

/-- The rule for a TYPE and CLASS with a layout (`rdata_layout`). -/
theorem names_rule (kind cls : U16) (len off : Usize) (sk lf : U8) (tl : dns_message.Tail)
    (c : dns_message.Compressed) (r0 : dns_message.DataRule)
    (hK : kind ∉ [41#u16, 13#u16, 16#u16, 1#u16, 28#u16, 11#u16, 38#u16, 35#u16])
    (hlay : dns_message.rdata_layout kind cls = ok (some ⟨sk, lf, tl, c⟩))
    (hnew : dns_message.DataRule.new kind cls len off = ok (.Ok r0)) :
    ∃ tr sc, dns_message.TailRule.new tl = ok tr ∧ r0 = .Names sk lf tr sc := by
  have h41 : kind ≠ 41#u16 := fun h => hK (by simp [h])
  have h13 : kind ≠ 13#u16 := fun h => hK (by simp [h])
  have h16 : kind ≠ 16#u16 := fun h => hK (by simp [h])
  have h1 : kind ≠ 1#u16 := fun h => hK (by simp [h])
  have h28 : kind ≠ 28#u16 := fun h => hK (by simp [h])
  have h11 : kind ≠ 11#u16 := fun h => hK (by simp [h])
  have h38 : kind ≠ 38#u16 := fun h => hK (by simp [h])
  have h35 : kind ≠ 35#u16 := fun h => hK (by simp [h])
  have hc1 : ¬ (cls = 1#u16 ∧ ((kind = 1#u16 ∧ len ≠ 4#usize) ∨ (kind = 28#u16 ∧ len ≠ 16#usize) ∨
      (kind = 11#u16 ∧ len < 5#usize))) := by
    rintro ⟨-, h | h | h⟩
    · exact h1 h.1
    · exact h28 h.1
    · exact h11 h.1
  have hc2 : ¬ (cls = 1#u16 ∧ kind = 38#u16) := fun h => h38 h.2
  obtain ⟨tr, htr⟩ := tail_new_ok tl
  rw [DnsRData.dataRule_new_nonchars kind cls len off h41 h13 h16] at hnew
  simp only [hc1, hc2, h35, ↓reduceIte] at hnew
  rw [hlay] at hnew
  simp only [bind_ok, htr] at hnew
  cases hca : Usize.checked_add off (core.convert.num.FromUsizeU8.from sk) with
  | none =>
    simp [hca, lift, core.option.Option.ok_or, Library.result_branch_err,
      Library.result_residual_same] at hnew
  | some v =>
    obtain ⟨sc, hsc⟩ : ∃ x, dns_message.NameScan.new v c = ok x := ⟨_, DnsName.nameScan_new_eq v c⟩
    simp only [hca, lift, core.option.Option.ok_or, bind_ok, Library.result_branch_ok, hsc,
      ok.injEq, core.result.Result.Ok.injEq] at hnew
    exact ⟨tr, sc, htr, hnew.symm⟩

/-- A path under the rule for a TYPE and CLASS with a layout. -/
theorem names_case (kind cls : U16) (bytes : Slice U8) (s e : Nat) (r0 : dns_message.DataRule)
    (sk lf : U8) (tl : dns_message.Tail) (c : dns_message.Compressed)
    (hK : kind ∉ [41#u16, 13#u16, 16#u16, 1#u16, 28#u16, 11#u16, 38#u16, 35#u16])
    (hlay : dns_message.rdata_layout kind cls = ok (some ⟨sk, lf, tl, c⟩))
    (hnew : dns_message.DataRule.new kind cls ⟨BitVec.ofNat _ (e - s)⟩ ⟨BitVec.ofNat _ s⟩ =
      ok (.Ok r0))
    (hw : WalkPath bytes s e r0) (hlf : lf.val ≤ 2) (he : e ≤ bytes.length) :
    ∃ tr, dns_message.TailRule.new tl = ok tr ∧ s + sk.val ≤ e ∧
      ∃ (q : Nat) (ns : List Dns.Name), ns.length = lf.val ∧ NamesAt bytes e (s + sk.val) q ns ∧
        q ≤ e ∧ ∃ tl', TailFold tr (octs bytes q (e - q)) tl' ∧
          dns_message.TailRule.finish tl' = ok (.Ok ()) := by
  obtain ⟨tr, sc, htr, rfl⟩ := names_rule kind cls _ _ sk lf tl c r0 hK hlay hnew
  exact ⟨tr, htr, names_walk bytes s e sk lf tr sc hlf he hw⟩

end DnsEncBack
