import IpWire

/-!
# An IPv4 datagram has one encoding (RFC 791 3.1)

`ipv4_encoding_unique`: two octet strings that both encode the same datagram
(`Ipv4Encodes`) are equal. More: two encodings of datagrams that differ at most
in the checksum field are equal (`encodes_unique_except_checksum`), since the
checksum is computed from the other octets. So a sender that meets
`Ipv4EncoderContract` has no choice of octets (`encoder_determined`), and the
choice-function sender of `IpCodec` sends the one encoding. With
`ipv4_one_meaning` (one meaning per octet string), encoding and meaning are
inverse partial functions.

The proof reads each part of the octets back from the meaning:
* the options area: framing keeps every octet (`frame_bytes`), each framed
  option that breaks no sender rule is the encoding of its decoded value
  (`encodeOption_decode`, with `encodeOption` the octets RFC 791 3.1 gives each
  option), and the padding after End of Option List is zero (`area_unique`);
* the 20 octets of the fixed header from the header fields (`header20_eq`);
* the data from Total Length.
-/

namespace FictionetSpec.Ip
namespace Witness

/-- Octet equalities between `UInt8.ofNat` of arithmetic on octets and octets. -/
local macro "byte_eqs" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;>
    first | rfl | trivial | decide |
      (apply UInt8.toNat_inj.mp; (try simp only [UInt8.toNat_ofNat', BitVec.toNat_ofNat]); omega)))

/-! ## Octet lemmas -/

theorem ofNat_toNat (x : UInt8) : UInt8.ofNat x.toNat = x := by
  apply UInt8.toNat_inj.mp; simp

theorem byteAt_cons_zero (x : UInt8) (l : Bytes) : byteAt (x :: l) 0 = x.toNat := by
  simp [byteAt]

theorem byteAt_cons_succ (x : UInt8) (l : Bytes) (i : Nat) :
    byteAt (x :: l) (i + 1) = byteAt l i := by
  simp [byteAt]

theorem beNat_drop (l : Bytes) (i n : Nat) : beNat l i n = beNat (l.drop i) 0 n := by
  unfold beNat
  congr 1
  funext acc k
  simp [byteAt, List.getElem?_drop]

/-! ## Framing keeps every octet -/

/-- The octets of one framed option. -/
def rawBytes : RawOption → Bytes
  | .single t => [UInt8.ofNat t]
  | .tlv t len d => [UInt8.ofNat t, UInt8.ofNat len] ++ d

/-- What framing gives for an option: End of Option List or No Operation as
one octet, or a type of at least 2 with a length that counts its own two
octets and the data that follow. -/
def Framed : RawOption → Prop
  | .single t => t = 0 ∨ t = 1
  | .tlv t len d => 2 ≤ t ∧ t < 256 ∧ 2 ≤ len ∧ len < 256 ∧ d.length = len - 2

theorem frame_eol {pos : Nat} {t : UInt8} {rest : Bytes} (t0 : t.toNat = 0) :
    frameIpv4Options pos (t :: rest) =
      { items := [(pos, .single 0)], padStart := pos + 1, padding := rest, error := none } := by
  unfold frameIpv4Options
  simp only [t0, ↓reduceIte]

theorem frame_nop {pos : Nat} {t : UInt8} {rest : Bytes} (t1 : t.toNat = 1) :
    frameIpv4Options pos (t :: rest) =
      { frameIpv4Options (pos + 1) rest with
        items := (pos, .single 1) :: (frameIpv4Options (pos + 1) rest).items } := by
  conv => lhs; unfold frameIpv4Options
  simp only [t1, Nat.one_ne_zero, ↓reduceIte]

theorem frame_short {pos : Nat} {t : UInt8} (t0 : t.toNat ≠ 0) (t1 : t.toNat ≠ 1) :
    (frameIpv4Options pos [t]).error ≠ none := by
  unfold frameIpv4Options
  simp only [t0, t1, ↓reduceIte]
  simp

theorem frame_bad {pos : Nat} {t l : UInt8} {data : Bytes} (t0 : t.toNat ≠ 0) (t1 : t.toNat ≠ 1)
    (bad : l.toNat < 2 ∨ l.toNat - 2 > data.length) :
    (frameIpv4Options pos (t :: l :: data)).error ≠ none := by
  unfold frameIpv4Options
  simp only [t0, t1, ↓reduceIte, bad]
  simp

theorem frame_tlv {pos : Nat} {t l : UInt8} {data : Bytes} (t0 : t.toNat ≠ 0) (t1 : t.toNat ≠ 1)
    (good : ¬ (l.toNat < 2 ∨ l.toNat - 2 > data.length)) :
    frameIpv4Options pos (t :: l :: data) =
      { frameIpv4Options (pos + l.toNat) (data.drop (l.toNat - 2)) with
        items := (pos, .tlv t.toNat l.toNat (data.take (l.toNat - 2))) ::
          (frameIpv4Options (pos + l.toNat) (data.drop (l.toNat - 2))).items } := by
  conv => lhs; unfold frameIpv4Options
  simp only [t0, t1, ↓reduceIte, good]

theorem frame_bytes : ∀ (n pos : Nat) (a : Bytes), a.length = n →
    (frameIpv4Options pos a).error = none →
    a = ((frameIpv4Options pos a).items.map (fun x => rawBytes x.2)).flatten ++
      (frameIpv4Options pos a).padding ∧
    ∀ x ∈ (frameIpv4Options pos a).items, Framed x.2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro pos a len ok
    match a with
    | [] => simp [frameIpv4Options]
    | t :: rest =>
      by_cases t0 : t.toNat = 0
      · rw [frame_eol t0]
        refine ⟨?_, ?_⟩
        · show t :: rest = [UInt8.ofNat 0] ++ [] ++ rest
          rw [← t0, ofNat_toNat]; rfl
        · intro x hx
          simp only [List.mem_singleton] at hx
          subst hx
          exact Or.inl rfl
      · by_cases t1 : t.toNat = 1
        · rw [frame_nop t1] at ok ⊢
          obtain ⟨eq, framed⟩ := ih rest.length (by simp at len; omega) (pos + 1) rest rfl ok
          refine ⟨?_, ?_⟩
          · show t :: rest = ([UInt8.ofNat 1] ++ ((frameIpv4Options (pos + 1) rest).items.map
              (fun x => rawBytes x.2)).flatten) ++ (frameIpv4Options (pos + 1) rest).padding
            rw [List.append_assoc, ← eq, ← t1, ofNat_toNat]; rfl
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact Or.inr rfl
            · exact framed x hx
        · match rest with
          | [] => exact absurd ok (frame_short t0 t1)
          | l :: data =>
            by_cases bad : l.toNat < 2 ∨ l.toNat - 2 > data.length
            · exact absurd ok (frame_bad t0 t1 bad)
            · rw [frame_tlv t0 t1 bad] at ok ⊢
              obtain ⟨eq, framed⟩ := ih (data.drop (l.toNat - 2)).length
                (by simp at len ⊢; omega) (pos + l.toNat) (data.drop (l.toNat - 2)) rfl ok
              refine ⟨?_, ?_⟩
              · show t :: l :: data = (rawBytes (.tlv t.toNat l.toNat (data.take (l.toNat - 2))) ++
                  ((frameIpv4Options (pos + l.toNat) (data.drop (l.toNat - 2))).items.map
                    (fun x => rawBytes x.2)).flatten) ++
                  (frameIpv4Options (pos + l.toNat) (data.drop (l.toNat - 2))).padding
                rw [List.append_assoc, ← eq]
                simp only [rawBytes, ofNat_toNat, List.cons_append, List.nil_append,
                  List.take_append_drop]
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hx
                · have := t.toNat_lt; have := l.toNat_lt
                  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
                  simp only [List.length_take]; omega
                · exact framed x hx

/-! ## Each option is the encoding of its value -/

/-- The octets RFC 791 3.1 gives each option. -/
def encodeOption : Ipv4Option → Bytes
  | .endOfList => [0]
  | .noOperation => [1]
  | .security s c h tcc =>
    [130, 11] ++ natBytes 2 s.toNat ++ natBytes 2 c.toNat ++ natBytes 2 h.toNat ++ natBytes 3 tcc.toNat
  | .looseSourceRoute ptr route =>
    [131, UInt8.ofNat (routeLen route), UInt8.ofNat ptr] ++ route.flatMap (fun a => natBytes 4 a.toNat)
  | .strictSourceRoute ptr route =>
    [137, UInt8.ofNat (routeLen route), UInt8.ofNat ptr] ++ route.flatMap (fun a => natBytes 4 a.toNat)
  | .recordRoute ptr route =>
    [7, UInt8.ofNat (routeLen route), UInt8.ofNat ptr] ++ route.flatMap (fun a => natBytes 4 a.toNat)
  | .streamId v => [136, 4] ++ natBytes 2 v.toNat
  | .routerAlert v => [148, 4] ++ natBytes 2 v.toNat
  | .timestamp ptr oflw flag area =>
    [68, UInt8.ofNat (area.length + 4), UInt8.ofNat ptr, UInt8.ofNat (oflw.toNat * 16 + flag)] ++ area
  | .other t d => [UInt8.ofNat t, UInt8.ofNat (d.length + 2)] ++ d

theorem addrList_cons (a b c e : UInt8) (rest : Bytes) :
    addrList (a :: b :: c :: e :: rest) = BitVec.ofNat 32 (be32 [a, b, c, e] 0) :: addrList rest := by
  unfold addrList
  simp only [List.length_cons]
  rw [show (rest.length + 1 + 1 + 1 + 1) / 4 = rest.length / 4 + 1 by omega, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Nat.mul_zero, List.cons.injEq]
  refine ⟨by simp [be32, beNat, byteAt, List.range_succ], ?_⟩
  apply List.map_congr_left
  intro k _
  simp only [Function.comp, be32]
  rw [beNat_drop, beNat_drop rest (4 * k)]
  rw [show 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 by omega]
  rfl

theorem natBytes4_be32 (a b c e : UInt8) :
    natBytes 4 (BitVec.ofNat 32 (be32 [a, b, c, e] 0)).toNat = [a, b, c, e] := by
  have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := e.toNat_lt
  simp [natBytes, be32, beNat, byteAt, List.range_succ]
  byte_eqs

theorem addrList_bytes : ∀ (n : Nat) (l : Bytes), l.length = 4 * n →
    (addrList l).flatMap (fun a => natBytes 4 a.toNat) = l ∧ (addrList l).length = n := by
  intro n
  induction n with
  | zero => intro l h; simp at h; subst h; simp [addrList]
  | succ n ih =>
    intro l h
    match l with
    | a :: b :: c :: e :: rest =>
      obtain ⟨eq, len⟩ := ih rest (by simp at h; omega)
      rw [addrList_cons]
      simp only [List.flatMap_cons, natBytes4_be32, eq, List.length_cons, len]
      simp
    | [] | [_] | [_, _] | [_, _, _] => simp only [List.length_cons, List.length_nil] at h; omega

theorem two_bytes (x0 x1 : UInt8) :
    natBytes 2 (BitVec.ofNat 16 (be16 [x0, x1] 0)).toNat = [x0, x1] := by
  have := x0.toNat_lt; have := x1.toNat_lt
  simp [natBytes, be16, beNat, byteAt, List.range_succ]
  byte_eqs

/-- A framed option that breaks no sender rule is the encoding of its value. -/
theorem encodeOption_decode {p : Nat} {r : RawOption} (framed : Framed r)
    (ok : ipv4OptionErrors p r true = []) : encodeOption (decodeIpv4Option r) = rawBytes r := by
  match r, framed with
  | .single t, f =>
    rcases f with rfl | rfl <;> rfl
  | .tlv t len d, ⟨t2, t256, l2, l256, dl⟩ =>
    unfold decodeIpv4Option
    dsimp only
    by_cases sec : t = 130 ∧ len = 11
    · obtain ⟨rfl, rfl⟩ := sec
      match d, dl with
      | [x0, x1, x2, x3, x4, x5, x6, x7, x8], _ =>
        have := x0.toNat_lt; have := x1.toNat_lt; have := x2.toNat_lt; have := x3.toNat_lt
        have := x4.toNat_lt; have := x5.toNat_lt; have := x6.toNat_lt; have := x7.toNat_lt
        have := x8.toNat_lt
        simp [encodeOption, rawBytes, natBytes, be16, beNat, byteAt, List.range_succ]
        byte_eqs
    rw [ite_eq_right sec]
    by_cases sid : t = 136 ∧ len = 4
    · obtain ⟨rfl, rfl⟩ := sid
      match d, dl with
      | [x0, x1], _ =>
        simp only [↓reduceIte, and_self, encodeOption, rawBytes, two_bytes]
        rfl
    rw [ite_eq_right sid]
    by_cases ra : t = 148
    · subst ra
      have four : len = 4 := by
        by_contra ne
        simp [ipv4OptionErrors, ne] at ok
      subst four
      match d, dl with
      | [x0, x1], _ =>
        simp only [↓reduceIte, encodeOption, rawBytes, two_bytes]
        rfl
    rw [ite_eq_right ra]
    by_cases ts : t = 68
    · subst ts
      have four : 4 ≤ len := by
        by_contra lt
        simp [ipv4OptionErrors, Nat.lt_of_not_le lt] at ok
      match d, dl with
      | x0 :: x1 :: rest, dl =>
        have := x0.toNat_lt; have := x1.toNat_lt
        simp only [List.length_cons] at dl
        simp only [↓reduceIte, encodeOption, rawBytes, byteAt_cons_zero, byteAt_cons_succ,
          List.drop_succ_cons, List.drop_zero, ofNat_toNat, List.cons_append, List.nil_append,
          List.cons.injEq]
        byte_eqs
      | [], dl => simp at dl; omega
      | [_], dl => simp at dl; omega
    rw [ite_eq_right ts]
    have routeCase : ∀ tt : UInt8, tt.toNat = t → (t = 131 ∨ t = 137 ∨ t = 7) →
        [tt, UInt8.ofNat (routeLen (addrList (d.drop 1))), UInt8.ofNat (byteAt d 0)] ++
          (addrList (d.drop 1)).flatMap (fun a => natBytes 4 a.toNat) = rawBytes (.tlv t len d) := by
      intro tt htt route
      have shape : 3 ≤ len ∧ (len - 3) % 4 = 0 := by
        have h : ipv4OptionErrors p (.tlv t len d) true = [] := ok
        unfold ipv4OptionErrors at h
        dsimp only at h
        rw [ite_eq_right ts, ite_eq_left route] at h
        by_cases l3 : len < 3
        · rw [ite_eq_left l3] at h; cases h
        · rw [ite_eq_right l3] at h
          simp only [List.append_eq_nil_iff] at h
          refine ⟨by omega, ?_⟩
          have := h.1.1.1
          by_contra ne
          rw [ite_eq_left ne] at this
          cases this
      match d, dl with
      | x0 :: rest, dl =>
        simp only [List.length_cons] at dl
        obtain ⟨m, hm⟩ : ∃ m, rest.length = 4 * m := ⟨rest.length / 4, by omega⟩
        obtain ⟨bytes, count⟩ := addrList_bytes m rest hm
        simp only [List.drop_succ_cons, List.drop_zero, bytes, routeLen, count, byteAt_cons_zero,
          ofNat_toNat, rawBytes, List.cons_append, List.nil_append, List.cons.injEq, ← htt]
        byte_eqs
      | [], dl => simp at dl; omega
    by_cases lsrr : t = 131
    · subst lsrr
      simp only [↓reduceIte, encodeOption]
      exact routeCase 131 rfl (Or.inl rfl)
    rw [ite_eq_right lsrr]
    by_cases ssrr : t = 137
    · subst ssrr
      simp only [↓reduceIte, encodeOption]
      exact routeCase 137 rfl (Or.inr (Or.inl rfl))
    rw [ite_eq_right ssrr]
    by_cases rr : t = 7
    · subst rr
      simp only [↓reduceIte, encodeOption]
      exact routeCase 7 rfl (Or.inr (Or.inr rfl))
    rw [ite_eq_right rr]
    simp only [encodeOption, rawBytes, List.cons_append, List.nil_append, List.cons.injEq, true_and]
    rw [dl, Nat.sub_add_cancel l2]
    exact ⟨rfl, trivial⟩

/-! ## The options area is determined by the options -/

theorem zeros_eq {l : Bytes} (z : ∀ k, k < l.length → byteAt l k = 0) :
    l = List.replicate l.length 0 := by
  apply List.ext_getElem (by simp)
  intro k h1 _
  simp only [List.getElem_replicate]
  have := z k h1
  simp only [byteAt, List.getElem?_eq_getElem h1, Option.map_some, Option.getD_some] at this
  exact UInt8.toNat_inj.mp this

/-- Two options areas of one length that frame and interpret without error, to
the same options, with zero padding, are the same octets. -/
theorem area_unique {a1 a2 : Bytes} {o1 o2 : List (Nat × Ipv4Option)}
    (len : a1.length = a2.length)
    (e1 : (frameIpv4Options 20 a1).error = none) (e2 : (frameIpv4Options 20 a2).error = none)
    (i1 : interpretAll (frameIpv4Options 20 a1).items true = .ok o1)
    (i2 : interpretAll (frameIpv4Options 20 a2).items true = .ok o2)
    (same : o1.map Prod.snd = o2.map Prod.snd)
    (z1 : ∀ k, k < (frameIpv4Options 20 a1).padding.length →
      byteAt (frameIpv4Options 20 a1).padding k = 0)
    (z2 : ∀ k, k < (frameIpv4Options 20 a2).padding.length →
      byteAt (frameIpv4Options 20 a2).padding k = 0) :
    a1 = a2 := by
  obtain ⟨b1, f1⟩ := frame_bytes _ 20 a1 rfl e1
  obtain ⟨b2, f2⟩ := frame_bytes _ 20 a2 rfl e2
  have raw : ∀ (items : List (Nat × RawOption)) (os : List (Nat × Ipv4Option)),
      interpretAll items true = .ok os → (∀ x ∈ items, Framed x.2) →
      items.map (fun x => rawBytes x.2) = (os.map Prod.snd).map encodeOption := by
    intro items os h framed
    rw [interpretAll_value h, List.map_map, List.map_map]
    apply List.map_congr_left
    intro x hx
    exact (encodeOption_decode (framed x hx) (interpretAll_ok h x.1 x.2 hx)).symm
  have flat : (frameIpv4Options 20 a1).items.map (fun x => rawBytes x.2) =
      (frameIpv4Options 20 a2).items.map (fun x => rawBytes x.2) := by
    rw [raw _ _ i1 f1, raw _ _ i2 f2, same]
  rw [b1, b2, flat] at len ⊢
  have padLen : (frameIpv4Options 20 a1).padding.length = (frameIpv4Options 20 a2).padding.length := by
    simp only [List.length_append] at len; omega
  congr 1
  rw [zeros_eq z1, zeros_eq z2, padLen]

/-! ## The fixed header is determined by the header fields -/

theorem valid_trusted {b : Bytes} (valid : Ipv4Valid b true) : V4HeaderTrusted b := by
  have long : b.length ≥ 20 := Nat.le_of_not_lt (fun h => valid .truncated (Or.inl h))
  have ver : v4Version b = 4 := Classical.byContradiction (fun h => valid .badVersion ⟨by omega, h⟩)
  have ihl : v4Ihl b ≥ 5 := Nat.le_of_not_lt (fun h => valid .badIhl ⟨by omega, h⟩)
  have hl : b.length ≥ v4HeaderLen b := Nat.le_of_not_lt (fun h => valid .truncated (Or.inr (Or.inl ⟨ihl, h⟩)))
  exact ⟨long, ver, ihl, hl, Classical.byContradiction (fun h => valid .badChecksum ⟨long, ihl, hl, h⟩)⟩

theorem byteAt_lt (b : Bytes) (i : Nat) : byteAt b i < 256 := by
  unfold byteAt
  cases h : b[i]? with
  | none => simp
  | some x => simpa using x.toNat_lt

theorem be16_eq (b : Bytes) (i : Nat) : be16 b i = byteAt b i * 256 + byteAt b (i + 1) := by
  simp [be16, beNat, List.range_succ]

theorem be32_eq (b : Bytes) (i : Nat) :
    be32 b i = ((byteAt b i * 256 + byteAt b (i + 1)) * 256 + byteAt b (i + 2)) * 256 +
      byteAt b (i + 3) := by
  simp [be32, beNat, List.range_succ]

theorem be16_lt (b : Bytes) (i : Nat) : be16 b i < 65536 := by
  rw [be16_eq]; have := byteAt_lt b i; have := byteAt_lt b (i + 1); omega

theorem be32_lt (b : Bytes) (i : Nat) : be32 b i < 2 ^ 32 := by
  rw [be32_eq]
  have := byteAt_lt b i; have := byteAt_lt b (i + 1); have := byteAt_lt b (i + 2)
  have := byteAt_lt b (i + 3); omega

theorem ofNat_eq_small {n x y : Nat} (h : BitVec.ofNat n x = BitVec.ofNat n y) (hx : x < 2 ^ n)
    (hy : y < 2 ^ n) : x = y := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  exact this

theorem iff_of_decide_eq {p q : Prop} [Decidable p] [Decidable q] (h : decide p = decide q) :
    p ↔ q := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all

/-- Twenty header octets with the same fields, the checksum aside, are the same
octets once the checksum field is zero. -/
theorem header20_eq (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
    y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 : UInt8)
    (r r' : Bytes)
    (b : Bytes) (hb : b = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
      x16, x17, x18, x19] ++ r)
    (b' : Bytes) (hb' : b' = [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15,
      y16, y17, y18, y19] ++ r')
    (ver : v4Version b = 4) (ver' : v4Version b' = 4) (ihl : v4Ihl b = v4Ihl b')
    (tos : v4Tos b = v4Tos b') (tl : v4TotalLength b = v4TotalLength b')
    (ident : v4Identification b = v4Identification b') (rf : v4ReservedFlag b = v4ReservedFlag b')
    (df : v4DF b = v4DF b') (mf : v4MF b = v4MF b') (fo : v4FragmentOffset b = v4FragmentOffset b')
    (ttl : v4Ttl b = v4Ttl b') (proto : v4Protocol b = v4Protocol b')
    (src : v4Src b = v4Src b') (dst : v4Dst b = v4Dst b') :
    overwrite (b.take 20) 10 [0, 0] = overwrite (b'.take 20) 10 [0, 0] := by
  subst hb hb'
  have := x0.toNat_lt; have := x1.toNat_lt; have := x2.toNat_lt; have := x3.toNat_lt
  have := x4.toNat_lt; have := x5.toNat_lt; have := x6.toNat_lt; have := x7.toNat_lt
  have := x8.toNat_lt; have := x9.toNat_lt; have := x10.toNat_lt; have := x11.toNat_lt
  have := x12.toNat_lt; have := x13.toNat_lt; have := x14.toNat_lt; have := x15.toNat_lt
  have := x16.toNat_lt; have := x17.toNat_lt; have := x18.toNat_lt; have := x19.toNat_lt
  have := y0.toNat_lt; have := y1.toNat_lt; have := y2.toNat_lt; have := y3.toNat_lt
  have := y4.toNat_lt; have := y5.toNat_lt; have := y6.toNat_lt; have := y7.toNat_lt
  have := y8.toNat_lt; have := y9.toNat_lt; have := y10.toNat_lt; have := y11.toNat_lt
  have := y12.toNat_lt; have := y13.toNat_lt; have := y14.toNat_lt; have := y15.toNat_lt
  have := y16.toNat_lt; have := y17.toNat_lt; have := y18.toNat_lt; have := y19.toNat_lt
  simp only [v4Version, v4Ihl, v4Tos, v4TotalLength, v4Identification, v4ReservedFlag, v4DF, v4MF,
    v4FragmentOffset, v4Ttl, v4Protocol, v4Src, v4Dst, be16_eq, be32_eq, byteAt,
    List.cons_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some,
    Option.getD_some] at ver ver' ihl tos tl ident rf df mf fo ttl proto src dst
  have rf := iff_of_decide_eq rf
  have df := iff_of_decide_eq df
  have mf := iff_of_decide_eq mf
  simp only [overwrite, List.cons_append, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
    List.drop_zero, List.length_cons, List.length_nil, List.nil_append, List.cons.injEq, and_true]
  byte_eqs

theorem assemble {b : Bytes} {hl tl : Nat} (len : b.length = tl) (h20 : 20 ≤ hl) (hlt : hl ≤ tl) :
    b = b.take 20 ++ slice b 20 (hl - 20) ++ slice b hl (tl - hl) := by
  unfold slice
  have e1 : b.take 20 ++ (b.drop 20).take (hl - 20) = b.take hl := by
    rw [← List.take_add, show 20 + (hl - 20) = hl by omega]
  have e2 : (b.drop hl).take (tl - hl) = b.drop hl := List.take_of_length_le (by simp; omega)
  rw [e1, e2, List.take_append_drop]

theorem split20 (b : Bytes) (h : 20 ≤ b.length) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 r,
      b = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19]
        ++ r := by
  match b with
  | x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 ::
      x15 :: x16 :: x17 :: x18 :: x19 :: r =>
    exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19,
      r, rfl⟩
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] => simp at h

/-- What `ipv4Meaning` gives in sending mode, part by part. -/
theorem meaning_parts {b : Bytes} {d : Ipv4Datagram} (h : ipv4Meaning b true = some d) :
    b.length ≥ 20 ∧ v4Ihl b ≥ 5 ∧ v4HeaderLen b ≤ v4TotalLength b ∧ v4TotalLength b ≤ b.length ∧
    (frameIpv4Options 20 (slice b 20 (v4HeaderLen b - 20))).error = none ∧
    ∃ opts, interpretAll (frameIpv4Options 20 (slice b 20 (v4HeaderLen b - 20))).items true =
        .ok opts ∧
      d = { header :=
              { ihl := BitVec.ofNat 4 (v4Ihl b)
                tos := BitVec.ofNat 8 (v4Tos b)
                totalLength := BitVec.ofNat 16 (v4TotalLength b)
                identification := BitVec.ofNat 16 (v4Identification b)
                reservedFlag := v4ReservedFlag b
                df := v4DF b
                mf := v4MF b
                fragmentOffset := BitVec.ofNat 13 (v4FragmentOffset b)
                ttl := BitVec.ofNat 8 (v4Ttl b)
                protocol := BitVec.ofNat 8 (v4Protocol b)
                checksum := BitVec.ofNat 16 (v4Checksum b)
                src := BitVec.ofNat 32 (v4Src b)
                dst := BitVec.ofNat 32 (v4Dst b)
                options := opts.map Prod.snd }
            payload := slice b (v4HeaderLen b) (v4TotalLength b - v4HeaderLen b) } := by
  unfold ipv4Meaning at h
  dsimp only at h
  split at h
  · rename_i c
    split at h
    · rename_i opts hopts
      cases h
      exact ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2, opts, hopts, rfl⟩
    · cases h
  · cases h

theorem padding_zero {b : Bytes} (valid : Ipv4Valid b true) :
    ∀ k, k < (frameIpv4Options 20 (slice b 20 (v4HeaderLen b - 20))).padding.length →
      byteAt (frameIpv4Options 20 (slice b 20 (v4HeaderLen b - 20))).padding k = 0 := by
  intro k hk
  apply Classical.byContradiction
  intro ne
  exact valid _ ((hasError_option rfl).mpr
    ⟨valid_trusted valid, Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, ne, rfl⟩)))⟩)

theorem overwrite_append {A B v : Bytes} (fits : 10 + v.length ≤ A.length) :
    overwrite (A ++ B) 10 v = overwrite A 10 v ++ B := by
  unfold overwrite
  rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length fits]
  simp only [List.append_assoc]

theorem withChecksum_zeroed {X Y : Bytes} (h : overwrite X 10 [0, 0] = overwrite Y 10 [0, 0]) :
    withChecksum X 10 = withChecksum Y 10 := by
  unfold withChecksum
  dsimp only
  rw [h]

/-- RFC 791 3.1: the octets for a datagram are determined by its fields; the
checksum field is the one the sender computes from the others. Two octet
strings that encode datagrams which differ at most in the checksum are the
same. -/
theorem encodes_unique_except_checksum {d1 d2 : Ipv4Datagram} {b b' : Bytes}
    (h : Ipv4Encodes d1 b) (h' : Ipv4Encodes d2 b')
    (same : d1 = { d2 with header := { d2.header with checksum := d1.header.checksum } }) :
    b = b' := by
  obtain ⟨valid, len, sum, -, hm⟩ := h
  obtain ⟨valid', len', sum', -, hm'⟩ := h'
  obtain ⟨l20, -, hlt, -, err, opts, iok, rfl⟩ := meaning_parts hm
  obtain ⟨l20', -, hlt', -, err', opts', iok', rfl⟩ := meaning_parts hm'
  simp only [Ipv4Datagram.mk.injEq, Ipv4Header.mk.injEq] at same
  obtain ⟨⟨eihl, etos, etl, eid, erf, edf, emf, efo, ettl, eproto, -, esrc, edst, eopts⟩, epay⟩ := same
  have ihl : v4Ihl b = v4Ihl b' :=
    ofNat_eq_small eihl (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have tos : v4Tos b = v4Tos b' := ofNat_eq_small etos (byteAt_lt _ _) (byteAt_lt _ _)
  have tl : v4TotalLength b = v4TotalLength b' := ofNat_eq_small etl (be16_lt _ _) (be16_lt _ _)
  have ident : v4Identification b = v4Identification b' :=
    ofNat_eq_small eid (be16_lt _ _) (be16_lt _ _)
  have fo : v4FragmentOffset b = v4FragmentOffset b' :=
    ofNat_eq_small efo (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have ttl : v4Ttl b = v4Ttl b' := ofNat_eq_small ettl (byteAt_lt _ _) (byteAt_lt _ _)
  have proto : v4Protocol b = v4Protocol b' := ofNat_eq_small eproto (byteAt_lt _ _) (byteAt_lt _ _)
  have src : v4Src b = v4Src b' := ofNat_eq_small esrc (be32_lt _ _) (be32_lt _ _)
  have dst : v4Dst b = v4Dst b' := ofNat_eq_small edst (be32_lt _ _) (be32_lt _ _)
  have head : overwrite (b.take 20) 10 [0, 0] = overwrite (b'.take 20) 10 [0, 0] := by
    obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19,
      r, hb⟩ := split20 b l20
    obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19,
      r', hb'⟩ := split20 b' l20'
    exact header20_eq x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
      y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 r r' b hb b' hb'
      (valid_trusted valid).2.1 (valid_trusted valid').2.1 ihl tos tl ident erf edf emf fo ttl proto
      src dst
  have hl : v4HeaderLen b = v4HeaderLen b' := by unfold v4HeaderLen; rw [ihl]
  have trusted := valid_trusted valid
  have trusted' := valid_trusted valid'
  have area : slice b 20 (v4HeaderLen b - 20) = slice b' 20 (v4HeaderLen b' - 20) := by
    refine area_unique ?_ err err' iok iok' eopts (padding_zero valid) (padding_zero valid')
    simp only [slice, List.length_take, List.length_drop, hl]
    have := trusted.2.2.2.1
    have := trusted'.2.2.2.1
    omega
  have h20 : 20 ≤ v4HeaderLen b := by have := trusted.2.2.1; unfold v4HeaderLen; omega
  have split : ∀ c : Bytes, 20 ≤ v4HeaderLen c →
      c.take (v4HeaderLen c) = c.take 20 ++ slice c 20 (v4HeaderLen c - 20) := by
    intro c h
    unfold slice
    rw [← List.take_add, show 20 + (v4HeaderLen c - 20) = v4HeaderLen c by omega]
  have zeroed : overwrite (b.take (v4HeaderLen b)) 10 [0, 0] =
      overwrite (b'.take (v4HeaderLen b')) 10 [0, 0] := by
    rw [split b h20, split b' (hl ▸ h20), overwrite_append (by simp; omega),
      overwrite_append (by simp; omega), head, area]
  have header : b.take (v4HeaderLen b) = b'.take (v4HeaderLen b') := by
    rw [sum, sum', withChecksum_zeroed zeroed]
  have whole : ∀ c : Bytes, c.length = v4TotalLength c → v4HeaderLen c ≤ v4TotalLength c →
      c = c.take (v4HeaderLen c) ++ slice c (v4HeaderLen c) (v4TotalLength c - v4HeaderLen c) := by
    intro c len le
    unfold slice
    rw [List.take_of_length_le (l := c.drop (v4HeaderLen c)) (by simp; omega), List.take_append_drop]
  rw [whole b len hlt, whole b' len' hlt', header, epay]

/-- RFC 791 3.1: a datagram has one encoding. Two octet strings that both
encode `d` (`Ipv4Encodes`) are the same. -/
theorem ipv4_encoding_unique {d : Ipv4Datagram} {b b' : Bytes} (h : Ipv4Encodes d b)
    (h' : Ipv4Encodes d b') : b = b' :=
  encodes_unique_except_checksum h h' rfl

/-- A sender that meets `Ipv4EncoderContract` has no choice: whatever it puts on
the wire for `d` is the one encoding of `d` with the checksum field filled. -/
theorem encoder_determined {enc : Ipv4Datagram → Option Bytes} (c : Ipv4EncoderContract enc)
    {d d' : Ipv4Datagram} {b b' : Bytes} (sent : enc d = some b) (encodes : Ipv4Encodes d' b')
    (filled : d' = { d with header := { d.header with checksum := d'.header.checksum } }) :
    b = b' := by
  obtain ⟨d1, h1, e1⟩ := c.1 d b sent
  refine encodes_unique_except_checksum h1 encodes ?_
  rw [e1, filled]

end Witness
end FictionetSpec.Ip
