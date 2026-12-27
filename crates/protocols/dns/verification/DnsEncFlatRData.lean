import Dns.Facts.Wire

/-! # Helpers for the flat-encoding lemmas

Slices and octets of a message, the two-octet helpers, character-strings,
the names a field reads with an empty table, and the extension layouts.
Every definition is the RFC spec's (`rfc/dns`); nothing here restates the
decoder. -/

namespace DnsEncFlatRData

open Dns Dns.Encode Dns.Wire

/-! ## Slices and octets -/

theorem slice_add (B : Bytes) (p a c : Nat) :
    slice B p (a + c) = slice B p a ++ slice B (p + a) c := by
  simp only [slice, List.take_add, List.drop_drop, Nat.add_comm p a]

theorem slice_length_le (B : Bytes) (p n : Nat) : (slice B p n).length ≤ n := by
  simp only [slice, List.length_take]
  exact Nat.min_le_left _ _

theorem slice_one (B : Bytes) {p : Nat} (hp : p < B.length) : slice B p 1 = [B.getD p 0] := by
  simp [slice, List.getD_eq_getElem?_getD, List.take_one, hp]

theorem slice_length (B : Bytes) {p n : Nat} (h : p + n ≤ B.length) :
    (slice B p n).length = n := by
  simp only [slice, List.length_take, List.length_drop]
  omega

theorem at_slice_self (B : Bytes) (p n : Nat) : At B p (slice B p n) :=
  ⟨(B.drop p).drop n, (List.take_append_drop n (B.drop p)).symm⟩

theorem octet_lt (B : Bytes) (p : Nat) : octet B p < 256 := by
  unfold octet
  exact UInt8.toNat_lt _

theorem octet_toUInt8 (B : Bytes) (p : Nat) : (octet B p).toUInt8 = B.getD p 0 := by
  simp [octet, Nat.toUInt8]

theorem octet_slice {B : Bytes} {p n i : Nat} (hi : i < n) (h : p + n ≤ B.length) :
    octet (slice B p n) i = octet B (p + i) := by
  have hl : i < (slice B p n).length := by rw [slice_length B h]; exact hi
  exact (at_octet_in (at_slice_self B p n) hl).symm

/-! ## Two-octet numbers -/

theorem beNat_lt (bs : Bytes) : beNat bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [beNat]
  | cons x c ih =>
    have h1 : beNat (x :: c) = x.toNat * 256 ^ c.length + beNat c := by
      rw [show x :: c = [x] ++ c from rfl, beNat_append]
      simp [beNat]
    have hx : x.toNat < 256 := UInt8.toNat_lt _
    rw [h1, List.length_cons, Nat.pow_succ]
    calc x.toNat * 256 ^ c.length + beNat c
        < x.toNat * 256 ^ c.length + 256 ^ c.length := Nat.add_lt_add_left ih _
      _ = (x.toNat + 1) * 256 ^ c.length := (Nat.succ_mul _ _).symm
      _ ≤ 256 * 256 ^ c.length := Nat.mul_le_mul_right _ (by omega)
      _ = 256 ^ c.length * 256 := Nat.mul_comm _ _

theorem be16_lt (B : Bytes) (p : Nat) : be16 B p < 2 ^ 16 := by
  unfold be16
  have h := beNat_lt (slice B p 2)
  have hl : (slice B p 2).length ≤ 2 := by
    simp only [slice, List.length_take]
    omega
  have hp : 256 ^ (slice B p 2).length ≤ 256 ^ 2 := Nat.pow_le_pow_right (by decide) hl
  have h2 : (256 : Nat) ^ 2 = 2 ^ 16 := by decide
  omega

theorem beBytes_beNat_two (x : Bytes) (hx : x.length = 2) : beBytes 2 (beNat x) = x := by
  match x, hx with
  | [a, b], _ =>
    have ha : a.toNat < 256 := UInt8.toNat_lt _
    have hb : b.toNat < 256 := UInt8.toNat_lt _
    have h1 : (a.toNat * 256 + b.toNat) / 256 % 256 = a.toNat := by omega
    have h2 : (a.toNat * 256 + b.toNat) % 256 = b.toNat := by omega
    simp [beBytes, beNat, h1, h2, Nat.toUInt8, UInt8.ofNat_toNat]

theorem beBytes_be16 {B : Bytes} {p : Nat} (hp : p + 2 ≤ B.length) :
    beBytes 2 (be16 B p) = slice B p 2 :=
  beBytes_beNat_two _ (slice_length B hp)

/-! ## Name fields read with no table -/

theorem tableValid_nil : TableValid [] := fun _ he => absurd he List.not_mem_nil

theorem tableValid_append {a b : Table} (ha : TableValid a) (hb : TableValid b) :
    TableValid (a ++ b) :=
  fun e he => (List.mem_append.mp he).elim (ha e) (hb e)

/-- The names of a run of adjacent name fields are valid and the table they
leave holds valid names (RFC 1035 2.3.4, 4.1.4), whichever table each field
reads: the same table when compressed, none when not. -/
theorem decodeRDataNames_valid (msg : Bytes) (c : Bool) {e : Nat} (hlim : e ≤ msg.length) :
    ∀ (k p : Nat) {tbl : Table} {ns : List Name} {p' : Nat} {tbl' : Table},
    TableValid tbl → decodeRDataNames msg c e k p tbl = .ok (ns, p', tbl') →
    (∀ n ∈ ns, n.Valid) ∧ ns.length = k ∧ TableValid tbl' := by
  intro k
  induction k with
  | zero =>
    intro p tbl ns p' tbl' ht h
    rw [decodeRDataNames] at h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    exact ⟨fun n hn => absurd hn List.not_mem_nil, rfl, ht⟩
  | succ k ih =>
    intro p tbl ns p' tbl' ht h
    rw [decodeRDataNames] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i v hv
      obtain ⟨n, p1, entries⟩ := v
      have ht1 : TableValid (if c then tbl else []) := by
        cases c
        · exact tableValid_nil
        · exact ht
      obtain ⟨hn, hT⟩ := decodeName_valid ht1 hlim hv
      have ht2 : TableValid (if c then entries else entries ++ tbl) := by
        cases c
        · exact tableValid_append hT ht
        · exact hT
      split at h
      · cases h
      · rename_i w hw
        obtain ⟨ns', p2, tbl2⟩ := w
        obtain ⟨hns, hl, hT2⟩ := ih p1 ht2 hw
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -, rfl⟩ := h
        refine ⟨?_, by simp [hl], hT2⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hn
        · exact hns x hx

theorem slice_append_split (B : Bytes) {p q r : Nat} (h1 : p ≤ q) (h2 : q ≤ r) :
    slice B p (r - p) = slice B p (q - p) ++ slice B q (r - q) := by
  have h := slice_add B p (q - p) (r - q)
  rw [show q - p + (r - q) = r - p by omega, show p + (q - p) = q by omega] at h
  exact h

/-- The in-line labels of a name field end inside its limit, after its start
(RFC 1035 3.1, 4.1.4), whatever table the field reads. -/
theorem readLabels_le (msg : Bytes) (tbl : Table) :
    ∀ (n lim pos : Nat), lim - pos ≤ n → ∀ {ls : List (Nat × Label)} {tpos : Nat} {tail : Name}
    {e : Nat}, readLabels msg tbl lim pos = .ok (ls, tpos, tail, e) → pos ≤ e ∧ e ≤ lim := by
  intro n
  induction n with
  | zero =>
    intro lim pos hn ls tpos tail e hr
    rw [readLabels] at hr
    dsimp only at hr
    split at hr
    · omega
    · cases hr
  | succ n ih =>
    intro lim pos hn ls tpos tail e hr
    rw [readLabels] at hr
    dsimp only at hr
    split at hr
    · rename_i hlt
      split at hr
      · cases hr
        exact ⟨by omega, by omega⟩
      · rename_i hb
        split at hr
        · rename_i hb64
          split at hr
          · rename_i hle
            split at hr
            · rename_i ls' tp' tl' e' hrec
              cases hr
              obtain ⟨h1, h2⟩ := ih lim (pos + 1 + octet msg pos) (by omega) hrec
              exact ⟨by omega, h2⟩
            · cases hr
          · cases hr
        · split at hr
          · split at hr
            · split at hr
              · rename_i tl hl
                cases hr
                exact ⟨by omega, by omega⟩
              · cases hr
            · cases hr
          · split at hr <;> cases hr
    · cases hr

theorem decodeName_le {msg : Bytes} {tbl : Table} {lim pos : Nat} {n : Name} {e : Nat} {t : Table}
    (h : decodeName msg tbl lim pos = .ok (n, e, t)) : pos ≤ e ∧ e ≤ lim := by
  unfold decodeName at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i v hr
    obtain ⟨ls, tpos, tail, e'⟩ := v
    obtain ⟨h1, h2⟩ := readLabels_le msg tbl (lim - pos) lim pos (Nat.le_refl _) hr
    simp only at h
    split at h
    · cases h
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact ⟨h1, h2⟩

/-- Every field of a run ends inside the run's limit (RFC 1035 4.1.4). -/
theorem decodeRDataNames_le (msg : Bytes) (c : Bool) {e : Nat} :
    ∀ (k p : Nat) {tbl : Table} {ns : List Name} {p' : Nat} {tbl' : Table},
    p ≤ e → decodeRDataNames msg c e k p tbl = .ok (ns, p', tbl') → p' ≤ e := by
  intro k
  induction k with
  | zero =>
    intro p tbl ns p' tbl' hp h
    rw [decodeRDataNames] at h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    exact hp
  | succ k ih =>
    intro p tbl ns p' tbl' hp h
    rw [decodeRDataNames] at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i v hv
      obtain ⟨n, p1, entries⟩ := v
      obtain ⟨-, hle⟩ := decodeName_le hv
      split at h
      · cases h
      · rename_i w hw
        have h' := ih p1 (by omega) hw
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        exact h'

theorem decodeCharString_spec {B : Bytes} {lim p : Nat} {x : Bytes} {q : Nat} (hlim : lim ≤ B.length)
    (h : decodeCharString B lim p = .ok (x, q)) :
    x.length < 256 ∧ p < q ∧ q ≤ lim ∧ slice B p (q - p) = charString x := by
  unfold decodeCharString at h
  split at h
  · rename_i hc
    cases h
    have hlen : (slice B (p + 1) (octet B p)).length = octet B p :=
      slice_length B (by omega)
    refine ⟨by rw [hlen]; exact octet_lt B p, by omega, by omega, ?_⟩
    rw [show p + 1 + octet B p - p = 1 + octet B p by omega, slice_add, slice_one B (by omega)]
    simp [charString, hlen, octet_toUInt8]
  · cases h

theorem decodeCharStrings_spec (B : Bytes) (n : Nat) :
    ∀ (lim p : Nat) {xs : List Bytes}, lim - p ≤ n → decodeCharStrings B lim p = .ok xs →
    (∀ x ∈ xs, x.length < 256) ∧ (p < lim → xs ≠ []) := by
  induction n with
  | zero =>
    intro lim p xs hn h
    rw [decodeCharStrings] at h
    split at h
    · omega
    · simp only [Except.ok.injEq] at h
      subst h
      exact ⟨fun _ h => absurd h List.not_mem_nil, fun hp => absurd hp (by omega)⟩
  | succ n ih =>
    intro lim p xs hn h
    rw [decodeCharStrings] at h
    split at h
    · rename_i hlt
      split at h
      · rename_i hc
        cases hrec : decodeCharStrings B lim (p + 1 + octet B p) with
        | error err => simp [hrec] at h
        | ok rest =>
          simp only [hrec, Except.ok.injEq] at h
          subst h
          obtain ⟨h1, -⟩ := ih lim (p + 1 + octet B p) (by omega) hrec
          refine ⟨fun x hx => ?_, fun _ => List.cons_ne_nil _ _⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Nat.lt_of_le_of_lt (slice_length_le _ _ _) (octet_lt B p)
          · exact h1 x hx
      · cases h
    · simp only [Except.ok.injEq] at h
      subst h
      exact ⟨fun _ h => absurd h List.not_mem_nil, fun hp => absurd hp (by omega)⟩

/-- The fixed octets and name count `extensionLayout` reads satisfy `ExtLayout`
(RFC 1183, 2163, 2535, 2782, 2874, 3403, 4034, 6891, 8659, 9460). -/
theorem extensionLayout_layout {msg : Bytes} {fmt : RDataFormat} {s e k c : Nat}
    (hlim : e ≤ msg.length) (hk : s + k ≤ e)
    (h : extensionLayout msg fmt s e = .ok (k, c)) :
    ExtLayout fmt (slice msg s k) c := by
  cases fmt
  case rp =>
    simp only [extensionLayout, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [ExtLayout, slice]
  case afsdb =>
    simp only [extensionLayout, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨slice_length msg (by omega), rfl⟩
  case rt =>
    simp only [extensionLayout, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨slice_length msg (by omega), rfl⟩
  case kx =>
    simp only [extensionLayout, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨slice_length msg (by omega), rfl⟩
  case px =>
    simp only [extensionLayout, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨slice_length msg (by omega), rfl⟩
  case sig =>
    simp only [extensionLayout, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨slice_length msg (by omega), rfl⟩
  case rrsig =>
    simp only [extensionLayout, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨slice_length msg (by omega), rfl⟩
  case nxt =>
    simp only [extensionLayout, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [ExtLayout, slice]
  case nsec =>
    simp only [extensionLayout, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [ExtLayout, slice]
  case dname =>
    simp only [extensionLayout, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [ExtLayout, slice]
  case tsig =>
    simp only [extensionLayout, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [ExtLayout, slice]
  case srv =>
    simp only [extensionLayout, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨slice_length msg (by omega), rfl⟩
  case svcb =>
    simp only [extensionLayout, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨slice_length msg (by omega), rfl⟩
  case key =>
    simp only [extensionLayout, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨slice_length msg (by omega), rfl⟩
  case ds =>
    simp only [extensionLayout, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨slice_length msg (by omega), rfl⟩
  case caa =>
    simp only [extensionLayout] at h
    split at h
    · cases h
    · rename_i hc
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hlen : (slice msg s (2 + octet msg (s + 1))).length = 2 + octet msg (s + 1) :=
        slice_length msg (by omega)
      have ho : octet (slice msg s (2 + octet msg (s + 1))) 1 = octet msg (s + 1) := by
        rw [octet_slice (by omega) (by omega)]
      simp only [ExtLayout]
      refine ⟨by rw [hlen]; omega, by rw [ho]; omega, by rw [hlen, ho], trivial⟩
  case a6 =>
    simp only [extensionLayout] at h
    split at h
    · cases h
    · rename_i hc
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hlen : (slice msg s (1 + (128 - octet msg s + 7) / 8)).length =
          1 + (128 - octet msg s + 7) / 8 := slice_length msg (by omega)
      have ho : octet (slice msg s (1 + (128 - octet msg s + 7) / 8)) 0 = octet msg s := by
        rw [octet_slice (by omega) (by omega)]
        simp
      simp only [ExtLayout]
      refine ⟨?_, by rw [ho]; omega, by rw [hlen, ho], by rw [ho]⟩
      intro hnil
      have := congrArg List.length hnil
      rw [hlen] at this
      simp at this
  case naptr =>
    simp only [extensionLayout] at h
    split at h
    · cases h
    · rename_i hc4
      rcases hd1 : decodeCharString msg e (s + 4) with err | ⟨x1, p1⟩
      · simp [hd1, bind, Except.bind] at h
      rcases hd2 : decodeCharString msg e p1 with err | ⟨x2, p2⟩
      · simp [hd1, hd2, bind, Except.bind] at h
      rcases hd3 : decodeCharString msg e p2 with err | ⟨x3, p3⟩
      · simp [hd1, hd2, hd3, bind, Except.bind] at h
      simp [hd1, hd2, hd3, bind, Except.bind] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨l1, b1, c1, f1⟩ := decodeCharString_spec hlim hd1
      obtain ⟨l2, b2, c2, f2⟩ := decodeCharString_spec hlim hd2
      obtain ⟨l3, b3, c3, f3⟩ := decodeCharString_spec hlim hd3
      have hsplit : slice msg s (p3 - s) = slice msg s (s + 4 - s) ++ slice msg (s + 4) (p3 - (s + 4)) :=
        slice_append_split msg (by omega) (by omega)
      have hsplit2 : slice msg (s + 4) (p3 - (s + 4)) =
          slice msg (s + 4) (p1 - (s + 4)) ++ slice msg p1 (p3 - p1) :=
        slice_append_split msg (by omega) (by omega)
      have hsplit3 : slice msg p1 (p3 - p1) = slice msg p1 (p2 - p1) ++ slice msg p2 (p3 - p2) :=
        slice_append_split msg (by omega) (by omega)
      simp only [ExtLayout]
      refine ⟨slice msg s 4, x1, x2, x3, slice_length msg (by omega), l1, l2, l3, ?_, trivial⟩
      rw [hsplit, hsplit2, hsplit3, show s + 4 - s = 4 by omega, f1, f2, f3]
      simp [List.append_assoc]
  all_goals simp [extensionLayout] at h

theorem fits_fields (fmt : RDataFormat) (f : Bytes) (ns : List Name) (t' : Bytes) :
    RData.Fits fmt (.fields f ns t') = ExtFits fmt f ns t' := by
  cases fmt <;> rfl

/-- The tail of an NXT (RFC 2535 5.2): octets after the names, checked when
the first octet is below 128. -/
theorem tail_nxt (msg : Bytes) {p e : Nat} (hlim : e ≤ msg.length) (hpe : p ≤ e) (hne : ¬ p = e)
    (hc : octet msg p < 128 → ¬ (e - p < 4 ∨ e - p > 16 ∨ octet msg (e - 1) = 0 ∨
      octet msg (p + 3) / 2 % 2 ≠ 1)) :
    ExtTail .nxt f (slice msg p (e - p)) := by
  have hlt : (slice msg p (e - p)).length = e - p := slice_length msg (by omega)
  refine ⟨fun h0 => ?_, fun h128 => ?_⟩
  · have h1 := congrArg List.length h0
    rw [hlt] at h1
    simp only [List.length_nil] at h1
    omega
  · have o0 : octet (slice msg p (e - p)) 0 = octet msg p := by
      have := octet_slice (B := msg) (p := p) (n := e - p) (i := 0) (by omega) (by omega)
      simpa using this
    rw [o0] at h128
    have hn := hc h128
    have o3 : octet (slice msg p (e - p)) 3 = octet msg (p + 3) :=
      octet_slice (B := msg) (p := p) (n := e - p) (i := 3) (by omega) (by omega)
    have o1 : octet (slice msg p (e - p)) (e - p - 1) = octet msg (e - 1) := by
      have := octet_slice (B := msg) (p := p) (n := e - p) (i := e - p - 1) (by omega) (by omega)
      rw [show p + (e - p - 1) = e - 1 by omega] at this
      exact this
    refine ⟨by rw [hlt]; omega, by rw [hlt]; omega, ?_, ?_⟩
    · rw [hlt, o1]; omega
    · rw [o3]; omega

/-- The tail of an NSEC (RFC 4034 4.1.2): nonempty, its type bit maps read. -/
theorem tail_nsec (msg : Bytes) {p e : Nat} (hlim : e ≤ msg.length) (hpe : p ≤ e) (hne : ¬ p = e)
    (htb : typeBitmaps msg e p = true) :
    ExtTail .nsec f (slice msg p (e - p)) := by
  have hlt : (slice msg p (e - p)).length = e - p := slice_length msg (by omega)
  have tb := typeBitmaps_in (at_slice_self msg p (e - p)) _ 0 (Nat.sub_zero _) none
  rw [hlt, show p + (e - p) = e by omega, Nat.add_zero] at tb
  refine ⟨fun h0 => ?_, ?_⟩
  · have h1 := congrArg List.length h0
    rw [hlt] at h1
    simp only [List.length_nil] at h1
    omega
  · rw [hlt, ← tb]
    exact htb

/-- The tail of an SVCB (RFC 9460 2.2): the SvcParams read. -/
theorem tail_svcb (msg : Bytes) {p e : Nat} (hlim : e ≤ msg.length) (hpe : p ≤ e)
    (hsv : svcParams msg e p = true) :
    ExtTail .svcb f (slice msg p (e - p)) := by
  have hlt : (slice msg p (e - p)).length = e - p := slice_length msg (by omega)
  have sv := svcParams_in (at_slice_self msg p (e - p)) _ 0 (Nat.sub_zero _) none
  rw [hlt, show p + (e - p) = e by omega, Nat.add_zero] at sv
  simp only [ExtTail]
  rw [hlt, ← sv]
  exact hsv

/-- The tail of a TSIG (RFC 8945 4.2): the MAC and Other Data lengths add up
to the end of the RDATA. -/
theorem tail_tsig (msg : Bytes) {p e : Nat} (hlim : e ≤ msg.length) (h10 : p + 10 ≤ e)
    (h6 : p + 10 + be16 msg (p + 8) + 6 ≤ e)
    (hx : p + 10 + be16 msg (p + 8) + 6 + be16 msg (p + 10 + be16 msg (p + 8) + 4) = e) :
    ExtTail .tsig f (slice msg p (e - p)) := by
  have hlt : (slice msg p (e - p)).length = e - p := slice_length msg (by omega)
  have hat := at_slice_self msg p (e - p)
  have b8 : be16 msg (p + 8) = be16 (slice msg p (e - p)) 8 :=
    at_be16_in hat (by rw [hlt]; omega)
  have b4 : be16 msg (p + 10 + be16 msg (p + 8) + 4) =
      be16 (slice msg p (e - p)) (10 + be16 (slice msg p (e - p)) 8 + 4) := by
    rw [b8, show p + 10 + be16 (slice msg p (e - p)) 8 + 4 =
      p + (10 + be16 (slice msg p (e - p)) 8 + 4) by omega]
    exact at_be16_in hat (by rw [hlt]; omega)
  rw [b4] at hx
  rw [b8] at h6 hx
  simp only [ExtTail]
  rw [hlt]
  omega

theorem decodeExtension_fits (msg : Bytes) (legacy : Bool) (fmt : RDataFormat) {s e : Nat}
    {rd : RData} {t : Table} (hlim : e ≤ msg.length)
    (h : decodeExtension msg legacy [] fmt s e = .ok (rd, t)) : RData.Fits fmt rd := by
  unfold decodeExtension at h
  rcases hL : extensionLayout msg fmt s e with err | ⟨k, c⟩
  · simp [hL, bind, Except.bind] at h
  simp only [hL, bind, Except.bind] at h
  split at h
  · cases h
  rename_i hk
  rcases hN : decodeRDataNames msg (legacy && fmt.legacy) e c (s + k) [] with err | ⟨names, p, tbl⟩
  · simp [hN] at h
  have hnames := decodeRDataNames_valid msg (legacy && fmt.legacy) hlim c (s + k) tableValid_nil hN
  have hpe := decodeRDataNames_le msg (legacy && fmt.legacy) (e := e) c (s + k) (by omega) hN
  have hlay := extensionLayout_layout (k := k) (c := c) hlim (by omega) hL
  have hlen : names.length = c := hnames.2.1
  rw [← hlen] at hlay
  rw [hN] at h
  have hl' : (slice msg s k).length = k := slice_length msg (by omega)
  cases fmt
  case rp =>
    simp only [expectEnd] at h
    have hp : p = e := by
      by_cases hne : p = e
      · exact hne
      · simp [hne] at h
    simp only [hp, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rw [fits_fields]
    exact ⟨hnames.1, hlay, by simp [ExtTail, slice]⟩
  case afsdb =>
    simp only [expectEnd] at h
    have hp : p = e := by
      by_cases hne : p = e
      · exact hne
      · simp [hne] at h
    simp only [hp, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rw [fits_fields]
    exact ⟨hnames.1, hlay, by simp [ExtTail, slice]⟩
  case rt =>
    simp only [expectEnd] at h
    have hp : p = e := by
      by_cases hne : p = e
      · exact hne
      · simp [hne] at h
    simp only [hp, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rw [fits_fields]
    exact ⟨hnames.1, hlay, by simp [ExtTail, slice]⟩
  case kx =>
    simp only [expectEnd] at h
    have hp : p = e := by
      by_cases hne : p = e
      · exact hne
      · simp [hne] at h
    simp only [hp, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rw [fits_fields]
    exact ⟨hnames.1, hlay, by simp [ExtTail, slice]⟩
  case px =>
    simp only [expectEnd] at h
    have hp : p = e := by
      by_cases hne : p = e
      · exact hne
      · simp [hne] at h
    simp only [hp, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rw [fits_fields]
    exact ⟨hnames.1, hlay, by simp [ExtTail, slice]⟩
  case srv =>
    simp only [expectEnd] at h
    have hp : p = e := by
      by_cases hne : p = e
      · exact hne
      · simp [hne] at h
    simp only [hp, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rw [fits_fields]
    exact ⟨hnames.1, hlay, by simp [ExtTail, slice]⟩
  case dname =>
    simp only [expectEnd] at h
    have hp : p = e := by
      by_cases hne : p = e
      · exact hne
      · simp [hne] at h
    simp only [hp, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rw [fits_fields]
    exact ⟨hnames.1, hlay, by simp [ExtTail, slice]⟩
  case a6 =>
    simp only [expectEnd] at h
    have hp : p = e := by
      by_cases hne : p = e
      · exact hne
      · simp [hne] at h
    simp only [hp, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rw [fits_fields]
    exact ⟨hnames.1, hlay, by simp [ExtTail, slice]⟩
  case naptr =>
    simp only [expectEnd] at h
    have hp : p = e := by
      by_cases hne : p = e
      · exact hne
      · simp [hne] at h
    simp only [hp, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rw [fits_fields]
    exact ⟨hnames.1, hlay, by simp [ExtTail, slice]⟩
  case sig =>
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rw [fits_fields]
    exact ⟨hnames.1, hlay, trivial⟩
  case rrsig =>
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rw [fits_fields]
    exact ⟨hnames.1, hlay, trivial⟩
  case key =>
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rw [fits_fields]
    exact ⟨hnames.1, hlay, trivial⟩
  case ds =>
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rw [fits_fields]
    exact ⟨hnames.1, hlay, trivial⟩
  case nxt =>
    dsimp only at h
    split at h
    · simp at h
    · rename_i hne
      split at h
      · rename_i hlo
        split at h
        · simp at h
        · rename_i hc
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          rw [fits_fields]
          exact ⟨hnames.1, hlay, tail_nxt msg hlim hpe hne (fun _ => hc)⟩
      · rename_i hhi
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        rw [fits_fields]
        exact ⟨hnames.1, hlay, tail_nxt msg hlim hpe hne (fun h128 => absurd h128 hhi)⟩
  case nsec =>
    dsimp only at h
    split at h
    · simp at h
    · rename_i hc
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      rw [fits_fields]
      have hne : ¬ p = e := fun hh => hc (Or.inl hh)
      have htb : typeBitmaps msg e p = true := by
        revert hc
        cases typeBitmaps msg e p <;> simp
      exact ⟨hnames.1, hlay, tail_nsec msg hlim hpe hne htb⟩
  case svcb =>
    dsimp only at h
    split at h
    · simp at h
    · rename_i hc
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      rw [fits_fields]
      have hsv : svcParams msg e p = true := by
        revert hc
        cases svcParams msg e p <;> simp
      exact ⟨hnames.1, hlay, tail_svcb msg hlim hpe hsv⟩
  case tsig =>
    dsimp only at h
    split at h
    · simp at h
    · rename_i h10
      split at h
      · simp at h
      · rename_i h6
        simp only [expectEnd] at h
        have hx : p + 10 + be16 msg (p + 8) + 6 + be16 msg (p + 10 + be16 msg (p + 8) + 4) = e := by
          by_cases hne : p + 10 + be16 msg (p + 8) + 6 + be16 msg (p + 10 + be16 msg (p + 8) + 4) = e
          · exact hne
          · simp [hne] at h
        simp only [hx, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        rw [fits_fields]
        exact ⟨hnames.1, hlay, tail_tsig msg hlim (by omega) (by omega) hx⟩
  case caa =>
    dsimp only at h
    split at h
    · simp at h
    · rename_i hc
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      rw [fits_fields]
      have hk2 : 2 ≤ k := by
        have h1 := hlay
        simp only [ExtLayout] at h1
        rw [hl'] at h1
        exact h1.1
      have hs := at_slice_in (at_slice_self msg s k) (i := 2) (k := k - 2) (by rw [hl']; omega)
      refine ⟨hnames.1, hlay, ?_⟩
      simp only [ExtTail]
      rw [hl', ← hs]
      have key : ∀ b : Bool, ¬ ((!b) = true) → b = true := by
        intro b hb
        cases b <;> simp_all
      exact key _ hc
  all_goals simp [extensionLayout] at hL

end DnsEncFlatRData
