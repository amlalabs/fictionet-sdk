import FictionetProtoDns
import Library
import Dns.Facts.ProtoSpec
import Dns.Facts.Wire
import DnsName
import DnsTail

/-! # Character-strings: TXT and HINFO RDATA against the RFC spec

TXT RDATA is one or more character-strings and HINFO RDATA exactly two
(RFC 1035 3.3.2, 3.3.14): a length octet, then that many octets, filling
RDATA. The reader checks them with `DataRule::Characters`, one octet at a
time through `DataRule::byte`, and at the end of RDATA with
`DataRule::finish`; the spec reads them with `Dns.decodeCharStrings`
(TXT) and `Dns.decodeCharString` twice then `Dns.expectEnd` (HINFO), inside
`Dns.decodeRData`.

* `txt_rfc`: wherever the RDATA sits in the message, the rule
  `DataRule::new(16, class, ..)` gives, fed the RDATA octets, accepts
  exactly when the spec's `decodeRData` decodes them as TXT.
* `hinfo_rfc`: the same for type 13, HINFO. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsChars

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)

abbrev St := dns_message.DataRule × Std.Array U8 16384#usize × Std.Array (U16 × U8) 128#usize × Usize

/-- One RDATA octet: `DataRule::byte` at the next offset. -/
def step (st : St) (b : U8) : Result St := do
  let (r, L, B) ← dns_message.DataRule.byte st.1 b st.2.2.2 st.2.1 st.2.2.1
  let o ← st.2.2.2 + 1#usize
  ok (r, L, B, o)

theorem byte_failed (e : dns_message.Error) (b : U8) (off : Usize)
    (L : Std.Array U8 16384#usize) (B : Std.Array (U16 × U8) 128#usize) :
    dns_message.DataRule.byte (.Failed e) b off L B = ok (.Failed e, L, B) := by
  simp [dns_message.DataRule.byte]

/-- A character-string octet. -/
theorem byte_chars (left : U8) (count : Usize) (pair : Bool) (b : U8) (off : Usize)
    (L : Std.Array U8 16384#usize) (B : Std.Array (U16 × U8) 128#usize)
    (hc : count.val + 1 ≤ Usize.max) :
    ∃ c1 : Usize, c1.val = count.val + 1 ∧
      dns_message.DataRule.byte (.Characters left count pair) b off L B =
        ok (if left.val ≠ 0 then .Characters (core.num.U8.saturating_sub left 1#u8) count pair
          else if pair = true ∧ 2 < count.val + 1 then .Failed .Rdata
          else .Characters b c1 pair, L, B) := by
  obtain ⟨c1, hc1, hc1v⟩ := DnsName.usize_add_some count 1#usize (by simpa using hc)
  refine ⟨c1, by simpa using hc1v, ?_⟩
  by_cases hl : left = 0#u8
  · have hl' : left.val = 0 := by rw [hl]; rfl
    subst hl
    simp only [dns_message.DataRule.byte, dns_message.DataRule.advance_byte,
      dns_message.DataRule.plain_byte, bind_ok, lift, hc1, core.option.Option.ok_or,
      Library.result_branch_ok]
    cases pair
    · simp
    · by_cases h2 : 2 < count.val + 1
      · have : c1 > 2#usize := by rw [GT.gt, UScalar.lt_equiv]; simp at hc1v ⊢; omega
        simp [this, h2]
      · have : ¬ c1 > 2#usize := by rw [GT.gt, UScalar.lt_equiv]; simp at hc1v ⊢; omega
        simp [this, h2]
  · have hl' : left.val ≠ 0 := fun h => hl (UScalar.eq_of_val_eq (by rw [h]; rfl))
    simp [dns_message.DataRule.byte, dns_message.DataRule.advance_byte,
      dns_message.DataRule.plain_byte, bind_ok, lift, hl, hl']

theorem finish_chars (left : U8) (count : Usize) (pair : Bool) :
    dns_message.DataRule.finish (.Characters left count pair) = ok (
      if left.val ≠ 0 then .Err .Rdata
      else if pair = true then (if count.val = 2 then .Ok () else .Err .Rdata)
      else if 0 < count.val then .Ok () else .Err .Rdata) := by
  by_cases hl : left = 0#u8
  · have hl' : left.val = 0 := by rw [hl]; rfl
    subst hl
    cases pair
    · by_cases h0 : 0 < count.val
      · have : count > 0#usize := by rw [GT.gt, UScalar.lt_equiv]; simpa using h0
        simp [dns_message.DataRule.finish, this, h0]
      · have : ¬ count > 0#usize := by rw [GT.gt, UScalar.lt_equiv]; simpa using h0
        simp [dns_message.DataRule.finish, this, h0]
    · by_cases h2 : count.val = 2
      · have : count = 2#usize := UScalar.eq_of_val_eq (by simpa using h2)
        simp [dns_message.DataRule.finish, this]
      · have : ¬ count = 2#usize := fun h => h2 (by rw [h]; rfl)
        simp [dns_message.DataRule.finish, this, h2]
  · have hl' : left.val ≠ 0 := fun h => hl (UScalar.eq_of_val_eq (by rw [h]; rfl))
    simp [dns_message.DataRule.finish, hl, hl']

theorem step_eq (r : dns_message.DataRule) (b : U8) (off : Usize)
    (L : Std.Array U8 16384#usize) (B : Std.Array (U16 × U8) 128#usize) (r' : dns_message.DataRule)
    (h : dns_message.DataRule.byte r b off L B = ok (r', L, B)) (ho : off.val + 1 ≤ Usize.max) :
    ∃ o' : Usize, o'.val = off.val + 1 ∧ step (r, L, B, off) b = ok (r', L, B, o') := by
  obtain ⟨o', ho', hv⟩ := DnsName.usize_succ off ho
  exact ⟨o', hv, by simp [step, h, ho', bind_ok]⟩

theorem fold_failed (e : dns_message.Error) (L : Std.Array U8 16384#usize)
    (B : Std.Array (U16 × U8) 128#usize) :
    ∀ (l : List U8) (off : Usize), off.val + l.length ≤ Usize.max →
      ∃ o', List.foldlM step (.Failed e, L, B, off) l = ok (.Failed e, L, B, o') := by
  intro l
  induction l with
  | nil => intro off _; exact ⟨off, rfl⟩
  | cons b l ih =>
    intro off ho
    obtain ⟨o1, ho1, hs⟩ := step_eq _ b off L B _ (byte_failed e b off L B) (by simp at ho; omega)
    obtain ⟨o', h⟩ := ih o1 (by simp at ho; omega)
    exact ⟨o', by rw [List.foldlM_cons, hs, bind_tc_ok, h]⟩

/-- The octets of one character-string, after its length octet. -/
theorem chars_payload (count : Usize) (pair : Bool) (L : Std.Array U8 16384#usize)
    (B : Std.Array (U16 × U8) 128#usize) (hc : count.val + 1 ≤ Usize.max) :
    ∀ (l : List U8) (left : U8) (off : Usize), l.length ≤ left.val →
      off.val + l.length ≤ Usize.max →
      ∃ (left' : U8) (o' : Usize), left'.val = left.val - l.length ∧
        List.foldlM step (.Characters left count pair, L, B, off) l =
          ok (.Characters left' count pair, L, B, o') ∧ o'.val = off.val + l.length := by
  intro l
  induction l with
  | nil => intro left off _ _; exact ⟨left, off, by simp, rfl, by simp⟩
  | cons b l ih =>
    intro left off hl ho
    obtain ⟨c1, -, hb⟩ := byte_chars left count pair b off L B hc
    have hl0 : left.val ≠ 0 := by simp at hl; omega
    rw [ite_eq_left hl0] at hb
    obtain ⟨o1, ho1, hs⟩ := step_eq _ b off L B _ hb (by simp at ho; omega)
    have hsub : (core.num.U8.saturating_sub left 1#u8).val = left.val - 1 := by
      rw [DnsName.u8_sat_sub_val]; rfl
    obtain ⟨left', o', hlv, hf, hov⟩ := ih (core.num.U8.saturating_sub left 1#u8) o1
      (by rw [hsub]; simp at hl; omega) (by simp at ho; omega)
    refine ⟨left', o', by rw [hlv, hsub]; simp; omega, by rw [List.foldlM_cons, hs, bind_tc_ok, hf],
      by rw [hov, ho1]; simp; omega⟩

theorem get_cons (x : List U8) (q : Nat) (h : q < x.length) :
    x.drop q = x[q]! :: x.drop (q + 1) := by
  rw [List.drop_eq_getElem_cons h, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-- What the character-strings of `x` from `q` count to, as the reader's
finish checks it: exactly two for HINFO, at least one for TXT. -/
def Counted (pair : Bool) (k : Nat) (strs : List Dns.Bytes) : Prop :=
  if pair = true then k + strs.length = 2 else 0 < k + strs.length

theorem chars_from (x : List U8) (pair : Bool) (L : Std.Array U8 16384#usize)
    (B : Std.Array (U16 × U8) 128#usize) : ∀ (n q : Nat) (k off : Usize),
    x.length - q = n → q ≤ x.length → k.val + (x.length - q) + 1 ≤ Usize.max →
    off.val + (x.length - q) ≤ Usize.max → (pair = true → k.val ≤ 2) →
    ∃ st : St, List.foldlM step (.Characters 0#u8 k pair, L, B, off) (x.drop q) = ok st ∧
      (dns_message.DataRule.finish st.1 = ok (.Ok ()) ↔
        ∃ strs, Dns.decodeCharStrings wire(x) x.length q = .ok strs ∧ Counted pair k.val strs) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro q k off hn hqx hk ho hp
  by_cases hq : q < x.length
  · obtain ⟨w, hw⟩ : ∃ w, x[q]! = w := ⟨_, rfl⟩
    rw [get_cons x q hq, Dns.decodeCharStrings]
    simp only [List.length_map, hq, ↓reduceDIte]
    rw [DnsName.octet_wire x q hq, hw]
    obtain ⟨c1, hc1v, hb⟩ := byte_chars 0#u8 k pair w off L B (by omega)
    rw [ite_eq_right (by decide)] at hb
    by_cases hover : pair = true ∧ 2 < k.val + 1
    · rw [ite_eq_left hover] at hb
      obtain ⟨o1, ho1, hs⟩ := step_eq _ _ off L B _ hb (by omega)
      obtain ⟨o', hf⟩ := fold_failed .Rdata L B (x.drop (q + 1)) o1 (by simp; omega)
      refine ⟨_, by rw [List.foldlM_cons, hs, bind_tc_ok, hf], ?_⟩
      simp only [dns_message.DataRule.finish]
      simp only [ok.injEq, reduceCtorEq, false_iff, not_exists, not_and]
      intro strs hstrs
      split at hstrs
      · split at hstrs
        · simp only [Except.ok.injEq] at hstrs
          subst hstrs
          simp [Counted, hover.1]; omega
        · simp at hstrs
      · simp at hstrs
    · rw [ite_eq_right hover] at hb
      obtain ⟨o1, ho1, hs⟩ := step_eq _ _ off L B _ hb (by omega)
      rw [List.foldlM_cons, hs, bind_tc_ok]
      have hc1 : c1.val + 1 ≤ Usize.max := by omega
      by_cases hfit : q + 1 + w.val ≤ x.length
      · rw [ite_eq_left hfit]
        have hlenT : ((x.drop (q + 1)).take w.val).length = w.val := by simp; omega
        rw [show x.drop (q + 1) = (x.drop (q + 1)).take w.val ++ x.drop (q + 1 + w.val) by
          rw [← List.take_append_drop w.val (x.drop (q + 1)), List.drop_drop]; simp]
        obtain ⟨left', o2, hlv, hpay, ho2⟩ := chars_payload c1 pair L B hc1
          ((x.drop (q + 1)).take w.val) w o1 (by rw [hlenT]) (by rw [hlenT]; omega)
        have hl0 : left' = 0#u8 := UScalar.eq_of_val_eq (by rw [hlv, hlenT]; simp)
        subst hl0
        rw [List.foldlM_append, hpay, bind_tc_ok]
        obtain ⟨st, hfold, hacc⟩ := ih (x.length - (q + 1 + w.val)) (by omega)
          (q + 1 + w.val) c1 o2 rfl hfit (by omega) (by rw [ho2, hlenT]; omega)
          (fun hpt => by simp [hpt] at hover; omega)
        refine ⟨st, hfold, ?_⟩
        rw [hacc]
        constructor
        · rintro ⟨strs, hstrs, hc⟩
          refine ⟨_, by rw [hstrs], ?_⟩
          simp only [Counted, List.length_cons] at hc ⊢
          rw [hc1v] at hc
          split <;> split at hc <;> omega
        · rintro ⟨strs, hstrs, hc⟩
          split at hstrs
          · rename_i rest hrest
            simp only [Except.ok.injEq] at hstrs
            subst hstrs
            refine ⟨rest, hrest, ?_⟩
            simp only [Counted, List.length_cons] at hc ⊢
            rw [hc1v]
            split <;> split at hc <;> omega
          · simp at hstrs
      · rw [ite_eq_right hfit]
        have hlenD : (x.drop (q + 1)).length = x.length - (q + 1) := by simp
        obtain ⟨left', o2, hlv, hpay, -⟩ := chars_payload c1 pair L B hc1
          (x.drop (q + 1)) w o1 (by rw [hlenD]; omega) (by rw [hlenD]; omega)
        refine ⟨_, hpay, ?_⟩
        rw [finish_chars, ite_eq_left (by rw [hlv, hlenD]; omega)]
        simp
  · have hqe : q = x.length := by omega
    subst hqe
    refine ⟨_, by rw [List.drop_length]; rfl, ?_⟩
    rw [finish_chars, Dns.decodeCharStrings]
    simp only [List.length_map, lt_irrefl, ↓reduceDIte]
    cases pair <;> simp [Counted]

/-- A string in front of what the rest decodes to. -/
def consR (x : Dns.Bytes) (r : Except Dns.DecodeError (List Dns.Bytes)) :
    Except Dns.DecodeError (List Dns.Bytes) :=
  match r with
  | .ok rest => .ok (x :: rest)
  | .error err => .error err

theorem cons_ok (x : Dns.Bytes) (r : Except Dns.DecodeError (List Dns.Bytes)) (strs : List Dns.Bytes)
    (h : consR x r = .ok strs) : ∃ rest, r = .ok rest ∧ strs = x :: rest := by
  cases r with
  | error err => simp [consR] at h
  | ok rest => simp only [consR, Except.ok.injEq] at h; exact ⟨rest, rfl, h.symm⟩

/-- `decodeCharStrings`, one step written out. -/
theorem dcs_eq (M : Dns.Bytes) (e q : Nat) :
    Dns.decodeCharStrings M e q =
      if q < e then
        (if q + 1 + Dns.octet M q ≤ e then
          consR (Dns.slice M (q + 1) (Dns.octet M q)) (Dns.decodeCharStrings M e (q + 1 + Dns.octet M q))
        else .error .characterStringPastEnd)
      else .ok [] := by
  rw [Dns.decodeCharStrings]
  by_cases hq : q < e
  · simp only [hq, ↓reduceDIte, ↓reduceIte]
    rfl
  · simp only [hq, ↓reduceDIte, ↓reduceIte]

/-- `decodeCharStrings` reads nothing outside its range. -/
theorem dcs_in {msg : Dns.Bytes} {s : Nat} {y : Dns.Bytes} (h : Dns.Wire.At msg s y) :
    ∀ (n q : Nat), y.length - q = n →
    Dns.decodeCharStrings msg (s + y.length) (s + q) = Dns.decodeCharStrings y y.length q := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro q hn
    conv_lhs => rw [dcs_eq]
    conv_rhs => rw [dcs_eq]
    by_cases hq : q < y.length
    · rw [ite_eq_left (by omega), ite_eq_left hq]
      have o0 : Dns.octet msg (s + q) = Dns.octet y q := Dns.Wire.at_octet_in h hq
      rw [o0]
      by_cases hc : q + 1 + Dns.octet y q ≤ y.length
      · rw [ite_eq_left (by omega), ite_eq_left hc,
          show s + q + 1 + Dns.octet y q = s + (q + 1 + Dns.octet y q) by omega,
          ih _ (by omega) _ rfl, show s + q + 1 = s + (q + 1) by omega,
          Dns.Wire.at_slice_in h (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_right hc]
    · rw [ite_eq_right (by omega), ite_eq_right hq]

/-- Exactly two character-strings filling a range: the spec's HINFO reading
(two `decodeCharString`s, then `expectEnd`). -/
theorem two_strings (M : Dns.Bytes) (e q : Nat) :
    (∃ strs, Dns.decodeCharStrings M e q = .ok strs ∧ strs.length = 2) ↔
      ∃ a p b p', Dns.decodeCharString M e q = .ok (a, p) ∧
        Dns.decodeCharString M e p = .ok (b, p') ∧ Dns.expectEnd p' e = .ok () := by
  have hcs : ∀ r, Dns.decodeCharString M e r = if r < e ∧ r + 1 + Dns.octet M r ≤ e then
      .ok (Dns.slice M (r + 1) (Dns.octet M r), r + 1 + Dns.octet M r)
      else .error .characterStringPastEnd := fun r => rfl
  have hee : ∀ p, Dns.expectEnd p e = .ok () ↔ p = e := by
    intro p; simp only [Dns.expectEnd]; split <;> simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  have nil_end : ∀ r, Dns.decodeCharStrings M e r = .ok [] → ¬ r < e := by
    intro r h hr
    rw [dcs_eq, ite_eq_left hr] at h
    split at h
    · obtain ⟨rest, -, hrest⟩ := cons_ok _ _ _ h; simp at hrest
    · simp at h
  constructor
  · rintro ⟨strs, h, hl⟩
    rw [dcs_eq] at h
    by_cases h1 : q < e
    · rw [ite_eq_left h1] at h
      by_cases h2 : q + 1 + Dns.octet M q ≤ e
      · rw [ite_eq_left h2] at h
        obtain ⟨rest, hrest, rfl⟩ := cons_ok _ _ _ h
        simp only [List.length_cons] at hl
        rw [dcs_eq] at hrest
        by_cases h3 : q + 1 + Dns.octet M q < e
        · rw [ite_eq_left h3] at hrest
          by_cases h4 : q + 1 + Dns.octet M q + 1 + Dns.octet M (q + 1 + Dns.octet M q) ≤ e
          · rw [ite_eq_left h4] at hrest
            obtain ⟨rest', hrest', rfl⟩ := cons_ok _ _ _ hrest
            simp only [List.length_cons] at hl
            have hnil : rest' = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hnil
            have hend := nil_end _ hrest'
            refine ⟨Dns.slice M (q + 1) (Dns.octet M q), q + 1 + Dns.octet M q,
              Dns.slice M (q + 1 + Dns.octet M q + 1) (Dns.octet M (q + 1 + Dns.octet M q)),
              q + 1 + Dns.octet M q + 1 + Dns.octet M (q + 1 + Dns.octet M q), ?_, ?_,
              (hee _).mpr (by omega)⟩
            · rw [hcs, ite_eq_left ⟨h1, h2⟩]
            · rw [hcs, ite_eq_left ⟨h3, h4⟩]
          · rw [ite_eq_right h4] at hrest; simp at hrest
        · rw [ite_eq_right h3] at hrest
          simp only [Except.ok.injEq] at hrest; subst hrest; simp at hl
      · rw [ite_eq_right h2] at h; simp at h
    · rw [ite_eq_right h1] at h; simp only [Except.ok.injEq] at h; subst h; simp at hl
  · rintro ⟨a, p, b, p', h1, h2, h3⟩
    rw [hee] at h3
    rw [hcs] at h1 h2
    by_cases c1 : q < e ∧ q + 1 + Dns.octet M q ≤ e
    · rw [ite_eq_left c1] at h1
      simp only [Except.ok.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      by_cases c2 : q + 1 + Dns.octet M q < e ∧
          q + 1 + Dns.octet M q + 1 + Dns.octet M (q + 1 + Dns.octet M q) ≤ e
      · rw [ite_eq_left c2] at h2
        simp only [Except.ok.injEq, Prod.mk.injEq] at h2
        obtain ⟨rfl, h2⟩ := h2
        refine ⟨[Dns.slice M (q + 1) (Dns.octet M q),
          Dns.slice M (q + 1 + Dns.octet M q + 1) (Dns.octet M (q + 1 + Dns.octet M q))], ?_, rfl⟩
        rw [dcs_eq, ite_eq_left c1.1, ite_eq_left c1.2, dcs_eq, ite_eq_left c2.1,
          ite_eq_left c2.2, dcs_eq, ite_eq_right (by omega)]
        rfl
      · rw [ite_eq_right c2] at h2; simp at h2
    · rw [ite_eq_right c1] at h1; simp at h1

theorem new_chars (kind cls : U16) (len start : Usize) (hk : kind = 16#u16 ∨ kind = 13#u16) :
    dns_message.DataRule.new kind cls len start =
      ok (.Ok (.Characters 0#u8 0#usize (decide (kind = 13#u16)))) := by
  have h41 : ¬ kind = 41#u16 := by rcases hk with rfl | rfl <;> decide
  unfold dns_message.DataRule.new
  simp only [h41, ↓reduceIte]
  split
  · simp
  · simp
  · rename_i h13 h16
    exfalso
    rcases hk with rfl | rfl
    · exact h16 rfl
    · exact h13 rfl

theorem fmt_txt (c : Nat) : Dns.rdataFormat 16 c = .txt := by
  simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf,
    Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr,
    Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo, Dns.RRType.minfo,
    Dns.RRType.mx, Dns.RRType.txt]

theorem fmt_hinfo (c : Nat) : Dns.rdataFormat 13 c = .hinfo := by
  simp [Dns.rdataFormat, Dns.RRType.a, Dns.RRType.ns, Dns.RRType.md, Dns.RRType.mf,
    Dns.RRType.cname, Dns.RRType.soa, Dns.RRType.mb, Dns.RRType.mg, Dns.RRType.mr,
    Dns.RRType.null, Dns.RRType.wks, Dns.RRType.ptr, Dns.RRType.hinfo]

theorem rdata_txt (M : Dns.Bytes) (opq : Bool) (tbl : Dns.Table) (s e : Nat) :
    (∃ v, Dns.decodeRData M opq tbl .txt s e = .ok v) ↔
      s ≠ e ∧ ∃ strs, Dns.decodeCharStrings M e s = .ok strs := by
  simp only [Dns.decodeRData]
  by_cases h : s = e
  · simp [h, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind]
  · simp only [h, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    cases Dns.decodeCharStrings M e s <;> simp [Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem rdata_hinfo (M : Dns.Bytes) (opq : Bool) (tbl : Dns.Table) (s e : Nat) :
    (∃ v, Dns.decodeRData M opq tbl .hinfo s e = .ok v) ↔
      ∃ a p b p', Dns.decodeCharString M e s = .ok (a, p) ∧
        Dns.decodeCharString M e p = .ok (b, p') ∧ Dns.expectEnd p' e = .ok () := by
  simp only [Dns.decodeRData]
  cases h1 : Dns.decodeCharString M e s with
  | error err => simp [Bind.bind, Except.bind]
  | ok r1 =>
    obtain ⟨a, p⟩ := r1
    cases h2 : Dns.decodeCharString M e p with
    | error err => simp [Bind.bind, Except.bind, h2]
    | ok r2 =>
      obtain ⟨b, p'⟩ := r2
      cases h3 : Dns.expectEnd p' e with
      | error err => simp [Bind.bind, Except.bind, h2, h3]
      | ok u => simp [Bind.bind, Except.bind, h2, h3, Pure.pure, Except.pure]

theorem step_eq_fun : step = fun (st : St) (b : U8) => (do
    let (r, L, B) ← dns_message.DataRule.byte st.1 b st.2.2.2 st.2.1 st.2.2.1
    let o ← st.2.2.2 + 1#usize
    ok (r, L, B, o) : Result St) := rfl

/-- **TXT RDATA: the reader's rule accepts what the spec's `decodeRData`
decodes** (RFC 1035 3.3.14: one or more character-strings). Wherever the
RDATA `x` sits in the message (`msg.drop s` starts with it), the rule
`DataRule::new(16, class, ..)` gives, fed the RDATA octets one at a time
through `DataRule::byte` at their offsets, then `DataRule::finish`,
accepts exactly when the spec decodes `[s, s + x.length)` as type 16. -/
theorem txt_rfc (x : List U8) (msg : Dns.Bytes) (s : Nat) (post : Dns.Bytes)
    (hm : msg.drop s = wire(x) ++ post) (cls : U16) (len start : Usize)
    (L : Std.Array U8 16384#usize) (B : Std.Array (U16 × U8) 128#usize) (opq : Bool)
    (tbl : Dns.Table) (hx : x.length + 1 ≤ Usize.max) (ho : start.val + x.length ≤ Usize.max) :
    ∃ rule, dns_message.DataRule.new 16#u16 cls len start = ok (.Ok rule) ∧
    ∃ st : dns_message.DataRule × Std.Array U8 16384#usize × Std.Array (U16 × U8) 128#usize ×
        Usize, List.foldlM
        (fun (st : dns_message.DataRule × Std.Array U8 16384#usize ×
            Std.Array (U16 × U8) 128#usize × Usize) (b : U8) => do
          let (r, L, B) ← dns_message.DataRule.byte st.1 b st.2.2.2 st.2.1 st.2.2.1
          let o ← st.2.2.2 + 1#usize
          ok (r, L, B, o))
        (rule, L, B, start) x = ok st ∧
      (dns_message.DataRule.finish st.1 = ok (.Ok ()) ↔
        ∃ v, Dns.decodeRData msg opq tbl (Dns.rdataFormat 16 cls.val) s (s + x.length) = .ok v) := by
  refine ⟨_, new_chars 16#u16 cls len start (Or.inl rfl), ?_⟩
  obtain ⟨st, hf, hacc⟩ := chars_from x false L B x.length 0 0#usize start (by simp) (by omega)
    (by simp; omega) (by simp; omega) (by simp)
  rw [List.drop_zero] at hf
  refine ⟨st, ?_, ?_⟩
  · rw [← step_eq_fun]; simpa using hf
  · have hin := dcs_in (msg := msg) (s := s) (y := wire(x)) ⟨post, hm⟩ _ 0 rfl
    simp only [List.length_map, Nat.add_zero] at hin
    rw [hacc, fmt_txt, rdata_txt, hin]
    simp only [Counted, Bool.false_eq_true, ↓reduceIte, show (0#usize : Usize).val = 0 from rfl,
      Nat.zero_add]
    constructor
    · rintro ⟨strs, h, hl⟩
      refine ⟨fun he => ?_, strs, h⟩
      have hx0 : x = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hx0
      rw [dcs_eq] at h
      simp at h
      subst h
      simp at hl
    · rintro ⟨hne, strs, h⟩
      refine ⟨strs, h, ?_⟩
      have hpos : 0 < x.length := by omega
      rw [dcs_eq] at h
      try simp only [List.length_map] at h
      rw [ite_eq_left hpos] at h
      split at h
      · obtain ⟨rest, -, rfl⟩ := cons_ok _ _ _ h; simp
      · simp at h

/-- **HINFO RDATA: the reader's rule accepts what the spec's `decodeRData`
decodes** (RFC 1035 3.3.2: CPU and OS, two character-strings filling
RDATA). As `txt_rfc`, for type 13. -/
theorem hinfo_rfc (x : List U8) (msg : Dns.Bytes) (s : Nat) (post : Dns.Bytes)
    (hm : msg.drop s = wire(x) ++ post) (cls : U16) (len start : Usize)
    (L : Std.Array U8 16384#usize) (B : Std.Array (U16 × U8) 128#usize) (opq : Bool)
    (tbl : Dns.Table) (hx : x.length + 1 ≤ Usize.max) (ho : start.val + x.length ≤ Usize.max) :
    ∃ rule, dns_message.DataRule.new 13#u16 cls len start = ok (.Ok rule) ∧
    ∃ st : dns_message.DataRule × Std.Array U8 16384#usize × Std.Array (U16 × U8) 128#usize ×
        Usize, List.foldlM
        (fun (st : dns_message.DataRule × Std.Array U8 16384#usize ×
            Std.Array (U16 × U8) 128#usize × Usize) (b : U8) => do
          let (r, L, B) ← dns_message.DataRule.byte st.1 b st.2.2.2 st.2.1 st.2.2.1
          let o ← st.2.2.2 + 1#usize
          ok (r, L, B, o))
        (rule, L, B, start) x = ok st ∧
      (dns_message.DataRule.finish st.1 = ok (.Ok ()) ↔
        ∃ v, Dns.decodeRData msg opq tbl (Dns.rdataFormat 13 cls.val) s (s + x.length) = .ok v) := by
  refine ⟨_, new_chars 13#u16 cls len start (Or.inr rfl), ?_⟩
  obtain ⟨st, hf, hacc⟩ := chars_from x true L B x.length 0 0#usize start (by simp) (by omega)
    (by simp; omega) (by simp; omega) (by simp)
  rw [List.drop_zero] at hf
  refine ⟨st, ?_, ?_⟩
  · rw [← step_eq_fun]; simpa using hf
  · rw [hacc, fmt_hinfo, rdata_hinfo, ← two_strings]
    have hin := dcs_in (msg := msg) (s := s) (y := wire(x)) ⟨post, hm⟩ _ 0 rfl
    simp only [List.length_map, Nat.add_zero] at hin
    rw [hin]
    simp [Counted]

def rdataLayoutSpec (kind cls : U16) : Option dns_message.DataLayout :=
  if kind = 2#u16 ∨ kind = 3#u16 ∨ kind = 4#u16 ∨ kind = 5#u16 ∨
      kind = 7#u16 ∨ kind = 8#u16 ∨ kind = 9#u16 ∨ kind = 12#u16 then
    some ⟨0#u8, 1#u8, .Fixed 0#u8, .Allowed⟩
  else if kind = 6#u16 then some ⟨0#u8, 2#u8, .Fixed 20#u8, .Allowed⟩
  else if kind = 14#u16 ∨ kind = 17#u16 then some ⟨0#u8, 2#u8, .Fixed 0#u8, .Allowed⟩
  else if kind = 15#u16 ∨ kind = 18#u16 ∨ kind = 21#u16 then some ⟨2#u8, 1#u8, .Fixed 0#u8, .Allowed⟩
  else if kind = 24#u16 then some ⟨18#u8, 1#u8, .Rest, .Allowed⟩
  else if kind = 25#u16 ∨ kind = 48#u16 ∨ kind = 60#u16 ∨ kind = 43#u16 ∨ kind = 59#u16 then
    some ⟨4#u8, 0#u8, .Rest, .Refused⟩
  else if kind = 26#u16 ∧ cls = 1#u16 then some ⟨2#u8, 2#u8, .Fixed 0#u8, .Allowed⟩
  else if kind = 30#u16 then some ⟨0#u8, 1#u8, .Nxt, .Allowed⟩
  else if kind = 33#u16 ∧ cls = 1#u16 then some ⟨6#u8, 1#u8, .Fixed 0#u8, .Allowed⟩
  else if kind = 36#u16 ∧ cls = 1#u16 then some ⟨2#u8, 1#u8, .Fixed 0#u8, .Refused⟩
  else if kind = 39#u16 then some ⟨0#u8, 1#u8, .Fixed 0#u8, .Refused⟩
  else if kind = 46#u16 then some ⟨18#u8, 1#u8, .Rest, .Refused⟩
  else if kind = 47#u16 then some ⟨0#u8, 1#u8, .Bitmaps, .Refused⟩
  else if (kind = 64#u16 ∨ kind = 65#u16) ∧ cls = 1#u16 then
    some ⟨2#u8, 1#u8, .SvcParams, .Refused⟩
  else if kind = 250#u16 then some ⟨0#u8, 1#u8, .Tsig, .Refused⟩
  else if kind = 257#u16 then some ⟨0#u8, 0#u8, .Caa, .Refused⟩
  else none

private theorem bind_congr {α β : Type} (x : Result α) {f g : α → Result β}
    (h : ∀ a, f a = g a) : (do let a ← x; f a) = (do let a ← x; g a) := by
  congr 1; funext a; exact h a

theorem rdata_layout_eq (kind cls : U16) :
    dns_message.rdata_layout kind cls = ok (rdataLayoutSpec kind cls) := by
  unfold dns_message.rdata_layout rdataLayoutSpec
  split
  all_goals try (simp (config := { decide := true }); done)
  all_goals try (split <;> [simp (config := { decide := true });
    (rename_i hcls; change cls ≠ 1#u16 at hcls; split <;> [exact absurd rfl hcls; simp (config := { decide := true }) [hcls]])]; done)
  rename_i h2 h3 h4 h5 h7 h8 h9 h12 h6 h14 h17 h15 h18 h21 h24 h25 h48 h60 h43 h59 h26 h30 h33 h36 h39 h46 h47
  change kind ≠ 2#u16 at h2; change kind ≠ 3#u16 at h3; change kind ≠ 4#u16 at h4; change kind ≠ 5#u16 at h5; change kind ≠ 7#u16 at h7; change kind ≠ 8#u16 at h8; change kind ≠ 9#u16 at h9; change kind ≠ 12#u16 at h12; change kind ≠ 6#u16 at h6
  change kind ≠ 14#u16 at h14; change kind ≠ 17#u16 at h17; change kind ≠ 15#u16 at h15; change kind ≠ 18#u16 at h18; change kind ≠ 21#u16 at h21; change kind ≠ 24#u16 at h24; change kind ≠ 25#u16 at h25; change kind ≠ 48#u16 at h48; change kind ≠ 60#u16 at h60
  change kind ≠ 43#u16 at h43; change kind ≠ 59#u16 at h59; change kind ≠ 26#u16 at h26; change kind ≠ 30#u16 at h30; change kind ≠ 33#u16 at h33; change kind ≠ 36#u16 at h36; change kind ≠ 39#u16 at h39; change kind ≠ 46#u16 at h46; change kind ≠ 47#u16 at h47
  split
  · split
    all_goals try (simp (config := { decide := true }); done)
    rename_i h64 h65; change kind ≠ 64#u16 at h64; change kind ≠ 65#u16 at h65
    split
    all_goals try (simp (config := { decide := true }); done)
    rename_i h250 h257; change kind ≠ 250#u16 at h250; change kind ≠ 257#u16 at h257
    simp only [h2, h3, h4, h5, h7, h8, h9, h12, h6, h14, h17, h15, h18, h21, h24,
      h25, h48, h60, h43, h59, h26, h30, h33, h36, h39, h46, h47, h64, h65, h250, h257,
      or_self, false_and, ↓reduceIte]
  · rename_i hcls; change cls ≠ 1#u16 at hcls
    split
    all_goals try (simp (config := { decide := true }); done)
    rename_i h250 h257; change kind ≠ 250#u16 at h250; change kind ≠ 257#u16 at h257
    simp only [h2, h3, h4, h5, h7, h8, h9, h12, h6, h14, h17, h15, h18, h21, h24,
      h25, h48, h60, h43, h59, h26, h30, h33, h36, h39, h46, h47, hcls, h250, h257,
      or_self, and_false, false_and, ↓reduceIte]

theorem dataRule_new_eq (kind cls : U16) (length start : Usize) :
    dns_message.DataRule.new kind cls length start =
      if kind = 41#u16 then ok (core.result.Result.Ok (dns_message.DataRule.Options 0#u8 0#u16 0#u16))
      else if kind = 13#u16 ∨ kind = 16#u16 then
        ok (core.result.Result.Ok (dns_message.DataRule.Characters 0#u8 0#usize (kind = 13#u16)))
      else if cls = 1#u16 ∧
          ((kind = 1#u16 ∧ length ≠ 4#usize) ∨ (kind = 28#u16 ∧ length ≠ 16#usize) ∨
           (kind = 11#u16 ∧ length < 5#usize)) then
        ok (core.result.Result.Err dns_message.Error.Rdata)
      else if cls = 1#u16 ∧ kind = 38#u16 then ok (core.result.Result.Ok dns_message.DataRule.A6)
      else if kind = 35#u16 then ok (core.result.Result.Ok (dns_message.DataRule.Naptr 4#u8 0#u8 0#u8))
      else (do
        let o ← dns_message.rdata_layout kind cls
        match o with
        | none => ok (core.result.Result.Ok dns_message.DataRule.Opaque)
        | some layout =>
          let tr ← dns_message.TailRule.new layout.tail
          let i := core.convert.num.FromUsizeU8.from layout.skip
          let o1 := Usize.checked_add start i
          let r ← core.option.Option.ok_or o1 dns_message.Error.Length
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | .Continue val =>
            let ns ← dns_message.NameScan.new val layout.compressed
            ok (core.result.Result.Ok (dns_message.DataRule.Names layout.skip layout.names tr ns))
          | .Break residual =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              dns_message.DataRule (core.convert.FromSame dns_message.Error) residual) := by
  unfold dns_message.DataRule.new
  by_cases h41 : kind = 41#u16
  · simp [h41]
  · simp only [h41, ↓reduceIte]
    split
    · simp (config := { decide := true })
    · simp (config := { decide := true })
    · rename_i h13 h16
      change kind ≠ 13#u16 at h13; change kind ≠ 16#u16 at h16
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, h13, h16, or_self]
      by_cases hc : cls = 1#u16
      · simp only [hc, ↓reduceIte, true_and]
        split
        · by_cases hl : length = 4#usize <;> (simp (config := { decide := true }) [hl]; try (apply bind_congr; intro o; cases o with | none => rfl | some layout => apply bind_congr; intro tr; simp only [lift, bind_ok]; apply bind_congr; intro r; apply bind_congr; intro cf; cases cf <;> rfl))
        · by_cases hl : length = 16#usize <;> (simp (config := { decide := true }) [hl]; try (apply bind_congr; intro o; cases o with | none => rfl | some layout => apply bind_congr; intro tr; simp only [lift, bind_ok]; apply bind_congr; intro r; apply bind_congr; intro cf; cases cf <;> rfl))
        · by_cases hl : length < 5#usize <;> (simp (config := { decide := true }) [hl]; try (apply bind_congr; intro o; cases o with | none => rfl | some layout => apply bind_congr; intro tr; simp only [lift, bind_ok]; apply bind_congr; intro r; apply bind_congr; intro cf; cases cf <;> rfl))
        · rename_i h1 h28 h11
          change kind ≠ 1#u16 at h1; change kind ≠ 28#u16 at h28; change kind ≠ 11#u16 at h11
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, h1, h28, h11, false_and, or_self]
          by_cases h38 : kind = 38#u16
          · simp [h38]
          · simp only [h38, ↓reduceIte]
            by_cases h35 : kind = 35#u16
            · simp [h35]
            · simp only [h35, ↓reduceIte]; apply bind_congr; intro o; cases o with | none => rfl | some layout => apply bind_congr; intro tr; simp only [lift, bind_ok]; apply bind_congr; intro r; apply bind_congr; intro cf; cases cf <;> rfl
      · simp only [hc, ↓reduceIte, false_and]
        by_cases h35 : kind = 35#u16
        · simp [h35]
        · simp only [h35, ↓reduceIte]; apply bind_congr; intro o; cases o with | none => rfl | some layout => apply bind_congr; intro tr; simp only [lift, bind_ok]; apply bind_congr; intro r; apply bind_congr; intro cf; cases cf <;> rfl

theorem dataRule_at_name_eq (r : dns_message.DataRule) :
    dns_message.DataRule.at_name r = match r with
      | .Names i left _ _ => ok (decide (i = 0#u8) && (left != 0#u8))
      | _ => ok false := by
  cases r with
  | Names i left _ _ =>
    unfold dns_message.DataRule.at_name; dsimp only
    split
    · by_cases hl : left != 0#u8 <;> simp (config := { decide := true }) [hl]
    · rename_i h; change i ≠ 0#u8 at h; simp [h]
  | _ => rfl

theorem dataRule_finish_eq (r : dns_message.DataRule) :
    dns_message.DataRule.finish r = match r with
      | .Failed err => ok (.Err err)
      | .Opaque => ok (.Ok ())
      | .Characters left count pair =>
        if left != 0#u8 then ok (.Err .Rdata)
        else if pair then
          if count = 2#usize then ok (.Ok ()) else ok (.Err .Rdata)
        else if count > 0#usize then ok (.Ok ()) else ok (.Err .Rdata)
      | .Naptr _ _ _ => ok (.Err .Rdata)
      | .A6 => ok (.Err .Rdata)
      | .Names skip left tail _ =>
        if skip != 0#u8 then ok (.Err .Rdata)
        else if left != 0#u8 then ok (.Err .Rdata)
        else dns_message.TailRule.finish tail
      | .Options head _ _ =>
        if head = 0#u8 then ok (.Ok ()) else ok (.Err (.Opt .OptionPastEnd)) := by
  cases r <;> rfl

theorem dataRule_name_taken_eq (r : dns_message.DataRule) (endPos : Usize) :
    dns_message.DataRule.name_taken r endPos = match r with
      | .Names i left tr scan => (do
        let scan1 ← dns_message.NameScan.new endPos scan.compressed
        ok (.Names i (core.num.U8.saturating_sub left 1#u8) tr scan1))
      | other => ok other := by
  cases r <;> simp [dns_message.DataRule.name_taken, lift]

theorem dataRule_a6_byte_eq (r : dns_message.DataRule) (byte : U8) (offset : Usize) :
    dns_message.DataRule.a6_byte r byte offset =
      if byte > 128#u8 then ok (core.result.Result.Err dns_message.Error.Rdata, r)
      else (do
        let i ← byte / 8#u8
        let suffix ← 16#u8 - i
        let i2 ← 1#usize + UScalar.cast .Usize suffix
        match Usize.checked_add offset i2 with
        | none => ok (core.result.Result.Err dns_message.Error.Length, r)
        | some nm =>
          let i3 := if byte = 0#u8 then 0#u8 else 1#u8
          let ns ← dns_message.NameScan.new nm dns_message.Compressed.Refused
          ok (core.result.Result.Ok (), dns_message.DataRule.Names suffix i3 (dns_message.TailRule.Fixed 0#u8) ns)) := by
  unfold dns_message.DataRule.a6_byte
  by_cases hgt : byte > 128#u8
  · simp [hgt]
  · simp only [hgt, ↓reduceIte, lift, bind_ok]
    apply bind_congr; intro i
    apply bind_congr; intro suffix
    apply bind_congr; intro i2
    cases Usize.checked_add offset i2 with
    | none => rfl
    | some nm =>
      by_cases hb0 : byte = 0#u8 <;> simp [hb0]

theorem dataRule_naptr_byte_eq (r : dns_message.DataRule) (byte : U8) (offset : Usize) :
    dns_message.DataRule.naptr_byte r byte offset = match r with
      | .Naptr skip left strings =>
        let (skip1, left1, strings1) :=
          if skip != 0#u8 then (core.num.U8.saturating_sub skip 1#u8, left, strings)
          else if left != 0#u8 then (skip, core.num.U8.saturating_sub left 1#u8, strings)
          else (skip, byte, core.num.U8.saturating_add strings 1#u8)
        if skip1 = 0#u8 ∧ left1 = 0#u8 ∧ strings1 = 3#u8 then (do
          let r ← core.option.Option.ok_or (Usize.checked_add offset 1#usize) dns_message.Error.Length
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | .Continue val =>
            let ns ← dns_message.NameScan.new val dns_message.Compressed.Allowed
            ok (core.result.Result.Ok (), dns_message.DataRule.Names 0#u8 1#u8 (dns_message.TailRule.Fixed 0#u8) ns)
          | .Break residual =>
            let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame dns_message.Error) residual
            ok (r1, dns_message.DataRule.Naptr skip1 left1 strings1))
        else ok (core.result.Result.Ok (), dns_message.DataRule.Naptr skip1 left1 strings1)
      | other => ok (core.result.Result.Err dns_message.Error.Rdata, other) := by
  cases r with
  | Naptr skip left strings =>
    unfold dns_message.DataRule.naptr_byte
    by_cases hs : skip != 0#u8
    · simp only [hs, ↓reduceIte, lift, bind_ok]
      by_cases h1 : core.num.U8.saturating_sub skip 1#u8 = 0#u8 <;>
        by_cases h2 : left = 0#u8 <;> by_cases h3 : strings = 3#u8 <;>
        (simp [h1, h2, h3, lift]; try (apply bind_congr; intro r; apply bind_congr; intro cf; cases cf <;> rfl))
    · simp only [hs, ↓reduceIte, lift, bind_ok]
      by_cases hl : left != 0#u8
      · by_cases h1 : skip = 0#u8 <;>
          by_cases h2 : core.num.U8.saturating_sub left 1#u8 = 0#u8 <;>
          by_cases h3 : strings = 3#u8 <;>
          (simp [hl, h1, h2, h3, lift]; try (apply bind_congr; intro r; apply bind_congr; intro cf; cases cf <;> rfl))
      · by_cases h1 : skip = 0#u8 <;> by_cases h2 : byte = 0#u8 <;>
          by_cases h3 : core.num.U8.saturating_add strings 1#u8 = 3#u8 <;>
          (simp [hl, h1, h2, h3, lift]; try (apply bind_congr; intro r; apply bind_congr; intro cf; cases cf <;> rfl))
  | _ => rfl

theorem dataRule_plain_byte_eq (r : dns_message.DataRule) (byte : U8) (offset : Usize) :
    dns_message.DataRule.plain_byte r byte offset = match r with
      | .Failed err => ok (core.result.Result.Err err, .Failed err)
      | .Opaque => ok (core.result.Result.Ok (), .Opaque)
      | .Characters left count pair =>
        if left != 0#u8 then ok (core.result.Result.Ok (), .Characters (core.num.U8.saturating_sub left 1#u8) count pair)
        else (do
          let r ← core.option.Option.ok_or (Usize.checked_add count 1#usize) dns_message.Error.Length
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | .Continue val =>
            if pair ∧ val > 2#usize then ok (core.result.Result.Err dns_message.Error.Rdata, .Characters left val pair)
            else ok (core.result.Result.Ok (), .Characters byte val pair)
          | .Break residual =>
            let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame dns_message.Error) residual
            ok (r1, .Characters left count pair))
      | .Naptr skip left strings => dns_message.DataRule.naptr_byte (.Naptr skip left strings) byte offset
      | .A6 => dns_message.DataRule.a6_byte .A6 byte offset
      | .Names skip left tail ns =>
        if skip != 0#u8 then ok (core.result.Result.Ok (), .Names (core.num.U8.saturating_sub skip 1#u8) left tail ns)
        else if left != 0#u8 then ok (core.result.Result.Err dns_message.Error.Rdata, .Names skip left tail ns)
        else (do
          let (r, tail1) ← dns_message.TailRule.byte tail byte
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | .Continue _ => ok (core.result.Result.Ok (), .Names skip left tail1 ns)
          | .Break residual =>
            let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame dns_message.Error) residual
            ok (r1, .Names skip left tail1 ns))
      | .Options head length left =>
        if head = 4#u8 then
          let left1 := core.num.U16.saturating_sub left 1#u16
          ok (core.result.Result.Ok (), .Options (if left1 = 0#u16 then 0#u8 else head) length left1)
        else (do
          let length1 ←
            if head = 2#u8 then (core.convert.num.FromU16U8.from byte) <<< 8#i32
            else if head = 3#u8 then ok (length ||| core.convert.num.FromU16U8.from byte)
            else ok length
          let head1 ← head + 1#u8
          if head1 = 4#u8 then
            ok (core.result.Result.Ok (), .Options (if length1 = 0#u16 then 0#u8 else head1) length1 length1)
          else ok (core.result.Result.Ok (), .Options head1 length1 left)) := by
  cases r with
  | Characters left count pair =>
    unfold dns_message.DataRule.plain_byte
    by_cases hl : left != 0#u8
    · simp [hl, lift]
    · simp only [hl, ↓reduceIte, lift, bind_ok]
      apply bind_congr; intro r
      apply bind_congr; intro cf
      cases cf with
      | Break => rfl
      | Continue val => cases pair <;> by_cases hv : val > 2#usize <;> simp [hv]
  | Names skip left tail ns =>
    unfold dns_message.DataRule.plain_byte
    by_cases hs : skip != 0#u8
    · simp [hs, lift]
    · by_cases hl : left != 0#u8
      · simp [hs, hl, lift]
      · simp only [hs, hl, ↓reduceIte, lift, bind_ok]
        apply bind_congr; intro p; rcases p with ⟨r, tail1⟩
        apply bind_congr; intro cf; cases cf <;> rfl
  | Options head length left =>
    unfold dns_message.DataRule.plain_byte
    by_cases h4 : head = 4#u8
    · simp only [h4, ↓reduceIte, lift, bind_ok]
      by_cases hl1 : core.num.U16.saturating_sub left 1#u16 = 0#u16 <;> simp [hl1]
    · simp only [h4, ↓reduceIte, lift, bind_ok]
      by_cases h2 : head = 2#u8
      · simp only [h2, ↓reduceIte, lift, bind_ok]
        apply bind_congr; intro length1
        apply bind_congr; intro head1
        by_cases hh4 : head1 = 4#u8
        · simp only [hh4, ↓reduceIte]
          by_cases hl0 : length1 = 0#u16 <;> simp [hl0]
        · simp [hh4]
      · by_cases h3 : head = 3#u8
        · simp [h2, h3, lift]
          apply bind_congr; intro head1
          by_cases hh4 : head1 = 4#u8
          · simp only [hh4, ↓reduceIte]
            split <;> rfl
          · simp [hh4]
        · simp only [h2, h3, ↓reduceIte, lift, bind_ok]
          apply bind_congr; intro head1
          by_cases hh4 : head1 = 4#u8
          · simp only [hh4, ↓reduceIte]
            by_cases hl0 : length = 0#u16 <;> simp [hl0]
          · simp [hh4]
  | _ => rfl

theorem dataRule_run_length_eq (r : dns_message.DataRule) :
    dns_message.DataRule.run_length r = match r with
      | .Failed _ => ok 0#usize
      | .Opaque => ok core.num.Usize.MAX
      | .Characters left _ _ =>
        let count := UScalar.cast .Usize left
        ok (if count = 0#usize then 1#usize else count)
      | .Naptr skip left _ =>
        let count := if skip != 0#u8 then UScalar.cast .Usize skip else UScalar.cast .Usize left
        ok (if count = 0#usize then 1#usize else count)
      | .A6 => ok 1#usize
      | .Names skip left tail scan =>
        if skip != 0#u8 then
          let count := UScalar.cast .Usize skip
          ok (if count = 0#usize then 1#usize else count)
        else if left != 0#u8 then
          let count := UScalar.cast .Usize scan.left
          ok (if count = 0#usize then 1#usize else count)
        else dns_message.TailRule.run_length tail
      | .Options head _ left =>
        let count := if head = 4#u8 then UScalar.cast .Usize left else 1#usize
        ok (if count = 0#usize then 1#usize else count) := by
  cases r with
  | Characters left _ _ =>
    unfold dns_message.DataRule.run_length
    by_cases hc : UScalar.cast .Usize left = 0#usize <;> simp [hc, lift]
  | Naptr skip left _ =>
    unfold dns_message.DataRule.run_length
    by_cases hs : skip != 0#u8
    · by_cases hc : UScalar.cast .Usize skip = 0#usize <;> simp [hs, hc, lift]
    · by_cases hc : UScalar.cast .Usize left = 0#usize <;> simp [hs, hc, lift]
  | A6 => rfl
  | Names skip left tail scan =>
    unfold dns_message.DataRule.run_length
    by_cases hs : skip != 0#u8
    · by_cases hc : UScalar.cast .Usize skip = 0#usize <;> simp [hs, hc, lift]
    · by_cases hl : left != 0#u8
      · by_cases hc : UScalar.cast .Usize scan.left = 0#usize <;> simp [hs, hl, hc, lift]
      · simp [hs, hl]
  | Options head _ left =>
    unfold dns_message.DataRule.run_length; dsimp only
    split
    · by_cases hl : UScalar.cast .Usize left = 0#usize <;> simp (config := { decide := true }) [hl]
    · rename_i h; change head ≠ 4#u8 at h; simp [h]
  | _ => rfl

theorem dataRule_skip_eq (r : dns_message.DataRule) (count : Usize) :
    dns_message.DataRule.skip r count = match r with
      | .Failed err => ok (.Failed err)
      | .Opaque => ok .Opaque
      | .Characters left c pair =>
        ok (.Characters (core.num.U8.saturating_sub left (UScalar.cast .U8 count)) c pair)
      | .Naptr skip left strings =>
        if skip != 0#u8 then
          ok (.Naptr (core.num.U8.saturating_sub skip (UScalar.cast .U8 count)) left strings)
        else
          ok (.Naptr skip (core.num.U8.saturating_sub left (UScalar.cast .U8 count)) strings)
      | .A6 => ok .A6
      | .Names skip left tail scan =>
        if skip != 0#u8 then
          ok (.Names (core.num.U8.saturating_sub skip (UScalar.cast .U8 count)) left tail scan)
        else if left != 0#u8 then
          ok (.Names skip left tail { scan with left := core.num.U8.saturating_sub scan.left (UScalar.cast .U8 count) })
        else (do
          let tail1 ← dns_message.TailRule.skip tail count
          ok (.Names skip left tail1 scan))
      | .Options h len left =>
        ok (.Options h len (core.num.U16.saturating_sub left (UScalar.cast .U16 count))) := by
  cases r with
  | Naptr skip left strings =>
    unfold dns_message.DataRule.skip
    by_cases hs : skip != 0#u8 <;> simp [hs, lift]
  | Names skip left tail scan =>
    unfold dns_message.DataRule.skip
    by_cases hs : skip != 0#u8
    · simp [hs, lift]
    · by_cases hl : left != 0#u8 <;> simp [hs, hl, lift]
  | _ => unfold dns_message.DataRule.skip; simp [lift]

theorem dataRule_advance_byte_eq (r : dns_message.DataRule) (byte : U8) (offset : Usize)
    (lengths : Std.Array U8 16384#usize) (labels : Std.Array (U16 × U8) 128#usize) :
    dns_message.DataRule.advance_byte r byte offset lengths labels =
      match r with
      | .Names i left tr scan =>
        if i = 0#u8 ∧ left != 0#u8 then (do
          let (scan1, lengths1, labels1) ← dns_message.NameScan.byte scan byte offset lengths labels
          let cf ← core.result.Result.Insts.CoreOpsTry.branch scan1.result
          match cf with
          | .Continue val =>
            if val then
              let r ← core.option.Option.ok_or (Usize.checked_add offset 1#usize) dns_message.Error.Length
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r
              match cf1 with
              | .Continue val1 =>
                let self1 ← dns_message.DataRule.name_taken (.Names i left tr scan1) val1
                ok (core.result.Result.Ok (), self1, lengths1, labels1)
              | .Break residual =>
                let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Unit (core.convert.FromSame dns_message.Error) residual
                ok (r1, .Names i left tr scan1, lengths1, labels1)
            else ok (core.result.Result.Ok (), .Names i left tr scan1, lengths1, labels1)
          | .Break residual =>
            let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame dns_message.Error) residual
            ok (r, .Names i left tr scan1, lengths1, labels1))
        else (do
          let (res, r1) ← dns_message.DataRule.plain_byte (.Names i left tr scan) byte offset
          ok (res, r1, lengths, labels))
      | other => (do
        let (res, r1) ← dns_message.DataRule.plain_byte other byte offset
        ok (res, r1, lengths, labels)) := by
  cases r with
  | Names i left tr scan =>
    unfold dns_message.DataRule.advance_byte; dsimp only
    split
    · by_cases hl : left != 0#u8
      · simp (config := { decide := true }) only [hl, ↓reduceIte, and_true]
        apply bind_congr; intro p; rcases p with ⟨scan1, lengths1, labels1⟩
        apply bind_congr; intro cf
        cases cf with
        | Break => rfl
        | Continue val =>
          cases val with
          | false => rfl
          | true =>
            simp only [↓reduceIte, lift, bind_ok]
            apply bind_congr; intro r
            apply bind_congr; intro cf1; cases cf1 <;> rfl
      · simp (config := { decide := true }) [hl]
    · rename_i h; change i ≠ 0#u8 at h; simp [h]
  | _ => rfl

theorem dataRule_byte_eq (r : dns_message.DataRule) (byte : U8) (offset : Usize)
    (lengths : Std.Array U8 16384#usize) (labels : Std.Array (U16 × U8) 128#usize) :
    dns_message.DataRule.byte r byte offset lengths labels =
      match r with
      | .Failed err => ok (.Failed err, lengths, labels)
      | other => (do
        let (res, r1, lengths1, labels1) ← dns_message.DataRule.advance_byte other byte offset lengths labels
        match res with
        | .Ok _ => ok (r1, lengths1, labels1)
        | .Err err => ok (.Failed err, lengths1, labels1)) := by
  cases r with
  | Failed err => unfold dns_message.DataRule.byte; simp
  | _ =>
    unfold dns_message.DataRule.byte; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    apply bind_congr; intro p; rcases p with ⟨res, r1, lengths1, labels1⟩
    cases res <;> rfl

theorem dataRule_run_name_eq (r : dns_message.DataRule) (bytes : Slice U8) (offset : Usize)
    (lengths : Std.Array U8 16384#usize) (labels : Std.Array (U16 × U8) 128#usize) :
    dns_message.DataRule.run_name r bytes offset lengths labels =
      match r with
      | .Names i i1 tr scan => (do
        let (taken, scan1, lengths1, labels1) ← dns_message.NameScan.run scan bytes offset lengths labels
        match scan1.result with
        | .Ok b =>
          if b then
            let i2 := core.num.Usize.saturating_add offset taken
            let self1 ← dns_message.DataRule.name_taken (.Names i i1 tr scan1) i2
            ok (taken, self1, lengths1, labels1)
          else ok (taken, .Names i i1 tr scan1, lengths1, labels1)
        | .Err error => ok (taken, .Failed error, lengths1, labels1))
      | other => ok (0#usize, other, lengths, labels) := by
  cases r with
  | Names i i1 tr scan =>
    unfold dns_message.DataRule.run_name; dsimp only
    apply bind_congr; intro p; rcases p with ⟨taken, scan1, lengths1, labels1⟩
    simp only [lift, bind_ok]
    cases scan1.result with
    | Err => rfl
    | Ok b => cases b <;> rfl
  | _ => rfl

end DnsChars
