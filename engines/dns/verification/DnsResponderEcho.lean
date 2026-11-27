import DnsResponderBare
import DnsEncFlat

/-! # The question a reply echoes, against `rfc/dns`

Every reply that echoes the question (RFC 1034 6.2.1, `ResponseQuestions`)
stages the question's name first: `read::expand` writes the name at the
first question's offset into the stage with every label in line.

* `copy_spec`: `names::copy` writes `len` octets of `x` from `from` at `to`
  when both fit, and leaves `out` as it was otherwise.
* `expand_flat`: `read::expand` of a name written in full (no pointer,
  `Name.flat`) copies it and returns its length.
* `first_question_name`: the first question of a query that decodes is
  written in full right after the header (the decoder starts with no prior
  names, RFC 1035 4.1.4), and `expand` stages it. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLift

namespace DnsResponderEcho

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem usize_add (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ c : Usize, a + b = ok c ∧ c.val = a.val + b.val := by
  obtain ⟨c, hc, hcv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨c, hc, by simpa using hcv⟩

private theorem usize_sub (a b : Usize) (h : b.val ≤ a.val) :
    ∃ c : Usize, a - b = ok c ∧ c.val = a.val - b.val := by
  obtain ⟨c, hc, hcv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨c, hc, by simpa using hcv.1⟩

/-! ## Copying octets -/

/-- What a copy of `i` octets of `x` from `fr` to `dst` has made of `out`. -/
def copied (x out : List U8) (fr dst i : Nat) : List U8 :=
  out.take dst ++ (x.drop fr).take i ++ out.drop (dst + i)

theorem copied_length (x out : List U8) (fr dst i : Nat) (hx : fr + i ≤ x.length)
    (ho : dst + i ≤ out.length) : (copied x out fr dst i).length = out.length := by
  simp only [copied, List.length_append, List.length_take, List.length_drop]
  omega

theorem copied_getElem (x out : List U8) (fr dst i : Nat) (hx : fr + i ≤ x.length)
    (ho : dst + i ≤ out.length) (j : Nat) (hj : j < (copied x out fr dst i).length) :
    (copied x out fr dst i)[j] =
      if h : dst ≤ j ∧ j < dst + i then x[fr + (j - dst)]'(by omega)
      else out[j]'(by rw [copied_length _ _ _ _ _ hx ho] at hj; exact hj) := by
  have hlA : min dst out.length = dst := by omega
  have hlB : min i (x.length - fr) = i := by omega
  simp only [copied, List.getElem_append, List.length_append, List.length_take, List.length_drop,
    hlA, hlB, List.getElem_take, List.getElem_drop]
  split_ifs <;> first | omega | rfl | (congr 1; omega)

theorem copied_set (x out : List U8) (fr dst i : Nat) (hx : fr + i < x.length)
    (ho : dst + i < out.length) :
    (copied x out fr dst i).set (dst + i) (x[fr + i]'hx) = copied x out fr dst (i + 1) := by
  have hl1 := copied_length x out fr dst i (by omega) (by omega)
  have hl2 := copied_length x out fr dst (i + 1) (by omega) (by omega)
  apply List.ext_getElem
  · rw [List.length_set, hl1, hl2]
  · intro j h1 h2
    rw [List.getElem_set, copied_getElem _ _ _ _ _ (by omega) (by omega) j h2]
    by_cases hj : dst + i = j
    · simp only [hj, ↓reduceIte]
      have hc : dst ≤ j ∧ j < dst + (i + 1) := ⟨by omega, by omega⟩
      simp only [hc, and_self, ↓reduceDIte]
      congr 1; omega
    · simp only [hj, ↓reduceIte]
      rw [copied_getElem _ _ _ _ _ (by omega) (by omega) j (by rw [hl1]; omega)]
      by_cases hc : dst ≤ j ∧ j < dst + i
      · have hc' : dst ≤ j ∧ j < dst + (i + 1) := ⟨hc.1, by omega⟩
        simp only [hc, hc', and_self, ↓reduceDIte]
      · have hc' : ¬ (dst ≤ j ∧ j < dst + (i + 1)) := by omega
        simp only [hc, hc', ↓reduceDIte]

theorem copy_loop_spec (x : Slice U8) (fr len dst : Usize) (out0 : Slice U8)
    (hx : fr.val + len.val ≤ x.length) (ho : dst.val + len.val ≤ out0.length)
    (hmax : out0.length ≤ Usize.max) (hxm : x.length ≤ Usize.max) :
    ∀ (k : Nat) (i : Usize) (out : Slice U8), len.val - i.val = k → i.val ≤ len.val →
      out.val = copied x.val out0.val fr.val dst.val i.val →
      ∃ out', responder.names.copy_loop x fr len out dst i = ok out' ∧
        out'.val = copied x.val out0.val fr.val dst.val len.val := by
  intro k
  induction k with
  | zero =>
    intro i out hk hi hout
    have hil : i.val = len.val := by omega
    have hlt : ¬ i < len := by scalar_tac
    refine ⟨out, ?_, by rw [hout, hil]⟩
    rw [responder.names.copy_loop]
    simp [hlt]
  | succ k ih =>
    intro i out hk hi hout
    have hlt : i < len := by scalar_tac
    obtain ⟨i1, hi1, hi1v⟩ := usize_add fr i (by scalar_tac)
    have hxi : i1.val < x.val.length := by
      simp [Slice.length] at hx; omega
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (Slice.index_usize_spec x i1 (by scalar_tac))
    obtain ⟨i3, hi3, hi3v⟩ := usize_add dst i (by scalar_tac)
    have hlen : out.val.length = out0.val.length := by
      rw [hout]; exact copied_length _ _ _ _ _ (by simp [Slice.length] at hx; omega)
        (by simp [Slice.length] at ho; omega)
    obtain ⟨s, hs, hsv⟩ := ok_of_spec (Slice.update_spec out i3 b (by
      simp [Slice.length] at ho ⊢; omega))
    obtain ⟨i4, hi4, hi4v⟩ := usize_add i 1#usize (by scalar_tac)
    have hb' : b = x.val[fr.val + i.val]'(by simp [Slice.length] at hx; omega) := by
      rw [hbv]; simp [hi1v]
    have hsv' : s.val = copied x.val out0.val fr.val dst.val i4.val := by
      rw [hsv, Slice.set_val_eq, hout, hb', hi3v, hi4v]
      exact copied_set x.val out0.val fr.val dst.val i.val (by
        simp [Slice.length] at hx; omega) (by simp [Slice.length] at ho; omega)
    obtain ⟨out', hl, hv⟩ := ih i4 s (by simp at hi4v; omega) (by simp at hi4v; omega) hsv'
    refine ⟨out', ?_, hv⟩
    rw [responder.names.copy_loop]
    simp only [hlt, ↓reduceIte, hi1, bind_ok, hb, hi3, hs, hi4]
    exact hl

/-- `names::copy` writes `len` octets of `x` from `fr` at `to` when both fit,
and leaves `out` as it was otherwise. -/
theorem copy_spec (x out : Slice U8) (fr len dst : Usize) (hmax : out.length ≤ Usize.max)
    (hxm : x.length ≤ Usize.max) :
    ∃ b out', responder.names.copy x fr len out dst = ok (b, out') ∧
      (b = true ↔ fr.val + len.val ≤ x.length ∧ dst.val + len.val ≤ out.length) ∧
      (b = true → out'.val = copied x.val out.val fr.val dst.val len.val) ∧
      (b = false → out' = out) := by
  unfold responder.names.copy
  by_cases h1 : fr > Slice.len x
  · refine ⟨false, out, by simp [h1], ?_, (fun h => by cases h), fun _ => rfl⟩
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro h; exfalso; scalar_tac
  simp only [h1, ↓reduceIte]
  obtain ⟨i2, hi2, hi2v⟩ := usize_sub (Slice.len x) fr (by scalar_tac)
  simp only [hi2, bind_ok]
  by_cases h2 : len > i2
  · refine ⟨false, out, by simp [h2], ?_, (fun h => by cases h), fun _ => rfl⟩
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro h; exfalso; scalar_tac
  simp only [h2, ↓reduceIte]
  by_cases h3 : dst > Slice.len out
  · refine ⟨false, out, by simp [h3], ?_, (fun h => by cases h), fun _ => rfl⟩
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro _ h; exfalso; scalar_tac
  simp only [h3, ↓reduceIte]
  obtain ⟨i5, hi5, hi5v⟩ := usize_sub (Slice.len out) dst (by scalar_tac)
  simp only [hi5, bind_ok]
  by_cases h4 : len > i5
  · refine ⟨false, out, by simp [h4], ?_, (fun h => by cases h), fun _ => rfl⟩
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro _ h; exfalso; scalar_tac
  simp only [h4, ↓reduceIte]
  have hx : fr.val + len.val ≤ x.length := by scalar_tac
  have ho : dst.val + len.val ≤ out.length := by scalar_tac
  obtain ⟨out', hl, hv⟩ := copy_loop_spec x fr len dst out hx ho hmax hxm (len.val - 0) 0#usize out
    (by simp) (by simp) (by simp [copied])
  refine ⟨true, out', by simp [hl], by simp [hx, ho], fun _ => hv, (fun h => by cases h)⟩

theorem copied_copied (x out : List U8) (a b k1 k2 : Nat) (hx : a + k1 + k2 ≤ x.length)
    (ho : b + k1 + k2 ≤ out.length) :
    copied x (copied x out a b k1) (a + k1) (b + k1) k2 = copied x out a b (k1 + k2) := by
  have hl1 := copied_length x out a b k1 (by omega) (by omega)
  have hl2 := copied_length x (copied x out a b k1) (a + k1) (b + k1) k2 (by omega) (by omega)
  have hl3 := copied_length x out a b (k1 + k2) (by omega) (by omega)
  apply List.ext_getElem
  · rw [hl2, hl1, hl3]
  · intro j h1 h2
    rw [copied_getElem _ _ _ _ _ (by omega) (by omega) j h1,
      copied_getElem _ _ _ _ _ (by omega) (by omega) j h2]
    by_cases hc : b + k1 ≤ j ∧ j < b + k1 + k2
    · have hc' : b ≤ j ∧ j < b + (k1 + k2) := ⟨by omega, by omega⟩
      simp only [hc, hc', and_self, ↓reduceDIte]
      congr 1; omega
    · simp only [hc, ↓reduceDIte]
      rw [copied_getElem _ _ _ _ _ (by omega) (by omega) j (by rw [hl1]; omega)]
      by_cases hd : b ≤ j ∧ j < b + k1
      · have hd' : b ≤ j ∧ j < b + (k1 + k2) := ⟨hd.1, by omega⟩
        simp only [hd, hd', and_self, ↓reduceDIte]
      · have hd' : ¬ (b ≤ j ∧ j < b + (k1 + k2)) := by omega
        simp only [hd, hd', ↓reduceDIte]

/-! ## Expanding a name written in full -/

theorem names_octet (x : Slice U8) (a : Usize) :
    ∃ v, responder.names.octet x a = ok v ∧ v.val = Dns.octet (wireOf x.val) a.val := by
  unfold responder.names.octet
  by_cases h : a < Slice.len x
  · have h' : a.val < x.val.length := by scalar_tac
    refine ⟨x.val[a.val], by simp [h, Slice.index_usize, List.getElem?_eq_getElem h'], ?_⟩
    simp [Dns.octet, wireOf, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem h']
  · have h' : ¬ a.val < x.val.length := by scalar_tac
    refine ⟨0#u8, by simp [h], ?_⟩
    simp [Dns.octet, wireOf, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (by omega : x.val.length ≤ a.val)]

/-- `read::expand`'s loop on a name written in full at `here` (no pointer,
`Name.flat`): it copies the name's octets to `dst + len` and returns its
length added to `len`. -/
theorem expand_flat (m : Slice U8) (dst : Usize) (hm : m.length + 65600 ≤ Usize.max) :
    ∀ (n : Dns.Name), (∀ l ∈ n, Dns.Label.Valid l) →
    ∀ (here len hops : Usize) (cur : Slice U8),
      Dns.Wire.At (wireOf m.val) here.val n.flat →
      here.val + n.flat.length ≤ m.length →
      len.val + n.flat.length ≤ 255 →
      dst.val + len.val + n.flat.length ≤ cur.length →
      cur.length + 65600 ≤ Usize.max →
      hops.val + n.length ≤ m.length →
      ∃ r cur', responder.read.expand_loop m cur dst here len hops = ok (some r, cur') ∧
        r.val = len.val + n.flat.length ∧
        cur'.val = copied m.val cur.val here.val (dst.val + len.val) n.flat.length := by
  intro n
  induction n with
  | nil =>
    intro _ here len hops cur hat hle hlen hroom hcur hhops
    have hflat : Dns.Name.flat [] = [0] := by simp [Dns.Name.flat]
    rw [hflat] at hat hle hlen hroom ⊢
    simp only [List.length_singleton] at hle hlen hroom ⊢
    obtain ⟨tag, htag, htagv⟩ := names_octet m here
    have h0 : Dns.octet (wireOf m.val) here.val = 0 := by
      have := Dns.Wire.at_octet hat (i := 0) (by simp)
      simpa using this
    have htag0 : tag = 0#u8 := UScalar.eq_of_val_eq (by rw [htagv, h0]; rfl)
    subst htag0
    obtain ⟨i1, hi1, hi1v⟩ := usize_add (Slice.len m) 1#usize (by scalar_tac)
    have hlt : hops < i1 := by scalar_tac
    obtain ⟨size, hsize, hsizev⟩ := usize_add (UScalar.cast .Usize (0#u8)) 1#usize (by scalar_tac)
    have hsz : size.val = 1 := by rw [hsizev]; simp
    obtain ⟨i3, hi3, hi3v⟩ := usize_add len size (by scalar_tac)
    have hnm : ¬ i3 > responder.names.NAME_MAX := by
      unfold responder.names.NAME_MAX; scalar_tac
    obtain ⟨i4, hi4, hi4v⟩ := usize_add dst len (by scalar_tac)
    obtain ⟨b, cur1, hcp, hb, hbt, -⟩ := copy_spec m cur here size i4 (by omega) (by omega)
    have hbtrue : b = true := hb.mpr ⟨by omega, by omega⟩
    subst hbtrue
    refine ⟨i3, cur1, ?_, by rw [hi3v, hsz], by rw [hbt rfl, hi4v, hsz]⟩
    rw [responder.read.expand_loop]
    simp only [hi1, bind_ok, hlt, ↓reduceIte, htag, show ¬ (0#u8 : U8) ≥ 192#u8 by decide,
      show ¬ (0#u8 : U8) > 63#u8 by decide, lift, hsize, hi3, hnm, hi4, hcp]
    rfl
  | cons l n ih =>
    intro hv here len hops cur hat hle hlen hroom hcur hhops
    have hlv := hv l (List.mem_cons_self ..)
    have hfl : (Dns.Name.flat (l :: n)).length = 1 + l.length + (Dns.Name.flat n).length := by
      rw [Dns.Wire.flat_cons]; simp; omega
    have hle' : here.val + (1 + l.length + (Dns.Name.flat n).length) ≤ m.length := by
      rw [← hfl]; exact hle
    have hlen' : len.val + (1 + l.length + (Dns.Name.flat n).length) ≤ 255 := by
      rw [← hfl]; exact hlen
    have hroom' : dst.val + len.val + (1 + l.length + (Dns.Name.flat n).length) ≤ cur.length := by
      rw [← hfl]; exact hroom
    clear hle hlen hroom
    simp only [List.length_cons] at hhops
    obtain ⟨h1, hrest⟩ := Dns.Wire.at_append.mp (by rw [← Dns.Wire.flat_cons]; exact hat)
    have hll : l.length < 64 := by unfold Dns.Label.Valid at hlv; omega
    have hb : Dns.octet (wireOf m.val) here.val = l.length := by
      have := Dns.Wire.at_octet h1 (i := 0) (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at this
      rw [this, Dns.Wire.toUInt8_toNat (by omega)]
    obtain ⟨tag, htag, htagv⟩ := names_octet m here
    rw [hb] at htagv
    obtain ⟨i1, hi1, hi1v⟩ := usize_add (Slice.len m) 1#usize (by scalar_tac)
    have hlt : hops < i1 := by
      have h' : hops.val < i1.val := by
        rw [hi1v]; simp only [Slice.len_val]; simp [Slice.length] at hhops ⊢; omega
      scalar_tac
    have hn192 : ¬ tag ≥ 192#u8 := by scalar_tac
    have hn63 : ¬ tag > 63#u8 := by scalar_tac
    obtain ⟨size, hsize, hsizev⟩ := usize_add (UScalar.cast .Usize tag) 1#usize (by scalar_tac)
    have hsz : size.val = l.length + 1 := by rw [hsizev]; simp [htagv]
    obtain ⟨i3, hi3, hi3v⟩ := usize_add len size (by scalar_tac)
    have hnm : ¬ i3 > responder.names.NAME_MAX := by
      unfold responder.names.NAME_MAX; scalar_tac
    obtain ⟨i4, hi4, hi4v⟩ := usize_add dst len (by scalar_tac)
    obtain ⟨b, cur1, hcp, hbb, hbt, -⟩ := copy_spec m cur here size i4 (by omega) (by omega)
    have hbtrue : b = true := hbb.mpr ⟨by omega, by omega⟩
    subst hbtrue
    have hcur1 := hbt rfl
    have htag0 : ¬ tag = 0#u8 := by
      intro h
      have h0 : l.length = 0 := by rw [← htagv, h]; rfl
      unfold Dns.Label.Valid at hlv; omega
    obtain ⟨here1, hhere1, hhere1v⟩ := usize_add here size (by scalar_tac)
    obtain ⟨hops1, hhops1, hhops1v⟩ := usize_add hops 1#usize (by scalar_tac)
    have hcur1l : cur1.length = cur.length := by
      have := copied_length m.val cur.val here.val i4.val size.val (by simp [Slice.length] at hle' ⊢; omega)
        (by simp [Slice.length] at hroom' ⊢; omega)
      simp [Slice.length, hcur1, this]
    obtain ⟨r, cur', hrec, hr, hcur'⟩ := ih (fun x hx => hv x (List.mem_cons_of_mem _ hx)) here1 i3
      hops1 cur1 (by rw [hhere1v, hsz]; simpa [Nat.add_assoc, Nat.add_comm 1] using hrest)
      (by rw [hhere1v, hsz]; omega) (by rw [hi3v, hsz]; omega) (by rw [hi3v, hsz, hcur1l]; omega)
      (by rw [hcur1l]; exact hcur) (by have hh1 : hops1.val = hops.val + 1 := by simpa using hhops1v
                                       omega)
    refine ⟨r, cur', ?_, by rw [hr, hi3v, hsz, hfl]; omega, ?_⟩
    · rw [responder.read.expand_loop]
      simp only [hi1, bind_ok, hlt, ↓reduceIte, htag, hn192, hn63, lift, hsize, hi3, hnm, hi4, hcp,
        htag0, hhere1, hhops1]
      exact hrec
    · rw [hcur', hcur1, hhere1v, hi3v, hi4v, hsz, hfl]
      have := copied_copied m.val cur.val here.val (dst.val + len.val) (l.length + 1) (Dns.Name.flat n).length
        (by simp [Slice.length] at hle'; omega) (by simp [Slice.length] at hroom'; omega)
      rw [show dst.val + (len.val + (l.length + 1)) = dst.val + len.val + (l.length + 1) by omega, this]
      congr 1; omega

end DnsResponderEcho
