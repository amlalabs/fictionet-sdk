import FictionetProtoDns
import Library
import Dns.Witnesses.ProtoSpec

/-! # A name field: the translated scan against the RFC spec's `decodeName`

`NameScan` reads a domain name field one octet at a time (RFC 1035 3.1,
4.1.4). This file proves what each octet does to it, and then that folding
the octets of a field through `NameScan::byte` accepts exactly the fields
the spec's `Dns.decodeName` decodes, ends where the field ends, and leaves
the history of label positions holding the spec's table of prior
occurrences. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsName

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-! ## Octets -/

theorem and192_fin : ∀ n : Fin 256,
    n.val &&& 192 = if n.val < 64 then 0 else if n.val < 128 then 64
      else if n.val < 192 then 128 else 192 := by
  decide +kernel

theorem and192_val (n : Nat) (h : n < 256) :
    n &&& 192 = if n < 64 then 0 else if n < 128 then 64 else if n < 192 then 128 else 192 :=
  and192_fin ⟨n, h⟩

theorem and192 (b : U8) :
    b &&& 192#u8 = if b.val < 64 then 0#u8 else if b.val < 128 then 64#u8
      else if b.val < 192 then 128#u8 else 192#u8 := by
  have hb : b.val < 256 := by scalar_tac
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and, show (192#u8).val = 192 from rfl, and192_val b.val hb]
  split_ifs <;> rfl

/-! ## One octet of a field -/

/-- A payload octet of a label. -/
theorem byte_payload (s : dns_message.NameScan) (b : U8) (off : Usize)
    (L : Std.Array U8 16384#usize) (B : Std.Array (U16 × U8) 128#usize)
    (hr : s.result = .Ok false) (hl : s.left ≠ 0#u8) :
    dns_message.NameScan.byte s b off L B =
      ok ({ s with left := core.num.U8.saturating_sub s.left 1#u8 }, L, B) := by
  simp [dns_message.NameScan.byte, hr, dns_message.NameScan.advance_byte,
    dns_message.NameScan.at_tag, hl, dns_message.NameScan.octet, dns_message.NameScan.take,
    Library.result_branch_ok, lift]

theorem usize_add_some (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ z : Usize, Usize.checked_add a b = some z ∧ z.val = a.val + b.val := by
  have hs := Usize.checked_add_bv_spec a b
  split at hs
  · rename_i z hz
    exact ⟨z, hz, hs.2.1⟩
  · omega

theorem u8_add_some (a b : U8) (h : a.val + b.val ≤ 255) :
    ∃ z : U8, U8.checked_add a b = some z ∧ z.val = a.val + b.val := by
  have hs := U8.checked_add_bv_spec a b
  split at hs
  · rename_i z hz
    exact ⟨z, hz, hs.2.1⟩
  · simp [U8.max_eq] at hs; omega

theorem u8_add_none (a b : U8) (h : 255 < a.val + b.val) : U8.checked_add a b = none := by
  have hs := U8.checked_add_bv_spec a b
  split at hs
  · simp [U8.max_eq] at hs; omega
  · assumption

theorem set_opt_some {α : Type} (l : List α) (i : Nat) (x : α) :
    l.set_opt i (some x) = l.set i x := by
  induction l generalizing i with
  | nil => simp [List.set_opt]
  | cons hd tl ih =>
    cases i with
    | zero => simp [List.set_opt]
    | succ i => simp [List.set_opt, ih]

/-- A label position is kept: the tag's offset and the literal width before
it, at the next free row. -/
theorem record_ok (s : dns_message.NameScan) (off : Usize)
    (B : Std.Array (U16 × U8) 128#usize) (h : s.have.val < 128) :
    ∃ (h1 : Usize) (B' : Std.Array (U16 × U8) 128#usize), h1.val = s.have.val + 1 ∧
      B'.val = B.val.set s.have.val (UScalar.cast .U16 off, s.literal) ∧
      dns_message.NameScan.record s off B = ok (.Ok (), { s with «have» := h1 }, B') := by
  obtain ⟨h1, hh1, hv⟩ := usize_add_some s.have 1#usize (by
    have : (128 : Nat) ≤ Usize.max := by scalar_tac
    simp; omega)
  have hlt : s.have.val < B.val.length := by simp; omega
  refine ⟨h1, B.from_slice (B.to_slice.set_opt s.have (some (UScalar.cast .U16 off, s.literal))),
    by simpa using hv, ?_, ?_⟩
  · rw [Array.from_slice_val _ _ (by simp [Slice.set_opt_val_eq, Array.to_slice])]
    simp [Slice.set_opt_val_eq, Array.to_slice, set_opt_some]
  · simp [dns_message.NameScan.record, lift, Array.to_slice_mut, core.slice.Slice.get_mut,
      Slice.getElem?_Usize_eq, Array.to_slice, hlt, hh1, Library.result_branch_ok,
      List.getElem?_eq_getElem hlt]

/-- A field octet at a tag position: a label's length octet, the root
octet, or a pointer's first octet. -/
def AtTag (s : dns_message.NameScan) : Prop :=
  s.result = .Ok false ∧ s.left = 0#u8 ∧ s.pointer = none

/-- A label's length octet, `1 ≤ b < 64`, that keeps the literal width
below 255. -/
theorem take_label (s : dns_message.NameScan) (b : U8) (hl : s.left = 0#u8)
    (hp : s.pointer = none) (hb0 : b.val ≠ 0) (hb : b.val < 64)
    (hlit : s.literal.val + b.val + 1 < 255) :
    ∃ lit : U8, lit.val = s.literal.val + b.val + 1 ∧
      dns_message.NameScan.take s b = ok (.Ok .Tag, { s with literal := lit, left := b }) := by
  have hsat : (core.num.U8.saturating_add b 1#u8).val = b.val + 1 := by
    rw [core.num.U8.saturating_add_val_eq]; simp [U8.max_eq]; omega
  obtain ⟨lit, hlit1, hlitv⟩ := u8_add_some s.literal (core.num.U8.saturating_add b 1#u8) (by
    rw [hsat]; omega)
  refine ⟨lit, by rw [hlitv, hsat]; omega, ?_⟩
  have hand : b &&& 192#u8 = 0#u8 := by rw [and192]; simp [hb]
  have hb0' : b ≠ 0#u8 := fun h => hb0 (by rw [h]; rfl)
  have h255 : lit ≠ 255#u8 := fun h => by
    have := congrArg UScalar.val h; rw [hlitv, hsat] at this; simp at this; omega
  simp [dns_message.NameScan.take, hl, hp, hand, lift, hlit1, hb0', h255,
    Library.result_branch_ok, core.option.Option.take]
  rfl

/-- A label's length octet that brings the literal width to 255 or more. -/
theorem take_label_long (s : dns_message.NameScan) (b : U8) (hl : s.left = 0#u8)
    (hp : s.pointer = none) (hb0 : b.val ≠ 0) (hb : b.val < 64)
    (hlit : 255 ≤ s.literal.val + b.val + 1) :
    ∃ s', dns_message.NameScan.take s b = ok (.Err .Name, s') := by
  have hsat : (core.num.U8.saturating_add b 1#u8).val = b.val + 1 := by
    rw [core.num.U8.saturating_add_val_eq]; simp [U8.max_eq]; omega
  have hand : b &&& 192#u8 = 0#u8 := by rw [and192]; simp [hb]
  have hb0' : b ≠ 0#u8 := fun h => hb0 (by rw [h]; rfl)
  by_cases h255 : s.literal.val + b.val + 1 = 255
  · obtain ⟨lit, hlit1, hlitv⟩ := u8_add_some s.literal (core.num.U8.saturating_add b 1#u8) (by
      rw [hsat]; omega)
    have h255' : lit = 255#u8 := by
      apply UScalar.eq_of_val_eq; rw [hlitv, hsat]; show _ = 255; omega
    simp [dns_message.NameScan.take, hl, hp, hand, lift, hlit1, hb0', h255',
      Library.result_branch_ok, core.option.Option.take]
    exact ⟨_, rfl⟩
  · have hnone := u8_add_none s.literal (core.num.U8.saturating_add b 1#u8) (by rw [hsat]; omega)
    simp [dns_message.NameScan.take, hl, hp, hand, lift, hnone,
      Library.result_branch_err, Library.result_residual_same, core.option.Option.take]
    exact ⟨_, rfl⟩

/-- The root octet. -/
theorem take_root (s : dns_message.NameScan) (hl : s.left = 0#u8) (hp : s.pointer = none)
    (hlit : s.literal.val < 255) :
    ∃ lit : U8, lit.val = s.literal.val + 1 ∧
      dns_message.NameScan.take s 0#u8 = ok (.Ok .Root, { s with literal := lit }) := by
  have hsat : (core.num.U8.saturating_add 0#u8 1#u8).val = 1 := by
    rw [core.num.U8.saturating_add_val_eq]; simp [U8.max_eq]
  obtain ⟨lit, hlit1, hlitv⟩ := u8_add_some s.literal (core.num.U8.saturating_add 0#u8 1#u8) (by
    rw [hsat]; omega)
  refine ⟨lit, by rw [hlitv, hsat], ?_⟩
  have hand : (0#u8 : U8) &&& 192#u8 = 0#u8 := by decide
  simp [dns_message.NameScan.take, hl, hp, hand, lift, hlit1, Library.result_branch_ok,
    core.option.Option.take]
  rfl

/-- A length octet of an extended (`0x40`-`0x7F`) or reserved (`0x80`-`0xBF`)
label type. -/
theorem take_ext (s : dns_message.NameScan) (b : U8) (hl : s.left = 0#u8)
    (hp : s.pointer = none) (hb : 64 ≤ b.val) (hb' : b.val < 192) :
    ∃ s', dns_message.NameScan.take s b = ok (.Err .Name, s') := by
  by_cases h128 : b.val < 128
  · have hand : b &&& 192#u8 = 64#u8 := by
      rw [and192]; split_ifs <;> first | rfl | (exfalso; omega)
    simp [dns_message.NameScan.take, hl, hp, hand, lift, core.option.Option.take]
    exact ⟨_, rfl⟩
  · have hand : b &&& 192#u8 = 128#u8 := by
      rw [and192]; split_ifs <;> first | rfl | (exfalso; omega)
    simp [dns_message.NameScan.take, hl, hp, hand, lift, core.option.Option.take]
    exact ⟨_, rfl⟩

/-- A pointer's first octet. -/
theorem take_ptr_hi (s : dns_message.NameScan) (b : U8) (hl : s.left = 0#u8)
    (hp : s.pointer = none) (hb : 192 ≤ b.val) :
    dns_message.NameScan.take s b = ok (match s.compressed with
      | .Allowed => (.Ok .Tag, { s with pointer := some b })
      | .Refused => (.Err .Pointer, s)) := by
  have hb' : b.val < 256 := by scalar_tac
  have hand : b &&& 192#u8 = 192#u8 := by
    rw [and192]; split_ifs <;> first | rfl | (exfalso; omega)
  rcases s with ⟨r, st, lit, left, ptr, hv, c⟩
  simp only at hl hp
  subst hl hp
  cases c <;>
  · simp [dns_message.NameScan.take, hand, lift, core.option.Option.take]
    rfl

theorem and63_fin : ∀ n : Fin 256, 192 ≤ n.val → n.val &&& 63 = n.val - 192 := by
  decide +kernel

/-- The high octet's six offset bits, moved up eight bits. -/
theorem pointer_shift (hi : U8) (hhi : 192 ≤ hi.val) :
    ∃ z : U16, core.convert.num.FromU16U8.from (hi &&& 63#u8) <<< 8#i32 = ok z ∧
      z.val = (hi.val - 192) * 256 := by
  have hhi' : hi.val < 256 := by scalar_tac
  have h63 : (hi &&& 63#u8).val = hi.val - 192 := by
    rw [UScalar.val_and, show (63#u8).val = 63 from rfl]
    exact and63_fin ⟨hi.val, hhi'⟩ hhi
  have hx : (core.convert.num.FromU16U8.from (hi &&& 63#u8)).val = hi.val - 192 := by
    rw [core.convert.num.FromU16U8.from_val_eq, h63]
  obtain ⟨z, hz, hzv, -⟩ := Library.ok_of_spec
    (U16.ShiftLeft_IScalar_spec (core.convert.num.FromU16U8.from (hi &&& 63#u8)) 8#i32
      (by decide) (by decide))
  refine ⟨z, hz, ?_⟩
  rw [hzv, hx]
  simp only [show (8#i32).toNat = 8 from rfl, Nat.shiftLeft_eq, U16.size]
  have : (hi.val - 192) * 2 ^ 8 < 2 ^ U16.numBits := by
    simp [U16.numBits]; omega
  rw [Nat.mod_eq_of_lt this]
  rfl

/-- The offset a pointer's two octets name (RFC 1035 4.1.4: the low 14
bits). -/
theorem pointer_target (z : U16) (lo : U8) (n : Nat) (hz : z.val = n * 256) :
    (core.convert.num.FromUsizeU16.from (z ||| core.convert.num.FromU16U8.from lo)).val =
      n * 256 + lo.val := by
  have hlo : lo.val < 256 := by scalar_tac
  rw [core.convert.num.FromUsizeU16.from_val_eq, UScalar.val_or, hz,
    core.convert.num.FromU16U8.from_val_eq]
  have := Nat.shiftLeft_add_eq_or_of_lt (i := 8) (by simpa using hlo) n
  rw [Nat.shiftLeft_eq] at this
  simp only [show (2 : Nat) ^ 8 = 256 from rfl] at this
  omega

/-- A pointer's second octet: the offset it names, refused before the
header's end or at or after the field's own start. -/
theorem take_ptr_lo (s : dns_message.NameScan) (hi lo : U8) (hl : s.left = 0#u8)
    (hp : s.pointer = some hi) (hhi : 192 ≤ hi.val) :
    ∃ t : Usize, t.val = (hi.val - 192) * 256 + lo.val ∧
      dns_message.NameScan.take s lo = ok ((if t.val < 12 ∨ s.start.val ≤ t.val then .Err .Pointer
        else .Ok (.Pointer t)), { s with pointer := none }) := by
  obtain ⟨z, hz, hzv⟩ := pointer_shift hi hhi
  refine ⟨_, pointer_target z lo _ hzv, ?_⟩
  rcases s with ⟨r, st, lit, left, ptr, hv, c⟩
  simp only at hl hp
  subst hl hp
  simp [dns_message.NameScan.take, core.option.Option.take, lift]
  rw [hz]
  simp only [bind_ok]
  by_cases h1 : z.val ||| lo.val < 12 <;> by_cases h2 : st.val ≤ z.val ||| lo.val <;> simp [h1, h2]

theorem u8_sub_some (a b : U8) (h : b.val ≤ a.val) :
    ∃ z : U8, U8.checked_sub a b = some z ∧ z.val = a.val - b.val := by
  have hs := U8.checked_sub_bv_spec a b
  split at hs
  · rename_i z hz
    exact ⟨z, hz, hs.2.1⟩
  · omega

theorem next_some {α : Type} (sl : Slice α) (i : Nat) (hi : i < sl.val.length) :
    core.slice.iter.IteratorSliceIter.next ⟨sl, i⟩ = ok (some (sl.val[i]'hi), ⟨sl, i + 1⟩) := by
  have : i < sl.len.val := by simpa [Slice.len] using hi
  simp only [core.slice.iter.IteratorSliceIter.next, this, ↓reduceDIte]
  rfl

/-- The value the loop of `finish_name` leaves at position `k`: the suffix
length of the first label position recorded there, or what was there. -/
def written (R : List (U16 × U8)) (total : Nat) (old : Nat) (k : Nat) : Nat :=
  match R.find? (fun p => p.1.val == k) with
  | some p => total - p.2.val
  | none => old

/-- The loop of `finish_name`: every recorded label position gets the
suffix length `total - before`. -/
theorem finish_loop (sl : Slice (U16 × U8)) (total : U8) :
    ∀ (n i : Nat) (L : Std.Array U8 16384#usize), sl.val.length - i = n →
      (∀ p ∈ sl.val.drop i, p.1.val < 16384 ∧ p.2.val ≤ total.val) →
      (sl.val.drop i).Pairwise (fun a b => a.1.val ≠ b.1.val) →
      ∃ L' : Std.Array U8 16384#usize,
        dns_message.NameScan.finish_name_loop ⟨sl, i⟩ L total (.Ok true) = ok (.Ok true, L') ∧
        ∀ k < 16384, (L'.val[k]!).val = written (sl.val.drop i) total.val (L.val[k]!).val k := by
  intro n
  induction n with
  | zero =>
    intro i L hn _ _
    refine ⟨L, ?_, ?_⟩
    · rw [dns_message.NameScan.finish_name_loop]
      have : ¬ i < sl.val.length := by omega
      simp [core.slice.iter.IteratorSliceIter.next, this]
    · intro k _
      have : sl.val.drop i = [] := by simp; omega
      simp [this, written]
  | succ n ih =>
    intro i L hn hR hd
    have hi : i < sl.val.length := by omega
    obtain ⟨⟨a, bf⟩, hget⟩ : ∃ p, sl.val[i]'hi = p := ⟨_, rfl⟩
    have hdrop : sl.val.drop i = (a, bf) :: sl.val.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hi, hget]
    rw [hdrop] at hR hd
    have ha := (hR (a, bf) (by simp)).1
    have hb := (hR (a, bf) (by simp)).2
    obtain ⟨z, hz, hzv⟩ := u8_sub_some total bf hb
    have hai : (core.convert.num.FromUsizeU16.from a).val < (Std.Array.to_slice L).val.length := by
      rw [core.convert.num.FromUsizeU16.from_val_eq]; simp; omega
    let L1 : Std.Array U8 16384#usize := L.from_slice ((Std.Array.to_slice L).set_opt
      (core.convert.num.FromUsizeU16.from a) (some z))
    have hL1 : L1.val = L.val.set a.val z := by
      show (L.from_slice _).val = _
      rw [Array.from_slice_val _ _ (by simp [Slice.set_opt_val_eq, Array.to_slice])]
      simp [Slice.set_opt_val_eq, Array.to_slice, set_opt_some,
        core.convert.num.FromUsizeU16.from_val_eq]
    obtain ⟨L', hL', hv⟩ := ih (i + 1) L1 (by omega) (fun p hp => hR p (by simp [hp]))
      (List.Pairwise.of_cons hd)
    refine ⟨L', ?_, ?_⟩
    · rw [dns_message.NameScan.finish_name_loop, next_some sl i hi, bind_ok]
      simp only [hget]
      have hai2 : a.val < L.val.length := by simp; omega
      simp [core.result.Result.is_ok, lift, Array.to_slice_mut, core.slice.Slice.get_mut,
        Slice.getElem?_Usize_eq, hz, core.convert.num.FromUsizeU16.from_val_eq, Array.to_slice,
        List.getElem?_eq_getElem hai2]
      exact hL'
    · intro k hk
      rw [hv k hk]
      have hlen : a.val < L.val.length := by simp; omega
      by_cases hka : a.val = k
      · subst hka
        have hnot : (sl.val.drop (i + 1)).find? (fun p => p.1.val == a.val) = none := by
          rw [List.find?_eq_none]
          intro p hp
          have := List.rel_of_pairwise_cons hd hp
          simp only [beq_iff_eq]
          exact fun h => this h.symm
        have hset : L1.val[a.val]! = z := by
          rw [hL1, List.getElem!_eq_getElem?_getD, List.getElem?_set_self hlen]; rfl
        simp [written, hdrop, hnot, hset, hzv]
      · have hset : L1.val[k]! = L.val[k]! := by
          rw [hL1, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
            List.getElem?_set_ne hka]
        simp [written, hdrop, hset, hka]

/-- The end of a name field: when the literal width and the suffix fit 255
octets, every label position kept gets its suffix length. -/
theorem finish_ok (s : dns_message.NameScan) (suffix : U8) (L : Std.Array U8 16384#usize)
    (B : Std.Array (U16 × U8) 128#usize) (hlit : s.literal.val + suffix.val ≤ 255)
    (hh : s.have.val ≤ 128)
    (hR : ∀ p ∈ B.val.take s.have.val, p.1.val < 16384 ∧ p.2.val ≤ s.literal.val + suffix.val)
    (hd : (B.val.take s.have.val).Pairwise (fun a b => a.1.val ≠ b.1.val)) :
    ∃ L' : Std.Array U8 16384#usize,
      dns_message.NameScan.finish_name s suffix L B = ok (.Ok true, L') ∧
      ∀ k < 16384, (L'.val[k]!).val =
        written (B.val.take s.have.val) (s.literal.val + suffix.val) (L.val[k]!).val k := by
  obtain ⟨t, ht, htv⟩ := u8_add_some s.literal suffix hlit
  let sl : Slice (U16 × U8) := Slice.from (B.val.take s.have.val) (by simp; scalar_tac)
  obtain ⟨L', hL', hv⟩ := finish_loop sl t sl.val.length 0 L (by simp)
    (by simpa [sl, htv] using hR) (by simpa [sl] using hd)
  refine ⟨L', ?_, ?_⟩
  · have hle : s.have.val ≤ (Std.Array.to_slice B).val.length := by simp; omega
    simp only [dns_message.NameScan.finish_name, lift, bind_ok, ht, core.option.Option.ok_or,
      Library.result_branch_ok, core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice]
    simp [core.slice.index.SliceIndexRangeToUsizeSlice.get, hle,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, Array.to_slice]
    simp only [hh, ↓reduceIte, bind_ok, Library.result_branch_ok]
    exact hL'
  · intro k hk
    rw [hv k hk]
    simp [sl, htv]

/-- The end of a name field whose literal width and suffix pass 255 octets. -/
theorem finish_long (s : dns_message.NameScan) (suffix : U8) (L : Std.Array U8 16384#usize)
    (B : Std.Array (U16 × U8) 128#usize) (hlit : 255 < s.literal.val + suffix.val) :
    dns_message.NameScan.finish_name s suffix L B = ok (.Err .Name, L) := by
  simp [dns_message.NameScan.finish_name, lift, u8_add_none _ _ hlit, core.option.Option.ok_or,
    Library.result_branch_err, Library.result_residual_same]

/-! ## `advance_byte`: the label position, then the octet -/

/-- At a tag, a position inside the pointer window is kept first. -/
theorem advance_tag (s : dns_message.NameScan) (b : U8) (off : Usize)
    (L : Std.Array U8 16384#usize) (B : Std.Array (U16 × U8) 128#usize)
    (hl : s.left = 0#u8) (hp : s.pointer = none) (hh : s.have.val < 128) :
    ∃ (h1 : Usize) (B1 : Std.Array (U16 × U8) 128#usize),
      h1.val = s.have.val + (if off.val < 16384 then 1 else 0) ∧
      B1.val = (if off.val < 16384 then B.val.set s.have.val (UScalar.cast .U16 off, s.literal)
        else B.val) ∧
      dns_message.NameScan.advance_byte s b off L B = (do
        let (r, s2, L2) ← dns_message.NameScan.octet { s with «have» := h1 } b L B1
        ok (r, s2, L2, B1)) := by
  have hat : dns_message.NameScan.at_tag s = ok true := by
    simp [dns_message.NameScan.at_tag, hl, hp]
  by_cases hw : off.val < 16384
  · obtain ⟨h1, B1, hh1, hB1, hrec⟩ := record_ok s off B hh
    refine ⟨h1, B1, by simp [hw, hh1], by simp [hw, hB1], ?_⟩
    have hlt : off < Slice.len (Std.Array.to_slice L) := by
      simp [UScalar.lt_equiv, Slice.len, Array.to_slice]; omega
    simp [dns_message.NameScan.advance_byte, hat, lift, hlt, hrec, Library.result_branch_ok, hw]
  · refine ⟨s.have, B, by simp [hw], by simp [hw], ?_⟩
    have hlt : ¬ off < Slice.len (Std.Array.to_slice L) := by
      simp [UScalar.lt_equiv, Slice.len, Array.to_slice]; omega
    simp [dns_message.NameScan.advance_byte, hat, lift, hlt, hw]

/-- After a pointer's first octet, the second goes to the octet step directly. -/
theorem advance_ptr (s : dns_message.NameScan) (b : U8) (off : Usize)
    (L : Std.Array U8 16384#usize) (B : Std.Array (U16 × U8) 128#usize)
    (hi : U8) (hp : s.pointer = some hi) :
    dns_message.NameScan.advance_byte s b off L B = (do
        let (r, s2, L2) ← dns_message.NameScan.octet s b L B
        ok (r, s2, L2, B)) := by
  have hat : dns_message.NameScan.at_tag s = ok false := by
    simp [dns_message.NameScan.at_tag, hp]
  simp [dns_message.NameScan.advance_byte, hat]

theorem u8_sat_sub_val (x y : U8) : (core.num.U8.saturating_sub x y).val = x.val - y.val := by
  have hx : x.val < 256 := by scalar_tac
  simp only [core.num.U8.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
  simp only [UScalar.val] at hx
  simp only [UScalarTy.U8_numBits_eq]
  omega

/-! ## Folding the octets of a field -/

/-- The scan's state between octets: the scan, the suffix lengths at label
positions, the label positions of this field, and the next offset. -/
abbrev St := dns_message.NameScan × Std.Array U8 16384#usize × Std.Array (U16 × U8) 128#usize × Usize

/-- One octet while the field is open: `NameScan::byte` at the next offset.
Once the field has ended or failed, the octets are not the field's. -/
def step (st : St) (b : U8) : Result St :=
  match st.1.result with
  | .Ok false => do
    let (s, L, B) ← dns_message.NameScan.byte st.1 b st.2.2.2 st.2.1 st.2.2.1
    let o ← st.2.2.2 + 1#usize
    ok (s, L, B, o)
  | _ => ok st

theorem fold_done (st : St) (h : st.1.result ≠ .Ok false) :
    ∀ l : List U8, List.foldlM step st l = ok st := by
  intro l
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hs : step st b = ok st := by
      unfold step
      split
      · rename_i hr; exact absurd hr h
      · rfl
    simp only [List.foldlM_cons, hs, bind_tc_ok, ih]

theorem usize_succ (o : Usize) (h : o.val + 1 ≤ Usize.max) :
    ∃ o' : Usize, o + 1#usize = ok o' ∧ o'.val = o.val + 1 := by
  obtain ⟨o', ho, hv⟩ := Library.ok_of_spec (Usize.add_spec (x := o) (y := 1#usize) (by simpa using h))
  exact ⟨o', ho, by simpa using hv⟩

theorem step_open (s : dns_message.NameScan) (L : Std.Array U8 16384#usize)
    (B : Std.Array (U16 × U8) 128#usize) (off : Usize) (b : U8) (hr : s.result = .Ok false)
    (ho : off.val + 1 ≤ Usize.max) :
    ∃ o' : Usize, o'.val = off.val + 1 ∧ step (s, L, B, off) b = (do
      let (s', L', B') ← dns_message.NameScan.byte s b off L B
      ok (s', L', B', o')) := by
  obtain ⟨o', ho', hv⟩ := usize_succ off ho
  refine ⟨o', hv, ?_⟩
  unfold step
  simp only [hr]
  cases dns_message.NameScan.byte s b off L B <;> simp [ho']

/-! ## `octet` and `byte` -/

theorem octet_tag (s s2 : dns_message.NameScan) (b : U8) (L : Std.Array U8 16384#usize)
    (B : Std.Array (U16 × U8) 128#usize)
    (ht : dns_message.NameScan.take s b = ok (.Ok .Tag, s2)) :
    dns_message.NameScan.octet s b L B = ok (.Ok false, s2, L) := by
  simp [dns_message.NameScan.octet, ht, Library.result_branch_ok]

theorem octet_err (s s2 : dns_message.NameScan) (b : U8) (L : Std.Array U8 16384#usize)
    (B : Std.Array (U16 × U8) 128#usize) (e : dns_message.Error)
    (ht : dns_message.NameScan.take s b = ok (.Err e, s2)) :
    dns_message.NameScan.octet s b L B = ok (.Err e, s2, L) := by
  simp [dns_message.NameScan.octet, ht, Library.result_branch_err, Library.result_residual_same]

theorem octet_root (s s2 : dns_message.NameScan) (b : U8) (L : Std.Array U8 16384#usize)
    (B : Std.Array (U16 × U8) 128#usize)
    (ht : dns_message.NameScan.take s b = ok (.Ok .Root, s2)) :
    dns_message.NameScan.octet s b L B = (do
      let (r, L1) ← dns_message.NameScan.finish_name s2 0#u8 L B
      ok (r, s2, L1)) := by
  simp [dns_message.NameScan.octet, ht, Library.result_branch_ok]

theorem octet_ptr (s s2 : dns_message.NameScan) (b : U8) (L : Std.Array U8 16384#usize)
    (B : Std.Array (U16 × U8) 128#usize) (t : Usize) (htl : t.val < 16384)
    (ht : dns_message.NameScan.take s b = ok (.Ok (.Pointer t), s2)) :
    dns_message.NameScan.octet s b L B =
      if L.val[t.val]! = 0#u8 then ok (.Err .Pointer, s2, L) else (do
        let (r, L1) ← dns_message.NameScan.finish_name s2 (L.val[t.val]!) L B
        ok (r, s2, L1)) := by
  have hlt : t.val < L.val.length := by simp; omega
  simp [dns_message.NameScan.octet, ht, Library.result_branch_ok, lift, core.slice.Slice.get,
    Slice.getElem?_Usize_eq, Array.to_slice, List.getElem?_eq_getElem hlt,
    List.getElem!_eq_getElem?_getD]

/-- `NameScan::byte` while the field is open is `advance_byte`, its result
kept in the scan. -/
theorem byte_open (s : dns_message.NameScan) (b : U8) (off : Usize)
    (L : Std.Array U8 16384#usize) (B : Std.Array (U16 × U8) 128#usize)
    (hr : s.result = .Ok false) :
    dns_message.NameScan.byte s b off L B = (do
      let (r, s1, L1, B1) ← dns_message.NameScan.advance_byte s b off L B
      ok ({ s1 with result := r }, L1, B1)) := by
  have hs : { s with result := core.result.Result.Ok false } = s := by
    cases s; simp_all
  simp [dns_message.NameScan.byte, hr, hs]

/-! ## One octet of the fold -/

theorem fold_cons (st st' : St) (b : U8) (l : List U8) (h : step st b = ok st') :
    List.foldlM step st (b :: l) = List.foldlM step st' l := by
  simp only [List.foldlM_cons, h, bind_tc_ok]

/-- A label's length octet at a tag. -/
theorem step_label (s : dns_message.NameScan) (L : Std.Array U8 16384#usize)
    (B : Std.Array (U16 × U8) 128#usize) (off : Usize) (b : U8)
    (hr : s.result = .Ok false) (hl : s.left = 0#u8) (hp : s.pointer = none)
    (hh : s.have.val < 128) (hb0 : b.val ≠ 0) (hb : b.val < 64)
    (hlit : s.literal.val + b.val + 1 < 255) (ho : off.val + 1 ≤ Usize.max) :
    ∃ (s' : dns_message.NameScan) (B' : Std.Array (U16 × U8) 128#usize) (o' : Usize),
      step (s, L, B, off) b = ok (s', L, B', o') ∧ o'.val = off.val + 1 ∧
      s'.result = .Ok false ∧ s'.left = b ∧ s'.pointer = none ∧ s'.start = s.start ∧
      s'.compressed = s.compressed ∧ s'.literal.val = s.literal.val + b.val + 1 ∧
      s'.have.val = s.have.val + (if off.val < 16384 then 1 else 0) ∧
      B'.val = (if off.val < 16384 then B.val.set s.have.val (UScalar.cast .U16 off, s.literal)
        else B.val) := by
  obtain ⟨o', ho', hstep⟩ := step_open s L B off b hr ho
  obtain ⟨h1, B1, hh1, hB1, hadv⟩ := advance_tag s b off L B hl hp hh
  obtain ⟨lit, hlitv, htake⟩ := take_label { s with «have» := h1 } b hl hp hb0 hb hlit
  have hoct := octet_tag _ _ b L B1 htake
  refine ⟨{ { s with «have» := h1 } with literal := lit, left := b, result := .Ok false }, B1, o',
    ?_, ho', rfl, rfl, hp, rfl, rfl, hlitv, hh1, hB1⟩
  rw [hstep, byte_open s b off L B hr, hadv, hoct]
  simp

/-- A pointer's first octet at a tag, in a field that may end in one. -/
theorem step_ptr_hi (s : dns_message.NameScan) (L : Std.Array U8 16384#usize)
    (B : Std.Array (U16 × U8) 128#usize) (off : Usize) (b : U8)
    (hr : s.result = .Ok false) (hl : s.left = 0#u8) (hp : s.pointer = none)
    (hh : s.have.val < 128) (hb : 192 ≤ b.val) (hc : s.compressed = .Allowed)
    (ho : off.val + 1 ≤ Usize.max) :
    ∃ (s' : dns_message.NameScan) (B' : Std.Array (U16 × U8) 128#usize) (o' : Usize),
      step (s, L, B, off) b = ok (s', L, B', o') ∧ o'.val = off.val + 1 ∧
      s'.result = .Ok false ∧ s'.left = 0#u8 ∧ s'.pointer = some b ∧ s'.start = s.start ∧
      s'.compressed = s.compressed ∧ s'.literal = s.literal ∧
      s'.have.val = s.have.val + (if off.val < 16384 then 1 else 0) ∧
      B'.val = (if off.val < 16384 then B.val.set s.have.val (UScalar.cast .U16 off, s.literal)
        else B.val) := by
  rcases s with ⟨r0, st0, lit0, left0, ptr0, hv0, c0⟩
  simp only at hc
  subst hc
  obtain ⟨o', ho', hstep⟩ := step_open _ L B off b hr ho
  obtain ⟨h1, B1, hh1, hB1, hadv⟩ := advance_tag _ b off L B hl hp hh
  have htake := take_ptr_hi ⟨r0, st0, lit0, left0, ptr0, h1, .Allowed⟩ b hl hp hb
  have hoct := octet_tag _ _ b L B1 htake
  refine ⟨⟨.Ok false, st0, lit0, left0, some b, h1, .Allowed⟩, B1, o', ?_, ho', rfl, ?_, rfl, rfl,
    rfl, rfl, ?_, ?_⟩
  · rw [hstep, byte_open _ b off L B hr, hadv, hoct]
    simp
  · simpa using hl
  · simpa using hh1
  · simpa using hB1

/-- An octet at a tag that the scan refuses: a label too long for the
literal width, an extended or reserved label type, or a pointer where none
may be. -/
theorem step_tag_err (s : dns_message.NameScan) (L : Std.Array U8 16384#usize)
    (B : Std.Array (U16 × U8) 128#usize) (off : Usize) (b : U8)
    (hr : s.result = .Ok false) (hl : s.left = 0#u8) (hp : s.pointer = none)
    (hh : s.have.val < 128) (ho : off.val + 1 ≤ Usize.max)
    (hbad : ∀ h1 : Usize, ∃ e s2,
      dns_message.NameScan.take { s with «have» := h1 } b = ok (.Err e, s2)) :
    ∃ st', step (s, L, B, off) b = ok st' ∧ st'.1.result ≠ .Ok false ∧
      st'.1.result ≠ .Ok true := by
  obtain ⟨o', ho', hstep⟩ := step_open s L B off b hr ho
  obtain ⟨h1, B1, hh1, hB1, hadv⟩ := advance_tag s b off L B hl hp hh
  obtain ⟨e, s2, htake⟩ := hbad h1
  have hoct := octet_err _ _ b L B1 e htake
  refine ⟨({ s2 with result := .Err e }, L, B1, o'), ?_, ?_, ?_⟩
  · rw [hstep, byte_open s b off L B hr, hadv, hoct]
    simp
  · simp
  · simp

theorem take_set_succ' {α : Type} (l : List α) (h : Nat) (x : α) (hh : h < l.length) :
    (l.set h x).take (h + 1) = l.take h ++ [x] :=
  Library.take_set_succ l h x hh

/-- The root octet at a tag ends the field: its position is kept, and every
label position of the field gets its suffix length. -/
theorem step_root (s : dns_message.NameScan) (L : Std.Array U8 16384#usize)
    (B : Std.Array (U16 × U8) 128#usize) (off : Usize)
    (hr : s.result = .Ok false) (hl : s.left = 0#u8) (hp : s.pointer = none)
    (hh : s.have.val < 128) (hlit : s.literal.val < 255) (ho : off.val + 1 ≤ Usize.max)
    (hR : ∀ p ∈ B.val.take s.have.val, p.1.val < 16384 ∧ p.2.val ≤ s.literal.val)
    (hd : (B.val.take s.have.val).Pairwise (fun a b => a.1.val ≠ b.1.val))
    (hnew : ∀ p ∈ B.val.take s.have.val, p.1.val < off.val) :
    ∃ (s' : dns_message.NameScan) (L' : Std.Array U8 16384#usize)
      (B' : Std.Array (U16 × U8) 128#usize) (o' : Usize),
      step (s, L, B, off) 0#u8 = ok (s', L', B', o') ∧ o'.val = off.val + 1 ∧
      s'.result = .Ok true ∧
      B'.val.take s'.have.val = B.val.take s.have.val ++
        (if off.val < 16384 then [(UScalar.cast .U16 off, s.literal)] else []) ∧
      ∀ k < 16384, (L'.val[k]!).val =
        written (B'.val.take s'.have.val) (s.literal.val + 1) (L.val[k]!).val k := by
  obtain ⟨o', ho', hstep⟩ := step_open s L B off 0#u8 hr ho
  obtain ⟨h1, B1, hh1, hB1, hadv⟩ := advance_tag s 0#u8 off L B hl hp hh
  obtain ⟨lit, hlitv, htake⟩ := take_root { s with «have» := h1 } hl hp hlit
  have hoct := octet_root _ _ 0#u8 L B1 htake
  have hBt : B1.val.take h1.val = B.val.take s.have.val ++
      (if off.val < 16384 then [(UScalar.cast .U16 off, s.literal)] else []) := by
    rw [hB1, hh1]
    by_cases hw : off.val < 16384
    · simp only [hw, ↓reduceIte]
      exact take_set_succ' _ _ _ (by simp; omega)
    · simp [hw]
  have hcast : off.val < 16384 → (UScalar.cast .U16 off).val = off.val := by
    intro hw; rw [UScalar.cast_val_eq]; simp; omega
  have hh1' : h1.val ≤ 128 := by split_ifs at hh1 <;> omega
  obtain ⟨L', hfin, hL'⟩ := finish_ok { { s with «have» := h1 } with literal := lit } 0#u8 L B1
    (by simp only; rw [hlitv]; simp; omega) (by simp only; exact hh1')
    (by
      simp only
      rw [hBt]
      intro p hp'
      rcases List.mem_append.mp hp' with hp' | hp'
      · have := hR p hp'; rw [hlitv]; simp; omega
      · split at hp'
        · rename_i hw
          simp at hp'; subst hp'; rw [hcast hw, hlitv]; simp; omega
        · simp at hp')
    (by
      simp only
      rw [hBt]
      split
      · rename_i hw
        refine List.pairwise_append.mpr ⟨hd, by simp, ?_⟩
        intro a ha c hc
        simp at hc; subst hc
        have := hnew a ha
        rw [hcast hw]; omega
      · simpa using hd)
  refine ⟨{ { { s with «have» := h1 } with literal := lit } with result := .Ok true }, L', B1, o',
    ?_, ho', rfl, hBt, ?_⟩
  · rw [hstep, byte_open s 0#u8 off L B hr, hadv, hoct]
    simp [hfin]
  · intro k hk
    rw [hL' k hk]
    simp [hlitv]

/-- A pointer's second octet ends the field: refused when the offset it
names is not a label position an earlier field kept, or when the name it
completes is longer than 255 octets; otherwise every label position of the
field gets its suffix length. -/
theorem step_ptr_lo (s : dns_message.NameScan) (L : Std.Array U8 16384#usize)
    (B : Std.Array (U16 × U8) 128#usize) (off : Usize) (hi lo : U8)
    (hr : s.result = .Ok false) (hl : s.left = 0#u8) (hp : s.pointer = some hi)
    (hhi : 192 ≤ hi.val) (hh : s.have.val ≤ 128) (ho : off.val + 1 ≤ Usize.max)
    (hR : ∀ p ∈ B.val.take s.have.val, p.1.val < 16384 ∧ p.2.val ≤ s.literal.val)
    (hd : (B.val.take s.have.val).Pairwise (fun a b => a.1.val ≠ b.1.val)) :
    ∃ st' : St, step (s, L, B, off) lo = ok st' ∧ st'.2.2.2.val = off.val + 1 ∧
      st'.2.2.1 = B ∧ st'.1.have = s.have ∧ st'.1.result ≠ .Ok false ∧
      let t := (hi.val - 192) * 256 + lo.val
      if t < 12 ∨ s.start.val ≤ t ∨ (L.val[t]!).val = 0 ∨ 255 < s.literal.val + (L.val[t]!).val then
        st'.1.result ≠ .Ok true
      else st'.1.result = .Ok true ∧ ∀ k < 16384, (st'.2.1.val[k]!).val =
        written (B.val.take s.have.val) (s.literal.val + (L.val[t]!).val) (L.val[k]!).val k := by
  obtain ⟨o', ho', hstep⟩ := step_open s L B off lo hr ho
  have hadv := advance_ptr s lo off L B hi hp
  obtain ⟨t, htv, htake⟩ := take_ptr_lo s hi lo hl hp hhi
  have hlo : lo.val < 256 := by scalar_tac
  have hhi' : hi.val < 256 := by scalar_tac
  have ht16 : t.val < 16384 := by rw [htv]; omega
  by_cases hbad : t.val < 12 ∨ s.start.val ≤ t.val
  · rw [ite_eq_left hbad] at htake
    have hoct := octet_err _ _ lo L B .Pointer htake
    refine ⟨({ { s with pointer := none } with result := .Err .Pointer }, L, B, o'), ?_, ho',
      rfl, rfl, by simp, ?_⟩
    · rw [hstep, byte_open s lo off L B hr, hadv, hoct]; simp
    · simp only
      rw [← htv, ite_eq_left (by omega)]
      simp
  · rw [ite_eq_right hbad] at htake
    have hoct := octet_ptr _ _ lo L B t ht16 htake
    by_cases hz : L.val[t.val]! = 0#u8
    · rw [ite_eq_left hz] at hoct
      refine ⟨({ { s with pointer := none } with result := .Err .Pointer }, L, B, o'), ?_, ho',
        rfl, rfl, by simp, ?_⟩
      · rw [hstep, byte_open s lo off L B hr, hadv, hoct]; simp
      · simp only
        rw [← htv, ite_eq_left (by right; right; left; rw [hz]; rfl)]
        simp
    · rw [ite_eq_right hz] at hoct
      by_cases hlong : 255 < s.literal.val + (L.val[t.val]!).val
      · have hfin := finish_long { s with pointer := none } (L.val[t.val]!) L B hlong
        rw [hfin] at hoct
        refine ⟨({ { s with pointer := none } with result := .Err .Name }, L, B, o'), ?_, ho',
          rfl, rfl, by simp, ?_⟩
        · rw [hstep, byte_open s lo off L B hr, hadv, hoct]; simp
        · simp only
          rw [← htv, ite_eq_left (by right; right; right; exact hlong)]
          simp
      · obtain ⟨L', hfin, hL'⟩ := finish_ok { s with pointer := none } (L.val[t.val]!) L B
          (by simp only; omega) (by simp only; exact hh)
          (by simp only; intro p hp'; have := hR p hp'; omega)
          (by simp only; exact hd)
        rw [hfin] at hoct
        refine ⟨({ { s with pointer := none } with result := .Ok true }, L', B, o'), ?_, ho',
          rfl, rfl, by simp, ?_⟩
        · rw [hstep, byte_open s lo off L B hr, hadv, hoct]; simp
        · simp only
          have hz' : (L.val[t.val]!).val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq (by rw [h]; rfl))
          rw [← htv, ite_eq_right (by omega)]
          exact ⟨trivial, fun k hk => by rw [hL' k hk]⟩

/-- The payload octets of a label, all of them. -/
theorem payload_fold (L : Std.Array U8 16384#usize) (B : Std.Array (U16 × U8) 128#usize) :
    ∀ (l : List U8) (s : dns_message.NameScan) (off : Usize),
      s.result = .Ok false → s.pointer = none → s.left.val = l.length →
      off.val + l.length ≤ Usize.max →
      ∃ o' : Usize, o'.val = off.val + l.length ∧
        List.foldlM step (s, L, B, off) l = ok ({ s with left := 0#u8 }, L, B, o') := by
  intro l
  induction l with
  | nil =>
    intro s off _ _ hl _
    refine ⟨off, rfl, ?_⟩
    have : s.left = 0#u8 := UScalar.eq_of_val_eq (by simpa using hl)
    have hs : { s with left := 0#u8 } = s := by cases s; simp_all
    rw [hs]; rfl
  | cons b l ih =>
    intro s off hr hp hl ho
    have hl0 : s.left ≠ 0#u8 := fun h => by rw [h] at hl; simp at hl
    obtain ⟨o1, ho1, hstep⟩ := step_open s L B off b hr (by simp at ho; omega)
    rw [byte_payload s b off L B hr hl0] at hstep
    simp only [bind_ok] at hstep
    have hsub : (core.num.U8.saturating_sub s.left 1#u8).val = l.length := by
      rw [u8_sat_sub_val]; simp at hl ⊢; omega
    obtain ⟨o', ho', hfold⟩ := ih { s with left := core.num.U8.saturating_sub s.left 1#u8 } o1
      hr hp hsub (by simp at ho; omega)
    refine ⟨o', by simp; omega, ?_⟩
    rw [fold_cons _ _ b l hstep, hfold]

/-- The payload octets of a label, cut short: the field stays open. -/
theorem payload_cut (L : Std.Array U8 16384#usize) (B : Std.Array (U16 × U8) 128#usize) :
    ∀ (l : List U8) (s : dns_message.NameScan) (off : Usize),
      s.result = .Ok false → s.pointer = none → l.length ≤ s.left.val →
      off.val + l.length ≤ Usize.max →
      ∃ st : St, List.foldlM step (s, L, B, off) l = ok st ∧ st.1.result = .Ok false := by
  intro l
  induction l with
  | nil => intro s off hr _ _ _; exact ⟨_, rfl, hr⟩
  | cons b l ih =>
    intro s off hr hp hl ho
    have hl0 : s.left ≠ 0#u8 := fun h => by rw [h] at hl; simp at hl
    obtain ⟨o1, ho1, hstep⟩ := step_open s L B off b hr (by simp at ho; omega)
    rw [byte_payload s b off L B hr hl0] at hstep
    simp only [bind_ok] at hstep
    have hsub : l.length ≤ (core.num.U8.saturating_sub s.left 1#u8).val := by
      rw [u8_sat_sub_val]; simp at hl ⊢; omega
    obtain ⟨st, hfold, hst⟩ := ih { s with left := core.num.U8.saturating_sub s.left 1#u8 } o1
      hr hp hsub (by simp at ho; omega)
    exact ⟨st, by rw [fold_cons _ _ b l hstep, hfold], hst⟩

/-! ## The spec's side: octets, labels, the table -/

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)

theorem octet_wire (msg : List U8) (q : Nat) (h : q < msg.length) :
    Dns.octet wire(msg) q = (msg[q]!).val := by
  simp only [Dns.octet, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem h, Option.map_some, Option.getD_some,
    List.getElem!_eq_getElem?_getD]
  rfl

theorem slice_wire (msg : List U8) (i n : Nat) :
    Dns.slice wire(msg) i n = wire((msg.drop i).take n) := by
  simp [Dns.slice, List.map_drop, List.map_take]

/-- The literal width of in-line labels: each label's octets and its length
octet. -/
def lits (prev : List (Nat × Dns.Label)) : Nat := (prev.map (fun e => e.2.length + 1)).sum

theorem lits_append (a b : List (Nat × Dns.Label)) : lits (a ++ b) = lits a + lits b := by
  simp [lits]

theorem lits_single (q : Nat) (l : Dns.Label) : lits [(q, l)] = l.length + 1 := by simp [lits]

theorem lits_cons (e : Nat × Dns.Label) (P : List (Nat × Dns.Label)) :
    lits (e :: P) = e.2.length + 1 + lits P := by simp [lits]

theorem lits_nil : lits [] = 0 := rfl

theorem wireLength_cons (l : Dns.Label) (n : Dns.Name) :
    Dns.Name.wireLength (l :: n) = l.length + 1 + Dns.Name.wireLength n := by
  simp [Dns.Name.wireLength]

theorem wireLength_append (r : List (Nat × Dns.Label)) (tail : Dns.Name) :
    Dns.Name.wireLength (r.map Prod.snd ++ tail) = lits r + Dns.Name.wireLength tail := by
  induction r with
  | nil => simp [lits]
  | cons e r ih =>
    simp only [List.map_cons, List.cons_append, wireLength_cons, ih, lits, List.sum_cons]
    omega

theorem wireLength_pos (n : Dns.Name) : 1 ≤ Dns.Name.wireLength n := by
  induction n with
  | nil => simp [Dns.Name.wireLength]
  | cons l n ih => rw [wireLength_cons]; omega

/-- The label positions a field keeps, with the literal width before each:
those inside the pointer window. -/
def recs : List (Nat × Dns.Label) → Nat → List (Nat × Nat)
  | [], _ => []
  | (p, l) :: r, a => (if p < 16384 then [(p, a)] else []) ++ recs r (a + l.length + 1)

theorem recs_append (P : List (Nat × Dns.Label)) (q : Nat) (l : Dns.Label) :
    ∀ a, recs (P ++ [(q, l)]) a = recs P a ++ (if q < 16384 then [(q, a + lits P)] else []) := by
  induction P with
  | nil => intro a; simp [recs, lits]
  | cons e P ih =>
    intro a
    obtain ⟨p, m⟩ := e
    simp only [List.cons_append, recs, ih, List.append_assoc, lits_cons]
    have : a + m.length + 1 + lits P = a + (m.length + 1 + lits P) := by omega
    rw [this]

theorem recs_mem (P : List (Nat × Dns.Label)) :
    ∀ a x, x ∈ recs P a → x.1 < 16384 ∧ (∃ e ∈ P, e.1 = x.1) ∧ a ≤ x.2 ∧ x.2 < a + lits P := by
  induction P with
  | nil => intro a x hx; simp [recs] at hx
  | cons e P ih =>
    intro a x hx
    obtain ⟨p, m⟩ := e
    simp only [recs, List.mem_append] at hx
    rcases hx with hx | hx
    · split at hx
      · simp at hx; subst hx; simp [lits]; omega
      · simp at hx
    · obtain ⟨h1, ⟨e, he, he1⟩, h2, h3⟩ := ih _ x hx
      refine ⟨h1, ⟨e, by simp [he], he1⟩, by omega, ?_⟩
      simp [lits] at h3 ⊢; omega

/-- What the scan keeps, read back as numbers. -/
abbrev vals (R : List (U16 × U8)) : List (Nat × Nat) := R.map (fun x => (x.1.val, x.2.val))

/-- The value `written` leaves, on a list of numbers. -/
def writtenN (R : List (Nat × Nat)) (total old k : Nat) : Nat :=
  match R.find? (fun p => p.1 == k) with
  | some p => total - p.2
  | none => old

theorem written_eq (R : List (U16 × U8)) (total old k : Nat) :
    written R total old k = writtenN (vals R) total old k := by
  simp only [written, writtenN, List.find?_map]
  rw [show ((fun p : Nat × Nat => p.1 == k) ∘ fun x : U16 × U8 => (x.1.val, x.2.val)) =
    fun p => p.1.val == k from rfl]
  cases R.find? (fun p => p.1.val == k) <;> rfl

theorem writtenN_skip (x : Nat × Nat) (R : List (Nat × Nat)) (total old k : Nat) (h : x.1 ≠ k) :
    writtenN (x :: R) total old k = writtenN R total old k := by
  have : (x.1 == k) = false := by simp [h]
  simp [writtenN, List.find?_cons, this]

theorem writtenN_hit (x : Nat × Nat) (R : List (Nat × Nat)) (total old : Nat) :
    writtenN (x :: R) total old x.1 = total - x.2 := by
  simp [writtenN, List.find?_cons]

theorem writtenN_nil (total old k : Nat) : writtenN [] total old k = old := rfl

/-- The suffix lengths a field leaves are the wire lengths of the spec's new
table entries, and every other position keeps its old value. -/
theorem table_rep (tbl : Dns.Table) (tpos : Nat) (tail : Dns.Name) (k : Nat) (hk : k < 16384)
    (old : Nat)
    (hold : old = match List.lookup k tbl with | some n => Dns.Name.wireLength n | none => 0) :
    ∀ (P : List (Nat × Dns.Label)) (a : Nat),
      writtenN (recs P a ++ (if tpos < 16384 then [(tpos, a + lits P)] else []))
          (a + lits P + Dns.Name.wireLength tail) old k =
        match List.lookup k (Dns.suffixEntries P tail ++ (tpos, tail) :: tbl) with
        | some n => Dns.Name.wireLength n
        | none => 0 := by
  intro P
  induction P with
  | nil =>
    intro a
    simp only [recs, List.nil_append, Dns.suffixEntries, lits_nil, Nat.add_zero]
    by_cases hkt : k = tpos
    · subst hkt
      simp only [hk, ↓reduceIte]
      rw [show k = (k, a).1 from rfl, writtenN_hit]
      simp [List.lookup]
    · have hkt' : (k == tpos) = false := by simp [hkt]
      have hT : writtenN (if tpos < 16384 then [(tpos, a)] else []) (a + Dns.Name.wireLength tail)
          old k = old := by
        split
        · rw [writtenN_skip _ _ _ _ _ (Ne.symm hkt)]; rfl
        · rfl
      rw [hT, hold]
      simp [List.lookup, hkt']
  | cons e P ih =>
    intro a
    obtain ⟨p, l⟩ := e
    simp only [recs, Dns.suffixEntries, List.append_assoc, List.cons_append, lits_cons]
    by_cases hkp : k = p
    · subst hkp
      simp only [hk, ↓reduceIte, List.singleton_append]
      rw [show k = (k, a).1 from rfl, writtenN_hit]
      simp only [List.lookup, beq_self_eq_true]
      rw [wireLength_cons, wireLength_append]
      omega
    · have hkp' : (k == p) = false := by simp [hkp]
      have hT : ∀ R : List (Nat × Nat), writtenN ((if p < 16384 then [(p, a)] else []) ++ R)
          (a + (l.length + 1 + lits P) + Dns.Name.wireLength tail) old k =
          writtenN R (a + l.length + 1 + lits P + Dns.Name.wireLength tail) old k := by
        intro R
        have he : a + (l.length + 1 + lits P) = a + l.length + 1 + lits P := by omega
        rw [he]
        split
        · rw [List.singleton_append, writtenN_skip _ _ _ _ _ (Ne.symm hkp)]
        · rfl
      rw [hT]
      have hih := ih (a + l.length + 1)
      rw [show a + l.length + 1 + lits P = a + (l.length + 1 + lits P) by omega] at hih
      rw [show a + l.length + 1 + lits P = a + (l.length + 1 + lits P) by omega]
      rw [hih]
      simp [List.lookup, hkp']

/-! ## The field, label by label -/

theorem window_cons (msg : List U8) (q limit : Nat) (hq : q < limit) (hl : limit ≤ msg.length) :
    (msg.drop q).take (limit - q) = msg[q]! :: (msg.drop (q + 1)).take (limit - (q + 1)) := by
  have hq' : q < msg.length := by omega
  rw [List.drop_eq_getElem_cons hq', show limit - q = (limit - (q + 1)) + 1 by omega,
    List.take_succ_cons, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hq']
  rfl

theorem window_split (msg : List U8) (q b limit : Nat) (h : q + b ≤ limit) :
    (msg.drop q).take (limit - q) =
      (msg.drop q).take b ++ (msg.drop (q + b)).take (limit - (q + b)) := by
  rw [show limit - q = b + (limit - (q + b)) by omega, List.take_add, List.drop_drop]

theorem fold_append (st : St) (l1 l2 : List U8) (st1 : St)
    (h : List.foldlM step st l1 = ok st1) :
    List.foldlM step st (l1 ++ l2) = List.foldlM step st1 l2 := by
  rw [List.foldlM_append, h, bind_tc_ok]

theorem recs_pos (P : List (Nat × Dns.Label)) :
    ∀ a, ((recs P a).map Prod.fst).Sublist (P.map Prod.fst) := by
  induction P with
  | nil => intro a; simp [recs]
  | cons e P ih =>
    intro a
    obtain ⟨p, l⟩ := e
    simp only [recs, List.map_append, List.map_cons]
    split
    · simp only [List.map_cons, List.map_nil, List.singleton_append]
      exact (ih _).cons_cons p
    · simp only [List.map_nil, List.nil_append]
      exact (ih _).cons p

theorem kept_facts (B : Std.Array (U16 × U8) 128#usize) (h : Nat) (prev : List (Nat × Dns.Label))
    (q lit : Nat) (hB : vals (B.val.take h) = recs prev 0) (hlit : lit = lits prev)
    (hprev : ∀ e ∈ prev, e.1 < q) (hinc : (prev.map Prod.fst).Pairwise (· < ·)) :
    (∀ p ∈ B.val.take h, p.1.val < 16384 ∧ p.2.val ≤ lit ∧ p.1.val < q) ∧
      (B.val.take h).Pairwise (fun a b => a.1.val ≠ b.1.val) := by
  constructor
  · intro p hp
    have hm : (p.1.val, p.2.val) ∈ recs prev 0 := by
      rw [← hB]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
    obtain ⟨h1, ⟨e, he, he1⟩, -, h3⟩ := recs_mem prev 0 _ hm
    exact ⟨h1, by omega, by have := hprev e he; simp at he1; omega⟩
  · have hs := recs_pos prev 0
    have hp : ((recs prev 0).map Prod.fst).Pairwise (· < ·) := List.Pairwise.sublist hs hinc
    rw [← hB] at hp
    simp only [vals, List.map_map] at hp
    have := List.pairwise_map.mp hp
    exact this.imp (fun h => Nat.ne_of_lt h)

/-- The table a field is read against: the prior occurrences when it may end
in a pointer, else none (the spec's `decodeRDataNames`). -/
def tblRead (c : dns_message.Compressed) (tbl : Dns.Table) : Dns.Table :=
  match c with
  | .Allowed => tbl
  | .Refused => []

/-- What the fold of a field's window gives, against the spec's
`readLabels` from a tag position `q`, after the in-line labels `prev`. -/
def Outcome (msg : List U8) (c : dns_message.Compressed) (tbl : Dns.Table) (limit q : Nat)
    (prev : List (Nat × Dns.Label)) (st : St) : Prop :=
  match Dns.readLabels wire(msg) (tblRead c tbl) limit q with
  | .ok (ls, tpos, tail, e) =>
    (Dns.Name.wireLength ((prev ++ ls).map Prod.snd ++ tail) ≤ 255 →
      st.1.result = .Ok true ∧ st.2.2.2.val = e ∧
      ∀ k < 16384, (st.2.1.val[k]!).val =
        match List.lookup k (Dns.suffixEntries (prev ++ ls) tail ++ (tpos, tail) :: tbl) with
        | some n => Dns.Name.wireLength n
        | none => 0) ∧
    (255 < Dns.Name.wireLength ((prev ++ ls).map Prod.snd ++ tail) → st.1.result ≠ .Ok true)
  | .error _ => st.1.result ≠ .Ok true

/-- The scan's state at a tag position `q`, after the in-line labels `prev`. -/
structure AtLabel (pos : Usize) (c : dns_message.Compressed) (q : Nat)
    (prev : List (Nat × Dns.Label)) (s : dns_message.NameScan)
    (B : Std.Array (U16 × U8) 128#usize) (off : Usize) : Prop where
  off_val : off.val = q
  pos_le : pos.val ≤ q
  result : s.result = .Ok false
  left : s.left = 0#u8
  pointer : s.pointer = none
  start : s.start = pos
  compressed : s.compressed = c
  literal : s.literal.val = lits prev
  literal_lt : lits prev < 255
  have_le : s.have.val ≤ 128
  kept : vals (B.val.take s.have.val) = recs prev 0
  prev_in : ∀ e ∈ prev, pos.val ≤ e.1 ∧ e.1 < q ∧ 1 ≤ e.2.length
  prev_inc : (prev.map Prod.fst).Pairwise (· < ·)

theorem lits_ge (P : List (Nat × Dns.Label)) (h : ∀ e ∈ P, 1 ≤ e.2.length) :
    2 * P.length ≤ lits P := by
  induction P with
  | nil => simp [lits]
  | cons e P ih =>
    rw [lits_cons, List.length_cons]
    have he := h e (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    omega

theorem have_lt (pos : Usize) (c : dns_message.Compressed) (q : Nat)
    (prev : List (Nat × Dns.Label)) (s : dns_message.NameScan)
    (B : Std.Array (U16 × U8) 128#usize) (off : Usize) (h : AtLabel pos c q prev s B off) :
    s.have.val < 128 := by
  have h1 : (recs prev 0).length ≤ prev.length := by
    have := (recs_pos prev 0).length_le; simpa using this
  have h2 : 2 * prev.length ≤ lits prev := lits_ge prev (fun e he => (h.prev_in e he).2.2)
  have h3 : (vals (B.val.take s.have.val)).length = s.have.val := by
    simp only [vals, List.length_map, List.length_take]; simp; exact h.have_le
  rw [h.kept] at h3
  have := h.literal_lt
  omega

theorem lookup_mem (tbl : Dns.Table) (k : Nat) (n : Dns.Name) (h : List.lookup k tbl = some n) :
    ∃ e ∈ tbl, e.1 = k := by
  induction tbl with
  | nil => simp [List.lookup] at h
  | cons e tbl ih =>
    by_cases hk : k = e.1
    · exact ⟨e, by simp, hk.symm⟩
    · have : (k == e.1) = false := by simp [hk]
      simp [List.lookup, this] at h
      obtain ⟨f, hf, hf1⟩ := ih h
      exact ⟨f, by simp [hf], hf1⟩

/-! ## `readLabels`, one octet at a time -/

theorem rl_root (M : Dns.Bytes) (tbl : Dns.Table) (limit q : Nat) (hq : q < limit)
    (h : Dns.octet M q = 0) : Dns.readLabels M tbl limit q = .ok ([], q, [], q + 1) := by
  rw [Dns.readLabels]; simp [hq, h]

theorem rl_label (M : Dns.Bytes) (tbl : Dns.Table) (limit q b : Nat) (hq : q < limit)
    (h : Dns.octet M q = b) (hb0 : b ≠ 0) (hb : b < 64) :
    Dns.readLabels M tbl limit q =
      if q + 1 + b ≤ limit then
        match Dns.readLabels M tbl limit (q + 1 + b) with
        | .ok (ls, tpos, tail, e) => .ok ((q, Dns.slice M (q + 1) b) :: ls, tpos, tail, e)
        | .error err => .error err
      else .error .nameOutOfBounds := by
  rw [Dns.readLabels]; simp [hq, h, hb0, hb]; rfl

theorem rl_ext (M : Dns.Bytes) (tbl : Dns.Table) (limit q b : Nat) (hq : q < limit)
    (h : Dns.octet M q = b) (hb : 64 ≤ b) (hb' : b < 192) :
    ∃ err, Dns.readLabels M tbl limit q = .error err := by
  rw [Dns.readLabels]
  have h0 : b ≠ 0 := by omega
  have h64 : ¬ b < 64 := by omega
  have h192 : ¬ 192 ≤ b := by omega
  by_cases h128 : b < 128 <;> simp [hq, h, h0, h64, h192, h128]

theorem rl_ptr (M : Dns.Bytes) (tbl : Dns.Table) (limit q b : Nat) (hq : q < limit)
    (h : Dns.octet M q = b) (hb : 192 ≤ b) :
    Dns.readLabels M tbl limit q =
      if q + 2 ≤ limit then
        match List.lookup ((b - 192) * 256 + Dns.octet M (q + 1)) tbl with
        | some tail => .ok ([], q, tail, q + 2)
        | none => .error .pointerNotPrior
      else .error .nameOutOfBounds := by
  rw [Dns.readLabels]
  have h0 : b ≠ 0 := by omega
  have h64 : ¬ b < 64 := by omega
  simp [hq, h, h0, h64, hb]; rfl

theorem outcome_label (msg : List U8) (c : dns_message.Compressed) (tbl : Dns.Table)
    (limit q q' : Nat) (prev : List (Nat × Dns.Label)) (l : Dns.Label) (st : St)
    (hrl : Dns.readLabels wire(msg) (tblRead c tbl) limit q =
      match Dns.readLabels wire(msg) (tblRead c tbl) limit q' with
      | .ok (ls, tpos, tail, e) => .ok ((q, l) :: ls, tpos, tail, e)
      | .error err => .error err)
    (h : Outcome msg c tbl limit q' (prev ++ [(q, l)]) st) : Outcome msg c tbl limit q prev st := by
  unfold Outcome at h ⊢
  rw [hrl]
  split at h
  · simpa using h
  · exact h

theorem scan (msg : List U8) (limit : Nat) (c : dns_message.Compressed) (tbl : Dns.Table)
    (L : Std.Array U8 16384#usize) (pos : Usize)
    (hrep : ∀ k < 16384, (L.val[k]!).val =
      match List.lookup k tbl with | some n => Dns.Name.wireLength n | none => 0)
    (hprior : ∀ e ∈ tbl, 12 ≤ e.1 ∧ e.1 < pos.val)
    (hlim : limit ≤ msg.length) (hmax : limit ≤ Usize.max) :
    ∀ (n q : Nat) (s : dns_message.NameScan) (B : Std.Array (U16 × U8) 128#usize) (off : Usize)
      (prev : List (Nat × Dns.Label)), limit - q = n → AtLabel pos c q prev s B off →
      ∃ st, List.foldlM step (s, L, B, off) ((msg.drop q).take (limit - q)) = ok st ∧
        Outcome msg c tbl limit q prev st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro q s B off prev hn hat
  by_cases hq : q < limit
  · have hql : q < msg.length := by omega
    obtain ⟨b, hb⟩ : ∃ b, msg[q]! = b := ⟨_, rfl⟩
    have hoct : Dns.octet wire(msg) q = b.val := by rw [← hb]; exact octet_wire msg q hql
    have hwin := window_cons msg q limit hq hlim
    rw [hb] at hwin
    have ho : off.val + 1 ≤ Usize.max := by rw [hat.off_val]; omega
    have hh := have_lt pos c q prev s B off hat
    obtain ⟨hkR, hkd⟩ := kept_facts B s.have.val prev q s.literal.val hat.kept hat.literal
      (fun e he => (hat.prev_in e he).2.1) hat.prev_inc
    rw [hwin]
    by_cases h0 : b.val = 0
    · -- The root octet.
      have hb0 : b = 0#u8 := UScalar.eq_of_val_eq (by simpa using h0)
      obtain ⟨s', L', B', o', hstep, ho', hres, hBt, hL'⟩ := step_root s L B off hat.result
        hat.left hat.pointer hh (by rw [hat.literal]; exact hat.literal_lt) ho
        (fun p hp => ⟨(hkR p hp).1, (hkR p hp).2.1⟩) hkd
        (fun p hp => by rw [hat.off_val]; exact (hkR p hp).2.2)
      refine ⟨(s', L', B', o'), ?_, ?_⟩
      · rw [hb0, fold_cons _ _ _ _ hstep]
        exact fold_done _ (by simp [hres]) _
      · unfold Outcome
        rw [rl_root _ _ _ _ hq (by rw [hoct, h0])]
        simp only [List.append_nil]
        refine ⟨fun _ => ⟨hres, by rw [ho', hat.off_val], fun k hk => ?_⟩, fun h => ?_⟩
        · rw [hL' k hk, written_eq, hBt]
          have := table_rep tbl q [] k hk _ (hrep k hk) prev 0
          simp only [Nat.zero_add] at this
          rw [← this]
          congr 1
          · simp only [vals, List.map_append, hat.kept]
            congr 1
            split
            · rename_i hw
              have hcast : (UScalar.cast .U16 off).val = q := by
                rw [UScalar.cast_val_eq]; simp; rw [← hat.off_val]; omega
              have hq16 : q < 16384 := by rw [← hat.off_val]; exact hw
              simp [hcast, hat.literal, hq16]
            · rename_i hw
              have : ¬ q < 16384 := by rw [← hat.off_val]; exact hw
              simp [this]
          · rw [hat.literal]; simp [Dns.Name.wireLength]
        · have hw := wireLength_append prev []
          simp only [List.append_nil] at hw
          rw [hw] at h
          simp [Dns.Name.wireLength] at h
          have := hat.literal_lt
          omega
    · by_cases h64 : b.val < 64
      · -- A label's length octet.
        have hrl := rl_label wire(msg) (tblRead c tbl) limit q _ hq hoct h0 h64
        by_cases hfit : q + 1 + b.val ≤ limit
        · rw [ite_eq_left hfit] at hrl
          by_cases hlong : s.literal.val + b.val + 1 < 255
          · obtain ⟨s1, B1, o1, hstep, ho1, hr1, hl1, hp1, hs1, hc1, hlit1, hh1, hB1⟩ :=
              step_label s L B off b hat.result hat.left hat.pointer hh h0 h64 hlong ho
            obtain ⟨lab, hlab⟩ : ∃ lab, (msg.drop (q + 1)).take b.val = lab := ⟨_, rfl⟩
            have hlablen : lab.length = b.val := by
              rw [← hlab, List.length_take, List.length_drop]; omega
            obtain ⟨o2, ho2, hpay⟩ := payload_fold L B1 lab s1 o1 hr1 hp1
              (by rw [hl1, hlablen]) (by have := hat.off_val; rw [ho1, hlablen]; omega)
            have hsplit := window_split msg (q + 1) b.val limit (by omega)
            rw [hlab] at hsplit
            have hlit0 := hat.literal
            have hlt0 := hat.literal_lt
            have hlits' : lits (prev ++ [(q, wire(lab))]) = lits prev + b.val + 1 := by
              rw [lits_append, lits_single, List.length_map, hlablen]; omega
            have hat' : AtLabel pos c (q + 1 + b.val) (prev ++ [(q, wire(lab))])
                { s1 with left := 0#u8 } B1 o2 := by
              refine ⟨by have := hat.off_val; omega, by have := hat.pos_le; omega,
                hr1, rfl, hp1, by rw [hs1, hat.start], by rw [hc1, hat.compressed], ?_, ?_, ?_, ?_,
                ?_, ?_⟩
              · show s1.literal.val = _
                rw [hlit1, hlits']; omega
              · rw [hlits']; omega
              · show s1.have.val ≤ 128
                rw [hh1]; split <;> omega
              · show vals (B1.val.take s1.have.val) = _
                rw [recs_append, ← hat.kept, hh1, hB1]
                by_cases hw : off.val < 16384
                · have hcast : (UScalar.cast .U16 off).val = q := by
                    rw [UScalar.cast_val_eq]; simp; rw [← hat.off_val]; omega
                  have hq16' : q < 16384 := by rw [← hat.off_val]; exact hw
                  simp only [hw, ↓reduceIte, hq16']
                  rw [take_set_succ' _ _ _ (by simp; omega)]
                  simp [vals, hcast, hat.literal]
                · have hq16' : ¬ q < 16384 := by rw [← hat.off_val]; exact hw
                  simp [hw, hq16']
              · intro e he
                rcases List.mem_append.mp he with he | he
                · have := hat.prev_in e he; omega
                · simp at he; subst he; simp [hlablen]; have := hat.pos_le; omega
              · rw [List.map_append, List.pairwise_append]
                refine ⟨hat.prev_inc, by simp, ?_⟩
                intro a ha x hx
                simp at hx; subst hx
                obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
                exact (hat.prev_in e he).2.1
            obtain ⟨st, hfold, hout⟩ := ih (limit - (q + 1 + b.val)) (by omega)
              (q + 1 + b.val) { s1 with left := 0#u8 } B1 o2 _ rfl hat'
            refine ⟨st, ?_, ?_⟩
            · rw [fold_cons _ _ _ _ hstep, hsplit, fold_append _ _ _ _ hpay]
              exact hfold
            · refine outcome_label msg c tbl limit q _ prev _ st ?_ hout
              rw [hrl, slice_wire, hlab]
          · -- The literal width reaches 255: refused at once.
            obtain ⟨st', hstep, hn1, hn2⟩ := step_tag_err s L B off b hat.result hat.left
              hat.pointer hh ho (fun h1 => ⟨_, take_label_long { s with «have» := h1 } b
                hat.left hat.pointer h0 h64 (by simp; omega)⟩)
            refine ⟨st', by rw [fold_cons _ _ _ _ hstep]; exact fold_done _ hn1 _, ?_⟩
            unfold Outcome
            rw [hrl]
            split
            · rename_i ls tpos tail e heq
              split at heq
              · rename_i ls' tpos' tail' e' heq'
                simp only [Except.ok.injEq, Prod.mk.injEq] at heq
                obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
                refine ⟨fun hle => ?_, fun _ => hn2⟩
                exfalso
                rw [wireLength_append, lits_append, lits_cons] at hle
                have hsl : (Dns.slice wire(msg) (q + 1) b.val).length = b.val := by
                  rw [slice_wire, List.length_map, List.length_take, List.length_drop]; omega
                have := wireLength_pos tail'
                simp only at hle
                rw [hsl, ← hat.literal] at hle
                omega
              · simp at heq
            · exact hn2
        · -- The label runs past the field's end.
          rw [ite_eq_right hfit] at hrl
          have hcut : ∃ st : St, List.foldlM step (s, L, B, off)
              (b :: (msg.drop (q + 1)).take (limit - (q + 1))) = ok st ∧
              st.1.result ≠ .Ok true := by
            by_cases hlong : s.literal.val + b.val + 1 < 255
            · obtain ⟨s1, B1, o1, hstep, ho1, hr1, hl1, hp1, -⟩ :=
                step_label s L B off b hat.result hat.left hat.pointer hh h0 h64 hlong ho
              obtain ⟨st, hf, hst⟩ := payload_cut L B1 ((msg.drop (q + 1)).take (limit - (q + 1)))
                s1 o1 hr1 hp1
                (by rw [hl1, List.length_take, List.length_drop]; omega)
                (by rw [ho1, hat.off_val, List.length_take, List.length_drop]; omega)
              exact ⟨st, by rw [fold_cons _ _ _ _ hstep]; exact hf, by rw [hst]; simp⟩
            · obtain ⟨st', hstep, hn1, hn2⟩ := step_tag_err s L B off b hat.result hat.left
                hat.pointer hh ho (fun h1 => ⟨_, take_label_long { s with «have» := h1 } b
                  hat.left hat.pointer h0 h64 (by simp; omega)⟩)
              exact ⟨st', by rw [fold_cons _ _ _ _ hstep]; exact fold_done _ hn1 _, hn2⟩
          obtain ⟨st, hf, hst⟩ := hcut
          refine ⟨st, hf, ?_⟩
          unfold Outcome
          rw [hrl]
          exact hst
      · by_cases h192 : b.val < 192
        · -- An extended or reserved label type.
          obtain ⟨err, hrl⟩ := rl_ext wire(msg) (tblRead c tbl) limit q _ hq hoct (by omega) h192
          obtain ⟨st', hstep, hn1, hn2⟩ := step_tag_err s L B off b hat.result hat.left
            hat.pointer hh ho (fun h1 => ⟨_, take_ext { s with «have» := h1 } b hat.left
              hat.pointer (by omega) h192⟩)
          refine ⟨st', by rw [fold_cons _ _ _ _ hstep]; exact fold_done _ hn1 _, ?_⟩
          unfold Outcome
          rw [hrl]
          exact hn2
        · -- A pointer's first octet.
          have hb192 : 192 ≤ b.val := by omega
          have hrl := rl_ptr wire(msg) (tblRead c tbl) limit q _ hq hoct hb192
          cases hc : c with
          | Refused =>
            obtain ⟨st', hstep, hn1, hn2⟩ := step_tag_err s L B off b hat.result hat.left
              hat.pointer hh ho (fun h1 => ⟨.Pointer, { s with «have» := h1 }, by
                rw [take_ptr_hi { s with «have» := h1 } b hat.left hat.pointer hb192]
                simp only [hat.compressed, hc]⟩)
            refine ⟨st', by rw [fold_cons _ _ _ _ hstep]; exact fold_done _ hn1 _, ?_⟩
            unfold Outcome
            rw [hc] at hrl
            have herr : ∃ err, Dns.readLabels wire(msg) (tblRead .Refused tbl) limit q =
                .error err := by
              rw [hrl]
              split
              · simp [tblRead, List.lookup]
              · exact ⟨_, rfl⟩
            obtain ⟨err, herr⟩ := herr
            rw [herr]
            exact hn2
          | Allowed =>
            rw [hc] at hrl
            have hcs : s.compressed = .Allowed := by rw [hat.compressed, hc]
            obtain ⟨s1, B1, o1, hstep1, ho1, hr1, hl1, hp1, hs1, hc1, hlit1, hh1, hB1⟩ :=
              step_ptr_hi s L B off b hat.result hat.left hat.pointer hh hb192 hcs ho
            -- What the scan keeps after the pointer's first octet.
            have hkept1 : vals (B1.val.take s1.have.val) =
                recs prev 0 ++ (if q < 16384 then [(q, lits prev)] else []) := by
              rw [← hat.kept, hh1, hB1]
              by_cases hw : off.val < 16384
              · have hcast : (UScalar.cast .U16 off).val = q := by
                  rw [UScalar.cast_val_eq]; simp; rw [← hat.off_val]; omega
                have hq16' : q < 16384 := by rw [← hat.off_val]; exact hw
                simp only [hw, ↓reduceIte, hq16']
                rw [take_set_succ' _ _ _ (by simp; omega)]
                simp [vals, hcast, hat.literal]
              · have hq16' : ¬ q < 16384 := by rw [← hat.off_val]; exact hw
                simp [hw, hq16']
            have hh1' : s1.have.val ≤ 128 := by rw [hh1]; split <;> omega
            have hR1 : ∀ p ∈ B1.val.take s1.have.val, p.1.val < 16384 ∧ p.2.val ≤ s1.literal.val := by
              intro p hp
              have hm : (p.1.val, p.2.val) ∈ vals (B1.val.take s1.have.val) :=
                List.mem_map.mpr ⟨p, hp, rfl⟩
              rw [hkept1] at hm
              rcases List.mem_append.mp hm with hm | hm
              · obtain ⟨h1, -, -, h3⟩ := recs_mem prev 0 _ hm
                rw [hlit1, hat.literal]; simp at h3; exact ⟨h1, by omega⟩
              · split at hm
                · simp at hm; rw [hlit1, hat.literal]; omega
                · simp at hm
            have hd1 : (B1.val.take s1.have.val).Pairwise (fun a b => a.1.val ≠ b.1.val) := by
              have hp : (vals (B1.val.take s1.have.val)).map Prod.fst |>.Pairwise (· < ·) := by
                rw [hkept1, List.map_append, List.pairwise_append]
                refine ⟨List.Pairwise.sublist (recs_pos prev 0) hat.prev_inc, by split <;> simp, ?_⟩
                intro a ha x hx
                split at hx
                · simp at hx; subst hx
                  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
                  obtain ⟨-, ⟨e, he, he1⟩, -, -⟩ := recs_mem prev 0 y hy
                  rw [← he1]; exact (hat.prev_in e he).2.1
                · simp at hx
              simp only [vals, List.map_map] at hp
              exact (List.pairwise_map.mp hp).imp (fun h => Nat.ne_of_lt h)
            by_cases h2 : q + 2 ≤ limit
            · rw [ite_eq_left h2] at hrl
              have hwin2 := window_cons msg (q + 1) limit (by omega) hlim
              obtain ⟨lo, hlo⟩ : ∃ lo, msg[q + 1]! = lo := ⟨_, rfl⟩
              rw [hlo] at hwin2
              have hoct2 : Dns.octet wire(msg) (q + 1) = lo.val := by
                rw [← hlo]; exact octet_wire msg (q + 1) (by omega)
              obtain ⟨st', hstep2, ho2, hB2, hhv2, hn2, hif⟩ := step_ptr_lo s1 L B1 o1 b lo hr1 hl1 hp1
                hb192 hh1' (by rw [ho1, hat.off_val]; omega) hR1 hd1
              refine ⟨st', ?_, ?_⟩
              · rw [fold_cons _ _ _ _ hstep1, hwin2, fold_cons _ _ _ _ hstep2]
                exact fold_done _ hn2 _
              · unfold Outcome
                rw [hrl, hoct2]
                simp only [tblRead]
                have hlit1' : s1.literal.val = lits prev := by rw [hlit1, hat.literal]
                rw [hlit1', hs1, hat.start] at hif
                dsimp only at hif
                have hb256 : b.val < 256 := by scalar_tac
                have hlo256 : lo.val < 256 := by scalar_tac
                have hidx : (b.val - 192) * 256 + lo.val < 16384 := by omega
                cases hlk : List.lookup ((b.val - 192) * 256 + lo.val) tbl with
                | none =>
                  simp only
                  split at hif
                  · exact hif
                  · exfalso
                    rename_i hgood
                    have hz : (L.val[(b.val - 192) * 256 + lo.val]!).val ≠ 0 := by omega
                    rw [hrep _ hidx, hlk] at hz
                    exact hz rfl
                | some n =>
                  simp only [List.append_nil]
                  have hmem := lookup_mem tbl _ n hlk
                  obtain ⟨e, he, he1⟩ := hmem
                  have hpr := hprior e he
                  have hLt : (L.val[(b.val - 192) * 256 + lo.val]!).val = Dns.Name.wireLength n := by
                    rw [hrep _ hidx, hlk]
                  have hwn := wireLength_pos n
                  have hwl : Dns.Name.wireLength (List.map Prod.snd prev ++ n) =
                      lits prev + Dns.Name.wireLength n := wireLength_append prev n
                  split at hif
                  · rename_i hbad
                    refine ⟨fun hle => ?_, fun _ => hif⟩
                    exfalso
                    rw [hwl] at hle
                    omega
                  · rename_i hgood
                    obtain ⟨hres, hL'⟩ := hif
                    refine ⟨fun _ => ⟨hres, by rw [ho2, ho1, hat.off_val], fun k hk => ?_⟩,
                      fun h => by rw [hwl] at h; omega⟩
                    rw [hL' k hk, written_eq, hkept1, hLt]
                    have := table_rep tbl q n k hk _ (hrep k hk) prev 0
                    simp only [Nat.zero_add] at this
                    rw [← this]
            · have hq1 : q + 1 = limit := by omega
              refine ⟨(s1, L, B1, o1), ?_, ?_⟩
              · rw [fold_cons _ _ _ _ hstep1, show limit - (q + 1) = 0 by omega]
                rfl
              · unfold Outcome
                rw [hrl, ite_eq_right h2]
                simp [hr1]
  · refine ⟨(s, L, B, off), ?_, ?_⟩
    · rw [show limit - q = 0 by omega]; rfl
    · unfold Outcome
      rw [Dns.readLabels]
      simp only [hq, ↓reduceDIte]
      simp [hat.result]

/-! ## The field -/

/-- The spec's `decodeName`, written out. -/
theorem decodeName_eq (M : Dns.Bytes) (t : Dns.Table) (limit pos : Nat) :
    Dns.decodeName M t limit pos = match Dns.readLabels M t limit pos with
      | .error err => .error err
      | .ok (ls, tpos, tail, e) =>
        if Dns.Name.wireLength (ls.map Prod.snd ++ tail) > 255 then .error .nameTooLong
        else .ok (ls.map Prod.snd ++ tail, e, Dns.suffixEntries ls tail ++ (tpos, tail) :: t) := by
  unfold Dns.decodeName
  cases Dns.readLabels M t limit pos with
  | error err => rfl
  | ok r =>
    obtain ⟨ls, tpos, tail, e⟩ := r
    by_cases h : Dns.Name.wireLength (ls.map Prod.snd ++ tail) > 255
    · simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [ite_eq_left h, ite_eq_left h]
      rfl
    · simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [ite_eq_right h, ite_eq_right h]

/-- The table entries beyond the ones a field's read returns: none when the
field was read against the table, the whole table when it was read against
no prior occurrences. -/
def extra (c : dns_message.Compressed) (tbl : Dns.Table) : Dns.Table :=
  match c with
  | .Allowed => []
  | .Refused => tbl

theorem name_field_gen (msg : List U8) (pos : Usize) (limit : Nat) (c : dns_message.Compressed)
    (tbl : Dns.Table) (L : Std.Array U8 16384#usize) (B : Std.Array (U16 × U8) 128#usize)
    (hrep : ∀ k < 16384, (L.val[k]!).val =
      match List.lookup k tbl with | some n => Dns.Name.wireLength n | none => 0)
    (hprior : ∀ e ∈ tbl, 12 ≤ e.1 ∧ e.1 < pos.val)
    (hlim : limit ≤ msg.length) (hmax : limit ≤ Usize.max) :
    ∃ st : St, List.foldlM step (⟨.Ok false, pos, 0#u8, 0#u8, none, 0#usize, c⟩, L, B, pos)
        ((msg.drop pos.val).take (limit - pos.val)) = ok st ∧
      match Dns.decodeName wire(msg) (tblRead c tbl) limit pos.val with
      | .ok (_, e, tbl') =>
        st.1.result = .Ok true ∧ st.2.2.2.val = e ∧
        ∀ k < 16384, (st.2.1.val[k]!).val =
          match List.lookup k (tbl' ++ extra c tbl) with
          | some n => Dns.Name.wireLength n
          | none => 0
      | .error _ => st.1.result ≠ .Ok true := by
  have hat : AtLabel pos c pos.val [] ⟨.Ok false, pos, 0#u8, 0#u8, none, 0#usize, c⟩ B pos :=
    ⟨rfl, le_refl _, rfl, rfl, rfl, rfl, rfl, rfl, by simp [lits], by simp, by simp [recs],
      by simp, by simp⟩
  obtain ⟨st, hfold, hout⟩ := scan msg limit c tbl L pos hrep hprior hlim hmax _ pos.val _ B pos []
    rfl hat
  refine ⟨st, hfold, ?_⟩
  unfold Outcome at hout
  rw [decodeName_eq]
  revert hout
  cases Dns.readLabels wire(msg) (tblRead c tbl) limit pos.val with
  | error err => intro hout; exact hout
  | ok r =>
    obtain ⟨ls, tpos, tail, e⟩ := r
    intro hout
    simp only [List.nil_append] at hout
    by_cases hlong : Dns.Name.wireLength (ls.map Prod.snd ++ tail) > 255
    · simp only [hlong, ↓reduceIte]
      exact hout.2 hlong
    · simp only [hlong, ↓reduceIte]
      obtain ⟨h1, h2, h3⟩ := hout.1 (by omega)
      refine ⟨h1, h2, fun k hk => ?_⟩
      rw [h3 k hk]
      cases c <;> simp [tblRead, extra]

/-- **A name field that may end in a pointer: `NameScan` decodes what the
spec's `decodeName` decodes** (RFC 1035 3.1, 4.1.4). The field starts at
`pos` and its in-line octets may run to `limit`. `L` holds the suffix
length of every prior occurrence of a name, the spec's table `tbl`, at every
offset a pointer can name (`hrep`); the table's entries are after the header
and before the field (`hprior`). The octets of the field are fed one at a
time to `NameScan::byte` at their offsets, from `NameScan::new(pos,
Allowed)`, until the field ends or fails.

When `Dns.decodeName` decodes the field, the scan accepts it (`Ok(true)`)
exactly where the spec's field ends, and leaves in `L` the suffix lengths of
the spec's new table. When the spec refuses the field (a label past
`limit`, an extended or reserved label type, a pointer to anything but a
prior occurrence, a name over 255 octets), the scan never accepts it. -/
theorem name_field (msg : List U8) (pos : Usize) (limit : Nat) (tbl : Dns.Table)
    (L : Std.Array U8 16384#usize) (B : Std.Array (U16 × U8) 128#usize)
    (hrep : ∀ k < 16384, (L.val[k]!).val =
      match List.lookup k tbl with | some n => Dns.Name.wireLength n | none => 0)
    (hprior : ∀ e ∈ tbl, 12 ≤ e.1 ∧ e.1 < pos.val)
    (hlim : limit ≤ msg.length) (hmax : limit ≤ Usize.max) :
    ∃ s0, dns_message.NameScan.new pos .Allowed = ok s0 ∧
    ∃ st : dns_message.NameScan × Std.Array U8 16384#usize × Std.Array (U16 × U8) 128#usize ×
        Usize, List.foldlM
        (fun (st : dns_message.NameScan × Std.Array U8 16384#usize ×
            Std.Array (U16 × U8) 128#usize × Usize) (b : U8) =>
          match st.1.result with
          | .Ok false => do
            let (s, L, B) ← dns_message.NameScan.byte st.1 b st.2.2.2 st.2.1 st.2.2.1
            let o ← st.2.2.2 + 1#usize
            ok (s, L, B, o)
          | _ => ok st)
        (s0, L, B, pos) ((msg.drop pos.val).take (limit - pos.val)) = ok st ∧
      match Dns.decodeName wire(msg) tbl limit pos.val with
      | .ok (_, e, tbl') =>
        st.1.result = .Ok true ∧ st.2.2.2.val = e ∧
        ∀ k < 16384, (st.2.1.val[k]!).val =
          match List.lookup k tbl' with
          | some n => Dns.Name.wireLength n
          | none => 0
      | .error _ => st.1.result ≠ .Ok true := by
  refine ⟨_, rfl, ?_⟩
  obtain ⟨st, hfold, hout⟩ := name_field_gen msg pos limit .Allowed tbl L B hrep hprior hlim hmax
  refine ⟨st, hfold, ?_⟩
  simpa [tblRead, extra] using hout

/-- **A name field that may not end in a pointer: `NameScan` decodes what
the spec decodes** (RFC 3597 4: the names in the RDATA of types that are not
well-known are not compressed; the spec reads them with `decodeName`
against no prior occurrences, and adds their own occurrences to the table,
`decodeRDataNames`). As `name_field`, from `NameScan::new(pos, Refused)`:
the scan accepts exactly the fields the spec decodes, where they end, and
leaves the spec's table with this field's occurrences in front of the old
ones. -/
theorem name_field_literal (msg : List U8) (pos : Usize) (limit : Nat) (tbl : Dns.Table)
    (L : Std.Array U8 16384#usize) (B : Std.Array (U16 × U8) 128#usize)
    (hrep : ∀ k < 16384, (L.val[k]!).val =
      match List.lookup k tbl with | some n => Dns.Name.wireLength n | none => 0)
    (hprior : ∀ e ∈ tbl, 12 ≤ e.1 ∧ e.1 < pos.val)
    (hlim : limit ≤ msg.length) (hmax : limit ≤ Usize.max) :
    ∃ s0, dns_message.NameScan.new pos .Refused = ok s0 ∧
    ∃ st : dns_message.NameScan × Std.Array U8 16384#usize × Std.Array (U16 × U8) 128#usize ×
        Usize, List.foldlM
        (fun (st : dns_message.NameScan × Std.Array U8 16384#usize ×
            Std.Array (U16 × U8) 128#usize × Usize) (b : U8) =>
          match st.1.result with
          | .Ok false => do
            let (s, L, B) ← dns_message.NameScan.byte st.1 b st.2.2.2 st.2.1 st.2.2.1
            let o ← st.2.2.2 + 1#usize
            ok (s, L, B, o)
          | _ => ok st)
        (s0, L, B, pos) ((msg.drop pos.val).take (limit - pos.val)) = ok st ∧
      match Dns.decodeName wire(msg) [] limit pos.val with
      | .ok (_, e, entries) =>
        st.1.result = .Ok true ∧ st.2.2.2.val = e ∧
        ∀ k < 16384, (st.2.1.val[k]!).val =
          match List.lookup k (entries ++ tbl) with
          | some n => Dns.Name.wireLength n
          | none => 0
      | .error _ => st.1.result ≠ .Ok true := by
  refine ⟨_, rfl, ?_⟩
  obtain ⟨st, hfold, hout⟩ := name_field_gen msg pos limit .Refused tbl L B hrep hprior hlim hmax
  refine ⟨st, hfold, ?_⟩
  simpa [tblRead, extra] using hout

end DnsName
