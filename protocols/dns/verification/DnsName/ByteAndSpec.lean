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


/-- The scan's state between octets: the scan, the suffix lengths at label
positions, the label positions of this field, and the next offset. -/
abbrev St := dns_message.NameScan × Std.Array U8 16384#usize × Std.Array (U16 × U8) 128#usize × Usize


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


end DnsName
