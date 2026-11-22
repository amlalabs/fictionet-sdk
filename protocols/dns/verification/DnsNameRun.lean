import FictionetProtoDns
import Library
import DnsProtoSpec
import DnsName

/-! # A name field through the reader's own loop: `NameScan::run`

The reader takes the octets of a name field with `NameScan::run`: each tag
(a length octet, a pointer) through `NameScan::byte`, and the payload of a
label in one move, as many octets as the label has left and are in view.
This file proves that this loop leaves the scan, the suffix lengths and the
label positions exactly where feeding the same octets one at a time to
`NameScan::byte` leaves them (`DnsName`), and so that `NameScan::run`, from
`NameScan::new(pos, Allowed)` or `NameScan::new(pos, Refused)`, accepts
exactly the fields the RFC spec's `Dns.decodeName` decodes, takes exactly
the field's octets, and leaves the spec's table of prior occurrences in
the suffix lengths (RFC 1035 3.1, 4.1.4; RFC 3597 4). -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsNameRun

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)

open DnsName (St step)

/-! ## Payload octets in one move -/

/-- Passing `l.length` payload octets of a label one at a time leaves the
scan with that many fewer octets left, the suffix lengths and the label
positions unchanged. -/
theorem skip_fold (L : Std.Array U8 16384#usize) (B : Std.Array (U16 × U8) 128#usize) :
    ∀ (l : List U8) (s : dns_message.NameScan) (off : Usize),
      s.result = .Ok false → l.length ≤ s.left.val → off.val + l.length ≤ Usize.max →
      ∃ o' : Usize, o'.val = off.val + l.length ∧ ∃ left' : U8, left'.val = s.left.val - l.length ∧
        List.foldlM step (s, L, B, off) l = ok ({ s with left := left' }, L, B, o') := by
  intro l
  induction l with
  | nil =>
    intro s off _ _ _
    refine ⟨off, rfl, s.left, by simp, ?_⟩
    have hs : { s with left := s.left } = s := by cases s; rfl
    rw [hs]; rfl
  | cons b l ih =>
    intro s off hr hl ho
    have hl0 : s.left ≠ 0#u8 := fun h => by rw [h] at hl; simp at hl
    obtain ⟨o1, ho1, hstep⟩ := DnsName.step_open s L B off b hr (by simp at ho; omega)
    rw [DnsName.byte_payload s b off L B hr hl0] at hstep
    simp only [bind_ok] at hstep
    have hsub : l.length ≤ (core.num.U8.saturating_sub s.left 1#u8).val := by
      rw [DnsName.u8_sat_sub_val]; simp at hl ⊢; omega
    obtain ⟨o', ho', left', hleft', hfold⟩ :=
      ih { s with left := core.num.U8.saturating_sub s.left 1#u8 } o1 hr hsub
        (by simp at ho; omega)
    refine ⟨o', by simp at ho' ⊢; omega, left', ?_, ?_⟩
    · rw [hleft', DnsName.u8_sat_sub_val]; simp; omega
    · rw [DnsName.fold_cons _ _ b l hstep, hfold]

/-! ## The loop -/

theorem bind_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {y : β}
    (h : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  revert h
  refine Result.cases (motive := fun x => (x >>= f) = ok y → ∃ a, x = ok a ∧ f a = ok y) x
    (fun a h => ⟨a, rfl, by simpa using h⟩) (fun i k h => ?_) (fun h => ?_)
  · simp at h
  · simp at h

/-- The state the loop of `NameScan::run` returns, as a tuple. -/
abbrev Out := Usize × core.result.Result Bool dns_message.Error × Usize × U8 × U8 × Option U8 ×
  Usize × dns_message.Compressed × Std.Array U8 16384#usize × Std.Array (U16 × U8) 128#usize

/-- What the loop returns for the scan `s` after `t` octets. -/
def out (t : Usize) (s : dns_message.NameScan) (L : Std.Array U8 16384#usize)
    (B : Std.Array (U16 × U8) 128#usize) : Out :=
  (t, s.result, s.start, s.literal, s.left, s.pointer, s.have, s.compressed, L, B)

/-- **The loop of `NameScan::run` is the octet-at-a-time fold.** From
`taken` octets in, whatever folding the rest of `bytes` through
`NameScan::byte` gives, the loop gives the same scan, suffix lengths and
label positions; it has taken the octets up to where the fold's offset
stops, and all of them when the field is still open. -/
theorem run_loop_fold (bytes : Slice U8) (offset : Usize)
    (hmax : offset.val + bytes.val.length ≤ Usize.max) :
    ∀ (n : Nat) (taken : Usize) (s : dns_message.NameScan) (L : Std.Array U8 16384#usize)
      (B : Std.Array (U16 × U8) 128#usize) (o : Usize) (st : St),
      bytes.val.length - taken.val = n → taken.val ≤ bytes.val.length →
      o.val = offset.val + taken.val →
      List.foldlM step (s, L, B, o) (bytes.val.drop taken.val) = ok st →
      ∃ t : Usize, dns_message.NameScan.run_loop s bytes offset L B taken =
          ok (out t st.1 st.2.1 st.2.2.1) ∧
        st.2.2.2.val = offset.val + t.val ∧ t.val ≤ bytes.val.length ∧
        (st.1.result = .Ok false → t.val = bytes.val.length) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro taken s L B o st hn hle ho hfold
  rcases hr : s.result with (_ | _) | e
  · -- The field is open.
    by_cases hlt : taken.val < bytes.val.length
    · have hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) bytes taken =
          ok (some (bytes.val[taken.val]'hlt)) := by
        simp [core.slice.Slice.get, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hlt]
      have hdrop : bytes.val.drop taken.val = bytes.val[taken.val]'hlt :: bytes.val.drop (taken.val + 1) :=
        List.drop_eq_getElem_cons hlt
      by_cases hl : s.left = 0#u8
      · -- A tag: one octet through `NameScan::byte`.
        rw [hdrop] at hfold
        obtain ⟨o1, ho1, hstep⟩ := DnsName.step_open s L B o (bytes.val[taken.val]'hlt) hr
          (by omega)
        rw [List.foldlM_cons] at hfold
        obtain ⟨st1, hst1, hrest⟩ := bind_ok_inv hfold
        rw [hstep] at hst1
        obtain ⟨⟨s1, L1, B1⟩, hb, hst1'⟩ := bind_ok_inv hst1
        have hst1e : st1 = (s1, L1, B1, o1) := by simpa using hst1'.symm
        subst hst1e
        obtain ⟨t1, ht1, ht1v⟩ := DnsName.usize_succ taken (by omega)
        have hsat : core.num.Usize.saturating_add offset taken = o := by
          apply UScalar.eq_of_val_eq
          rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq, ho]
          exact Nat.min_eq_right (by omega)
        obtain ⟨t, hloop, h1, h2, h3⟩ := ih (bytes.val.length - t1.val) (by omega) t1 s1 L1 B1 o1 st
          rfl (by omega) (by omega) (by rw [ht1v]; exact hrest)
        refine ⟨t, ?_, h1, h2, h3⟩
        rw [dns_message.NameScan.run_loop]
        simp [hr, hget, hl, lift, hsat, hb, ht1, hloop]
      · -- A label's payload: as many octets as it has left and are in view, at once.
        have hlpos : 0 < s.left.val := by
          rcases Nat.eq_zero_or_pos s.left.val with h | h
          · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) hl
          · exact h
        let cnt := min (bytes.val.length - taken.val) s.left.val
        have hcnt : 0 < cnt := by simp only [cnt]; omega
        obtain ⟨o1, ho1, left', hleft', hskip⟩ := skip_fold L B
          ((bytes.val.drop taken.val).take cnt) s o hr
          (by simp only [cnt, List.length_take, List.length_drop]; omega)
          (by simp only [cnt, List.length_take, List.length_drop]; omega)
        have hsplit : bytes.val.drop taken.val =
            (bytes.val.drop taken.val).take cnt ++ bytes.val.drop (taken.val + cnt) := by
          conv_lhs => rw [← List.take_append_drop cnt (bytes.val.drop taken.val)]
          rw [List.drop_drop]
        rw [hsplit, List.foldlM_append, hskip, bind_tc_ok] at hfold
        have hlen_take : ((bytes.val.drop taken.val).take cnt).length = cnt := by
          simp only [cnt, List.length_take, List.length_drop]; omega
        rw [hlen_take] at ho1 hleft'
        obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
          (Usize.sub_spec (x := Slice.len bytes) (y := taken) (by simp [Slice.len]; omega))
        have hi1v' : i1.val = bytes.val.length - taken.val := by
          have := hi1v.1; simpa [Slice.len] using this
        generalize hc : core.cmp.impls.OrdUsize.min i1 (core.convert.num.FromUsizeU8.from s.left) = c
        have hcv : c.val = cnt := by
          rw [← hc]; simp [core.convert.num.FromUsizeU8.from_val_eq, hi1v', cnt]
        have hcast : (UScalar.cast .U8 c).val = cnt := by
          rw [UScalar.cast_val_eq, hcv]
          have : cnt < 2 ^ UScalarTy.U8.numBits := by
            have := s.left.hBounds; simp only [cnt] at *; simp at this ⊢; omega
          exact Nat.mod_eq_of_lt this
        have hi4 : core.num.U8.saturating_sub s.left (UScalar.cast .U8 c) = left' := by
          apply UScalar.eq_of_val_eq
          rw [DnsName.u8_sat_sub_val, hcast, hleft']
        obtain ⟨t1, ht1, ht1v⟩ := Library.ok_of_spec
          (Usize.add_spec (x := taken) (y := c) (by rw [hcv]; simp [cnt]; omega))
        have ht1v' : t1.val = taken.val + cnt := by simpa [hcv] using ht1v
        obtain ⟨t, hloop, h1, h2, h3⟩ := ih (bytes.val.length - t1.val) (by omega) t1
          { s with left := left' } L B o1 st rfl (by omega) (by omega)
          (by rw [ht1v']; exact hfold)
        refine ⟨t, ?_, h1, h2, h3⟩
        rw [dns_message.NameScan.run_loop]
        rw [hr] at hloop
        simp [hr, hget, hl, lift, hi1, hc, hi4, ht1, hloop]
    · -- No octet in view.
      have heq : taken.val = bytes.val.length := by omega
      have hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) bytes taken =
          ok none := by
        simp [core.slice.Slice.get, Slice.getElem?_Usize_eq, heq]
      have hd : bytes.val.drop taken.val = [] := by simp [heq]
      rw [hd] at hfold
      simp only [List.foldlM_nil, pure, ok.injEq] at hfold
      subst hfold
      refine ⟨taken, ?_, ho, hle, fun _ => heq⟩
      rw [dns_message.NameScan.run_loop]
      simp [hr, hget, out]
  · -- The field ended.
    rw [DnsName.fold_done (s, L, B, o) (by simp [hr]), ok.injEq] at hfold
    subst hfold
    refine ⟨taken, ?_, ho, hle, by simp [hr]⟩
    rw [dns_message.NameScan.run_loop]
    simp [hr, out]
  · -- The field failed.
    rw [DnsName.fold_done (s, L, B, o) (by simp [hr]), ok.injEq] at hfold
    subst hfold
    refine ⟨taken, ?_, ho, hle, by simp [hr]⟩
    rw [dns_message.NameScan.run_loop]
    simp [hr, out]

/-- `NameScan::run` from offset `offset` gives what the fold of its octets
gives, having taken the octets up to where the fold stops. -/
theorem run_fold (s0 : dns_message.NameScan) (bytes : Slice U8) (offset : Usize)
    (L : Std.Array U8 16384#usize) (B : Std.Array (U16 × U8) 128#usize)
    (hmax : offset.val + bytes.val.length ≤ Usize.max) (st : St)
    (hfold : List.foldlM step (s0, L, B, offset) bytes.val = ok st) :
    ∃ t : Usize, dns_message.NameScan.run s0 bytes offset L B = ok (t, st.1, st.2.1, st.2.2.1) ∧
      st.2.2.2.val = offset.val + t.val ∧ t.val ≤ bytes.val.length ∧
      (st.1.result = .Ok false → t.val = bytes.val.length) := by
  obtain ⟨t, hloop, h1, h2, h3⟩ := run_loop_fold bytes offset hmax _ 0#usize s0 L B offset st rfl
    (by simp) (by simp) (by simpa using hfold)
  refine ⟨t, ?_, h1, h2, h3⟩
  obtain ⟨⟨r, a, b, c, d, e, f⟩, L', B', o'⟩ := st
  simp [dns_message.NameScan.run, hloop, out]

/-! ## The name field against `decodeName` -/

theorem name_run_gen (msg : List U8) (pos : Usize) (limit : Nat) (c : dns_message.Compressed)
    (tbl : Dns.Table) (L : Std.Array U8 16384#usize) (B : Std.Array (U16 × U8) 128#usize)
    (hrep : ∀ k < 16384, (L.val[k]!).val =
      match List.lookup k tbl with | some n => Dns.Name.wireLength n | none => 0)
    (hprior : ∀ e ∈ tbl, 12 ≤ e.1 ∧ e.1 < pos.val)
    (hlim : limit ≤ msg.length) (hmax : limit ≤ Usize.max)
    (bytes : Slice U8) (hbytes : bytes.val = (msg.drop pos.val).take (limit - pos.val)) :
    ∃ (t : Usize) (s : dns_message.NameScan) (L' : Std.Array U8 16384#usize)
      (B' : Std.Array (U16 × U8) 128#usize),
      dns_message.NameScan.run ⟨.Ok false, pos, 0#u8, 0#u8, none, 0#usize, c⟩ bytes pos L B =
        ok (t, s, L', B') ∧
      match Dns.decodeName wire(msg) (DnsName.tblRead c tbl) limit pos.val with
      | .ok (_, e, tbl') =>
        s.result = .Ok true ∧ pos.val + t.val = e ∧
        ∀ k < 16384, (L'.val[k]!).val =
          match List.lookup k (tbl' ++ DnsName.extra c tbl) with
          | some n => Dns.Name.wireLength n
          | none => 0
      | .error _ => s.result ≠ .Ok true := by
  obtain ⟨st, hfold, hout⟩ := DnsName.name_field_gen msg pos limit c tbl L B hrep hprior hlim hmax
  have hp : pos.val ≤ Usize.max := by scalar_tac
  have hlen : pos.val + bytes.val.length ≤ Usize.max := by
    rw [hbytes]; simp only [List.length_take, List.length_drop]; omega
  obtain ⟨t, hrun, h1, -, -⟩ := run_fold _ bytes pos L B hlen st (by rw [hbytes]; exact hfold)
  refine ⟨t, st.1, st.2.1, st.2.2.1, hrun, ?_⟩
  revert hout
  cases Dns.decodeName wire(msg) (DnsName.tblRead c tbl) limit pos.val with
  | error err => exact id
  | ok r =>
    obtain ⟨_, e, tbl'⟩ := r
    rintro ⟨ha, hb, hc⟩
    exact ⟨ha, by omega, hc⟩

/-- **A name field that may end in a pointer, through the reader's loop:
`NameScan::run` decodes what the spec's `decodeName` decodes** (RFC 1035
3.1, 4.1.4). The field starts at `pos`; `bytes` are the message's octets
from `pos` up to `limit`, where its in-line octets may run. `L` holds the
suffix length of every prior occurrence of a name, the spec's table `tbl`,
at every offset a pointer can name (`hrep`); the table's entries are after
the header and before the field (`hprior`). `NameScan::run` from
`NameScan::new(pos, Allowed)` takes the octets at offset `pos`.

When `Dns.decodeName` decodes the field, the scan accepts it (`Ok(true)`),
having taken exactly the field's octets (it ends at the spec's `e`), and
leaves in `L` the suffix lengths of the spec's new table. When the spec
refuses the field (a label past `limit`, an extended or reserved label
type, a pointer to anything but a prior occurrence, a name over 255
octets), the scan does not accept it. -/
theorem name_run (msg : List U8) (pos : Usize) (limit : Nat) (tbl : Dns.Table)
    (L : Std.Array U8 16384#usize) (B : Std.Array (U16 × U8) 128#usize)
    (hrep : ∀ k < 16384, (L.val[k]!).val =
      match List.lookup k tbl with | some n => Dns.Name.wireLength n | none => 0)
    (hprior : ∀ e ∈ tbl, 12 ≤ e.1 ∧ e.1 < pos.val)
    (hlim : limit ≤ msg.length) (hmax : limit ≤ Usize.max)
    (bytes : Slice U8) (hbytes : bytes.val = (msg.drop pos.val).take (limit - pos.val)) :
    ∃ s0, dns_message.NameScan.new pos .Allowed = ok s0 ∧
    ∃ (t : Usize) (s : dns_message.NameScan) (L' : Std.Array U8 16384#usize)
      (B' : Std.Array (U16 × U8) 128#usize),
      dns_message.NameScan.run s0 bytes pos L B = ok (t, s, L', B') ∧
      match Dns.decodeName wire(msg) tbl limit pos.val with
      | .ok (_, e, tbl') =>
        s.result = .Ok true ∧ pos.val + t.val = e ∧
        ∀ k < 16384, (L'.val[k]!).val =
          match List.lookup k tbl' with
          | some n => Dns.Name.wireLength n
          | none => 0
      | .error _ => s.result ≠ .Ok true := by
  refine ⟨_, rfl, ?_⟩
  obtain ⟨t, s, L', B', hrun, hout⟩ :=
    name_run_gen msg pos limit .Allowed tbl L B hrep hprior hlim hmax bytes hbytes
  exact ⟨t, s, L', B', hrun, by simpa [DnsName.tblRead, DnsName.extra] using hout⟩

/-- **A name field that may not end in a pointer, through the reader's
loop: `NameScan::run` decodes what the spec decodes** (RFC 3597 4: the
names in the RDATA of types that are not well-known are not compressed; the
spec reads them with `decodeName` against no prior occurrences and adds
their own occurrences to the table, `decodeRDataNames`). As `name_run`,
from `NameScan::new(pos, Refused)`: the scan accepts exactly the fields the
spec decodes, having taken exactly their octets, and leaves the spec's
table with this field's occurrences in front of the old ones. -/
theorem name_run_literal (msg : List U8) (pos : Usize) (limit : Nat) (tbl : Dns.Table)
    (L : Std.Array U8 16384#usize) (B : Std.Array (U16 × U8) 128#usize)
    (hrep : ∀ k < 16384, (L.val[k]!).val =
      match List.lookup k tbl with | some n => Dns.Name.wireLength n | none => 0)
    (hprior : ∀ e ∈ tbl, 12 ≤ e.1 ∧ e.1 < pos.val)
    (hlim : limit ≤ msg.length) (hmax : limit ≤ Usize.max)
    (bytes : Slice U8) (hbytes : bytes.val = (msg.drop pos.val).take (limit - pos.val)) :
    ∃ s0, dns_message.NameScan.new pos .Refused = ok s0 ∧
    ∃ (t : Usize) (s : dns_message.NameScan) (L' : Std.Array U8 16384#usize)
      (B' : Std.Array (U16 × U8) 128#usize),
      dns_message.NameScan.run s0 bytes pos L B = ok (t, s, L', B') ∧
      match Dns.decodeName wire(msg) [] limit pos.val with
      | .ok (_, e, entries) =>
        s.result = .Ok true ∧ pos.val + t.val = e ∧
        ∀ k < 16384, (L'.val[k]!).val =
          match List.lookup k (entries ++ tbl) with
          | some n => Dns.Name.wireLength n
          | none => 0
      | .error _ => s.result ≠ .Ok true := by
  refine ⟨_, rfl, ?_⟩
  obtain ⟨t, s, L', B', hrun, hout⟩ :=
    name_run_gen msg pos limit .Refused tbl L B hrep hprior hlim hmax bytes hbytes
  exact ⟨t, s, L', B', hrun, by simpa [DnsName.tblRead, DnsName.extra] using hout⟩

end DnsNameRun
