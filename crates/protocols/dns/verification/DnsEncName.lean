import FictionetProtoDns
import Library
import Dns.Facts.ProtoSpec
import DnsName
import DnsEncEmitDefs

/-! # The encoder's name functions on names written in full

`Message::emitter` measures each name field with `expand_field` and
`expand` (`field_end`, then `sized` over `name_size`, a `Cursor` walk), and
`WriteMessage` writes it with `Pieces::name` (the same `Cursor`). For a
field the RFC spec's decoder reads with no table of prior occurrences
(`Dns.decodeName B [] limit pos`: labels in line, no pointer), each of these
succeeds: the measured length is the name's `Dns.Name.wireLength`, the
field ends where the spec says, the chain table is left as it was, and the
writer gives the whole field as one span of the caller's octets. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncName

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)

/-! ## Octets, slices and the spec's labels -/

theorem get_some (bytes : Slice U8) (i : Usize) (h : i.val < bytes.val.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) bytes i =
      ok (some (bytes.val[i.val]'h)) := by
  simp [core.slice.Slice.get, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h]

theorem octet_at (bytes : Slice U8) (q : Nat) (h : q < bytes.val.length) :
    Dns.octet wire(bytes.val) q = (bytes.val[q]'h).val := by
  rw [DnsName.octet_wire bytes.val q h]
  simp [getElem!_pos, h]

theorem wl_cons (l : Dns.Label) (n : Dns.Name) :
    Dns.Name.wireLength (l :: n) = l.length + 1 + Dns.Name.wireLength n := by
  simp [Dns.Name.wireLength, List.foldr_cons]

theorem wl_nil : Dns.Name.wireLength [] = 1 := by
  simp [Dns.Name.wireLength]

theorem slice_length (M : Dns.Bytes) (p b : Nat) (h : p + b ≤ M.length) :
    (Dns.slice M p b).length = b := by
  simp only [Dns.slice, List.length_take, List.length_drop]; omega

theorem length_wire (bytes : Slice U8) : (wire(bytes.val)).length = bytes.val.length := by
  simp

/-- A label or root at `q` below `lim` is the spec's root, label or error. -/
theorem rl_pos {M : Dns.Bytes} {lim q : Nat} {r : _} (h : Dns.readLabels M [] lim q = .ok r) :
    q < lim := by
  by_contra hq
  rw [Dns.readLabels] at h
  simp [hq] at h

theorem rl_root_ok {M : Dns.Bytes} {lim q : Nat} {ls : List (Nat × Dns.Label)} {tpos : Nat}
    {tail : Dns.Name} {e : Nat} (hq : q < lim) (hb : Dns.octet M q = 0)
    (h : Dns.readLabels M [] lim q = .ok (ls, tpos, tail, e)) :
    ls = [] ∧ tpos = q ∧ tail = [] ∧ e = q + 1 := by
  rw [DnsName.rl_root M [] lim q hq hb] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩

theorem rl_label_ok {M : Dns.Bytes} {lim q b : Nat} {ls : List (Nat × Dns.Label)}
    {tpos : Nat} {tail : Dns.Name} {e : Nat} (hq : q < lim) (hb : Dns.octet M q = b)
    (hb0 : b ≠ 0) (hb64 : b < 64)
    (h : Dns.readLabels M [] lim q = .ok (ls, tpos, tail, e)) :
    q + 1 + b ≤ lim ∧ ∃ (ls' : List (Nat × Dns.Label)) (tpos' e' : Nat),
      Dns.readLabels M [] lim (q + 1 + b) = .ok (ls', tpos', tail, e') ∧
      ls = (q, Dns.slice M (q + 1) b) :: ls' ∧ tpos = tpos' ∧ e = e' := by
  rw [DnsName.rl_label M [] lim q b hq hb hb0 hb64] at h
  by_cases hfit : q + 1 + b ≤ lim
  · rw [ite_eq_left hfit] at h
    revert h
    cases hr : Dns.readLabels M [] lim (q + 1 + b) with
    | error _ => intro h; cases h
    | ok r =>
      obtain ⟨ls', tpos', tail', e'⟩ := r
      intro h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      subst h3
      exact ⟨hfit, ls', tpos', e', rfl, h1.symm, h2.symm, h4.symm⟩
  · rw [ite_eq_right hfit] at h; cases h

theorem rl_big {M : Dns.Bytes} {lim q b : Nat} (hq : q < lim) (hb : Dns.octet M q = b)
    (h64 : 64 ≤ b) {r : _} : Dns.readLabels M [] lim q ≠ .ok r := by
  by_cases h192 : 192 ≤ b
  · rw [DnsName.rl_ptr M [] lim q b hq hb h192]
    split <;> simp [List.lookup]
  · obtain ⟨err, herr⟩ := DnsName.rl_ext M [] lim q b hq hb h64 (by omega)
    rw [herr]; simp

theorem decodeName_split {M : Dns.Bytes} {lim s : Nat} {n : Dns.Name} {e : Nat} {t : Dns.Table}
    (h : Dns.decodeName M [] lim s = .ok (n, e, t)) :
    ∃ (ls : List (Nat × Dns.Label)) (tpos : Nat) (tail : Dns.Name),
      Dns.readLabels M [] lim s = .ok (ls, tpos, tail, e) ∧ n = ls.map Prod.snd ++ tail ∧
      Dns.Name.wireLength n ≤ 255 := by
  rw [DnsName.decodeName_eq] at h
  revert h
  cases hr : Dns.readLabels M [] lim s with
  | error _ => intro h; cases h
  | ok r =>
    obtain ⟨ls, tpos, tail, e'⟩ := r
    intro h
    dsimp only at h
    by_cases hlong : Dns.Name.wireLength (ls.map Prod.snd ++ tail) > 255
    · rw [ite_eq_left hlong] at h; cases h
    · rw [ite_eq_right hlong] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      subst h2
      exact ⟨ls, tpos, tail, rfl, h1.symm, by rw [← h1]; omega⟩

/-! ## One label of a `Cursor` -/

theorem literal_mid (c : dns_message.Cursor) (bytes : Slice U8) (tag : U8)
    (hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) bytes c.at =
      ok (some tag))
    (hb : tag.val < 64) (hb0 : tag.val ≠ 0) (hlen : c.limit.val ≤ bytes.val.length)
    (hat : c.at.val < c.limit.val) (hfit : c.at.val + tag.val + 1 ≤ c.limit.val)
    (hsz : c.size.val + tag.val + 1 ≤ 255) :
    ∃ (i6 i7 : Usize), i6.val = c.at.val + tag.val + 1 ∧ i7.val = c.size.val + tag.val + 1 ∧
      dns_message.Cursor.literal c bytes =
        ok (.Ok (some { start := c.at, «end» := i6 }), { c with «at» := i6, size := i7 }) := by
  have hnot : ¬ (c.at ≥ c.limit) := by scalar_tac
  have hk : (core.convert.num.FromUsizeU8.from tag).val = tag.val :=
    core.convert.num.FromUsizeU8.from_val_eq tag
  have h1 : (1#usize).val = 1 := rfl
  have htag0 : tag ≠ 0#u8 := fun h => hb0 (by rw [h]; rfl)
  obtain ⟨w, hw, hwv⟩ := Library.ok_of_spec (Usize.add_spec
    (x := core.convert.num.FromUsizeU8.from tag) (y := 1#usize) (by rw [hk, h1]; scalar_tac))
  have hwv' : w.val = c.at.val * 0 + tag.val + 1 := by rw [hwv, hk, h1]; omega
  obtain ⟨i2, hi2, hi2v, hi2le⟩ := Library.ok_of_spec (Usize.sub_spec
    (x := c.limit) (y := c.at) (by scalar_tac))
  have hlt : ¬ (i2 < w) := by scalar_tac
  obtain ⟨i4, hi4, hi4v, hi4le⟩ := Library.ok_of_spec (Usize.sub_spec
    (x := Slice.len bytes) (y := c.at) (by simp [Slice.len]; omega))
  have hlt2 : ¬ (i4 < w) := by simp [Slice.len] at hi4v; scalar_tac
  obtain ⟨i5, hi5, hi5v, hi5le⟩ := Library.ok_of_spec (Usize.sub_spec
    (x := 255#usize) (y := c.size) (by scalar_tac))
  have hlt3 : ¬ (i5 < w) := by scalar_tac
  obtain ⟨a6, ha6, ha6v⟩ := Library.ok_of_spec (Usize.add_spec (x := c.at) (y := w)
    (by scalar_tac))
  obtain ⟨a7, ha7, ha7v⟩ := Library.ok_of_spec (Usize.add_spec (x := c.size) (y := w)
    (by scalar_tac))
  refine ⟨a6, a7, ?_, ?_, ?_⟩
  · rw [ha6v, hwv']; omega
  · rw [ha7v, hwv']; omega
  · unfold dns_message.Cursor.literal
    simp only [hnot, ↓reduceIte, hget, bind_ok, lift, DnsName.and192, hb, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hw, hi2, hlt, hi4, hlt2, hi5, hlt3, ha6, ha7, htag0]
/-- The root octet at `c.at` of a cursor that is still inline: the literal sets `done`
and `end`. -/
theorem literal_root (c : dns_message.Cursor) (bytes : Slice U8) (tag : U8)
    (hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) bytes c.at =
      ok (some tag))
    (hb0 : tag.val = 0) (hin : c.inline = true) (hlen : c.limit.val ≤ bytes.val.length)
    (hat : c.at.val < c.limit.val) (hfit : c.at.val + tag.val + 1 ≤ c.limit.val)
    (hsz : c.size.val + tag.val + 1 ≤ 255) :
    ∃ (i6 i7 : Usize), i6.val = c.at.val + 1 ∧ i7.val = c.size.val + 1 ∧
      dns_message.Cursor.literal c bytes =
        ok (.Ok (some { start := c.at, «end» := i6 }),
          { c with «at» := i6, size := i7, inline := false, «end» := i6, done := true }) := by
  have hnot : ¬ (c.at ≥ c.limit) := by scalar_tac
  have hk : (core.convert.num.FromUsizeU8.from tag).val = tag.val :=
    core.convert.num.FromUsizeU8.from_val_eq tag
  have htag0 : tag = 0#u8 := UScalar.eq_of_val_eq (by rw [hb0]; rfl)
  have h1 : (1#usize).val = 1 := rfl
  obtain ⟨w, hw, hwv⟩ := Library.ok_of_spec (Usize.add_spec
    (x := core.convert.num.FromUsizeU8.from tag) (y := 1#usize) (by rw [hk, h1]; scalar_tac))
  have hwv' : w.val = 1 := by rw [hwv, hk, h1, hb0]
  obtain ⟨i2, hi2, hi2v, hi2le⟩ := Library.ok_of_spec (Usize.sub_spec
    (x := c.limit) (y := c.at) (by scalar_tac))
  have hlt : ¬ (i2 < w) := by scalar_tac
  obtain ⟨i4, hi4, hi4v, hi4le⟩ := Library.ok_of_spec (Usize.sub_spec
    (x := Slice.len bytes) (y := c.at) (by simp [Slice.len]; omega))
  have hlt2 : ¬ (i4 < w) := by simp [Slice.len] at hi4v; scalar_tac
  obtain ⟨i5, hi5, hi5v, hi5le⟩ := Library.ok_of_spec (Usize.sub_spec
    (x := 255#usize) (y := c.size) (by scalar_tac))
  have hlt3 : ¬ (i5 < w) := by scalar_tac
  obtain ⟨a6, ha6, ha6v⟩ := Library.ok_of_spec (Usize.add_spec (x := c.at) (y := w)
    (by scalar_tac))
  obtain ⟨a7, ha7, ha7v⟩ := Library.ok_of_spec (Usize.add_spec (x := c.size) (y := w)
    (by scalar_tac))
  refine ⟨a6, a7, ?_, ?_, ?_⟩
  · rw [ha6v, hwv']
  · rw [ha7v, hwv']
  · unfold dns_message.Cursor.literal
    have hb64 : tag.val < 64 := by omega
    simp only [hnot, ↓reduceIte, hget, bind_ok, lift, DnsName.and192, hb64, bne_self_eq_false,
      Bool.false_eq_true, hw, hi2, hlt, hi4, hlt2, hi5, hlt3, ha6, ha7]
    simp only [htag0, hin, ↓reduceIte]

/-- `Cursor::next` on a label (the tag is not a pointer's): the literal. -/
theorem next_mid (c : dns_message.Cursor) (bytes : Slice U8) (ch : dns_message.Chains)
    (tag : U8) (hd : c.done = false)
    (hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) bytes c.at =
      ok (some tag))
    (hb : tag.val < 64) (hb0 : tag.val ≠ 0) (hlen : c.limit.val ≤ bytes.val.length)
    (hat : c.at.val < c.limit.val) (hfit : c.at.val + tag.val + 1 ≤ c.limit.val)
    (hsz : c.size.val + tag.val + 1 ≤ 255) :
    ∃ (i6 i7 : Usize), i6.val = c.at.val + tag.val + 1 ∧ i7.val = c.size.val + tag.val + 1 ∧
      dns_message.Cursor.next c bytes ch =
        ok (.Ok (some { start := c.at, «end» := i6 }), { c with «at» := i6, size := i7 }) := by
  obtain ⟨i6, i7, h6, h7, hl⟩ := literal_mid c bytes tag hget hb hb0 hlen hat hfit hsz
  refine ⟨i6, i7, h6, h7, ?_⟩
  have hne : (0#u8 = 192#u8) = False := by decide
  unfold dns_message.Cursor.next
  simp only [hd, Bool.false_eq_true, ↓reduceIte, hget, bind_ok, lift, DnsName.and192, hb, hne]
  rw [hd] at hl
  exact hl

/-- `Cursor::next` on the root octet of an inline cursor: `done` and `end` are set. -/
theorem next_root (c : dns_message.Cursor) (bytes : Slice U8) (ch : dns_message.Chains)
    (tag : U8) (hd : c.done = false) (hin : c.inline = true)
    (hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) bytes c.at =
      ok (some tag))
    (hb0 : tag.val = 0) (hlen : c.limit.val ≤ bytes.val.length)
    (hat : c.at.val < c.limit.val) (hfit : c.at.val + tag.val + 1 ≤ c.limit.val)
    (hsz : c.size.val + tag.val + 1 ≤ 255) :
    ∃ (i6 i7 : Usize), i6.val = c.at.val + 1 ∧ i7.val = c.size.val + 1 ∧
      dns_message.Cursor.next c bytes ch =
        ok (.Ok (some { start := c.at, «end» := i6 }),
          { c with «at» := i6, size := i7, inline := false, «end» := i6, done := true }) := by
  obtain ⟨i6, i7, h6, h7, hl⟩ := literal_root c bytes tag hget hb0 hin hlen hat hfit hsz
  refine ⟨i6, i7, h6, h7, ?_⟩
  unfold dns_message.Cursor.next
  have hb64 : tag.val < 64 := by omega
  have hne : (0#u8 = 192#u8) = False := by decide
  simp only [hd, Bool.false_eq_true, ↓reduceIte, hget, bind_ok, lift, DnsName.and192, hb64, hne]
  exact hl


/-! ## `field_end`: the in-line labels of a field end ap its root -/

theorem field_end_loop_ok (bytes : Slice U8) (lim : Usize) (hl : lim.val ≤ bytes.val.length) :
    ∀ (n : Nat) (ap : Usize) (ls : List (Nat × Dns.Label)) (tpos : Nat) (tail : Dns.Name)
      (e : Nat),
      lim.val - ap.val = n → Dns.readLabels wire(bytes.val) [] lim.val ap.val =
        .ok (ls, tpos, tail, e) →
      ∃ ev : Usize, ev.val = e ∧
        dns_message.field_end_loop bytes lim ap = ok (.Ok (ev, 0#usize)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ap ls tpos tail e hn h
  have hq := rl_pos h
  have hat : ap.val < bytes.val.length := by omega
  have hoct := octet_at bytes ap.val hat
  have hget := get_some bytes ap hat
  have hnot : ¬ (ap ≥ lim) := by scalar_tac
  obtain ⟨tag, htag⟩ : ∃ t, bytes.val[ap.val]'hat = t := ⟨_, rfl⟩
  rw [htag] at hoct hget
  by_cases h64 : 64 ≤ tag.val
  · exact absurd h (rl_big hq hoct h64)
  have hb64 : tag.val < 64 := by omega
  have hand : tag &&& 192#u8 = 0#u8 := by rw [DnsName.and192]; simp [hb64]
  by_cases h0 : tag.val = 0
  · obtain ⟨hls, htpos, htail, he⟩ := rl_root_ok hq (hoct.trans h0) h
    have htag0 : tag = 0#u8 := UScalar.eq_of_val_eq (by simp [h0])
    obtain ⟨z, hz, hzv⟩ := DnsName.usize_add_some ap 1#usize (by scalar_tac)
    refine ⟨z, by rw [hzv, he]; simp, ?_⟩
    rw [dns_message.field_end_loop]
    simp only [hnot, ↓reduceIte, hget, bind_ok, lift]
    rw [hand]
    simp only [hz, core.option.Option.ok_or, bind_ok, Library.result_branch_ok, htag0, ↓reduceIte]
    rfl
  · obtain ⟨hfit, ls', tpos', e', hr', -, -, he'⟩ := rl_label_ok hq hoct h0 hb64 h
    have hk : (core.convert.num.FromUsizeU8.from tag).val = tag.val :=
      core.convert.num.FromUsizeU8.from_val_eq tag
    have h1 : (1#usize).val = 1 := rfl
    have hnz : tag ≠ 0#u8 := fun h' => h0 (by rw [h']; rfl)
    obtain ⟨z, hz, hzv⟩ := DnsName.usize_add_some ap 1#usize (by scalar_tac)
    obtain ⟨ap', hap', hap'v⟩ := DnsName.usize_add_some z (core.convert.num.FromUsizeU8.from tag)
      (by rw [hzv, hk, h1]; scalar_tac)
    have hap'val : ap'.val = ap.val + 1 + tag.val := by rw [hap'v, hzv, hk, h1]
    have hlt : lim.val - ap'.val < n := by omega
    obtain ⟨ev, hev, hfe⟩ := ih _ hlt ap' ls' tpos' tail e' rfl (by rw [hap'val]; exact hr')
    refine ⟨ev, by omega, ?_⟩
    rw [dns_message.field_end_loop]
    simp only [hnot, ↓reduceIte, hget, bind_ok, lift]
    rw [hand]
    simp only [hz, core.option.Option.ok_or, bind_ok, Library.result_branch_ok, hap', hnz]
    rw [hfe]
    rfl


/-! ## `name_size`: the cursor walk over the labels -/

theorem nsl_step (bytes : Slice U8) (ch : dns_message.Chains) (c c1 : dns_message.Cursor)
    (sp : fictionet_codec.parse.Span) (hd : c.done = false)
    (hn : dns_message.Cursor.next c bytes ch = ok (.Ok (some sp), c1)) :
    dns_message.name_size_loop bytes ch c none = dns_message.name_size_loop bytes ch c1 none := by
  rw [dns_message.name_size_loop]
  simp [hd, hn]

theorem nsl_done (bytes : Slice U8) (ch : dns_message.Chains) (c : dns_message.Cursor)
    (hd : c.done = true) :
    dns_message.name_size_loop bytes ch c none = ok (c, none) := by
  rw [dns_message.name_size_loop]
  simp [hd]

theorem name_size_loop_ok (bytes : Slice U8) (ch : dns_message.Chains) (lim : Usize)
    (hl : lim.val ≤ bytes.val.length) :
    ∀ (n : Nat) (c : dns_message.Cursor) (ls : List (Nat × Dns.Label)) (tpos : Nat)
      (tail : Dns.Name) (e : Nat),
      lim.val - c.at.val = n → c.limit.val = lim.val → c.done = false → c.inline = true →
      Dns.readLabels wire(bytes.val) [] lim.val c.at.val = .ok (ls, tpos, tail, e) →
      c.size.val + Dns.Name.wireLength (ls.map Prod.snd ++ tail) ≤ 255 →
      ∃ c' : dns_message.Cursor, dns_message.name_size_loop bytes ch c none = ok (c', none) ∧
        c'.size.val = c.size.val + Dns.Name.wireLength (ls.map Prod.snd ++ tail) ∧
        c'.end.val = e := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c ls tpos tail e hn hlim hd hin h hsz
  have hq := rl_pos h
  have hat : c.at.val < bytes.val.length := by omega
  have hget := get_some bytes c.at hat
  obtain ⟨tag, htag⟩ : ∃ t, bytes.val[c.at.val]'hat = t := ⟨_, rfl⟩
  rw [htag] at hget
  have hoct := octet_at bytes c.at.val hat
  rw [htag] at hoct
  by_cases h64 : 64 ≤ tag.val
  · exact absurd h (rl_big hq hoct h64)
  have hb64 : tag.val < 64 := by omega
  by_cases h0 : tag.val = 0
  · obtain ⟨hls, htpos, htail, he⟩ := rl_root_ok hq (hoct.trans h0) h
    subst hls htail
    simp only [List.map_nil, List.nil_append, wl_nil] at hsz ⊢
    obtain ⟨i6, i7, h6, h7, hnx⟩ := next_root c bytes ch tag hd hin hget h0 (by omega)
      (by omega) (by omega) (by omega)
    refine ⟨{ c with «at» := i6, size := i7, inline := false, «end» := i6, done := true },
      ?_, ?_, ?_⟩
    · rw [nsl_step bytes ch c _ _ hd hnx]
      exact nsl_done bytes ch _ rfl
    · simp only
      omega
    · simp only
      omega
  · obtain ⟨hfit, ls', tpos', e', hr', hls, -, he⟩ := rl_label_ok hq hoct h0 hb64 h
    subst hls
    have hW : Dns.Name.wireLength ((((c.at.val, Dns.slice wire(bytes.val) (c.at.val + 1) tag.val)
        :: ls').map Prod.snd) ++ tail) =
        tag.val + 1 + Dns.Name.wireLength (ls'.map Prod.snd ++ tail) := by
      rw [List.map_cons, List.cons_append, wl_cons,
        slice_length _ _ _ (by rw [length_wire]; omega)]
    rw [hW] at hsz
    obtain ⟨i6, i7, h6, h7, hnx⟩ := next_mid c bytes ch tag hd hget hb64 h0 (by omega)
      (by omega) (by omega) (by omega)
    have hr1 : Dns.readLabels wire(bytes.val) [] lim.val
        ({ c with «at» := i6, size := i7 } : dns_message.Cursor).at.val =
        .ok (ls', tpos', tail, e') := by
      show Dns.readLabels _ [] lim.val i6.val = _
      rw [h6, show c.at.val + tag.val + 1 = c.at.val + 1 + tag.val by omega]
      exact hr'
    have hlt : lim.val - ({ c with «at» := i6, size := i7 } : dns_message.Cursor).at.val < n := by
      show lim.val - i6.val < n
      omega
    obtain ⟨c', hc', hsz', he'⟩ := ih _ hlt { c with «at» := i6, size := i7 } ls' tpos' tail e'
      rfl (by simp [hlim]) (by simp [hd]) (by simp [hin]) hr1 (by
        show i7.val + _ ≤ 255
        omega)
    refine ⟨c', ?_, ?_, ?_⟩
    · rw [nsl_step bytes ch c _ _ hd hnx]
      exact hc'
    · rw [hsz']
      show i7.val + _ = _
      omega
    · rw [he']; exact he.symm


theorem next_done (c : dns_message.Cursor) (bytes : Slice U8) (ch : dns_message.Chains)
    (hd : c.done = true) : dns_message.Cursor.next c bytes ch = ok (.Ok none, c) := by
  unfold dns_message.Cursor.next
  simp [hd]

theorem pointer_none (bytes : Slice U8) (p : Usize) (tag : U8)
    (hget : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) bytes p =
      ok (some tag))
    (hb : tag.val < 64) : dns_message.pointer bytes p = ok none := by
  have hne : (0#u8 != 192#u8) = true := by decide
  unfold dns_message.pointer
  simp only [hget, bind_ok, lift, DnsName.and192, hb, ↓reduceIte, hne]

theorem cursor_new_eq (s lim : Usize) :
    dns_message.Cursor.new s lim = ok (DnsEncEmit.freshCur s lim) := rfl

private theorem usz_sub_inv {x y z : Usize} (h : x - y = ok z) : y.val ≤ x.val ∧ z.val = x.val - y.val := by
  have := UScalar.sub_equiv x y
  rw [h] at this
  simp at this
  omega

private theorem usz_add_inv {x y z : Usize} (h : x + y = ok z) : z.val = x.val + y.val := by
  have := UScalar.add_equiv x y
  rw [h] at this
  simp at this
  omega

/-- In-line labels (not the root) from `p` to `q`, each inside `E`. -/
inductive LitRun (bytes : Slice U8) (E : Nat) : Nat → Nat → Prop
  | nil (p : Nat) : LitRun bytes E p p
  | cons (p q : Nat) (hp : p < bytes.val.length)
      (h0 : 0 < (bytes.val[p]'hp).val) (h64 : (bytes.val[p]'hp).val < 64)
      (hfit : p + 1 + (bytes.val[p]'hp).val ≤ E)
      (h : LitRun bytes E (p + 1 + (bytes.val[p]'hp).val) q) : LitRun bytes E p q

theorem litRun_le {bytes : Slice U8} {E p q : Nat} (h : LitRun bytes E p q) (hp : p ≤ E) :
    p ≤ q ∧ q ≤ E := by
  induction h with
  | nil p => exact ⟨le_refl _, hp⟩
  | cons p q hp' h0 h64 hfit h ih =>
    obtain ⟨h1, h2⟩ := ih hfit
    exact ⟨by omega, h2⟩

theorem octet_of (bytes : Slice U8) (q : Nat) (h : q < bytes.val.length) :
    Dns.octet (DnsEncWalk.spec bytes) q = (bytes.val[q]'h).val :=
  octet_at bytes q h

/-- Labels from `p` to `k`, then the root at `k`: the spec reads them with
no table, ending after the root. -/
theorem litRun_readLabels (bytes : Slice U8) (E : Nat) (hE : E ≤ bytes.length) :
    ∀ {p k : Nat}, LitRun bytes E p k → ∀ (hk : k < E), (bytes.val[k]'(by
      have : E ≤ bytes.val.length := hE; omega)).val = 0 →
      ∃ ls, Dns.readLabels (DnsEncWalk.spec bytes) [] E p = .ok (ls, k, [], k + 1) ∧
        Dns.Name.wireLength (ls.map Prod.snd) = k + 1 - p := by
  intro p k h
  induction h with
  | nil p =>
    intro hk h0
    refine ⟨[], ?_, by simp [wl_nil]⟩
    rw [DnsName.rl_root _ [] E p hk (by rw [octet_of]; exact h0)]
  | cons p q hp h0 h64 hfit h ih =>
    intro hk hz
    obtain ⟨ls, hls, hw⟩ := ih hk hz
    have hle := (litRun_le h (by omega)).1
    refine ⟨(p, Dns.slice (DnsEncWalk.spec bytes) (p + 1) (bytes.val[p]'hp).val) :: ls, ?_, ?_⟩
    · rw [DnsName.rl_label _ [] E p (bytes.val[p]'hp).val (by omega) (octet_of bytes p hp)
        (by omega) h64, ite_eq_left hfit, hls]
    · rw [List.map_cons, wl_cons, hw,
        slice_length _ _ _ (by simp [DnsEncWalk.spec]; have : E ≤ bytes.val.length := hE; omega)]
      omega

/-- Labels then the root, the whole field at most 255 octets: the spec's
name read with no table. -/
theorem litRun_decodeName (bytes : Slice U8) (E : Nat) (hE : E ≤ bytes.length) {p k : Nat}
    (h : LitRun bytes E p k) (hk : k < E)
    (h0 : (bytes.val[k]'(by have : E ≤ bytes.val.length := hE; omega)).val = 0)
    (h255 : k + 1 - p ≤ 255) :
    ∃ n t, Dns.decodeName (DnsEncWalk.spec bytes) [] E p = .ok (n, k + 1, t) := by
  obtain ⟨ls, hls, hw⟩ := litRun_readLabels bytes E hE h hk h0
  have hn : ¬ (Dns.Name.wireLength (ls.map Prod.snd) > 255) := by
    rw [hw]; omega
  refine ⟨ls.map Prod.snd, Dns.suffixEntries ls [] ++ (k, []) :: [], ?_⟩
  rw [DnsName.decodeName_eq, hls]
  simp only [List.append_nil]
  rw [ite_eq_right hn]

theorem litRun_snoc {bytes : Slice U8} {E p q : Nat} (h : LitRun bytes E p q)
    (hq : q < bytes.val.length) (h0 : 0 < (bytes.val[q]'hq).val) (h64 : (bytes.val[q]'hq).val < 64)
    (hfit : q + 1 + (bytes.val[q]'hq).val ≤ E) :
    LitRun bytes E p (q + 1 + (bytes.val[q]'hq).val) := by
  induction h with
  | nil p => exact LitRun.cons p _ hq h0 h64 hfit (LitRun.nil _)
  | cons p q' hp h0' h64' hfit' h ih => exact LitRun.cons p _ hp h0' h64' hfit' (ih hq h0 h64 hfit)

/-- An error path of a hypothesis `... = ok (.Ok _, _)`: a bind into `ok (.Err _, _)`. -/
local macro "kill " h:ident : tactic => `(tactic| (obtain ⟨_, -, $h:ident⟩ := DnsEncEmit.bind_inv _ _ _ $h:ident; simp at $h:ident))

theorem get_eq (bytes : Slice U8) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) bytes i =
      ok (bytes.val[i.val]?) := by
  simp [core.slice.Slice.get, Slice.getElem?_Usize_eq]

theorem get_some_inv {bytes : Slice U8} {i : Usize} {tag : U8}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice U8) bytes i = ok (some tag)) :
    ∃ hlt : i.val < bytes.val.length, bytes.val[i.val]'hlt = tag := by
  rw [get_eq, ok.injEq] at h
  have hlt : i.val < bytes.val.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; simp at h
  refine ⟨hlt, ?_⟩
  rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at h
  exact h

theorem u8_and192 (b : U8) : (b &&& 192#u8 = 0#u8 ↔ b.val < 64) ∧ (b &&& 192#u8 = 192#u8 ↔ 192 ≤ b.val) := by
  rw [DnsName.and192]
  have hb : b.val < 256 := by scalar_tac
  constructor
  · split_ifs <;> simp_all
  · split_ifs <;> simp_all <;> omega

/-- What `Cursor::literal` giving a span says: a label or the root at the
cursor, inside its limit and the octets, the size at most 255. -/
theorem literal_inv (c : dns_message.Cursor) (bytes : Slice U8) (sp : fictionet_codec.parse.Span)
    (c1 : dns_message.Cursor)
    (h : dns_message.Cursor.literal c bytes = ok (.Ok (some sp), c1)) :
    ∃ (hlt : c.at.val < bytes.val.length),
      c.at.val < c.limit.val ∧ (bytes.val[c.at.val]'hlt).val < 64 ∧ sp.start = c.at ∧
      sp.end.val = c.at.val + (bytes.val[c.at.val]'hlt).val + 1 ∧ sp.end.val ≤ c.limit.val ∧
      sp.end.val ≤ bytes.val.length ∧ c.size.val + (bytes.val[c.at.val]'hlt).val + 1 ≤ 255 ∧
      c1.at = sp.end ∧ c1.size.val = c.size.val + (bytes.val[c.at.val]'hlt).val + 1 ∧
      c1.start = c.start ∧ c1.limit = c.limit ∧
      ((bytes.val[c.at.val]'hlt).val ≠ 0 → c1.done = c.done ∧ c1.inline = c.inline ∧ c1.end = c.end) ∧
      ((bytes.val[c.at.val]'hlt).val = 0 → c1.done = true ∧ (c.inline = true → c1.end = sp.end)) := by
  unfold dns_message.Cursor.literal at h
  split at h
  · kill h
  rename_i hge
  have hlim : c.at.val < c.limit.val := by
    rw [ge_iff_le, UScalar.le_equiv] at hge; omega
  obtain ⟨o, ho, h⟩ := DnsEncEmit.bind_inv _ _ _ h
  cases o with
  | none => kill h
  | some tag =>
  obtain ⟨hlt, htag⟩ := get_some_inv ho
  refine ⟨hlt, hlim, ?_⟩
  rw [htag]
  obtain ⟨i, hi, h⟩ := DnsEncEmit.bind_inv _ _ _ h
  simp only [lift, ok.injEq] at hi
  subst hi
  split at h
  · simp at h
  rename_i hand
  have h64 : tag.val < 64 := by
    have : tag &&& 192#u8 = 0#u8 := by
      by_contra hc; apply hand; simp [hc]
    exact (u8_and192 tag).1.mp this
  obtain ⟨i1, hi1, h⟩ := DnsEncEmit.bind_inv _ _ _ h
  simp only [lift, ok.injEq] at hi1
  subst hi1
  obtain ⟨wd, hwd, h⟩ := DnsEncEmit.bind_inv _ _ _ h
  have hwdv := usz_add_inv hwd
  rw [core.convert.num.FromUsizeU8.from_val_eq] at hwdv
  have h1v : (1#usize : Usize).val = 1 := rfl
  obtain ⟨i2, hi2, h⟩ := DnsEncEmit.bind_inv _ _ _ h
  have hi2v := usz_sub_inv hi2
  split at h
  · kill h
  rename_i hlt2
  obtain ⟨i4, hi4, h⟩ := DnsEncEmit.bind_inv _ _ _ h
  have hi4v := usz_sub_inv hi4
  split at h
  · kill h
  rename_i hlt4
  obtain ⟨i5, hi5, h⟩ := DnsEncEmit.bind_inv _ _ _ h
  have hi5v := usz_sub_inv hi5
  split at h
  · simp at h
  rename_i hlt5
  obtain ⟨i6, hi6, h⟩ := DnsEncEmit.bind_inv _ _ _ h
  have hi6v := usz_add_inv hi6
  obtain ⟨i7, hi7, h⟩ := DnsEncEmit.bind_inv _ _ _ h
  have hi7v := usz_add_inv hi7
  rw [UScalar.lt_equiv] at hlt2 hlt4 hlt5
  simp only [Slice.len_val] at hi4v
  have hbl : bytes.length = bytes.val.length := rfl
  have h255 : (255#usize : Usize).val = 255 := rfl
  split at h
  · rename_i ht0
    have ht0v : tag.val = 0 := by rw [ht0]; rfl
    split at h
    · rename_i hin
      simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨h64, rfl, by simp; omega, by simp; omega, by simp; omega, by omega, rfl,
        by simp; omega, rfl, rfl, fun h => absurd ht0v h, fun _ => ⟨rfl, fun _ => rfl⟩⟩
    · simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨h64, rfl, by simp; omega, by simp; omega, by simp; omega, by omega, rfl,
        by simp; omega, rfl, rfl, fun h => absurd ht0v h, fun _ => ⟨rfl, fun h => by simp_all⟩⟩
  · rename_i ht0
    have ht0v : tag.val ≠ 0 := fun hh => ht0 (UScalar.eq_of_val_eq (by rw [hh]; rfl))
    simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨h64, rfl, by simp; omega, by simp; omega, by simp; omega, by omega, rfl,
      by simp; omega, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun h => absurd h ht0v⟩

theorem literal_not_none (c : dns_message.Cursor) (bytes : Slice U8) (c1 : dns_message.Cursor)
    (h : dns_message.Cursor.literal c bytes = ok (.Ok none, c1)) : False := by
  unfold dns_message.Cursor.literal at h
  split at h
  · kill h
  obtain ⟨o, -, h⟩ := DnsEncEmit.bind_inv _ _ _ h
  cases o with
  | none => kill h
  | some tag =>
  repeat (first
    | (obtain ⟨_, -, h⟩ := DnsEncEmit.bind_inv _ _ _ h)
    | (split at h)
    | (kill h)
    | (simp at h))

theorem literal_big_err (c : dns_message.Cursor) (bytes : Slice U8)
    (hlt : c.at.val < bytes.val.length) (h64 : 64 ≤ (bytes.val[c.at.val]'hlt).val)
    (o : Option fictionet_codec.parse.Span) (c1 : dns_message.Cursor)
    (h : dns_message.Cursor.literal c bytes = ok (.Ok o, c1)) : False := by
  cases o with
  | none => exact literal_not_none c bytes c1 h
  | some sp =>
    obtain ⟨hlt2, -, h64', -⟩ := literal_inv c bytes sp c1 h
    omega

/-- `Cursor::jump` going on: no pointer and nothing moved, or the cursor was
inside its limit. -/
theorem jump_ok (c : dns_message.Cursor) (bytes : Slice U8) (ch : dns_message.Chains)
    (c1 : dns_message.Cursor) (h : dns_message.Cursor.jump c bytes ch = ok (.Ok (), c1)) :
    c1 = c ∨ c.at.val < c.limit.val := by
  unfold dns_message.Cursor.jump at h
  obtain ⟨o, -, h⟩ := DnsEncEmit.bind_inv _ _ _ h
  split at h
  · left
    have h' : (ok (core.result.Result.Ok (), c) : Result _) = ok (.Ok (), c1) := h
    simp only [ok.injEq, Prod.mk.injEq] at h'; exact h'.2.symm
  · right
    split at h
    · simp at h
    · rename_i hge; rw [ge_iff_le, UScalar.le_equiv] at hge; omega

theorem jump_none (c : dns_message.Cursor) (bytes : Slice U8) (ch : dns_message.Chains)
    (hp : dns_message.pointer bytes c.at = ok none) :
    dns_message.Cursor.jump c bytes ch = ok (.Ok (), c) := by
  unfold dns_message.Cursor.jump
  simp [hp]

theorem next_cases (c : dns_message.Cursor) (bytes : Slice U8) (ch : dns_message.Chains)
    (r : core.result.Result (Option fictionet_codec.parse.Span) dns_message.Error)
    (c1 : dns_message.Cursor) (hd : c.done = false)
    (h : dns_message.Cursor.next c bytes ch = ok (r, c1)) :
    dns_message.Cursor.literal c bytes = ok (r, c1) ∨
    (∃ (hlt : c.at.val < bytes.val.length), 192 ≤ (bytes.val[c.at.val]'hlt).val ∧
      ((∃ c0, (c0 = c ∨ c.at.val < c.limit.val) ∧ dns_message.Cursor.literal c0 bytes = ok (r, c1)) ∨
        ∃ err, r = .Err err)) := by
  unfold dns_message.Cursor.next at h
  simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨o, ho, h⟩ := DnsEncEmit.bind_inv _ _ _ h
  cases o with
  | none => exact Or.inl h
  | some tag =>
    obtain ⟨hlt, htag⟩ := get_some_inv ho
    obtain ⟨i, hi, h⟩ := DnsEncEmit.bind_inv _ _ _ h
    simp only [lift, ok.injEq] at hi
    subst hi
    split at h
    · rename_i h192
      right
      refine ⟨hlt, by rw [htag]; exact (u8_and192 tag).2.mp h192, ?_⟩
      obtain ⟨⟨rr, c0⟩, hj, h⟩ := DnsEncEmit.bind_inv _ _ _ h
      obtain ⟨cf, hcf, h⟩ := DnsEncEmit.bind_inv _ _ _ h
      cases rr with
      | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
        subst hcf
        cases u
        exact Or.inl ⟨c0, jump_ok c bytes ch c0 hj, h⟩
      | Err err =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
        subst hcf
        obtain ⟨r1, hr1, h⟩ := DnsEncEmit.bind_inv _ _ _ h
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hr1
        simp only [ok.injEq, Prod.mk.injEq] at h
        refine Or.inr ⟨err, ?_⟩
        rw [← h.1]
        revert hr1
        simp
        intro h'; exact h'.symm
    · left; exact h

/-- At a cursor with no pointer, `Cursor::next` is `Cursor::literal`. -/
theorem next_noptr (c : dns_message.Cursor) (bytes : Slice U8) (ch : dns_message.Chains)
    (hd : c.done = false) (hp : dns_message.pointer bytes c.at = ok none) :
    dns_message.Cursor.next c bytes ch = dns_message.Cursor.literal c bytes := by
  unfold dns_message.Cursor.next
  simp only [hd, Bool.false_eq_true, ↓reduceIte]
  rw [get_eq]
  cases ho : bytes.val[c.at.val]? with
  | none => simp
  | some tag =>
    simp [jump_none c bytes ch hp, core.result.Result.Insts.CoreOpsTry.branch]
    exact bind_tc_ok _ (fun _ => dns_message.Cursor.literal c bytes)

theorem pointer_of_lt (bytes : Slice U8) (p : Usize) (hlt : p.val < bytes.val.length)
    (h64 : (bytes.val[p.val]'hlt).val < 64) : dns_message.pointer bytes p = ok none :=
  pointer_none bytes p _ (get_some bytes p hlt) h64

/-- `Cursor::next` going on from a cursor not past its root: the cursor was
inside its limit. -/
theorem next_ok_lt (c : dns_message.Cursor) (bytes : Slice U8) (ch : dns_message.Chains)
    (r : Option fictionet_codec.parse.Span) (c1 : dns_message.Cursor) (hd : c.done = false)
    (h : dns_message.Cursor.next c bytes ch = ok (.Ok r, c1)) : c.at.val < c.limit.val := by
  have hlit : ∀ c0 c2, dns_message.Cursor.literal c0 bytes = ok (.Ok r, c2) → c0.at.val < c0.limit.val := by
    intro c0 c2 hl
    cases r with
    | none => exact (literal_not_none c0 bytes c2 hl).elim
    | some sp => obtain ⟨-, h1, -⟩ := literal_inv c0 bytes sp c2 hl; exact h1
  rcases next_cases c bytes ch _ c1 hd h with hl | ⟨-, -, ⟨c0, hc0 | hc0, hl⟩ | ⟨err, he⟩⟩
  · exact hlit c c1 hl
  · subst hc0; exact hlit _ c1 hl
  · exact hc0
  · cases he

/-- A cursor in the field's in-line labels from `p`, before its root. -/
def Inl (bytes : Slice U8) (p E : Nat) (c : dns_message.Cursor) : Prop :=
  c.inline = true ∧ c.start.val = p ∧ c.limit.val = E ∧ c.done = false ∧
    LitRun bytes E p c.at.val ∧ c.size.val = c.at.val - p ∧ p ≤ c.at.val

/-- Where a field's labels from `p` stop: at the root inside `E` (the field
written in full), or at a pointer inside `E`. -/
def LabelsStop (bytes : Slice U8) (p E : Nat) (c' : dns_message.Cursor) : Prop :=
  (∃ k, LitRun bytes E p k ∧ ∃ hk : k < bytes.val.length, k < E ∧ (bytes.val[k]'hk).val = 0 ∧
      k + 1 - p ≤ 255 ∧ c'.end.val = k + 1 ∧ c'.size.val = k + 1 - p) ∨
    (∃ k, LitRun bytes E p k ∧ ∃ hk : k < bytes.val.length, k < E ∧ 192 ≤ (bytes.val[k]'hk).val)

theorem nsl_inv (bytes : Slice U8) (ch : dns_message.Chains) (p E : Nat) (hE : E ≤ bytes.length) :
    ∀ (c : dns_message.Cursor) (fl : Option dns_message.Error),
      DnsEncEmit.Ok (dns_message.name_size_loop bytes ch c fl) (fun r =>
        (fl ≠ none → r.2 ≠ none) ∧ (fl = none → c.done = true → r.1 = c) ∧
        (fl = none → r.2 = none → Inl bytes p E c → LabelsStop bytes p E r.1)) := by
  have hE' : E ≤ bytes.val.length := hE
  apply dns_message.name_size_loop.fixpoint_induct bytes ch
    (motive := fun f => ∀ c fl, DnsEncEmit.Ok (f c fl) (fun r =>
        (fl ≠ none → r.2 ≠ none) ∧ (fl = none → c.done = true → r.1 = c) ∧
        (fl = none → r.2 = none → Inl bytes p E c → LabelsStop bytes p E r.1)))
  · exact DnsEncEmit.Ok.admissible2 _
  · intro f ih c fl r h
    dsimp only at h
    cases fl with
    | some e =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
        ↓reduceIte, ok.injEq] at h
      subst h
      exact ⟨fun _ => by simp, ⟨fun h => by simp at h, fun h => by simp at h⟩⟩
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at h
      refine ⟨fun h => absurd rfl h, ?_, ?_⟩
      · intro _ hd
        simp only [hd, ↓reduceIte, ok.injEq] at h
        rw [← h]
      · intro _ hr2 hinl
        obtain ⟨hin, hst, hli, hd, hrun, hsz, hpa⟩ := hinl
        simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨⟨rr, c1⟩, hn, h⟩ := DnsEncEmit.bind_inv _ _ _ h
        cases rr with
        | Err err =>
          obtain ⟨h1, -, -⟩ := ih c1 (some err) r h
          exact absurd hr2 (h1 (by simp))
        | Ok o =>
          obtain ⟨-, h3, h2⟩ := ih c1 none r h
          have hlt := next_ok_lt c bytes ch o c1 hd hn
          have hltl : c.at.val < bytes.val.length := by omega
          by_cases h192 : 192 ≤ (bytes.val[c.at.val]'hltl).val
          · exact Or.inr ⟨c.at.val, hrun, hltl, by omega, h192⟩
          · have hlit : dns_message.Cursor.literal c bytes = ok (.Ok o, c1) := by
              rcases next_cases c bytes ch _ c1 hd hn with hl | ⟨hlt', h192', -⟩
              · exact hl
              · exact absurd h192' h192
            cases o with
            | none => exact (literal_not_none c bytes c1 hlit).elim
            | some sp =>
              obtain ⟨hlt2, hlim, h64, hss, hse, hsel, -, h255, hat1, hsz1, hst1, hli1, hne0, he0⟩ :=
                literal_inv c bytes sp c1 hlit
              by_cases ht0 : (bytes.val[c.at.val]'hlt2).val = 0
              · obtain ⟨hd1, hend1⟩ := he0 ht0
                have hr := h3 rfl hd1
                rw [hr]
                refine Or.inl ⟨c.at.val, hrun, hlt2, by omega, ht0, by omega, ?_, ?_⟩
                · rw [hend1 hin, hse, ht0]
                · rw [hsz1, hsz, ht0]; omega
              · obtain ⟨hd1, hin1, -⟩ := hne0 ht0
                apply h2 rfl hr2
                refine ⟨by rw [hin1]; exact hin, by rw [hst1]; exact hst, by rw [hli1]; exact hli,
                  by rw [hd1]; exact hd, ?_, ?_, ?_⟩
                · rw [hat1, hse, show c.at.val + (bytes.val[c.at.val]'hlt2).val + 1 =
                    c.at.val + 1 + (bytes.val[c.at.val]'hlt2).val by omega]
                  exact litRun_snoc hrun hlt2 (by omega) h64 (by omega)
                · rw [hsz1, hat1, hse, hsz]; omega
                · rw [hat1, hse]; omega

/-- **What `name_size` measuring a field says**: its labels from `p` stop
at the root inside the limit, the size and end those of the field written in
full, or at a pointer inside the limit. -/
theorem name_size_inv (bytes : Slice U8) (ch : dns_message.Chains) (s E sz a : Usize)
    (hE : E.val ≤ bytes.length)
    (h : dns_message.name_size bytes ch s E = ok (.Ok (sz, a))) :
    (∃ k, LitRun bytes E.val s.val k ∧ ∃ hk : k < bytes.val.length, k < E.val ∧
        (bytes.val[k]'hk).val = 0 ∧ k + 1 - s.val ≤ 255 ∧ a.val = k + 1 ∧ sz.val = k + 1 - s.val) ∨
      (∃ k, LitRun bytes E.val s.val k ∧ ∃ hk : k < bytes.val.length, k < E.val ∧
        192 ≤ (bytes.val[k]'hk).val) := by
  unfold dns_message.name_size at h
  obtain ⟨c0, hc0, h⟩ := DnsEncEmit.bind_inv _ _ _ h
  obtain ⟨⟨c1, f⟩, hl, h⟩ := DnsEncEmit.bind_inv _ _ _ h
  cases f with
  | some e =>
    have h' : (ok (core.result.Result.Err e) : Result _) = ok (.Ok (sz, a)) := h
    simp at h'
  | none =>
    have h' : (ok (core.result.Result.Ok (c1.size, c1.end)) : Result _) = ok (.Ok (sz, a)) := h
    simp only [ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h'
    have h := h'
    obtain ⟨rfl, rfl⟩ := h
    rw [cursor_new_eq, ok.injEq] at hc0
    subst hc0
    obtain ⟨-, -, h3⟩ := nsl_inv bytes ch s.val E.val hE _ none _ hl
    have := h3 rfl rfl ⟨rfl, rfl, rfl, rfl, LitRun.nil _, by simp, le_refl _⟩
    rcases this with ⟨k, h1, hk, h2, h4, h5, h6, h7⟩ | h
    · exact Or.inl ⟨k, h1, hk, h2, h4, h5, h6, h7⟩
    · exact Or.inr h


/-- The emitter builds the chain table up to offset 0: no entries. -/
theorem build_zero (ch : dns_message.Chains) (bytes : Slice U8) :
    dns_message.Chains.build ch bytes 0#usize = ok { ch with stop := 0#usize } := by
  unfold dns_message.Chains.build dns_message.Chains.extend
  by_cases hb : 0 < bytes.val.length
  · simp [hb]
  · have hz : bytes.val.length = 0 := by omega
    simp [hz]

theorem field_end_flat (bytes : Slice U8) (s lim : Usize) {n : Dns.Name} {e : Nat}
    {t : Dns.Table}
    (hd : Dns.decodeName wire(bytes.val) [] lim.val s.val = .ok (n, e, t))
    (hl : lim.val ≤ bytes.length) :
    ∃ ev : Usize, ev.val = e ∧ dns_message.field_end bytes s lim = ok (.Ok (ev, 0#usize)) := by
  obtain ⟨ls, tpos, tail, hr, -, -⟩ := decodeName_split hd
  obtain ⟨ev, hev, hfe⟩ := field_end_loop_ok bytes lim hl _ s ls tpos tail e rfl hr
  exact ⟨ev, hev, hfe⟩

theorem name_size_flat (bytes : Slice U8) (ch : dns_message.Chains) (s lim : Usize)
    {n : Dns.Name} {e : Nat} {t : Dns.Table}
    (hd : Dns.decodeName wire(bytes.val) [] lim.val s.val = .ok (n, e, t))
    (hl : lim.val ≤ bytes.length) :
    ∃ sz ev : Usize, sz.val = n.wireLength ∧ ev.val = e ∧
      dns_message.name_size bytes ch s lim = ok (.Ok (sz, ev)) := by
  obtain ⟨ls, tpos, tail, hr, rfl, hw⟩ := decodeName_split hd
  have hz : ({ «at» := s, start := s, limit := lim, size := 0#usize, inline := true, «end» := s, done := false } : dns_message.Cursor).size.val = 0 := rfl
  obtain ⟨c', hc', hsz', he'⟩ := name_size_loop_ok bytes ch lim hl _ { «at» := s, start := s, limit := lim, size := 0#usize, inline := true, «end» := s, done := false } ls tpos tail e rfl rfl rfl rfl hr (by rw [hz]; omega)
  refine ⟨c'.size, c'.end, by rw [hsz', hz]; omega, he', ?_⟩
  unfold dns_message.name_size dns_message.Cursor.new
  simp only [bind_ok]
  rw [hc']
  simp

theorem expand_flat (bytes : Slice U8) (ch : dns_message.Chains) (s lim : Usize)
    {n : Dns.Name} {e : Nat} {t : Dns.Table}
    (hd : Dns.decodeName wire(bytes.val) [] lim.val s.val = .ok (n, e, t))
    (hl : lim.val ≤ bytes.length) :
    ∃ sz ev : Usize, sz.val = n.wireLength ∧ ev.val = e ∧
      dns_message.expand bytes ch s lim = ok (.Ok (sz, ev), ch) := by
  obtain ⟨sz, ev, hsz, hev, hns⟩ := name_size_flat bytes ch s lim hd hl
  obtain ⟨ev0, hev0, hfe⟩ := field_end_flat bytes s lim hd hl
  refine ⟨sz, ev, hsz, hev, ?_⟩
  unfold dns_message.expand dns_message.sized
  simp [hfe, hns, bind_ok, Library.result_branch_ok]

theorem expand_field_flat («name» : dns_message.Name) (bytes : Slice U8)
    (ch : dns_message.Chains) {n : Dns.Name} {t : Dns.Table}
    (hd : Dns.decodeName wire(bytes.val) [] «name».wire.end.val «name».wire.start.val =
      .ok (n, «name».wire.end.val, t))
    (hl : «name».wire.end.val ≤ bytes.length) :
    ∃ sz : Usize, sz.val = n.wireLength ∧
      dns_message.expand_field «name» bytes ch = ok (.Ok sz, ch) := by
  have hl' : «name».wire.end.val ≤ bytes.val.length := hl
  obtain ⟨sz, ev, hsz, hev, hns⟩ := name_size_flat bytes ch «name».wire.start «name».wire.end hd hl
  obtain ⟨ev0, hev0, hfe⟩ := field_end_flat bytes «name».wire.start «name».wire.end hd hl
  obtain ⟨ls, tpos, tail, hr, -, -⟩ := decodeName_split hd
  have hlt := rl_pos hr
  have hs : ∃ v, fictionet_codec.parse.Span.of «name».wire bytes = ok (some v) := by
    unfold fictionet_codec.parse.Span.of
    simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
    have h : «name».wire.start ≤ «name».wire.end ∧ «name».wire.end ≤ Slice.length bytes := by
      constructor <;> scalar_tac
    simp only [h, and_self, ↓reduceIte]
    exact ⟨_, rfl⟩
  obtain ⟨v, hv⟩ := hs
  have hev0' : ev0 = «name».wire.end := UScalar.eq_of_val_eq hev0
  refine ⟨sz, hsz, ?_⟩
  unfold dns_message.expand_field dns_message.name_field dns_message.sized
  rw [hv]
  simp [hfe, hns, hev0', bind_ok, Library.result_branch_ok, core.option.Option.ok_or]

end DnsEncName
