import FictionetProtoDns
import Library
import Dns.Facts.ProtoSpec
import DnsName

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


/-! ## `Pieces::name`: the labels written out, one span -/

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

theorem nl_step (bytes : Slice U8) (ch : dns_message.Chains) (c c1 : dns_message.Cursor)
    (sp : fictionet_codec.parse.Span) (i end0 : Usize) (hd : c.done = false)
    (hp : dns_message.pointer bytes c.at = ok none)
    (hn : dns_message.Cursor.next c bytes ch = ok (.Ok (some sp), c1)) :
    dns_message.Pieces.name_loop c bytes ch i end0 =
      dns_message.Pieces.name_loop c1 bytes ch i sp.«end» := by
  rw [dns_message.Pieces.name_loop]
  simp [hd, hp, hn, bind_ok, Library.result_branch_ok]

theorem name_loop_done (bytes : Slice U8) (ch : dns_message.Chains) (c : dns_message.Cursor)
    (i end0 : Usize) (hd : c.done = true) :
    dns_message.Pieces.name_loop c bytes ch i end0 =
      ok (.Ok (some (dns_message.Piece.Bytes { start := i, «end» := end0 })), c) := by
  rw [dns_message.Pieces.name_loop]
  simp [hd]

theorem name_loop_ok (bytes : Slice U8) (ch : dns_message.Chains) (lim : Usize)
    (hl : lim.val ≤ bytes.val.length) :
    ∀ (n : Nat) (c : dns_message.Cursor) (ls : List (Nat × Dns.Label)) (tpos : Nat)
      (tail : Dns.Name) (e : Nat) (i end0 : Usize),
      lim.val - c.at.val = n → c.limit.val = lim.val → c.done = false → c.inline = true →
      Dns.readLabels wire(bytes.val) [] lim.val c.at.val = .ok (ls, tpos, tail, e) →
      c.size.val + Dns.Name.wireLength (ls.map Prod.snd ++ tail) ≤ 255 →
      ∃ (ev : Usize) (c' : dns_message.Cursor), ev.val = e ∧
        dns_message.Pieces.name_loop c bytes ch i end0 =
          ok (.Ok (some (dns_message.Piece.Bytes { start := i, «end» := ev })), c') ∧
        c'.done = true ∧ c'.end = ev := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c ls tpos tail e i end0 hn hlim hd hin h hsz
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
  have hp := pointer_none bytes c.at tag hget hb64
  by_cases h0 : tag.val = 0
  · obtain ⟨hls, htpos, htail, he⟩ := rl_root_ok hq (hoct.trans h0) h
    subst hls htail
    simp only [List.map_nil, List.nil_append, wl_nil] at hsz
    obtain ⟨i6, i7, h6, h7, hnx⟩ := next_root c bytes ch tag hd hin hget h0 (by omega)
      (by omega) (by omega) (by omega)
    refine ⟨i6, { c with «at» := i6, size := i7, inline := false, «end» := i6, done := true },
      by omega, ?_, rfl, rfl⟩
    rw [nl_step bytes ch c _ _ i end0 hd hp hnx]
    exact name_loop_done bytes ch _ i i6 rfl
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
    obtain ⟨ev, c', hev, hloop, hdone, hend⟩ := ih _ hlt { c with «at» := i6, size := i7 } ls'
      tpos' tail e' i i6 rfl (by simp [hlim]) (by simp [hd]) (by simp [hin]) hr1 (by
        show i7.val + _ ≤ 255
        omega)
    refine ⟨ev, c', hev.trans he.symm, ?_, hdone, hend⟩
    rw [nl_step bytes ch c _ _ i end0 hd hp hnx]
    exact hloop


/-! ## `Pieces::name` after one span and after the cursor is past the root -/

theorem pieces_name_some (p : dns_message.Pieces) (bytes : Slice U8) (ch : dns_message.Chains)
    (th : dns_message.Part) (sp : fictionet_codec.parse.Span) (c c1 c' : dns_message.Cursor)
    (ev : Usize) (hc : p.cursor = c)
    (hn : dns_message.Cursor.next c bytes ch = ok (.Ok (some sp), c1))
    (hl : dns_message.Pieces.name_loop c1 bytes ch sp.start sp.end =
      ok (.Ok (some (dns_message.Piece.Bytes { start := sp.start, «end» := ev })), c')) :
    dns_message.Pieces.name p bytes ch th =
      ok (.Ok (some (dns_message.Piece.Bytes { start := sp.start, «end» := ev })),
        { p with cursor := c' }) := by
  unfold dns_message.Pieces.name
  rw [hc, hn]
  simp [bind_ok, Library.result_branch_ok, hl]

theorem pieces_name_after (q : dns_message.Pieces) (bytes : Slice U8) (ch : dns_message.Chains)
    (th : dns_message.Part) (c' : dns_message.Cursor) (hq : q.cursor = c')
    (hd : c'.done = true) :
    dns_message.Pieces.name q bytes ch th = ok (.Ok none, { q with part := th }) := by
  unfold dns_message.Pieces.name
  rw [hq, next_done c' bytes ch hd]
  simp [bind_ok, Library.result_branch_ok, ← hq]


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

/-- `Pieces::name` from a fresh cursor on a field written in full gives the
whole field as one span, and the next call, with the cursor past the
root, gives no piece and moves to `then`. -/
theorem pieces_name_flat (p : dns_message.Pieces) (bytes : Slice U8)
    (ch : dns_message.Chains) (th : dns_message.Part) (s lim : Usize)
    {n : Dns.Name} {e : Nat} {t : Dns.Table}
    (hc : p.cursor = { «at» := s, start := s, limit := lim, size := 0#usize, inline := true, «end» := s, done := false })
    (hd : Dns.decodeName wire(bytes.val) [] lim.val s.val = .ok (n, e, t))
    (hl : lim.val ≤ bytes.length) :
    ∃ (ev : Usize) (c1 : dns_message.Cursor), ev.val = e ∧ c1.done = true ∧ c1.end = ev ∧
      dns_message.Pieces.name p bytes ch th =
        ok (.Ok (some (.Bytes { start := s, «end» := ev })), { p with cursor := c1 }) ∧
      ∀ q : dns_message.Pieces, q.cursor = c1 →
        dns_message.Pieces.name q bytes ch th = ok (.Ok none, { q with part := th }) := by
  obtain ⟨ls, tpos, tail, hr, rfl, hw⟩ := decodeName_split hd
  have hl' : lim.val ≤ bytes.val.length := hl
  have hz00 : (0#usize).val = 0 := rfl
  have hq : s.val < lim.val := rl_pos hr
  have hat : s.val < bytes.val.length := by omega
  have hget := get_some bytes s hat
  obtain ⟨tag, htag⟩ : ∃ t, bytes.val[s.val]'hat = t := ⟨_, rfl⟩
  rw [htag] at hget
  have hoct := octet_at bytes s.val hat
  rw [htag] at hoct
  have hz0 : ({ «at» := s, start := s, limit := lim, size := 0#usize, inline := true, «end» := s, done := false } : dns_message.Cursor).size.val = 0 := rfl
  by_cases h64 : 64 ≤ tag.val
  · exact absurd hr (rl_big hq hoct h64)
  have hb64 : tag.val < 64 := by omega
  by_cases h0 : tag.val = 0
  · obtain ⟨hls, htpos, htail, he⟩ := rl_root_ok hq (hoct.trans h0) hr
    subst hls htail
    obtain ⟨i6, i7, h6, h7, hnx⟩ := next_root
      { «at» := s, start := s, limit := lim, size := 0#usize, inline := true, «end» := s, done := false } bytes ch tag rfl rfl hget h0 (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    dsimp only at h6 h7
    exact ⟨i6, { «at» := i6, start := s, limit := lim, size := i7, inline := false, «end» := i6, done := true }, by omega, rfl, rfl,
      pieces_name_some p bytes ch th _ _ _ _ i6 hc hnx (name_loop_done bytes ch _ _ _ rfl),
      fun q hq' => pieces_name_after q bytes ch th _ hq' rfl⟩
  · obtain ⟨hfit, ls', tpos', e', hr', hls, -, he⟩ := rl_label_ok hq hoct h0 hb64 hr
    subst hls
    have hW : Dns.Name.wireLength ((((s.val, Dns.slice wire(bytes.val) (s.val + 1) tag.val)
        :: ls').map Prod.snd) ++ tail) =
        tag.val + 1 + Dns.Name.wireLength (ls'.map Prod.snd ++ tail) := by
      rw [List.map_cons, List.cons_append, wl_cons,
        slice_length _ _ _ (by rw [length_wire]; omega)]
    rw [hW] at hw
    obtain ⟨i6, i7, h6, h7, hnx⟩ := next_mid
      { «at» := s, start := s, limit := lim, size := 0#usize, inline := true, «end» := s, done := false } bytes ch tag rfl hget hb64 h0 (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    dsimp only at h6 h7
    have hr1 : Dns.readLabels wire(bytes.val) [] lim.val i6.val = .ok (ls', tpos', tail, e') := by
      rw [h6, show s.val + tag.val + 1 = s.val + 1 + tag.val by omega]
      exact hr'
    obtain ⟨ev, c', hev, hloop, hdone, hend⟩ := name_loop_ok bytes ch lim hl _
      { «at» := i6, start := s, limit := lim, size := i7, inline := true, «end» := s, done := false }
      ls' tpos' tail e' s i6 rfl rfl rfl rfl hr1 (by dsimp only; omega)
    exact ⟨ev, c', hev.trans he.symm, hdone, hend,
      pieces_name_some p bytes ch th _ _ _ _ ev hc hnx hloop,
      fun q hq' => pieces_name_after q bytes ch th c' hq' hdone⟩

end DnsEncName
