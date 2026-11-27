import DnsEncBackEmit

/-! # The encoder's name cursor, read backwards

A name field's in-line octets from `p` are labels (`LitRun`) up to where
they stop: at the root, when the field is written in full, or at a pointer.
`name_size_inv`: when `name_size` measures a field, its labels stop at the
root inside the limit (the field is written in full and the spec reads it
with no table), or at a pointer inside the limit. `name_piece_start`: every
piece `Pieces::name` gives starts with a label's length octet, below 64.
`name_piece_run`: from a field whose labels stop at a pointer, the first
piece is those labels and the cursor stops at the pointer. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncBack

open DnsEncWalk DnsEncEmit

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
    Dns.octet (spec bytes) q = (bytes.val[q]'h).val :=
  DnsEncName.octet_at bytes q h

/-- Labels from `p` to `k`, then the root at `k`: the spec reads them with
no table, ending after the root. -/
theorem litRun_readLabels (bytes : Slice U8) (E : Nat) (hE : E ≤ bytes.length) :
    ∀ {p k : Nat}, LitRun bytes E p k → ∀ (hk : k < E), (bytes.val[k]'(by
      have : E ≤ bytes.val.length := hE; omega)).val = 0 →
      ∃ ls, Dns.readLabels (spec bytes) [] E p = .ok (ls, k, [], k + 1) ∧
        Dns.Name.wireLength (ls.map Prod.snd) = k + 1 - p := by
  intro p k h
  induction h with
  | nil p =>
    intro hk h0
    refine ⟨[], ?_, by simp [DnsEncName.wl_nil]⟩
    rw [DnsName.rl_root _ [] E p hk (by rw [octet_of]; exact h0)]
  | cons p q hp h0 h64 hfit h ih =>
    intro hk hz
    obtain ⟨ls, hls, hw⟩ := ih hk hz
    have hle := (litRun_le h (by omega)).1
    refine ⟨(p, Dns.slice (spec bytes) (p + 1) (bytes.val[p]'hp).val) :: ls, ?_, ?_⟩
    · rw [DnsName.rl_label _ [] E p (bytes.val[p]'hp).val (by omega) (octet_of bytes p hp)
        (by omega) h64, ite_eq_left hfit, hls]
    · rw [List.map_cons, DnsEncName.wl_cons, hw,
        DnsEncName.slice_length _ _ _ (by rw [spec_length]; have : E ≤ bytes.val.length := hE; omega)]
      omega

/-- Labels then the root, the whole field at most 255 octets: the spec's
name read with no table. -/
theorem litRun_decodeName (bytes : Slice U8) (E : Nat) (hE : E ≤ bytes.length) {p k : Nat}
    (h : LitRun bytes E p k) (hk : k < E)
    (h0 : (bytes.val[k]'(by have : E ≤ bytes.val.length := hE; omega)).val = 0)
    (h255 : k + 1 - p ≤ 255) :
    ∃ n t, Dns.decodeName (spec bytes) [] E p = .ok (n, k + 1, t) := by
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
macro "kill " h:ident : tactic => `(tactic| (obtain ⟨_, -, $h:ident⟩ := DnsNameRun.bind_ok_inv $h:ident; simp at $h:ident))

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
  obtain ⟨o, ho, h⟩ := DnsNameRun.bind_ok_inv h
  cases o with
  | none => kill h
  | some tag =>
  obtain ⟨hlt, htag⟩ := get_some_inv ho
  refine ⟨hlt, hlim, ?_⟩
  rw [htag]
  obtain ⟨i, hi, h⟩ := DnsNameRun.bind_ok_inv h
  simp only [lift, ok.injEq] at hi
  subst hi
  split at h
  · simp at h
  rename_i hand
  have h64 : tag.val < 64 := by
    have : tag &&& 192#u8 = 0#u8 := by
      by_contra hc; apply hand; simp [hc]
    exact (u8_and192 tag).1.mp this
  obtain ⟨i1, hi1, h⟩ := DnsNameRun.bind_ok_inv h
  simp only [lift, ok.injEq] at hi1
  subst hi1
  obtain ⟨wd, hwd, h⟩ := DnsNameRun.bind_ok_inv h
  have hwdv := usz_add_inv hwd
  rw [core.convert.num.FromUsizeU8.from_val_eq] at hwdv
  have h1v : (1#usize : Usize).val = 1 := rfl
  obtain ⟨i2, hi2, h⟩ := DnsNameRun.bind_ok_inv h
  have hi2v := usz_sub_inv hi2
  split at h
  · kill h
  rename_i hlt2
  obtain ⟨i4, hi4, h⟩ := DnsNameRun.bind_ok_inv h
  have hi4v := usz_sub_inv hi4
  split at h
  · kill h
  rename_i hlt4
  obtain ⟨i5, hi5, h⟩ := DnsNameRun.bind_ok_inv h
  have hi5v := usz_sub_inv hi5
  split at h
  · simp at h
  rename_i hlt5
  obtain ⟨i6, hi6, h⟩ := DnsNameRun.bind_ok_inv h
  have hi6v := usz_add_inv hi6
  obtain ⟨i7, hi7, h⟩ := DnsNameRun.bind_ok_inv h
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
  obtain ⟨o, -, h⟩ := DnsNameRun.bind_ok_inv h
  cases o with
  | none => kill h
  | some tag =>
  repeat (first
    | (obtain ⟨_, -, h⟩ := DnsNameRun.bind_ok_inv h)
    | (split at h)
    | (kill h)
    | (simp at h))

/-- `Cursor::jump` going on: no pointer and nothing moved, or the cursor was
inside its limit. -/
theorem jump_ok (c : dns_message.Cursor) (bytes : Slice U8) (ch : dns_message.Chains)
    (c1 : dns_message.Cursor) (h : dns_message.Cursor.jump c bytes ch = ok (.Ok (), c1)) :
    c1 = c ∨ c.at.val < c.limit.val := by
  unfold dns_message.Cursor.jump at h
  obtain ⟨o, -, h⟩ := DnsNameRun.bind_ok_inv h
  split at h
  · left
    have h' : (ok (core.result.Result.Ok (), c) : Result _) = ok (.Ok (), c1) := h
    simp only [ok.injEq, Prod.mk.injEq] at h'; exact h'.2.symm
  · right
    split at h
    · simp at h
    · rename_i hge; rw [ge_iff_le, UScalar.le_equiv] at hge; omega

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
  obtain ⟨o, ho, h⟩ := DnsNameRun.bind_ok_inv h
  cases o with
  | none => exact Or.inl h
  | some tag =>
    obtain ⟨hlt, htag⟩ := get_some_inv ho
    obtain ⟨i, hi, h⟩ := DnsNameRun.bind_ok_inv h
    simp only [lift, ok.injEq] at hi
    subst hi
    split at h
    · rename_i h192
      right
      refine ⟨hlt, by rw [htag]; exact (u8_and192 tag).2.mp h192, ?_⟩
      obtain ⟨⟨rr, c0⟩, hj, h⟩ := DnsNameRun.bind_ok_inv h
      obtain ⟨cf, hcf, h⟩ := DnsNameRun.bind_ok_inv h
      cases rr with
      | Ok u =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
        subst hcf
        cases u
        exact Or.inl ⟨c0, jump_ok c bytes ch c0 hj, h⟩
      | Err err =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
        subst hcf
        obtain ⟨r1, hr1, h⟩ := DnsNameRun.bind_ok_inv h
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hr1
        simp only [ok.injEq, Prod.mk.injEq] at h
        refine Or.inr ⟨err, ?_⟩
        rw [← h.1]
        revert hr1
        simp
        intro h'; exact h'.symm
    · left; exact h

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

/-! ## `name_size` -/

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
      Ok (dns_message.name_size_loop bytes ch c fl) (fun r =>
        (fl ≠ none → r.2 ≠ none) ∧ (fl = none → c.done = true → r.1 = c) ∧
        (fl = none → r.2 = none → Inl bytes p E c → LabelsStop bytes p E r.1)) := by
  have hE' : E ≤ bytes.val.length := hE
  apply dns_message.name_size_loop.fixpoint_induct bytes ch
    (motive := fun f => ∀ c fl, Ok (f c fl) (fun r =>
        (fl ≠ none → r.2 ≠ none) ∧ (fl = none → c.done = true → r.1 = c) ∧
        (fl = none → r.2 = none → Inl bytes p E c → LabelsStop bytes p E r.1)))
  · exact Ok.admissible2 _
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
        obtain ⟨⟨rr, c1⟩, hn, h⟩ := DnsNameRun.bind_ok_inv h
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
  obtain ⟨c0, hc0, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨⟨c1, f⟩, hl, h⟩ := DnsNameRun.bind_ok_inv h
  cases f with
  | some e =>
    have h' : (ok (core.result.Result.Err e) : Result _) = ok (.Ok (sz, a)) := h
    simp at h'
  | none =>
    have h' : (ok (core.result.Result.Ok (c1.size, c1.end)) : Result _) = ok (.Ok (sz, a)) := h
    simp only [ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h'
    have h := h'
    obtain ⟨rfl, rfl⟩ := h
    unfold dns_message.Cursor.new at hc0
    rw [ok.injEq] at hc0
    subst hc0
    obtain ⟨-, -, h3⟩ := nsl_inv bytes ch s.val E.val hE _ none _ hl
    have := h3 rfl rfl ⟨rfl, rfl, rfl, rfl, LitRun.nil _, by simp, le_refl _⟩
    rcases this with ⟨k, h1, hk, h2, h4, h5, h6, h7⟩ | h
    · exact Or.inl ⟨k, h1, hk, h2, h4, h5, h6, h7⟩
    · exact Or.inr h

/-! ## `Pieces::name` -/

theorem residual_err {α : Type} (err : dns_message.Error) (r1 : core.result.Result α dns_message.Error)
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α
      (core.convert.FromSame dns_message.Error) (core.result.Result.Err err) = ok r1) :
    ∃ e, r1 = .Err e := by
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
  obtain ⟨v, -, h⟩ := DnsNameRun.bind_ok_inv h
  rw [ok.injEq] at h
  exact ⟨v, h.symm⟩

theorem jump_none (c : dns_message.Cursor) (bytes : Slice U8) (ch : dns_message.Chains)
    (hp : dns_message.pointer bytes c.at = ok none) :
    dns_message.Cursor.jump c bytes ch = ok (.Ok (), c) := by
  unfold dns_message.Cursor.jump
  simp [hp]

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
  DnsEncName.pointer_none bytes p _ (DnsEncName.get_some bytes p hlt) h64

/-- A piece `Pieces::name`'s loop gives starts where the loop was told and
ends inside the octets, at or after the end it was given. -/
theorem name_loop_end (bytes : Slice U8) (ch : dns_message.Chains) (i : Usize) :
    ∀ (c : dns_message.Cursor) (end0 : Usize),
      Ok (dns_message.Pieces.name_loop c bytes ch i end0) (fun r =>
        r.1 ≠ .Ok none ∧
        (end0.val ≤ c.at.val → end0.val ≤ bytes.val.length → ∀ x, r.1 = .Ok (some x) →
          ∃ e' : Usize, x = .Bytes ⟨i, e'⟩ ∧ end0.val ≤ e'.val ∧ e'.val ≤ bytes.val.length)) := by
  apply dns_message.Pieces.name_loop.fixpoint_induct bytes ch i
    (motive := fun f => ∀ c end0, Ok (f c end0) (fun r =>
        r.1 ≠ .Ok none ∧
        (end0.val ≤ c.at.val → end0.val ≤ bytes.val.length → ∀ x, r.1 = .Ok (some x) →
          ∃ e' : Usize, x = .Bytes ⟨i, e'⟩ ∧ end0.val ≤ e'.val ∧ e'.val ≤ bytes.val.length)))
  · exact Ok.admissible2 _
  · intro f ih c end0 r h
    dsimp only at h
    split at h
    · rw [ok.injEq] at h; subst h
      refine ⟨by simp, fun hle hlen x hx => ?_⟩
      simp only [core.result.Result.Ok.injEq, Option.some.injEq] at hx
      exact ⟨end0, hx.symm, le_refl _, hlen⟩
    · rename_i hd
      have hd' : c.done = false := by simpa using hd
      obtain ⟨o, ho, h⟩ := DnsNameRun.bind_ok_inv h
      split at h
      · rename_i hnone
        have hon : o = none := by simpa [core.option.Option.is_none] using hnone
        subst hon
        obtain ⟨⟨rr, c1⟩, hn, h⟩ := DnsNameRun.bind_ok_inv h
        rw [next_noptr c bytes ch hd' ho] at hn
        obtain ⟨cf, hcf, h⟩ := DnsNameRun.bind_ok_inv h
        cases rr with
        | Err err =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
          subst hcf
          obtain ⟨r1, hr1, h⟩ := DnsNameRun.bind_ok_inv h
          rw [ok.injEq] at h; subst h
          obtain ⟨e, rfl⟩ := residual_err _ _ hr1
          exact ⟨by simp, fun _ _ x hx => by simp at hx⟩
        | Ok val =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
          subst hcf
          cases val with
          | none =>
            have h' : (ok (core.result.Result.Err dns_message.Error.Name, c1) : Result _) = ok r := h
            rw [ok.injEq] at h'; subst h'
            exact ⟨by simp, fun _ _ x hx => by simp at hx⟩
          | some span =>
            obtain ⟨hlt2, -, -, hss, hse, -, hsl, -, hat1, -⟩ := literal_inv c bytes span c1 hn
            obtain ⟨hne, hpost⟩ := ih c1 span.end r h
            refine ⟨hne, fun hle hlen x hx => ?_⟩
            obtain ⟨e', h1, h2, h3⟩ := hpost (by rw [hat1]) (by omega) x hx
            exact ⟨e', h1, by omega, h3⟩
      · rw [ok.injEq] at h; subst h
        refine ⟨by simp, fun hle hlen x hx => ?_⟩
        simp only [core.result.Result.Ok.injEq, Option.some.injEq] at hx
        exact ⟨end0, hx.symm, le_refl _, hlen⟩

/-- **Every piece `Pieces::name` gives starts with a label's length octet**,
below 64; it is not empty and lies in the octets; and it starts at the
cursor when the octet there is no pointer's. -/
theorem name_piece_start (P : dns_message.Pieces) (bytes : Slice U8) (ch : dns_message.Chains)
    (th : dns_message.Part) (x : dns_message.Piece) (P' : dns_message.Pieces)
    (h : dns_message.Pieces.name P bytes ch th = ok (.Ok (some x), P')) :
    ∃ a b : Usize, x = .Bytes ⟨a, b⟩ ∧ a.val < b.val ∧ b.val ≤ bytes.val.length ∧
      ∃ hla : a.val < bytes.val.length, (bytes.val[a.val]'hla).val < 64 ∧
        ((∀ hlt : P.cursor.at.val < bytes.val.length, (bytes.val[P.cursor.at.val]'hlt).val < 192) →
          a = P.cursor.at) := by
  unfold dns_message.Pieces.name at h
  obtain ⟨⟨rr, c⟩, hn, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨cf, hcf, h⟩ := DnsNameRun.bind_ok_inv h
  cases rr with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    obtain ⟨r1, hr1, h⟩ := DnsNameRun.bind_ok_inv h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨e, rfl⟩ := residual_err _ _ hr1
    simp at h
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    cases val with
    | none =>
      have h' : (ok (core.result.Result.Ok none, { P with part := th, cursor := c }) : Result _) =
        ok (.Ok (some x), P') := h
      simp at h'
    | some first =>
      obtain ⟨⟨r1, c1⟩, hl, h⟩ := DnsNameRun.bind_ok_inv h
      simp only [Aeneas.Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have hd : P.cursor.done = false := by
        by_contra hc
        simp only [Bool.not_eq_false] at hc
        rw [DnsEncName.next_done _ bytes ch hc] at hn
        simp at hn
      have hlit : ∃ c0, dns_message.Cursor.literal c0 bytes = ok (.Ok (some first), c) ∧
          ((∀ hlt : P.cursor.at.val < bytes.val.length, (bytes.val[P.cursor.at.val]'hlt).val < 192) →
            c0 = P.cursor) := by
        rcases next_cases _ bytes ch _ c hd hn with hl | ⟨hlt, h192, ⟨c0, -, hl⟩ | ⟨err, he⟩⟩
        · exact ⟨_, hl, fun _ => rfl⟩
        · exact ⟨c0, hl, fun hh => absurd (hh hlt) (Nat.not_lt.mpr h192)⟩
        · cases he
      obtain ⟨c0, hl0, hc0⟩ := hlit
      obtain ⟨hlt2, -, h64, hss, hse, -, hsl, -, hat1, -⟩ := literal_inv c0 bytes first c hl0
      obtain ⟨e', h1, h2, h3⟩ := (name_loop_end bytes ch first.start c first.end _ hl).2
        (by rw [hat1]) hsl x rfl
      have hssv : first.start.val = c0.at.val := by rw [hss]
      refine ⟨first.start, e', h1, by omega, h3, by rw [hss]; exact hlt2, by simp only [hss]; exact h64, ?_⟩
      intro hh
      rw [hss, hc0 hh]

theorem literal_big_err (c : dns_message.Cursor) (bytes : Slice U8)
    (hlt : c.at.val < bytes.val.length) (h64 : 64 ≤ (bytes.val[c.at.val]'hlt).val)
    (o : Option fictionet_codec.parse.Span) (c1 : dns_message.Cursor)
    (h : dns_message.Cursor.literal c bytes = ok (.Ok o, c1)) : False := by
  cases o with
  | none => exact literal_not_none c bytes c1 h
  | some sp =>
    obtain ⟨hlt2, -, h64', -⟩ := literal_inv c bytes sp c1 h
    omega

/-- The loop of `Pieces::name` over in-line labels up to a pointer: one span
up to the pointer, the cursor stopped there. -/
theorem name_loop_run (bytes : Slice U8) (ch : dns_message.Chains) (E k : Nat)
    (hk : k < bytes.val.length) (h192 : 192 ≤ (bytes.val[k]'hk).val) :
    ∀ {m : Nat}, LitRun bytes E m k → ∀ (c : dns_message.Cursor) (i : Usize), c.at.val = m →
      c.done = false → ∀ r c', dns_message.Pieces.name_loop c bytes ch i c.at = ok (r, c') →
        ∀ x, r = .Ok (some x) → x = .Bytes ⟨i, c'.at⟩ ∧ c'.at.val = k ∧ c'.done = false := by
  intro m hrun
  induction hrun with
  | nil m =>
    intro c i hat hd r c' h x hx
    rw [dns_message.Pieces.name_loop] at h
    simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨o, ho, h⟩ := DnsNameRun.bind_ok_inv h
    split at h
    · rename_i hnone
      have hon : o = none := by simpa [core.option.Option.is_none] using hnone
      subst hon
      obtain ⟨⟨rr, c1⟩, hn, h⟩ := DnsNameRun.bind_ok_inv h
      rw [next_noptr c bytes ch hd ho] at hn
      cases rr with
      | Ok o' =>
        exact (literal_big_err c bytes (by omega) (by simp only [hat]; omega) o' c1 hn).elim
      | Err err =>
        obtain ⟨cf, hcf, h⟩ := DnsNameRun.bind_ok_inv h
        simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
        subst hcf
        obtain ⟨r1, hr1, h⟩ := DnsNameRun.bind_ok_inv h
        rw [ok.injEq, Prod.mk.injEq] at h
        obtain ⟨e, rfl⟩ := residual_err _ _ hr1
        rw [← h.1] at hx; simp at hx
    · rw [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [core.result.Result.Ok.injEq, Option.some.injEq] at hx
      exact ⟨hx.symm, hat, hd⟩
  | cons m k' hp h0 h64 hfit hrun ih =>
    intro c i hat hd r c' h x hx
    have hp' : c.at.val < bytes.val.length := by omega
    have htag : (bytes.val[c.at.val]'hp') = bytes.val[m]'hp := by simp only [hat]
    have hptr := pointer_of_lt bytes c.at hp' (by rw [htag]; exact h64)
    rw [dns_message.Pieces.name_loop] at h
    simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨o, ho, h⟩ := DnsNameRun.bind_ok_inv h
    rw [hptr, ok.injEq] at ho
    subst ho
    simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at h
    obtain ⟨⟨rr, c1⟩, hn, h⟩ := DnsNameRun.bind_ok_inv h
    rw [next_noptr c bytes ch hd hptr] at hn
    obtain ⟨cf, hcf, h⟩ := DnsNameRun.bind_ok_inv h
    cases rr with
    | Err err =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
      subst hcf
      obtain ⟨r1, hr1, h⟩ := DnsNameRun.bind_ok_inv h
      rw [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨e, rfl⟩ := residual_err _ _ hr1
      rw [← h.1] at hx; simp at hx
    | Ok val =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
      subst hcf
      cases val with
      | none => exact (literal_not_none c bytes c1 hn).elim
      | some span =>
        obtain ⟨hlt2, -, -, hss, hse, -, -, -, hat1, -, -, -, hne0, -⟩ := literal_inv c bytes span c1 hn
        have htv : (bytes.val[c.at.val]'hlt2).val ≠ 0 := by
          have : (bytes.val[c.at.val]'hlt2) = bytes.val[m]'hp := by simp only [hat]
          rw [this]; omega
        obtain ⟨hd1, -, -⟩ := hne0 htv
        have hspan : span.end = c1.at := hat1.symm
        have h' : dns_message.Pieces.name_loop c1 bytes ch i c1.at = ok (r, c') := by
          rw [← hspan]; exact h
        have hc1 : c1.at.val = m + 1 + (bytes.val[m]'hp).val := by
          rw [hat1, hse]
          have : (bytes.val[c.at.val]'hlt2) = bytes.val[m]'hp := by simp only [hat]
          rw [this, hat]; omega
        exact ih hk h192 c1 i hc1 (by rw [hd1, hd]) r c' h' x hx

/-- **From a field whose in-line labels stop at a pointer** after at least
one label, `Pieces::name` gives those labels as one piece, and its cursor
stops at the pointer. -/
theorem name_piece_run (P : dns_message.Pieces) (bytes : Slice U8) (ch : dns_message.Chains)
    (th : dns_message.Part) (E q k : Nat) (hrun : LitRun bytes E q k) (hqk : q < k)
    (hk : k < bytes.val.length) (h192 : 192 ≤ (bytes.val[k]'hk).val)
    (hat : P.cursor.at.val = q) (hd : P.cursor.done = false)
    (x : dns_message.Piece) (P' : dns_message.Pieces)
    (h : dns_message.Pieces.name P bytes ch th = ok (.Ok (some x), P')) :
    x = .Bytes ⟨P.cursor.at, P'.cursor.at⟩ ∧ P'.cursor.at.val = k ∧ P'.cursor.done = false := by
  cases hrun with
  | nil => omega
  | cons _ _ hp h0 h64 hfit hrun' =>
  have hp' : P.cursor.at.val < bytes.val.length := by omega
  have htag : (bytes.val[P.cursor.at.val]'hp') = bytes.val[q]'hp := by simp only [hat]
  have hptr := pointer_of_lt bytes P.cursor.at hp' (by rw [htag]; exact h64)
  unfold dns_message.Pieces.name at h
  obtain ⟨⟨rr, c⟩, hn, h⟩ := DnsNameRun.bind_ok_inv h
  rw [next_noptr _ bytes ch hd hptr] at hn
  obtain ⟨cf, hcf, h⟩ := DnsNameRun.bind_ok_inv h
  cases rr with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    obtain ⟨r1, hr1, h⟩ := DnsNameRun.bind_ok_inv h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨e, rfl⟩ := residual_err _ _ hr1
    simp at h
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    cases val with
    | none => exact (literal_not_none _ bytes c hn).elim
    | some first =>
      obtain ⟨hlt2, -, -, hss, hse, -, -, -, hat1, -, -, -, hne0, -⟩ := literal_inv _ bytes first c hn
      have htv : (bytes.val[P.cursor.at.val]'hlt2).val ≠ 0 := by
        have : (bytes.val[P.cursor.at.val]'hlt2) = bytes.val[q]'hp := by simp only [hat]
        rw [this]; omega
      obtain ⟨hd1, -, -⟩ := hne0 htv
      obtain ⟨⟨r1, c1⟩, hl, h⟩ := DnsNameRun.bind_ok_inv h
      simp only [Aeneas.Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hc : c.at.val = q + 1 + (bytes.val[q]'hp).val := by
        rw [hat1, hse]
        have : (bytes.val[P.cursor.at.val]'hlt2) = bytes.val[q]'hp := by simp only [hat]
        rw [this, hat]; omega
      rw [show first.end = c.at from hat1.symm] at hl
      obtain ⟨h1, h2, h3⟩ := name_loop_run bytes ch E k hk h192 hrun' c first.start hc
        (by rw [hd1, hd]) _ _ hl x rfl
      exact ⟨by rw [h1, hss], h2, h3⟩

end DnsEncBack
