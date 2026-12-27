import DnsEncName
import DnsEncEmitDefs

/-! # `Pieces::name`: the labels written out, forward and backward

Sole spec module for `Pieces::name` and `Pieces::name_loop`:
- `DnsEncName.pieces_name_flat`: on a field written in full, gives the whole
  field as one span, and the next call moves to `then`.
- `DnsEncEmit.name_hdr`: `Pieces::name` keeps the header.
- `DnsEncBack.name_shape`, `name_piece_start`, `name_piece_run`: backward
  properties of `Pieces::name` and `Pieces::name_loop`. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncName

local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)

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

namespace DnsEncEmit

theorem name_hdr (P : dns_message.Pieces) (bytes : Slice U8) (ch : dns_message.Chains)
    (t : dns_message.Part) (r : core.result.Result (Option dns_message.Piece) dns_message.Error)
    (P1 : dns_message.Pieces) (h : dns_message.Pieces.name P bytes ch t = ok (r, P1)) :
    P1.header = P.header := by
  unfold dns_message.Pieces.name at h
  obtain ⟨⟨a, c⟩, -, h⟩ := bind_inv _ _ _ h
  obtain ⟨cf, -, h⟩ := bind_inv _ _ _ h
  cases cf with
  | Continue val =>
    cases val with
    | none =>
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      rfl
    | some first =>
      obtain ⟨⟨r1, c1⟩, -, h⟩ := bind_inv _ _ _ h
      change ok _ = ok _ at h
      simp only [Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      rfl
  | Break residual =>
    obtain ⟨r1, -, h⟩ := bind_inv _ _ _ h
    simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    rfl

end DnsEncEmit

namespace DnsEncBack

open DnsEncWalk DnsEncEmit DnsEncName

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
      obtain ⟨o, ho, h⟩ := bind_inv _ _ _ h
      split at h
      · rename_i hnone
        have hon : o = none := by simpa [core.option.Option.is_none] using hnone
        subst hon
        obtain ⟨⟨rr, c1⟩, hn, h⟩ := bind_inv _ _ _ h
        rw [next_noptr c bytes ch hd' ho] at hn
        obtain ⟨cf, hcf, h⟩ := bind_inv _ _ _ h
        cases rr with
        | Err err =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
          subst hcf
          obtain ⟨r1, hr1, h⟩ := bind_inv _ _ _ h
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

theorem next_none_done (c : dns_message.Cursor) (bytes : Slice U8) (ch : dns_message.Chains)
    (c1 : dns_message.Cursor) (h : dns_message.Cursor.next c bytes ch = ok (.Ok none, c1)) :
    c.done = true := by
  by_contra hd
  have hd' : c.done = false := by simpa using hd
  rcases next_cases c bytes ch _ c1 hd' h with hl | ⟨-, -, ⟨c0, -, hl⟩ | ⟨err, he⟩⟩
  · exact literal_not_none c bytes c1 hl
  · exact literal_not_none c0 bytes c1 hl
  · cases he

/-- What `Pieces::name` leaves: the same pieces, the cursor moved, and the
part changed only when the cursor was past the root. -/
theorem name_shape (P : dns_message.Pieces) (bytes : Slice U8) (ch : dns_message.Chains)
    (th : dns_message.Part) (r : core.result.Result (Option dns_message.Piece) dns_message.Error)
    (P' : dns_message.Pieces) (h : dns_message.Pieces.name P bytes ch th = ok (r, P')) :
    (r ≠ .Ok none → P' = { P with cursor := P'.cursor }) ∧
    (r = .Ok none → P.cursor.done = true) := by
  unfold dns_message.Pieces.name at h
  obtain ⟨⟨rr, c⟩, hn, h⟩ := bind_inv _ _ _ h
  obtain ⟨cf, hcf, h⟩ := bind_inv _ _ _ h
  cases rr with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    obtain ⟨r1, hr1, h⟩ := bind_inv _ _ _ h
    obtain ⟨e, rfl⟩ := residual_err _ _ hr1
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ => rfl, fun h => by cases h⟩
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    cases val with
    | none =>
      have h' : (ok (core.result.Result.Ok none, { P with part := th, cursor := c }) : Result _) =
        ok (r, P') := h
      simp only [ok.injEq, Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨fun hh => absurd rfl hh, fun _ => next_none_done _ bytes ch c hn⟩
    | some first =>
      obtain ⟨⟨r1, c1⟩, hl, h⟩ := bind_inv _ _ _ h
      simp only [Aeneas.Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨fun _ => rfl, fun hr => ?_⟩
      subst hr
      exact absurd rfl (name_loop_end bytes ch first.start c first.end _ hl).1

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
  obtain ⟨⟨rr, c⟩, hn, h⟩ := bind_inv _ _ _ h
  obtain ⟨cf, hcf, h⟩ := bind_inv _ _ _ h
  cases rr with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    obtain ⟨r1, hr1, h⟩ := bind_inv _ _ _ h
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
      obtain ⟨⟨r1, c1⟩, hl, h⟩ := bind_inv _ _ _ h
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
    obtain ⟨o, ho, h⟩ := bind_inv _ _ _ h
    split at h
    · rename_i hnone
      have hon : o = none := by simpa [core.option.Option.is_none] using hnone
      subst hon
      obtain ⟨⟨rr, c1⟩, hn, h⟩ := bind_inv _ _ _ h
      rw [next_noptr c bytes ch hd ho] at hn
      cases rr with
      | Ok o' =>
        exact (literal_big_err c bytes (by omega) (by simp only [hat]; omega) o' c1 hn).elim
      | Err err =>
        obtain ⟨cf, hcf, h⟩ := bind_inv _ _ _ h
        simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
        subst hcf
        obtain ⟨r1, hr1, h⟩ := bind_inv _ _ _ h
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
    obtain ⟨o, ho, h⟩ := bind_inv _ _ _ h
    rw [hptr, ok.injEq] at ho
    subst ho
    simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at h
    obtain ⟨⟨rr, c1⟩, hn, h⟩ := bind_inv _ _ _ h
    rw [next_noptr c bytes ch hd hptr] at hn
    obtain ⟨cf, hcf, h⟩ := bind_inv _ _ _ h
    cases rr with
    | Err err =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
      subst hcf
      obtain ⟨r1, hr1, h⟩ := bind_inv _ _ _ h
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
  obtain ⟨⟨rr, c⟩, hn, h⟩ := bind_inv _ _ _ h
  rw [next_noptr _ bytes ch hd hptr] at hn
  obtain ⟨cf, hcf, h⟩ := bind_inv _ _ _ h
  cases rr with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    obtain ⟨r1, hr1, h⟩ := bind_inv _ _ _ h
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
      obtain ⟨⟨r1, c1⟩, hl, h⟩ := bind_inv _ _ _ h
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
