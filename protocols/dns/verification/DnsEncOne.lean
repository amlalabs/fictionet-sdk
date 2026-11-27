import DnsEncBackCursor
import DnsEncEmitEntries

/-! # A one-record message the encoder accepts and writes back over its RDATA

`one_record_rdata`: take a message with one answer and nothing else, whose
owner is a name field written in full. When `Message::emitter` accepts it,
`WriteMessage::emit` reports it complete after the header, the owner, the
fixed fields and RDLENGTH octets, and the RDATA it wrote equals the record's
RDATA octets, then the RDATA is what the RFC spec reads (`Dns.decodeRData`,
sender profile, no table), written in full (`Dns.flatRData`), and fewer than
2^16 octets. Every name field in the RDATA is in line: a pointer in one
would have been written out as the labels it points at, starting with a
label's length octet where the RDATA holds the pointer's. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsEncBack

open DnsEncWalk DnsEncEmit

/-! ## `Message::emitter` -/

theorem err_path (e : dns_message.Error) (X : dns_message.Scratch) (wm : dns_message.WriteMessage)
    (sc' : dns_message.Scratch)
    (h : (do
      let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        dns_message.WriteMessage (core.convert.FromSame dns_message.Error) (core.result.Result.Err e)
      ok (r1, X)) = ok (core.result.Result.Ok wm, sc')) : False := by
  obtain ⟨r1, hr1, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨e', rfl⟩ := residual_err _ _ hr1
  simp at h

/-- One check of the emitter: its value, or an error path. -/
macro "chk1 " h:ident : tactic => `(tactic| (
  obtain ⟨r, -, $h:ident⟩ := DnsNameRun.bind_ok_inv $h:ident
  obtain ⟨cf, hcf, $h:ident⟩ := DnsNameRun.bind_ok_inv $h:ident
  cases r
  case Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    exact (err_path _ _ _ _ $h:ident).elim
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
  subst hcf))

macro "chk2 " h:ident : tactic => `(tactic| (
  obtain ⟨⟨r, _⟩, -, $h:ident⟩ := DnsNameRun.bind_ok_inv $h:ident
  obtain ⟨cf, hcf, $h:ident⟩ := DnsNameRun.bind_ok_inv $h:ident
  cases r
  case Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    exact (err_path _ _ _ _ $h:ident).elim
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
  subst hcf))

macro "chk3 " h:ident : tactic => `(tactic| (
  obtain ⟨⟨r, _, _⟩, -, $h:ident⟩ := DnsNameRun.bind_ok_inv $h:ident
  obtain ⟨cf, hcf, $h:ident⟩ := DnsNameRun.bind_ok_inv $h:ident
  cases r
  case Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    exact (err_path _ _ _ _ $h:ident).elim
  simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
  subst hcf))

/-- What `Message::emitter` accepting a message returns: a writer over the
same fields, at the start of a fresh `Pieces` over the header. -/
theorem emitter_inv (msg : dns_message.Message) (bytes : Slice U8) (sc : dns_message.Scratch)
    (wm : dns_message.WriteMessage) (sc' : dns_message.Scratch)
    (h : dns_message.Message.emitter msg bytes sc = ok (.Ok wm, sc')) :
    ∃ hd P0, dns_message.Pieces.new hd = ok P0 ∧
      wm = { questions := msg.questions, answers := msg.answers, authorities := msg.authorities,
             additionals := msg.additionals, bytes, chains := sc'.chains, pieces := P0,
             current := none, «at» := 0#usize } := by
  unfold dns_message.Message.emitter at h
  obtain ⟨i, -, h⟩ := DnsNameRun.bind_ok_inv h
  split at h
  · simp at h
  chk1 h
  chk1 h
  chk1 h
  chk1 h
  obtain ⟨hd, -, h⟩ := DnsNameRun.bind_ok_inv h
  chk1 h
  obtain ⟨_, -, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨_, -, h⟩ := DnsNameRun.bind_ok_inv h
  chk2 h
  chk3 h
  chk3 h
  chk3 h
  chk1 h
  obtain ⟨P0, hP0, h⟩ := DnsNameRun.bind_ok_inv h
  simp only [ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨hd, P0, hP0, rfl⟩

/-! ## `Pieces::next` and `WriteMessage::emit` one piece at a time -/

section Writer

variable (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record) (bytes : Slice U8)
  (ch : dns_message.Chains)

theorem next_skip (P P1 : dns_message.Pieces) (hh : P.header = none) (hs : P.section.val < 4)
    (h : dns_message.Pieces.advance P qs an ns ar bytes ch = ok (.Ok none, P1)) :
    dns_message.Pieces.next P qs an ns ar bytes ch = dns_message.Pieces.next P1 qs an ns ar bytes ch := by
  have hh1 : P1.header = none := (advance_hdr P qs an ns ar bytes ch _ P1 h).trans hh
  have hP : ∀ Q : dns_message.Pieces, Q.header = none → ({ Q with header := none } : dns_message.Pieces) = Q := by
    intro Q hq; cases Q; simp_all
  unfold dns_message.Pieces.next
  rw [hh, hh1, Library.option_take]
  simp only [Aeneas.Std.uncurry_apply_pair]
  rw [hP P hh, hP P1 hh1, nl_skip P P1 qs an ns ar bytes ch hs h]

theorem next_give (P P1 : dns_message.Pieces) (x : dns_message.Piece) (hh : P.header = none)
    (hs : P.section.val < 4)
    (h : dns_message.Pieces.advance P qs an ns ar bytes ch = ok (.Ok (some x), P1)) :
    dns_message.Pieces.next P qs an ns ar bytes ch = ok (.Ok (some x), P1) :=
  next_of_loop qs an ns ar bytes ch P P1 (some x) hh (nl_give P P1 qs an ns ar bytes ch x hs h)

theorem next_err (P P1 : dns_message.Pieces) (e : dns_message.Error) (hh : P.header = none)
    (hs : P.section.val < 4)
    (h : dns_message.Pieces.advance P qs an ns ar bytes ch = ok (.Err e, P1)) :
    dns_message.Pieces.next P qs an ns ar bytes ch = ok (.Err e, P1) := by
  have hl : dns_message.Pieces.next_loop P qs an ns ar bytes ch none none = ok (P1, none, some e) := by
    rw [dns_message.Pieces.next_loop]
    have hlt : P.section < 4#usize := by
      rw [UScalar.lt_equiv]; simp only [show (4#usize).val = 4 from rfl]; omega
    simp [hlt, h, core.option.Option.is_none]
    rw [dns_message.Pieces.next_loop]
    simp [core.option.Option.is_none]
  have hP : ({ P with header := none } : dns_message.Pieces) = P := by cases P; simp_all
  unfold dns_message.Pieces.next
  rw [hh, Library.option_take]
  simp only [Aeneas.Std.uncurry_apply_pair]
  rw [hP, hl]
  simp

/-- The writer's loop where the next piece ends the run (an error, or none
left): it reports what it had written. -/
theorem emit_stop (P P1 : dns_message.Pieces) (i written : Usize) (out : Slice U8)
    (r : core.result.Result (Option dns_message.Piece) dns_message.Error)
    (hr : r = .Ok none ∨ ∃ e, r = .Err e)
    (hn : dns_message.Pieces.next P qs an ns ar bytes ch = ok (r, P1)) (R : _)
    (h : dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none qs an ns ar bytes ch
      P i out written = ok R) : R.1 = written ∧ R.2.2.2.2.2 = out := by
  rw [dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop, Library.option_take] at h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨rr, p1⟩, hnx, h⟩ := DnsNameRun.bind_ok_inv h
  rw [hn, ok.injEq, Prod.mk.injEq] at hnx
  obtain ⟨rfl, rfl⟩ := hnx
  rcases hr with rfl | ⟨e, rfl⟩
  · have h' : (ok (written, true, P1, (none : Option dns_message.Piece), 0#usize, out) : Result _) =
      ok R := h
    rw [ok.injEq] at h'; subst h'; exact ⟨rfl, rfl⟩
  · have h' : (ok (written, true, P1, (none : Option dns_message.Piece), 0#usize, out) : Result _) =
      ok R := h
    rw [ok.injEq] at h'; subst h'; exact ⟨rfl, rfl⟩

/-- **One piece of the writer's loop**, when the loop goes on past it: the
piece was copied whole at `written`, and the loop goes on from there. -/
theorem emit_step_full (P P1 : dns_message.Pieces) (x : dns_message.Piece) (i written : Usize)
    (out : Slice U8) (hn : dns_message.Pieces.next P qs an ns ar bytes ch = ok (.Ok (some x), P1))
    (R : _) (h : dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none qs an ns ar
      bytes ch P i out written = ok R)
    (hd : R.2.1 = true) (hlt : written.val < R.1.val) (hw : written.val ≤ out.length) :
    ∃ (tk : Usize) (out1 : Slice U8),
      PieceOk bytes x ∧ tk.val = (pieceOcts bytes x).length ∧ written.val + tk.val ≤ out.length ∧
      spec out1 = (spec out).take written.val ++ pieceOcts bytes x ++
        (spec out).drop (written.val + tk.val) ∧ out1.length = out.length ∧
      (core.num.Usize.saturating_add written tk).val = written.val + tk.val ∧
      dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none qs an ns ar bytes ch P1
        (core.num.Usize.saturating_add 0#usize tk) out1
        (core.num.Usize.saturating_add written tk) = ok R := by
  rw [dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop, Library.option_take] at h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨rr, p1⟩, hnx, h⟩ := DnsNameRun.bind_ok_inv h
  rw [hn, ok.injEq, Prod.mk.injEq] at hnx
  obtain ⟨rfl, rfl⟩ := hnx
  obtain ⟨⟨o3, out1⟩, hc, h⟩ := DnsNameRun.bind_ok_inv h
  have hcg := copy_gen _ bytes _ out written o3 out1 hc
  cases o3 with
  | none =>
    have h' : (ok (written, true, P1, (none : Option dns_message.Piece), 0#usize, out1) : Result _) =
      ok R := h
    rw [ok.injEq] at h'; subst h'; simp at hlt
  | some p2 =>
    obtain ⟨tk, cp⟩ := p2
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨i1, hi1, h⟩ := DnsNameRun.bind_ok_inv h
    obtain ⟨w1, hw1, h⟩ := DnsNameRun.bind_ok_inv h
    simp only [lift, ok.injEq] at hi1 hw1
    subst hi1 hw1
    cases cp with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h
      subst h; simp at hd
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨hok, htk, hroom, hsp⟩ := copy_full x bytes out written tk out1 hw hc
      refine ⟨tk, out1, hok, htk, hroom, hsp, hcg.1, ?_, h⟩
      have h1 : written.val + tk.val ≤ out.val.length := hroom
      have h2 : out.val.length ≤ Usize.max := by scalar_tac
      rw [sat_val]; omega

end Writer

/-! ## Name fields in the writer -/

theorem litRun_ge {bytes : Slice U8} {E p q : Nat} (h : LitRun bytes E p q) : p ≤ q := by
  induction h with
  | nil => exact le_refl _
  | cons p q hp h0 h64 hfit h ih => omega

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
  obtain ⟨⟨rr, c⟩, hn, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨cf, hcf, h⟩ := DnsNameRun.bind_ok_inv h
  cases rr with
  | Err err =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    obtain ⟨r1, hr1, h⟩ := DnsNameRun.bind_ok_inv h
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
      obtain ⟨⟨r1, c1⟩, hl, h⟩ := DnsNameRun.bind_ok_inv h
      simp only [Aeneas.Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨fun _ => rfl, fun hr => ?_⟩
      subst hr
      exact absurd rfl (name_loop_end bytes ch first.start c first.end _ hl).1

section Writer2

variable (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record) (bytes : Slice U8)
  (ch : dns_message.Chains)

theorem advance_names (P : dns_message.Pieces) (hp : P.part = .Names)
    (r : core.result.Result (Option dns_message.Piece) dns_message.Error) (P1 : dns_message.Pieces)
    (h : dns_message.Pieces.name P bytes ch .Names = ok (r, P1)) :
    (∀ x, r = .Ok (some x) →
      dns_message.Pieces.advance P qs an ns ar bytes ch = ok (.Ok (some x), P1)) ∧
    (∀ e, r = .Err e → ∃ e', dns_message.Pieces.advance P qs an ns ar bytes ch = ok (.Err e', P1)) := by
  refine ⟨fun x hx => ?_, fun e he => ?_⟩
  · subst hx
    unfold dns_message.Pieces.advance
    simp only [hp]
    rw [h]
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.is_none]
  · subst he
    unfold dns_message.Pieces.advance
    simp only [hp]
    rw [h]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem name_ok_of_next (P : dns_message.Pieces) (hp : P.part = .Names) (hh : P.header = none)
    (hs : P.section.val < 4) (v : _)
    (h : dns_message.Pieces.next P qs an ns ar bytes ch = ok v) :
    ∃ r P1, dns_message.Pieces.name P bytes ch .Names = ok (r, P1) := by
  have hP : ({ P with header := none } : dns_message.Pieces) = P := by cases P; simp_all
  unfold dns_message.Pieces.next at h
  rw [hh, Library.option_take] at h
  simp only [Aeneas.Std.uncurry_apply_pair, hP] at h
  obtain ⟨t, ht, -⟩ := DnsNameRun.bind_ok_inv h
  rw [dns_message.Pieces.next_loop] at ht
  have hlt : P.section < 4#usize := by
    rw [UScalar.lt_equiv]; simp only [show (4#usize).val = 4 from rfl]; omega
  simp only [core.option.Option.is_none, Option.isNone_none, hlt, ↓reduceIte] at ht
  obtain ⟨a, ha, -⟩ := DnsNameRun.bind_ok_inv ht
  unfold dns_message.Pieces.advance at ha
  simp only [hp] at ha
  obtain ⟨⟨r, P1⟩, hn, -⟩ := DnsNameRun.bind_ok_inv ha
  exact ⟨r, P1, hn⟩

/-- The writer's loop at the start of the piece after a name's: where the
name's piece came from. -/
theorem emit_names_next (P : dns_message.Pieces) (hp : P.part = .Names) (hh : P.header = none)
    (hs : P.section.val < 4) (i w : Usize) (out : Slice U8) (R : _)
    (h : dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none qs an ns ar bytes ch
      P i out w = ok R) :
    ∃ r P1, dns_message.Pieces.name P bytes ch .Names = ok (r, P1) ∧
      (r = .Ok none → P.cursor.done = true) ∧
      ((∃ e, r = .Err e) → R.1 = w) ∧
      (∀ x, r = .Ok (some x) →
        dns_message.Pieces.next P qs an ns ar bytes ch = ok (.Ok (some x), P1)) := by
  rw [dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop, Library.option_take] at h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨⟨rr, p1⟩, hnx, h'⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨r, P1, hn⟩ := name_ok_of_next qs an ns ar bytes ch P hp hh hs _ hnx
  obtain ⟨hsome, herr⟩ := advance_names qs an ns ar bytes ch P hp r P1 hn
  refine ⟨r, P1, hn, (name_shape P bytes ch .Names r P1 hn).2, fun ⟨e, he⟩ => ?_,
    fun x hx => next_give qs an ns ar bytes ch P P1 x hh hs (hsome x hx)⟩
  obtain ⟨e', hadv⟩ := herr e he
  have := next_err qs an ns ar bytes ch P P1 e' hh hs hadv
  have hR := emit_stop qs an ns ar bytes ch P P1 i w out _ (Or.inr ⟨e', rfl⟩) this R (by
    rw [dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop, Library.option_take]
    simp only [Aeneas.Std.uncurry_apply_pair]
    exact h)
  exact hR.1

theorem spec_getD (out : Slice U8) (j : Nat) (h : j < out.val.length) :
    (spec out).getD j 0 = UInt8.ofBitVec (out.val[j]'h).bv := by
  simp [spec, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]

theorem getD_take_append (L A B : List UInt8) (w n : Nat) (hA : A.length = w) (hB : 0 < B.length)
    (hwn : w < n) (h : L.take n = A ++ B ++ (L.drop (w + B.length)).take (n - (w + B.length))) :
    L.getD w 0 = B.getD 0 0 := by
  have h1 : (L.take n).getD w 0 = L.getD w 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hwn, ↓reduceIte]
  rw [← h1, h]
  simp only [List.append_assoc, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), hA, Nat.sub_self,
    List.getElem?_append_left (by omega)]

end Writer2

theorem getD_of_take {l1 l2 : List UInt8} {n j : Nat} (hT : l1.take n = l2.take n) (hj : j < n) :
    l1.getD j 0 = l2.getD j 0 := by
  have : (l1.take n).getD j 0 = (l2.take n).getD j 0 := by rw [hT]
  simpa [List.getD_eq_getElem?_getD, List.getElem?_take, hj] using this

theorem getD_mid (A B C : List UInt8) (j : Nat) (hA : A.length = j) (hB : 0 < B.length) :
    (A ++ B ++ C).getD j 0 = B.getD 0 0 := by
  simp only [List.append_assoc, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), hA, Nat.sub_self, List.getElem?_append_left hB]

theorem slice_getD0 (M : Dns.Bytes) (a n : Nat) (hn : 0 < n) :
    (Dns.slice M a n).getD 0 0 = M.getD a 0 := by
  simp only [Dns.slice, List.getD_eq_getElem?_getD, List.getElem?_take, hn, ↓reduceIte,
    List.getElem?_drop, Nat.add_zero]

section Writer3

variable (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record) (bytes : Slice U8)
  (ch : dns_message.Chains)

/-- A piece the writer copies whole at `wq`, starting with a label's length
octet: the octet the run ends up with at `wq` is no pointer's. -/
theorem piece_label_at (Q Q1 : dns_message.Pieces) (iq wq : Usize) (outq : Slice U8)
    (x : dns_message.Piece) (R : _)
    (hn : dns_message.Pieces.next Q qs an ns ar bytes ch = ok (.Ok (some x), Q1))
    (h : dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none qs an ns ar bytes ch
      Q iq outq wq = ok R) (hd : R.2.1 = true) (hlt : wq.val < R.1.val) (hw : wq.val ≤ outq.length)
    (hx : ∃ a b : Usize, x = .Bytes ⟨a, b⟩ ∧ a.val < b.val ∧ b.val ≤ bytes.val.length ∧
      ∃ hla : a.val < bytes.val.length, (bytes.val[a.val]'hla).val < 64)
    (m : Nat) (hm : m < bytes.val.length) (h192 : 192 ≤ (bytes.val[m]'hm).val)
    (heq : (spec R.2.2.2.2.2).getD wq.val 0 = (spec bytes).getD m 0) : False := by
  obtain ⟨tk, out1, hok, htk, hroom, hsp, hol, hsat, hcont⟩ :=
    emit_step_full qs an ns ar bytes ch Q Q1 x iq wq outq hn R h hd hlt hw
  obtain ⟨a, b, rfl, hab, hb, hla, h64⟩ := hx
  obtain ⟨-, -, htake⟩ := emit_loop_gen qs an ns ar bytes ch none Q1 _ out1 _ R hcont
  rw [hsat] at htake
  have hpo : pieceOcts bytes (.Bytes ⟨a, b⟩) = Dns.slice (spec bytes) a.val (b.val - a.val) := rfl
  have hbl : bytes.length = bytes.val.length := rfl
  have hplen : (pieceOcts bytes (.Bytes ⟨a, b⟩)).length = b.val - a.val := by
    rw [hpo]; exact slice_length _ (by rw [spec_length]; omega)
  have htk0 : 0 < tk.val := by omega
  have e1 : (spec R.2.2.2.2.2).getD wq.val 0 = (spec out1).getD wq.val 0 :=
    getD_of_take (n := wq.val + tk.val) (by simp only [spec, ← List.map_take, htake]) (by omega)
  have hl1 : ((spec outq).take wq.val).length = wq.val := by
    rw [List.length_take, spec_length]; simp only [Slice.length] at hw ⊢; omega
  have e2 : (spec out1).getD wq.val 0 = (spec bytes).getD a.val 0 := by
    rw [hsp, getD_mid _ _ _ _ hl1 (by omega), hpo, slice_getD0 _ _ _ (by omega)]
  rw [e1, e2, spec_getD bytes a.val hla, spec_getD bytes m hm] at heq
  have := congrArg UInt8.toNat heq
  rw [DnsEncEmit.ofW_toNat, DnsEncEmit.ofW_toNat] at this
  omega

/-- **A name field the writer writes back over itself is written in full.**
The writer at a name field of RDATA (`Part::Names`, a fresh cursor at `p`),
with its output from `w` on equal to the octets from `p` on up to the
RDATA's end `e`, and the run going on that far: when `name_size` measured
the field, the spec reads it with no table, ending where `name_size` said. -/
theorem name_field_flat (P : dns_message.Pieces) (p e : Usize) (hp : P.part = .Names)
    (hc : P.cursor = freshCur p e) (hh : P.header = none) (hs : P.section.val < 4)
    (i w : Usize) (out : Slice U8) (R : _)
    (h : dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none qs an ns ar bytes ch
      P i out w = ok R) (hd : R.2.1 = true)
    (hw : w.val ≤ out.length) (hE : e.val ≤ bytes.length)
    (hlen : w.val + (e.val - p.val) ≤ R.1.val)
    (hcmp : ∀ j, j < e.val - p.val →
      (spec R.2.2.2.2.2).getD (w.val + j) 0 = (spec bytes).getD (p.val + j) 0)
    (sz a : Usize) (hns : dns_message.name_size bytes ch p e = ok (.Ok (sz, a))) :
    ∃ nm t, Dns.decodeName (spec bytes) [] e.val p.val = .ok (nm, a.val, t) ∧
      sz.val = a.val - p.val := by
  have hEl : e.val ≤ bytes.val.length := hE
  rcases name_size_inv bytes ch p e sz a hE hns with ⟨k, hrun, hk, hke, h0, h255, ha, hsz⟩ |
    ⟨k, hrun, hk, hke, h192⟩
  · obtain ⟨nm, t, hdn⟩ := litRun_decodeName bytes e.val hE hrun hke h0 h255
    exact ⟨nm, t, by rw [ha]; exact hdn, by omega⟩
  exfalso
  have hpk := litRun_ge hrun
  obtain ⟨r, P1, hn, hnone, herr, hsome⟩ := emit_names_next qs an ns ar bytes ch P hp hh hs i w out R h
  have hcd : P.cursor.done = false := by rw [hc]
  have hca : P.cursor.at = p := by rw [hc]
  -- the first piece: neither an error nor none
  rcases r with (_ | x) | err
  · exact absurd (hnone rfl) (by rw [hcd]; simp)
  swap
  · have := congrArg UScalar.val (herr ⟨err, rfl⟩); omega
  have hnx := hsome x rfl
  obtain ⟨a', b', hx, hab, hb, hla, h64, -⟩ := name_piece_start P bytes ch .Names x P1 hn
  by_cases hpk' : p.val = k
  · -- the field starts with the pointer
    subst hpk'
    refine piece_label_at qs an ns ar bytes ch P P1 i w out x R hnx h hd (by omega) hw
      ⟨a', b', hx, hab, hb, hla, h64⟩ p.val hk h192 ?_
    have := hcmp 0 (by omega)
    simpa using this
  · -- labels first, then the pointer
    have hpk2 : p.val < k := by omega
    obtain ⟨hx2, hat2, hd2⟩ := name_piece_run P bytes ch .Names e.val p.val k hrun hpk2 hk h192
      (by rw [hca]) hcd x P1 hn
    obtain ⟨tk, out1, hok, htk, hroom, hsp, hol, hsat, hcont⟩ :=
      emit_step_full qs an ns ar bytes ch P P1 x i w out hnx R h hd (by omega) hw
    have htkv : tk.val = k - p.val := by
      rw [htk, hx2]
      simp only [pieceOcts]
      rw [slice_length _ (by rw [spec_length, hat2, hca]; omega), hat2, hca]
    have hP1 := (name_shape P bytes ch .Names _ P1 hn).1 (by simp)
    have hp1 : P1.part = .Names := by rw [hP1]; exact hp
    have hh1 : P1.header = none := by rw [hP1]; exact hh
    have hs1 : P1.section.val < 4 := by rw [hP1]; exact hs
    obtain ⟨r2, P2, hn2, hnone2, herr2, hsome2⟩ := emit_names_next qs an ns ar bytes ch P1 hp1 hh1 hs1
      _ _ out1 R hcont
    rcases r2 with (_ | x2) | err2
    · exact absurd (hnone2 rfl) (by rw [hd2]; simp)
    swap
    · have := congrArg UScalar.val (herr2 ⟨err2, rfl⟩); rw [hsat] at this; omega
    obtain ⟨a2, b2, hx2', hab2, hb2, hla2, h642, -⟩ := name_piece_start P1 bytes ch .Names x2 P2 hn2
    refine piece_label_at qs an ns ar bytes ch P1 P2 _ _ out1 x2 R (hsome2 x2 rfl) hcont hd
      (by rw [hsat]; omega) (by rw [hsat, hol]; omega) ⟨a2, b2, hx2', hab2, hb2, hla2, h642⟩ k hk h192 ?_
    rw [hsat]
    have := hcmp (k - p.val) (by omega)
    rw [show w.val + tk.val = w.val + (k - p.val) by omega, this, show p.val + (k - p.val) = k by omega]

end Writer3

section Writer4

variable (qs : Slice dns_message.Question) (an ns ar : Slice dns_message.Record) (bytes : Slice U8)
  (ch : dns_message.Chains)

/-- A move of `Pieces::advance` giving no piece does not change the writer's loop. -/
theorem emit_skip (P P1 : dns_message.Pieces) (hh : P.header = none) (hs : P.section.val < 4)
    (h : dns_message.Pieces.advance P qs an ns ar bytes ch = ok (.Ok none, P1)) (i w : Usize)
    (out : Slice U8) :
    dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none qs an ns ar bytes ch
      P i out w =
    dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none qs an ns ar bytes ch
      P1 i out w := by
  rw [dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop,
    dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop, Library.option_take]
  simp only [Aeneas.Std.uncurry_apply_pair]
  rw [next_skip qs an ns ar bytes ch P P1 hh hs h]

theorem advance_ok_of_next (P : dns_message.Pieces) (hh : P.header = none) (hs : P.section.val < 4)
    (v : _) (h : dns_message.Pieces.next P qs an ns ar bytes ch = ok v) :
    ∃ r P1, dns_message.Pieces.advance P qs an ns ar bytes ch = ok (r, P1) := by
  have hP : ({ P with header := none } : dns_message.Pieces) = P := by cases P; simp_all
  unfold dns_message.Pieces.next at h
  rw [hh, Library.option_take] at h
  simp only [Aeneas.Std.uncurry_apply_pair, hP] at h
  obtain ⟨t, ht, -⟩ := DnsNameRun.bind_ok_inv h
  rw [dns_message.Pieces.next_loop] at ht
  have hlt : P.section < 4#usize := by
    rw [UScalar.lt_equiv]; simp only [show (4#usize).val = 4 from rfl]; omega
  simp only [core.option.Option.is_none, Option.isNone_none, hlt, ↓reduceIte] at ht
  obtain ⟨⟨r, P1⟩, ha, -⟩ := DnsNameRun.bind_ok_inv ht
  exact ⟨r, P1, ha⟩

theorem emit_next_ok (P : dns_message.Pieces) (i w : Usize) (out : Slice U8) (R : _)
    (h : dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none qs an ns ar bytes ch
      P i out w = ok R) :
    ∃ v, dns_message.Pieces.next P qs an ns ar bytes ch = ok v := by
  rw [dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop, Library.option_take] at h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨v, hv, -⟩ := DnsNameRun.bind_ok_inv h
  exact ⟨v, hv⟩

/-- A name field written in full, in the writer: its piece, then the move
past it, to the next name field or the tail. -/
theorem name_field_next (P : dns_message.Pieces) (p e : Usize) (hp : P.part = .Names)
    (hc : P.cursor = freshCur p e) (hh : P.header = none) (hs : P.section.val < 4)
    (hrec : P.record.data.end = e) (hm : 1 ≤ P.names.val)
    {nm : Dns.Name} {a : Nat} {t : Dns.Table}
    (hdn : Dns.decodeName (spec bytes) [] e.val p.val = .ok (nm, a, t)) (hE : e.val ≤ bytes.length)
    (i w : Usize) (out : Slice U8) (R : _)
    (h : dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none qs an ns ar bytes ch
      P i out w = ok R) (hd : R.2.1 = true) (hlt : w.val < R.1.val) (hw : w.val ≤ out.length) :
    ∃ (P2 : dns_message.Pieces) (i2 w2 : Usize) (out2 : Slice U8),
      w2.val = w.val + (a - p.val) ∧ out2.length = out.length ∧ w2.val ≤ out2.length ∧
      P2.header = none ∧ P2.section = P.section ∧ P2.record = P.record ∧
      (P.names.val = 1 → P2.part = .Tail) ∧
      (2 ≤ P.names.val → P2.part = .Names ∧ ∃ a' : Usize, a'.val = a ∧ P2.cursor = freshCur a' e ∧
        P2.names.val = P.names.val - 1) ∧
      dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none qs an ns ar bytes ch
        P2 i2 out2 w2 = ok R := by
  obtain ⟨ev, c1, hev, hdone, hend, hname, hnext⟩ :=
    DnsEncName.pieces_name_flat P bytes ch .Names p e hc hdn hE
  obtain ⟨hsome, -⟩ := advance_names qs an ns ar bytes ch P hp _ _ hname
  have hadv := hsome _ rfl
  have hn := next_give qs an ns ar bytes ch P _ _ hh hs hadv
  obtain ⟨tk, out1, hok, htk, hroom, hsp, hol, hsat, hcont⟩ :=
    emit_step_full qs an ns ar bytes ch P _ _ i w out hn R h hd hlt hw
  obtain ⟨hpa, hae, -⟩ := DnsEncFlat.decodeName_nil (spec bytes) e.val p.val hdn (by rw [spec_length]; exact hE)
  have htkv : tk.val = a - p.val := by
    rw [htk]; simp only [pieceOcts]
    rw [slice_length _ (by rw [spec_length]; omega), hev]
  have hp1 : ({ P with cursor := c1 } : dns_message.Pieces).part = .Names := hp
  by_cases h1 : P.names.val = 1
  · obtain ⟨P2, hadv2, hpart2, hcur2, hsec2, -, hhd2, hrec2⟩ :=
      adv_names_last qs an ns ar bytes ch { P with cursor := c1 } hp1 hdone h1
    rw [emit_skip qs an ns ar bytes ch { P with cursor := c1 } P2 hh hs hadv2] at hcont
    exact ⟨P2, core.num.Usize.saturating_add 0#usize tk, core.num.Usize.saturating_add w tk, out1,
      by rw [hsat]; omega, hol, by rw [hsat, hol]; omega, by rw [hhd2]; exact hh, hsec2, hrec2,
      fun _ => hpart2, fun h2 => by exfalso; have h1' : P.names.val = 1 := h1; omega, hcont⟩
  · obtain ⟨P2, hadv2, hpart2, hcur2, hnm2, hsec2, -, hhd2, hrec2⟩ :=
      adv_names_mid qs an ns ar bytes ch { P with cursor := c1 } hp1 hdone
        (show 2 ≤ P.names.val by omega)
    rw [emit_skip qs an ns ar bytes ch { P with cursor := c1 } P2 hh hs hadv2] at hcont
    refine ⟨P2, core.num.Usize.saturating_add 0#usize tk, core.num.Usize.saturating_add w tk, out1,
      by rw [hsat]; omega, hol, by rw [hsat, hol]; omega, by rw [hhd2]; exact hh, hsec2, hrec2,
      fun h => absurd h h1, fun _ => ⟨hpart2, ev, hev, ?_, hnm2⟩, hcont⟩
    rw [hcur2]
    simp only [hend, hrec]

/-- `Pieces::advance` at a record's fixed fields: the walk passed and its
size fits RDLENGTH, and the piece is the fixed fields; or an error. -/
theorem fixed_inv (P : dns_message.Pieces) (hp : P.part = .Fixed) (hsec : P.section ≠ 0#usize)
    (r : core.result.Result (Option dns_message.Piece) dns_message.Error) (P1 : dns_message.Pieces)
    (h : dns_message.Pieces.advance P qs an ns ar bytes ch = ok (r, P1)) :
    (∃ e, r = .Err e) ∨ ∃ w : dns_message.Walk,
      dns_message.rdata_walk P.record bytes ch = ok (.Ok w) ∧ w.size.val < 2 ^ 16 ∧
      r = .Ok (some (.Record P.record.kind P.record.class P.record.ttl ⟨BitVec.ofNat _ w.size.val⟩)) ∧
      P1 = recPrefix P w := by
  unfold dns_message.Pieces.advance at h
  simp only [hp] at h
  unfold dns_message.Pieces.fixed_piece at h
  simp only [hsec, ↓reduceIte] at h
  obtain ⟨rw, hrw, h⟩ := DnsNameRun.bind_ok_inv h
  obtain ⟨cf, hcf, h⟩ := DnsNameRun.bind_ok_inv h
  cases rw with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    obtain ⟨r1, hr1, h⟩ := DnsNameRun.bind_ok_inv h
    obtain ⟨e', rfl⟩ := residual_err _ _ hr1
    simp only [ok.injEq, Prod.mk.injEq] at h
    exact Or.inl ⟨e', h.1.symm⟩
  | Ok w =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
    subst hcf
    obtain ⟨i, hi, h⟩ := DnsNameRun.bind_ok_inv h
    simp only [lift, ok.injEq] at hi
    subst hi
    have hiv : (core.convert.num.FromUsizeU16.from core.num.U16.MAX).val = 65535 := by
      rw [core.convert.num.FromUsizeU16.from_val_eq]; rfl
    split at h
    · simp only [ok.injEq, Prod.mk.injEq] at h
      exact Or.inl ⟨_, h.1.symm⟩
    · rename_i hgt
      have hsz : w.size.val < 2 ^ 16 := by
        rw [gt_iff_lt, UScalar.lt_equiv, hiv] at hgt; omega
      obtain ⟨i1, hi1, h⟩ := DnsNameRun.bind_ok_inv h
      simp only [lift, ok.injEq] at hi1
      subst hi1
      simp only [ok.injEq, Prod.mk.injEq] at h
      have hc : UScalar.cast .U16 w.size = ⟨BitVec.ofNat _ w.size.val⟩ :=
        UScalar.eq_of_val_eq (by
          rw [UScalar.cast_val_eq]
          show w.size.val % 2 ^ 16 = (BitVec.ofNat 16 w.size.val).toNat
          rw [BitVec.toNat_ofNat])
      refine Or.inr ⟨w, hrw, hsz, ?_, h.2.symm⟩
      rw [← h.1, hc]

end Writer4

/-! ## The one-record message -/

theorem names_run (bytes : Slice U8) (ch : dns_message.Chains) (qs : Slice dns_message.Question)
    (an ns ar : Slice dns_message.Record) (e : Usize) (hE : e.val ≤ bytes.length)
    {k : Nat} {r r' : dns_message.DataRule} {p q : Usize} {tot : Nat}
    (hS : SizesPath bytes ch e k r p q r' tot) :
    ∀ (P : dns_message.Pieces) (i w : Usize) (out : Slice U8) (R : _),
      P.part = .Names → P.cursor = freshCur p e → P.header = none → P.section.val < 4 →
      P.record.data.end = e → P.names.val = k → 1 ≤ k →
      dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none qs an ns ar bytes ch
        P i out w = ok R → R.2.1 = true → w.val ≤ out.length →
      w.val + (e.val - p.val) ≤ R.1.val →
      (∀ j, j < e.val - p.val →
        (spec R.2.2.2.2.2).getD (w.val + j) 0 = (spec bytes).getD (p.val + j) 0) →
      NamesPath bytes e.val k r p.val q.val r' ∧ p.val ≤ q.val ∧ tot = q.val - p.val := by
  induction hS with
  | nil p r => intro _ _ _ _ _ _ _ _ _ _ _ hk; omega
  | cons k r r1 r' p p1 q sz tot hat hns htk hS ih =>
    have hu : p1.val ≤ Usize.max := by scalar_tac
    intro P i w out R hp hc hh hs hrec hk _ h hd hw hlen hcmp
    obtain ⟨nm, t, hdn, hsz⟩ :=
      name_field_flat qs an ns ar bytes ch P p e hp hc hh hs i w out R h hd hw hE hlen hcmp sz p1 hns
    obtain ⟨hpa, hae, -⟩ := DnsEncFlat.decodeName_nil (spec bytes) e.val p.val hdn
      (by rw [spec_length]; exact hE)
    have hp1 : (⟨BitVec.ofNat _ p1.val⟩ : Usize) = p1 := by
      cases p1; simp [UScalar.val]
    have hm1 : 1 ≤ P.names.val := by omega
    have hwl : w.val < R.1.val := by omega
    obtain ⟨P2, i2, w2, out2, hw2, hol2, hro2, hh2, hs2, hr2, -, hmid, h2⟩ :=
      name_field_next qs an ns ar bytes ch P p e hp hc hh hs hrec hm1 hdn hE i w out R h hd
        hwl hw
    clear h
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · cases hS with
      | nil =>
        refine ⟨.cons 0 r r1 r1 p.val p1.val p1.val nm t hat hdn hu
          (by rw [hp1]; exact htk) (.nil _ _), by omega, by omega⟩
    · obtain ⟨hpart2, a', ha', hcur2, hnm2⟩ := hmid (show 2 ≤ P.names.val by omega)
      clear hmid
      have ha'p : a' = p1 := UScalar.eq_of_val_eq ha'
      rw [ha'p] at hcur2
      have hnk : P2.names.val = k := by omega
      have hl2 : w2.val + (e.val - p1.val) ≤ R.1.val := by omega
      obtain ⟨hN, hpq, htot⟩ := ih P2 i2 w2 out2 R hpart2 hcur2 hh2 (by rw [hs2]; exact hs)
        (by rw [hr2]; exact hrec) hnk hk1 h2 hd hro2 hl2 (fun j hj => by
          have := hcmp (p1.val - p.val + j) (by omega)
          rw [hw2, show w.val + (p1.val - p.val) + j = w.val + (p1.val - p.val + j) by omega, this]
          congr 1; omega)
      refine ⟨.cons k r r1 r' p.val p1.val q.val nm t hat hdn hu
        (by rw [hp1]; exact htk) hN, by omega, by omega⟩

theorem usz_mk_self (x : Usize) : (⟨BitVec.ofNat _ x.val⟩ : Usize) = x := by
  cases x; simp [UScalar.val]

/-- **A one-record message the encoder accepts and writes back over its
RDATA has RDATA the spec reads, written in full, under 2^16 octets.** -/
theorem one_record_rdata (msg : dns_message.Message) (rec : dns_message.Record) (bytes : Slice U8)
    (sc sc' : dns_message.Scratch) (wm wm' : dns_message.WriteMessage) (out out' : Slice U8)
    (n : Usize)
    (hq : msg.questions.val = []) (han : msg.answers.val = [rec])
    (hem : dns_message.Message.emitter msg bytes sc = ok (.Ok wm, sc'))
    (hemit : dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit wm out =
      ok ((n, true), wm', out'))
    {nm : Dns.Name} {tn : Dns.Table}
    (hown : Dns.decodeName (spec bytes) [] rec.name.wire.end.val rec.name.wire.start.val =
      .ok (nm, rec.name.wire.end.val, tn))
    (hoe : rec.name.wire.end.val ≤ bytes.length)
    (hn : n.val = 12 + (rec.name.wire.end.val - rec.name.wire.start.val) + 10 +
      (rec.data.end.val - rec.data.start.val))
    (hcmp : ∀ j, j < rec.data.end.val - rec.data.start.val →
      (spec out').getD (12 + (rec.name.wire.end.val - rec.name.wire.start.val) + 10 + j) 0 =
        (spec bytes).getD (rec.data.start.val + j) 0)
    (hmax : bytes.length + 32 ≤ Usize.max) :
    rec.data.start.val ≤ rec.data.end.val ∧ rec.data.end.val ≤ bytes.length ∧
      ∃ rd t, Dns.decodeRData (spec bytes) false [] (Dns.rdataFormat rec.kind.val rec.class.val)
          rec.data.start.val rec.data.end.val = .ok (rd, t) ∧
        Dns.slice (spec bytes) rec.data.start.val (rec.data.end.val - rec.data.start.val) =
          Dns.flatRData rd ∧ rec.data.end.val - rec.data.start.val < 2 ^ 16 := by
  obtain ⟨hd, P0, hP0, rfl⟩ := emitter_inv msg bytes sc wm sc' hem
  simp [dns_message.Pieces.new, dns_message.Cursor.new] at hP0
  have hh0 : P0.header = some hd := by rw [← hP0]
  have hs0 : P0.section = 0#usize := by rw [← hP0]
  have hi0 : P0.index = 0#usize := by rw [← hP0]
  have hp0 : P0.part = .Start := by rw [← hP0]
  clear hP0
  have hbl : bytes.length = bytes.val.length := rfl
  have hspo := DnsEncFlat.decodeName_nil (spec bytes) _ _ hown (by rw [spec_length]; exact hoe)
  unfold dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit at hemit
  obtain ⟨R, hR, hemit⟩ := DnsNameRun.bind_ok_inv hemit
  obtain ⟨Rn, Rd, RP, Rc, Ri, Rout⟩ := R
  simp only [Aeneas.Std.uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hemit
  obtain ⟨⟨hRn, hRd⟩, -, hRo⟩ := hemit
  subst hRn hRd hRo
  set qs := msg.questions
  set an := msg.answers
  set au := msg.authorities
  set ad := msg.additionals
  set ch := sc'.chains
  set R := (Rn, true, RP, Rc, Ri, Rout)
  have hR0 : dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none qs an au ad bytes ch
      P0 0#usize out 0#usize = ok R := hR
  clear hR
  -- the header
  obtain ⟨tk0, out0, -, htk0, hroom0, -, hol0, hsat0, h1⟩ :=
    emit_step_full qs an au ad bytes ch P0 _ _ 0#usize 0#usize out
      (next_header qs an au ad bytes ch P0 hd hh0) R hR0 rfl (by show 0 < Rn.val; omega) (by simp)
  rw [pieceOcts_len_header] at htk0
  have hz0 : (0#usize).val = 0 := rfl
  rw [hz0, htk0] at hsat0
  -- the questions: none
  set S1 : dns_message.Pieces := { P0 with header := none }
  have hent1 := entry_none S1 qs an au ad (by show P0.section.val < 4; rw [hs0]; decide)
    (by show _ ≤ P0.index.val; rw [hs0, hi0]; simp [Slice.length, hq])
  obtain ⟨i1, hz1, hv1⟩ := usize_succ S1.section (by show P0.section.val + 1 ≤ _; rw [hs0]; scalar_tac)
  have hv1' : i1.val = 1 := by rw [hv1]; show P0.section.val + 1 = 1; rw [hs0]; rfl
  have ha1 := advance_start_none S1 qs an au ad bytes ch hp0 hent1 i1 hz1
  rw [emit_skip qs an au ad bytes ch S1 _ rfl (by show P0.section.val < 4; rw [hs0]; decide) ha1]
    at h1
  -- the answer
  set S2 : dns_message.Pieces := { S1 with «section» := i1, index := 0#usize }
  have hent2 := entry_rec S2 qs an au ad rec (by show 1 ≤ i1.val ∧ i1.val ≤ 3; omega)
    (by show (if i1.val = 1 then an else _).val[(0#usize).val]? = _; simp [hv1', an, han])
  have ha2 := advance_start S2 qs an au ad bytes ch rec hp0 hent2
  have hs2 : S2.section.val < 4 := by show i1.val < 4; omega
  rw [emit_skip qs an au ad bytes ch S2 _ rfl hs2 ha2] at h1
  -- its owner
  obtain ⟨ev, c1, hev, hdone, hend, ha3, ha4⟩ := owner_step qs an au ad (ownerSt S2 rec) bytes ch
    rec.name.wire.start rec.name.wire.end rfl rfl hown hoe
  obtain ⟨tk1, out1, -, htk1, hroom1, -, hol1, hsat1, h2⟩ :=
    emit_step_full qs an au ad bytes ch (ownerSt S2 rec) _ _ _ _ out0
      (next_give qs an au ad bytes ch (ownerSt S2 rec) _ _ rfl hs2 ha3) R h1 rfl
      (by rw [hsat0]; show _ < Rn.val; omega) (by rw [hsat0, hol0]; rw [hz0] at hroom0; omega)
  have htk1v : tk1.val = rec.name.wire.end.val - rec.name.wire.start.val := by
    rw [htk1]; simp only [pieceOcts]
    rw [slice_length _ (by rw [spec_length, hev]; omega), hev]
  rw [emit_skip qs an au ad bytes ch { ownerSt S2 rec with cursor := c1 } _ rfl hs2 ha4] at h2
  rw [hsat0, htk1v] at hsat1
  -- the fixed fields
  set S5 : dns_message.Pieces := { ownerSt S2 rec with cursor := c1, part := .Fixed }
  have hsec5 : S5.section ≠ 0#usize := by
    intro h; have := congrArg UScalar.val h; change i1.val = 0 at this; omega
  obtain ⟨v5, hv5⟩ := emit_next_ok qs an au ad bytes ch S5 _ _ _ R h2
  obtain ⟨r5, P6, ha5⟩ := advance_ok_of_next qs an au ad bytes ch S5 rfl hs2 _ hv5
  rcases fixed_inv qs an au ad bytes ch S5 rfl hsec5 r5 P6 ha5 with ⟨e5, rfl⟩ |
    ⟨w, hrw, hsz, rfl, rfl⟩
  · have := (emit_stop qs an au ad bytes ch S5 P6 _ _ out1 _ (Or.inr ⟨e5, rfl⟩)
      (next_err qs an au ad bytes ch S5 P6 e5 rfl hs2 ha5) R h2).1
    have := congrArg UScalar.val this
    change Rn.val = _ at this
    rw [hsat1] at this; omega
  obtain ⟨tk2, out2, -, htk2, hroom2, -, hol2, hsat2, h3⟩ :=
    emit_step_full qs an au ad bytes ch S5 _ _ _ _ out1
      (next_give qs an au ad bytes ch S5 _ _ rfl hs2 ha5) R h2 rfl
      (by rw [hsat1]; show _ < Rn.val; omega) (by rw [hsat1, hol1]; rw [hsat0, htk1v] at hroom1; omega)
  rw [pieceOcts_len_record] at htk2
  rw [hsat1, htk2] at hsat2
  obtain ⟨hse, hel, r0, hnew, p, q, k, tot, r1, r2, r3, hk2, hsp, hqe, hcl1, hpe, hS, hk2', hcl2,
    hfin, hcount, hnames0, hnames, hsize⟩ := rdata_walk_inv rec bytes ch w hrw
  have hNP : NamesPath bytes rec.data.end.val k r1 p.val q.val r2 ∧ p.val ≤ q.val ∧
      tot = q.val - p.val := by
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · cases hS with
      | nil => exact ⟨.nil _ _, le_rfl, by omega⟩
    have hnm := hnames (by omega)
    have hpde : p.val < rec.data.end.val := by
      cases hS with
      | nil => omega
      | cons _ _ _ _ _ p1 _ sz _ _ hns _ _ =>
        rcases name_size_inv bytes ch p rec.data.end sz p1 hel hns with
          ⟨k', hrun, -, hke, -⟩ | ⟨k', hrun, -, hke, -⟩ <;>
        · have := litRun_ge hrun; omega
    set S6 : dns_message.Pieces := recPrefix S5 w
    have ha6 := advance_prefix S6 qs an au ad bytes ch rfl
    obtain ⟨i3, w3, out3, hw3v, hw3, h4⟩ : ∃ (i3 w3 : Usize) (out3 : Slice U8),
        w3.val = 22 + (rec.name.wire.end.val - rec.name.wire.start.val) +
          (p.val - rec.data.start.val) ∧ w3.val ≤ out3.length ∧
        dns_message.WriteMessage.Insts.Fictionet_codecEmitEmit.emit_loop none qs an au ad bytes ch
          (prefSt S6) i3 out3 w3 = ok R := by
      by_cases hds : S6.record.data.start < S6.names_at
      · simp only [hds, ↓reduceIte] at ha6
        have hds' := hds
        rw [UScalar.lt_equiv] at hds'
        change rec.data.start.val < w.names.val at hds'
        rw [hnm] at hds'
        obtain ⟨tk3, out4, -, htk3, hroom3, -, hol3, hsat3, h5⟩ :=
          emit_step_full qs an au ad bytes ch S6 _ _ _ _ out2
            (next_give qs an au ad bytes ch S6 _ _ rfl hs2 ha6) R h3 rfl
            (by rw [hsat2]; show _ < Rn.val; omega)
            (by rw [hsat2, hol2]; rw [hsat1, htk2] at hroom2; omega)
        have htk3v : tk3.val = p.val - rec.data.start.val := by
          rw [htk3]; simp only [pieceOcts]
          change (Dns.slice _ rec.data.start.val (w.names.val - rec.data.start.val)).length = _
          rw [hnm, slice_length _ (by rw [spec_length]; omega)]
        refine ⟨_, _, out4, by rw [hsat3, hsat2, htk3v]; omega, by rw [hsat3, hol3]; rw [hsat2] at hroom3; omega,
          h5⟩
      · simp only [hds, ↓reduceIte] at ha6
        have hds' : ¬ rec.data.start.val < p.val := by
          intro hc; apply hds; rw [UScalar.lt_equiv]; change rec.data.start.val < w.names.val
          rw [hnm]; exact hc
        rw [emit_skip qs an au ad bytes ch S6 _ rfl hs2 ha6] at h3
        exact ⟨_, _, out2, by rw [hsat2]; omega, by rw [hsat2, hol2]; rw [hsat1, htk2] at hroom2; omega,
          h3⟩
    have hc0 : w.count ≠ 0#u8 := by
      intro hc; have := congrArg UScalar.val hc; change w.count.val = 0 at this; omega
    have hpart : (prefSt S6).part = .Names := by
      show (if w.count = 0#u8 then _ else _) = _
      simp only [hc0, ↓reduceIte]
    have hcur : (prefSt S6).cursor = freshCur p rec.data.end := by
      show freshCur w.names rec.data.end = _
      rw [hnm]
    exact names_run bytes ch qs an au ad rec.data.end hel hS (prefSt S6) i3 w3 out3 R hpart hcur rfl
      hs2 rfl hcount hk1 h4 rfl hw3 (by rw [hw3v]; show _ ≤ Rn.val; omega) (fun j hj => by
        have := hcmp (p.val - rec.data.start.val + j) (by omega)
        rw [hw3v, show 22 + (rec.name.wire.end.val - rec.name.wire.start.val) +
          (p.val - rec.data.start.val) + j = 12 + (rec.name.wire.end.val - rec.name.wire.start.val) +
          10 + (p.val - rec.data.start.val + j) by omega]
        rw [this, show rec.data.start.val + (p.val - rec.data.start.val + j) = p.val + j by omega])
  obtain ⟨hN, hpq, htot⟩ := hNP
  have hW : WalkPath bytes rec.data.start.val rec.data.end.val r0 :=
    ⟨p.val, q.val, k, r1, r2, r3, hk2, hsp, hqe, by rw [usz_mk_self]; exact hcl1, hpe, hN, hk2',
      by rw [usz_mk_self]; exact hcl2, hfin⟩
  obtain ⟨rd, t, hdec, hflat⟩ := walkPath_decode rec.kind rec.class bytes _ _ r0
    (by rw [usz_mk_self]; exact hnew) hW hse hel hmax
  refine ⟨hse, hel, rd, t, hdec, hflat, ?_⟩
  have hel' : rec.data.end.val ≤ Usize.max := by omega
  have : w.size.val = rec.data.end.val - rec.data.start.val := by rw [hsize]; omega
  omega

end DnsEncBack
