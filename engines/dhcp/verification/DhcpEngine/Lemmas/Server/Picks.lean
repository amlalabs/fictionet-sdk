import DhcpEngine.Lemmas.Server.Reply.Cfg
import DhcpEngine.Lemmas.Server.Reply.Msg
import DhcpEngine.Effect.Server.Config.Octets
import DhcpEngine.Effect.Server.Table.SpanIsKey

/-! # The table lookups of the selection (`engines/dhcp/src/server/select.rs`)

Each lookup of `select.rs` is the spec's first-row lookup of the same table
(`specCfg`): `explicit_pick` is `explicit`, `client_pick` is `perClient`
on the client's scoped key, `class_pick` is `perClass` of the request's
vendor class, `subnet_pick` is `perSubnet` of the client's subnet, and
`stored_pick` is the binding's `params` (`paramsOf`). The value a pick
holds is `pickBytes`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerDraft DhcpServerReplyCfg

namespace DhcpServerPicks

/-- The octets of a span. -/
def spanList (values : List U8) (sp : server.config.Span) : List U8 :=
  (values.drop sp.start.val).take sp.length.val

/-- The value a pick holds, none for `Nothing`. -/
def pickBytes (c : server.config.Config) (binding : server.Params) :
    server.select.Pick → Option (List U8)
  | .Nothing => none
  | .Configured sp => some (spanList c.values.val sp)
  | .Stored start len => some ((binding.octets.val.drop start.val).take len.val)
  | .Default len bytes => some (bytes.val.take len.val)

theorem oct_beq (a b : U8) : (oct a == oct b) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨DhcpServerReplyMsg.oct_inj, fun h => h ▸ rfl⟩

/-- `config::octets` of a span inside the arena. -/
theorem octets_spec (arena : Slice U8) (sp : server.config.Span) (h : SpanIn arena sp) :
    ∃ s, server.config.octets arena sp = ok s ∧ s.val = spanList arena.val sp :=
  DhcpServerEffect.octets_eq arena sp h

/-- `same_octets`: the two slices hold the same octets. -/
theorem same_octets_spec (a b : Slice U8) :
    server.table.same_octets a b = ok (decide (a.val = b.val)) :=
  DhcpServerEffect.same_octets_eq a b

/-- `span_is_key`: the configured identity is the client's. -/
theorem span_is_key_spec (arena : Slice U8) (sp : server.config.KeySpan) (k : server.Key)
    (hin : SpanIn arena sp.octets) (hk : k.length.val ≤ 255) :
    server.table.span_is_key arena sp k = ok (keySpanOf arena.val sp == keyOf k) :=
  DhcpServerEffect.span_is_key_eq arena sp k hin hk

/-- The pick of the first row of `l` meeting `p`. -/
def firstPick {α : Type} (l : List α) (p : α → Bool) (v : α → server.config.Span) :
    server.select.Pick :=
  match l.find? p with
  | some r => .Configured (v r)
  | none => .Nothing

theorem firstPick_cons {α : Type} (a : α) (l : List α) (p : α → Bool) (v : α → server.config.Span) :
    firstPick (a :: l) p v = if p a then .Configured (v a) else firstPick l p v := by
  simp only [firstPick, List.find?_cons]
  cases p a <;> simp

theorem firstPick_nil {α : Type} (p : α → Bool) (v : α → server.config.Span) :
    firstPick [] p v = .Nothing := rfl

theorem explicit_loop_spec (s : Slice server.config.Param) (code : U8) :
    ∀ n (i : Usize), s.val.length - i.val = n → i.val ≤ s.val.length →
      server.select.explicit_pick_loop s code i =
        ok (firstPick (s.val.drop i.val) (fun r => r.code == code) (·.value)) := by
  intro n
  induction n with
  | zero =>
    intro i hn hle
    rw [server.select.explicit_pick_loop]
    simp only [not_lt_len i s (by omega), ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega), firstPick_nil]
  | succ n ih =>
    intro i hn hle
    have hi : i.val < s.val.length := by omega
    rw [server.select.explicit_pick_loop]
    simp only [lt_len i s hi, ↓reduceIte, DhcpEncode.slice_idx s i hi, bind_ok]
    rw [List.drop_eq_getElem_cons hi, firstPick_cons]
    by_cases hc : s.val[i.val].code = code
    · simp [hc]
    · simp only [hc, ↓reduceIte, beq_iff_eq]
      obtain ⟨i2, hi2, hi2v⟩ := succ_ok i s.val.length hi (slice_max s)
      rw [hi2, bind_ok, ih i2 (by omega) (by omega), hi2v]

theorem subnet_loop_spec (s : Slice server.config.SubnetParam) (pool : Usize) (code : U8) :
    ∀ n (i : Usize), s.val.length - i.val = n → i.val ≤ s.val.length →
      server.select.subnet_pick_loop s pool code i =
        ok (firstPick (s.val.drop i.val) (fun r => r.pool == pool && r.code == code) (·.value)) := by
  intro n
  induction n with
  | zero =>
    intro i hn hle
    rw [server.select.subnet_pick_loop]
    simp only [not_lt_len i s (by omega), ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega), firstPick_nil]
  | succ n ih =>
    intro i hn hle
    have hi : i.val < s.val.length := by omega
    rw [server.select.subnet_pick_loop]
    simp only [lt_len i s hi, ↓reduceIte, DhcpEncode.slice_idx s i hi, bind_ok]
    rw [List.drop_eq_getElem_cons hi, firstPick_cons]
    by_cases hc : (s.val[i.val].pool == pool && s.val[i.val].code == code) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp [hc]
    · have hc' : ¬ (s.val[i.val].pool = pool ∧ s.val[i.val].code = code) := by
        simpa using hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc ⊢
      simp only [hc, ↓reduceIte]
      obtain ⟨i2, hi2, hi2v⟩ := succ_ok i s.val.length hi (slice_max s)
      rw [hi2, bind_ok, ih i2 (by omega) (by omega), hi2v]

theorem client_loop_spec (vals : Slice U8) (s : Slice server.config.ClientParam) (pool : Usize)
    (k : server.Key) (code : U8) (hk : k.length.val ≤ 255)
    (hin : ∀ r ∈ s.val, SpanIn vals r.key.octets) :
    ∀ n (i : Usize), s.val.length - i.val = n → i.val ≤ s.val.length →
      server.select.client_pick_loop vals s pool k code i =
        ok (firstPick (s.val.drop i.val)
          (fun r => (r.pool == pool && r.code == code) && (keySpanOf vals.val r.key == keyOf k))
          (·.value)) := by
  intro n
  induction n with
  | zero =>
    intro i hn hle
    rw [server.select.client_pick_loop]
    simp only [not_lt_len i s (by omega), ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega), firstPick_nil]
  | succ n ih =>
    intro i hn hle
    have hi : i.val < s.val.length := by omega
    rw [server.select.client_pick_loop]
    simp only [lt_len i s hi, ↓reduceIte, DhcpEncode.slice_idx s i hi, bind_ok]
    rw [List.drop_eq_getElem_cons hi, firstPick_cons]
    obtain ⟨i2, hi2, hi2v⟩ := succ_ok i s.val.length hi (slice_max s)
    have hrest : server.select.client_pick_loop vals s pool k code i2 =
        ok (firstPick (s.val.drop (i.val + 1))
          (fun r => (r.pool == pool && r.code == code) && (keySpanOf vals.val r.key == keyOf k))
          (·.value)) := by
      rw [ih i2 (by omega) (by omega), hi2v]
    by_cases hc : s.val[i.val].pool = pool ∧ s.val[i.val].code = code
    · simp only [hc, decide_true, Bool.and_self, ↓reduceIte, beq_self_eq_true, Bool.true_and]
      rw [span_is_key_spec vals _ k (hin _ (List.getElem_mem hi)) hk, bind_ok]
      cases keySpanOf vals.val s.val[i.val].key == keyOf k
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hi2, bind_ok, hrest]
      · simp
    · have hf : (decide (s.val[i.val].pool = pool) && decide (s.val[i.val].code = code)) = false := by
        simpa using hc
      have hf' : (s.val[i.val].pool == pool && s.val[i.val].code == code) = false := by
        simpa using hc
      simp only [hf, hf', Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [hi2, bind_ok, hrest]

theorem class_loop_spec (vals : Slice U8) (s : Slice server.config.ClassParam) (code : U8)
    (cv : Slice U8) (hin : ∀ r ∈ s.val, SpanIn vals r.class) :
    ∀ n (i : Usize), s.val.length - i.val = n → i.val ≤ s.val.length →
      server.select.class_pick_loop vals s code cv i =
        ok (firstPick (s.val.drop i.val)
          (fun r => r.code == code && decide (spanList vals.val r.class = cv.val))
          (·.value)) := by
  intro n
  induction n with
  | zero =>
    intro i hn hle
    rw [server.select.class_pick_loop]
    simp only [not_lt_len i s (by omega), ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega), firstPick_nil]
  | succ n ih =>
    intro i hn hle
    have hi : i.val < s.val.length := by omega
    rw [server.select.class_pick_loop]
    simp only [lt_len i s hi, ↓reduceIte, DhcpEncode.slice_idx s i hi, bind_ok]
    rw [List.drop_eq_getElem_cons hi, firstPick_cons]
    obtain ⟨i3, hi3, hi3v⟩ := succ_ok i s.val.length hi (slice_max s)
    have hrest : server.select.class_pick_loop vals s code cv i3 =
        ok (firstPick (s.val.drop (i.val + 1))
          (fun r => r.code == code && decide (spanList vals.val r.class = cv.val))
          (·.value)) := by
      rw [ih i3 (by omega) (by omega), hi3v]
    by_cases hc : s.val[i.val].code = code
    · obtain ⟨cs, hcs, hcsv⟩ := octets_spec vals s.val[i.val].class (hin _ (List.getElem_mem hi))
      simp only [hc, ↓reduceIte, hcs, bind_ok, same_octets_spec, hcsv, beq_self_eq_true,
        Bool.true_and]
      by_cases he : spanList vals.val s.val[i.val].class = cv.val
      · simp [he]
      · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [hi3, bind_ok, hrest]
    · have hf : (s.val[i.val].code == code) = false := by simpa using hc
      simp only [hc, ↓reduceIte, hf, Bool.false_and, Bool.false_eq_true]
      rw [hi3, bind_ok, hrest]

/-- The first stored parameter of a code (`param_of`), as a start and a
length. -/
def storedOf (prm : server.Params) (code : U8) : Option (Usize × Usize) :=
  ((prm.entries.val.take prm.count.val).find? (fun e => e.code == code)).map
    (fun e => (UScalar.cast .Usize e.start, UScalar.cast .Usize e.length))

theorem param_of_loop_spec (prm : server.Params) (code : U8) (hc : prm.count.val ≤ 154) :
    ∀ n (i : Usize), prm.count.val - i.val = n → i.val ≤ prm.count.val →
      server.table.param_of_loop prm code i =
        ok ((((prm.entries.val.take prm.count.val).drop i.val).find? (fun e => e.code == code)).map
          (fun e => (UScalar.cast .Usize e.start, UScalar.cast .Usize e.length))) := by
  have hel : prm.entries.val.length = 154 := by simp
  intro n
  induction n with
  | zero =>
    intro i hn hle
    rw [server.table.param_of_loop]
    have : ¬ (i < prm.count) := by change ¬ (i.val < prm.count.val); omega
    simp only [this, ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by simp; omega)]
    rfl
  | succ n ih =>
    intro i hn hle
    have hi : i.val < prm.count.val := by omega
    have hil : i.val < (prm.entries.val.take prm.count.val).length := by simp; omega
    rw [server.table.param_of_loop]
    have hlt : i < prm.count := hi
    simp only [hlt, ↓reduceIte, DhcpEncode.array_idx prm.entries i (by simp; omega), bind_ok]
    rw [List.drop_eq_getElem_cons hil, List.find?_cons]
    have hget : (prm.entries.val.take prm.count.val)[i.val] = prm.entries.val[i.val] := by
      simp
    rw [hget]
    by_cases hce : prm.entries.val[i.val].code = code
    · simp [hce, lift]
    · have hf : (prm.entries.val[i.val].code == code) = false := by simpa using hce
      simp only [hce, ↓reduceIte, hf]
      obtain ⟨i1, hi1, hi1v⟩ := succ_ok i 154 (by omega) (by
        have := DhcpEncode.usize_max_ge_2_32; omega)
      rw [hi1, bind_ok, ih i1 (by omega) (by omega), hi1v]

end DhcpServerPicks
