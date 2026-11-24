import DhcpEngineServerReplyCfg
import DhcpEngineServerTimes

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
  | .Inline len bytes => some (bytes.val.take len.val)

theorem oct_beq (a b : U8) : (oct a == oct b) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨DhcpServerReplyMsg.oct_inj, fun h => h ▸ rfl⟩

/-- `config::octets` of a span inside the arena. -/
theorem octets_spec (arena : Slice U8) (sp : server.config.Span) (h : SpanIn arena sp) :
    ∃ s, server.config.octets arena sp = ok s ∧ s.val = spanList arena.val sp := by
  unfold server.config.octets
  have hmax := slice_max arena
  unfold SpanIn at h
  obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec (Usize.add_spec (x := sp.start) (y := sp.length)
    (by omega))
  rw [hi, bind_ok]
  obtain ⟨s, hs, hsv⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := sp.start, «end» := i }
      arena (by change sp.start.val ≤ i.val; omega) (by change i.val ≤ arena.val.length; omega))
  refine ⟨s, hs, ?_⟩
  rw [hsv.1]
  simp only [List.slice, spanList, hiv]
  congr 1
  omega

theorem same_octets_loop_spec (a b : Slice U8) (hl : a.val.length = b.val.length) :
    ∀ n (i : Usize), a.val.length - i.val = n → i.val ≤ a.val.length →
      server.table.same_octets_loop a b i = ok (decide (a.val.drop i.val = b.val.drop i.val)) := by
  intro n
  induction n with
  | zero =>
    intro i hn hle
    rw [server.table.same_octets_loop]
    have hi : i.val = a.val.length := by omega
    simp only [not_lt_len i a (by omega), ↓reduceIte, Result.ok.injEq]
    rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
    simp
  | succ n ih =>
    intro i hn hle
    have hi : i.val < a.val.length := by omega
    have hib : i.val < b.val.length := by omega
    rw [server.table.same_octets_loop]
    simp only [lt_len i a hi, ↓reduceIte, DhcpEncode.slice_idx a i hi,
      DhcpEncode.slice_idx b i hib, bind_ok]
    have key : (a.val.drop i.val = b.val.drop i.val) ↔
        (a.val[i.val] = b.val[i.val] ∧ a.val.drop (i.val + 1) = b.val.drop (i.val + 1)) := by
      rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hib, List.cons.injEq]
    by_cases he : a.val[i.val] = b.val[i.val]
    · have hne : (a.val[i.val] != b.val[i.val]) = false := by simp [he]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨i4, hi4, hi4v⟩ := succ_ok i a.val.length hi (slice_max a)
      rw [hi4, bind_ok, ih i4 (by omega) (by omega), hi4v, Result.ok.injEq, decide_eq_decide]
      exact ⟨fun h => key.mpr ⟨he, h⟩, fun h => (key.mp h).2⟩
    · have hne : (a.val[i.val] != b.val[i.val]) = true := by simp [he]
      simp only [hne, ↓reduceIte, Result.ok.injEq]
      rw [eq_comm, decide_eq_false_iff_not]
      intro h; exact he (key.mp h).1

/-- `same_octets`: the two slices hold the same octets. -/
theorem same_octets_spec (a b : Slice U8) :
    server.table.same_octets a b = ok (decide (a.val = b.val)) := by
  unfold server.table.same_octets
  by_cases hl : a.val.length = b.val.length
  · have hlen : (Slice.len a != Slice.len b) = false := by
      simp only [bne_eq_false_iff_eq]
      apply UScalar.eq_of_val_eq; simpa using hl
    simp only [hlen, Bool.false_eq_true, ↓reduceIte]
    rw [same_octets_loop_spec a b hl _ 0#usize rfl (by simp)]
    simp
  · have hlen : (Slice.len a != Slice.len b) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h; apply hl; have := congrArg UScalar.val h; simpa using this
    simp only [hlen, ↓reduceIte, Result.ok.injEq]
    rw [eq_comm, decide_eq_false_iff_not]
    intro h; exact hl (by rw [h])

/-- `span_is_key`: the configured identity is the client's. -/
theorem span_is_key_spec (arena : Slice U8) (sp : server.config.KeySpan) (k : server.Key)
    (hin : SpanIn arena sp.octets) (hk : k.length.val ≤ 255) :
    server.table.span_is_key arena sp k = ok (keySpanOf arena.val sp == keyOf k) := by
  obtain ⟨s, hs, hsv⟩ := octets_spec arena sp.octets hin
  have hkl : k.octets.val.length = 255 := by simp
  obtain ⟨s1, hs1, hs1v⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := k.length }
      k.octets.to_slice (by change k.length.val ≤ k.octets.to_slice.val.length; simp; omega))
  have hs1t : s1.val = k.octets.val.take k.length.val := by
    rw [hs1v.1]; simp [List.slice, Array.to_slice]
  have hsame : ∀ (x : Result Bool), x = server.table.same_octets s s1 →
      x = ok (decide (spanList arena.val sp.octets = k.octets.val.take k.length.val)) := by
    intro x hx; rw [hx, same_octets_spec, hsv, hs1t]
  have hocts : ∀ l l' : List U8, (octs l = octs l') ↔ l = l' :=
    fun l l' => ⟨DhcpServerReplyMsg.octs_inj, fun h => h ▸ rfl⟩
  unfold server.table.span_is_key server.table.same_kind
  cases hsk : sp.kind <;> cases hkk : k.kind
  · simp only [bind_ok, ↓reduceIte, Bool.false_and, Bool.false_eq_true, hs,
      Array.index_SliceIndexRangeToUsizeSlice, hs1]
    rw [hsame _ rfl]
    simp only [keySpanOf, keyOf, hsk, hkk, spanOf, spanList]
    rw [Result.ok.injEq]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, Dhcp.ClientKey.clientId.injEq, hocts]
    exact decide_eq_true_iff
  · simp [keySpanOf, keyOf, hsk, hkk]
  · simp [keySpanOf, keyOf, hsk, hkk]
  · simp only [bind_ok, ↓reduceIte, Bool.true_and]
    by_cases hh : sp.htype = k.htype
    · have hne : (sp.htype != k.htype) = false := by simp [hh]
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hs, bind_ok,
        Array.index_SliceIndexRangeToUsizeSlice, hs1]
      rw [hsame _ rfl]
      simp only [keySpanOf, keyOf, hsk, hkk, spanOf, spanList, hh]
      rw [Result.ok.injEq]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, Dhcp.ClientKey.hw.injEq, true_and,
        hocts]
      exact decide_eq_true_iff
    · have hne : (sp.htype != k.htype) = true := by simp [hh]
      simp only [hne, ↓reduceIte]
      have : oct sp.htype ≠ oct k.htype := fun h => hh (DhcpServerReplyMsg.oct_inj h)
      simp [keySpanOf, keyOf, hsk, hkk, this]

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

/-- `pk` when it holds a value, else what `t` answers. -/
def orElse (pk : server.select.Pick) (t : Result server.select.Pick) : Result server.select.Pick :=
  match pk with
  | .Nothing => t
  | _ => ok pk

theorem subnet_loop_spec (ps : Slice server.config.Pool) (s : Slice server.config.SubnetParam)
    (pool : Usize) (code : U8) (hp : pool.val < ps.val.length) :
    ∀ n (i : Usize), s.val.length - i.val = n → i.val ≤ s.val.length →
      server.select.subnet_pick_loop ps s pool code i =
        orElse (firstPick (s.val.drop i.val) (fun r => r.pool == pool && r.code == code) (·.value))
          (server.select.pool_timer ps.val[pool.val] code) := by
  intro n
  induction n with
  | zero =>
    intro i hn hle
    rw [server.select.subnet_pick_loop]
    simp only [not_lt_len i s (by omega), ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega), firstPick_nil, DhcpEncode.slice_idx ps pool hp, bind_ok]
    rfl
  | succ n ih =>
    intro i hn hle
    have hi : i.val < s.val.length := by omega
    rw [server.select.subnet_pick_loop]
    simp only [lt_len i s hi, ↓reduceIte, DhcpEncode.slice_idx s i hi, bind_ok]
    rw [List.drop_eq_getElem_cons hi, firstPick_cons]
    by_cases hc : (s.val[i.val].pool == pool && s.val[i.val].code == code) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc
      simp [hc, orElse]
    · have hc' : ¬ (s.val[i.val].pool = pool ∧ s.val[i.val].code = code) := by
        simpa using hc
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc ⊢
      simp only [hc, ↓reduceIte]
      obtain ⟨i2, hi2, hi2v⟩ := succ_ok i s.val.length hi (slice_max s)
      rw [hi2, bind_ok, ih i2 (by omega) (by omega), hi2v]

/-- The pick of a configured timer `d`: its four octets. -/
theorem timer_some (c : server.config.Config) (prm : server.Params) (d : Duration) :
    ∃ pk, (do
        let a ← server.reply.duration_octets d
        ok (server.select.Pick.Inline 4#usize a)) = ok pk ∧
      (pk = .Nothing ∨ ∃ b, pk = .Inline 4#usize b) ∧
      (pickBytes c prm pk).map octs = some (durBytes d) := by
  obtain ⟨a, ha, hav⟩ := DhcpServerTimes.duration_octets_spec d
  refine ⟨.Inline 4#usize a, by rw [ha, bind_ok], Or.inr ⟨a, rfl⟩, ?_⟩
  have hl : a.val.length = 4 := a.property
  simp only [pickBytes, Option.map_some, Option.some.injEq]
  rw [List.take_of_length_le (by rw [hl]; rfl), hav]

/-- `pool_timer`: pool `p`'s T1 for 58 and T2 for 59 (`poolTimerOf`), as a
four-octet value it writes itself. -/
theorem pool_timer_spec (c : server.config.Config) (prm : server.Params) (p : server.config.Pool)
    (code : U8) :
    ∃ pk, server.select.pool_timer p code = ok pk ∧
      (pk = .Nothing ∨ ∃ b, pk = .Inline 4#usize b) ∧
      (pickBytes c prm pk).map octs =
        (if oct code = 58 then p.renewal_time.map durBytes
         else if oct code = 59 then p.rebinding_time.map durBytes else none) := by
  unfold server.select.pool_timer
  by_cases c58 : code = 58#u8
  · subst c58
    have h58 : oct 58#u8 = 58 := rfl
    simp only [↓reduceIte, bind_ok, h58]
    generalize p.renewal_time = t
    cases t with
    | none => exact ⟨_, rfl, Or.inl rfl, rfl⟩
    | some d => exact timer_some c prm d
  · have n58 : ¬ (oct code = 58) := fun h => c58 (DhcpServerReplyMsg.oct_inj (by rw [h]; rfl))
    by_cases c59 : code = 59#u8
    · subst c59
      have h59 : oct 59#u8 = 59 := rfl
      have h5958 : ¬ ((59#u8 : U8) = 58#u8) := by decide
      simp only [h5958, ↓reduceIte, h59, bind_ok]
      generalize p.rebinding_time = t
      cases t with
      | none => exact ⟨_, rfl, Or.inl rfl, rfl⟩
      | some d => exact timer_some c prm d
    · have n59 : ¬ (oct code = 59) := fun h => c59 (DhcpServerReplyMsg.oct_inj (by rw [h]; rfl))
      simp only [c58, c59, ↓reduceIte, n58, n59, bind_ok]
      exact ⟨_, rfl, Or.inl rfl, rfl⟩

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
