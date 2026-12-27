import Http3Proofs.Effect.SettingPair

set_option autoImplicit false

/-! # Effect lemmas for `http3.ReadSettings` and `http3.Settings.parser`

Single owning `Effect` module for `http3.ReadSettings.{full, byte,
advance_byte, end, next, reset}` and `http3.Settings.parser`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire
open Http3Rfc.Pair

namespace Http3Rfc.Settings

/-- One octet to the SETTINGS reader. -/
noncomputable abbrev setByte := http3.ReadSettings.Insts.Fictionet_codecParseBytewise.byte

theorem full_open (s : http3.ReadSettings) (hd : s.done = false) (ho : s.out = none) :
    http3.ReadSettings.Insts.Fictionet_codecParseBytewise.full s = ok false := by
  simp [http3.ReadSettings.Insts.Fictionet_codecParseBytewise.full, hd, ho,
    core.option.Option.is_some]

theorem byte_done (s : http3.ReadSettings) (hd : s.done = true) (b : U8) :
    setByte s b = ok s := by
  simp [setByte, http3.ReadSettings.Insts.Fictionet_codecParseBytewise.byte,
    http3.ReadSettings.Insts.Fictionet_codecParseBytewise.full, hd]

theorem readSettings_next_eq (s : http3.ReadSettings) :
    http3.ReadSettings.Insts.Fictionet_codecParseParseSettingsError.next s =
      ok (s.out, { s with out := none }) := by
  simp [http3.ReadSettings.Insts.Fictionet_codecParseParseSettingsError.next]

theorem clear_pair (s : http3.ReadPair http3.Setting) (h : s.out = none) :
    { s with out := none } = s := by
  cases s; simp_all

theorem anyM_eq (x : U64) (l : List U64) :
    List.anyM (core.cmp.PartialEqU64.eq x) l = ok (decide (x ∈ l)) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    by_cases h : x = y
    · subst h
      simp [List.anyM]
      rfl
    · simp [List.anyM, h, ih]

theorem contains_eq (s : Slice U64) (x : U64) :
    core.slice.Slice.contains core.cmp.PartialEqU64 s x = ok (decide (x ∈ s.val)) :=
  anyM_eq x s.val

theorem not_gt (u : Usize) (h : u.val ≤ 2048) : ¬ u > 2048#usize := by scalar_tac

/-- An octet whose parameter is not yet whole. -/
theorem adv_none (s : http3.ReadSettings) (c : U8) (u : Usize)
    (hu : Usize.checked_add s.used 1#usize = some u) (hle : u.val ≤ 2048)
    (rp : http3.ReadPair http3.Setting) (hrp : pairByte SPI s.entry c = ok rp)
    (hout : rp.out = none) (hd : s.done = false) (ho : s.out = none) :
    setByte s c = ok { s with entry := rp, used := u } := by
  simp only [setByte, http3.ReadSettings.Insts.Fictionet_codecParseBytewise.byte,
    full_open s hd ho, Bool.false_eq_true, ↓reduceIte, bind_ok, http3.ReadSettings.advance_byte,
    lift, hu, max_bytes, not_gt u hle]
  simp only [pairByte] at hrp
  simp only [hrp, bind_ok]
  rw [Pair.next_eq]
  simp only [bind_ok, uncurry_apply_pair, hout]
  rw [found_none]
  simp only [bind_ok, Library.result_branch_ok, clear_pair rp hout, uncurry_apply_pair]

/-- An octet the parameter reader refuses. -/
theorem adv_err (s : http3.ReadSettings) (c : U8) (u : Usize)
    (hu : Usize.checked_add s.used 1#usize = some u) (hle : u.val ≤ 2048)
    (rp : http3.ReadPair http3.Setting) (hrp : pairByte SPI s.entry c = ok rp)
    (err : http3.Error) (hout : rp.out = some (.Err err)) (hd : s.done = false)
    (ho : s.out = none) :
    setByte s c = ok { s with entry := { rp with out := none }, used := u, done := true, out := some (.Err err) } := by
  simp only [setByte, http3.ReadSettings.Insts.Fictionet_codecParseBytewise.byte,
    full_open s hd ho, Bool.false_eq_true, ↓reduceIte, bind_ok, http3.ReadSettings.advance_byte,
    lift, hu, max_bytes, not_gt u hle]
  simp only [pairByte] at hrp
  simp only [hrp, bind_ok]
  rw [Pair.next_eq]
  simp only [bind_ok, uncurry_apply_pair, hout]
  rw [found_err]
  simp only [bind_ok, Library.result_branch_err, Library.result_residual_same, uncurry_apply_pair]

theorem set_opt_some {α : Type} : ∀ (l : List α) (i : Nat) (x : α),
    List.set_opt l i (some x) = l.set i x := by
  intro l
  induction l with
  | nil => intro i x; simp [List.set_opt]
  | cons y l ih =>
    intro i x
    cases i with
    | zero => simp [List.set_opt]
    | succ i => simp [List.set_opt, ih]

theorem set_opt_none {α : Type} : ∀ (l : List α) (i : Nat), List.set_opt l i none = l := by
  intro l
  induction l with
  | nil => intro i; simp [List.set_opt]
  | cons y l ih =>
    intro i
    cases i with
    | zero => simp [List.set_opt]
    | succ i => simp [List.set_opt, ih]

theorem ids_back_none (ids : Std.Array U64 128#usize) (n : Usize) (h : ids.val.length ≤ Usize.max) :
    Std.Array.from_slice ids (Slice.set_opt (Slice.from ids.val h) n none) = ids := by
  apply Std.Array.ext
  rw [Std.Array.from_slice_val _ _ (by simp [Slice.set_opt_val_eq, set_opt_none]),
    Slice.set_opt_val_eq, Slice.from_val, set_opt_none]

theorem take_slice (l : List U64) (hl : l.length ≤ Usize.max) (n : Usize)
    (hn : n.val ≤ l.length) :
    ∃ sl : Slice U64, core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U64)
      (Slice.from l hl) { «end» := n } = ok (some sl) ∧ sl.val = l.take n.val := by
  refine ⟨Slice.from (l.take n.val) (by simp; omega), ?_, by simp⟩
  simp only [core.slice.Slice.get, core.slice.index.SliceIndexRangeToUsizeSlice.get,
    Slice.length, Slice.from_val, hn, ↓reduceIte, List.slice_zero_j]

theorem ids_bound (s : http3.ReadSettings) : s.ids.val.length ≤ Usize.max := by
  have := usize_big; simp; omega

/-- A whole parameter whose identifier was read before. -/
theorem adv_dup (s : http3.ReadSettings) (c : U8) (u : Usize)
    (hu : Usize.checked_add s.used 1#usize = some u) (hle : u.val ≤ 2048)
    (rp : http3.ReadPair http3.Setting) (hrp : pairByte SPI s.entry c = ok rp)
    (t : http3.Setting) (hout : rp.out = some (.Ok (.Last t))) (hd : s.done = false)
    (ho : s.out = none) (hc : s.count.val ≤ 128)
    (hdup : t.id.value ∈ s.ids.val.take s.count.val) :
    setByte s c = ok { s with entry := { rp with out := none }, used := u, done := true, out := some (.Err (.DuplicateSetting t.id.value)) } := by
  obtain ⟨sl, hsl, hslv⟩ := take_slice s.ids.val (ids_bound s) s.count (by simp; omega)
  simp only [setByte, http3.ReadSettings.Insts.Fictionet_codecParseBytewise.byte,
    full_open s hd ho, Bool.false_eq_true, ↓reduceIte, bind_ok, http3.ReadSettings.advance_byte,
    lift, hu, max_bytes, not_gt u hle]
  simp only [pairByte] at hrp
  simp only [hrp, bind_ok]
  rw [Pair.next_eq]
  simp only [bind_ok, uncurry_apply_pair, hout]
  rw [found_last]
  simp only [bind_ok, Library.result_branch_ok, Array.to_slice, hsl, core.option.Option.ok_or,
    contains_eq, hslv, hdup, decide_true, ↓reduceIte, uncurry_apply_pair]

/-- A whole new parameter when the identifier table is full. -/
theorem adv_full (s : http3.ReadSettings) (c : U8) (u : Usize)
    (hu : Usize.checked_add s.used 1#usize = some u) (hle : u.val ≤ 2048)
    (rp : http3.ReadPair http3.Setting) (hrp : pairByte SPI s.entry c = ok rp)
    (t : http3.Setting) (hout : rp.out = some (.Ok (.Last t))) (hd : s.done = false)
    (ho : s.out = none) (h128 : s.count.val = 128)
    (hdup : t.id.value ∉ s.ids.val.take s.count.val) :
    setByte s c = ok { s with entry := { rp with out := none }, used := u, done := true, out := some (.Err .Limit) } := by
  obtain ⟨sl, hsl, hslv⟩ := take_slice s.ids.val (ids_bound s) s.count (by simp; omega)
  simp only [setByte, http3.ReadSettings.Insts.Fictionet_codecParseBytewise.byte,
    full_open s hd ho, Bool.false_eq_true, ↓reduceIte, bind_ok, http3.ReadSettings.advance_byte,
    lift, hu, max_bytes, not_gt u hle]
  simp only [pairByte] at hrp
  simp only [hrp, bind_ok]
  rw [Pair.next_eq]
  simp only [bind_ok, uncurry_apply_pair, hout]
  rw [found_last]
  simp only [bind_ok, Library.result_branch_ok, Array.to_slice, hsl, core.option.Option.ok_or,
    contains_eq, hslv, hdup, decide_false, Bool.false_eq_true, ↓reduceIte, Array.to_slice_mut,
    core.slice.Slice.get_mut, core.slice.index.Usize.get_mut]
  have hnone : (Slice.from s.ids.val (ids_bound s))[s.count]? = none := by
    rw [Slice.getElem?_Usize_eq, Slice.from_val]
    simp; omega
  simp only [hnone, bind_ok, uncurry_apply_pair, ids_back_none]

/-- Result of keeping a new setting parameter in `ReadSettings`. -/
structure AdvKeepResult (s : http3.ReadSettings) (c : U8) (u : Usize) (t : http3.Setting) where
  n : Usize
  ids : Std.Array U64 128#usize
  rp0 : http3.ReadPair http3.Setting
  n_eq : n.val = s.count.val + 1
  ids_eq : ids.val = s.ids.val.set s.count.val t.id.value
  rp0_first : PairFirst rp0 []
  byte_eq : setByte s c = ok { s with entry := rp0, ids := ids, count := n, used := u, boundary := u }

/-- A whole new parameter with room for it: it is kept. -/
theorem adv_keep (s : http3.ReadSettings) (c : U8) (u : Usize)
    (hu : Usize.checked_add s.used 1#usize = some u) (hle : u.val ≤ 2048)
    (rp : http3.ReadPair http3.Setting) (hrp : pairByte SPI s.entry c = ok rp)
    (t : http3.Setting) (hout : rp.out = some (.Ok (.Last t))) (hd : s.done = false)
    (ho : s.out = none) (hlt : s.count.val < 128)
    (hdup : t.id.value ∉ s.ids.val.take s.count.val) :
    Nonempty (AdvKeepResult s c u t) := by
  obtain ⟨sl, hsl, hslv⟩ := take_slice s.ids.val (ids_bound s) s.count (by simp; omega)
  obtain ⟨n, hn, hnv⟩ := usize_succ s.count (by have := usize_big; omega)
  obtain ⟨rp0, hrp0, hf0⟩ := reset_first SPI { rp with out := none }
  have hsome : (Slice.from s.ids.val (ids_bound s))[s.count]? = some (s.ids.val[s.count.val]'(by simp; omega)) := by
    rw [Slice.getElem?_Usize_eq, Slice.from_val]
    simp
  exact ⟨{
    n := n
    ids := Std.Array.from_slice s.ids (Slice.set_opt (Slice.from s.ids.val (ids_bound s)) s.count (some t.id.value))
    rp0 := rp0
    n_eq := hnv
    ids_eq := by
      rw [Std.Array.from_slice_val _ _ (by simp [Slice.set_opt_val_eq]), Slice.set_opt_val_eq,
        Slice.from_val, set_opt_some]
    rp0_first := hf0
    byte_eq := by
      simp only [setByte, http3.ReadSettings.Insts.Fictionet_codecParseBytewise.byte,
        full_open s hd ho, Bool.false_eq_true, ↓reduceIte, bind_ok, http3.ReadSettings.advance_byte,
        lift, hu, max_bytes, not_gt u hle]
      simp only [pairByte] at hrp
      simp only [hrp, bind_ok]
      rw [Pair.next_eq]
      simp only [bind_ok, uncurry_apply_pair, hout]
      rw [found_last]
      simp only [bind_ok, Library.result_branch_ok, Array.to_slice, hsl, core.option.Option.ok_or,
        contains_eq, hslv, hdup, decide_false, Bool.false_eq_true, ↓reduceIte, Array.to_slice_mut,
        core.slice.Slice.get_mut, core.slice.index.Usize.get_mut, hsome, hn, hrp0, uncurry_apply_pair]
  }⟩

/-- One octet too many for the SETTINGS reader: refused. -/
theorem adv_limit (s : http3.ReadSettings) (c : U8) (hd : s.done = false) (ho : s.out = none)
    (hu : 2048 ≤ s.used.val) :
    ∃ e, setByte s c = ok { s with done := true, out := some (.Err e) } := by
  refine ⟨.Limit, ?_⟩
  have hc := Usize.checked_add_bv_spec s.used 1#usize
  rcases hcv : Usize.checked_add s.used 1#usize with _ | u
  · simp [setByte, http3.ReadSettings.Insts.Fictionet_codecParseBytewise.byte,
      full_open s hd ho, http3.ReadSettings.advance_byte, lift, hcv]
  · rw [hcv] at hc
    have hgt : 2048 < u.val := by have := hc.2.1; simp at this; omega
    simp [setByte, http3.ReadSettings.Insts.Fictionet_codecParseBytewise.byte,
      full_open s hd ho, http3.ReadSettings.advance_byte, lift, hcv, max_bytes, hgt]

theorem usize_bne (x y : Usize) : (x != y) = decide (x.val ≠ y.val) := by
  by_cases h : x.val = y.val
  · have := UScalar.eq_of_val_eq h
    subst this
    simp
  · have hne : x ≠ y := fun e => h (by rw [e])
    simp [hne, h]

theorem set_end_whole_eff (s : http3.ReadSettings) (hd : s.done = false)
    (hub : s.used.val = s.boundary.val) :
    http3.ReadSettings.Insts.Fictionet_codecParseParseSettingsError.end s =
      ok (.Ok (), { s with done := true, out := some (.Ok (.Last
        { http3.Settings.EMPTY with entries := { http3.SettingList.EMPTY with
          span := { fictionet_codec.parse.Span.EMPTY with «end» := s.used },
          count := s.count } })) }) := by
  have hne : (s.used != s.boundary) = false := by
    rw [usize_bne, hub]; simp
  simp only [http3.ReadSettings.Insts.Fictionet_codecParseParseSettingsError.end, hd,
    Bool.false_eq_true, ↓reduceIte, hne, span_at_zero, bind_ok]
  rw [settingList_new_eq]
  simp only [bind_ok]

theorem set_end_cut_eff (s : http3.ReadSettings) (hd : s.done = false)
    (hub : s.used.val ≠ s.boundary.val) :
    http3.ReadSettings.Insts.Fictionet_codecParseParseSettingsError.end s =
      ok (.Err (.Shape .Cut), s) := by
  have hne : (s.used != s.boundary) = true := by
    rw [usize_bne]; simp [hub]
  simp only [http3.ReadSettings.Insts.Fictionet_codecParseParseSettingsError.end, hd,
    Bool.false_eq_true, ↓reduceIte, hne, core.convert.IntoFrom.into]
  rw [error_from_flaw]
  simp only [bind_ok]

theorem set_end_done_eff (s : http3.ReadSettings) (hd : s.done = true) :
    http3.ReadSettings.Insts.Fictionet_codecParseParseSettingsError.end s = ok (.Ok (), s) := by
  simp [http3.ReadSettings.Insts.Fictionet_codecParseParseSettingsError.end, hd]

/-- Fields of a fresh `ReadSettings` state from `Settings.parser` or `ReadSettings.reset`. -/
structure SettingsFresh (s : http3.ReadSettings) : Prop where
  entry_first : PairFirst s.entry []
  count_zero : s.count.val = 0
  used_zero : s.used.val = 0
  boundary_zero : s.boundary.val = 0
  done_false : s.done = false
  out_none : s.out = none

theorem settings_parser_eff : ∃ s, http3.Settings.parser = ok s ∧ SettingsFresh s := by
  obtain ⟨rp, hrp, hf⟩ := new_first SPI
  refine ⟨_, by unfold http3.Settings.parser; rw [setting_parser_eq, hrp, bind_ok],
    { entry_first := hf, count_zero := rfl, used_zero := rfl, boundary_zero := rfl,
      done_false := rfl, out_none := rfl }⟩

theorem settings_reset_eff (s : http3.ReadSettings) :
    ∃ s', http3.ReadSettings.Insts.Fictionet_codecParseParseSettingsError.reset s = ok s' ∧
      SettingsFresh s' := by
  obtain ⟨rp, hrp, hf⟩ := new_first SPI
  refine ⟨_, by
    unfold http3.ReadSettings.Insts.Fictionet_codecParseParseSettingsError.reset
    rw [setting_parser_eq, hrp, bind_ok],
    { entry_first := hf, count_zero := rfl, used_zero := rfl, boundary_zero := rfl,
      done_false := rfl, out_none := rfl }⟩

/-- `ReadSettings::reset` is `Settings::parser()` with the identifiers it was given. -/
theorem settings_reset_is_parser_eff (s : http3.ReadSettings) :
    http3.ReadSettings.Insts.Fictionet_codecParseParseSettingsError.reset s =
      (do
        let p ← http3.Settings.parser
        ok { p with ids := s.ids }) := by
  unfold http3.Settings.parser
    http3.ReadSettings.Insts.Fictionet_codecParseParseSettingsError.reset
  simp

end Http3Rfc.Settings
