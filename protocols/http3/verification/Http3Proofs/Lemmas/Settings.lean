import Http3Proofs.Lemmas.Pair
import Http3Proofs.Lemmas.SettingsSpec

set_option autoImplicit false

/-! # The SETTINGS payload reader (RFC 9114 sections 7.2.4 and 7.2.4.1)

`ReadSettings`, octet by octet, against `Http3Spec.settingsParams`.

`SetAt s ps e r`: the reader has read the complete parameters `ps`, which
the octets `e` encode (`SettingsEncoding`), none of them a reserved HTTP/2
identifier, `SETTINGS_ENABLE_CONNECT_PROTOCOL` above 1 or a repeat; its
identifier table holds their identifiers; `r` is the octets of the parameter
it is reading.

`set_step`: one octet keeps the reader reading, completes a parameter it
keeps, or refuses the payload; a refused payload is one the spec reads with
an error required or permitted, or one this reader keeps no room for
(`SettingsSpec.Bad`), whatever octets come after. `set_end`: at the end of
the payload, the reader gives the settings, or refuses a payload that ends
inside a parameter. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_quic fictionet_proto_http3 Wire
open Http3Rfc.Pair

namespace Http3Rfc.Settings

/-- The pair rules of a setting. -/
noncomputable abbrev SPI := http3.Setting.Insts.Fictionet_proto_http3Http3Pair

/-- One octet to the SETTINGS reader. -/
noncomputable abbrev setByte := http3.ReadSettings.Insts.Fictionet_codecParseBytewise.byte

theorem reserved_iff (n : Nat) : Http3Spec.isReservedH2Setting n = true ↔ 2 ≤ n ∧ n ≤ 5 := by
  simp only [Http3Spec.isReservedH2Setting, Bool.or_eq_true, beq_iff_eq]
  omega

theorem setting_first (x : quic.varint.VarInt) :
    SPI.first x = ok (if Http3Spec.isReservedH2Setting x.value.val then
      .Err (.Http2Setting x.value) else .Ok ()) := by
  simp only [http3.Setting.Insts.Fictionet_proto_http3Http3Pair.first]
  by_cases h : Http3Spec.isReservedH2Setting x.value.val = true
  · obtain ⟨h1, h2⟩ := (reserved_iff _).mp h
    have h1' : 2#u64 ≤ x.value := by scalar_tac
    have h2' : x.value ≤ 5#u64 := by scalar_tac
    simp [h1', h2', h]
  · have h' := (not_congr (reserved_iff _)).mp h
    simp only [Bool.not_eq_true] at h
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : 2 ≤ x.value.val
    · have h1' : 2#u64 ≤ x.value := by scalar_tac
      have h2' : ¬ x.value ≤ 5#u64 := by scalar_tac
      simp [h1', h2']
    · have h1' : ¬ 2#u64 ≤ x.value := by scalar_tac
      simp [h1']

theorem setting_second (x y : quic.varint.VarInt) :
    SPI.second x y = ok (if x.value.val = 8 ∧ 1 < y.value.val then .Err .SettingValue
      else .Ok ()) := by
  simp only [http3.Setting.Insts.Fictionet_proto_http3Http3Pair.second,
    http3.setting.ENABLE_CONNECT_PROTOCOL]
  by_cases h8 : x.value.val = 8
  · have : x.value = 8#u64 := UScalar.eq_of_val_eq h8
    by_cases h1 : 1 < y.value.val
    · have h1' : ¬ y.value ≤ 1#u64 := by scalar_tac
      simp [this, h1', h1]
    · have h1' : y.value ≤ 1#u64 := by scalar_tac
      simp [this, h1', h1]
  · have : x.value ≠ 8#u64 := fun e => h8 (by rw [e]; rfl)
    simp [this, h8]

theorem setting_of (x y : quic.varint.VarInt) : SPI.of x y = ok ⟨x, y⟩ := rfl

theorem first_total (x : quic.varint.VarInt) : ∃ r, SPI.first x = ok r := ⟨_, setting_first x⟩
theorem second_total (x y : quic.varint.VarInt) : ∃ r, SPI.second x y = ok r :=
  ⟨_, setting_second x y⟩
theorem of_total (x y : quic.varint.VarInt) : ∃ t, SPI.of x y = ok t := ⟨_, setting_of x y⟩

theorem max_bytes : http3.MAX_SETTINGS_BYTES = ok 2048#usize := by
  unfold http3.MAX_SETTINGS_BYTES http3.MAX_SETTINGS
  obtain ⟨z, hz, hzv⟩ := Library.ok_of_spec (Usize.mul_spec (x := 128#usize) (y := 16#usize)
    (by have := usize_big; scalar_tac))
  rw [hz]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [hzv]
  rfl

/-- Where the reader of the current parameter is. -/
def EntryAt (s : http3.ReadPair http3.Setting) (r : List U8) : Prop :=
  PairFirst s r ∨ ∃ x a q, r = a ++ q ∧ SPI.first x = ok (.Ok ()) ∧ PairSecond s x a q

/-- The reader has read the parameters `ps`, from the octets `e`, and is
reading the octets `r` of the next one. -/
structure SetAt (s : http3.ReadSettings) (ps : List Http3Spec.Setting) (e r : List U8) :
    Prop where
  enc : Http3Spec.SettingsEncoding ps (octs e)
  valid : ∀ st ∈ ps, Http3Spec.isReservedH2Setting st.id = false ∧ ¬ (st.id = 8 ∧ 1 < st.value)
  nodup : (ps.map Http3Spec.Setting.id).Nodup
  count : s.count.val = ps.length
  cnt_le : ps.length ≤ 128
  ids : (s.ids.val.take ps.length).map UScalar.val = ps.map Http3Spec.Setting.id
  used : s.used.val = e.length + r.length
  boundary : s.boundary.val = e.length
  entry : EntryAt s.entry r
  done : s.done = false
  out : s.out = none

/-- After one more octet `c`. -/
def SetNext (s : http3.ReadSettings) (ps : List Http3Spec.Setting) (e r : List U8) (c : U8) :
    Prop :=
  SetAt s ps e (r ++ [c]) ∨
  (∃ st, SetAt s (ps ++ [st]) (e ++ r ++ [c]) []) ∨
  (s.done = true ∧ (∃ err, s.out = some (.Err err)) ∧
    ∀ more, SettingsSpec.Bad (octs (e ++ r ++ [c] ++ more)))

theorem full_open (s : http3.ReadSettings) (hd : s.done = false) (ho : s.out = none) :
    http3.ReadSettings.Insts.Fictionet_codecParseBytewise.full s = ok false := by
  simp [http3.ReadSettings.Insts.Fictionet_codecParseBytewise.full, hd, ho,
    core.option.Option.is_some]

theorem byte_done (s : http3.ReadSettings) (hd : s.done = true) (b : U8) :
    setByte s b = ok s := by
  simp [setByte, http3.ReadSettings.Insts.Fictionet_codecParseBytewise.byte,
    http3.ReadSettings.Insts.Fictionet_codecParseBytewise.full, hd]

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
  simp only [hrp, bind_ok, Pair.next_eq, hout, found_none, Library.result_branch_ok,
    uncurry_apply_pair, clear_pair rp hout]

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
  simp only [hrp, bind_ok, Pair.next_eq, hout, found_err, Library.result_branch_err,
    uncurry_apply_pair, Library.result_residual_same]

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
  simp only [hrp, bind_ok, Pair.next_eq, hout, found_last, Library.result_branch_ok,
    uncurry_apply_pair, Array.to_slice, hsl, core.option.Option.ok_or, contains_eq, hslv, hdup,
    decide_true, ↓reduceIte]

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
  simp only [hrp, bind_ok, Pair.next_eq, hout, found_last, Library.result_branch_ok,
    uncurry_apply_pair, Array.to_slice, hsl, core.option.Option.ok_or, contains_eq, hslv, hdup,
    decide_false, Bool.false_eq_true, ↓reduceIte, Array.to_slice_mut, core.slice.Slice.get_mut,
    core.slice.index.Usize.get_mut]
  have hnone : (Slice.from s.ids.val (ids_bound s))[s.count]? = none := by
    rw [Slice.getElem?_Usize_eq, Slice.from_val]
    simp; omega
  simp only [hnone, bind_ok, uncurry_apply_pair, ids_back_none]

/-- A whole new parameter with room for it: it is kept. -/
theorem adv_keep (s : http3.ReadSettings) (c : U8) (u : Usize)
    (hu : Usize.checked_add s.used 1#usize = some u) (hle : u.val ≤ 2048)
    (rp : http3.ReadPair http3.Setting) (hrp : pairByte SPI s.entry c = ok rp)
    (t : http3.Setting) (hout : rp.out = some (.Ok (.Last t))) (hd : s.done = false)
    (ho : s.out = none) (hlt : s.count.val < 128)
    (hdup : t.id.value ∉ s.ids.val.take s.count.val) :
    ∃ (n : Usize) (ids : Std.Array U64 128#usize) (rp0 : http3.ReadPair http3.Setting),
      n.val = s.count.val + 1 ∧ ids.val = s.ids.val.set s.count.val t.id.value ∧
      PairFirst rp0 [] ∧
      setByte s c = ok { s with entry := rp0, ids := ids, count := n, used := u, boundary := u } := by
  obtain ⟨sl, hsl, hslv⟩ := take_slice s.ids.val (ids_bound s) s.count (by simp; omega)
  obtain ⟨n, hn, hnv⟩ := usize_succ s.count (by have := usize_big; omega)
  obtain ⟨rp0, hrp0, hf0⟩ := reset_first SPI { rp with out := none }
  have hsome : (Slice.from s.ids.val (ids_bound s))[s.count]? = some (s.ids.val[s.count.val]'(by simp; omega)) := by
    rw [Slice.getElem?_Usize_eq, Slice.from_val]
    simp
  refine ⟨n, Std.Array.from_slice s.ids (Slice.set_opt (Slice.from s.ids.val (ids_bound s)) s.count (some t.id.value)),
    rp0, hnv, ?_, hf0, ?_⟩
  · rw [Std.Array.from_slice_val _ _ (by simp [Slice.set_opt_val_eq]), Slice.set_opt_val_eq,
      Slice.from_val, set_opt_some]
  · simp only [setByte, http3.ReadSettings.Insts.Fictionet_codecParseBytewise.byte,
      full_open s hd ho, Bool.false_eq_true, ↓reduceIte, bind_ok, http3.ReadSettings.advance_byte,
      lift, hu, max_bytes, not_gt u hle]
    simp only [pairByte] at hrp
    simp only [hrp, bind_ok, Pair.next_eq, hout, found_last, Library.result_branch_ok,
      uncurry_apply_pair, Array.to_slice, hsl, core.option.Option.ok_or, contains_eq, hslv, hdup,
      decide_false, Bool.false_eq_true, ↓reduceIte, Array.to_slice_mut, core.slice.Slice.get_mut,
      core.slice.index.Usize.get_mut, hsome, hn,
      Library.result_branch_ok, hrp0]

open Http3Spec in
/-- The parameters of a payload that starts with the parameters `ps` and then
one more, `x` and `y`. -/
theorem params_with (ps : List Http3Spec.Setting) (e a b more : List U8)
    (henc : SettingsEncoding ps (octs e)) (x y : Nat)
    (ha : Wire.Varint.decode (octs a) = some (x, [])) (hb : Wire.Varint.decode (octs b) = some (y, [])) :
    settingsParams (octs (e ++ a ++ b ++ more)) =
      (ps ++ ⟨x, y⟩ :: (settingsParams (octs more)).1, (settingsParams (octs more)).2) := by
  have h1 := SettingsSpec.params_prefix henc (octs a ++ octs b ++ octs more)
  have h2 := SettingsSpec.params_entry (octs a) (octs b) (octs more) x y ha hb
  simp only [octs_append, List.append_assoc] at h1 h2 ⊢
  rw [h1, h2]

theorem mem_ids (s : http3.ReadSettings) (ps : List Http3Spec.Setting)
    (hids : (s.ids.val.take ps.length).map UScalar.val = ps.map Http3Spec.Setting.id)
    (hc : s.count.val = ps.length) (v : U64) :
    v ∈ s.ids.val.take s.count.val ↔ v.val ∈ ps.map Http3Spec.Setting.id := by
  rw [hc, ← hids]
  constructor
  · intro h; exact List.mem_map_of_mem h
  · intro h
    obtain ⟨w, hw, hwv⟩ := List.mem_map.mp h
    have : w = v := UScalar.eq_of_val_eq hwv
    rw [← this]; exact hw

/-- One octet to the SETTINGS reader. -/
theorem set_step (s : http3.ReadSettings) (ps : List Http3Spec.Setting) (e r : List U8)
    (hs : SetAt s ps e r) (hroom : e.length + r.length < 2048) (c : U8) :
    ∃ s', setByte s c = ok s' ∧ SetNext s' ps e r c := by
  obtain ⟨u, hu, huv⟩ := usize_succ s.used (by have := usize_big; rw [hs.used]; omega)
  have hle : u.val ≤ 2048 := by rw [huv, hs.used]; omega
  have huv' : u.val = e.length + (r ++ [c]).length := by simp [huv, hs.used]; omega
  rcases hs.entry with hA | ⟨x, a, q, hr, hfx, hB⟩
  · obtain ⟨rp, hrp, hn⟩ := first_step SPI s.entry r hA c first_total
    rcases hn with hA1 | ⟨x, hdec, hw, ⟨hfx, hB1⟩ | ⟨err, hfx, hd, hout⟩⟩
    · exact ⟨_, adv_none s c u hu hle rp hrp hA1.out hs.done hs.out, Or.inl ⟨hs.enc, hs.valid,
        hs.nodup, hs.count, hs.cnt_le, hs.ids, huv', hs.boundary, Or.inl hA1, hs.done, hs.out⟩⟩
    · exact ⟨_, adv_none s c u hu hle rp hrp hB1.out hs.done hs.out, Or.inl ⟨hs.enc, hs.valid,
        hs.nodup, hs.count, hs.cnt_le, hs.ids, huv', hs.boundary,
        Or.inr ⟨x, r ++ [c], [], by simp, hfx, hB1⟩, hs.done, hs.out⟩⟩
    · refine ⟨_, adv_err s c u hu hle rp hrp err hout hs.done hs.out, Or.inr (Or.inr ⟨rfl, ⟨err, rfl⟩,
        fun more => ?_⟩)⟩
      have hres : Http3Spec.isReservedH2Setting x.value.val = true := by
        rw [setting_first] at hfx
        by_contra hn
        simp [hn] at hfx
      have h1 := SettingsSpec.params_prefix hs.enc (octs (r ++ [c]) ++ octs more)
      simp only [← octs_append, ← List.append_assoc] at h1
      unfold SettingsSpec.Bad
      rw [h1]
      rcases SettingsSpec.params_after_id (octs (r ++ [c])) (octs more) x.value.val hdec with
        hok | ⟨v, rest, hq⟩
      · left
        simp only [octs_append] at hok ⊢
        exact hok
      · right; left
        simp only [octs_append] at hq ⊢
        rw [hq]
        simp [hres]
  · obtain ⟨rp, hrp, hn⟩ := second_step SPI s.entry x a q hB c second_total of_total
    rcases hn with hB1 | ⟨y, hdec, hw, hd, hused, ⟨hsy, t, ht, hout⟩ | ⟨err, hsy, hout⟩⟩
    · exact ⟨_, adv_none s c u hu hle rp hrp hB1.out hs.done hs.out, Or.inl ⟨hs.enc, hs.valid,
        hs.nodup, hs.count, hs.cnt_le, hs.ids, huv', hs.boundary,
        Or.inr ⟨x, a, q ++ [c], by simp [hr], hfx, hB1⟩, hs.done, hs.out⟩⟩
    · rw [setting_of, ok.injEq] at ht
      subst ht
      have hlist := fun more => params_with ps e a (q ++ [c]) more hs.enc x.value.val y.value.val
        hB.dec hdec
      have hrq : e ++ r ++ [c] = e ++ a ++ (q ++ [c]) := by simp [hr]
      have hx8 : ¬ (x.value.val = 8 ∧ 1 < y.value.val) := by
        rw [setting_second] at hsy
        by_contra hn
        simp [hn] at hsy
      have hxr : Http3Spec.isReservedH2Setting x.value.val = false := by
        rw [setting_first] at hfx
        by_contra hn
        simp only [Bool.not_eq_false] at hn
        simp [hn] at hfx
      by_cases hdup : x.value ∈ s.ids.val.take s.count.val
      · have hcle : s.count.val ≤ 128 := by have h1 := hs.cnt_le; have h2 := hs.count; omega
        refine ⟨_, adv_dup s c u hu hle rp hrp ⟨x, y⟩ hout hs.done hs.out hcle hdup,
          Or.inr (Or.inr ⟨rfl, ⟨_, rfl⟩, fun more => ?_⟩)⟩
        unfold SettingsSpec.Bad
        rw [hrq, hlist more]
        right; right; left
        rw [SettingsSpec.hasDup_iff]
        have hm := (mem_ids s ps hs.ids hs.count x.value).mp hdup
        simp only [List.map_append, List.map_cons]
        intro hnd
        have := (List.nodup_append.mp hnd).2.2
        exact this _ hm _ List.mem_cons_self rfl
      · by_cases h128 : s.count.val = 128
        · refine ⟨_, adv_full s c u hu hle rp hrp ⟨x, y⟩ hout hs.done hs.out h128 hdup,
            Or.inr (Or.inr ⟨rfl, ⟨_, rfl⟩, fun more => ?_⟩)⟩
          unfold SettingsSpec.Bad
          rw [hrq, hlist more]
          right; right; right; left
          simp only [List.length_append, List.length_cons]
          rw [← hs.count, h128]
          omega
        · have hlt : s.count.val < 128 := by have := hs.cnt_le; rw [← hs.count] at this; omega
          obtain ⟨n, ids, rp0, hnv, hids, hf0, hbyte⟩ :=
            adv_keep s c u hu hle rp hrp ⟨x, y⟩ hout hs.done hs.out hlt hdup
          refine ⟨_, hbyte, Or.inr (Or.inl ⟨⟨x.value.val, y.value.val⟩, ?_⟩)⟩
          obtain ⟨ca, hca, enca⟩ := Wire.Varint.decode_encodes hB.dec
          obtain ⟨cb, hcb, encb⟩ := Wire.Varint.decode_encodes hdec
          simp only [List.append_nil] at hca hcb
          have hm : x.value.val ∉ ps.map Http3Spec.Setting.id :=
            fun h => hdup ((mem_ids s ps hs.ids hs.count x.value).mpr h)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inl hf0, hs.done, hs.out⟩
          · rw [hrq, octs_append, octs_append, hca, hcb, List.append_assoc]
            exact SettingsSpec.encoding_snoc hs.enc ca cb ⟨x.value.val, y.value.val⟩ enca encb
          · intro st hst
            rcases List.mem_append.mp hst with h | h
            · exact hs.valid st h
            · simp only [List.mem_singleton] at h
              subst h
              exact ⟨hxr, hx8⟩
          · simp only [List.map_append, List.map_cons, List.map_nil]
            exact List.nodup_append.mpr ⟨hs.nodup, List.nodup_singleton _,
              fun a ha b hb => by simp at hb; subst hb; intro e; subst e; exact hm ha⟩
          · simp [hnv, hs.count]
          · simp; rw [← hs.count]; omega
          · rw [hids, List.length_append, List.length_singleton, ← hs.count,
              Library.take_set_succ _ _ _ (by simp; omega), List.map_append, hs.count, hs.ids]
            simp
          · simp [huv, hs.used]; omega
          · simp [huv, hs.used]; omega
    · refine ⟨_, adv_err s c u hu hle rp hrp err hout hs.done hs.out, Or.inr (Or.inr ⟨rfl, ⟨err, rfl⟩,
        fun more => ?_⟩)⟩
      have hx8 : x.value.val = 8 ∧ 1 < y.value.val := by
        rw [setting_second] at hsy
        by_contra hn
        simp [hn] at hsy
      have hrq : e ++ r ++ [c] = e ++ a ++ (q ++ [c]) := by simp [hr]
      unfold SettingsSpec.Bad
      rw [hrq, params_with ps e a (q ++ [c]) more hs.enc x.value.val y.value.val hB.dec hdec]
      right; right; right; right
      exact ⟨⟨x.value.val, y.value.val⟩, by simp, hx8⟩

theorem usize_bne (x y : Usize) : (x != y) = decide (x.val ≠ y.val) := by
  by_cases h : x.val = y.val
  · have := UScalar.eq_of_val_eq h
    subst this
    simp
  · have hne : x ≠ y := fun e => h (by rw [e])
    simp [hne, h]

/-- The end of a payload that ends after a whole parameter: the settings,
spanning all the payload's octets, with the count of its parameters. -/
theorem set_end_whole (s : http3.ReadSettings) (ps : List Http3Spec.Setting) (e : List U8)
    (hs : SetAt s ps e []) :
    http3.ReadSettings.Insts.Fictionet_codecParseParseSettingsError.end s =
      ok (.Ok (), { s with done := true, out := some (.Ok (.Last ⟨⟨⟨0#usize, s.used⟩, s.count⟩⟩)) }) ∧
    Http3Spec.settingsParams (octs e) = (ps, true) := by
  refine ⟨?_, Http3Spec.Properties.Wire.settingsParams_encoding hs.enc⟩
  have hub : (s.used != s.boundary) = false := by
    rw [usize_bne, hs.used, hs.boundary]; simp
  have hspan : http3.span_at 0#usize s.used = ok ⟨0#usize, s.used⟩ := by
    simp only [http3.span_at, lift, bind_ok]
    congr 2
    apply UScalar.eq_of_val_eq
    rw [core.num.Usize.saturating_add_val_eq, UScalar.max_USize_eq]
    have : (0#usize).val = 0 := rfl
    rw [this]
    have := s.used.hBounds
    simp only [zero_add]
    have : s.used.val ≤ Usize.max := by scalar_tac
    omega
  simp only [http3.ReadSettings.Insts.Fictionet_codecParseParseSettingsError.end, hs.done,
    Bool.false_eq_true, ↓reduceIte, hub, hspan, bind_ok, http3.SettingList.new]

/-- The end of a payload that ends inside a parameter: refused, and the
spec reads no sequence of complete parameters. -/
theorem set_end_cut (s : http3.ReadSettings) (ps : List Http3Spec.Setting) (e r : List U8)
    (hs : SetAt s ps e r) (hr : r ≠ []) :
    http3.ReadSettings.Insts.Fictionet_codecParseParseSettingsError.end s =
      ok (.Err (.Shape .Cut), s) ∧
    (Http3Spec.settingsParams (octs (e ++ r))).2 = false := by
  constructor
  · have hub : (s.used != s.boundary) = true := by
      rw [usize_bne, hs.used, hs.boundary]
      have : r.length ≠ 0 := fun h => hr (List.eq_nil_of_length_eq_zero h)
      simp; omega
    simp only [http3.ReadSettings.Insts.Fictionet_codecParseParseSettingsError.end, hs.done,
      Bool.false_eq_true, ↓reduceIte, hub, core.convert.IntoFrom.into,
      http3.Error.Insts.CoreConvertFromFlaw.from, bind_ok]
  · rw [octs_append, SettingsSpec.params_prefix hs.enc]
    simp only
    rcases hs.entry with hA | ⟨x, a, q, hrq, -, hB⟩
    · have hne : octs r ≠ [] := by simp [hr]
      rw [SettingsSpec.params_cut_first (octs r) hne (intOn_short hA.int).1]
    · rw [hrq, octs_append, SettingsSpec.params_cut_second (octs a) (octs q) x.value.val hB.dec
        (intOn_short hB.int).1]

theorem parser_at : ∃ s, http3.Settings.parser = ok s ∧ SetAt s [] [] [] := by
  obtain ⟨rp, hrp, hf⟩ := new_first SPI
  refine ⟨_, by simp only [http3.Settings.parser, http3.Setting.parser, hrp, bind_ok]; rfl,
    ⟨.nil, by simp, by simp, rfl, by simp, by simp, rfl, rfl, Or.inl hf, rfl, rfl⟩⟩

theorem reset_at (s : http3.ReadSettings) :
    ∃ s', http3.ReadSettings.Insts.Fictionet_codecParseParseSettingsError.reset s = ok s' ∧
      SetAt s' [] [] [] := by
  obtain ⟨rp, hrp, hf⟩ := new_first SPI
  refine ⟨_, by simp only [http3.ReadSettings.Insts.Fictionet_codecParseParseSettingsError.reset,
      http3.Setting.parser, hrp, bind_ok]; rfl,
    ⟨.nil, by simp, by simp, rfl, by simp, by simp, rfl, rfl, Or.inl hf, rfl, rfl⟩⟩

end Http3Rfc.Settings

#print axioms Http3Rfc.Settings.set_step
#print axioms Http3Rfc.Settings.set_end_cut
