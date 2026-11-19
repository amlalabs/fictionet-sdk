import FictionetProtoHttp1
import Http1BridgeClass
import Http1BridgeSendValue

/-! # Bridge: `send.rs`, `media_type`

`send::media_type` against the reference `mediaTypeB` (RFC 9110 8.3.1, with
the parameters of 5.6.6): `Cursor::semi` reads ";" with the whitespace around
it, `Cursor::parameter` one `name "=" value`, and the loop of `media_type`
reads `parameters` as `scanParamsGo` does. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1ChunkLine (specByte specBytes specByte_eq_iff if_t if_f)

namespace Http1Bridge

/-! ## `semi` -/

/-- `Cursor::semi`: after whitespace, a ";" and the whitespace after it; the
cursor does not move when there is no ";". -/
theorem semi_spec (c : http1.send.Cursor) (bytes : Slice U8) (hc : c.at.val ≤ bytes.val.length) :
    ∃ b c', http1.send.Cursor.semi c bytes = ok (b, c') ∧
      (b = false → c' = c) ∧
      (b = true ↔ ∃ r, (sAt bytes c.at.val).dropWhile Http1Spec.isWsp = Http1Spec.bSemi :: r) ∧
      ∀ r, (sAt bytes c.at.val).dropWhile Http1Spec.isWsp = Http1Spec.bSemi :: r →
        c'.at.val ≤ bytes.val.length ∧ sAt bytes c'.at.val = r.dropWhile Http1Spec.isWsp := by
  have hmax := len_le_max bytes
  obtain ⟨j, hj, hjv⟩ := ws_spec c bytes
  have hjle : j.val ≤ bytes.val.length := by rw [hjv]; exact run_le bytes _ hc _
  have hsj : sAt bytes j.val = (sAt bytes c.at.val).dropWhile Http1Spec.isWsp := by
    rw [hjv, sAt_run]
  unfold http1.send.Cursor.semi
  rw [hj]
  simp only [bind_ok]
  by_cases hlt : j.val < bytes.val.length
  · rw [at_lt bytes j hlt]
    simp only [lift, bind_ok]
    have hs := sAt_cons bytes _ hlt
    rw [hsj] at hs
    generalize hx : bytes.val[j.val]'hlt = x at hs
    by_cases hsc : specByte x = Http1Spec.bSemi
    · have hn : ¬ ((UScalar.cast .U16 x : U16) != UScalar.cast .U16 59#u8) = true := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not]
        exact (lit16 _ _).mpr (by rw [hsc]; decide)
      rw [if_f hn]
      have hj1 : (core.num.Usize.wrapping_add j 1#usize).val = j.val + 1 :=
        wadd_val _ _ (by simp; omega)
      obtain ⟨j2, hj2, hj2v⟩ := ws_spec { «at» := core.num.Usize.wrapping_add j 1#usize } bytes
      simp only [hj1] at hj2v
      rw [hj2]
      simp only [bind_ok]
      refine ⟨true, _, rfl, by simp, ⟨fun _ => ⟨_, by rw [hs, hsc]⟩, fun _ => rfl⟩, ?_⟩
      intro r hr
      rw [hs, hsc] at hr
      simp only [List.cons.injEq, true_and] at hr
      refine ⟨?_, ?_⟩
      · rw [hj2v]; exact run_le bytes _ (by omega) _
      · rw [hj2v, sAt_run, hr]
    · have hn : ((UScalar.cast .U16 x : U16) != UScalar.cast .U16 59#u8) = true := by
        simp only [bne_iff_ne, ne_eq]
        exact fun h => hsc (by rw [(lit16 _ _).mp h]; decide)
      rw [if_t hn]
      refine ⟨false, c, rfl, fun _ => rfl, ⟨fun h => (by cases h), ?_⟩, ?_⟩
      · rintro ⟨r, hr⟩
        rw [hs] at hr
        simp only [List.cons.injEq] at hr
        exact absurd hr.1 hsc
      · intro r hr
        rw [hs] at hr
        simp only [List.cons.injEq] at hr
        exact absurd hr.1 hsc
  · have hge : bytes.val.length ≤ j.val := by omega
    rw [at_ge bytes j hge]
    simp only [lift, bind_ok]
    have hn : ((256#u16 : U16) != UScalar.cast .U16 59#u8) = true := by decide
    rw [if_t hn]
    have hnil : (sAt bytes c.at.val).dropWhile Http1Spec.isWsp = [] := by
      rw [← hsj]; exact sAt_ge bytes _ hge
    refine ⟨false, c, rfl, fun _ => rfl, ⟨fun h => (by cases h), ?_⟩, ?_⟩
    · rintro ⟨r, hr⟩
      rw [hnil] at hr
      cases hr
    · intro r hr
      rw [hnil] at hr
      cases hr

/-! ## `parameter` -/

/-- `parameter = name "=" value` at the front, as the sender writes it (no
whitespace around "="): what follows it. -/
def paramScan (s : Http1Spec.Bytes) : Option Http1Spec.Bytes :=
  if (s.takeWhile Http1Spec.isTchar).isEmpty then none
  else
    match s.dropWhile Http1Spec.isTchar with
    | z :: v => if z == Http1Spec.bEq then (Http1Spec.Ref.scanTokenOrQuoted v).map (·.2) else none
    | [] => none

/-- `Cursor::parameter` for a sender. -/
theorem parameter_spec (c : http1.send.Cursor) (bytes : Slice U8) (hc : c.at.val ≤ bytes.val.length) :
    ∃ good c', http1.send.Cursor.parameter c bytes false = ok (good, c') ∧
      good = (paramScan (sAt bytes c.at.val)).isSome ∧
      ∀ rest, paramScan (sAt bytes c.at.val) = some rest →
        c'.at.val ≤ bytes.val.length ∧ sAt bytes c'.at.val = rest := by
  have hmax := len_le_max bytes
  obtain ⟨e, he, hev⟩ := token_spec c bytes
  have hele : e.val ≤ bytes.val.length := by rw [hev]; exact run_le bytes _ hc _
  have hse : sAt bytes e.val = (sAt bytes c.at.val).dropWhile Http1Spec.isTchar := by
    rw [hev, sAt_run]
  have hpe : http1.send.Cursor.parameter c bytes false =
      if c.at = e then ok (false, { «at» := e })
      else
        Aeneas.Std.bind (if false = true then http1.send.Cursor.ws { «at» := e } bytes
          else ok { «at» := e }) (fun self2 =>
        Aeneas.Std.bind (http1.class.at bytes self2.at) (fun i =>
        Aeneas.Std.bind (lift (UScalar.cast .U16 61#u8)) (fun i1 =>
        if (i != i1) = true then ok (false, self2) else
        Aeneas.Std.bind (lift (core.num.Usize.wrapping_add self2.at 1#usize)) (fun i2 =>
        Aeneas.Std.bind (if false = true then http1.send.Cursor.ws { «at» := i2 } bytes
          else ok { «at» := i2 }) (fun self3 =>
        http1.send.Cursor.value self3 bytes))))) := by
    unfold http1.send.Cursor.parameter
    rw [he, bind_ok]
    exact rfl
  rw [hpe]
  by_cases hemp : ((sAt bytes c.at.val).takeWhile Http1Spec.isTchar).isEmpty = true
  · have hk : ((sAt bytes c.at.val).takeWhile Http1Spec.isTchar).length = 0 := by
      simpa using hemp
    have hee : c.at = e := UScalar.eq_of_val_eq (by omega)
    rw [if_t hee]
    have hp : paramScan (sAt bytes c.at.val) = none := by simp [paramScan, hemp]
    refine ⟨false, _, rfl, by rw [hp]; rfl, ?_⟩
    intro rest h
    rw [hp] at h
    cases h
  · have hk : ((sAt bytes c.at.val).takeWhile Http1Spec.isTchar).length ≠ 0 := by
      simpa using hemp
    have hee : ¬ c.at = e := fun h => hk (by rw [← h] at hev; omega)
    rw [if_f hee]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    have hpar : paramScan (sAt bytes c.at.val) =
        match (sAt bytes c.at.val).dropWhile Http1Spec.isTchar with
        | z :: v => if z == Http1Spec.bEq then
            (Http1Spec.Ref.scanTokenOrQuoted v).map (·.2) else none
        | [] => none := by
      simp only [paramScan, hemp, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : e.val < bytes.val.length
    · rw [at_lt bytes e hlt]
      simp only [lift, bind_ok]
      have hs := sAt_cons bytes _ hlt
      rw [hse] at hs
      generalize hx : bytes.val[e.val]'hlt = x at hs
      rw [hpar, hs]
      by_cases heq : specByte x = Http1Spec.bEq
      · have hn : ¬ ((UScalar.cast .U16 x : U16) != UScalar.cast .U16 61#u8) = true := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not]
          exact (lit16 _ _).mpr (by rw [heq]; decide)
        rw [if_f hn]
        have he1 : (core.num.Usize.wrapping_add e 1#usize).val = e.val + 1 :=
          wadd_val _ _ (by simp; omega)
        obtain ⟨good, c', hv, hgood, hrest⟩ :=
          value_spec { «at» := core.num.Usize.wrapping_add e 1#usize } bytes (by simp only [he1]; omega)
        simp only [he1] at hgood hrest
        rw [hv]
        refine ⟨good, c', rfl, ?_, ?_⟩
        · simp only [heq, beq_self_eq_true, ↓reduceIte, hgood]
          cases Http1Spec.Ref.scanTokenOrQuoted (sAt bytes (e.val + 1)) <;> rfl
        · intro rest h
          simp only [heq, beq_self_eq_true, ↓reduceIte] at h
          obtain ⟨⟨v, rest'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
          cases h2
          exact hrest v rest' h1
      · have hn : ((UScalar.cast .U16 x : U16) != UScalar.cast .U16 61#u8) = true := by
          simp only [bne_iff_ne, ne_eq]
          exact fun h => heq (by rw [(lit16 _ _).mp h]; decide)
        rw [if_t hn]
        have hne : (specByte x == Http1Spec.bEq) = false := by simp [heq]
        refine ⟨false, _, rfl, by simp [hne], ?_⟩
        intro rest h
        simp [hne] at h
    · have hge : bytes.val.length ≤ e.val := by omega
      rw [at_ge bytes e hge]
      simp only [lift, bind_ok]
      have hn : ((256#u16 : U16) != UScalar.cast .U16 61#u8) = true := by decide
      rw [if_t hn]
      have hnil : (sAt bytes c.at.val).dropWhile Http1Spec.isTchar = [] := by
        rw [← hse]; exact sAt_ge bytes _ hge
      rw [hpar, hnil]
      refine ⟨false, _, rfl, rfl, ?_⟩
      intro rest h
      cases h


/-! ## `parameters`, the reference side -/

theorem paramScan_length (u rest : Http1Spec.Bytes) (h : paramScan u = some rest) :
    rest.length < u.length := by
  unfold paramScan at h
  split at h
  · cases h
  · have hdl : (u.dropWhile Http1Spec.isTchar).length ≤ u.length :=
      List.IsSuffix.length_le (List.dropWhile_suffix _)
    cases hd : u.dropWhile Http1Spec.isTchar with
    | nil => rw [hd] at h; cases h
    | cons z v =>
      rw [hd] at h
      rw [hd] at hdl
      simp only at h
      split at h
      · obtain ⟨⟨w, rest'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
        simp only at h2
        subst h2
        obtain ⟨raw, hv, -, -⟩ := (Http1Spec.Ref.scanTokenOrQuoted_iff _ _ _).mp h1
        have : v.length = raw.length + rest'.length := by rw [hv, List.length_append]
        simp only [List.length_cons] at hdl
        omega
      · cases h

theorem spg_stop (n : Nat) (s : Http1Spec.Bytes)
    (h : ∀ r, s.dropWhile Http1Spec.isWsp ≠ Http1Spec.bSemi :: r) :
    Http1Spec.Ref.scanParamsGo (n + 1) s = some s := by
  conv_lhs => unfold Http1Spec.Ref.scanParamsGo
  cases hd : s.dropWhile Http1Spec.isWsp with
  | nil => rfl
  | cons x q =>
    have hx : (x == Http1Spec.bSemi) = false := by
      rw [beq_eq_false_iff_ne]
      intro hx
      exact h q (by rw [hd, hx])
    simp only [hx, Bool.false_eq_true, ↓reduceIte]

theorem spg_semi_nil (n : Nat) (s q : Http1Spec.Bytes)
    (h : s.dropWhile Http1Spec.isWsp = Http1Spec.bSemi :: q)
    (hu : q.dropWhile Http1Spec.isWsp = []) :
    Http1Spec.Ref.scanParamsGo (n + 1) s = some [] := by
  conv_lhs => unfold Http1Spec.Ref.scanParamsGo
  simp only [h, beq_self_eq_true, ↓reduceIte, hu]

theorem spg_nil (n : Nat) : Http1Spec.Ref.scanParamsGo (n + 1) [] = some [] := by
  conv_lhs => unfold Http1Spec.Ref.scanParamsGo
  rfl

theorem spg_semi_plain (n : Nat) (s q : Http1Spec.Bytes)
    (h : s.dropWhile Http1Spec.isWsp = Http1Spec.bSemi :: q)
    (hu : q.dropWhile Http1Spec.isWsp ≠ [])
    (hemp : ((q.dropWhile Http1Spec.isWsp).takeWhile Http1Spec.isTchar).isEmpty = true) :
    Http1Spec.Ref.scanParamsGo (n + 1) s = Http1Spec.Ref.scanParamsGo n (q.dropWhile Http1Spec.isWsp) := by
  conv_lhs => unfold Http1Spec.Ref.scanParamsGo
  simp only [h, beq_self_eq_true, ↓reduceIte]
  cases hd : q.dropWhile Http1Spec.isWsp with
  | nil => exact absurd hd hu
  | cons y r =>
    rw [hd] at hemp
    have hy : Http1Spec.isTchar y = false := by
      cases hy : Http1Spec.isTchar y with
      | false => rfl
      | true => simp [hy] at hemp
    simp only [hy, Bool.false_eq_true, ↓reduceIte]

theorem spg_semi_param (n : Nat) (s q : Http1Spec.Bytes)
    (h : s.dropWhile Http1Spec.isWsp = Http1Spec.bSemi :: q)
    (hemp : ¬ ((q.dropWhile Http1Spec.isWsp).takeWhile Http1Spec.isTchar).isEmpty = true) :
    Http1Spec.Ref.scanParamsGo (n + 1) s =
      (paramScan (q.dropWhile Http1Spec.isWsp)).bind (Http1Spec.Ref.scanParamsGo n) := by
  conv_lhs => unfold Http1Spec.Ref.scanParamsGo
  simp only [h, beq_self_eq_true, ↓reduceIte]
  unfold paramScan
  rw [if_f hemp]
  cases hd : q.dropWhile Http1Spec.isWsp with
  | nil => rw [hd] at hemp; simp at hemp
  | cons y r =>
    rw [hd] at hemp
    have hy : Http1Spec.isTchar y = true := by
      cases hy : Http1Spec.isTchar y with
      | true => rfl
      | false => simp [hy] at hemp
    simp only [hy, ↓reduceIte, List.dropWhile_cons]
    cases hr : r.dropWhile Http1Spec.isTchar with
    | nil => rfl
    | cons z v =>
      simp only
      cases hz : (z == Http1Spec.bEq) with
      | false => rfl
      | true =>
        simp only [↓reduceIte]
        cases Http1Spec.Ref.scanTokenOrQuoted v with
        | none => rfl
        | some p => rfl

/-! ## The loop of `media_type` -/

theorem semi_ok (c : http1.send.Cursor) (bytes : Slice U8) :
    ∃ b c', http1.send.Cursor.semi c bytes = ok (b, c') := by
  obtain ⟨j, hj, -⟩ := ws_spec c bytes
  obtain ⟨a, ha, -⟩ := at_spec bytes j
  unfold http1.send.Cursor.semi
  rw [hj]
  simp only [bind_ok, ha, lift]
  split
  · exact ⟨_, _, rfl⟩
  · obtain ⟨j2, hj2, -⟩ := ws_spec { «at» := core.num.Usize.wrapping_add j 1#usize } bytes
    rw [hj2, bind_ok]
    exact ⟨_, _, rfl⟩

theorem mt_loop_false (bytes : Slice U8) (c : http1.send.Cursor) :
    ∃ c', http1.send.media_type_loop bytes c false = ok (c', false) := by
  obtain ⟨b, c1, hs⟩ := semi_ok c bytes
  exact ⟨_, by rw [http1.send.media_type_loop, hs, bind_ok]; exact rfl⟩

/-- The loop reads `parameters` as `scanParamsGo` does, with enough fuel. -/
theorem mt_loop_spec (bytes : Slice U8) :
    ∀ (n : Nat) (c : http1.send.Cursor), c.at.val ≤ bytes.val.length →
      (sAt bytes c.at.val).length < n →
      ∃ c' v, http1.send.media_type_loop bytes c true = ok (c', v) ∧
        (v && decide (c'.at.val = bytes.val.length)) =
          (Http1Spec.Ref.scanParamsGo n (sAt bytes c.at.val) == some []) := by
  intro n
  induction n with
  | zero => intro c _ h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
  intro c hc hlen
  obtain ⟨b, c1, hs, hfalse, hiff, hrest⟩ := semi_spec c bytes hc
  cases b with
  | false =>
    have hc1 := hfalse rfl
    rw [hc1] at hs
    have hloop : http1.send.media_type_loop bytes c true = ok (c, true) := by
      rw [http1.send.media_type_loop, hs, bind_ok]
      exact rfl
    refine ⟨_, _, hloop, ?_⟩
    have hno : ∀ r, (sAt bytes c.at.val).dropWhile Http1Spec.isWsp ≠ Http1Spec.bSemi :: r :=
      fun r h => by
        have := hiff.mpr ⟨r, h⟩
        cases this
    rw [spg_stop n _ hno, Bool.true_and]
    have hend := at_end_iff bytes _ hc
    by_cases he : sAt bytes c.at.val = []
    · rw [he]
      simp [hend.mpr he]
    · have hne : ¬ c.at.val = bytes.val.length := fun h => he (hend.mp h)
      simp [hne, he]
  | true =>
    obtain ⟨r, hr⟩ := hiff.mp rfl
    obtain ⟨hc1, hs1⟩ := hrest r hr
    obtain ⟨e, he, hev⟩ := token_spec c1 bytes
    have hloop : http1.send.media_type_loop bytes c true =
        if (e != c1.at) then
          Aeneas.Std.bind (http1.send.Cursor.parameter c1 bytes false)
            (fun p => http1.send.media_type_loop bytes p.2 p.1)
        else http1.send.media_type_loop bytes c1 true := by
      have h0 : http1.send.media_type_loop bytes c true =
          Aeneas.Std.bind (http1.send.Cursor.token c1 bytes) (fun q =>
            if (q.1.end != q.1.start) = true then
              Aeneas.Std.bind (http1.send.Cursor.parameter c1 bytes false)
                (fun p => http1.send.media_type_loop bytes p.2 p.1)
            else http1.send.media_type_loop bytes c1 true) := by
        rw [http1.send.media_type_loop, hs, bind_ok]
        exact rfl
      simp only [h0, he, bind_ok]
    rw [hloop, bne_run e c1.at _ hev]
    have hlu : (r.dropWhile Http1Spec.isWsp).length < n := by
      have h1 : ((sAt bytes c.at.val).dropWhile Http1Spec.isWsp).length ≤
          (sAt bytes c.at.val).length := List.IsSuffix.length_le (List.dropWhile_suffix _)
      have h2 : (r.dropWhile Http1Spec.isWsp).length ≤ r.length :=
        List.IsSuffix.length_le (List.dropWhile_suffix _)
      rw [hr, List.length_cons] at h1
      omega
    rw [hs1] at hev ⊢
    by_cases hemp : ((r.dropWhile Http1Spec.isWsp).takeWhile Http1Spec.isTchar).isEmpty = true
    · have hk : ((r.dropWhile Http1Spec.isWsp).takeWhile Http1Spec.isTchar).length = 0 := by
        simpa using hemp
      simp only [hk, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨c', v, hl, hv⟩ := ih c1 hc1 (by rw [hs1]; exact hlu)
      refine ⟨c', v, hl, ?_⟩
      rw [hv, hs1]
      by_cases hu : r.dropWhile Http1Spec.isWsp = []
      · rw [spg_semi_nil n _ r hr hu, hu]
        rw [hu] at hlu
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hlu; omega⟩
        rw [spg_nil]
      · rw [spg_semi_plain n _ r hr hu hemp]
    · have hk : ((r.dropWhile Http1Spec.isWsp).takeWhile Http1Spec.isTchar).length ≠ 0 := by
        simpa using hemp
      simp only [hk, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      obtain ⟨good, c2, hp, hgood, hprest⟩ := parameter_spec c1 bytes hc1
      rw [hp]
      simp only [bind_ok]
      rw [spg_semi_param n _ r hr hemp]
      rw [hs1] at hgood hprest
      cases good with
      | false =>
        obtain ⟨c', hl⟩ := mt_loop_false bytes c2
        refine ⟨c', false, hl, ?_⟩
        have hn : paramScan (r.dropWhile Http1Spec.isWsp) = none := by
          cases hq : paramScan (r.dropWhile Http1Spec.isWsp) with
          | none => rfl
          | some _ => rw [hq] at hgood; cases hgood
        rw [hn]
        rfl
      | true =>
        obtain ⟨rest, hq⟩ : ∃ rest, paramScan (r.dropWhile Http1Spec.isWsp) = some rest := by
          cases hq : paramScan (r.dropWhile Http1Spec.isWsp) with
          | none => rw [hq] at hgood; cases hgood
          | some rest => exact ⟨rest, rfl⟩
        obtain ⟨hc2, hs2⟩ := hprest rest hq
        have hrl := paramScan_length _ _ hq
        obtain ⟨c', v, hl, hv⟩ := ih c2 hc2 (by rw [hs2]; omega)
        refine ⟨c', v, hl, ?_⟩
        rw [hv, hs2, hq]
        rfl

/-! ## `media_type` -/

theorem eq_len_iff (i : Usize) (s : Slice U8) : i = Slice.len s ↔ i.val = s.val.length := by
  constructor
  · intro h; rw [h]; simp [Slice.len]
  · intro h; apply UScalar.eq_of_val_eq; simp [Slice.len, h]

/-- `send::media_type`: `mediaTypeB` (RFC 9110 8.3.1 with the parameters of 5.6.6). -/
theorem media_type_spec (bytes : Slice U8) :
    http1.send.media_type bytes = ok (Http1Spec.Ref.mediaTypeB (sb bytes)) := by
  have hmax := len_le_max bytes
  have hsb : sb bytes = sAt bytes 0 := by simp [sAt]
  rw [hsb]
  have hm : http1.send.media_type bytes =
      Aeneas.Std.bind (http1.send.Cursor.token { «at» := 0#usize } bytes) (fun q =>
        if q.1.end = 0#usize then ok false else
        Aeneas.Std.bind (http1.class.at bytes q.2.at) (fun i =>
        Aeneas.Std.bind (lift (UScalar.cast .U16 47#u8)) (fun i1 =>
        if (i != i1) = true then ok false else
        Aeneas.Std.bind (lift (core.num.Usize.wrapping_add q.2.at 1#usize)) (fun i2 =>
        Aeneas.Std.bind (http1.send.Cursor.token { «at» := i2 } bytes) (fun q2 =>
        if q2.1.end = q2.1.start then ok false else
        Aeneas.Std.bind (http1.send.media_type_loop bytes q2.2 true) (fun q3 =>
          ok (q3.2 && decide (q3.1.at = Slice.len bytes)))))))) := by
    unfold http1.send.media_type
    exact rfl
  obtain ⟨e, he, hev⟩ := token_spec { «at» := 0#usize } bytes
  simp only at hev
  rw [hm, he, bind_ok]
  dsimp only
  have h0 : (0#usize : Usize).val = 0 := rfl
  rw [h0, Nat.zero_add] at hev
  unfold Http1Spec.Ref.mediaTypeB
  by_cases hemp : ((sAt bytes 0).takeWhile Http1Spec.isTchar).isEmpty = true
  · have hk : ((sAt bytes 0).takeWhile Http1Spec.isTchar).length = 0 := by simpa using hemp
    have he0 : e = 0#usize := UScalar.eq_of_val_eq (by rw [hev, hk]; rfl)
    rw [if_t he0, hemp]
    rfl
  · have hk : ((sAt bytes 0).takeWhile Http1Spec.isTchar).length ≠ 0 := by simpa using hemp
    have he0 : ¬ e = 0#usize := fun h => hk (by rw [← hev, h]; rfl)
    rw [if_f he0]
    simp only [hemp, Bool.not_false, Bool.true_and]
    have hele : e.val ≤ bytes.val.length := by
      rw [hev]; have := run_le bytes 0 (Nat.zero_le _) Http1Spec.isTchar; simpa using this
    have hse : sAt bytes e.val = (sAt bytes 0).dropWhile Http1Spec.isTchar := by
      have := sAt_run bytes 0 Http1Spec.isTchar
      rw [Nat.zero_add] at this
      rw [hev, this]
    by_cases hlt : e.val < bytes.val.length
    · rw [at_lt bytes e hlt]
      simp only [lift, bind_ok]
      have hs := sAt_cons bytes _ hlt
      rw [hse] at hs
      rw [hs]
      generalize hx : bytes.val[e.val]'hlt = x at hs ⊢
      by_cases hsl : specByte x = Http1Spec.bSlash
      · have hn : ¬ ((UScalar.cast .U16 x : U16) != UScalar.cast .U16 47#u8) = true := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not]
          exact (lit16 _ _).mpr (by rw [hsl]; decide)
        rw [if_f hn]
        simp only [hsl, beq_self_eq_true, Bool.true_and]
        have he1 : (core.num.Usize.wrapping_add e 1#usize).val = e.val + 1 :=
          wadd_val _ _ (by simp; omega)
        obtain ⟨e2, he2, he2v⟩ := token_spec { «at» := core.num.Usize.wrapping_add e 1#usize } bytes
        simp only [he1] at he2v
        rw [he2]
        simp only [bind_ok]
        by_cases hemp2 : ((sAt bytes (e.val + 1)).takeWhile Http1Spec.isTchar).isEmpty = true
        · have hk2 : ((sAt bytes (e.val + 1)).takeWhile Http1Spec.isTchar).length = 0 := by
            simpa using hemp2
          have hee : e2 = core.num.Usize.wrapping_add e 1#usize :=
            UScalar.eq_of_val_eq (by rw [he2v, hk2, he1])
          rw [if_t hee, hemp2]
          rfl
        · have hk2 : ((sAt bytes (e.val + 1)).takeWhile Http1Spec.isTchar).length ≠ 0 := by
            simpa using hemp2
          have hee : ¬ e2 = core.num.Usize.wrapping_add e 1#usize := fun h => hk2 (by
            have := congrArg UScalar.val h
            rw [he2v, he1] at this
            omega)
          rw [if_f hee]
          simp only [hemp2, Bool.not_false, Bool.true_and]
          have he2le : e2.val ≤ bytes.val.length := by rw [he2v]; exact run_le bytes _ (by omega) _
          have hs2 : sAt bytes e2.val = (sAt bytes (e.val + 1)).dropWhile Http1Spec.isTchar := by
            rw [he2v, sAt_run]
          obtain ⟨c', v, hl, hv⟩ := mt_loop_spec bytes ((sAt bytes e2.val).length + 1)
            { «at» := e2 } he2le (Nat.lt_succ_self _)
          rw [hl]
          simp only [bind_ok]
          congr 1
          have hd : decide (c'.at = Slice.len bytes) = decide (c'.at.val = bytes.val.length) :=
            decide_eq_decide.mpr (eq_len_iff _ _)
          rw [hd, hv, ← hs2]
          rfl
      · have hn : ((UScalar.cast .U16 x : U16) != UScalar.cast .U16 47#u8) = true := by
          simp only [bne_iff_ne, ne_eq]
          exact fun h => hsl (by rw [(lit16 _ _).mp h]; decide)
        rw [if_t hn]
        have hb : (specByte x == Http1Spec.bSlash) = false := by simp [hsl]
        simp only [hb, Bool.false_and]
    · have hge : bytes.val.length ≤ e.val := by omega
      rw [at_ge bytes e hge]
      simp only [lift, bind_ok]
      have hn : ((256#u16 : U16) != UScalar.cast .U16 47#u8) = true := by decide
      rw [if_t hn]
      have hnil : (sAt bytes 0).dropWhile Http1Spec.isTchar = [] := by
        rw [← hse]; exact sAt_ge bytes _ hge
      rw [hnil]

#print axioms mt_loop_spec
#print axioms media_type_spec
#print axioms semi_spec
#print axioms parameter_spec

end Http1Bridge
