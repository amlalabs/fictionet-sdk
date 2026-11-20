import Http1BridgeFieldList

/-! # Bridge: `field.rs`, the Connection and Upgrade fields

`field::connection` and `field::upgrade` read the combined value of the
Connection and Upgrade lines (RFC 9110 7.6.1, 7.8) with `field::list`. Each
theorem gives the translated function's result in terms of the reference:
`listOf` (`recipientList` or `senderList`) with `scanTokenElem` or
`scanProtocol` over the combined value, and, for a recipient, the reference's
own `hasConnOptB` and `upgradeListOf` over a field list `fs` whose combined
value the section holds. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open CodecMeaning CodecInputProofs
open Http1ChunkLine (specByte specBytes by_octet octet_specByte if_t if_f)
open Http1Spec Http1Spec.Ref

namespace Http1Bridge.Field

/-- The section holds the combined value `ov` of a field name: `none` when the
section has no line of that name (`first` is zero), else the combined value
whose first line is row `first - 1`. -/
def JoinedOpt (sec : Slice U8) (rows : Slice http1.lines.Row) (first : Nat) :
    Option Bytes → Prop
  | none => first = 0
  | some v => Joined sec rows first v

theorem Joined.ne_zero {sec : Slice U8} {rows : Slice http1.lines.Row} {first : Nat}
    {v : Bytes} (h : Joined sec rows first v) : first ≠ 0 := by
  intro h0
  subst h0
  have := Tail.zero h
  cases this

theorem usize_eq_zero {x : Usize} (h : x.val = 0) : x = 0#usize :=
  UScalar.eq_of_val_eq (by rw [h]; rfl)

theorem usize_ne_zero {x : Usize} (h : x.val ≠ 0) : ¬ x = 0#usize := fun e => h (by rw [e]; rfl)

/-- A list has no more elements than octets. -/
theorem listGo_length {α : Type} (scan : Bytes → Option (α × Bytes))
    (hshrink : ∀ s a r, scan s = some (a, r) → r.length < s.length) (sender : Bool) :
    ∀ (fuel : Nat) (first open_ bound : Bool) (s : Bytes) (es : List α),
      listGo scan sender fuel first open_ bound s = some es → es.length ≤ s.length := by
  intro fuel
  induction fuel with
  | zero => intro first open_ bound s es h; cases h
  | succ f ih =>
    intro first open_ bound s es h
    have hd := dropWhile_length_le isWsp s
    unfold listGo at h
    cases hs : s.dropWhile isWsp with
    | nil =>
      rw [hs] at h
      dsimp only at h
      by_cases hc : (!(startsWs s && bound) && (!sender || !open_ || first)) = true
      · rw [if_t hc] at h
        obtain rfl := Option.some.inj h
        simp
      · rw [if_f hc] at h
        cases h
    | cons x r =>
      rw [hs] at h hd
      dsimp only at h
      simp only [List.length_cons] at hd
      by_cases hx : (x == bComma) = true
      · rw [if_t hx] at h
        by_cases ho : (sender && open_) = true
        · rw [if_t ho] at h
          cases h
        · rw [if_f ho] at h
          have := ih _ _ _ r es h
          omega
      · rw [if_f hx] at h
        by_cases ho : (open_ && !(startsWs s && bound)) = true
        · rw [if_t ho] at h
          cases hsc : scan (x :: r) with
          | none => rw [hsc] at h; cases h
          | some p =>
            obtain ⟨a, rest⟩ := p
            rw [hsc] at h
            dsimp only at h
            have hl := hshrink _ _ _ hsc
            simp only [List.length_cons] at hl
            cases hg : listGo scan sender f false false true rest with
            | none => rw [hg] at h; cases h
            | some es' =>
              rw [hg] at h
              obtain rfl := Option.some.inj h
              have := ih _ _ _ rest es' hg
              simp only [List.length_cons]
              omega
        · rw [if_f ho] at h
          cases h

theorem listOf_length {α : Type} (scan : Bytes → Option (α × Bytes))
    (hshrink : ∀ s a r, scan s = some (a, r) → r.length < s.length)
    (hhead : ∀ x r a rest, scan (x :: r) = some (a, rest) → x ≠ bComma ∧ isWsp x = false)
    (hnil : scan [] = none) (sender : Bool) (v : Bytes) (es : List α)
    (h : listOf sender scan v = some es) : es.length ≤ v.length := by
  apply listGo_length scan hshrink sender (v.length + 1) true true true v es
  cases sender
  · rw [listGo_recipient scan hshrink hhead v]
    exact h
  · rw [listGo_sender scan hshrink hhead hnil v]
    exact h

/-! ## Connection -/

theorem optionsAbsorb_fold (opts : List Bytes) (m : http1.field.Options) :
    opts.foldl optionsAbsorb m =
      { close := m.close || opts.any (fun o => ciEq o (str "close")),
        keep_alive := m.keep_alive || opts.any (fun o => ciEq o (str "keep-alive")),
        upgrade := m.upgrade || opts.any (fun o => ciEq o (str "upgrade")) } := by
  induction opts generalizing m with
  | nil => cases m; simp
  | cons o os ih =>
    rw [List.foldl_cons, ih]
    obtain ⟨c, k, u⟩ := m
    unfold optionsAbsorb
    cases h1 : ciEq o (str "close") <;> cases h2 : ciEq o (str "keep-alive") <;>
      cases h3 : ciEq o (str "upgrade") <;> simp [h1, h2, h3]

/-- `field::connection`: whether the Connection value is a list of tokens
(`listOf`, RFC 9110 7.6.1) and whether close, keep-alive and upgrade are among
them, ignoring case. A section with no Connection line has a valid, empty
one. -/
theorem connection_spec (sec : Slice U8) (rows : Slice http1.lines.Row) (first : Usize)
    (ov : Option Bytes) (hj : JoinedOpt sec rows first.val ov) (sender : Bool) :
    http1.field.connection sec rows first sender =
      ok (match ov.map (listOf sender scanTokenElem) with
      | none => { valid := true, close := false, keep_alive := false, upgrade := false }
      | some none => { valid := false, close := false, keep_alive := false, upgrade := false }
      | some (some opts) =>
          { valid := true,
            close := opts.any (fun o => ciEq o (str "close")),
            keep_alive := opts.any (fun o => ciEq o (str "keep-alive")),
            upgrade := opts.any (fun o => ciEq o (str "upgrade")) }) := by
  unfold http1.field.connection
  cases ov with
  | none =>
    rw [if_t (usize_eq_zero hj)]
    rfl
  | some v =>
    rw [if_f (usize_ne_zero (Joined.ne_zero hj))]
    obtain ⟨m', hl, hes⟩ := list_spec _ sec rows scanTokenElem optionsAbsorb
      (options_reads sec rows) (elemScan_first scanTokenElem_ok) (elemScan_empty scanTokenElem_ok)
      first v hj ⟨false, false, false⟩ sender
    rw [hl, bind_ok]
    cases hlo : listOf sender scanTokenElem v with
    | none => simp [hlo]
    | some opts =>
      rw [hes opts hlo, optionsAbsorb_fold]
      simp only [Option.map_some, hlo]
      simp

/-- `field::connection` as a recipient reads it: close, keep-alive and upgrade
are the reference's `hasConnOptB` over the fields `fs` whose combined
Connection value the section holds, and the value is valid when it is absent
or parses (`parseConnection`). -/
theorem connection_recipient (sec : Slice U8) (rows : Slice http1.lines.Row) (first : Usize)
    (fs : List Field) (hj : JoinedOpt sec rows first.val (combinedValue fs (str "Connection"))) :
    ∃ cn, http1.field.connection sec rows first false = ok cn ∧
      cn.valid = (match combinedValue fs (str "Connection") with
        | none => true
        | some v => (parseConnection v).isSome) ∧
      cn.close = hasConnOptB fs (str "close") ∧
      cn.keep_alive = hasConnOptB fs (str "keep-alive") ∧
      cn.upgrade = hasConnOptB fs (str "upgrade") := by
  rw [connection_spec sec rows first _ hj false]
  refine ⟨_, rfl, ?_⟩
  unfold hasConnOptB parseConnection
  clear hj
  generalize combinedValue fs (str "Connection") = ov
  cases ov with
  | none => simp
  | some v =>
    simp only [Option.map_some, listOf, Bool.false_eq_true, ite_false]
    cases recipientList scanTokenElem v <;> simp

/-! ## Upgrade -/

theorem protocolsAbsorb_fold (ps : List Bytes) (m : http1.field.Protocols)
    (h : m.count.val + ps.length ≤ Usize.max) :
    (ps.foldl protocolsAbsorb m).count.val = m.count.val + ps.length := by
  induction ps generalizing m with
  | nil => simp
  | cons p ps ih =>
    simp only [List.length_cons] at h
    rw [List.foldl_cons, ih]
    · simp only [protocolsAbsorb, List.length_cons]
      rw [wadd_val _ _ (by simp; omega)]
      simp
      omega
    · simp only [protocolsAbsorb]
      rw [wadd_val _ _ (by simp; omega)]
      simp
      omega

/-- `field::upgrade`: whether the Upgrade value is a list of protocols as a
recipient reads it (`parseUpgrade`, RFC 9110 7.8) with at least one member.
The value is no longer than the largest `usize`, so the count of members does
not wrap. -/
theorem upgrade_spec (sec : Slice U8) (rows : Slice http1.lines.Row) (first : Usize)
    (ov : Option Bytes) (hj : JoinedOpt sec rows first.val ov)
    (hv : ∀ v, ov = some v → v.length ≤ Usize.max) :
    http1.field.upgrade sec rows first = ok (match ov.bind parseUpgrade with
      | none => false
      | some ps => !ps.isEmpty) := by
  unfold http1.field.upgrade
  cases ov with
  | none =>
    rw [if_t (usize_eq_zero hj)]
    rfl
  | some v =>
    rw [if_f (usize_ne_zero (Joined.ne_zero hj))]
    obtain ⟨m', hl, hes⟩ := list_spec _ sec rows scanProtocol protocolsAbsorb
      (protocols_reads sec rows) (elemScan_first scanProtocol_ok) (elemScan_empty scanProtocol_ok)
      first v hj ⟨0#usize⟩ false
    rw [hl, bind_ok]
    have hlo : listOf false scanProtocol v = parseUpgrade v := rfl
    rw [hlo] at hes
    rw [hlo, Option.bind_some]
    cases hp : parseUpgrade v with
    | none => rfl
    | some ps =>
      have hlen := listOf_length scanProtocol (elemScan_shrink scanProtocol_ok)
        (elemScan_first scanProtocol_ok) (elemScan_empty scanProtocol_ok) false v ps
        (hlo.trans hp)
      have hmax := hv v rfl
      have hc := protocolsAbsorb_fold ps ⟨0#usize⟩ (by simp; omega)
      rw [← hes ps hp] at hc
      have hc' : m'.count.val = ps.length := by simpa using hc
      simp only [Option.isSome_some, bne_usize]
      cases ps <;> simp [hc']

/-- `field::upgrade` over the fields `fs` whose combined Upgrade value the
section holds: the reference's `upgradeListOf fs` names a protocol. -/
theorem upgrade_fields (sec : Slice U8) (rows : Slice http1.lines.Row) (first : Usize)
    (fs : List Field) (hj : JoinedOpt sec rows first.val (combinedValue fs (str "Upgrade")))
    (hv : ∀ v, combinedValue fs (str "Upgrade") = some v → v.length ≤ Usize.max) :
    http1.field.upgrade sec rows first = ok (match upgradeListOf fs with
      | none => false
      | some ps => !ps.isEmpty) := by
  rw [upgrade_spec sec rows first _ hj hv]
  have hu : (combinedValue fs (str "Upgrade")).bind parseUpgrade = upgradeListOf fs := by
    unfold upgradeListOf
    cases combinedValue fs (str "Upgrade") <;> rfl
  rw [hu]

#print axioms listGo_length
#print axioms listOf_length
#print axioms connection_spec
#print axioms connection_recipient
#print axioms upgrade_spec
#print axioms upgrade_fields

end Http1Bridge.Field
