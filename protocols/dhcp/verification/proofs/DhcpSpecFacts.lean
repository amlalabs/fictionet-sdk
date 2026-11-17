import DhcpProtoSpec

/-! # Facts about the DHCP wire spec

Spec-only: this file imports no translation. `collect` (RFC 3396 §7, the
joined value of a code) over a list of instances is the join of the values
of its parts, in order. -/

namespace DhcpSpecFacts

set_option linter.unusedSimpArgs false

/-- `Except.ok` then a bind is the bound function. -/
@[simp] theorem ok_bind {ε α β : Type} (x : α) (f : α → Except ε β) :
    (Except.ok x >>= f) = f x := rfl

open Dhcp

/-- Two joined values one after the other: absent on both sides is absent,
otherwise the octets in order. -/
def joinO : Option Bytes → Option Bytes → Option Bytes
  | none, o => o
  | o, none => o
  | some a, some b => some (a ++ b)

@[simp] theorem joinO_none_left (o : Option Bytes) : joinO none o = o := by
  cases o <;> rfl

@[simp] theorem joinO_none_right (o : Option Bytes) : joinO o none = o := by
  cases o <;> rfl

@[simp] theorem joinO_some_some (a b : Bytes) : joinO (some a) (some b) = some (a ++ b) := rfl

theorem joinO_assoc (a b c : Option Bytes) : joinO (joinO a b) c = joinO a (joinO b c) := by
  cases a <;> cases b <;> cases c <;> simp

theorem joinO_isSome (a b : Option Bytes) : (joinO a b).isSome = (a.isSome || b.isSome) := by
  cases a <;> cases b <;> rfl

theorem joinO_getD (a b : Option Bytes) :
    (joinO a b).getD [] = a.getD [] ++ b.getD [] := by
  cases a <;> cases b <;> simp

/-- The join of a list of values, `none` when there is none. -/
def joinAll : List Bytes → Option Bytes
  | [] => none
  | v :: rest => joinO (some v) (joinAll rest)

theorem joinAll_eq (l : List Bytes) (h : l ≠ []) :
    joinAll l = some (l.foldr (fun v acc => v ++ acc) []) := by
  induction l with
  | nil => exact absurd rfl h
  | cons v rest ih =>
    cases rest with
    | nil => simp [joinAll]
    | cons w rest' =>
      simp only [joinAll] at ih ⊢
      rw [ih (by simp)]
      simp

theorem collect_eq (insts : List (UInt8 × Bytes)) (c : UInt8) :
    collect insts c = joinAll ((insts.filter (fun p => p.1 == c)).map (·.2)) := by
  unfold collect
  generalize insts.filter (fun p => p.1 == c) = l
  cases l with
  | nil => rfl
  | cons x xs =>
    simp only
    rw [joinAll_eq _ (by simp)]
    simp [List.foldr_map]

theorem joinAll_append (a b : List Bytes) : joinAll (a ++ b) = joinO (joinAll a) (joinAll b) := by
  induction a with
  | nil => simp [joinAll]
  | cons v rest ih => simp [joinAll, ih, joinO_assoc]

@[simp] theorem collect_nil (c : UInt8) : collect [] c = none := rfl

theorem collect_cons (c' c : UInt8) (v : Bytes) (rest : List (UInt8 × Bytes)) :
    collect ((c', v) :: rest) c =
      if c' = c then joinO (some v) (collect rest c) else collect rest c := by
  rw [collect_eq, collect_eq]
  by_cases h : c' = c
  · simp [h, joinAll]
  · simp [h]

theorem collect_append (a b : List (UInt8 × Bytes)) (c : UInt8) :
    collect (a ++ b) c = joinO (collect a c) (collect b c) := by
  rw [collect_eq, collect_eq, collect_eq, List.filter_append, List.map_append, joinAll_append]

theorem collect_isSome (insts : List (UInt8 × Bytes)) (c : UInt8) :
    (collect insts c).isSome = insts.any (fun p => p.1 == c) := by
  induction insts with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨c', v⟩ := p
    rw [collect_cons]
    by_cases h : c' = c
    · simp [h, joinO_isSome]
    · simp [h, ih]


/-! ## The scan, one step at a time -/

theorem scan_nil : scan [] = ⟨[], .unterminated⟩ := by
  rw [scan]

theorem scan_pad (rest : Bytes) : scan (0 :: rest) = scan rest := by
  rw [Dhcp.scan.eq_def]; simp

theorem scan_end (rest : Bytes) : scan (255 :: rest) = ⟨[], .ended rest⟩ := by
  rw [Dhcp.scan.eq_def]; simp

theorem scan_cut (c : UInt8) (h0 : c ≠ 0) (h255 : c ≠ 255) : scan [c] = ⟨[], .overrun⟩ := by
  rw [scan]; simp [h0, h255]

theorem scan_option (c l : UInt8) (data : Bytes) (h0 : c ≠ 0) (h255 : c ≠ 255) :
    scan (c :: l :: data) =
      if l.toNat ≤ data.length then
        ⟨(c, data.take l.toNat) :: (scan (data.drop l.toNat)).insts,
          (scan (data.drop l.toNat)).stop⟩
      else ⟨[], .overrun⟩ := by
  rw [scan]; simp [h0, h255]


/-! ## The reading, rule by rule

`decode` (RFC 2131 §3, §4.1; RFC 2132 §9.3, §9.6) checks the size, 'op',
'hlen', the magic cookie, then the options field, the overload, the
overloaded fields, option 52's place, and option 53. Each theorem below
gives its outcome once the checks before it are known; `decode_ok` gives
the message of a readable input. -/

/-- 'op' is BOOTREQUEST or BOOTREPLY. -/
def OpOk (b : Bytes) : Prop := (byteAt b 0).toNat = 1 ∨ (byteAt b 0).toNat = 2

/-- The fixed part passes: size, 'op', 'hlen' and the magic cookie. -/
structure FixedOk (b : Bytes) : Prop where
  long : ¬ b.length < optionsOffset + 4
  short : ¬ 65507 < b.length
  op : OpOk b
  hlen : ¬ 16 < (byteAt b 2).toNat
  cookie : slice b optionsOffset 4 = cookie

/-- The op the fixed part names. -/
def opOf (b : Bytes) : Op := if (byteAt b 0).toNat = 1 then .bootRequest else .bootReply

theorem decode_tooShort (b : Bytes) (h : b.length < optionsOffset + 4) :
    decode b = .error .tooShort := by
  unfold decode; simp [h]; rfl

theorem decode_tooLong (b : Bytes) (h1 : ¬ b.length < optionsOffset + 4) (h2 : 65507 < b.length) :
    decode b = .error .tooLong := by
  unfold decode; simp [h1, h2]; rfl

theorem decode_badOp (b : Bytes) (h1 : ¬ b.length < optionsOffset + 4) (h2 : ¬ 65507 < b.length)
    (h : ¬ OpOk b) : decode b = .error .badOp := by
  simp only [OpOk, not_or] at h
  unfold decode
  simp only [h1, h2, ↓reduceIte]
  split
  · rename_i hop; exact absurd hop h.1
  · rename_i hop; exact absurd hop h.2
  · rfl

theorem decode_badHlen (b : Bytes) (h1 : ¬ b.length < optionsOffset + 4) (h2 : ¬ 65507 < b.length)
    (hop : OpOk b) (h : 16 < (byteAt b 2).toNat) : decode b = .error .badHlen := by
  unfold decode
  simp only [h1, h2, ↓reduceIte]
  rcases hop with hop | hop <;> simp [hop, h] <;> rfl

theorem decode_badCookie (b : Bytes) (h1 : ¬ b.length < optionsOffset + 4)
    (h2 : ¬ 65507 < b.length) (hop : OpOk b) (hh : ¬ 16 < (byteAt b 2).toNat)
    (hc : slice b optionsOffset 4 ≠ cookie) : decode b = .error .badCookie := by
  unfold decode
  simp only [h1, h2, ↓reduceIte]
  rcases hop with hop | hop <;> simp [hop, hh, hc] <;> rfl

theorem decode_optionsOverrun (b : Bytes) (hf : FixedOk b)
    (hs : (scan (b.drop (optionsOffset + 4))).stop = .overrun) :
    decode b = .error .optionsOverrun := by
  unfold decode
  simp only [hf.long, hf.short, ↓reduceIte]
  rcases hf.op with hop | hop <;> simp [hop, hf.hlen, hf.cookie, hs] <;> rfl

theorem decode_badOverload (b : Bytes) (hf : FixedOk b)
    (hs : (scan (b.drop (optionsOffset + 4))).stop ≠ .overrun)
    (ho : ∃ e, overloadOf (scan (b.drop (optionsOffset + 4))).insts = .error e) :
    decode b = .error .badOverload := by
  obtain ⟨e, ho⟩ := ho
  unfold decode
  simp only [hf.long, hf.short, ↓reduceIte]
  rcases hf.op with hop | hop <;> simp only [hop, hf.hlen, hf.cookie] <;>
    rcases hst : (scan (b.drop (optionsOffset + 4))).stop with rest | _ | _ <;>
    simp only [hst] at hs ⊢ <;> first | exact absurd rfl hs | (simp only [ho]; rfl)


/-- The scan of 'file' given the overload: its instances when it holds
options, none otherwise. -/
def FileIs (b : Bytes) (ov : Option Overload) (fs : AreaScan) : Prop :=
  if usesFile ov then scanOverloaded .file .fileOverrun (slice b fileOffset 128) = .ok fs
  else fs = ⟨[], []⟩

/-- The scan of 'sname' given the overload. -/
def SnameIs (b : Bytes) (ov : Option Overload) (ss : AreaScan) : Prop :=
  if usesSname ov then scanOverloaded .sname .snameOverrun (slice b snameOffset 64) = .ok ss
  else ss = ⟨[], []⟩

/-- The options field scans and gives the overload `ov`. -/
structure OptionsOk (b : Bytes) (ov : Option Overload) : Prop where
  stop : (scan (b.drop (optionsOffset + 4))).stop ≠ .overrun
  overload : overloadOf (scan (b.drop (optionsOffset + 4))).insts = .ok ov

theorem decode_fileOverrun (b : Bytes) (hf : FixedOk b) (ov : Option Overload)
    (ho : OptionsOk b ov) (r : Reject) (hu : usesFile ov = true)
    (hfs : scanOverloaded .file .fileOverrun (slice b fileOffset 128) = .error r) :
    decode b = .error r := by
  unfold decode
  simp only [hf.long, hf.short, ↓reduceIte]
  have hs := ho.stop
  rcases hf.op with hop | hop <;> simp only [hop, hf.hlen, hf.cookie, ne_eq, not_true_eq_false, ↓reduceIte, pure_bind] <;>
    rcases hst : (scan (b.drop (optionsOffset + 4))).stop with rest | _ | _ <;>
    simp only [hst] at hs ⊢ <;> first | exact absurd rfl hs |
      (simp only [ho.overload, hu, ↓reduceIte, hfs, pure_bind]; rfl)

theorem decode_snameOverrun (b : Bytes) (hf : FixedOk b) (ov : Option Overload)
    (ho : OptionsOk b ov) (fs : AreaScan) (hfs : FileIs b ov fs) (r : Reject)
    (hu : usesSname ov = true)
    (hss : scanOverloaded .sname .snameOverrun (slice b snameOffset 64) = .error r) :
    decode b = .error r := by
  unfold decode
  simp only [hf.long, hf.short, ↓reduceIte]
  have hs := ho.stop
  unfold FileIs at hfs
  by_cases hfu : usesFile ov = true <;> simp only [hfu, ↓reduceIte] at hfs <;>
  rcases hf.op with hop | hop <;> simp only [hop, hf.hlen, hf.cookie, ne_eq, not_true_eq_false, ↓reduceIte, pure_bind] <;>
    rcases hst : (scan (b.drop (optionsOffset + 4))).stop with rest | _ | _ <;>
    simp only [hst] at hs ⊢ <;> first | exact absurd rfl hs |
      (simp only [ho.overload, hfu, hu, ↓reduceIte, hfs, hss, pure_bind]; rfl)

/-- The option areas scan, with the overload `ov` and the overloaded
fields' scans `fs` and `ss`. -/
structure AreasOk (b : Bytes) (ov : Option Overload) (fs ss : AreaScan) : Prop where
  options : OptionsOk b ov
  file : FileIs b ov fs
  sname : SnameIs b ov ss

theorem decode_outside (b : Bytes) (hf : FixedOk b) (ov : Option Overload) (fs ss : AreaScan)
    (ha : AreasOk b ov fs ss) (h52 : (fs.insts ++ ss.insts).any (fun p => p.1 == 52) = true) :
    decode b = .error .overloadOutsideOptions := by
  unfold decode
  simp only [hf.long, hf.short, ↓reduceIte]
  have hs := ha.options.stop
  have hfs := ha.file
  have hss := ha.sname
  unfold FileIs at hfs
  unfold SnameIs at hss
  by_cases hfu : usesFile ov = true <;> simp only [hfu, ↓reduceIte] at hfs <;>
  by_cases hsu : usesSname ov = true <;> simp only [hsu, ↓reduceIte] at hss <;>
  (try rw [hfs] at h52) <;> (try rw [hss] at h52) <;>
  rcases hf.op with hop | hop <;>
    simp only [hop, hf.hlen, hf.cookie, ne_eq, not_true_eq_false, ↓reduceIte, pure_bind] <;>
    rcases hst : (scan (b.drop (optionsOffset + 4))).stop with rest | _ | _ <;>
    simp only [hst] at hs ⊢ <;> first | exact absurd rfl hs |
      (simp only [ha.options.overload, hfu, hsu, ↓reduceIte, pure_bind, ok_bind, hfs, hss, h52];
       rfl)


/-- The message a readable input means: the fixed fields, 'sname' and 'file'
as text unless overloaded, and every option's joined value. -/
def msgOf (b : Bytes) (op : Op) (ov : Option Overload) (insts : List (UInt8 × Bytes)) :
    Message where
  op := op
  htype := byteAt b 1
  hlen := byteAt b 2
  hops := byteAt b 3
  xid := word32 b 4
  secs := be16 (byteAt b 8) (byteAt b 9)
  broadcast := decide (128 ≤ (byteAt b 10).toNat)
  reservedFlags := UInt16.ofNat (((byteAt b 10).toNat % 128) * 256 + (byteAt b 11).toNat)
  ciaddr := word32 b 12
  yiaddr := word32 b 16
  siaddr := word32 b 20
  giaddr := word32 b 24
  chaddr := slice b 28 16
  sname := if usesSname ov then .options else (textField .sname (slice b snameOffset 64)).1
  file := if usesFile ov then .options else (textField .file (slice b fileOffset 128)).1
  opts := collect insts

/-- Every instance, in the order of interpretation. -/
def instsOf (b : Bytes) (fs ss : AreaScan) : List (UInt8 × Bytes) :=
  (scan (b.drop (optionsOffset + 4))).insts ++ fs.insts ++ ss.insts

theorem decode_noType (b : Bytes) (hf : FixedOk b) (ov : Option Overload) (fs ss : AreaScan)
    (ha : AreasOk b ov fs ss) (h52 : (fs.insts ++ ss.insts).any (fun p => p.1 == 52) = false)
    (hn : collect (instsOf b fs ss) 53 = none) :
    decode b = .error .noMessageType := by
  unfold instsOf at hn
  unfold decode
  simp only [hf.long, hf.short, ↓reduceIte]
  have hs := ha.options.stop
  have hfs := ha.file
  have hss := ha.sname
  unfold FileIs at hfs
  unfold SnameIs at hss
  by_cases hfu : usesFile ov = true <;> simp only [hfu, ↓reduceIte] at hfs <;>
  by_cases hsu : usesSname ov = true <;> simp only [hsu, ↓reduceIte] at hss <;>
  (try rw [hfs] at h52 hn) <;> (try rw [hss] at h52 hn) <;>
  rcases hf.op with hop | hop <;>
    simp only [hop, hf.hlen, hf.cookie, ne_eq, not_true_eq_false, ↓reduceIte, pure_bind] <;>
    rcases hst : (scan (b.drop (optionsOffset + 4))).stop with rest | _ | _ <;>
    simp only [hst] at hs ⊢ <;> first | exact absurd rfl hs |
      (simp only [ha.options.overload, hfu, hsu, ↓reduceIte, pure_bind, ok_bind, hfs, hss, h52,
         Bool.false_eq_true, hn];
       rfl)

theorem decode_badType (b : Bytes) (hf : FixedOk b) (ov : Option Overload) (fs ss : AreaScan)
    (ha : AreasOk b ov fs ss) (h52 : (fs.insts ++ ss.insts).any (fun p => p.1 == 52) = false)
    (v : Bytes) (hv : collect (instsOf b fs ss) 53 = some v)
    (hd : ∀ t, Kind.messageType.decode v ≠ some (.messageType t)) :
    decode b = .error .badMessageType := by
  unfold instsOf at hv
  have hdn : Kind.messageType.decode v = none := by
    cases hk : Kind.messageType.decode v with
    | none => rfl
    | some x =>
      exfalso
      unfold Kind.decode at hk
      split at hk
      · cases hk
      · cases hm : MessageType.ofCode (byteAt v 0).toNat with
        | none => simp [hm] at hk
        | some t => exact hd t (by simp only [Kind.decode]; split <;> simp_all)
  unfold decode
  simp only [hf.long, hf.short, ↓reduceIte]
  have hs := ha.options.stop
  have hfs := ha.file
  have hss := ha.sname
  unfold FileIs at hfs
  unfold SnameIs at hss
  by_cases hfu : usesFile ov = true <;> simp only [hfu, ↓reduceIte] at hfs <;>
  by_cases hsu : usesSname ov = true <;> simp only [hsu, ↓reduceIte] at hss <;>
  (try rw [hfs] at h52 hv) <;> (try rw [hss] at h52 hv) <;>
  rcases hf.op with hop | hop <;>
    simp only [hop, hf.hlen, hf.cookie, ne_eq, not_true_eq_false, ↓reduceIte, pure_bind] <;>
    rcases hst : (scan (b.drop (optionsOffset + 4))).stop with rest | _ | _ <;>
    simp only [hst] at hs ⊢ <;> first | exact absurd rfl hs |
      (simp only [ha.options.overload, hfu, hsu, ↓reduceIte, pure_bind, ok_bind, hfs, hss, h52,
         Bool.false_eq_true, hv, hdn];
       rfl)

theorem decode_ok (b : Bytes) (hf : FixedOk b) (ov : Option Overload) (fs ss : AreaScan)
    (ha : AreasOk b ov fs ss) (h52 : (fs.insts ++ ss.insts).any (fun p => p.1 == 52) = false)
    (v : Bytes) (hv : collect (instsOf b fs ss) 53 = some v) (t : MessageType)
    (hd : Kind.messageType.decode v = some (.messageType t)) :
    ∃ rd, decode b = .ok rd ∧ rd.msg = msgOf b (opOf b) ov (instsOf b fs ss) := by
  unfold instsOf at hv ⊢
  unfold decode
  simp only [hf.long, hf.short, ↓reduceIte]
  have hs := ha.options.stop
  have hfs := ha.file
  have hss := ha.sname
  unfold FileIs at hfs
  unfold SnameIs at hss
  by_cases hfu : usesFile ov = true <;> simp only [hfu, ↓reduceIte] at hfs <;>
  by_cases hsu : usesSname ov = true <;> simp only [hsu, ↓reduceIte] at hss <;>
  (try rw [hfs] at h52 hv ⊢) <;> (try rw [hss] at h52 hv ⊢) <;>
  rcases hf.op with hop | hop <;>
    simp only [hop, hf.hlen, hf.cookie, ne_eq, not_true_eq_false, ↓reduceIte, pure_bind] <;>
    rcases hst : (scan (b.drop (optionsOffset + 4))).stop with rest | _ | _ <;>
    simp only [hst] at hs ⊢ <;> first | exact absurd rfl hs |
      (simp only [ha.options.overload, hfu, hsu, ↓reduceIte, pure_bind, ok_bind, hfs, hss, h52,
         Bool.false_eq_true, hv, hd];
       exact ⟨_, rfl, by simp [msgOf, opOf, hop, hfu, hsu]⟩)


/-! ## A rejection names a rule the input breaks -/

theorem fileIs_of (b : Bytes) (ov : Option Overload)
    (h : usesFile ov = true → (scan (slice b fileOffset 128)).stop ≠ .overrun) :
    ∃ fs, FileIs b ov fs := by
  by_cases hu : usesFile ov = true
  · have hno := h hu
    unfold FileIs
    simp only [hu, ↓reduceIte]
    unfold scanOverloaded
    cases hst : (scan (slice b fileOffset 128)).stop with
    | overrun => exact absurd hst hno
    | unterminated => exact ⟨_, by simp only [hst]; rfl⟩
    | ended rest => exact ⟨_, by simp only [hst]; rfl⟩
  · exact ⟨⟨[], []⟩, by simp [FileIs, hu]⟩

theorem snameIs_of (b : Bytes) (ov : Option Overload)
    (h : usesSname ov = true → (scan (slice b snameOffset 64)).stop ≠ .overrun) :
    ∃ ss, SnameIs b ov ss := by
  by_cases hu : usesSname ov = true
  · have hno := h hu
    unfold SnameIs
    simp only [hu, ↓reduceIte]
    unfold scanOverloaded
    cases hst : (scan (slice b snameOffset 64)).stop with
    | overrun => exact absurd hst hno
    | unterminated => exact ⟨_, by simp only [hst]; rfl⟩
    | ended rest => exact ⟨_, by simp only [hst]; rfl⟩
  · exact ⟨⟨[], []⟩, by simp [SnameIs, hu]⟩

theorem extraInsts_of (b : Bytes) (ov : Option Overload) (fs ss : AreaScan)
    (hl : lenOk b) (ha : AreasOk b ov fs ss) : ExtraInsts b fs.insts ss.insts := by
  refine ⟨ov, ⟨hl, ha.options.stop, ha.options.overload⟩, ?_, ?_⟩
  · have hf := ha.file
    unfold FileIs at hf
    split
    · rename_i hu; simp only [hu, ↓reduceIte] at hf; exact ⟨fs, hf, rfl⟩
    · rename_i hu; simp only [hu, Bool.false_eq_true, ↓reduceIte] at hf; rw [hf]
  · have hs := ha.sname
    unfold SnameIs at hs
    split
    · rename_i hu; simp only [hu, ↓reduceIte] at hs; exact ⟨ss, hs, rfl⟩
    · rename_i hu; simp only [hu, Bool.false_eq_true, ↓reduceIte] at hs; rw [hs]

/-- Part 1 of the decoder contract on the reading side: when the RFCs give
an input no reading, the reason `decode` names is a rule the input breaks. -/
theorem decode_error_violates (b : Bytes) (r : Reject) (h : decode b = .error r) :
    Violates b r := by
  by_cases h1 : b.length < optionsOffset + 4
  · rw [decode_tooShort b h1] at h; cases h; exact fun hl => by unfold lenOk at hl; omega
  have hl : lenOk b := by unfold lenOk; omega
  by_cases h2 : 65507 < b.length
  · rw [decode_tooLong b h1 h2] at h; cases h; exact h2
  by_cases hop : OpOk b
  swap
  · rw [decode_badOp b h1 h2 hop] at h; cases h
    simp only [OpOk, not_or] at hop
    exact ⟨hl, hop.1, hop.2⟩
  by_cases hh : 16 < (byteAt b 2).toNat
  · rw [decode_badHlen b h1 h2 hop hh] at h; cases h; exact ⟨hl, hh⟩
  by_cases hc : slice b optionsOffset 4 = cookie
  swap
  · rw [decode_badCookie b h1 h2 hop hh hc] at h; cases h; exact ⟨hl, hc⟩
  have hf : FixedOk b := ⟨h1, h2, hop, hh, hc⟩
  by_cases hs : (scan (b.drop (optionsOffset + 4))).stop = .overrun
  · rw [decode_optionsOverrun b hf hs] at h; cases h; exact ⟨hl, hs⟩
  cases ho : overloadOf (scan (b.drop (optionsOffset + 4))).insts with
  | error e =>
    rw [decode_badOverload b hf hs ⟨e, ho⟩] at h; cases h; exact ⟨hl, hs, e, ho⟩
  | ok ov =>
    have hoo : OptionsOk b ov := ⟨hs, ho⟩
    have hoi : OverloadIs b ov := ⟨hl, hs, ho⟩
    by_cases hfo : usesFile ov = true ∧ (scan (slice b fileOffset 128)).stop = .overrun
    · have he : scanOverloaded .file .fileOverrun (slice b fileOffset 128) = .error .fileOverrun := by
        simp [scanOverloaded, hfo.2]
      rw [decode_fileOverrun b hf ov hoo _ hfo.1 he] at h; cases h
      exact ⟨ov, hoi, hfo.1, hfo.2⟩
    obtain ⟨fs, hfs⟩ := fileIs_of b ov (fun hu hst => hfo ⟨hu, hst⟩)
    by_cases hso : usesSname ov = true ∧ (scan (slice b snameOffset 64)).stop = .overrun
    · have he : scanOverloaded .sname .snameOverrun (slice b snameOffset 64) =
          .error .snameOverrun := by
        simp [scanOverloaded, hso.2]
      rw [decode_snameOverrun b hf ov hoo fs hfs _ hso.1 he] at h; cases h
      exact ⟨ov, hoi, hso.1, hso.2⟩
    obtain ⟨ss, hss⟩ := snameIs_of b ov (fun hu hst => hso ⟨hu, hst⟩)
    have ha : AreasOk b ov fs ss := ⟨hoo, hfs, hss⟩
    have hx := extraInsts_of b ov fs ss hl ha
    cases h52 : (fs.insts ++ ss.insts).any (fun p => p.1 == 52) with
    | true =>
      rw [decode_outside b hf ov fs ss ha h52] at h; cases h
      exact ⟨fs.insts, ss.insts, hx, h52⟩
    | false =>
      cases hn : collect (instsOf b fs ss) 53 with
      | none =>
        rw [decode_noType b hf ov fs ss ha h52 hn] at h; cases h
        exact ⟨fs.insts, ss.insts, hx, by simpa [instsOf, optScan] using hn⟩
      | some v =>
        by_cases hd : ∃ t, Kind.messageType.decode v = some (.messageType t)
        · obtain ⟨t, hd⟩ := hd
          obtain ⟨rd, hrd, -⟩ := decode_ok b hf ov fs ss ha h52 v hn t hd
          rw [hrd] at h; cases h
        · push Not at hd
          rw [decode_badType b hf ov fs ss ha h52 v hn hd] at h; cases h
          refine ⟨fs.insts, ss.insts, v, hx, by simpa [instsOf, optScan] using hn, ?_⟩
          cases hk : Kind.messageType.decode v with
          | none => rfl
          | some x =>
            exfalso
            simp only [Kind.decode] at hk
            split at hk
            · cases hk
            · cases hm : MessageType.ofCode (byteAt v 0).toNat with
              | none => simp [hm] at hk
              | some t =>
                apply hd t
                simp only [Kind.decode]
                split
                · rename_i hx'; simp_all
                · simp [hm]

end DhcpSpecFacts
