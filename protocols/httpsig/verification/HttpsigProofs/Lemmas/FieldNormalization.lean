module

public import HttpsigProofs.Lemmas.FieldNormalization.Core
import all FictionetProtoHttpsig.Groups.signature_value_ByteMode
import all FictionetProtoHttpsig.Groups.signature_value_obs_fold_end_loop
import all FictionetProtoHttpsig.Groups.signature_value_write_normalized_loop

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

open FieldNormalizationInternal

/-! ## The ASCII field value writer against RFC 9421 §2.1 and §2.5, on every input

`SignatureBase.fieldValue` takes each field line value through `trimOWS`
and `unfold` (RFC 9421 §2.1 steps 2 and 3) and refuses the value unless
`asciiOctets` accepts it (RFC 9421 §2.1: non-ASCII values MUST be encoded
before they are added; §2.5 step 4). The lemmas below show that the
translated writer accepts exactly those values and writes exactly the
specification's octets. -/

/-- The octets `SignatureBase.asciiOctets` accepts. -/
private def specAscii (b : UInt8) : Bool := b == 9 || (32 ≤ b && b ≤ 126)

private theorem ascii_allowed (byte : U8) :
    specAscii (fieldOctet byte) = true ↔ AllowedUnfoldedOctet .Ascii byte := by
  have value := field_octet_toNat byte
  have nine : fieldOctet byte = 9 ↔ byte.val = 9 := by
    rw [field_octet_eq]; rfl
  simp only [specAscii, AllowedUnfoldedOctet, or_false, Bool.or_eq_true, beq_iff_eq,
    Bool.and_eq_true, decide_eq_true_eq, nine, UInt8.le_iff_toNat_le, value]
  rfl

private theorem mem_dropWhile_of_false {α : Type} {p : α → Bool} {x : α} :
    ∀ {l : List α}, x ∈ l → p x = false → x ∈ l.dropWhile p
  | [], member, _ => by simp at member
  | y :: ys, member, kept => by
    rw [List.dropWhile_cons]
    split
    · rename_i dropped
      rcases List.mem_cons.mp member with same | later
      · subst same; rw [kept] at dropped; contradiction
      · exact mem_dropWhile_of_false later kept
    · exact member

private theorem mem_withoutTrailing {x : UInt8} {text : List UInt8} (member : x ∈ text)
    (notOws : SignatureBase.isOWS x = false) : x ∈ SignatureBase.withoutTrailingOWS text := by
  unfold SignatureBase.withoutTrailingOWS
  exact List.mem_reverse.mpr (mem_dropWhile_of_false (List.mem_reverse.mpr member) notOws)

private theorem withoutTrailing_subset {x : UInt8} {text : List UInt8}
    (member : x ∈ SignatureBase.withoutTrailingOWS text) : x ∈ text := by
  unfold SignatureBase.withoutTrailingOWS at member
  exact List.mem_reverse.mp ((List.dropWhile_sublist _).subset (List.mem_reverse.mp member))

private theorem withoutTrailingOws_subset {x : U8} {run : List U8}
    (member : x ∈ withoutTrailingOws run) : x ∈ run := by
  unfold withoutTrailingOws at member
  exact List.mem_reverse.mp ((List.dropWhile_sublist _).subset (List.mem_reverse.mp member))

/-- Every octet of the line before its first CR that the fold rule keeps is
    in the unfolded line. -/
private theorem kept_in_unfold (steps : Nat) (line : List UInt8) (y : UInt8)
    (kept : y ∈ SignatureBase.withoutTrailingOWS (line.takeWhile (· != 13))) :
    y ∈ SignatureBase.unfoldWithin (steps + 1) line := by
  have inText := withoutTrailing_subset kept
  simp only [SignatureBase.unfoldWithin]
  split
  · exact inText
  · split
    · exact List.mem_append_left _ kept
    · exact List.mem_append_left _ inText

/-- A CR that starts no fold stays in the unfolded line. -/
private theorem cr_in_unfold (steps : Nat) (text tail : List UInt8)
    (plain : ∀ b ∈ text, b ≠ 13) (notFold : SignatureBase.foldFollows tail = false) :
    (13 : UInt8) ∈ SignatureBase.unfoldWithin (steps + 1) (text ++ 13 :: tail) := by
  have all : ∀ b ∈ text, (b != 13) = true := fun b member => by simpa using plain b member
  have kept : (text ++ 13 :: tail).takeWhile (· != 13) = text := by
    rw [List.takeWhile_append_of_pos all]
    simp
  have rest : (text ++ 13 :: tail).dropWhile (· != 13) = 13 :: tail := by
    rw [List.dropWhile_append_of_pos all]
    simp
  simp only [SignatureBase.unfoldWithin, kept, rest, notFold]
  simp

private theorem field_octet_ne_cr {byte : U8} (notCr : byte ≠ 13#u8) : fieldOctet byte ≠ 13 := by
  intro cr
  have value : byte.val = 13 := by simpa using (field_octet_eq byte 13).mp cr
  exact notCr (by apply UScalar.eq_imp; exact value)

private theorem fold_follows_octets (tail : List U8) :
    SignatureBase.foldFollows (tail.map fieldOctet) = true ↔
      ∃ first rest, tail = 10#u8 :: first :: rest ∧ fieldOws first = true := by
  match tail with
  | [] => simp [SignatureBase.foldFollows]
  | [x] => simp [SignatureBase.foldFollows]
  | x :: y :: rest =>
    have lineFeed : (fieldOctet x == 10) = true ↔ x = 10#u8 := by
      rw [beq_iff_eq, field_octet_eq]
      constructor
      · intro eq; apply UScalar.eq_imp; exact eq
      · intro eq; subst eq; rfl
    simp only [List.map_cons, SignatureBase.foldFollows, Bool.and_eq_true, lineFeed,
      field_octet_ows]
    constructor
    · rintro ⟨rfl, ws⟩
      exact ⟨y, rest, rfl, ws⟩
    · rintro ⟨first, rest', same, ws⟩
      simp only [List.cons.injEq] at same
      obtain ⟨rfl, rfl, rfl⟩ := same
      exact ⟨rfl, ws⟩

/-- A scan exists from `run` over `value` whenever the specification's
    unfolding of the octets has only the octets `asciiOctets` accepts. -/
private theorem field_run_of_ascii (n : Nat) : ∀ (value run : List U8), value.length ≤ n →
    (∀ b ∈ run, AllowedUnfoldedOctet .Ascii b) → ∀ steps, run.length + value.length ≤ steps →
    (∀ c ∈ SignatureBase.unfoldWithin steps ((run ++ value).map fieldOctet), specAscii c = true) →
    ∃ bytes, FieldRun .Ascii run value bytes := by
  induction n with
  | zero =>
    intro value run size _ _ _ _
    have empty : value = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst empty
    exact ⟨run, .empty⟩
  | succ n ih =>
    intro value run size allowedRun steps enough good
    match value with
    | [] => exact ⟨run, .empty⟩
    | byte :: rest =>
      simp only [List.length_cons] at size enough
      obtain ⟨fewer, rfl⟩ : ∃ fewer, steps = fewer + 1 := ⟨steps - 1, by omega⟩
      have runPlain : ∀ c ∈ run.map fieldOctet, c ≠ 13 := by
        intro c member
        obtain ⟨b, inside, rfl⟩ := List.mem_map.mp member
        exact field_octet_ne_cr (allowed_octet_not_cr (allowedRun b inside))
      by_cases cr : byte = 13#u8
      · subst cr
        have carriageReturn : fieldOctet 13#u8 = 13 := (field_octet_eq 13#u8 13).mpr (by decide)
        have wire : (run ++ 13#u8 :: rest).map fieldOctet =
            run.map fieldOctet ++ 13 :: rest.map fieldOctet := by
          simp [carriageReturn]
        rw [wire] at good
        by_cases shape : ∃ first rest', rest = 10#u8 :: first :: rest' ∧ fieldOws first = true
        · obtain ⟨first, rest', rfl, ws⟩ := shape
          have follows := (fold_follows_octets (10#u8 :: first :: rest')).mpr ⟨first, rest', rfl, ws⟩
          rw [SignatureBase.unfoldWithin_fold fewer _ _ runPlain follows] at good
          have firstOws : SignatureBase.isOWS (fieldOctet first) = true := by rw [field_octet_ows, ws]
          have resume : ((10#u8 :: first :: rest').map fieldOctet |>.drop 1).dropWhile
              SignatureBase.isOWS = (rest'.dropWhile fieldOws).map fieldOctet := by
            rw [show ((10#u8 :: first :: rest').map fieldOctet).drop 1 =
              fieldOctet first :: rest'.map fieldOctet from rfl,
              List.dropWhile_cons_of_pos firstOws, field_octets_dropWhile]
          rw [resume] at good
          have tailGood : ∀ c ∈ SignatureBase.unfoldWithin fewer ((rest'.dropWhile fieldOws).map fieldOctet),
              specAscii c = true :=
            fun c member => good c (List.mem_append_right _ (List.mem_cons_of_mem _ member))
          have skipped := (List.dropWhile_sublist (l := rest') fieldOws).length_le
          simp only [List.length_cons] at size enough
          obtain ⟨bytes, scan⟩ := ih (rest'.dropWhile fieldOws) [] (by omega) (by simp) fewer
            (by simp only [List.length_nil]; omega) (by simpa using tailGood)
          exact ⟨_, .fold ws scan⟩
        · exfalso
          have notFold : SignatureBase.foldFollows (rest.map fieldOctet) = false := by
            cases h : SignatureBase.foldFollows (rest.map fieldOctet)
            · rfl
            · exact absurd ((fold_follows_octets rest).mp h) shape
          have bad := good 13 (cr_in_unfold fewer _ _ runPlain notFold)
          simp [specAscii] at bad
      · have octetNotCr := field_octet_ne_cr cr
        have allowedByte : AllowedUnfoldedOctet .Ascii byte := by
          cases ows : fieldOws byte
          · apply (ascii_allowed byte).mp
            apply good
            apply kept_in_unfold
            apply mem_withoutTrailing _ (by rw [field_octet_ows, ows])
            have all : ∀ c ∈ run.map fieldOctet, (c != 13) = true :=
              fun c member => by simpa using runPlain c member
            rw [List.map_append, List.takeWhile_append_of_pos all, List.map_cons,
              List.takeWhile_cons_of_pos (by simpa using octetNotCr)]
            simp
          · simp only [fieldOws, Bool.or_eq_true, beq_iff_eq] at ows
            simp only [AllowedUnfoldedOctet, or_false]
            omega
        have extended : ∀ b ∈ run ++ [byte], AllowedUnfoldedOctet .Ascii b := by
          intro b member
          rcases List.mem_append.mp member with before | last
          · exact allowedRun b before
          · rw [List.mem_singleton.mp last]; exact allowedByte
        obtain ⟨bytes, scan⟩ := ih rest (run ++ [byte]) (by omega) extended (fewer + 1)
          (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
          (by simpa [List.append_assoc] using good)
        exact ⟨bytes, .octet allowedByte scan⟩

/-- What a scan emits from allowed octets is allowed. -/
theorem FieldRun.allowed (scan : FieldRun mode run value bytes) :
    (∀ b ∈ run, AllowedUnfoldedOctet mode b) → ∀ b ∈ bytes, AllowedUnfoldedOctet mode b := by
  induction scan with
  | empty => exact id
  | octet allowed _ ih =>
    intro before
    apply ih
    intro b member
    rcases List.mem_append.mp member with earlier | last
    · exact before b earlier
    · rw [List.mem_singleton.mp last]; exact allowed
  | fold _ _ ih =>
    intro before b member
    rcases List.mem_append.mp member with kept | later
    · exact before b (withoutTrailingOws_subset kept)
    · rcases List.mem_cons.mp later with space | rest
      · subst space; simp [AllowedUnfoldedOctet]
      · exact ih (by simp) b rest

private theorem refused_field_byte (byte : U8) (refused : ¬ AllowedUnfoldedOctet .Ascii byte) :
    signature.value.field_byte byte .Ascii = .ok false := by
  simp only [AllowedUnfoldedOctet, or_false, not_or, not_and] at refused
  obtain ⟨notTab, notVisible⟩ := refused
  have outside : byte.val < 32 ∨ 126 < byte.val := by
    by_cases low : 32 ≤ byte.val
    · exact Or.inr (by have := notVisible low; omega)
    · exact Or.inl (by omega)
  have bound : byte.val ≤ 255 := by scalar_tac
  unfold signature.value.field_byte
  split
  · exact absurd rfl notTab
  · split_ifs <;> first | rfl | (exfalso; scalar_tac)

private theorem branch_invalid {α : Type} :
    core.result.Result.Insts.CoreOpsTry.branch (T := α) (.Err signature.Error.Invalid) =
      .ok (.Break (.Err signature.Error.Invalid)) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := α) signature.Error.Invalid)
  exact run

private theorem residual_invalid (α : Type) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      α (core.convert.FromSame signature.Error) (.Err .Invalid) = .ok (.Err .Invalid) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
      α (core.convert.FromSame signature.Error) .Invalid .Invalid rfl)
  exact run

/-- `obs_fold_end` refuses a CR that starts no `CRLF RWS`. -/
private theorem obs_fold_end_refuses (value : Slice U8) (index : Usize)
    (suffix : value.val.drop index.val = 13#u8 :: tail)
    (notFold : ¬ ∃ first rest, tail = 10#u8 :: first :: rest ∧ fieldOws first = true) :
    signature.value.obs_fold_end value index = .ok (.Err .Invalid) := by
  have max := Slice.length_ineq value
  have suffixLen := congrArg List.length suffix
  simp only [List.length_drop, List.length_cons] at suffixLen
  obtain ⟨remaining, subtract, remainingVal⟩ := returns
    (Usize.sub_spec (x := Slice.len value) (y := index) (by simp; omega))
  have remainingLen : remaining.val = value.val.length - index.val := by simpa using remainingVal.1
  rcases tail with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · have short : ¬ 3 ≤ remaining.val := by simp at suffixLen; omega
    simp [signature.value.obs_fold_end, subtract, short]
  · have short : ¬ 3 ≤ remaining.val := by simp at suffixLen; omega
    simp [signature.value.obs_fold_end, subtract, short]
  · simp only [List.length_cons] at suffixLen
    have long : 3 ≤ remaining.val := by omega
    obtain ⟨lf, addOne, atLf⟩ := returns
      (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
    have lfPos : lf.val = index.val + 1 := atLf
    have lfInside : lf.val < value.val.length := by omega
    obtain ⟨lfByte, readLf, lfSource⟩ := returns (Slice.index_usize_spec value lf lfInside)
    have lfEq : lfByte = x := by
      have octet := congrArg (fun bytes : List U8 => bytes[1]?) suffix
      simp only [List.getElem?_drop, List.getElem?_cons_succ, List.getElem?_cons_zero] at octet
      rw [← lfPos, List.getElem?_eq_getElem lfInside, ← lfSource] at octet
      exact Option.some.inj octet
    by_cases isLf : x = 10#u8
    · subst isLf
      obtain ⟨start, addTwo, atStart⟩ := returns
        (Usize.add_spec (x := index) (y := 2#usize) (by scalar_tac))
      have startPos : start.val = index.val + 2 := atStart
      have startInside : start.val < value.val.length := by omega
      obtain ⟨wsByte, readWs, wsSource⟩ := returns (Slice.index_usize_spec value start startInside)
      have wsEq : wsByte = y := by
        have octet := congrArg (fun bytes : List U8 => bytes[2]?) suffix
        simp only [List.getElem?_drop, List.getElem?_cons_succ, List.getElem?_cons_zero] at octet
        rw [← startPos, List.getElem?_eq_getElem startInside, ← wsSource] at octet
        exact Option.some.inj octet
      have notWs : fieldOws y = false := by
        cases ws : fieldOws y
        · rfl
        · exact absurd ⟨y, rest, rfl, ws⟩ notFold
      simp [signature.value.obs_fold_end, subtract, addOne, readLf, lfEq, addTwo, readWs,
        wsEq, field_ows_refines y, notWs]
    · have differs : ¬ x.val = 10 := fun eq => isLf (by apply UScalar.eq_imp; exact eq)
      simp [signature.value.obs_fold_end, subtract, addOne, readLf, lfEq, differs]

/-- The translated loop refuses with `Invalid` whatever octets have no scan,
    given room for everything it could write before it finds them. -/
private theorem write_normalized_loop_refuses (value : Slice U8) (n : Nat) :
    ∀ (pending input : List U8), input.length ≤ n →
      (¬ ∃ bytes, FieldRun .Ascii pending input bytes) →
      ∀ (out : Slice U8) (pos index run : Usize),
        run.val ≤ index.val → index.val ≤ value.val.length → value.val.drop index.val = input →
        value.val.slice run.val index.val = pending →
        pos.val + pending.length + input.length ≤ out.val.length →
        ∃ encoded, signature.value.write_normalized_loop .Ascii out value pos index run =
          .ok (.Err .Invalid, encoded) := by
  induction n with
  | zero =>
    intro pending input size none
    have empty : input = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst empty
    exact absurd ⟨pending, .empty⟩ none
  | succ n ih =>
    intro pending input size none out pos index run ordered inside suffix scanned room
    match input with
    | [] => exact absurd ⟨pending, .empty⟩ none
    | byte :: rest =>
      have suffixLen := congrArg List.length suffix
      simp only [List.length_drop, List.length_cons] at suffixLen size room
      have bound : index.val < value.val.length := by omega
      have beforeEnd : index ≠ Slice.len value := by
        intro eq
        simp [eq] at bound
      obtain ⟨found, read, member⟩ := returns (Slice.index_usize_spec value index bound)
      have splitSuffix : value.val.drop index.val = found :: value.val.drop (index.val + 1) := by
        rw [List.drop_eq_getElem_cons bound, member]
      have foundEq : found = byte := (List.cons.inj (splitSuffix.symm.trans suffix)).1
      have restEq : value.val.drop (index.val + 1) = rest :=
        (List.cons.inj (splitSuffix.symm.trans suffix)).2
      have max := Slice.length_ineq value
      by_cases cr : byte = 13#u8
      · subst cr
        obtain ⟨textEnd, trimRun, textLower, textUpper, textEq⟩ :=
          ows_start_refines value run (index.val - run.val) index ordered inside rfl
        obtain ⟨source, slice, contents, _⟩ := returns
          (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨run, textEnd⟩ value textLower
            (textUpper.trans inside))
        have sourceEq : source.val = withoutTrailingOws pending := by
          rw [← scanned, ← textEq]
          exact contents
        have kept := withoutTrailingOws_length_le pending
        obtain ⟨afterRun, beforeSpace, appendRun, runCount, runLayout⟩ :=
          signature_append_refines out source pos (by rw [sourceEq]; omega)
        by_cases shape : ∃ first rest', rest = 10#u8 :: first :: rest' ∧ fieldOws first = true
        · obtain ⟨first, rest', rfl, ws⟩ := shape
          obtain ⟨stop, foldRun, advanced, stopBound, tailEq⟩ := obs_fold_end_refines value index suffix ws
          let space := Array.to_slice (Array.make 1#usize [32#u8])
          have spaceEq : space.val = [32#u8] := by decide
          simp only [List.length_cons] at room suffixLen size
          obtain ⟨afterSpace, afterPos, appendSpace, spaceCount, spaceLayout⟩ :=
            signature_append_refines afterRun space beforeSpace (by
              rw [spaceEq, runLayout.1, runCount, sourceEq]
              simp only [List.length_cons, List.length_nil, Nat.zero_add]; omega)
          rw [spaceEq] at spaceCount
          simp only [List.length_cons, List.length_nil, Nat.zero_add] at spaceCount
          have skipped := (List.dropWhile_sublist (l := rest') fieldOws).length_le
          obtain ⟨encoded, loop⟩ := ih [] (rest'.dropWhile fieldOws) (by omega)
            (fun ⟨bytes, scan⟩ => none ⟨_, .fold ws scan⟩) afterSpace afterPos stop stop
            (Nat.le_refl _) stopBound tailEq (by simp [List.slice]) (by
              rw [spaceLayout.1, runLayout.1, spaceCount, runCount, sourceEq]
              simp only [List.length_nil]; omega)
          refine ⟨encoded, ?_⟩
          rw [signature.value.write_normalized_loop.eq_1]
          dsimp only [space] at appendSpace
          simp [beforeEnd, read, foundEq, signature.value.ows_start, trimRun, slice, appendRun, try_ok,
            foldRun, lift, appendSpace, loop]
        · have refused := obs_fold_end_refuses value index suffix shape
          refine ⟨afterRun, ?_⟩
          rw [signature.value.write_normalized_loop.eq_1]
          simp [beforeEnd, read, foundEq, signature.value.ows_start, trimRun, slice, appendRun, try_ok,
            refused, branch_invalid, residual_invalid]
      · by_cases allowed : AllowedUnfoldedOctet .Ascii byte
        · obtain ⟨next, add, advance⟩ := returns
            (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
          have nextPos : next.val = index.val + 1 := advance
          have extended : value.val.slice run.val next.val = pending ++ [byte] := by
            rw [slice_last value.val run.val next.val (by omega) (by omega)]
            have prior : next.val - 1 = index.val := by omega
            simp only [prior, ← member, foundEq, scanned]
          obtain ⟨encoded, loop⟩ := ih (pending ++ [byte]) rest (by omega)
            (fun ⟨bytes, scan⟩ => none ⟨bytes, .octet allowed scan⟩) out pos next run (by omega)
            (by omega) (by simpa [nextPos] using restEq) extended
            (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
          refine ⟨encoded, ?_⟩
          rw [signature.value.write_normalized_loop.eq_1]
          simp [beforeEnd, read, foundEq, cr, allowed_field_byte .Ascii byte allowed, add, loop]
        · refine ⟨out, ?_⟩
          rw [signature.value.write_normalized_loop.eq_1]
          simp [beforeEnd, read, foundEq, cr, refused_field_byte byte allowed]

/-- The written prefix and the untouched rest of a buffer `OutputAt` describes. -/
private theorem outputAt_take_drop {out encoded : Slice U8} {bytes : List U8}
    (layout : OutputAt out encoded 0 bytes) :
    encoded.val.take bytes.length = bytes ∧
      encoded.val.drop bytes.length = out.val.drop bytes.length ∧
      encoded.val.length = out.val.length := by
  obtain ⟨len, cells⟩ := layout
  refine ⟨?_, ?_, len⟩
  · apply List.ext_getElem?
    intro pos
    rw [List.getElem?_take]
    by_cases inside : pos < bytes.length
    · simp [inside, cells pos]
    · simp only [inside, ↓reduceIte]
      exact (List.getElem?_eq_none (by omega)).symm
  · apply List.ext_getElem?
    intro pos
    rw [List.getElem?_drop, List.getElem?_drop, cells]
    simp

/-- RFC 9421 §2.1 steps 2 and 3, and the ASCII rule of §2.1 and §2.5 step 4,
    for one field line value: the translated writer refuses the value with
    `Invalid` exactly when `asciiOctets` refuses the specification's
    `unfold (trimOWS value)`, and otherwise writes exactly those octets at
    the start of the output and leaves the rest of it as it was. -/
theorem field_value_rfc (value out : Slice U8) :
    ((∃ s, SignatureBase.asciiOctets (SignatureBase.unfold
        (SignatureBase.trimOWS (value.val.map fun b => UInt8.ofNat b.val))) = some s) →
      (SignatureBase.unfold (SignatureBase.trimOWS (value.val.map fun b => UInt8.ofNat b.val))).length ≤
        out.val.length →
      ∃ written encoded, signature.value.write_normalized value .Ascii out = .ok (.Ok written, encoded) ∧
        (encoded.val.take written.val).map (fun b => UInt8.ofNat b.val) =
          SignatureBase.unfold (SignatureBase.trimOWS (value.val.map fun b => UInt8.ofNat b.val)) ∧
        encoded.val.drop written.val = out.val.drop written.val ∧
        encoded.val.length = out.val.length) ∧
    (SignatureBase.asciiOctets (SignatureBase.unfold
        (SignatureBase.trimOWS (value.val.map fun b => UInt8.ofNat b.val))) = none →
      (SignatureBase.trimOWS (value.val.map fun b => UInt8.ofNat b.val)).length ≤ out.val.length →
      ∃ encoded, signature.value.write_normalized value .Ascii out = .ok (.Err .Invalid, encoded)) := by
  obtain ⟨trimmed, trim, contents⟩ := trim_field_refines value
  have spec : SignatureBase.trimOWS (value.val.map fieldOctet) = trimmed.val.map fieldOctet := by
    rw [← trimmed_field_value_spec, contents]
  change ((∃ s, SignatureBase.asciiOctets (SignatureBase.unfold
      (SignatureBase.trimOWS (value.val.map fieldOctet))) = some s) → _ → _) ∧
    (SignatureBase.asciiOctets (SignatureBase.unfold
      (SignatureBase.trimOWS (value.val.map fieldOctet))) = none → _ → _)
  rw [spec]
  have scanIff : (∃ bytes, FieldUnfolding .Ascii trimmed.val bytes) ↔
      (∀ c ∈ SignatureBase.unfold (trimmed.val.map fieldOctet), specAscii c = true) := by
    constructor
    · rintro ⟨bytes, unfolding⟩ c member
      rw [← unfolding.unfolds] at member
      obtain ⟨b, inside, rfl⟩ := List.mem_map.mp member
      exact (ascii_allowed b).mpr (unfolding.allowed (by simp) b inside)
    · intro good
      exact field_run_of_ascii trimmed.val.length trimmed.val [] (Nat.le_refl _) (by simp)
        trimmed.val.length (by simp) (by simpa [SignatureBase.unfold] using good)
  have asciiIff : (∃ s, SignatureBase.asciiOctets (SignatureBase.unfold (trimmed.val.map fieldOctet)) = some s) ↔
      (∀ c ∈ SignatureBase.unfold (trimmed.val.map fieldOctet), specAscii c = true) := by
    simp only [SignatureBase.asciiOctets, specAscii]
    split
    · rename_i all
      exact ⟨fun _ => List.all_eq_true.mp all, fun _ => ⟨_, rfl⟩⟩
    · rename_i notAll
      refine ⟨fun ⟨_, h⟩ => by contradiction, fun good => absurd (List.all_eq_true.mpr good) notAll⟩
  have trimBound : trimmed.val.length ≤ value.val.length := by
    rw [contents]
    simp only [trimmedFieldValue, List.length_reverse]
    exact (List.dropWhile_sublist (l := (value.val.dropWhile fieldOws).reverse) fieldOws).length_le.trans
      (by simpa using (List.dropWhile_sublist (l := value.val) fieldOws).length_le)
  have spec' : SignatureBase.trimOWS (value.val.map fun b => UInt8.ofNat b.val) =
      trimmed.val.map fieldOctet := spec
  refine ⟨fun accepted room => ?_, fun refused room => ?_⟩
  · rw [spec'] at room
    obtain ⟨bytes, unfolding⟩ := scanIff.mpr (asciiIff.mp accepted)
    have same := unfolding.unfolds
    have lengthEq : bytes.length = (SignatureBase.unfold (trimmed.val.map fieldOctet)).length := by
      rw [← same, List.length_map]
    obtain ⟨written, encoded, run, count, layout⟩ :=
      write_normalized_loop_refines .Ascii trimmed unfolding out 0#usize 0#usize 0#usize
        (by simp) (by simp) (by simp) (by simp [List.slice]) (by simp; omega)
    obtain ⟨front, rest, len⟩ := outputAt_take_drop (by simpa using layout)
    refine ⟨written, encoded, by simp [signature.value.write_normalized, trim, run], ?_, ?_, len⟩
    · have zero : (0#usize).val + bytes.length = bytes.length := by simp
      rw [count, zero, front, spec']; exact same
    · have zero : (0#usize).val + bytes.length = bytes.length := by simp
      rw [count, zero]; exact rest
  · rw [spec'] at room
    have none : ¬ ∃ bytes, FieldRun .Ascii [] trimmed.val bytes := by
      intro found
      have good := scanIff.mp found
      obtain ⟨s, eq⟩ := asciiIff.mpr good
      rw [refused] at eq
      contradiction
    have roomTrim : trimmed.val.length ≤ out.val.length := by
      simpa using room
    obtain ⟨encoded, loop⟩ := write_normalized_loop_refuses trimmed trimmed.val.length [] trimmed.val
      (Nat.le_refl _) none out 0#usize 0#usize 0#usize (by simp) (by simp) (by simp)
      (by simp [List.slice]) (by simp; omega)
    exact ⟨encoded, by simp [signature.value.write_normalized, trim, loop]⟩

/-- A field line value has a scan exactly when `asciiOctets` accepts the
    specification's `unfold (trimOWS value)` (RFC 9421 §2.1). -/
theorem ascii_field_unfolding_iff (value : List U8) :
    (∃ bytes, FieldUnfolding .Ascii (trimmedFieldValue value) bytes) ↔
      ∃ s, SignatureBase.asciiOctets
        (SignatureBase.unfold (SignatureBase.trimOWS (value.map fieldOctet))) = some s := by
  rw [← trimmed_field_value_spec]
  have asciiIff : (∃ s, SignatureBase.asciiOctets
      (SignatureBase.unfold ((trimmedFieldValue value).map fieldOctet)) = some s) ↔
      (∀ c ∈ SignatureBase.unfold ((trimmedFieldValue value).map fieldOctet), specAscii c = true) := by
    simp only [SignatureBase.asciiOctets, specAscii]
    split
    · rename_i all
      exact ⟨fun _ => List.all_eq_true.mp all, fun _ => ⟨_, rfl⟩⟩
    · rename_i notAll
      refine ⟨fun ⟨_, h⟩ => by contradiction, fun good => absurd (List.all_eq_true.mpr good) notAll⟩
  rw [asciiIff]
  constructor
  · rintro ⟨bytes, unfolding⟩ c member
    rw [← unfolding.unfolds] at member
    obtain ⟨b, inside, rfl⟩ := List.mem_map.mp member
    exact (ascii_allowed b).mpr (unfolding.allowed (by simp) b inside)
  · intro good
    exact field_run_of_ascii (trimmedFieldValue value).length (trimmedFieldValue value) []
      (Nat.le_refl _) (by simp) (trimmedFieldValue value).length (by simp)
      (by simpa [SignatureBase.unfold] using good)

end HttpsigInterface
