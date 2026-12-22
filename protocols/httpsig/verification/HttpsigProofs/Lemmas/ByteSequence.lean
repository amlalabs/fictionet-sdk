module

public import HttpsigProofs.Lemmas.Lexical
public import FictionetProtoHttpsig.Groups.sf_lower
public import FictionetProtoHttpsig.Groups.sf_payload_Reader_bytes
public import FictionetProtoHttpsig.Groups.sf_payload_base64_digits
public import FictionetProtoHttpsig.Groups.sf_payload_scan_base64_loop0
public import FictionetProtoHttpsig.Groups.sf_payload_sextet
import all FictionetProtoHttpsig.Groups.sf_Reader
import all FictionetProtoHttpsig.Groups.sf_Reader_bare
import all FictionetProtoHttpsig.Groups.sf_Reader_peek
import all FictionetProtoHttpsig.Groups.sf_digit
import all FictionetProtoHttpsig.Groups.sf_lower
import all FictionetProtoHttpsig.Groups.sf_payload_Reader_bytes
import all FictionetProtoHttpsig.Groups.sf_payload_base64_digits
import all FictionetProtoHttpsig.Groups.sf_payload_check_padding
import all FictionetProtoHttpsig.Groups.sf_payload_scan_base64_loop0
import all FictionetProtoHttpsig.Groups.sf_payload_sextet

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

def digit64 (c : Char) : Bool := (StructuredFields.sextet c).isSome
def pad64 (c : Char) : Bool := c == '='

private def sextetValue (c : U8) : Nat :=
  if (c >= 65#u8) && (c <= 90#u8) then c.val - 65
  else if (c >= 97#u8) && (c <= 122#u8) then c.val - 97 + 26
  else if (c >= 48#u8) && (c <= 57#u8) then c.val - 48 + 52
  else if c = 43#u8 then 62
  else if c = 47#u8 then 63
  else 64

private theorem sextet_translation (c : U8) :
    ∃ v, sf.payload.sextet c = .ok v ∧ v.val = sextetValue c := by
  unfold sf.payload.sextet sextetValue
  split
  · rename_i h
    have bound : 65#u8 ≤ c := by simp_all
    obtain ⟨v, run, value⟩ := returns (U8.sub_spec (x := c) (y := 65#u8) (by scalar_tac))
    exact ⟨v, run, value.1⟩
  · simp only [sf.lower, bind_ok]
    split
    · rename_i h
      have bound : 97#u8 ≤ c := by simp_all
      have upper : c ≤ 122#u8 := by simp_all
      obtain ⟨diff, sub, diffVal⟩ := returns (U8.sub_spec (x := c) (y := 97#u8) (by scalar_tac))
      obtain ⟨v, add, val⟩ := returns (U8.add_spec (x := diff) (y := 26#u8) (by scalar_tac))
      exact ⟨v, by simp [sub, add, bind_ok], by simpa [diffVal] using val⟩
    · simp only [sf.digit, bind_ok]
      split
      · rename_i h
        have bound : 48#u8 ≤ c := by simp_all
        have upper : c ≤ 57#u8 := by simp_all
        obtain ⟨diff, sub, diffVal⟩ := returns (U8.sub_spec (x := c) (y := 48#u8) (by scalar_tac))
        obtain ⟨v, add, val⟩ := returns (U8.add_spec (x := diff) (y := 52#u8) (by scalar_tac))
        exact ⟨v, by simp [sub, add, bind_ok], by simpa [diffVal] using val⟩
      · split
        · exact ⟨_, rfl, rfl⟩
        · exact ⟨_, rfl, rfl⟩
        · rename_i notPlus notSlash
          have plus : c ≠ 43#u8 := notPlus
          have slash : c ≠ 47#u8 := notSlash
          exact ⟨_, rfl, by simp [plus, slash]⟩

private theorem byte64 (c : U8) :
    (∃ v, sf.payload.sextet c = .ok v ∧ decide (v < 64#u8) = digit64 (charOf c)) ∧
    (charOf c = '=' ↔ c = 61#u8) ∧ (charOf c = ':' ↔ c = 58#u8) := by
  let octet (i : Fin 256) : U8 := U8.ofNatCore i.val i.isLt
  have checked : ∀ i : Fin 256,
      decide (sextetValue (octet i) < 64) = digit64 (charOf (octet i)) ∧
      (charOf (octet i) = '=' ↔ octet i = 61#u8) ∧
      (charOf (octet i) = ':' ↔ octet i = 58#u8) := by decide +kernel
  let i : Fin 256 := ⟨c.val, by scalar_tac⟩
  have eq : octet i = c := by
    apply UScalar.eq_imp
    simp [octet, i]
  obtain ⟨cls, pad, colon⟩ := checked i
  rw [eq] at cls pad colon
  obtain ⟨v, run, value⟩ := sextet_translation c
  refine ⟨⟨v, run, ?_⟩, pad, colon⟩
  simpa [UScalar.lt_equiv, value] using cls

private theorem advance64 (input : Slice U8) (pos : Usize) (c : U8) (rest : List U8)
    (dropEq : input.val.drop pos.val = c :: rest) :
    ∃ next : Usize, (pos + 1#usize) = Aeneas.Std.Result.ok next ∧ next.val = pos.val + 1 ∧
      input.val.drop next.val = rest := by
  have inside : pos.val < input.val.length := by
    by_contra! empty
    simp [List.drop_eq_nil_of_le empty] at dropEq
  have cap := Slice.length_ineq input
  obtain ⟨next, step, val⟩ := returns
    (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
  have nextVal : next.val = pos.val + 1 := val
  refine ⟨next, step, nextVal, ?_⟩
  rw [nextVal]
  exact (List.cons.inj ((List.drop_eq_getElem_cons inside).symm.trans dropEq)).2

private theorem scan_digits64 (input : Slice U8) (pos : Usize) :
    PrefixScan input digit64 pos (input.val.drop pos.val) (sf.payload.scan_base64_loop0 input pos) := by
  apply scan_prefix_with_work digit64 (sf.payload.scan_base64_loop0 input) input (by decide) _ _ _ rfl
  intro cursor
  rw [sf.payload.scan_base64_loop0]
  obtain ⟨v, run, cls⟩ := (byte64 (((input.val.drop cursor.val).head?).getD 0#u8)).1
  simp only [byte_from_drop, bind_ok, run, ← cls, decide_eq_true_eq]

private theorem scan_padding64 (input : Slice U8) (pos : Usize) :
    PrefixScan input pad64 pos (input.val.drop pos.val) (sf.payload.scan_base64_loop1 input pos) := by
  apply scan_prefix_with_work pad64 (sf.payload.scan_base64_loop1 input) input (by decide) _ _ _ rfl
  intro cursor
  rw [sf.payload.scan_base64_loop1]
  simp [byte_from_drop, bind_ok, pad64, (byte64 _).2.1]

/-- The two translated Base64 scans advance through disjoint extents.
    Each contributes a terminal guard, even when the following padding
    check or closing delimiter rejects the Byte Sequence. -/
theorem scan_base64_work (input : Slice U8) (pos : Usize) (inside : pos.val ≤ input.val.length) :
    ∃ digitEnd stop,
      sf.payload.scan_base64 input pos = .ok (digitEnd, stop) ∧
      pos.val ≤ digitEnd.val ∧ digitEnd.val ≤ stop.val ∧ stop.val ≤ input.val.length ∧
      prefixScanWork digit64 (input.val.drop pos.val) +
        prefixScanWork pad64 (input.val.drop digitEnd.val) = stop.val - pos.val + 2 ∧
      prefixScanWork digit64 (input.val.drop pos.val) +
        prefixScanWork pad64 (input.val.drop digitEnd.val) ≤ input.val.length - pos.val + 2 := by
  obtain ⟨digitEnd, digits, digitPos, _, digitWork, digitBound⟩ := scan_digits64 input pos
  obtain ⟨stop, padding, padPos, _, padWork, padBound⟩ := scan_padding64 input digitEnd
  simp only [List.length_drop] at digitBound padBound
  refine ⟨digitEnd, stop, by simp [sf.payload.scan_base64, digits, padding, bind_ok],
    by omega, by omega, by omega, by omega, by omega⟩

private def padding64 (digits pads : Nat) : Prop :=
  digits % 4 ≠ 1 ∧ (pads = 0 ∨ (digits % 4 ≠ 0 ∧ pads ≤ 4 - digits % 4))

private instance (digits pads : Nat) : Decidable (padding64 digits pads) :=
  inferInstanceAs (Decidable (_ ∧ (_ ∨ (_ ∧ _))))

private theorem translated_padding64 (digits pads : Usize) :
    sf.payload.check_padding digits pads =
      .ok (if padding64 digits.val pads.val then .Ok () else .Err .Syntax) := by
  obtain ⟨rest, rem, restVal⟩ := returns
    (Usize.rem_spec digits (y := 4#usize) (by decide))
  have value : rest.val = digits.val % 4 := restVal
  have bound : rest.val < 4 := value ▸ Nat.mod_lt _ (by decide)
  rw [sf.payload.check_padding, rem, bind_ok]
  simp only [show rest = 1#usize ↔ rest.val = 1 from UScalar.eq_equiv _ _,
    show rest = 0#usize ↔ rest.val = 0 from UScalar.eq_equiv _ _,
    show pads ≠ 0#usize ↔ pads.val ≠ 0 from not_congr (UScalar.eq_equiv _ _),
    bne_iff_ne, padding64, ← value]
  by_cases one : rest.val = 1
  · simp [one]
  · by_cases noPad : pads.val = 0
    · simp [one, noPad]
    · by_cases zero : rest.val = 0
      · simp [noPad, zero]
      · obtain ⟨left, sub, leftVal⟩ := returns
          (Usize.sub_spec (x := 4#usize) (y := rest) (by scalar_tac))
        have remaining : left.val = 4 - rest.val := leftVal.1
        by_cases fits : pads.val ≤ 4 - rest.val
        · have less : ¬4 - rest.val < pads.val := Nat.not_lt.mpr fits
          simp [one, noPad, zero, sub, bind_ok, UScalar.lt_equiv, fits, remaining, less]
        · simp [one, noPad, zero, sub, bind_ok, UScalar.lt_equiv, fits, remaining,
            Nat.not_le.mp fits]

private def WellPadded64 (wire : List Char) : Prop :=
  let (digits, pads) := StructuredFields.takeWhile digit64 wire
  pads.all pad64 = true ∧ padding64 digits.length pads.length

private theorem decode64_shape (wire : List Char) :
    (StructuredFields.decode64 wire).isSome = true ↔ WellPadded64 wire := by
  fun_induction StructuredFields.decode64 wire
  case case1 => simp [WellPadded64, StructuredFields.takeWhile, padding64]
  case case2 a b =>
    cases ha : StructuredFields.sextet a <;> cases hb : StructuredFields.sextet b <;>
      simp [WellPadded64, StructuredFields.takeWhile, padding64, digit64, ha, hb]
  case case3 a b =>
    cases ha : StructuredFields.sextet a <;> cases hb : StructuredFields.sextet b <;>
      simp [WellPadded64, StructuredFields.takeWhile, padding64, digit64, pad64, ha, hb,
        show StructuredFields.sextet '=' = none from rfl]
  case case4 a b =>
    cases ha : StructuredFields.sextet a <;> cases hb : StructuredFields.sextet b <;>
      simp [WellPadded64, StructuredFields.takeWhile, padding64, digit64, pad64, ha, hb,
        show StructuredFields.sextet '=' = none from rfl]
  case case5 a b c hc =>
    cases ha : StructuredFields.sextet a <;> cases hb : StructuredFields.sextet b <;>
      cases hcs : StructuredFields.sextet c <;>
      simp [WellPadded64, StructuredFields.takeWhile, padding64, digit64, pad64, ha, hb, hcs]
    exact hc
  case case6 a b c hc =>
    cases ha : StructuredFields.sextet a <;> cases hb : StructuredFields.sextet b <;>
      cases hcs : StructuredFields.sextet c <;>
      simp [WellPadded64, StructuredFields.takeWhile, padding64, digit64, pad64, ha, hb, hcs,
        show StructuredFields.sextet '=' = none from rfl]
    exact hc
  case case7 a b c d rest hcc hdc ih =>
    cases ha : StructuredFields.sextet a <;> cases hb : StructuredFields.sextet b <;>
      cases hc : StructuredFields.sextet c <;> cases hd : StructuredFields.sextet d <;>
      simp [WellPadded64, StructuredFields.takeWhile, padding64, digit64, pad64, ha, hb, hc, hd] at ih ⊢
    · exact fun ce de _ nil => hcc ce de nil
    · exact fun ce de _ nil => hcc ce de nil
    · exact fun de _ nil => hdc de nil
    · have modFour : ((StructuredFields.takeWhile digit64 rest).1.length + 1 + 1 + 1 + 1) % 4 =
          (StructuredFields.takeWhile digit64 rest).1.length % 4 := by omega
      rw [modFour, ← ih]
      cases StructuredFields.decode64 rest <;> rfl
  case case8 wire noEmpty noTwo _ _ noThree _ noFour =>
    rcases wire with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩
    · exact False.elim (noEmpty rfl)
    · cases h : StructuredFields.sextet a <;>
        simp [WellPadded64, StructuredFields.takeWhile, padding64, digit64, h]
    · exact False.elim (noTwo a b rfl)
    · exact False.elim (noThree a b c rfl)
    · exact False.elim (noFour a b c d tail rfl)

private theorem scan64_facts {test : Char → Bool} {wire found rest : List Char}
    (scan : StructuredFields.Scan test wire found rest) :
    wire = found ++ rest ∧ found.all test = true := by
  induction scan with
  | endOfInput => exact ⟨rfl, rfl⟩
  | stop => exact ⟨rfl, rfl⟩
  | next matched _ ih => simp [matched, ih.1, ih.2]

private theorem scan64_append (test : Char → Bool) (found rest : List Char)
    (valid : found.all test = true)
    (stop : match rest with | [] => True | c :: _ => test c = false) :
    StructuredFields.takeWhile test (found ++ rest) = (found, rest) := by
  induction found with
  | nil =>
    cases rest with
    | nil => rfl
    | cons c rest => simp [StructuredFields.takeWhile, stop]
  | cons c found ih =>
    simp only [List.all_cons, Bool.and_eq_true] at valid
    simp [StructuredFields.takeWhile, valid.1, ih valid.2]

private theorem all64_imp {p q : Char → Bool} (wire : List Char)
    (all : wire.all p = true) (imp : ∀ c, p c = true → q c = true) :
    wire.all q = true := by
  induction wire with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at all ⊢
    exact ⟨imp c all.1, ih all.2⟩

private theorem digit64_not_colon (c : Char) (h : digit64 c = true) : (c != ':') = true := by
  by_cases eq : c = ':'
  · subst c
    contradiction
  · simp [eq]

private theorem pad64_not_colon (c : Char) (h : pad64 c = true) : (c != ':') = true := by
  have eq : c = '=' := by simpa [pad64] using h
  subst c
  rfl

private theorem split_digits64 (digits pads rest : List Char)
    (hd : digits.all digit64 = true) (hp : pads.all pad64 = true)
    (stop : match rest with | [] => True | c :: _ => digit64 c = false) :
    StructuredFields.takeWhile digit64 (digits ++ pads ++ rest) = (digits, pads ++ rest) := by
  rw [List.append_assoc]
  apply scan64_append digit64 _ _ hd
  cases pads with
  | nil => exact stop
  | cons c pads =>
    simp only [List.all_cons, Bool.and_eq_true] at hp
    have eq : c = '=' := by simpa [pad64] using hp.1
    subst c
    rfl

private theorem byte_bare_shape (digits pads tail : List Char)
    (hd : digits.all digit64 = true) (hp : pads.all pad64 = true) :
    StructuredFields.bare (':' :: (digits ++ pads ++ ':' :: tail)) =
      (do
        let value ← StructuredFields.decode64 (digits ++ pads)
        some (.bytes value, tail)) := by
  have all : (digits ++ pads).all (· != ':') = true := by
    simp [all64_imp _ hd digit64_not_colon, all64_imp _ hp pad64_not_colon]
  have scanned := scan64_append (· != ':') (digits ++ pads) (':' :: tail) all rfl
  rw [StructuredFields.bare.eq_3, scanned]
  rfl

private theorem byte_bare_accept (body : List Char) (value : List UInt8) (tail : List Char)
    (parsed : StructuredFields.bare (':' :: body) = some (.bytes value, tail)) :
    ∃ digits pads, StructuredFields.takeWhile digit64 body = (digits, pads ++ ':' :: tail) ∧
      StructuredFields.takeWhile pad64 (pads ++ ':' :: tail) = (pads, ':' :: tail) ∧
      padding64 digits.length pads.length := by
  rw [StructuredFields.bare.eq_3] at parsed
  have facts := scan64_facts (StructuredFields.takeWhile_sound (· != ':') body)
  rcases h : StructuredFields.takeWhile (· != ':') body with ⟨encoded, rest⟩
  rw [h] at facts
  simp only at facts
  rw [h] at parsed
  cases rest with
  | nil => simp at parsed
  | cons c rest =>
    by_cases cEq : c = ':'
    · subst c
      cases decode : StructuredFields.decode64 encoded with
      | none => simp [decode] at parsed
      | some octets =>
        simp [decode] at parsed
        obtain ⟨_, rfl⟩ := parsed
        have shape : WellPadded64 encoded := (decode64_shape _).mp (by simp [decode])
        have split := scan64_facts (StructuredFields.takeWhile_sound digit64 encoded)
        rcases hd : StructuredFields.takeWhile digit64 encoded with ⟨digits, pads⟩
        rw [hd] at split
        simp only at split
        obtain ⟨hp, valid⟩ : pads.all pad64 = true ∧ padding64 digits.length pads.length := by
          simpa [WellPadded64, hd] using shape
        refine ⟨digits, pads, ?_, scan64_append pad64 _ _ hp rfl, valid⟩
        rw [facts.1, split.1]
        exact split_digits64 _ _ _ split.2 hp rfl
    · simp [cEq] at parsed

private theorem take64 (reader : sf.Reader) (input : Slice U8) :
    if ((input.val.drop reader.at.val).map charOf).head? = some ':' then
      ∃ next : Usize, sf.Reader.take reader input 58#u8 =
        .ok (.Ok (), { reader with «at» := next }) ∧
        next.val = reader.at.val + 1 ∧
        (input.val.drop next.val).map charOf =
          ((input.val.drop reader.at.val).map charOf).tail
    else sf.Reader.take reader input 58#u8 = .ok (.Err .Syntax, reader) := by
  cases h : input.val.drop reader.at.val with
  | nil =>
    have len := congrArg List.length h
    simp only [List.length_drop, List.length_nil] at len
    have past : input.val.length ≤ reader.at.val := by omega
    have bound : Slice.len input ≤ reader.at := (UScalar.le_equiv _ _).mpr (by simpa)
    simp [sf.Reader.take, bound]
  | cons c rest =>
    have inside : reader.at.val < input.val.length := by
      by_contra! past
      simp [List.drop_eq_nil_of_le past] at h
    have bound : ¬Slice.len input ≤ reader.at :=
      fun le => (Nat.not_le_of_lt inside) (by simpa using (UScalar.le_equiv _ _).mp le)
    have first : input.val[reader.at.val] = c := by
      exact (List.cons.inj ((List.drop_eq_getElem_cons inside).symm.trans h)).1
    simp only [List.map_cons, List.head?_cons, Option.some.injEq, (byte64 c).2.2,
      List.tail_cons]
    by_cases eq : c = 58#u8
    · obtain ⟨next, add, value, suffix⟩ := advance64 input reader.at c rest h
      rw [ite_eq_left eq]
      exact ⟨next, by simp [sf.Reader.take, bound, Slice.index_usize,
        inside, first, bind_ok, add, eq], value, congrArg (List.map charOf) suffix⟩
    · have value : c.val ≠ 58 := fun h => eq (by apply UScalar.eq_imp; exact h)
      simp [sf.Reader.take, bound, Slice.index_usize, inside, first, bind_ok, eq, value]

private theorem branch_ok {α : Type} (x : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := sf.Error) (.Ok x) =
      .ok (.Continue x) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := sf.Error) x)
  exact run

private theorem branch_syntax {α : Type} :
    core.result.Result.Insts.CoreOpsTry.branch (T := α) (.Err sf.Error.Syntax) =
      .ok (.Break (.Err sf.Error.Syntax)) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := α) sf.Error.Syntax)
  exact run

private theorem residual_syntax (α : Type) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      α (core.convert.FromSame sf.Error) (.Err .Syntax) = .ok (.Err .Syntax) := by
  obtain ⟨_, run, rfl⟩ := returns
    (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual_Err.spec
      α (core.convert.FromSame sf.Error) .Syntax .Syntax rfl)
  exact run

private theorem bare_bytes64 (reader : sf.Reader) (input : Slice U8)
    (opening : sf.byte input reader.at = .ok 58#u8) :
    sf.Reader.bare reader input = (do
      let (r, next) ← sf.payload.Reader.bytes reader input
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue span => .ok (.Ok (.Bytes span), next)
      | .Break residual =>
        let err ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          sf.Bare (core.convert.FromSame sf.Error) residual
        .ok (err, next)) := by
  simp only [sf.Reader.bare, sf.Reader.peek, opening, bind_ok]
  rfl

/-- The two Base64 scans reached after the opening colon. -/
def ByteSequenceScanRun (input : Slice U8) (reader next : sf.Reader) (work : Nat) : Prop :=
  ∃ start digitEnd finish,
    sf.Reader.take reader input 58#u8 = .ok (.Ok (), {reader with «at» := start}) ∧
    start.val = reader.at.val + 1 ∧
    sf.payload.scan_base64 input start = .ok (digitEnd, finish) ∧
    start.val ≤ finish.val ∧ finish.val ≤ next.at.val ∧ work = finish.val - start.val + 2 ∧
    work = prefixScanWork digit64 (input.val.drop start.val) +
      prefixScanWork pad64 (input.val.drop digitEnd.val)

theorem byte_sequence_scan_run_bound (trace : ByteSequenceScanRun input reader next work) :
    work ≤ next.at.val - reader.at.val + 1 := by
  obtain ⟨start, digitEnd, finish, _, advance, _, scanned, within, count, _⟩ := trace
  omega

/-- The translated Byte Sequence parser agrees with the RFC model on acceptance
    and returns the encoded body span and the position after the closing colon. -/
theorem byte_sequence_refines_with_work (reader : sf.Reader) (input : Slice U8) (body : List U8)
    (opening : input.val.drop reader.at.val = 58#u8 :: body) :
    ∃ result next, sf.Reader.bare reader input = .ok (result, next) ∧ next.used = reader.used ∧
      reader.at.val < next.at.val ∧ next.at.val ≤ input.val.length ∧
      (∃ work, ByteSequenceScanRun input reader next work) ∧
      match StructuredFields.bare (':' :: body.map charOf) with
      | some (.bytes value, tail) =>
        ∃ start finish : Usize, result = .Ok (.Bytes ⟨start, finish⟩) ∧
          start.val = reader.at.val + 1 ∧ start.val ≤ finish.val ∧ finish.val + 1 = next.at.val ∧
          next.at.val ≤ input.val.length ∧ (input.val.drop next.at.val).map charOf = tail ∧
          StructuredFields.decode64
            (((input.val.drop start.val).take (finish.val - start.val)).map charOf) = some value
      | _ => result = .Err .Syntax := by
  have peek : sf.byte input reader.at = .ok 58#u8 := by
    simp [byte_from_drop, opening]
  have first : (input.val.drop reader.at.val).map charOf = ':' :: body.map charOf := by
    rw [opening]
    rfl
  have taken := take64 reader input
  simp only [first, List.head?_cons, eq_self, ite_true, List.tail_cons] at taken
  obtain ⟨start, openRead, startVal, startSuffix⟩ := taken
  obtain ⟨digitEnd, scanD, digitVal, digitSuffix, digitWork, _⟩ := scan_digits64 input start
  rcases digitSplit : StructuredFields.takeWhile digit64 (body.map charOf) with ⟨digits, afterDigits⟩
  rw [startSuffix, digitSplit] at digitVal digitSuffix
  obtain ⟨finish, scanP, finishVal, finishSuffix, paddingWork, _⟩ := scan_padding64 input digitEnd
  rcases padSplit : StructuredFields.takeWhile pad64 afterDigits with ⟨pads, afterPads⟩
  rw [digitSuffix, padSplit] at finishVal finishSuffix
  have digitPos : digitEnd.val = start.val + digits.length := digitVal
  have finishPos : finish.val = digitEnd.val + pads.length := finishVal
  obtain ⟨digitCount, digitSub, digitCountVal⟩ := returns
    (Usize.sub_spec (x := digitEnd) (y := start) (by scalar_tac))
  obtain ⟨padCount, padSub, padCountVal⟩ := returns
    (Usize.sub_spec (x := finish) (y := digitEnd) (by scalar_tac))
  have digitLen : digitCount.val = digits.length := by omega
  have padLen : padCount.val = pads.length := by omega
  have scanRun : sf.payload.scan_base64 input start = .ok (digitEnd, finish) := by
    simp [sf.payload.scan_base64, scanD, scanP, bind_ok]
  have scanTrace (next : sf.Reader) (within : finish.val ≤ next.at.val) :
      ∃ work, ByteSequenceScanRun input reader next work :=
    ⟨_, ⟨start, digitEnd, finish, openRead, startVal, scanRun, by omega, within, by omega, rfl⟩⟩
  have check := translated_padding64 digitCount padCount
  rw [digitLen, padLen] at check
  have bareRun := bare_bytes64 reader input peek
  have finishBound : finish.val ≤ input.val.length := by
    have openLen := congrArg List.length opening
    simp only [List.length_drop, List.length_cons] at openLen
    have bodyLen := congrArg List.length startSuffix
    simp only [List.length_map, List.length_drop] at bodyLen
    have hd := scan64_facts (StructuredFields.takeWhile_sound digit64 (body.map charOf))
    have hp := scan64_facts (StructuredFields.takeWhile_sound pad64 afterDigits)
    rw [digitSplit] at hd
    rw [padSplit] at hp
    have allLen : body.length = digits.length + pads.length + afterPads.length := by
      have combined : body.map charOf = digits ++ pads ++ afterPads := by
        rw [hd.1, hp.1, List.append_assoc]
      simpa only [List.length_map, List.length_append] using congrArg List.length combined
    omega
  let last : sf.Reader := { reader with «at» := finish }
  have close := take64 last input
  change (if ((input.val.drop finish.val).map charOf).head? = some ':' then _ else _) at close
  rw [finishSuffix] at close
  have mismatch (invalid : ¬(padding64 digits.length pads.length ∧ afterPads.head? = some ':')) :
      ∀ value tail, StructuredFields.bare (':' :: body.map charOf) ≠ some (.bytes value, tail) := by
    intro value tail parsed
    obtain ⟨ds, ps, dsRun, psRun, valid⟩ := byte_bare_accept _ _ _ parsed
    rw [digitSplit] at dsRun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj dsRun
    rw [padSplit] at psRun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj psRun
    exact invalid ⟨valid, rfl⟩
  have reject (invalid : ¬(padding64 digits.length pads.length ∧ afterPads.head? = some ':'))
      (failed : sf.payload.Reader.bytes reader input = .ok (.Err .Syntax, last)) :
      ∃ result next, sf.Reader.bare reader input = .ok (result, next) ∧ next.used = reader.used ∧
      reader.at.val < next.at.val ∧ next.at.val ≤ input.val.length ∧
      (∃ work, ByteSequenceScanRun input reader next work) ∧
        match StructuredFields.bare (':' :: body.map charOf) with
        | some (.bytes value, tail) =>
          ∃ start finish : Usize, result = .Ok (.Bytes ⟨start, finish⟩) ∧
            start.val = reader.at.val + 1 ∧ start.val ≤ finish.val ∧ finish.val + 1 = next.at.val ∧
            next.at.val ≤ input.val.length ∧ (input.val.drop next.at.val).map charOf = tail ∧
            StructuredFields.decode64
              (((input.val.drop start.val).take (finish.val - start.val)).map charOf) = some value
        | _ => result = .Err .Syntax := by
    refine ⟨.Err .Syntax, last, ?_, rfl, ?_, finishBound, scanTrace last (Nat.le_refl _), ?_⟩
    · simp [bareRun, failed, bind_ok, branch_syntax, residual_syntax]
    · change reader.at.val < finish.val
      omega
    · cases parsed : StructuredFields.bare (':' :: body.map charOf) with
      | none => rfl
      | some pair =>
        obtain ⟨item, tail⟩ := pair
        cases item <;> first | rfl | exact False.elim (mismatch invalid _ _ parsed)
  by_cases valid : padding64 digits.length pads.length
  · by_cases closed : afterPads.head? = some ':'
    · rcases afterPads with _ | ⟨c, tail⟩
      · cases closed
      simp only [List.head?_cons, Option.some.injEq] at closed
      subst c
      have closing := close
      simp only [List.head?_cons, eq_self, ite_true, List.tail_cons] at closing
      obtain ⟨stop, closeRead, stopVal, stopSuffix⟩ := closing
      have hd := scan64_facts (StructuredFields.takeWhile_sound digit64 (body.map charOf))
      have hp := scan64_facts (StructuredFields.takeWhile_sound pad64 afterDigits)
      rw [digitSplit] at hd
      rw [padSplit] at hp
      have bodyEq : body.map charOf = digits ++ pads ++ ':' :: tail := by
        rw [hd.1, hp.1, List.append_assoc]
      have validWire : WellPadded64 (digits ++ pads) := by
        have hd' : StructuredFields.takeWhile digit64 (digits ++ pads) = (digits, pads) := by
          simpa only [List.append_nil] using split_digits64 digits pads [] hd.2 hp.2 trivial
        unfold WellPadded64
        rw [hd']
        exact ⟨hp.2, valid⟩
      have decodeSome := (decode64_shape _).mpr validWire
      cases decode : StructuredFields.decode64 (digits ++ pads) with
      | none => simp [decode] at decodeSome
      | some value =>
        have model : StructuredFields.bare (':' :: body.map charOf) = some (.bytes value, tail) := by
          rw [bodyEq, byte_bare_shape _ _ _ hd.2 hp.2]
          simp [decode]
        have read : sf.payload.Reader.bytes reader input =
            .ok (.Ok ⟨start, finish⟩, { reader with «at» := stop }) := by
          simp [sf.payload.Reader.bytes, openRead, scanRun, digitSub, padSub, check, valid,
            closeRead, last, bind_ok, branch_ok]
        change stop.val = finish.val + 1 at stopVal
        have beforeEnd : stop.val ≤ input.val.length := by
          have mappedLength := congrArg List.length finishSuffix
          simp only [List.length_map, List.length_drop, List.length_cons] at mappedLength
          omega
        refine ⟨.Ok (.Bytes ⟨start, finish⟩), { reader with «at» := stop }, ?_, rfl, ?_, beforeEnd, scanTrace _ (by change finish.val ≤ stop.val; omega), ?_⟩
        · simp [bareRun, read, bind_ok, branch_ok]
        · change reader.at.val < stop.val
          omega
        · rw [model]
          refine ⟨start, finish, rfl, startVal, by omega, stopVal.symm, beforeEnd, stopSuffix, ?_⟩
          have size : finish.val - start.val = (digits ++ pads).length := by
            simp only [List.length_append]
            omega
          rw [List.map_take, startSuffix, size, bodyEq, List.take_left, decode]
    · have failed : sf.payload.Reader.bytes reader input = .ok (.Err .Syntax, last) := by
        rw [ite_eq_right closed] at close
        have closeRead := close
        simp [sf.payload.Reader.bytes, openRead, scanRun, digitSub, padSub, check, valid,
          closeRead, last, bind_ok, branch_ok, branch_syntax, residual_syntax]
      exact reject (fun h => closed h.2) failed
  · have failed : sf.payload.Reader.bytes reader input = .ok (.Err .Syntax, last) := by
      simp [sf.payload.Reader.bytes, openRead, scanRun, digitSub, padSub, check, valid,
        last, bind_ok, branch_ok, branch_syntax, residual_syntax]
    exact reject (fun h => valid h.1) failed

theorem byte_sequence_refines_bounded (reader : sf.Reader) (input : Slice U8) (body : List U8)
    (opening : input.val.drop reader.at.val = 58#u8 :: body) :
    ∃ result next, sf.Reader.bare reader input = .ok (result, next) ∧ next.used = reader.used ∧
      reader.at.val < next.at.val ∧ next.at.val ≤ input.val.length ∧
      match StructuredFields.bare (':' :: body.map charOf) with
      | some (.bytes value, tail) =>
        ∃ start finish : Usize, result = .Ok (.Bytes ⟨start, finish⟩) ∧
          start.val = reader.at.val + 1 ∧ start.val ≤ finish.val ∧ finish.val + 1 = next.at.val ∧
          next.at.val ≤ input.val.length ∧ (input.val.drop next.at.val).map charOf = tail ∧
          StructuredFields.decode64
            (((input.val.drop start.val).take (finish.val - start.val)).map charOf) = some value
      | _ => result = .Err .Syntax := by
  obtain ⟨result, next, run, used, forward, bound, _, correct⟩ :=
    byte_sequence_refines_with_work reader input body opening
  exact ⟨result, next, run, used, forward, bound, correct⟩

/-- The translated Byte Sequence parser agrees with the RFC model on acceptance
    and returns the encoded body span and the position after the closing colon. -/
theorem byte_sequence_refines (reader : sf.Reader) (input : Slice U8) (body : List U8)
    (opening : input.val.drop reader.at.val = 58#u8 :: body) :
    ∃ result next, sf.Reader.bare reader input = .ok (result, next) ∧ next.used = reader.used ∧
      match StructuredFields.bare (':' :: body.map charOf) with
      | some (.bytes value, tail) =>
        ∃ start finish : Usize, result = .Ok (.Bytes ⟨start, finish⟩) ∧
          start.val = reader.at.val + 1 ∧ start.val ≤ finish.val ∧ finish.val + 1 = next.at.val ∧
          next.at.val ≤ input.val.length ∧ (input.val.drop next.at.val).map charOf = tail ∧
          StructuredFields.decode64
            (((input.val.drop start.val).take (finish.val - start.val)).map charOf) = some value
      | _ => result = .Err .Syntax := by
  obtain ⟨result, next, run, used, _, _, model⟩ := byte_sequence_refines_bounded reader input body opening
  exact ⟨result, next, run, used, model⟩

/-- The translated payload validator accepts exactly the RFC-decodable
    Base64 bodies and reports the number of unpadded digits. -/
theorem base64_digits_refines (input : Slice U8) :
    ∃ result, sf.payload.base64_digits input = .ok result ∧
      match StructuredFields.decode64 (input.val.map charOf) with
      | none => result = .Err .Syntax
      | some _ =>
        ∃ count, result = .Ok count ∧
          count.val = (StructuredFields.takeWhile
            (fun c => (StructuredFields.sextet c).isSome) (input.val.map charOf)).1.length ∧
          count.val ≤ input.val.length := by
  let zero : Usize := 0#usize
  obtain ⟨digitEnd, scanD, digitVal, digitSuffix, _, _⟩ := scan_digits64 input zero
  have zeroVal : zero.val = 0 := rfl
  simp only [zeroVal, Nat.zero_add, List.drop_zero] at digitVal digitSuffix
  rcases digitSplit : StructuredFields.takeWhile digit64 (input.val.map charOf) with
    ⟨digits, afterDigits⟩
  rw [digitSplit] at digitVal digitSuffix
  obtain ⟨finish, scanP, finishVal, finishSuffix, _, _⟩ := scan_padding64 input digitEnd
  rcases padSplit : StructuredFields.takeWhile pad64 afterDigits with ⟨pads, afterPads⟩
  rw [digitSuffix, padSplit] at finishVal finishSuffix
  have finishPos : finish.val = digitEnd.val + pads.length := finishVal
  have digitPos : digitEnd.val = digits.length := digitVal
  have scanRun : sf.payload.scan_base64 input zero = .ok (digitEnd, finish) := by
    simp [sf.payload.scan_base64, scanD, scanP, bind_ok]
  have hp := scan64_facts (StructuredFields.takeWhile_sound pad64 afterDigits)
  rw [padSplit] at hp
  have digitBound : digitEnd.val ≤ input.val.length := by
    have ds := scan64_facts (StructuredFields.takeWhile_sound digit64 (input.val.map charOf))
    rw [digitSplit] at ds
    have len := congrArg List.length ds.1
    simp only [List.length_append, List.length_map] at len
    omega
  have finishBound : finish.val ≤ input.val.length := by
    have len := congrArg List.length hp.1
    have suffixLen := congrArg List.length digitSuffix
    simp only [List.length_append] at len
    simp only [List.length_map, List.length_drop] at suffixLen
    change input.val.length - digitEnd.val = afterDigits.length at suffixLen
    omega
  have finished : finish = Slice.len input ↔ afterPads = [] := by
    have len := congrArg List.length finishSuffix
    simp only [List.length_map, List.length_drop] at len
    constructor
    · intro eq
      have atEnd : finish.val = input.val.length := by simpa using congrArg UScalar.val eq
      apply List.length_eq_zero_iff.mp
      omega
    · intro eq
      have nil : afterPads.length = 0 := by simp [eq]
      apply UScalar.eq_imp
      change finish.val = input.val.length
      omega
  have padShape : afterDigits.all pad64 = true ↔ afterPads = [] := by
    constructor
    · intro all
      have scan := scan64_append pad64 afterDigits [] all trivial
      simp only [List.append_nil] at scan
      rw [padSplit] at scan
      exact (Prod.mk.inj scan).2
    · intro eq
      simpa [eq, hp.2] using congrArg (fun wire => wire.all pad64) hp.1
  obtain ⟨padCount, padSub, padCountVal⟩ := returns
    (Usize.sub_spec (x := finish) (y := digitEnd) (by scalar_tac))
  have padLen : padCount.val = pads.length := by omega
  have checked := translated_padding64 digitEnd padCount
  rw [digitPos, padLen] at checked
  have modelShape :
      (StructuredFields.decode64 (input.val.map charOf)).isSome = true ↔
        afterPads = [] ∧ padding64 digits.length pads.length := by
    rw [decode64_shape, WellPadded64, digitSplit]
    show afterDigits.all pad64 = true ∧ padding64 digits.length afterDigits.length ↔ _
    rw [padShape]
    constructor <;> rintro ⟨nil, valid⟩ <;> exact
      ⟨nil, by simpa [show afterDigits = pads by simpa [nil] using hp.1] using valid⟩
  simp only [sf.payload.base64_digits]
  change ∃ result, (do
    let (digitEnd, stop) ← sf.payload.scan_base64 input zero
    if stop != Slice.len input then .ok (core.result.Result.Err sf.Error.Syntax) else
      let count ← stop - digitEnd
      let padding ← sf.payload.check_padding digitEnd count
      let cf ← core.result.Result.Insts.CoreOpsTry.branch padding
      match cf with
      | .Continue _ => .ok (core.result.Result.Ok digitEnd)
      | .Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Usize (core.convert.FromSame sf.Error) residual) = .ok result ∧ _
  cases decoded : StructuredFields.decode64 (input.val.map charOf) with
  | none =>
    refine ⟨.Err .Syntax, ?_, rfl⟩
    by_cases ends : finish = Slice.len input
    · have invalid : ¬padding64 digits.length pads.length :=
        fun valid => by have yes := modelShape.mpr ⟨finished.mp ends, valid⟩; simp [decoded] at yes
      simp [scanRun, padSub, checked, invalid, branch_syntax, residual_syntax]
    · have stopCheck : finish.val ≠ input.val.length := fun h => ends (by apply UScalar.eq_imp; exact h)
      simp [scanRun, stopCheck]
  | some value =>
    obtain ⟨empty, valid⟩ := modelShape.mp (by simp [decoded])
    refine ⟨.Ok digitEnd, ?_, ⟨digitEnd, rfl, ?_, digitBound⟩⟩
    · have stopCheck : finish.val = input.val.length := congrArg UScalar.val (finished.mpr empty)
      simp [scanRun, stopCheck, padSub, checked, valid, branch_ok]
    · change digitEnd.val = (StructuredFields.takeWhile digit64 (input.val.map charOf)).1.length
      exact digitPos.trans (congrArg (fun pair : List Char × List Char => pair.1.length) digitSplit).symm

end HttpsigInterface
