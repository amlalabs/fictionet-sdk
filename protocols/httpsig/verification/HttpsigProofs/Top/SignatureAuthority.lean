module

public import HttpsigProofs.Lemmas.SignatureEquality
import HttpsigProofs.Lemmas.ParameterArena
import all FictionetProtoHttpsig.Groups.signature_value_write_authority_loop0

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_proto_httpsig

namespace HttpsigInterface

/-- The last colon outside a bracketed address is the port separator.
    A closing bracket clears any colons inside the host. -/
def authoritySeparator (size position colon : Nat) : List U8 → Nat
  | [] => colon
  | octet :: rest =>
    let nextColon := if octet = 93#u8 then size else if octet = 58#u8 then position else colon
    authoritySeparator size (position + 1) nextColon rest

private theorem separator_bound (size position colon : Nat) (wire : List U8)
    (within : position + wire.length ≤ size) (known : colon ≤ size) :
    authoritySeparator size position colon wire ≤ size := by
  induction wire generalizing position colon with
  | nil => exact known
  | cons octet rest ih =>
    simp only [authoritySeparator, List.length_cons] at *
    apply ih _ _ (by omega)
    split
    · omega
    · split <;> omega

private theorem separator_refines (authority : Slice U8) (work : Nat) :
    ∀ (pos colon : Usize), authority.val.length - pos.val = work →
      ∃ stop, signature.value.write_authority_loop0 authority pos colon = .ok stop ∧
        stop.val = authoritySeparator authority.val.length pos.val colon.val (authority.val.drop pos.val) := by
  induction work with
  | zero =>
    intro pos colon done
    have ended : authority.val.length ≤ pos.val := by omega
    have outside : ¬pos < Slice.len authority := by simpa using Nat.not_lt_of_ge ended
    refine ⟨colon, ?_, by simp [authoritySeparator, List.drop_eq_nil_of_le ended]⟩
    rw [signature.value.write_authority_loop0.eq_1]
    simp [outside]
  | succ work ih =>
    intro pos colon remaining
    have valid : pos.val < authority.val.length := by omega
    have within : pos < Slice.len authority := by simpa using valid
    obtain ⟨octet, read, found⟩ := returns (Slice.index_usize_spec authority pos valid)
    have max := Slice.length_ineq authority
    obtain ⟨next, advance, advanced⟩ :=
      returns (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
    have step : next.val = pos.val + 1 := advanced
    let newColon := if octet = 93#u8 then Slice.len authority else if octet = 58#u8 then pos else colon
    obtain ⟨stop, finish, count⟩ := ih next newColon (by omega)
    have tail : authority.val.drop pos.val = octet :: authority.val.drop next.val := by
      rw [step, List.drop_eq_getElem_cons valid, found]
    refine ⟨stop, ?_, ?_⟩
    · rw [signature.value.write_authority_loop0.eq_1]
      by_cases bracket : octet = 93#u8
      · have notColon : octet ≠ 58#u8 := by simp [bracket]
        simpa [within, read, bracket, notColon, advance, newColon] using finish
      · by_cases isColon : octet = 58#u8
        · simpa [within, read, bracket, isColon, advance, newColon] using finish
        · simpa [within, read, bracket, isColon, advance, newColon] using finish
    · rw [tail, authoritySeparator, count, step]
      congr 1
      by_cases bracket : octet = 93#u8
      · simp [newColon, bracket]
      · by_cases isColon : octet = 58#u8 <;> simp [newColon, bracket, isColon]

private theorem significant_port_refines (port : Slice U8) (work : Nat) :
    ∀ (pos : Usize), pos.val ≤ port.val.length → port.val.length - pos.val = work →
      ∃ significant, signature.value.write_authority_loop1 port pos = .ok significant ∧
        significant.val ≤ port.val.length ∧
        port.val.drop significant.val = (port.val.drop pos.val).dropWhile (· == 48#u8) := by
  induction work with
  | zero =>
    intro pos valid remaining
    have ended : port.val.length ≤ pos.val := by omega
    have outside : ¬pos < Slice.len port := by simpa using Nat.not_lt_of_ge ended
    refine ⟨pos, ?_, valid, by simp [List.drop_eq_nil_of_le ended]⟩
    rw [signature.value.write_authority_loop1.eq_1]
    simp [outside]
  | succ work ih =>
    intro pos valid remaining
    have bound : pos.val < port.val.length := by omega
    have within : pos < Slice.len port := by simpa using bound
    obtain ⟨octet, read, found⟩ := returns (Slice.index_usize_spec port pos bound)
    have tail : port.val.drop pos.val = octet :: port.val.drop (pos.val + 1) := by
      rw [List.drop_eq_getElem_cons bound, found]
    rw [signature.value.write_authority_loop1.eq_1, tail]
    by_cases zero : octet = 48#u8
    · have max := Slice.length_ineq port
      obtain ⟨next, advance, advanced⟩ :=
        returns (Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
      have step : next.val = pos.val + 1 := advanced
      obtain ⟨stop, finish, used, suffix⟩ := ih next (by omega) (by omega)
      refine ⟨stop, by simp [within, read, zero, advance, finish], used, ?_⟩
      simpa [zero, step] using suffix
    · refine ⟨pos, by simp [within, read, zero], valid, ?_⟩
      rw [tail]
      simp [zero]

def httpScheme : Slice U8 := Array.to_slice (Array.make 4#usize [104#u8, 116#u8, 116#u8, 112#u8])

def httpsScheme : Slice U8 := Array.to_slice (Array.make 5#usize [104#u8, 116#u8, 116#u8, 112#u8, 115#u8])

def defaultPortOctets (scheme : List U8) : Slice U8 :=
  if scheme.map lowercaseOctet = httpScheme.val then Array.to_slice (Array.make 2#usize [56#u8, 48#u8])
  else if scheme.map lowercaseOctet = httpsScheme.val then Array.to_slice (Array.make 3#usize [52#u8, 52#u8, 51#u8])
  else Array.to_slice (Std.Array.empty U8)

def omitAuthorityPort (port defaultPort : List U8) : Prop :=
  port = [] ∨ (port.dropWhile (· == 48#u8) = defaultPort ∧ defaultPort ≠ [])

instance (port defaultPort : List U8) : Decidable (omitAuthorityPort port defaultPort) :=
  inferInstanceAs (Decidable (port = [] ∨ (port.dropWhile (· == 48#u8) = defaultPort ∧ defaultPort ≠ [])))

/-- Extract the authority to be lowercased, omitting empty and default ports.
    The source spelling of any other port remains part of the value. -/
def authorityBeforeLowercase (authority scheme : List U8) : List U8 :=
  let colon := authoritySeparator authority.length 0 authority.length authority
  if colon = authority.length then authority
  else if omitAuthorityPort (authority.drop (colon + 1)) (defaultPortOctets scheme).val then authority.take colon
  else authority

private def readDefaultPort (scheme : Slice U8) : Result (Slice U8) := do
  let usingHttp ← signature.value.equal_ci scheme httpScheme
  if usingHttp then .ok (Array.to_slice (Array.make 2#usize [56#u8, 48#u8]))
  else
    let usingHttps ← signature.value.equal_ci scheme httpsScheme
    if usingHttps then .ok (Array.to_slice (Array.make 3#usize [52#u8, 52#u8, 51#u8]))
    else .ok (Array.to_slice (Std.Array.empty U8))

private theorem expected_port_dispatch (scheme : Slice U8) :
    readDefaultPort scheme = .ok (defaultPortOctets scheme.val) := by
  by_cases usingHttp : scheme.val.map lowercaseOctet = httpScheme.val
  · simp [readDefaultPort, equal_ci_refines, defaultPortOctets, usingHttp]
  · simp only [readDefaultPort, equal_ci_refines, bind_ok, decide_eq_true_eq, defaultPortOctets, ite_eq_right usingHttp]
    split <;> rfl

private theorem authority_select_refines (authority scheme out : Slice U8) :
    ∃ selected, signature.value.write_authority authority scheme out =
      signature.value.write_lowercase selected out ∧
      selected.val = authorityBeforeLowercase authority.val scheme.val := by
  obtain ⟨colon, scan, pos⟩ := separator_refines authority authority.val.length 0#usize
    (Slice.len authority) (by simp)
  let sep := authoritySeparator authority.val.length 0 authority.val.length authority.val
  have separator : colon.val = sep := by simpa [sep] using pos
  have bounded : sep ≤ authority.val.length := separator_bound _ _ _ _ (by simp) (by rfl)
  by_cases absent : colon = Slice.len authority
  · have noneHere : sep = authority.val.length := by simpa [absent] using separator.symm
    refine ⟨authority, by simp [signature.value.write_authority, scan, absent], ?_⟩
    simp [authorityBeforeLowercase, ← show sep = authoritySeparator _ _ _ _ from rfl, noneHere]
  · have distinct : sep ≠ authority.val.length := by
      intro equal
      apply absent
      apply UScalar.eq_imp
      simpa [separator] using equal
    have limit : colon.val < authority.val.length := by omega
    have max := Slice.length_ineq authority
    obtain ⟨portStart, increment, startVal⟩ :=
      returns (Usize.add_spec (x := colon) (y := 1#usize) (by scalar_tac))
    have portOffset : portStart.val = sep + 1 := by simpa [separator] using startVal
    obtain ⟨port, portRun, octets, _⟩ := returns
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨portStart⟩ authority (by simp; omega))
    have portBytes : port.val = authority.val.drop (sep + 1) := by simpa [portOffset] using octets
    obtain ⟨significant, leadingZeroes, significantBound, significantDigits⟩ :=
      significant_port_refines port port.val.length 0#usize (by simp) (by simp)
    obtain ⟨digits, digitsRun, digitsBytes, _⟩ := returns
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨significant⟩ port (by simpa))
    have portDigits : digits.val = port.val.dropWhile (· == 48#u8) := by
      simpa using digitsBytes.trans (by simpa using significantDigits)
    obtain ⟨host, hostRun, hostBytes, _⟩ := returns
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨colon⟩ authority (by simp; omega))
    have hostSlice : host.val = authority.val.take sep := by simpa [separator] using hostBytes
    let expected := defaultPortOctets scheme.val
    have compare := signature_equal_refines digits expected
    let selected := if omitAuthorityPort port.val expected.val then host else authority
    refine ⟨selected, ?_, ?_⟩
    · have beforeChoice :
          signature.value.write_authority authority scheme out =
            (do
              let expected ← readDefaultPort scheme
              let significant ← signature.value.write_authority_loop1 port 0#usize
              let empty ← core.slice.Slice.is_empty port
              if empty then
                let host ← core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨colon⟩ authority
                signature.value.write_lowercase host out
              else
                let digits ← core.slice.index.SliceIndexRangeFromUsizeSlice.index ⟨significant⟩ port
                let same ← signature.equal digits expected
                if same then
                  let noDefault ← core.slice.Slice.is_empty expected
                  if noDefault then signature.value.write_lowercase authority out
                  else
                    let host ← core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨colon⟩ authority
                    signature.value.write_lowercase host out
                else signature.value.write_lowercase authority out) := by
        simp [signature.value.write_authority, scan, absent, increment, portRun, lift, readDefaultPort, httpScheme, httpsScheme]
      rw [beforeChoice, expected_port_dispatch]
      change _ = signature.value.write_lowercase selected out
      simp only [bind_ok, leadingZeroes, core.slice.Slice.is_empty, Slice.length, decide_eq_true_eq]
      simp only [List.length_eq_zero_iff]
      by_cases empty : port.val = []
      · simpa [empty, selected, omitAuthorityPort] using
          (show (do let value ← core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨colon⟩ authority
                    signature.value.write_lowercase value out) = signature.value.write_lowercase host out by
            simp [hostRun])
      · rw [ite_eq_right empty]
        have compared : signature.equal digits (defaultPortOctets scheme.val) =
            .ok (decide (port.val.dropWhile (· == 48#u8) = expected.val)) := by
          simpa only [portDigits, expected] using compare
        simp only [digitsRun, bind_ok, compared, decide_eq_true_eq]
        by_cases same : port.val.dropWhile (· == 48#u8) = expected.val
        · simp [same, selected, omitAuthorityPort, empty, hostRun]
          change (if expected.val = [] then _ else _) = _
          split <;> rfl
        · simp [same, selected, omitAuthorityPort, empty]
    · simp [selected, authorityBeforeLowercase, ← show sep = authoritySeparator _ _ _ _ from rfl, distinct,
        ← portBytes, ← hostSlice, expected]
      split <;> rfl

/-- The translated authority writer emits the lowercase selected authority.
    Selection omits only an empty port or the default port of HTTP or HTTPS. -/
theorem write_authority_refines (authority scheme out : Slice U8)
    (nonempty : authorityBeforeLowercase authority.val scheme.val ≠ [])
    (visible : VisibleDerivedValue (authorityBeforeLowercase authority.val scheme.val))
    (room : (authorityBeforeLowercase authority.val scheme.val).length ≤ out.val.length) :
    ∃ written encoded, signature.value.write_authority authority scheme out = .ok (.Ok written, encoded) ∧
      written.val = (authorityBeforeLowercase authority.val scheme.val).length ∧
      OutputAt out encoded 0 ((authorityBeforeLowercase authority.val scheme.val).map lowercaseOctet) := by
  obtain ⟨selected, run, octets⟩ := authority_select_refines authority scheme out
  rw [run]
  rw [← octets] at nonempty visible room ⊢
  exact write_lowercase_refines _ _ nonempty visible room


private theorem try_ok {α ε : Type} (value : α) :
    core.result.Result.Insts.CoreOpsTry.branch (E := ε) (.Ok value) = .ok (.Continue value) := by
  obtain ⟨_, run, rfl⟩ := returns (core.result.Result.Insts.CoreOpsTry.branch_Ok.spec (E := ε) value)
  exact run

/-- The translated request component normalizes the selected authority and its
    scheme. Its byte output retains the source digits of a non-default port. -/
theorem request_authority_value_writes (input : Slice U8) (component : signature.Component)
    (context : signature.Context) (request : signature.Request)
    (target : RequestComponentTarget context component.flags request)
    (identifier argument authority scheme : Slice U8)
    (readId : signature.span input component.name = .ok identifier)
    (readArgument : signature.span input component.argument = .ok argument)
    (classified : signature.derived identifier = .ok .Authority)
    (readAuthority : sf.Span.of request.authority context.bytes = .ok (.Ok authority))
    (readScheme : sf.Span.of request.scheme context.bytes = .ok (.Ok scheme))
    (nonempty : authorityBeforeLowercase authority.val scheme.val ≠ [])
    (visible : VisibleDerivedValue (authorityBeforeLowercase authority.val scheme.val))
    (capacity : SignatureScratchCapacity) :
    SignatureValueWrites input component context capacity
      ((authorityBeforeLowercase authority.val scheme.val).map lowercaseOctet) := by
  intro scratch out supplied room
  obtain ⟨written, encoded, wrote, length, layout⟩ :=
    write_authority_refines authority scheme out nonempty visible (by simpa using room)
  refine ⟨written, scratch, (fun s => s), encoded, ?_, by simpa using length, layout, supplied⟩
  rw [component_writes_from_request input component context request target identifier argument readId readArgument scratch out]
  exact write_request_authority identifier argument authority scheme component.flags request context
    scratch out encoded written classified readAuthority readScheme wrote

/-- HTTP provides the host in its original spelling. A bracketed address
    includes its delimiters, and a port includes every digit after the colon.
    The scheme span supplies the request's scheme, with an empty span when
    the model leaves the scheme unavailable. -/
structure RequestAuthorityRepresents (authority scheme : List U8) (request : SignatureBase.Request) where
  host : List U8
  port : Option (List U8)
  hostNonempty : host ≠ []
  hostVisible : ∀ octet ∈ host, 33 ≤ octet.val ∧ octet.val ≤ 126
  hostShape : (∀ octet ∈ host, octet ≠ 58#u8 ∧ octet ≠ 93#u8) ∨
    ∃ address, host = 91#u8 :: (address ++ [93#u8])
  portDigits : ∀ octets, port = some octets → ∀ octet ∈ octets, 48 ≤ octet.val ∧ octet.val ≤ 57
  authorityBytes : authority = host ++ (port.map (58#u8 :: ·)).getD []
  hostChars : request.host = some (String.ofList (host.map charOf))
  portChars : request.port = port.map (fun octets => String.ofList (octets.map charOf))
  schemeChars : (request.scheme.getD "").toList = scheme.map charOf

private theorem separator_append (size position colon : Nat) (first last : List U8) :
    authoritySeparator size position colon (first ++ last) =
      authoritySeparator size (position + first.length) (authoritySeparator size position colon first) last := by
  induction first generalizing position colon with
  | nil => simp [authoritySeparator]
  | cons octet rest ih =>
    simp only [List.cons_append, authoritySeparator, List.length_cons, ih]
    rw [show position + (rest.length + 1) = position + 1 + rest.length by omega]

private theorem separator_plain (size position colon : Nat) (wire : List U8)
    (plain : ∀ octet ∈ wire, octet ≠ 58#u8 ∧ octet ≠ 93#u8) :
    authoritySeparator size position colon wire = colon := by
  induction wire generalizing position with
  | nil => rfl
  | cons octet rest ih =>
    have current := plain octet (by simp)
    simpa [authoritySeparator, current.1, current.2] using ih (position + 1) (by
      intro byte member
      exact plain byte (List.mem_cons_of_mem octet member))

private theorem separator_host (size : Nat) (host : List U8)
    (shape : (∀ octet ∈ host, octet ≠ 58#u8 ∧ octet ≠ 93#u8) ∨
      ∃ address, host = 91#u8 :: (address ++ [93#u8])) :
    authoritySeparator size 0 size host = size := by
  rcases shape with plain | ⟨address, rfl⟩
  · exact separator_plain _ _ _ _ plain
  · rw [show 91#u8 :: (address ++ [93#u8]) = (91#u8 :: address) ++ [93#u8] by rfl,
      separator_append]
    rfl

private theorem lowercase_chars (wire : List U8) :
    (wire.map lowercaseOctet).map charOf = (wire.map charOf).map StructuredFields.lowerASCII := by
  simp only [List.map_map, Function.comp_def, lower_octet_chars]

private theorem lowercase_wire (wire : List U8) :
    SignatureBase.lowercase (String.ofList (wire.map charOf)) =
      String.ofList ((wire.map lowercaseOctet).map charOf) := by
  simp only [SignatureBase.lowercase, String.toList_ofList, lowercase_chars]

private theorem digit_lowercase (wire : List U8)
    (digits : ∀ octet ∈ wire, 48 ≤ octet.val ∧ octet.val ≤ 57) :
    wire.map lowercaseOctet = wire := by
  induction wire with
  | nil => rfl
  | cons first rest ih =>
    have upper := (digits first (by simp)).2
    simp [lowercaseOctet, show ¬ 65 ≤ first.val by omega, ih (by
      intro octet member
      exact digits octet (List.mem_cons_of_mem first member))]

private theorem port_digit_chars (wire : List U8)
    (digits : ∀ octet ∈ wire, 48 ≤ octet.val ∧ octet.val ≤ 57) :
    (wire.map charOf).all StructuredFields.digits = true := by
  let octet (i : Fin 256) : U8 := U8.ofNatCore i.val i.isLt
  have checked : ∀ i : Fin 256, 48 ≤ i.val ∧ i.val ≤ 57 →
      StructuredFields.digits (charOf (octet i)) = true := by decide +kernel
  rw [List.all_eq_true]
  intro char member
  obtain ⟨byte, mem, rfl⟩ := List.mem_map.mp member
  let i : Fin 256 := ⟨byte.val, by scalar_tac⟩
  have eq : octet i = byte := by
    apply UScalar.eq_imp
    simp [octet, i]
  simpa only [eq] using checked i (digits byte mem)

private theorem port_omission_chars (scheme : List U8) (rawScheme : Option String) (port : List U8)
    (schemeChars : (rawScheme.getD "").toList = scheme.map charOf) :
    omitAuthorityPort port (defaultPortOctets scheme).val ↔
      let significant := String.ofList ((port.map charOf).dropWhile (· == '0'))
      String.ofList (port.map charOf) = "" ∨
        (rawScheme.map SignatureBase.lowercase = some "http" ∧ significant = "80") ∨
        (rawScheme.map SignatureBase.lowercase = some "https" ∧ significant = "443") := by
  have mapEq : ∀ octets other : List U8, octets.map charOf = other.map charOf ↔ octets = other :=
    fun _ _ => List.map_inj_right (fun _ _ eq => byte_char_injective eq)
  have schemeEq : ∀ (word : String) (bytes : List U8), word ≠ "" → word.toList = bytes.map charOf →
      (rawScheme.map SignatureBase.lowercase = some word ↔ scheme.map lowercaseOctet = bytes) := by
    intro word bytes nonempty wordChars
    cases rawScheme with
    | none =>
      have emptyScheme : scheme = [] := List.map_eq_nil_iff.mp schemeChars.symm
      have nonemptyBytes : bytes ≠ [] := by
        intro empty
        exact nonempty (String.toList_inj.mp (by simpa [empty] using wordChars))
      simp [emptyScheme, Ne.symm nonemptyBytes]
    | some spelling =>
      simp only [Option.getD_some] at schemeChars
      simp only [Option.map_some, Option.some.injEq, SignatureBase.lowercase]
      rw [← String.toList_inj, String.toList_ofList, schemeChars, ← lowercase_chars, wordChars, mapEq]
  have http := schemeEq "http" httpScheme.val (by decide) (by decide)
  have https := schemeEq "https" httpsScheme.val (by decide) (by decide)
  let digits := port.dropWhile (· == 48#u8)
  have dropChars : (port.map charOf).dropWhile (· == '0') = digits.map charOf := by
    rw [List.dropWhile_map]
    congr 2
    funext octet
    change (charOf octet == charOf 48#u8) = (octet == 48#u8)
    simp [byte_char_injective.eq_iff]
  have emptyPort : String.ofList (port.map charOf) = "" ↔ port = [] := by
    rw [← String.toList_inj, String.toList_ofList]
    exact List.map_eq_nil_iff
  have digits80 : String.ofList ((port.map charOf).dropWhile (· == '0')) = "80" ↔
      digits = [56#u8, 48#u8] := by
    rw [← String.toList_inj, String.toList_ofList, dropChars]
    exact mapEq _ [56#u8, 48#u8]
  have digits443 : String.ofList ((port.map charOf).dropWhile (· == '0')) = "443" ↔
      digits = [52#u8, 52#u8, 51#u8] := by
    rw [← String.toList_inj, String.toList_ofList, dropChars]
    exact mapEq _ [52#u8, 52#u8, 51#u8]
  simp only [http, https, emptyPort, digits80, digits443]
  have distinct : httpScheme.val ≠ httpsScheme.val := by decide
  have noDefault : (Array.to_slice (Std.Array.empty U8)).val = [] := rfl
  by_cases h : scheme.map lowercaseOctet = httpScheme.val
  · simp [omitAuthorityPort, defaultPortOctets, h, distinct, digits]
  · by_cases s : scheme.map lowercaseOctet = httpsScheme.val
    · simp [omitAuthorityPort, defaultPortOctets, s, Ne.symm distinct, digits]
    · simp [omitAuthorityPort, defaultPortOctets, h, s, digits, noDefault]

private theorem authority_visible (wire : List U8)
    (bounds : ∀ octet ∈ wire, 33 ≤ octet.val ∧ octet.val ≤ 126) : VisibleDerivedValue wire := by
  refine ⟨fun octet member => ⟨Nat.le_trans (by decide) (bounds octet member).1, (bounds octet member).2⟩,
    fun eq => ?_, fun eq => ?_⟩
  · exact (by decide : ¬33 ≤ (32#u8).val) (bounds _ (List.mem_of_head? eq)).1
  · exact (by decide : ¬33 ≤ (32#u8).val) (bounds _ (List.mem_of_getLast? eq)).1

/-- The RFC authority component is exactly the translated selection and case
    conversion on an authority supplied by an HTTP adapter. -/
theorem authority_representation (authority scheme : List U8) (request : SignatureBase.Request)
    (model : RequestAuthorityRepresents authority scheme request) :
    let selected := authorityBeforeLowercase authority scheme
    selected ≠ [] ∧ VisibleDerivedValue selected ∧
      SignatureBase.authority request = some (String.ofList ((selected.map lowercaseOctet).map charOf)) := by
  obtain ⟨host, port, nonempty, visible, shape, digits, bytes, hostChars, portChars, schemeChars⟩ := model
  cases port with
  | none =>
    have raw : authority = host := by simpa using bytes
    have selected : authorityBeforeLowercase authority scheme = host := by
      simp [raw, authorityBeforeLowercase, separator_host _ _ shape]
    simp only [selected]
    refine ⟨nonempty, authority_visible _ visible, ?_⟩
    simp [SignatureBase.authority, hostChars, portChars, lowercase_wire]
  | some port =>
    have raw : authority = host ++ (58#u8 :: port) := bytes
    have portBounds := digits port rfl
    have validDigits := port_digit_chars port portBounds
    have portPlain : ∀ octet ∈ port, octet ≠ 58#u8 ∧ octet ≠ 93#u8 := by
      intro octet member
      have upper := (portBounds octet member).2
      constructor <;> intro equal <;> rw [equal] at upper <;> scalar_tac
    have sep : authoritySeparator authority.length 0 authority.length authority = host.length := by
      conv_lhs => arg 4; rw [raw]
      rw [separator_append, separator_host _ _ shape]
      simpa [authoritySeparator] using separator_plain authority.length (host.length + 1) host.length port portPlain
    have different : host.length ≠ authority.length := by simp [raw]
    have portTail : authority.drop (host.length + 1) = port := by
      simp [raw, List.drop_append]
    have hostPrefix : authority.take host.length = host := by rw [raw, List.take_append_length]
    let drop := omitAuthorityPort port (defaultPortOctets scheme).val
    have choose : authorityBeforeLowercase authority scheme = if drop then host else authority := by
      simp [authorityBeforeLowercase, sep, different, portTail, hostPrefix, drop]
    have spelled : request.port = some (String.ofList (port.map charOf)) := portChars
    have portCheck := port_omission_chars scheme request.scheme port schemeChars
    have rawVisible : ∀ octet ∈ authority, 33 ≤ octet.val ∧ octet.val ≤ 126 := by
      rw [raw]
      intro octet member
      simp only [List.mem_append, List.mem_cons] at member
      rcases member with inHost | rfl | inPort
      · exact visible _ inHost
      · decide
      · have span := portBounds _ inPort
        omega
    have rawNonempty : authority ≠ [] := by simp [raw]
    have exactPort : ((58#u8 :: port).map lowercaseOctet).map charOf = ':' :: port.map charOf := by
      rw [List.map_cons, List.map_cons, digit_lowercase _ portBounds]
      rfl
    have rawChars : String.ofList ((authority.map lowercaseOctet).map charOf) =
        SignatureBase.lowercase (String.ofList (host.map charOf)) ++ (":" ++ String.ofList (port.map charOf)) := by
      rw [raw, List.map_append, List.map_append, exactPort, lowercase_wire, ← String.ofList_append]
      rw [← String.ofList_append]
      rfl
    simp only [choose]
    by_cases dropPort : drop
    · simp only [ite_eq_left dropPort]
      refine ⟨nonempty, authority_visible _ visible, ?_⟩
      simp only [SignatureBase.authority, hostChars, spelled, Option.bind_eq_bind, Option.bind_some,
        String.toList_ofList, validDigits, Bool.not_true, Bool.false_eq_true, ite_false,
        Option.pure_def, ite_eq_left (portCheck.mp dropPort), String.append_empty, lowercase_wire]
    · simp only [ite_eq_right dropPort]
      refine ⟨rawNonempty, authority_visible _ rawVisible, ?_⟩
      have no := fun proof => dropPort (portCheck.mpr proof)
      simp only [SignatureBase.authority, hostChars, spelled, Option.bind_eq_bind, Option.bind_some,
        String.toList_ofList, validDigits, Bool.not_true, Bool.false_eq_true, ite_false,
        Option.pure_def, ite_eq_right no, rawChars]

/-- Resolve and write RFC 9421 `@authority` for either selected request. -/
theorem request_authority_canonical_writes (input : Slice U8) (component : signature.Component)
    (context : signature.Context) (request : signature.Request)
    (target : RequestComponentTarget context component.flags request)
    (identifier argument authority scheme : Slice U8)
    (readId : signature.span input component.name = .ok identifier)
    (readArgument : signature.span input component.argument = .ok argument)
    (classified : signature.derived identifier = .ok .Authority)
    (readAuthority : sf.Span.of request.authority context.bytes = .ok (.Ok authority))
    (readScheme : sf.Span.of request.scheme context.bytes = .ok (.Ok scheme))
    (specRequest : SignatureBase.Request)
    (model : RequestAuthorityRepresents authority.val scheme.val specRequest)
    (capacity : SignatureScratchCapacity) :
    ∃ value wire, SignatureBase.authority specRequest = some value ∧
      value.toList = wire.map charOf ∧ SignatureValueWrites input component context capacity wire := by
  obtain ⟨nonempty, visible, agrees⟩ := authority_representation authority.val scheme.val specRequest model
  refine ⟨_, _, agrees, String.toList_ofList, ?_⟩
  exact request_authority_value_writes input component context request target identifier argument authority scheme
    readId readArgument classified readAuthority readScheme nonempty visible capacity

-- [::A]:080 under HTTP, with brackets retained and the host lowercased.
example : (authorityBeforeLowercase
    [91#u8, 58#u8, 58#u8, 65#u8, 93#u8, 58#u8, 48#u8, 56#u8, 48#u8] httpScheme.val).map lowercaseOctet =
    [91#u8, 58#u8, 58#u8, 97#u8, 93#u8] := by decide

-- A non-default port keeps its original digits.
example : (authorityBeforeLowercase [65#u8, 58#u8, 48#u8, 56#u8, 49#u8] httpScheme.val).map lowercaseOctet =
    [97#u8, 58#u8, 48#u8, 56#u8, 49#u8] := by decide


end HttpsigInterface
