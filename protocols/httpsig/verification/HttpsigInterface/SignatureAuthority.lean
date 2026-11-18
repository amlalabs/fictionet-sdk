module

public import HttpsigInterface.SignatureEquality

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
  simp [signature.value.write_request, classified, readAuthority, readScheme, try_ok, wrote]

-- [::A]:080 under HTTP, with brackets retained and the host lowercased.
example : (authorityBeforeLowercase
    [91#u8, 58#u8, 58#u8, 65#u8, 93#u8, 58#u8, 48#u8, 56#u8, 48#u8] httpScheme.val).map lowercaseOctet =
    [91#u8, 58#u8, 58#u8, 97#u8, 93#u8] := by decide

-- A non-default port keeps its original digits.
example : (authorityBeforeLowercase [65#u8, 58#u8, 48#u8, 56#u8, 49#u8] httpScheme.val).map lowercaseOctet =
    [97#u8, 58#u8, 48#u8, 56#u8, 49#u8] := by decide


end HttpsigInterface
