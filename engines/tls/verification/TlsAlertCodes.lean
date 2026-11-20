import TlsEngineFacts

/-! # Every fatal alert the engine sends is an error alert

RFC 8446 section 6: close_notify and user_canceled are closure alerts; every
other alert is an error alert. Each code the engine checks, rejects with or
aborts on is one of the error alerts. The protocol relation needs this: after
a fatal error an endpoint sends only an error alert and closes. -/

namespace TlsEngine

/-- RFC 8446 section 6: an alert code other than the two closure alerts. -/
abbrev ErrorCode (a : UInt8) : Prop := a ≠ 0 ∧ a ≠ 90

theorem ErrorCode.isError {a : UInt8} (h : ErrorCode a) : Tls.Alert.IsError a := by
  unfold Tls.Alert.IsError Tls.Alert.IsClosure Tls.Alert.closeNotify Tls.Alert.userCanceled
  rintro (h' | h') <;> simp_all [ErrorCode]

def ErrorCodes (cs : Checks) : Prop := ∀ q ∈ cs, ErrorCode q.2

theorem fault_errorCode {cs : Checks} {a : UInt8} (codes : ErrorCodes cs)
    (h : fault cs = some a) : ErrorCode a := by
  induction cs with
  | nil => simp [fault] at h
  | cons q rest ih =>
    obtain ⟨p, code⟩ := q
    unfold fault at h
    split at h
    · exact ih (fun q m => codes q (List.mem_cons_of_mem _ m)) h
    · cases h; exact codes _ List.mem_cons_self

theorem ErrorCodes.append {xs ys : Checks} (hx : ErrorCodes xs) (hy : ErrorCodes ys) :
    ErrorCodes (xs ++ ys) := by
  intro q m
  rcases List.mem_append.mp m with m | m
  · exact hx q m
  · exact hy q m

theorem ErrorCodes.cons {p : Prop} {a : UInt8} {rest : Checks} (ha : ErrorCode a)
    (hr : ErrorCodes rest) : ErrorCodes ((p, a) :: rest) := by
  intro q m
  rcases List.mem_cons.mp m with rfl | m
  · exact ha
  · exact hr q m

theorem ErrorCodes.nil : ErrorCodes [] := fun _ m => by cases m

local macro "codes" : tactic => `(tactic| (
  repeat (first
    | exact ErrorCodes.nil
    | apply ErrorCodes.append
    | apply ErrorCodes.cons
    | (constructor <;> decide))))

theorem extChecks_codes (w : Codec) (p : Place) (es : List Extension)
    (sent : Option (List Extension)) (cookie : Bool) : ErrorCodes (extChecks w p es sent cookie) := by
  unfold extChecks
  cases sent <;> codes

theorem x509Alert_mem (failure : X509Spec.Path.Failure) :
    x509Alert failure ∈ ([42, 43, 44, 45, 46, 48, 49, 113] : List UInt8) := by
  cases failure <;> decide

theorem certificateFailure_mem {k : Crypto} {cfg : Config} {c : State} {sender : Side}
    {cert : Certificate} {a : UInt8} (h : certificateFailure k cfg c sender cert = some a) :
    a ∈ ([42, 43, 44, 45, 46, 48, 49, 113] : List UInt8) := by
  unfold certificateFailure at h
  repeat' split at h
  all_goals (try cases h)
  all_goals first | exact x509Alert_mem _ | simp_all

theorem certificateFailure_code {k : Crypto} {cfg : Config} {c : State} {sender : Side}
    {cert : Certificate} {a : UInt8} (h : certificateFailure k cfg c sender cert = some a) :
    ErrorCode a := by
  have mem := certificateFailure_mem h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem handshakeChecks_codes (w : Codec) (k : Crypto) (cfg : Config) (c : State) (s : Side)
    (m : Body) : ErrorCodes (handshakeChecks w k cfg c s m) := by
  unfold handshakeChecks
  apply ErrorCodes.append (ErrorCodes.cons (by decide) ErrorCodes.nil)
  cases m with
  | clientHello ch =>
    unfold messageChecks helloChecks quicChecks cookieChecks
    refine ErrorCodes.append (ErrorCodes.append (ErrorCodes.append (ErrorCodes.append
      (extChecks_codes _ _ _ _ _) (by codes)) ?_) (by codes)) (by codes)
    split <;> codes
  | serverHello sh =>
    unfold messageChecks commonHelloChecks
    apply ErrorCodes.append (ErrorCodes.append (by codes) ?_) ?_
    · split
      · unfold RetryChecks; exact ErrorCodes.append (extChecks_codes _ _ _ _ _) (by codes)
      · unfold ServerChecks; exact ErrorCodes.append (extChecks_codes _ _ _ _ _) (by codes)
    · split <;> codes
  | encryptedExtensions es =>
    unfold messageChecks eeChecks quicChecks
    exact ErrorCodes.append (ErrorCodes.append (extChecks_codes _ _ _ _ _) (by codes)) (by codes)
  | certificateRequest cr =>
    unfold messageChecks requestChecks filterChecks
    exact ErrorCodes.append (ErrorCodes.append (extChecks_codes _ _ _ _ _) (by codes)) (by codes)
  | certificate cert =>
    unfold messageChecks certificateChecks
    apply ErrorCodes.append
    apply ErrorCodes.append
    apply ErrorCodes.append
    · codes
    · intro q m
      obtain ⟨e, _, m⟩ := List.mem_flatMap.mp m
      exact extChecks_codes _ _ _ _ _ q m
    · split
      · exact ErrorCodes.nil
      · rename_i a h
        exact ErrorCodes.cons (certificateFailure_code h) ErrorCodes.nil
    · codes
  | certificateVerify cv =>
    unfold messageChecks cvChecks
    codes
  | finished v =>
    unfold messageChecks
    codes
  | endOfEarlyData =>
    unfold messageChecks
    codes
  | newSessionTicket t =>
    unfold messageChecks ticketChecks
    exact ErrorCodes.append (extChecks_codes _ _ _ _ _) (by codes)
  | keyUpdate r =>
    unfold messageChecks
    codes

theorem contentChecks_codes (w : Codec) (cfg : Config) (c : State) (kind : UInt8)
    (bytes : Bytes) : ErrorCodes (contentChecks w cfg c kind bytes) := by
  unfold contentChecks shapeChecks; codes

theorem shapeChecks_codes (c : State) (kind : UInt8) (bytes : Bytes) :
    ErrorCodes (shapeChecks c kind bytes) := by
  unfold shapeChecks; codes

theorem recordChecks_codes (cfg : Config) (c : State) (r : TLSPlaintext) :
    ErrorCodes (recordChecks cfg c r) := by
  unfold recordChecks; codes

theorem decodeRecord_code {wire : Bytes} {a : UInt8} (h : decodeRecord wire = .error a) :
    ErrorCode a := by
  unfold decodeRecord at h
  split at h
  · dsimp only at h
    split at h
    · cases h; decide
    · split at h
      · cases h
      · cases h; decide
  · cases h; decide

theorem localAbort_code {w : Codec} {k : Crypto} {cfg : Config} {c : State} {a : UInt8}
    (h : LocalAbortAllowed w k cfg c a) : ErrorCode a := by
  obtain ⟨_, _, h⟩ := h
  rcases h with ⟨h, _⟩ | ⟨rfl, _⟩ | ⟨h, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · rcases h with rfl | rfl <;> decide
  · decide
  · rcases h with rfl | rfl <;> decide
  · decide
  · decide

end TlsEngine
