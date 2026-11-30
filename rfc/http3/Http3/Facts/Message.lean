import Http3.Facts.Fields
import Http3.Spec.Message

section

namespace Http3Spec.Message
open HttpSemantics
theorem lengthCheck_meaning (kind : MessageKind) (representation : Option Nat) (headers : List Field) :
    lengthCheck kind representation headers = true ↔ SendLength kind representation headers := by
  unfold lengthCheck SendLength
  cases contentLength .http3 headers <;> cases kind <;> simp [or_iff_not_imp_left]

theorem transferCheck_meaning (kind : MessageKind) (headers : List Field) :
    transferCheck kind headers = true ↔ SendTransferEncoding kind headers := by
  cases kind <;> simp [transferCheck, SendTransferEncoding, or_iff_not_imp_left]

theorem repeatsCheck_meaning (listBased : Wire.Bytes → Bool) (fields : List Field) :
    repeatsCheck listBased fields = true ↔ SendRepeatsFor .http3 listBased fields := by
  simp only [repeatsCheck, SendRepeatsFor, SendRepeats,
    show (Version.http3 = .http1) ↔ False by simp, ite_false,
    List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]

theorem trailersCheck_meaning (permitted : Wire.Bytes → Bool) (fields : List Field) :
    trailersCheck permitted fields = true ↔ SendTrailers permitted fields := by
  simp [trailersCheck, SendTrailers, List.all_eq_true]

theorem targetCheck_meaning (other : Wire.Bytes → Bool) (target : TargetControl) (headers : List Field) :
    targetCheck other target headers = true ↔ RequestControlSent .http3 other target headers := by
  unfold targetCheck RequestControlSent TargetAuthorityOmitted
  cases target.authority <;>
    by_cases connect : target.method = ascii "CONNECT" <;>
    simp [connect, List.all_eq_true, or_iff_not_imp_left]

theorem statusCheck_meaning (status : Nat) (headers : List Field) :
    statusCheck status headers = true ↔
      ∃ raw, evaluatedValues headers (ascii ":status") = [raw] ∧ HttpSemantics.parseStatus raw = some status := by
  unfold statusCheck
  cases evaluatedValues headers (ascii ":status") with
  | nil => simp
  | cons first rest => cases rest <;> simp

theorem contentCheck_meaning (kind : MessageKind) (content : Wire.Bytes) (trailers : List Field) :
    contentCheck kind content.length trailers = true ↔ SendContent kind content trailers := by
  simp [contentCheck, SendContent, or_iff_not_imp_left]

theorem countCheck_meaning (kind : MessageKind) (headers : List Field) (count : Nat) :
    countCheck kind headers count = true ↔
      (lengthApplies kind = true → ∀ n, contentLength .http3 headers = .value n → count = n) := by
  unfold countCheck
  cases contentLength .http3 headers <;> simp [or_iff_not_imp_left]

theorem methodCheck_meaning (method : Wire.Bytes) (content : Wire.Bytes) (validType sensitiveFields : Bool) :
    methodCheck method content.length validType sensitiveFields = true ↔
      MethodSend method content validType sensitiveFields := by
  simp [methodCheck, MethodSend, or_iff_not_imp_left]

/-- The actual byte content is used here. Equal counts are enough for these
shared rules. -/
theorem sendCheck_meaning (ctx : SendContext) (kind : MessageKind) (representation : Option Nat)
    (headers : List Field) (content : Wire.Bytes) (trailers : List Field) :
    sendCheck ctx kind representation headers content.length trailers = true ↔
      SentMessageValid .http3 ctx kind representation ⟨headers, content, trailers⟩ := by
  cases kind <;>
    simp only [sendCheck, structuralCheck, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      List.isEmpty_iff, contentCheck_meaning, lengthCheck_meaning, transferCheck_meaning,
      repeatsCheck_meaning, trailersCheck_meaning, targetCheck_meaning, statusCheck_meaning,
      methodCheck_meaning, countCheck_meaning, SentMessageValid, SendMessage, NoLengthWithTransfer,
      show (Version.http3 = .http1) ↔ False by simp, false_implies, and_true]
  all_goals tauto

theorem send_count_ext (ctx : SendContext) (kind : MessageKind) (representation : Option Nat)
    (headers : List Field) (left right : Wire.Bytes) (trailers : List Field)
    (count : left.length = right.length) :
    SentMessageValid .http3 ctx kind representation ⟨headers, left, trailers⟩ ↔
      SentMessageValid .http3 ctx kind representation ⟨headers, right, trailers⟩ := by
  rw [← sendCheck_meaning, ← sendCheck_meaning, count]

theorem receiveLengthCheck_meaning (kind : MessageKind) (headers : List Field)
    (content : Wire.Bytes) (trailers : List Field) :
    receiveLengthCheck kind headers content.length trailers = true ↔
      ((lengthApplies kind = false → content = [] ∧ trailers = []) ∧
       (lengthApplies kind = true →
         ReceiveLength (contentLength .http3 headers) (some (some content.length)) ∨
           contentLength .http3 headers = .absent)) := by
  unfold receiveLengthCheck
  cases lengthApplies kind <;> cases contentLength .http3 headers <;> simp [ReceiveLength]

theorem omittedCheck_meaning (targetAuthority : Option Wire.Bytes) (headers : List Field) :
    omittedCheck targetAuthority headers = true ↔ TargetAuthorityOmitted .http3 targetAuthority headers := by
  cases targetAuthority <;> simp [omittedCheck, TargetAuthorityOmitted]

/-- The caller's trace has the actual headers, content chunks and trailers in
message order. Frame sequencing supplies `shape`; it supplies no field or
length validity. The Boolean decision still checks every shared receive rule. -/
theorem receiveCheck_meaning (kind : MessageKind) (targetAuthority : Option Wire.Bytes)
    (extra other : Wire.Bytes → Bool) (headers : List Field) (tail : List MessagePart)
    (content : Wire.Bytes) (trailers : List Field) (shape : MessageTail tail content trailers) :
    receiveCheck kind targetAuthority extra other headers content.length trailers = true ↔
      ReceivedMessageValid .http3 kind targetAuthority extra other
        (.headers headers :: tail) content trailers := by
  cases kind <;>
    simp [receiveCheck, Bool.and_eq_true, receiveLengthCheck_meaning, omittedCheck_meaning,
      statusCheck_meaning, ReceivedMessageValid, MultiplexMessage, shape]

theorem receiveResult_meets (kind : MessageKind) (targetAuthority : Option Wire.Bytes)
    (extra other : Wire.Bytes → Bool) (headers : List Field) (tail : List MessagePart)
    (content : Wire.Bytes) (trailers : List Field) (shape : MessageTail tail content trailers) :
    ReceiveMessage .http3 kind targetAuthority extra other (.headers headers :: tail) content trailers
      (receiveResult kind targetAuthority extra other headers content.length trailers) := by
  have meaning := receiveCheck_meaning kind targetAuthority extra other headers tail content trailers shape
  unfold receiveResult ReceiveMessage
  split
  · rename_i accepted
    have valid := meaning.mp accepted
    simp only [valid, true_or, true_implies, not_true_eq_false, false_implies, and_self]
  · rename_i rejected
    have invalid : ¬ ReceivedMessageValid .http3 kind targetAuthority extra other
        (.headers headers :: tail) content trailers := fun valid => rejected (meaning.mpr valid)
    simp [invalid, MalformedHandling]

namespace Examples
end Examples
end Http3Spec.Message

end
