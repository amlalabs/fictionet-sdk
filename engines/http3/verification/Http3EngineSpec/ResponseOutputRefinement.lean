import Http3EngineSpec.SenderProtocolRefinement
import Http3EngineSpec.AutomaticMessages
import Http3EngineSpec.FieldOutputRefinement

namespace Http3Engine.Refinement

open Classical

theorem after_send_section_lower (c : Config) (state : Connection) (id : Nat) (sec : Section) :
    (afterSendSection c state id sec).lower = state.lower := by
  unfold afterSendSection
  split
  · rfl
  · split <;> rfl

theorem send_headers_lower {c : Config} {before after : Connection} {id : Nat}
    {fields : List FieldLine} {sec : Section} {overrideLimit : Bool}
    (accepted : sendHeaders c before id fields sec overrideLimit = some after) :
    after.lower = before.lower ++ [.frame id (.headers sec)] := by
  unfold sendHeaders at accepted
  cases found : before.streams id with
  | none => simp [found] at accepted
  | some row =>
    simp only [found, Option.bind_eq_bind, Option.bind_some] at accepted
    split at accepted
    · cases accepted
    · cases phase : row.sending.phase with
      | initial =>
        simp only [phase] at accepted
        split at accepted
        · cases accepted
        · cases parsed : (values fields ":status").head?.bind decimal with
          | none => simp [parsed] at accepted
          | some status =>
            simp only [parsed, Option.bind_some] at accepted
            split at accepted
            · cases accepted
            · split at accepted
              · cases accepted
              · cases accepted
                simp [emit, after_send_section_lower, putStream]
      | body =>
        simp only [phase] at accepted
        split at accepted
        · cases accepted
        · split at accepted
          · cases accepted
          · cases accepted
            simp [emit, after_send_section_lower, putStream]
      | trailers | finished | abandoned => simp [phase] at accepted

theorem send_data_lower {c : Config} {before after : Connection} {id : Nat} {bytes : Bytes}
    (accepted : sendData c before id bytes = some after) :
    after.lower = before.lower ++ [.frame id (.data bytes)] := by
  obtain ⟨row, found, _⟩ := sendData_summary accepted
  unfold sendData at accepted
  split at accepted
  · cases accepted
  · simp only [found, Option.bind_eq_bind, Option.bind_some] at accepted
    split at accepted
    · cases accepted
    · split at accepted
      · cases accepted
      · cases accepted
        rfl

theorem finish_sending_lower {c : Config} {before after : Connection} {id : Nat} {expected : Bool}
    (accepted : finishSending c before id expected = some after) :
    after.lower = before.lower ++ [.finish id] := by
  obtain ⟨row, found, _⟩ := finishSending_shared accepted
  unfold finishSending at accepted
  simp only [found, Option.bind_eq_bind, Option.bind_some] at accepted
  split at accepted
  · cases accepted
  · cases accepted
    cases row.kind <;> simp only [emit, putStream]
    split <;> rfl

/-- A replacement final response is a real shared HEADERS/DATA/FIN sequence.
The intermediate sender states are linked, and the exact lower commands are
recorded. Opaque CONNECT DATA follows the shared sender's explicit exception. -/
inductive CompleteResponseProtocolRefines (c : Config) (before : Connection) (id : Nat)
    (fields : List FieldLine) (sec : Section) (body : Bytes) (after : Connection) : Prop where
  | empty (headers : Connection) (noBody : body = [])
      (encoding : FieldOutputRefines before fields sec)
      (head : HeadersSenderRefines c before headers id fields)
      (headWire : headers.lower = before.lower ++ [.frame id (.headers sec)])
      (finished : FinishSenderRefines c headers after id)
      (endWire : after.lower = headers.lower ++ [.finish id]) :
      CompleteResponseProtocolRefines c before id fields sec body after
  | content (headers sent : Connection) (nonempty : body ≠ [])
      (encoding : FieldOutputRefines before fields sec)
      (head : HeadersSenderRefines c before headers id fields)
      (headWire : headers.lower = before.lower ++ [.frame id (.headers sec)])
      (data : LocalMessageRefines c headers (.data id body) sent)
      (dataWire : sent.lower = headers.lower ++ [.frame id (.data body)])
      (finished : FinishSenderRefines c sent after id)
      (endWire : after.lower = sent.lower ++ [.finish id]) :
      CompleteResponseProtocolRefines c before id fields sec body after

theorem complete_response_protocol_refines {c : Config} (configuration : ConfigValid c)
    {before after : Connection} {id : Nat}
    {fields : List FieldLine} {sec : Section} {body : Bytes}
    (accepted : completeResponse c before id fields sec body = some after) :
    CompleteResponseProtocolRefines c before id fields sec body after := by
  unfold completeResponse at accepted
  cases headers : sendHeaders c before id fields sec true with
  | none => simp [headers] at accepted
  | some next =>
    simp only [headers, Option.bind_eq_bind, Option.bind_some] at accepted
    cases found : next.streams id with
    | none => simp [found] at accepted
    | some row =>
      simp only [found, Option.bind_some] at accepted
      split at accepted
      · cases accepted
      · split at accepted
        · rename_i empty
          exact .empty next (List.isEmpty_iff.mp empty)
            (admitted_field_output_refines configuration (send_headers_encodes headers))
            (send_headers_sender_refines headers) (send_headers_lower headers)
            (finish_sender_refines accepted) (finish_sending_lower accepted)
        · rename_i nonempty
          cases sent : sendData c next id body with
          | none => simp [sent] at accepted
          | some data =>
            simp only [sent, Option.bind_some] at accepted
            exact .content next data (fun empty => nonempty (List.isEmpty_iff.mpr empty))
              (admitted_field_output_refines configuration (send_headers_encodes headers))
              (send_headers_sender_refines headers) (send_headers_lower headers)
              (core_local_message_refines (.data _ _ _ _ sent)) (send_data_lower sent)
              (finish_sender_refines accepted) (finish_sending_lower accepted)

#print axioms send_headers_lower
#print axioms send_data_lower
#print axioms finish_sending_lower
#print axioms complete_response_protocol_refines

end Http3Engine.Refinement
