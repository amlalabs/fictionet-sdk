import FictionetEngineHttp1
import Http1Engine.Lemmas.LengthBody.Basics
import Http1Engine.Effect.Rules.New
import Http1Engine.Effect.Rules.Pending
import Http1Engine.Effect.Rules.First
import Http1Engine.Effect.Rules.Full
import Http1Engine.Effect.Rules.StopRequests
import Http1Engine.Effect.Rules.MayClose
import Http1Engine.Effect.Rules.EndRequests
import Http1Engine.Effect.Rules.HalfClose
import Http1Engine.Effect.Rules.Close
import Http1Engine.Effect.Rules.InterimReceived
import Http1Engine.Effect.Rules.FinalReceived
import Http1Engine.Effect.Rules.Switched
import Http1Engine.Effect.Rules.RequestAllowed
import Http1Engine.Effect.Rules.SendRequest
import Http1Engine.Effect.Rules.RequestSent
import Http1Engine.Effect.Rules.AfterRequest
import Http1Engine.Effect.Rules.EmptyBody
import Http1Engine.Effect.Rules.ResponseError
import Http1Properties.ClientStep

/-! # What the client's events do to the log counts

The log side: how `outstandingMethods`, `sends` and `finals` grow by one
event. The Rust `connection.Rules` ring effect lemmas are re-exported from
`Http1Engine.Effect.Rules.Client`. -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 Http1Spec

namespace Http1EngineRules

set_option autoImplicit false

/-! ## The log -/

section Log

variable (log : List ClientEvent)

theorem om_send (m : Bytes) (c : Bool) :
    outstandingMethods (log ++ [.sendRequest m c]) = outstandingMethods log ++ [m] := by
  simp [outstandingMethods, List.foldl_append]

theorem om_interim (m : Bytes) (s : Nat) (v : Version) (fs : List Field) (t : Bool)
    (h : isInformational s = true) :
    outstandingMethods (log ++ [.recvResponse m s v fs t]) = outstandingMethods log := by
  simp [outstandingMethods, List.foldl_append, h]

theorem om_final (m : Bytes) (s : Nat) (v : Version) (fs : List Field) (t : Bool)
    (h : isInformational s = false) :
    outstandingMethods (log ++ [.recvResponse m s v fs t]) = (outstandingMethods log).drop 1 := by
  simp [outstandingMethods, List.foldl_append, h]

theorem om_unsolicited :
    outstandingMethods (log ++ [.recvUnsolicited]) = outstandingMethods log := by
  simp [outstandingMethods, List.foldl_append]

theorem sends_send (m : Bytes) (c : Bool) : sends (log ++ [.sendRequest m c]) = sends log + 1 := by
  simp [sends, List.filter_append]

theorem sends_recv (m : Bytes) (s : Nat) (v : Version) (fs : List Field) (t : Bool) :
    sends (log ++ [.recvResponse m s v fs t]) = sends log := by
  simp [sends, List.filter_append]

theorem sends_unsolicited : sends (log ++ [.recvUnsolicited]) = sends log := by
  simp [sends, List.filter_append]

theorem finals_send (m : Bytes) (c : Bool) : finals (log ++ [.sendRequest m c]) = finals log := by
  simp [finals, List.filter_append]

theorem finals_interim (m : Bytes) (s : Nat) (v : Version) (fs : List Field) (t : Bool)
    (h : isInformational s = true) : finals (log ++ [.recvResponse m s v fs t]) = finals log := by
  simp [finals, List.filter_append, h]

theorem finals_final (m : Bytes) (s : Nat) (v : Version) (fs : List Field) (t : Bool)
    (h : isInformational s = false) :
    finals (log ++ [.recvResponse m s v fs t]) = finals log + 1 := by
  simp [finals, List.filter_append, h]

theorem finals_unsolicited : finals (log ++ [.recvUnsolicited]) = finals log := by
  simp [finals, List.filter_append]

theorem finals_close : finals (log ++ [.close]) = finals log := by
  simp [finals, List.filter_append]

theorem finals_le (e : ClientEvent) : finals log ≤ finals (log ++ [e]) := by
  simp only [finals, List.filter_append, List.length_append]
  omega

end Log

/-- An informational status is not a successful one. -/
theorem not_successful_of_informational {s : Nat} (h : isInformational s = true) :
    isSuccessful s = false := by
  simp only [isInformational, isSuccessful, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem informational_101 : isInformational 101 = true := by decide

end Http1EngineRules
