import HttpTranslated
import OrderedComposition

namespace EndToEnd.Http.Control.Protocol

open HttpSpec HttpSpec.Interface Composition

abbrev Call := Input × Observation
abbrev Runs := Path (fun s (p : Call) t => Transition demoCfg demoFacts s p.1 p.2 t)

def clientSend : List Call :=
  [(.app (.request getReq .none false), .silent),
   (.drainTransport, .transport (some (.writeRequest getReq .none)))]

def serverReceive : List Call :=
  [(.requestHead getReq .none, .silent),
   (.drainUser, .user (some (.requestHead 0 getReq))),
   (.drainUser, .user (some (.endMessage 0 [])))]

def serverSend : List Call :=
  [(.app (.response okHead (.length 0) true), .silent),
   (.drainTransport, .transport (some (.writeResponse okHead (.length 0))))]

def clientReceive : List Call :=
  [(.responseHead okHead (.length 0), .silent),
   (.drainUser, .user (some (.responseHead 0 okHead 200))),
   (.drainUser, .user (some (.endMessage 0 [])))]

def serverReject : List Call :=
  [(.rejectedHead .malformed (bytes "GET"), .silent), (.drive, .silent),
   (.drainTransport, .transport (some (.writeResponse r400 (.length 0)))),
   (.drainTransport, .transport (some .halfClose)), (.drainUser, .user none)]

private def popUser (s : State) : State := { s with user := s.user.drop 1 }
private def popTransport (s : State) : State := { s with transport := s.transport.drop 1 }

def clientSent := popTransport c1
private def clientRead := receiveResponse demoCfg clientSent eC [] okHead (.length 0) true

def serverRead := popUser (popUser (receiveRequest (initial true) getReq .none true))
private def outstanding := HttpSpec.exchange (initial true) getReq .none true
def serverSent := popTransport (startResponse (resumeAfterConnect serverRead outstanding)
  outstanding [] okHead (.length 0))

set_option maxRecDepth 8192

theorem reference_writes :
    ((Http1Spec.Ref.refEnc.request reqCtx getReq .none).map Prod.fst = some getBytes) ∧
    ((Http1Spec.Ref.refEnc.response (respCtx (HttpSpec.exchange (initial true) getReq .none true))
      okHead (.length 0) false).map Prod.fst = some okBytes) ∧
    ((Http1Spec.Ref.refEnc.response (respCtx (rejectedExchange serverSent (bytes "GET") .malformed 400))
      r400 (.length 0) true).map Prod.fst = some Engine.badReply) := by
  decide +kernel

theorem reference_inputs :
    Offered Http1Spec.Ref.serverConfig Http1Spec.Ref.refDec (initial true)
      ⟨getBytes,.open,none,[]⟩ (.requestHead getReq .none) ∧
    CodecFeeds Http1Spec.Ref.serverConfig Http1Spec.Ref.refDec true (some .request)
      getBytes .open [.requestHead getReq .none] ∧
    Offered Http1Spec.Ref.clientConfig Http1Spec.Ref.refDec clientSent
      ⟨okBytes,.open,none,[]⟩ (.responseHead okHead (.length 0)) ∧
    Offered Http1Spec.Ref.serverConfig Http1Spec.Ref.refDec serverSent
      ⟨malformedBytes,.open,some .request,[]⟩ (.rejectedHead .malformed (bytes "GET")) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact offered_of_report (side := .request) (cut := [.requestHead getReq .none])
      (ins := [.requestHead getReq .none]) (more := []) (.inl rfl) rfl rfl (by decide +kernel) rfl rfl
  · exact feeds_of_report (cut := [.requestHead getReq .none]) (by decide +kernel) rfl
  · exact offered_of_report (side := .response getReq.method getReq.headers)
      (cut := [.responseHead okHead (.length 0)]) (ins := [.responseHead okHead (.length 0)]) (more := [])
      (.inl rfl) rfl rfl (by decide +kernel) rfl rfl
  · exact offered_of_report (side := .request) (cut := [.rejectedHead .malformed (bytes "GET")])
      (ins := [.rejectedHead .malformed (bytes "GET")]) (more := [])
      (.inl rfl) rfl rfl (by decide +kernel) rfl rfl

private def rejectedHeadState : State :=
  { serverSent with
    read := .discard
    stopRequests := true
    nextNumber := serverSent.nextNumber + 1
    pending := serverSent.pending ++ [rejectedExchange serverSent (bytes "GET") .malformed 400] }

theorem reference_production :
    Encodes demoCfg demoFacts demoSf Http1Spec.Ref.refEnc (initial false) false none
      [.writeRequest getReq .none] none ∧
    Encodes demoCfg demoFacts demoSf Http1Spec.Ref.refEnc serverRead false none
      [.writeResponse okHead (.length 0)] none ∧
    Encodes demoCfg demoFacts demoSf Http1Spec.Ref.refEnc rejectedHeadState false none
      [.writeResponse r400 (.length 0), .halfClose] none := by
  refine ⟨.request rfl rfl reqCtx_ok (refEnc_request (by decide +kernel)) (.nil _), ?_, ?_⟩
  · exact .response (e := outstanding) (rest := []) rfl rfl rfl (respCtx_ok _ _)
      (refEnc_response (by decide +kernel)) (.nil _)
  · exact .response (e := rejectedExchange serverSent (bytes "GET") .malformed 400) (rest := [])
      rfl rfl rfl (respCtx_ok _ _) (refEnc_response (by decide +kernel)) (.halfClose (.nil _))

theorem client_send : Runs (initial false) clientSend clientSent :=
  .cons (.move _ _ _ rfl (.clientRequest _ _ _ _ canSend_get))
    (.cons (.drainTransport _) .nil)

private theorem persistent_get : Persists getReq.version getReq.headers true := by
  unfold Persists
  rw [ite_eq_right (by decide), ite_eq_left (by decide)]

private theorem persistent_ok : Persists okHead.version okHead.headers true := by
  unfold Persists
  rw [ite_eq_right (by decide), ite_eq_left (by decide)]

theorem server_receive : Runs (initial true) serverReceive serverRead :=
  .cons (.move _ _ _ rfl (.serverHead _ _ _ true rfl rfl rfl rfl rfl persistent_get
    (by decide) (by decide) rfl))
    (.cons (.drainUser _) (.cons (.drainUser _) .nil))

theorem server_send : Runs serverRead serverSend serverSent := by
  have hp : serverRead.pending = [outstanding] := rfl
  have hmay : MayCloseLocally serverRead := .inr (by
    intro e he
    rw [hp, List.mem_singleton] at he
    subst e
    rfl)
  exact .cons (.move _ _ _ rfl (.serverFinal _ outstanding [] okHead (.length 0) true
    rfl rfl hp rfl (by decide) (by decide) (by decide) rfl (fun _ => hmay)
    (fun h => absurd h (by decide)))) (.cons (.drainTransport _) .nil)

theorem client_receive : ∃ t, Runs clientSent clientReceive t := by
  refine ⟨popUser (popUser clientRead), .cons (.move _ clientRead _ rfl ?_)
    (.cons (.drainUser _) (.cons (.drainUser _) .nil))⟩
  exact .clientFinal _ eC [] okHead (.length 0) true rfl rfl c1_pending
    (by decide) (by decide) (by decide) rfl rfl rfl persistent_ok

theorem server_reject : ∃ t, Runs serverSent serverReject t := by
  let bad := rejectedExchange serverSent (bytes "GET") .malformed 400
  let rejected := rejectedHeadState
  let sent := errorState demoCfg rejected bad [] .malformed 400
  exact ⟨popUser (popTransport (popTransport sent)),
    .cons (.move _ rejected _ rfl (.serverRejected _ _ _ 400 rfl rfl rfl rfl))
    (.cons (.move rejected sent _ rfl (.sendError _ bad [] .malformed 400 rfl rfl rfl rfl))
    (.cons (.drainTransport _) (.cons (.drainTransport _) (.cons (.drainUser _) .nil))))⟩

theorem append (p : Runs s xs t) (q : Runs t ys u) : Runs s (xs ++ ys) u := by
  induction p with
  | nil => exact q
  | cons step _ ih => exact .cons step (ih q)

theorem client_path : ∃ t, Runs (initial false) (clientSend ++ clientReceive) t := by
  obtain ⟨t, receive⟩ := client_receive
  exact ⟨t, append client_send receive⟩

theorem server_path : Runs (initial true) (serverReceive ++ serverSend) serverSent :=
  append server_receive server_send

theorem server_path_with_rejection :
    ∃ t, Runs (initial true) ((serverReceive ++ serverSend) ++ serverReject) t := by
  obtain ⟨t, reject⟩ := server_reject
  exact ⟨t, append server_path reject⟩

open Http1Spec.Interface Http1Spec.Ref

theorem malformed_report :
    (refDec.read serverConfig .request malformedBytes .open).events =
      [.rejectedHead .malformed (bytes "GET")] := by decide +kernel

/-- RFC 9112 permits 400 and closure at the prefix where the decoder rejected
    the field line. The agent can offer the entire segment in one operation. -/
theorem malformed_allowed : ∃ seen,
    ReadTo malformedBytes .open (refDec.read serverConfig .request malformedBytes .open) seen .open ∧
    ServerOk serverConfig seen .open (.reject 400 none) := by
  obtain ⟨seen, ending, readTo, report⟩ := ref_request serverConfig_ok rfl malformedBytes .open
  have h : ending = .open := readTo.elim And.right (fun x => x.2.1)
  subst ending
  unfold RequestReportOk at report
  rw [malformed_report] at report
  exact ⟨seen, readTo, report.2.2.2 400 rfl⟩

#print axioms server_path_with_rejection
#print axioms client_path
#print axioms malformed_allowed

end EndToEnd.Http.Control.Protocol
