import HttpWitness
import HttpInterleaving

namespace EndToEnd.Http.Control.Codec
open HttpSpec HttpSpec.Interface Http1Spec.Ref Composition

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def config : Side → Http1Spec.Interface.DecoderConfig
  | .server => serverConfig
  | .agent => clientConfig

private def getExchange := HttpSpec.exchange (initial true) getReq .none true
private def badExchange := HttpSpec.rejectedExchange Protocol.serverSent (bytes "GET") .malformed 400
private def rejected : State :=
  { Protocol.serverSent with
    read := .discard
    stopRequests := true
    nextNumber := Protocol.serverSent.nextNumber + 1
    pending := Protocol.serverSent.pending ++ [badExchange] }

private abbrev Production (s t : State) (i : Input) := ∃ outs, NewWrites s t outs ∧
  Encodes demoCfg demoFacts demoSf refEnc s (commandWait i) none outs none

private structure Advance (s : State) (i : Input) (o : Observation) where
  next : State
  legal : Transition demoCfg demoFacts s i o next
  produced : Production s next i

private structure Site where
  before : State
  input : Input
  after : Advance before input .silent

private theorem persist {v : HttpSpec.Version} {fs : List HttpSpec.Field} (v11 : v = {major := 1, minor := 1}) (open_ : option fs "close" = false) :
    Persists v fs true := by
  subst v
  unfold Persists
  rw [ite_eq_right (by simp [open_]), ite_eq_left (by decide)]

private def sites : List Site := [
  ⟨initial false, .app (.request getReq .none false),
    ⟨c1, .move _ _ _ rfl (.clientRequest _ _ _ _ canSend_get),
      ⟨[.writeRequest getReq .none],newWrites_of_append rfl,Protocol.reference_production.1⟩⟩⟩,
  ⟨initial true, .requestHead getReq .none,
    ⟨receiveRequest (initial true) getReq .none true,
      .move _ _ _ rfl (.serverHead _ _ _ true rfl rfl rfl rfl rfl (persist rfl (by decide))
        (by decide) (by decide) rfl), ⟨[],newWrites_of_append rfl,.nil _⟩⟩⟩,
  ⟨Protocol.serverRead, .app (.response okHead (.length 0) true),
    ⟨startResponse (resumeAfterConnect Protocol.serverRead getExchange) getExchange [] okHead (.length 0),
      by
        have hp : Protocol.serverRead.pending = [getExchange] := rfl
        have mayClose : MayCloseLocally Protocol.serverRead := .inr (by
          intro e he
          rw [hp,List.mem_singleton] at he
          subst e
          rfl)
        exact .move _ _ _ rfl (.serverFinal _ getExchange [] okHead (.length 0) true rfl rfl hp rfl
          (by decide) (by decide) (by decide) rfl (fun _ => mayClose) (fun h => absurd h (by decide))),
      ⟨[.writeResponse okHead (.length 0)],newWrites_of_append rfl,Protocol.reference_production.2.1⟩⟩⟩,
  ⟨Protocol.clientSent,.responseHead okHead (.length 0),
    ⟨receiveResponse demoCfg Protocol.clientSent eC [] okHead (.length 0) true,
      .move _ _ _ rfl (.clientFinal _ eC [] okHead (.length 0) true rfl rfl c1_pending
        (by decide) (by decide) (by decide) rfl rfl rfl (persist rfl (by decide))),
      ⟨[],newWrites_of_append rfl,.nil _⟩⟩⟩,
  ⟨Protocol.serverSent,.rejectedHead .malformed (bytes "GET"),
    ⟨rejected, .move _ _ _ rfl (.serverRejected _ _ _ 400 rfl rfl rfl rfl),
      ⟨[],newWrites_of_append rfl,.nil _⟩⟩⟩,
  ⟨rejected,.drive,⟨errorState demoCfg rejected badExchange [] .malformed 400,
    .move _ _ _ rfl (.sendError _ badExchange [] .malformed 400 rfl rfl rfl rfl),
    ⟨[.writeResponse r400 (.length 0),.halfClose],newWrites_of_append rfl,Protocol.reference_production.2.2⟩⟩⟩]

private theorem newWrites_nil {s t : State} (sub : t.transport.Sublist s.transport) : NewWrites s t [] := by
  refine ⟨t.transport, by simp, sub, ?_⟩
  intro kept more eq _
  rw [eq]
  simp

private def advance (s : State) (i : Input) (o : Observation) : Option (Advance s i o) :=
  match i,o with
  | .drainTransport,.transport out => if eq : s.transport.head? = out then some
      ⟨_, eq ▸ Transition.drainTransport s, ⟨[],newWrites_nil (List.drop_sublist _ _),.nil _⟩⟩ else none
  | .drainUser,.user out => if eq : s.user.head? = out then some
      ⟨{s with user := s.user.drop 1}, eq ▸ Transition.drainUser s,
        ⟨[],newWrites_nil (s := s) (t := {s with user := s.user.drop 1}) (List.Sublist.refl _),.nil _⟩⟩ else none
  | other,.silent => sites.findSome? fun x => if hs : x.before = s then
      if hi : x.input = other then some ⟨x.after.next, hs ▸ hi ▸ x.after.legal, hs ▸ hi ▸ x.after.produced⟩ else none
    else none
  | _,_ => none

deriving instance DecidableEq for Wire

private def accept {cfg s₀ w₀ i₀} (proof : Offered cfg refDec s₀ w₀ i₀)
    (s : State) (w : Wire) (i : Input) : Option (PLift (Offered cfg refDec s w i)) :=
  if hs : s₀ = s then if hw : w₀ = w then if hi : i₀ = i then
    some ⟨hs ▸ hw ▸ hi ▸ proof⟩ else none else none else none

private def offered (ep : Side) (s : State) (w : Wire) (i : Input) :
    Option (PLift (Offered (config ep) refDec s w i)) := match ep with
  | .server => accept Protocol.reference_inputs.1 s w i <|> accept Protocol.reference_inputs.2.2.2 s w i
  | .agent => accept Protocol.reference_inputs.2.2.1 s w i

private def reset (ep : Side) (s : State) (w : Wire) : {u // Restart (config ep) s w u} :=
  match ep with
  | .server =>
    if eq : w = ⟨getBytes,.open,some .request,[.requestHead getReq .none]⟩ then
      ⟨{w with input := [], taken := []}, by
        subst w
        exact .next rfl (by decide) realC_read_back.2 (feeds_of_report (cut := [.requestHead getReq .none])
          (by decide +kernel) rfl)⟩
    else ⟨w,.stay w⟩
  | .agent =>
    if eq : w = ⟨okBytes,.open,some (.response getReq.method getReq.headers),[.responseHead okHead (.length 0)]⟩ then
      ⟨{w with input := [], taken := []}, by
        subst w
        exact .next rfl (by decide) ok_report.2 (feeds_of_report (cut := [.responseHead okHead (.length 0)])
          (by decide +kernel) rfl)⟩
    else ⟨w,.stay w⟩

private def readNext (ep : Side) (id : Nat) (s : State) (w : Wire) (ev : SocketEvent) :
    Option {u // decoderStep (config ep) ep id s w (ev.call ep id) u} :=
  match ev with
  | .http i _ =>
    if below : fromBelow i = true then do
      let p ← offered ep s w i
      return ⟨{ w with side := w.sideIn s, taken := w.taken ++ [i] }, w, .stay w,
        by simp [SocketEvent.call,below,p.down]⟩
    else some ⟨w,w,.stay w,by simp [SocketEvent.call,below]⟩
  | .stream .pull (.event (some (.data r))) =>
    let u := reset ep s w
    if opened : u.val.conn = .open then some ⟨{u.val with input := u.val.input ++ r.bytes},u.val,u.property,
      by simp [SocketEvent.call,opened]⟩ else none
  | .stream (.receive _) _ | .stream (.submit _) _ | .stream .transmit _ => some ⟨w,w,.stay w,rfl⟩
  | _ => none

private def encodedEntry (out : TransportOut) (b : Bytes) (p : Encoded none out b none) (o : TransportOut) :
    Option {bs // Encoded none o bs none} :=
  if eq : out = o then some ⟨b,eq ▸ p⟩ else none

private def encode (o : TransportOut) : Option {bs // Encoded none o bs none} :=
  encodedEntry (.writeRequest getReq .none) getBytes
    (.request (ctx := reqCtx) (refEnc_request (by decide +kernel))) o <|>
  encodedEntry (.writeResponse okHead (.length 0)) okBytes
    (.response (ctx := respCtx getExchange) (closes := false) (refEnc_response (by decide +kernel))) o <|>
  encodedEntry (.writeResponse r400 (.length 0)) Engine.badReply
    (.response (ctx := respCtx badExchange) (closes := true) (refEnc_response (by decide +kernel))) o <|>
  encodedEntry .halfClose [] .halfClose o

private def buffers (w : Wire) (bs : Bytes) : CodecBuffers := { read := w, waiting := bs }

private def writeNext (ep : Side) (id : Nat) (w u : Wire) (bs : Bytes) (ev : SocketEvent) :
    Option {zs // encoderStep ep id (buffers w bs) (ev.call ep id) (buffers u zs)} :=
  match ev with
  | .http .drainTransport (.transport (some out)) => do
    let p ← encode out
    return ⟨bs ++ p.val, by simpa [encoderStep,SocketEvent.call,buffers] using
      (show ∃ b, Encoded none out b none ∧ bs ++ p.val = bs ++ b from ⟨p.val,p.property,rfl⟩)⟩
  | .stream (.submit (.write r)) (.submitted ok) =>
    if owned : r.bytes <+: bs then
      some ⟨if ok then bs.drop r.bytes.length else bs, by
        simp [encoderStep,SocketEvent.call,buffers,owned]⟩
    else if raw : ep = .agent ∧ bs = [] then some ⟨bs, by
      simp [encoderStep,SocketEvent.call,buffers,raw.1,raw.2]⟩ else none
  | .http (.requestHead ..) _ | .http (.responseHead ..) _ | .http (.rejectedHead ..) _
  | .http (.app _) _ | .http .drive _ | .http .drainUser _
  | .stream (.receive _) _ | .stream .pull _ | .stream .transmit _ | .stream (.submit .finishWrite) _ =>
    some ⟨bs,rfl,rfl⟩
  | _ => none

private structure Position where
  http : State
  read : Wire := ⟨[],.open,none,[]⟩
  waiting : Bytes := []

private def Position.view (p : Position) : SocketView := ⟨p.http,buffers p.read p.waiting⟩

private abbrev Step (ep : Side) (id : Nat) := SocketStep (config ep) demoCfg demoFacts demoSf ep id

private def check (ep : Side) (id : Nat) : Checked (fun (s : Position) ev (t : Position) => Step ep id s.view ev t.view) :=
  fun (s : Position) ev => match ev with
  | .http i o => do
    let read ← readNext ep id s.http s.read (.http i o)
    let sent ← writeNext ep id s.read read.val s.waiting (.http i o)
    let a ← advance s.http i o
    return ⟨⟨a.next,read.val,sent.val⟩,read.property,sent.property,a.legal,a.produced⟩
  | .stream i o => do
    let read ← readNext ep id s.http s.read (.stream i o)
    let sent ← writeNext ep id s.read read.val s.waiting (.stream i o)
    return ⟨⟨s.http,read.val,sent.val⟩,read.property,sent.property,rfl,rfl⟩

private theorem projectView {ep : Side} {id : Nat} {es : List SocketEvent} {s t : Position} (path : Path (fun (s : Position) ev (t : Position) => Step ep id s.view ev t.view) s es t) :
    Path (Step ep id) s.view es t.view := by
  induction path with
  | nil => exact .nil
  | cons one _ ih => exact .cons one ih

private def connection : Call → Option Nat
  | .http _ n .. | .stream _ n .. => some n
  | _ => none

private theorem ids : (project history connection).all (· ≤ 1) = true := by decide +kernel

private theorem checked_path (ep : Side) (id : Nat)
    (ok : (replay (check ep id) {http := initial (ep == .server)} (project history (socketObs ep id))).isSome = true) :
    ∃ t, Path (Step ep id) ⟨initial (ep == .server),{}⟩ (project history (socketObs ep id)) t := by
  obtain ⟨t,path⟩ := replay_path (check ep id) ok
  exact ⟨t.view,projectView path⟩

theorem socket_paths (ep : Side) (id : Nat) :
    ∃ t, Path (SocketStep (config ep) demoCfg demoFacts demoSf ep id) ⟨initial (ep == .server),{}⟩
      (project history (socketObs ep id)) t := by
  match id with
  | 0 | 1 =>
    apply checked_path
    cases ep <;> decide +kernel
  | n+2 =>
    have empty : project history (socketObs ep (n+2)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x mem
      obtain ⟨e,he,found⟩ := List.mem_filterMap.mp mem
      have used : connection e.call = some (n+2) := by
        change socketObs ep (n+2) e.call = some x at found
        cases hc : e.call <;> simp [socketObs,connection,hc] at found ⊢ <;> exact found.2.1
      have small := List.all_eq_true.mp ids (n+2) (List.mem_filterMap.mpr ⟨e,he,used⟩)
      simp at small
    rw [empty]
    exact ⟨_,.nil⟩

#print axioms socket_paths

end EndToEnd.Http.Control.Codec
