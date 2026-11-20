import H2Witness
import HttpControlWiring

/-! # The control run is coupled

Replay every physical and socket FIFO law and every socket's codec buffers
on the control history, then interleave that path with each TCP host's
checked steps and each HTTP/2 endpoint's spec moves into one `Joined` path. -/

namespace EndToEnd.Http2.Control.Fifo
open Composition Http.Transport Http2Spec.Interface Http2Spec.Interface.Satisfiable
open Http (Side TcpCall TcpCalled Queues Transfer ValidTransfers emptyQueues)
open Http.Control (Checked replay replay_path)

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def nextHosts (h : Side → TcpSpec.Host) : Call → Side → TcpSpec.Host
  | .tcp ep c => Function.update h ep (Http.Control.Fifo.nextHost ep (h ep) c)
  | _ => h

/-- Administrative TCP steps have no FIFO operations; the trace checks them. -/
def operations (h : Side → TcpSpec.Host) (c : Call) : List Transfer :=
  match c with
  | .tcp _ (.step ..) => []
  | _ => transfers iss h (nextHosts h c) c

private abbrev CheckedQueue (q : Queues) (ops : List Transfer) :=
  Option {t : Queues // ValidTransfers q ops t}

private def checkOps (q : Queues) : (ops : List Transfer) → CheckedQueue q ops
  | [] => some ⟨q,rfl⟩
  | .put k xs :: rest => do
    let t ← checkOps ((Transfer.put k xs).apply q) rest
    return ⟨t.val,trivial,t.property⟩
  | .offer k xs kept :: rest => do
    if ok : xs <+: q k ∧ kept <:+ xs then
      let t ← checkOps ((Transfer.offer k xs kept).apply q) rest
      return ⟨t.val,ok,t.property⟩
    else none
  | .check _ :: _ | .consume .. :: _ => none

private def checkSegment (req : IpSpec.Send) (o : TcpSpec.Outgoing) :
    Option (PLift (Http.encodedSegment req o)) :=
  match x : o.pair.localSocket.address, y : o.pair.remoteSocket.address with
  | .v4 src, .v4 dst =>
    match decoded : TcpProtoSpec.decode (.ipv4 src.toBitVec dst.toBitVec) req.payload with
    | .error _ => none
    | .ok seg =>
      if valid : req.source = TcpProtoSpec.beBytes 4 src.toNat ∧ req.destination = TcpProtoSpec.beBytes 4 dst.toNat ∧
          seg = { o.segment.toProto with header := { o.segment.toProto.header with
            checksum := seg.header.checksum, dataOffset := seg.header.dataOffset } } then
        some ⟨⟨src,dst,x,y,valid.1,valid.2.1,seg,decoded,valid.2.2⟩⟩
      else none
  | _, _ => none

private def checkSend (q : Queues) (ep : Side) (req : IpSpec.Send) (rest : List Transfer) :
    CheckedQueue q (.consume (.transmitted ep)
      (fun | .outgoing o => Http.encodedSegment req o | _ => False) :: rest) :=
  match first : q (.transmitted ep) with
  | .outgoing o :: xs => do
    let valid ← checkSegment req o
    let t ← checkOps (Function.update q (.transmitted ep) ((q (.transmitted ep)).drop 1)) rest
    return ⟨t.val, ⟨.outgoing o,xs,first,valid.down⟩, t.property⟩
  | _ => none

private def checkTransfers (h : Side → TcpSpec.Host) (q : Queues) (c : Call) :
    CheckedQueue q (operations h c) :=
  match c with
  | .ip ep (.send req) os fs =>
    if ordinary : req.ipv6 || req.protocol != 6 then checkOps q _ else do
      let t ← checkSend q ep req (os.flatMap (Http.ipOutput ep) ++
        [.put (.fromIp ep) (fs.map fun f => .packet f.bytes)])
      return ⟨t.val, by
        obtain ⟨⟨item,rest,head,ok⟩,tail⟩ := t.property
        simp [operations,transfers,Call.lower,Http.transfers,Http.ipInput,ordinary]
        refine ⟨⟨item,rest,head,?_⟩,tail⟩
        cases item <;> exact ok⟩
  | _ => checkOps q _

/-! ## Codec buffers -/

theorem codecNext_sound {ep : Side} {id : Nat} {b z : Buffers} {c : Call}
    (mine : socketCalled c = some (ep, id)) (ok : codecNext ep b c = some z) : codecStep ep id b c z := by
  simp [codecStep, mine, ok]

theorem codecStep_other {ep : Side} {id : Nat} {b : Buffers} {c : Call}
    (other : socketCalled c ≠ some (ep, id)) : codecStep ep id b c b := by
  simp [codecStep, other]

structure Cursor where
  hosts : Side → TcpSpec.Host
  queues : Queues
  codec : Side → Nat → Buffers

def CodecStep (s : Cursor) (e : Event) (t : Cursor) : Prop :=
  ∀ ep id, codecStep ep id (s.codec ep id) e.call (t.codec ep id)

def CallStep (s : Cursor) (e : Event) (t : Cursor) : Prop :=
  t.hosts = nextHosts s.hosts e.call ∧ ValidTransfers s.queues (operations s.hosts e.call) t.queues ∧
    CodecStep s e t

private def checkCodec (codec : Side → Nat → Buffers) (c : Call) :
    Option {z : Side → Nat → Buffers // ∀ ep id, codecStep ep id (codec ep id) c (z ep id)} :=
  match mine : socketCalled c with
  | none => some ⟨codec, fun _ _ => codecStep_other (by rw [mine]; simp)⟩
  | some (p, n) =>
    match next : codecNext p (codec p n) c with
    | none => none
    | some b => some ⟨fun ep id => if ep = p ∧ id = n then b else codec ep id, by
        intro ep id
        by_cases eq : ep = p ∧ id = n
        · obtain ⟨rfl, rfl⟩ := eq
          simpa using codecNext_sound mine next
        · simp only [eq, ↓reduceIte]
          exact codecStep_other (by rw [mine]; intro h; cases h; exact eq ⟨rfl, rfl⟩)⟩

private def check : Checked CallStep := fun s e => do
  let q ← checkTransfers s.hosts s.queues e.call
  let z ← checkCodec s.codec e.call
  return ⟨⟨nextHosts s.hosts e.call, q.val, z.val⟩, rfl, q.property, z.property⟩

def startCursor : Cursor := ⟨host, emptyQueues, fun _ _ => {}⟩

private theorem replayed : ∃ t, Path CallStep startCursor history t := by
  apply replay_path check
  decide +kernel

def PhysicalStep (s : Cursor) (e : Event) (t : Cursor) : Prop :=
  t.hosts = nextHosts s.hosts e.call ∧
    ValidTransfers s.queues (transfers iss s.hosts t.hosts e.call) t.queues ∧ CodecStep s e t

private theorem physical {s t : Cursor} {e : Event} (step : CallStep s e t)
    (admin : Administrative e.call) : PhysicalStep s e t := by
  obtain ⟨hosts, valid, codec⟩ := step
  refine ⟨hosts, ?_, codec⟩
  rw [hosts]
  cases e with | mk time c =>
    cases c <;> try exact valid
    rename_i ep tcp
    cases tcp <;> try exact valid
    exact ⟨admin, valid⟩

private theorem liftPath {s t : Cursor} (p : Path CallStep s events t)
    (admin : ∀ e ∈ events, Administrative e.call) : Path PhysicalStep s events t := by
  induction p with
  | nil => exact .nil
  | cons step _ ih => exact .cons (physical step (admin _ (by simp))) (ih (fun e h => admin e (by simp [h])))

theorem control_fifos : ∃ t, Path PhysicalStep startCursor history t := by
  obtain ⟨t, ok⟩ := replayed
  exact ⟨t, liftPath ok run.2.admin⟩

/-! ## Interleaving -/

theorem projected_head {V A : Type} {obs : Call → Option A} {R : V → A → V → Prop}
    {s : V} {e : Event} {es : List Event} (p : ∃ t, Path R s (project (e :: es) obs) t) :
    ∃ u, (match obs e.call with | none => u = s | some a => R s a u) ∧
      ∃ t, Path R u (project es obs) t := by
  obtain ⟨last, path⟩ := p
  cases x : obs e.call with
  | none => exact ⟨s, rfl, last, by simpa [project, x] using path⟩
  | some a =>
    have steps : Path R s (a :: project es obs) last := by simpa [project, x] using path
    cases steps with
    | cons one rest => exact ⟨_, one, last, rest⟩

private theorem next_tcp {hosts : Side → TcpSpec.Host} {c : Call} {t : TcpSpec.Host}
    (one : match tcpObs ep c with | none => t = hosts ep | some a => TcpCalled (iss ep) (hosts ep) a t) :
    (nextHosts hosts c) ep = t := by
  cases c <;> try exact one.symm
  rename_i side a
  by_cases eq : side = ep
  · subst side
    have : TcpCalled (iss ep) (hosts ep) a t := by simpa [tcpObs, lowerObs, Call.lower, Http.tcpObs] using one
    simpa [nextHosts] using Http.Control.Fifo.nextHost_exact this
  · have : t = hosts ep := by simpa [tcpObs, lowerObs, Call.lower, Http.tcpObs, eq] using one
    simpa [nextHosts, Function.update_of_ne (Ne.symm eq)] using this.symm

/-- Whether a call submits no reader input its engine refused. -/
def readsAccepted : Call → Bool
  | .h2 _ _ (.step p accepted) => !readerInput p || accepted
  | _ => true

/-- The engine accepts every reader input the control submits. -/
theorem history_reads : history.all (fun e => readsAccepted e.call) = true := by decide +kernel

private theorem accepted_of_reads {c : Call} {ep : Side} {id : Nat} {p : Input} {accepted : Bool}
    (ok : readsAccepted c = true) (obs : h2Obs ep id c = some (.step p accepted))
    (wire : readerInput p = true) : accepted = true := by
  cases c <;> simp [h2Obs] at obs
  simp_all [readsAccepted]

def boundary (p : Cursor) (apps : Side → Nat → Socket) : BoundaryState :=
  ⟨p.queues, p.codec, p.hosts, apps⟩

/-- The control's codec buffers, TCP hosts and model engine calls joined into
one path. Each model call is a spec move under the codec laws, which bind
every read's result to the next submission on the socket. Each reader input
the calls submit is accepted (`reads`), so it kept its stream's content count
below 2^64 (`accepted_fits`). -/
theorem join_paths {p last : Cursor} {h : List Event} (phy : Path PhysicalStep p h last)
    (apps : Side → Nat → Model) (g : Side → Nat → Option (Input × Hpack.Ctx))
    (reach : ∀ ep id, model.Reachable (config ep) (apps ep id))
    (agrees : ∀ ep id, HeldAgrees model (apps ep id) (p.codec ep id).held (g ep id))
    (tcp : ∀ ep, ∃ t, Path (TcpCalled (iss ep)) (p.hosts ep) (project h (tcpObs ep)) t)
    (engines : ∀ ep id, ∃ t, Path (EngineCall model) (apps ep id) (project h (h2Obs ep id)) t)
    (reads : ∀ e ∈ h, readsAccepted e.call = true) :
    ∃ t, Path (Joined iss config) (boundary p (fun ep id => socketAt model (apps ep id) (g ep id))) h t := by
  induction phy generalizing apps g with
  | nil => exact ⟨_, .nil⟩
  | @cons p e q rest last step tail ih =>
    have onTcp (ep : Side) := projected_head (tcp ep)
    choose hosts hostStep hostRest using onTcp
    have same (ep : Side) : q.hosts ep = hosts ep := by
      rw [step.1]
      apply next_tcp (ep := ep) (hosts := p.hosts) (c := e.call)
      cases obs : tcpObs ep e.call <;> simpa only [obs] using hostStep ep
    have onApp (ep : Side) (id : Nat) := projected_head (engines ep id)
    choose next appStep appRest using onApp
    have track (ep : Side) (id : Nat) :
        CallOrStay model (apps ep id) (h2Obs ep id e.call) (next ep id) := by
      have called := appStep ep id
      cases obs : h2Obs ep id e.call <;> simp only [obs] at called <;> exact called
    have fit (ep : Side) (id : Nat) (p : Input) (accepted : Bool)
        (obs : h2Obs ep id e.call = some (.step p accepted)) (wire : readerInput p = true) :
        p.countsFit (model.view (apps ep id)) := by
      have stepped : model.step (apps ep id) p = (accepted, next ep id) := by
        have called := track ep id
        rw [obs] at called
        obtain ⟨-, -, stepped⟩ := (called : EngineCall model (apps ep id) (.step p accepted) (next ep id))
        exact stepped
      rw [accepted_of_reads (reads e (List.mem_cons_self ..)) obs wire] at stepped
      exact accepted_fits model_obligations (reach ep id) stepped wire
    have each (ep : Side) (id : Nat) := socket_step model_obligations (reach ep id) (agrees ep id)
      (step.2.2 ep id) (track ep id) (fit ep id)
    choose g' moved agrees' reach' using each
    obtain ⟨finish, path⟩ := ih next g' reach' agrees' (fun ep => by rw [same ep]; exact hostRest ep)
      appRest (fun x mem => reads x (List.mem_cons_of_mem _ mem))
    refine ⟨finish, .cons (t := boundary q (fun ep id => socketAt model (next ep id) (g' ep id)))
      ⟨step.2.1, fun ep => ⟨?_, fun id => ⟨step.2.2 ep id, ?_⟩⟩⟩ path⟩
    · change match tcpObs ep e.call with
        | none => q.hosts ep = p.hosts ep | some c => TcpCalled (iss ep) (p.hosts ep) c (q.hosts ep)
      rw [same ep]
      cases obs : tcpObs ep e.call <;> simpa only [obs] using hostStep ep
    · have move := moved ep id
      change match h2Obs ep id e.call with
        | none => socketAt model (next ep id) (g' ep id) = socketAt model (apps ep id) (g ep id)
        | some c => H2Move (config ep) (socketAt model (apps ep id) (g ep id)) c
            (socketAt model (next ep id) (g' ep id))
      cases obs : h2Obs ep id e.call with
      | none => rw [obs] at move; exact move
      | some c => rw [obs] at move; exact move

theorem coupled : Coupled iss config history := by
  obtain ⟨last, physical⟩ := control_fifos
  have tcp (ep : Side) : ∃ t, Path (TcpCalled (iss ep)) (host ep) (project history (tcpObs ep)) t := by
    refine ⟨run.2.hosts ep, ?_⟩
    have := run.2.valid ep
    rwa [tcpView_lower] at this
  obtain ⟨finish, path⟩ := join_paths physical (fun ep _ => start ep) (fun _ _ => none)
    (fun ep _ => .start _ (start_made ep)) (fun _ _ => heldAgrees_none) tcp
    (fun ep id => ⟨run.2.apps ep id, run.2.engines ep id⟩)
    (fun e mem => List.all_eq_true.mp history_reads e mem)
  exact ⟨_, finish, rfl, fun _ _ => rfl, fun ep => ⟨rfl,rfl,rfl,rfl,rfl,source_sound ep,.inl rfl⟩,
    fun ep => ⟨_, start_view ep, fun _ => start_socket ep⟩, path⟩

#print axioms coupled

end EndToEnd.Http2.Control.Fifo

namespace EndToEnd.Http2.Control
open Http.Transport
open Http (Side)

/-- The control's paths at each endpoint, its HTTP/2 moves from the coupled
history. -/
theorem endpoints (ep : Side) : EndpointRun ep (Http.ipCfg ep) (iss ep) (config ep) history :=
  endpoints_of ep (Fifo.coupled.moves ep)

end EndToEnd.Http2.Control
