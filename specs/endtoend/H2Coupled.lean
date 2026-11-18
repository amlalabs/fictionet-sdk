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

def boundary (p : Cursor) (apps : Side → Nat → Socket) : BoundaryState :=
  ⟨p.queues, p.codec, p.hosts, apps⟩

theorem join_paths {p last : Cursor} {h : List Event} (phy : Path PhysicalStep p h last)
    (apps : Side → Nat → Socket)
    (tcp : ∀ ep, ∃ t, Path (TcpCalled (iss ep)) (p.hosts ep) (project h (tcpObs ep)) t)
    (moves : ∀ ep id, ∃ t, Path (H2Move (config ep)) (apps ep id) (project h (h2Obs ep id)) t) :
    ∃ t, Path (Joined iss config) (boundary p apps) h t := by
  induction phy generalizing apps with
  | nil => exact ⟨_, .nil⟩
  | @cons p e q rest last step tail ih =>
    have onTcp (ep : Side) := projected_head (tcp ep)
    choose hosts hostStep hostRest using onTcp
    have same (ep : Side) : q.hosts ep = hosts ep := by
      rw [step.1]
      apply next_tcp (ep := ep) (hosts := p.hosts) (c := e.call)
      cases obs : tcpObs ep e.call <;> simpa only [obs] using hostStep ep
    have onApp (ep : Side) (id : Nat) := projected_head (moves ep id)
    choose next appStep appRest using onApp
    obtain ⟨finish, path⟩ := ih next (fun ep => by rw [same ep]; exact hostRest ep) appRest
    refine ⟨finish, .cons (t := boundary q next) ⟨step.2.1, fun ep => ⟨?_, fun id => ⟨step.2.2 ep id, ?_⟩⟩⟩ path⟩
    · change match tcpObs ep e.call with
        | none => q.hosts ep = p.hosts ep | some c => TcpCalled (iss ep) (p.hosts ep) c (q.hosts ep)
      rw [same ep]
      cases obs : tcpObs ep e.call <;> simpa only [obs] using hostStep ep
    · change match h2Obs ep id e.call with
        | none => next ep id = apps ep id | some c => H2Move (config ep) (apps ep id) c (next ep id)
      cases obs : h2Obs ep id e.call <;> simpa only [obs] using appStep ep id

theorem coupled : Coupled iss config history := by
  obtain ⟨last, physical⟩ := control_fifos
  let apps (ep : Side) (_ : Nat) : Socket := Socket.start (config ep) (start ep).view
  have tcp (ep : Side) : ∃ t, Path (TcpCalled (iss ep)) (host ep) (project history (tcpObs ep)) t := by
    refine ⟨run.2.hosts ep, ?_⟩
    have := run.2.valid ep
    rwa [tcpView_lower] at this
  have moves (ep : Side) (id : Nat) :
      ∃ t, Path (H2Move (config ep)) (apps ep id) (project history (h2Obs ep id)) t := by
    refine ⟨socketOf model (run.2.apps ep id), ?_⟩
    rw [show apps ep id = socketOf model (start ep) from (start_socket ep).symm]
    exact engine_path model_obligations (.start _ (start_made ep)) (run.2.engines ep id)
  obtain ⟨finish, path⟩ := join_paths physical apps tcp moves
  exact ⟨boundary startCursor apps, finish, rfl, fun _ _ => rfl, fun ep => ⟨rfl,rfl,rfl,rfl,rfl,source_sound ep,.inl rfl⟩,
    fun ep => ⟨_, start_view ep, fun _ => rfl⟩, path⟩

#print axioms coupled

end EndToEnd.Http2.Control.Fifo
