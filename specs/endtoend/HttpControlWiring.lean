import HttpWitness
import HttpWiring

namespace EndToEnd.Http.Control.Fifo
open Composition Transport

private instance : DecidableEq TcpSpec.Incoming := fun ⟨a,b,c⟩ ⟨x,y,z⟩ =>
  decidable_of_iff (a = x ∧ b = y ∧ c = z) (by simp)

deriving instance DecidableEq for Item

def nextHost (ep : Side) (h : TcpSpec.Host) : TcpCall → TcpSpec.Host
  | .step _ t => t
  | .receive i ch => h.receive i (receiveIss (iss ep) h i) ch
  | .write id span ch => h.command id (.write span false) (commandIss (iss ep) h id) ch
  | .transmit _ => (nextIp h).2
  | .read _ => (nextUser h).2

theorem nextHost_exact (ok : TcpCalled (iss ep) h c t) : nextHost ep h c = t := by
  cases c with
  | step _ _ => exact ok.2.1
  | receive _ _ => exact ok.2.symm
  | transmit _ | read _ => exact congrArg Prod.snd ok
  | write _ _ _ => exact ok.1.symm

def nextHosts (h : Side → TcpSpec.Host) : Call → Side → TcpSpec.Host
  | .tcp ep c => Function.update h ep (nextHost ep (h ep) c)
  | _ => h

/-- Administrative TCP steps have no FIFO operations. The finite control's
    endpoint paths separately establish their TCP host transitions. -/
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

private def checkSegment (req : IpSpec.Send) (o : TcpSpec.Outgoing) : Option (PLift (encodedSegment req o)) :=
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
    CheckedQueue q (.consume (.transmitted ep) (fun | .outgoing o => encodedSegment req o | _ => False) :: rest) :=
  match first : q (.transmitted ep) with
  | .outgoing o :: xs => do
    let valid ← checkSegment req o
    let t ← checkOps (Function.update q (.transmitted ep) ((q (.transmitted ep)).drop 1)) rest
    return ⟨t.val, ⟨.outgoing o,xs,first,valid.down⟩, t.property⟩
  | _ => none

private def checkTransfers (h : Side → TcpSpec.Host) (q : Queues) (c : Call) : CheckedQueue q (operations h c) :=
  match c with
  | .ip ep (.send req) os fs =>
    if ordinary : req.ipv6 || req.protocol != 6 then checkOps q _ else do
      let t ← checkSend q ep req (os.flatMap (ipOutput ep) ++ [.put (.fromIp ep) (fs.map fun f => .packet f.bytes)])
      return ⟨t.val, by
        obtain ⟨⟨item,rest,head,ok⟩,tail⟩ := t.property
        simp [operations,transfers,ipInput,ordinary]
        refine ⟨⟨item,rest,head,?_⟩,tail⟩
        cases item <;> exact ok⟩
  | _ => checkOps q _

structure Cursor where
  hosts : Side → TcpSpec.Host
  queues : Queues

def CallStep (s : Cursor) (e : Event) (t : Cursor) : Prop :=
  t.hosts = nextHosts s.hosts e.call ∧ ValidTransfers s.queues (operations s.hosts e.call) t.queues

private def check : Checked CallStep := fun s e => do
  let q ← checkTransfers s.hosts s.queues e.call
  return ⟨⟨nextHosts s.hosts e.call,q.val⟩, rfl, q.property⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem replayed : ∃ t, Path CallStep ⟨host,emptyQueues⟩ history t := by
  apply replay_path check
  decide +kernel

def PhysicalStep (s : Cursor) (e : Event) (t : Cursor) : Prop :=
  t.hosts = nextHosts s.hosts e.call ∧
    ValidTransfers s.queues (transfers iss s.hosts t.hosts e.call) t.queues

private theorem physical {s t : Cursor} {e : Event} (step : CallStep s e t)
    (admin : Administrative e.call) : PhysicalStep s e t := by
  obtain ⟨hosts,valid⟩ := step
  refine ⟨hosts, ?_⟩
  rw [hosts]
  cases e with | mk time c =>
    cases c <;> try exact valid
    rename_i ep tcp
    cases tcp <;> try exact valid
    exact ⟨admin,valid⟩

private theorem liftPath {s t : Cursor} (p : Path CallStep s events t)
    (admin : ∀ e ∈ events, Administrative e.call) : Path PhysicalStep s events t := by
  induction p with
  | nil => exact .nil
  | cons step _ ih => exact .cons (physical step (admin _ (by simp))) (ih (fun e h => admin e (by simp [h])))

/-- Replay every physical and socket FIFO law, including the administrative
    TCP guard, on the original ordered call history. -/
theorem control_fifos : ∃ t, Path PhysicalStep ⟨host,emptyQueues⟩ history t := by
  obtain ⟨t,ok⟩ := replayed
  exact ⟨t, liftPath ok run.2.admin⟩

#print axioms control_fifos

end EndToEnd.Http.Control.Fifo
