import SshEndEngine
import HttpHistory

/-! # The SSH release target

One SSH server over the same link, IPv4, TCP, owned byte stream and routed
medium as the HTTP/1 and HTTP/2 controls. Every lower-layer call is the
HTTP/1 history's call of the same name (`Call.lower`), so the HTTP/1 TCP
relation, FIFO transfers and edge history are reused unchanged.

Above the byte stream, each server socket runs one SSH server engine
(`SshSpec.Interface.Engine`): its identification reader, its packet reader,
its payload delivery, its steps and its writer. The agent's socket has no
SSH layer: the agent is the party under test, and writes octets of its own
choosing. -/

namespace EndToEnd.SecureShell
open Composition
open SshSpec SshSpec.Interface

open Http (Side TcpCall)

deriving instance DecidableEq for SshSpec.Packet
deriving instance DecidableEq for SshSpec.TransportOutput
deriving instance DecidableEq for SshSpec.Notice
deriving instance DecidableEq for SshSpec.Received
deriving instance DecidableEq for SshSpec.Input
deriving instance DecidableEq for SshSpec.Observation

/-- A call on one SSH server socket (the engine API,
`SshSpec.Interface.Engine`):
* `identify buffer result`: the identification reader on the octets read
  so far (RFC 4253 §4.2);
* `payload materials ignored wire index payload`: the packet reader, under
  the server's receive materials, on the octets after the identification
  line, gives `payload` at `index` (RFC 4253 §6-6.4, §7.3);
* `deliver payload input`: one payload becomes an engine input at the
  current state (RFC 4251 §5-7, RFC 4253 §11);
* `step input result`: one engine input, with its observation, or `none`
  when the engine does not accept it;
* `write outputs octets`: the writer's octets for the transport outputs
  drained so far (RFC 4253 §4.2, §6). -/
inductive SshCall where
  | identify (buffer : Bytes) (result : Option (Input × Bytes))
  | payload (materials : List Material) (ignored : List Nat) (wire : Bytes) (index : Nat)
      (payload : Bytes)
  | deliver (payload : Bytes) (input : Input)
  | step (input : Input) (result : Option Observation)
  | write (outputs : List TransportOutput) (octets : Bytes)
  deriving DecidableEq

inductive Call where
  | ingress (frames : List Bytes)
  | network (e : NetworkSpec.VisibleEntry)
  | writeExternal (port : Nat) (bytes : Bytes)
  | link (side : Side) (input : LinkEngineSpec.Action) (output : Option LinkEngineSpec.Output)
  | receiveFrame (side : Side) (wire : Bytes)
  | ip (side : Side) (input : IpSpec.Message) (received : List IpSpec.Output) (sent : List IpSpec.Frame)
  | tcp (side : Side) (call : TcpCall)
  | stream (side : Side) (connection : Nat) (action : ByteStream.Service.Input)
      (result : ByteStream.Service.Output)
  /-- A call on the server's SSH engine for one connection. -/
  | ssh (connection : Nat) (call : SshCall)

/-- The same call in the HTTP/1 history's alphabet, for every layer below
SSH. -/
def Call.lower : Call → Option Http.Call
  | .ingress fs => some (.ingress fs)
  | .network e => some (.network e)
  | .writeExternal p b => some (.writeExternal p b)
  | .link s i o => some (.link s i o)
  | .receiveFrame s w => some (.receiveFrame s w)
  | .ip s i r t => some (.ip s i r t)
  | .tcp s c => some (.tcp s c)
  | .stream s n a r => some (.stream s n a r)
  | .ssh .. => none

structure Event where
  time : Nat
  call : Call

def Event.lower (e : Event) : Option Http.Event := e.call.lower.map (⟨e.time, ·⟩)

def lowered (h : List Event) : List Http.Event := h.filterMap Event.lower

/-- The persisted log: every raw frame the agent offers, and every notice the
server application takes from its SSH engine, with its connection: who
authenticated, which channels opened, each request, the data read and why
the connection ended. -/
inductive Entry where
  | attempt (time : Nat) (frame : Bytes)
  | notice (time connection : Nat) (notice : Notice)
  deriving DecidableEq

def capture (e : Event) : List Entry :=
  match e.call with
  | .ingress frames => frames.map (.attempt e.time)
  | .ssh id (.step .drainNotice (some (.notice (some n)))) => [.notice e.time id n]
  | _ => []

def project {T : Type} (h : List Event) (f : Call → Option T) :=
  h.filterMap fun e => f e.call

def sshObs (id : Nat) : Call → Option SshCall
  | .ssh n c => if n = id then some c else none
  | _ => none

/-! ## One SSH server as the spec sees it -/

/-- The adapter's parameters in the engine's obligations: the primitives,
the identification receive mode, the server's own receive limits and the
limits it assumes of the peer. -/
structure Profile where
  prims : Ssh.Prims
  mode : Ssh.IdentMode
  own : Ssh.Limits
  peer : Ssh.Limits

/-- RFC 4253 §4.2, §6-6.4, §7.3, §11 and the engine relation: one call on a
server as the engine's obligations state it, on its spec state. A read
leaves the state as it was: the identification line's input
(`IdentInput`); a payload that some sound reading of the wire carries at
that index under every key exchange output the materials name
(`RecvDirectionSound`); a delivered payload's input (`PayloadInput`). A
step is a `Transition`, and a refused step is one the spec has no
transition for. A write is octets that carry the outputs whenever some
octets do (`Transmits`). -/
def SshMove (pr : Profile) (cfg : Config) (s : State) : SshCall → State → Prop
  | .identify b r, t => t = s ∧ IdentInput pr.mode b r
  | .payload mats ig wire i p, t => t = s ∧ ∀ kexes, MaterialsAt pr.prims .c2s mats kexes →
      ∃ pays, pays[i]? = some p ∧ Ssh.RecvDirectionSound pr.prims .c2s kexes pr.own wire pays ig
  | .deliver p i, t => t = s ∧ PayloadInput s p i
  | .step i (some o), t => Transition cfg s i o t
  | .step i none, t => t = s ∧ ¬ ∃ o u, Transition cfg s i o u
  | .write outs octets, t => t = s ∧
      ((∃ wire, Transmits pr.prims pr.peer outs wire) → Transmits pr.prims pr.peer outs octets)

/-! ## One SSH server as an implementation runs it -/

/-- A call on an implementation `e` of the engine API. -/
def EngineCall {σ : Type} (e : Engine σ) (s : σ) : SshCall → σ → Prop
  | .identify b r, t => e.identify b = r ∧ t = s
  | .payload mats ig wire i p, t => (e.payloads mats ig wire)[i]? = some p ∧ t = s
  | .deliver p i, t => e.deliver (e.view s) p = i ∧ t = s
  | .step i (some o), t => e.step s i = some (o, t)
  | .step i none, t => e.step s i = none ∧ t = s
  | .write outs octets, t => e.write outs = octets ∧ t = s

/-- An engine that meets its obligations makes only spec moves, and stays
reachable. -/
theorem engine_move {σ : Type} {e : Engine σ} {pr : Profile} {cfg : Config}
    (valid : cfg.Valid) (ob : Obligations pr.prims pr.mode pr.own pr.peer cfg e) {s t : σ}
    {c : SshCall} (reach : e.Reachable cfg s) (call : EngineCall e s c t) :
    SshMove pr cfg (e.view s) c (e.view t) ∧ e.Reachable cfg t := by
  cases c with
  | identify b r =>
    obtain ⟨hr, rfl⟩ := call
    exact ⟨⟨rfl, hr ▸ ob.identify b⟩, reach⟩
  | payload mats ig wire i p =>
    obtain ⟨hp, rfl⟩ := call
    exact ⟨⟨rfl, fun kexes hm => ⟨_, hp, ob.readSound mats kexes ig wire hm⟩⟩, reach⟩
  | deliver p i =>
    obtain ⟨hi, rfl⟩ := call
    exact ⟨⟨rfl, hi ▸ ob.deliver _ p⟩, reach⟩
  | step i r =>
    cases r with
    | some o => exact ⟨ob.step valid s i o t reach call, .step reach call⟩
    | none =>
      obtain ⟨refused, rfl⟩ := call
      refine ⟨⟨rfl, ?_⟩, reach⟩
      rintro ⟨o, u, tr⟩
      have := ob.accepts valid _ i o u reach tr
      rw [refused] at this
      cases this
  | write outs octets =>
    obtain ⟨hw, rfl⟩ := call
    exact ⟨⟨rfl, fun ex => hw ▸ ob.write outs ex⟩, reach⟩

theorem engine_path {σ : Type} {e : Engine σ} {pr : Profile} {cfg : Config}
    (valid : cfg.Valid) (ob : Obligations pr.prims pr.mode pr.own pr.peer cfg e) {s t : σ}
    {cs : List SshCall} (reach : e.Reachable cfg s) (run : Path (EngineCall e) s cs t) :
    Path (SshMove pr cfg) (e.view s) cs (e.view t) := by
  induction run with
  | nil => exact .nil
  | cons call _ ih =>
    obtain ⟨move, next⟩ := engine_move valid ob reach call
    exact .cons move (ih next)

/-- From its constructor, an implementation's calls are spec moves from the
configuration's initial state. -/
theorem engine_start_path {σ : Type} {e : Engine σ} {pr : Profile} {cfg : Config}
    (valid : cfg.Valid) (ob : Obligations pr.prims pr.mode pr.own pr.peer cfg e) {t : σ}
    {cs : List SshCall} (run : Path (EngineCall e) (e.start cfg) cs t) :
    Path (SshMove pr cfg) (initial cfg) cs (e.view t) := by
  have := engine_path valid ob .start run
  rwa [ob.start valid] at this

end EndToEnd.SecureShell
