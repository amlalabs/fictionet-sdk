import UdpLayer.Inv.Sim
import UdpLayer.Record.Udp

/-! # The fields of `Sim`, and what each reads

`Fld` names the fields of `Sim`; `Fld.holds` states each one word for word,
and `sim_iff` says `Sim` is all of them. `Obs` names what `Sim` reads beside
the layer's record: the parts of the reading's state `q`, the receive port
each handle names (all `Sim` reads of the answers `ups`), and the row count
`n`; `Obs.Same` says a step keeps one. `Fld.reads` lists the record parts
(`UdpLayerRecord.Part`) each field reads, and `Fld.obs` the other parts. The
configuration `c` and the memory `mem` are the same before and after a step.
-/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open UdpLayerRecord

set_option autoImplicit false

namespace UdpLayerSim

/-- What `Sim` reads beside the layer's record: the reading's state (`ports`,
`held`, `sent`, `hostBootstrap` of its host; `sending`; `errors`;
`ephemeralBinds`; `sockets`), the receive port each handle names (`handles`), and the
row count (`count`). -/
inductive Obs where
  | ports | held | sent | hostBootstrap | sending | errors | ephemeralBinds | sockets | handles | count
  deriving DecidableEq

/-- The reading's state `q'`, answers `ups'` and count `n'` keep part `o` of
`q`, `ups` and `n`. -/
def Obs.Same (q : Udp.Host.Run) (ups : List Up') (n : Usize)
    (q' : Udp.Host.Run) (ups' : List Up') (n' : Usize) : Obs → Prop
  | .ports => q'.host.ports = q.host.ports
  | .held => q'.host.held = q.host.held
  | .sent => q'.host.sent = q.host.sent
  | .hostBootstrap => q'.host.bootstrap = q.host.bootstrap
  | .sending => q'.sending = q.sending
  | .errors => q'.errors = q.errors
  | .ephemeralBinds => q'.ephemeralBinds = q.ephemeralBinds
  | .sockets => q'.sockets = q.sockets
  | .handles => ∀ hd, handlePort ups' hd = handlePort ups hd
  | .count => n' = n

/-- The fields of `Sim`. -/
inductive Fld where
  | config | ephemeral | count | sockets | ports | nodup | apart | heldPorts | errs | sentBound
  | rows | far | boot | bootstrapMode | waits
  deriving DecidableEq

/-- The record parts field `f` reads. -/
def Fld.reads : Fld → List Part
  | .config => [.source4, .source6, .size4Max, .size6Max, .addresses]
  | .ephemeral => [.ephemeralKey, .ephemeralBinds]
  | .count | .sockets | .ports | .apart | .rows | .boot => [.rows]
  | .nodup | .heldPorts | .sentBound | .far => []
  | .errs => [.sendError]
  | .bootstrapMode => [.bootstrap]
  | .waits => [.rows, .deferredAt]

/-- The parts beside the record field `f` reads. -/
def Fld.obs : Fld → List Obs
  | .config | .bootstrapMode => []
  | .sockets => [.sockets]
  | .ephemeral => [.ephemeralBinds]
  | .count | .apart | .waits => [.count]
  | .ports => [.ports, .count]
  | .nodup => [.ports]
  | .heldPorts => [.held, .ports]
  | .errs => [.errors]
  | .sentBound => [.errors, .sent]
  | .rows => [.count, .held, .handles, .sending]
  | .far => [.handles, .count]
  | .boot => [.hostBootstrap, .count]

section
variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- Field `f` of `Sim`, word for word. -/
def Fld.holds (c : Cfg) (s : Udp X M P R AD) (q : Udp.Host.Run) (ups : List Up') (n : Usize) :
    Fld → Prop
  | .config => SimConfig mem c s.source4 s.source6 s.size4_max s.size6_max s.addresses
  | .ephemeral => s.ephemeral_key = c.ephemeralKey ∧ s.ephemeral_binds.val = q.ephemeralBinds % 2 ^ 64
  | .count => mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n
  | .sockets => SocketsAre mem s.rows q.sockets
  | .ports => ∀ p, p ∈ q.host.ports ↔ ∃ i s', BoundAt mem s.rows n i s' ∧ p = portOfSock s'
  | .nodup => q.host.ports.Nodup
  | .apart => ∀ i j si sj, i.val < n.val → j.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some si) →
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j = ok (some sj) → si.port ≠ 0#u16 → sj.port ≠ 0#u16 → i ≠ j →
    ¬ (portOfSock si).Overlaps (portOfSock sj)
  | .heldPorts => ∀ h ∈ q.host.held, h.port ∈ q.host.ports
  | .errs => q.errors = match s.send_error with | none => [] | some f => [ipSendRefusalOf f]
  | .sentBound => q.errors.length ≤ q.host.sent
  | .rows => ∃ g : Nat → List Udp.Host.Taken,
    (∀ i s', i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some s') → Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst c q ups i s' (g i.val)) ∧
    (∀ i, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok none → g i.val = [] ∧ handlePort ups i = nullPort) ∧
    ((List.range n.val).flatMap g).Perm q.sending
  | .far => ∀ i : Usize, n.val ≤ i.val → handlePort ups i = nullPort
  | .boot => BootOk mem c s.rows q.host.bootstrap n
  | .bootstrapMode => s.bootstrap.mode = c.boot
  | .waits => NoneWaits mem s.rows s.deferred_at n

variable {mem} {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}

theorem Sim.field (h : Sim mem c s q ups n) : ∀ f : Fld, f.holds mem c s q ups n
  | .config => h.config
  | .ephemeral => h.ephemeral
  | .count => h.count
  | .sockets => h.sockets
  | .ports => h.ports
  | .nodup => h.nodup
  | .apart => h.apart
  | .heldPorts => h.heldPorts
  | .errs => h.errs
  | .sentBound => h.sentBound
  | .rows => h.rows
  | .far => h.far
  | .boot => h.boot
  | .bootstrapMode => h.bootstrapMode
  | .waits => h.waits

theorem Sim.ofFields (h : ∀ f : Fld, f.holds mem c s q ups n) : Sim mem c s q ups n where
  config := h .config
  ephemeral := h .ephemeral
  count := h .count
  sockets := h .sockets
  ports := h .ports
  nodup := h .nodup
  apart := h .apart
  heldPorts := h .heldPorts
  errs := h .errs
  sentBound := h .sentBound
  rows := h .rows
  far := h .far
  boot := h .boot
  bootstrapMode := h .bootstrapMode
  waits := h .waits

/-- `Sim` is all of its fields. -/
theorem sim_iff : Sim mem c s q ups n ↔ ∀ f : Fld, f.holds mem c s q ups n :=
  ⟨Sim.field, Sim.ofFields⟩

end

end UdpLayerSim
