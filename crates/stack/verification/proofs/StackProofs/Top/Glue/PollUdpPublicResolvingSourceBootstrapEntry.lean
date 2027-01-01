import StackProofs.Top.Glue.PollPublicUdpSplitSendState
import UdpLayer.Lemmas.QueueRevoke
import UdpLayer.Top.DatagramWaits
import UdpLayer.Top.LengthAllowed
import UdpLayer.Top.SendQueue
import UdpLayer.Top.SocketSizes
import UdpLayer.Effect.FindAcquiring
import StackProofs.Top.Glue.UdpOptionsFit

/-! # A datagram queued from 0.0.0.0 under the bootstrap permission

A public send that names 0.0.0.0 on a socket holding the permission queues an entry
with the native source check `.Unspecified`. A later permission on its port rewrites
that check to `.Revoked`. The entry is never checked against the host's addresses.

`BootstrapUdpTable` says which native entries these are, all of them, at their rows
and indexes. It says nothing of the other entries and does not count the sockets in
use. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpQueue Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- 0.0.0.0. -/
def bootstrapUdpZero : addresses.Address := .V4 (Array.repeat 4#usize 0#u8)

/-- The datagram one accepted send from 0.0.0.0 queued. The remote is any nonzero
IPv4 address: only the limited broadcast one can go out. -/
structure BootstrapUdpOccurrence where
  slot : Usize
  remote : Std.Array U8 4#usize
  srcPort : U16
  dstPort : U16
  hop : Option U8
  df : fictionet_interface_datagrams.DfMode
  /-- `options` octets of IP options, and its data behind them. -/
  payload : List U8
  options : fictionet_interface_datagrams.Leading
  remoteNz : core.num.U32.from_be_bytes remote ≠ 0#u32
  srcPortNz : srcPort ≠ 0#u16
  dstPortNz : dstPort ≠ 0#u16
  fit : UdpOptionsFit (.V4 remote) options payload.length

/-- The native entry `m` over the octets `pay` is this datagram, with the check
`check`. -/
structure BootstrapUdpEntry (occ : BootstrapUdpOccurrence) (check : SourceCheck) (pay : List U8) (m : Meta) :
    Prop where
  checkOf : check = .Unspecified ∨ check = .Revoked
  localEq : m.local = bootstrapUdpZero
  remoteEq : m.remote = .V4 occ.remote
  portEq : m.port = occ.dstPort
  octetsEq : octetsOf pay m = occ.payload
  entryEq : m.entry = .Outbound occ.srcPort check 0#u8 occ.hop occ.df occ.options
  /-- It is no longer than the Length fields can say. -/
  allowed : UdpLayerRfc.LengthAllowed m.remote m.len

/-- A native entry queued under a permission, whether or not that has ended. -/
def IsBootstrapMeta (m : Meta) : Prop :=
  ∃ port check tos hop df opts, m.entry = .Outbound port check tos hop df opts ∧
    (check = .Unspecified ∨ check = .Revoked)

/-- An entry is read by the datagram it stands for. -/
theorem BootstrapUdpEntry.same {occ : BootstrapUdpOccurrence} {check : SourceCheck} {pay pay' : List U8} {m m' : Meta}
    (entry : BootstrapUdpEntry occ check pay m) (same_ : UdpLayerTop.waitingOf pay' m' = UdpLayerTop.waitingOf pay m) :
    BootstrapUdpEntry occ check pay' m' := by
  obtain ⟨local_, remote, port, len, sent, _, octets⟩ := UdpLayerTop.Waiting.mk.inj same_
  exact ⟨entry.checkOf, local_.trans entry.localEq, remote.trans entry.remoteEq, port.trans entry.portEq,
    octets.trans entry.octetsEq, sent.trans entry.entryEq, by rw [remote, len]; exact entry.allowed⟩

/-- It says nothing of the lookup its entry waits for. -/
theorem BootstrapUdpEntry.waiting {occ : BootstrapUdpOccurrence} {check : SourceCheck} {pay : List U8} {m : Meta}
    (entry : BootstrapUdpEntry occ check pay m) (wait : WaitV6) : BootstrapUdpEntry occ check pay (waitingFor wait m) :=
  ⟨entry.checkOf, entry.localEq, entry.remoteEq, entry.portEq, entry.octetsEq, entry.entryEq, entry.allowed⟩

theorem isBootstrapMeta_same {pay pay' : List U8} {m m' : Meta}
    (same_ : UdpLayerTop.waitingOf pay' m' = UdpLayerTop.waitingOf pay m) : IsBootstrapMeta m' ↔ IsBootstrapMeta m := by
  unfold IsBootstrapMeta
  rw [(UdpLayerTop.Waiting.mk.inj same_).2.2.2.2.1]

/-- A queued datagram, its index in its row's native FIFO, and its native check. -/
structure BootstrapUdpTracked where
  occ : BootstrapUdpOccurrence
  pos : Nat
  check : SourceCheck

/-- The entry after a new permission is given on `port`. -/
def BootstrapUdpTracked.permittedOn (port : U16) (t : BootstrapUdpTracked) : BootstrapUdpTracked :=
  match t.check with
  | .Unspecified => if t.occ.srcPort = port then { t with check := .Revoked } else t
  | _ => t

section Table

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsBe (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The entries `es` of a queue, read with their octets. -/
abbrev UdpTxView (mem : memory.Memory UM U P Rows Addr) (q : Queue U P) (es : List Meta) (met : Slice Meta)
    (pay : Slice U8) : Prop :=
  View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst q es met pay

/-- `entries` are exactly the datagrams queued from 0.0.0.0 under a permission in
the native table `u`, which has `n` rows. -/
structure BootstrapUdpTable (mem : memory.Memory UM U P Rows Addr) (n : Usize) (u : UdpState)
    (entries : List BootstrapUdpTracked) : Prop where
  count : (uRowsBe mem).count u.rows = ok n
  views : ∀ i row, (uRowsBe mem).row u.rows i = ok (some row) → ∃ es met pay, UdpTxView mem row.tx es met pay
  /-- A row's own checks are the ones `bind` and the source check write. -/
  checks : ∀ i row, (uRowsBe mem).row u.rows i = ok (some row) →
    (row.checked4 = .Unchecked ∨ row.checked4 = .Held) ∧ (row.checked6 = .Unchecked ∨ row.checked6 = .Held)
  /-- Every queued datagram goes between addresses of one family. -/
  families : ∀ i row es met pay, (uRowsBe mem).row u.rows i = ok (some row) →
    UdpTxView mem row.tx es met pay → ∀ m ∈ es, same_family m.local m.remote = ok true
  /-- A holder is bound to a port, to every address and to no remote. -/
  holder : ∀ i row, (uRowsBe mem).row u.rows i = ok (some row) → row.bootstrap = .Acquiring →
    row.port ≠ 0#u16 ∧ row.address = none ∧ row.remote = none
  /-- No other row has a holder's port. -/
  alone : ∀ i j row other, (uRowsBe mem).row u.rows i = ok (some row) → row.bootstrap = .Acquiring →
    (uRowsBe mem).row u.rows j = ok (some other) → j ≠ i → other.port ≠ row.port
  /-- There is a holder, or an entry, only in a memory that allows the permission. -/
  mode : (entries ≠ [] ∨ ∃ i row, (uRowsBe mem).row u.rows i = ok (some row) ∧ row.bootstrap = .Acquiring) →
    BootstrapMode.acquiring mem u.bootstrap = ok true
  present : ∀ t ∈ entries, ∃ row, (uRowsBe mem).row u.rows t.occ.slot = ok (some row)
  tracked : ∀ t ∈ entries, ∀ row es met pay, (uRowsBe mem).row u.rows t.occ.slot = ok (some row) →
    UdpTxView mem row.tx es met pay → ∃ m, es[t.pos]? = some m ∧ BootstrapUdpEntry t.occ t.check pay.val m
  complete : ∀ i row es met pay k m, (uRowsBe mem).row u.rows i = ok (some row) →
    UdpTxView mem row.tx es met pay → es[k]? = some m → IsBootstrapMeta m →
    ∃ t ∈ entries, t.occ.slot = i ∧ t.pos = k
  /-- On one row `entries` is in FIFO order. -/
  ordered : entries.Pairwise fun a b => a.occ.slot = b.occ.slot → a.pos < b.pos

/-- Rows that keep their settings and whose entries change only as `f` says, octets
included. -/
structure UdpRowsRechecked (mem : memory.Memory UM U P Rows Addr) (f : Meta → Meta) (before after : Rows) :
    Prop where
  count : (uRowsBe mem).count after = (uRowsBe mem).count before
  none_ : ∀ i, (uRowsBe mem).row before i = ok none → (uRowsBe mem).row after i = ok none
  row : ∀ i old, (uRowsBe mem).row before i = ok (some old) → ∃ new,
    (uRowsBe mem).row after i = ok (some new) ∧ new = { old with bootstrap := new.bootstrap, tx := new.tx } ∧
    ∀ es met pay, UdpTxView mem old.tx es met pay → ∃ met', UdpTxView mem new.tx (es.map f) met' pay
  size : ∀ i old new, (uRowsBe mem).row before i = ok (some old) → (uRowsBe mem).row after i = ok (some new) →
    SameSizes mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst old.tx new.tx

end Table

end StackGlue.Poll
