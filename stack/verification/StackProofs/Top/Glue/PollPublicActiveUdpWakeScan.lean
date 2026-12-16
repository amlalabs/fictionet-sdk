import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_wake
import UdpLayer.Lemmas.Sim.Deferred
import UdpLayer.Lemmas.Rfc.SendQueue
import StorageLaws
import Library

/-! # What the UDP layer's wake answers, over the physical rows

`UdpWakeAnswer` has one case for each way `Udp.wake` returns. With no deferral
recorded, `next_sender` looks from the turn on and wraps; with one recorded,
`wake_deferred` looks at every row. Nothing is asked of the state but that its
rows keep the storage laws and answer their count. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}

/-- Physical row `i` holds `sock`, which has a datagram queued to send. -/
structure UdpTxRow (mem : memory.Memory UM U P Rows Addr) (rows : Rows) (i : Usize)
    (sock : Socket U P) : Prop where
  row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok (some sock)
  queued : sock.tx.len ≠ 0#usize

/-- Where the scan for a sender starts. -/
def udpScanStart (turn count : Usize) : Usize := if turn < count then turn else 0#usize

/-- `j` is the first row with a queued datagram from the turn on, wrapping at the count. -/
def UdpFirstFromTurn (mem : memory.Memory UM U P Rows Addr) (rows : Rows) (turn count j : Usize) : Prop :=
  ∃ k, k < count.val ∧ j.val = ((udpScanStart turn count).val + k) % count.val ∧
    (∃ sock, UdpTxRow mem rows j sock) ∧
    ∀ k' < k, ∀ i : Usize, i.val = ((udpScanStart turn count).val + k') % count.val →
      ∀ sock, ¬ UdpTxRow mem rows i sock

/-- Every way the UDP layer answers its wake, with the call that answers. -/
inductive UdpWakeAnswer (mem : memory.Memory UM U P Rows Addr) (u : Udp UM U P Rows Addr) :
    U64 → Prop where
  | turnFound {count j : Usize} (undeferred : u.deferred_at = core.num.U64.MAX)
      (countRead : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok count)
      (call : Udp.next_sender mem u = ok (some j))
      (first : UdpFirstFromTurn mem u.rows u.turn count j) : UdpWakeAnswer mem u 0#u64
  | turnEmpty (undeferred : u.deferred_at = core.num.U64.MAX)
      (call : Udp.next_sender mem u = ok none)
      (empty : ∀ i sock, ¬ UdpTxRow mem u.rows i sock) : UdpWakeAnswer mem u core.num.U64.MAX
  | ready {i : Usize} {sock : Socket U P} (recorded : u.deferred_at ≠ core.num.U64.MAX)
      (call : Udp.wake_deferred mem u = ok 0#u64)
      (row : UdpTxRow mem u.rows i sock) (free : sock.deferred = false) : UdpWakeAnswer mem u 0#u64
  | held {wake : U64} (recorded : u.deferred_at ≠ core.num.U64.MAX)
      (call : Udp.wake_deferred mem u = ok wake) (value : wake.val = U64.max - 1)
      (some_ : ∃ i sock, UdpTxRow mem u.rows i sock)
      (all : ∀ i sock, UdpTxRow mem u.rows i sock → sock.deferred = true) : UdpWakeAnswer mem u wake
  | quiet (recorded : u.deferred_at ≠ core.num.U64.MAX)
      (call : Udp.wake_deferred mem u = ok core.num.U64.MAX)
      (empty : ∀ i sock, ¬ UdpTxRow mem u.rows i sock) : UdpWakeAnswer mem u core.num.U64.MAX

/-- The native wake returns, and its answer is one of the cases. -/
theorem udp_wake_answer (mem : memory.Memory UM U P Rows Addr)
    (rowsLaw : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {u : Udp UM U P Rows Addr} {count : Usize}
    (countRead : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok count) :
    ∃ wake, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem u = ok wake ∧
      UdpWakeAnswer mem u wake := by
  sorry

/-- Zero exactly when a queued datagram may be tried now. -/
theorem UdpWakeAnswer.zero_iff {mem : memory.Memory UM U P Rows Addr} {u : Udp UM U P Rows Addr}
    {wake : U64} (answer : UdpWakeAnswer mem u wake) :
    wake = 0#u64 ↔ ∃ i sock, UdpTxRow mem u.rows i sock ∧
      (u.deferred_at = core.num.U64.MAX ∨ sock.deferred = false) := by
  sorry

/-- One before the maximum exactly when there are queued rows and all are deferred. -/
theorem UdpWakeAnswer.held_iff {mem : memory.Memory UM U P Rows Addr} {u : Udp UM U P Rows Addr}
    {wake : U64} (answer : UdpWakeAnswer mem u wake) :
    wake.val = U64.max - 1 ↔ u.deferred_at ≠ core.num.U64.MAX ∧ (∃ i sock, UdpTxRow mem u.rows i sock) ∧
      ∀ i sock, UdpTxRow mem u.rows i sock → sock.deferred = true := by
  sorry

/-- The maximum exactly when every send queue is empty, whatever is recorded as deferred. -/
theorem UdpWakeAnswer.max_iff {mem : memory.Memory UM U P Rows Addr} {u : Udp UM U P Rows Addr}
    {wake : U64} (answer : UdpWakeAnswer mem u wake) :
    wake = core.num.U64.MAX ↔ ∀ i sock, ¬ UdpTxRow mem u.rows i sock := by
  sorry

end StackGlue.Poll
