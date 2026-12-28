import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapTable
import FictionetLayerUdp.Groups.Udp_boots
import UdpLayer.Lemmas.Rfc.OtherAddr
import UdpLayer.Lemmas.Memory
import FictionetLayerUdp.Groups.Udp_prepare_unspecified
import FictionetLayerUdp.Groups.Udp_sendable_unspecified

/-! # Whether a datagram queued from 0.0.0.0 may go

The answer is read from the table when the datagram is at the front of its row: its
check, its remote, its size, and whether a row holds the permission on its port then. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpQueue UdpEffect Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsBh (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The row that holds the permission on `port`. -/
def UdpHolds (mem : memory.Memory UM U P Rows Addr) (u : UdpState) (port : U16) (i : Usize) : Prop :=
  ∃ row, (uRowsBh mem).row u.rows i = ok (some row) ∧ row.port = port ∧ row.bootstrap = .Acquiring

/-- How far a queued datagram's permission has come. -/
inductive BootstrapUdpPhase where
  /-- Queued under the permission its port's row still has. -/
  | permitted
  /-- That permission has ended. The native check is the old one. -/
  | ended
  /-- A later permission was given on the port: the native check says so. -/
  | revoked

def BootstrapUdpTracked.InPhase (mem : memory.Memory UM U P Rows Addr) (u : UdpState) (t : BootstrapUdpTracked) :
    BootstrapUdpPhase → Prop
  | .permitted => t.check = .Unspecified ∧ ∃ i, UdpHolds mem u t.occ.srcPort i
  | .ended => t.check = .Unspecified ∧ ∀ i, ¬ UdpHolds mem u t.occ.srcPort i
  | .revoked => t.check = .Revoked

/-- Native code would send it: the permission stands and it goes to 255.255.255.255. -/
def BootstrapUdpTracked.MayGo (mem : memory.Memory UM U P Rows Addr) (u : UdpState) (t : BootstrapUdpTracked) :
    Prop :=
  t.InPhase mem u .permitted ∧ core.num.U32.from_be_bytes t.occ.remote = core.num.U32.MAX

/-- Where the same rows hold the permission on a record's port, its phase is the same. -/
theorem BootstrapUdpTracked.phase_same {mem : memory.Memory UM U P Rows Addr} {u u' : UdpState}
    {t : BootstrapUdpTracked} (same_ : ∀ i, UdpHolds mem u' t.occ.srcPort i ↔ UdpHolds mem u t.occ.srcPort i)
    (phase : BootstrapUdpPhase) : t.InPhase mem u' phase ↔ t.InPhase mem u phase := by
  cases phase with
  | permitted => exact and_congr_right fun _ => exists_congr same_
  | ended => exact and_congr_right fun _ => forall_congr' fun i => not_congr (same_ i)
  | revoked => exact Iff.rfl

end StackGlue.Poll
