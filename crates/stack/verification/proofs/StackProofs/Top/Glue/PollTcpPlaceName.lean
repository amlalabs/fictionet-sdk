import FictionetLayerTcp.Groups.assemble_Runs
import FictionetInterfaceStreams.Groups.tcp_TcpName

/-! # The name that a CLOSE or an ABORT at a place is on record with -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace StackGlue.Poll

variable {B G : Type} {at_ : Usize} {row : conn.Conn B G}

/-- The state CLOSED. -/
def tcpStateClosed : conn.State → Bool
  | .Closed => true
  | _ => false

/-- At a place that holds a row that is neither closed nor orphaned it is the row's own name. Else the native code refuses
without a name: the call stands as one of a name no row at the place has, generation 0, or 1 where the row's is 0. -/
def tcpPlaceName (at_ : Usize) : Option (conn.Conn B G) → TcpName
  | none => ⟨at_, 0#u64⟩
  | some row =>
    if tcpStateClosed row.incarnation.state || row.orphaned
    then ⟨at_, if row.generation = 0#u64 then 1#u64 else 0#u64⟩
    else ⟨at_, row.generation⟩

/-- The name is one of the place. -/
theorem tcpPlaceName_at (at_ : Usize) (place : Option (conn.Conn B G)) :
    tcpPlaceName at_ place = ⟨at_, (tcpPlaceName at_ place).generation⟩ := by
  cases place with
  | none => rfl
  | some row => simp only [tcpPlaceName]; split <;> rfl

theorem tcpPlaceName_open (open_ : row.incarnation.state ≠ .Closed) (owned : row.orphaned = false) :
    tcpPlaceName at_ (some row) = ⟨at_, row.generation⟩ := by
  cases state : row.incarnation.state <;> simp_all [tcpPlaceName, tcpStateClosed]

end StackGlue.Poll
