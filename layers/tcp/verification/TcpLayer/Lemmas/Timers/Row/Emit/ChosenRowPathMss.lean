import TcpLayer.Lemmas.Timers.Row.Emit.ChosenRow
import TcpLayer.Lemmas.Timers.Burst.Host.PreparedRowReadyPathMss
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.SetPath

/-! # A chosen row stays chosen when only its path MSS is written

`limit_segment_kept` writes the chosen row's path MSS alone and leaves the host's choice, its
built plan and its clock. None of the facts `ChosenRow` holds reads the path MSS: readiness
through `PreparedRowReady.path_mss`, the rest by their definitions (`tx_tos`, the plan's FIN
and text facts, the planner facts, the R1/R2 check and the TIME-WAIT timer read other
fields). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerSentFrame (setPath)
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopTimersRowEmit

variable {M Bf Rn Rw Ow : Type}

/-- `tx_tos` does not read the path MSS. -/
theorem tx_tos_path_mss {B E : Type} (iR : core.convert.AsRef B (Slice U8))
    (iM : core.convert.AsMut B (Slice U8)) (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run)) (c : conn.Conn B E) (p seq text : U64)
    (flags : U8) :
    conn.Conn.tx_tos iR iM eR eM (setPath p c) seq text flags =
      conn.Conn.tx_tos iR iM eR eM c seq text flags := rfl

/-- The chosen row with its path MSS written is the chosen row of the host that holds it. -/
theorem ChosenRow.path_mss {mem : memory.Memory M Bf Rn Rw Ow} {s' sm : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {row : conn.Conn Bf Rn} (C : ChosenRow mem s' at_ hd row) (p : U64)
    (selected : sm.prepared = .Row at_) (slot : SlotSome mem sm at_ (setPath p row))
    (built : sm.built = s'.built) (clock : sm.clock = s'.clock) :
    ChosenRow mem sm at_ hd (setPath p row) where
  selected := selected
  slot := slot
  ready := by rw [built]; exact C.ready.path_mss p
  finOk := by rw [built]; exact C.finOk
  span := by rw [built]; exact C.span
  rowNow := by rw [clock]; exact C.rowNow
  send := by
    rw [built, tx_tos_path_mss]
    exact C.send
  plan := by
    obtain ⟨flags, held, gate, tos⟩ := C.plan
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [built]; exact { flags with }
    · rw [built]; exact held
    · rw [built, clock]; exact gate
    · rw [built, tx_tos_path_mss]; exact tos
  twLive := by
    intro c present
    have ⟨_, _, _, read⟩ := present
    have ⟨_, _, _, readRow⟩ := slot
    have same : c = setPath p row := Option.some.inj (ok_inj (read.symm.trans readRow))
    subst c
    rw [clock]
    exact C.twLive row C.slot

end TcpLayerTopTimersRowEmit
