import CoreProofs.Lemmas.RowsAgree
import TcpLayer.Effect.Tcp.LayerWake
import TcpLayer.Lemmas.Wake.Reads

/-! # What TCP's deadline reads

`wake_reads`: `Tcp::wake` reads the row table only through its count and its rows,
and it never reads the device MTU. A host with another table that reads the same,
at another device MTU, answers the same deadline, and fails where the first fails. -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp

set_option autoImplicit false

open Machines.Storage (RowsAgree)

namespace TcpLayerTop

variable {M B G C O : Type} {tcp : memory.Memory M B G C O}

local notation "rowOps" => tcp.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- The deadline reads the table only through its count and its rows, and never the device MTU. -/
theorem wake_reads {host : Tcp M B G C O} {other : C}
    (same : RowsAgree rowOps host.rows other) (mtu : U32) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake tcp host =
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake tcp
        { host with rows := other, device_mtu := mtu } := by
  rw [TcpEffect.Tcp.layer_wake_eq, TcpEffect.Tcp.layer_wake_eq]
  exact TcpLayerWake.earliest_reads same ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, Iff.rfl⟩

/-- A table that reads the same gives the same deadline. -/
theorem wake_rows {host : Tcp M B G C O} {other : C} (same : RowsAgree rowOps host.rows other) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake tcp host =
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake tcp { host with rows := other } :=
  wake_reads same host.device_mtu

/-- The deadline is the same at every device MTU. -/
theorem wake_mtu (host : Tcp M B G C O) (mtu : U32) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake tcp { host with device_mtu := mtu } =
      Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake tcp host :=
  (wake_reads (.refl _ _) mtu).symm

#print axioms wake_reads

end TcpLayerTop
