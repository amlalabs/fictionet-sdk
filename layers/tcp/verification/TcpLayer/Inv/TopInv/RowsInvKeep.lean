import TcpLayer.Inv.TopInv.RowsInv

/-! # `RowsInv` frame for a step that gives no name

Only an OPEN gives a name and moves `Tcp.generation`. Any other step keeps
the host's generation and adds no name to the host's log, so the names-below-
the-generation clause carries over: the step states the rows' clauses
(`RowsBody`) and which old name each name of its log is.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

variable {M Bf Rn Rw Ow : Type}

theorem RowsInv.keep {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    (h : RowsInv mem laws config key s cs l)
    (named : ∀ i g, tcpNameId { row := i, generation := g } ∈ names (toHostLog l') →
      tcpNameId { row := i, generation := g } ∈ names (toHostLog l))
    (body : RowsBody mem laws config key s' cs' l')
    (gen : s'.generation = s.generation := by first | rfl | assumption)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l') := by
      first | exact h.handOffs_complete | assumption)
    (recipient : ∀ i row inc, ActiveRowInc mem laws s' cs' l' i row inc →
      row.reopen.from_tw = true → hostHandedOff (toHostLog l') cs' (slotRecordId i row) inc = true := by
        first | exact h.handoff_recipient | assumption)
    (floor : HandoffIsnFloor mem laws s' cs' l' := by first | exact h.handoff_isn_floor | assumption) :
    RowsInv mem laws config key s' cs' l' :=
  { body with
    gen_mono := fun i g hg => by rw [gen]; exact h.gen_mono i g (named i g hg)
    handOffs_complete := complete
    handoff_recipient := recipient
    handoff_isn_floor := floor }

/-- With unchanged histories, an active row retains its handoff facts when
the old row matched the same incarnation, record name and reopen state. -/
theorem RowsInv.keep_same_history {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (h : RowsInv mem laws config key s cs l) (body : RowsBody mem laws config key s' cs l)
    (activeBack : ∀ i row inc, ActiveRowInc mem laws s' cs l i row inc →
      ∃ old, ActiveRowInc mem laws s cs l i old inc ∧
        slotRecordId i row = slotRecordId i old ∧ row.reopen = old.reopen)
    (gen : s'.generation = s.generation := by first | rfl | assumption) :
    RowsInv mem laws config key s' cs l :=
  h.keep (fun _ _ named => named) body (gen := gen) (complete := h.handOffs_complete)
    (recipient := by
      intro i row inc active reopened
      obtain ⟨old, oldActive, recordId, reopen⟩ := activeBack i row inc active
      rw [recordId]
      exact h.handoff_recipient i old inc oldActive (by rw [← reopen]; exact reopened))
    (floor := by
      intro i twNm x t at_ row inc y active close closed next paired recipient unsent
      obtain ⟨old, oldActive, recordId, reopen⟩ := activeBack at_ row inc active
      rw [recordId] at paired recipient
      rw [reopen]
      exact h.handoff_isn_floor i twNm x t at_ old inc y oldActive close closed next
        paired recipient unsent)

end TcpLayerTopInv
