import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Cookie.Tag

/-! # `RowsInv` frame for a row that holds no TIME-WAIT floor

`seat_syn_iss` reads `reopen.prev_max` only when `reopen.from_tw` is set, and
the handoff clauses of `RowsInv` read the reopen record only under
`reopen.from_tw = true`. A step that leaves an active row with `from_tw`
false before and after may therefore write `prev_max` (as `Conn::listen_again`
does when it clears the record).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopInv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- The active row frame when the call log and record histories stay fixed
and each active row either keeps its reopen record or has no TIME-WAIT floor
before and after. -/
theorem RowsInv.keep_same_history_unreopened {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (h : RowsInv mem laws config key cookieKey deviceMtu s cs l) (body : RowsBody mem laws config key cookieKey deviceMtu s' cs l)
    (activeBack : ∀ i row inc, ActiveRowInc deviceMtu mem laws s' cs l i row inc →
      ∃ old, ActiveRowInc deviceMtu mem laws s cs l i old inc ∧
        slotRecordId i row = slotRecordId i old ∧
        (row.reopen = old.reopen ∨
          (row.reopen.from_tw = false ∧ old.reopen.from_tw = false)))
    (gen : s'.generation = s.generation := by first | rfl | assumption) :
    RowsInv mem laws config key cookieKey deviceMtu s' cs l :=
  h.keep (fun _ _ named => named) body (gen := gen)
    (recipient := by
      intro i row inc active reopened
      obtain ⟨old, oldActive, recordId, reopen⟩ := activeBack i row inc active
      rw [recordId]
      rcases reopen with same | ⟨fresh, _⟩
      · exact h.handoff_recipient i old inc oldActive (by rw [← same]; exact reopened)
      · rw [fresh] at reopened
        cases reopened)
    (floor := by
      intro i twNm x t at_ row inc y active close closed next paired recipient unsent
      obtain ⟨old, oldActive, recordId, reopen⟩ := activeBack at_ row inc active
      rw [recordId] at paired recipient
      have oldFloor := h.handoff_isn_floor i twNm x t at_ old inc y oldActive close closed next
        paired recipient unsent
      rcases reopen with same | ⟨_, oldFresh⟩
      · rw [same]
        exact oldFloor
      · obtain ⟨_, _, _, reopened, _⟩ := oldFloor
        rw [oldFresh] at reopened
        cases reopened)

end TcpLayerTopInv
