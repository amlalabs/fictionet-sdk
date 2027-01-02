import TcpLayer.Lemmas.Queue.Marks
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple

/-! # `TcpTopInvPlus` reads no mark of an owed reply -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv
open TcpEffect (SameButMarks)

set_option autoImplicit false

namespace TcpLayerTopInv

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {owed : Ow}

theorem ClockInv.with_marks {l : List (CallsEv Msg)} (inv : ClockInv mem laws config key cookieKey deviceMtu s l)
    (same : SameButMarks ((owedLaw laws).view owed) ((owedLaw laws).view s.owed)) :
    ClockInv mem laws config key cookieKey deviceMtu { s with owed } l :=
  { inv with
    owed_cap_pos := same.length.symm ▸ inv.owed_cap_pos
    owed_cap_ok := same.length.symm ▸ inv.owed_cap_ok
    owed_room := same.length.symm ▸ inv.owed_room
    owed_len_le := same.length.symm ▸ inv.owed_len_le
    owed_start_lt := same.length.symm ▸ inv.owed_start_lt }

theorem HostQueueInv.with_marks {l : List (CallsEv Msg)} (inv : HostQueueInv mem laws s l)
    (same : SameButMarks ((owedLaw laws).view owed) ((owedLaw laws).view s.owed)) :
    HostQueueInv mem laws { s with owed } l :=
  { inv with
    owed_match := by
      obtain ⟨st, read, many, held, rest⟩ := inv.owed_match
      refine ⟨st, read, many, fun k inside => ?_, rest⟩
      obtain ⟨item, entry, at_, logged, is⟩ := held k inside
      obtain ⟨_, at_⟩ := SameButMarks.ring same.symm at_
      exact ⟨_, entry, at_, logged, is.marked _⟩ }

end TcpLayerTopInv

namespace TcpLayerTopRowsInvPlus

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {owed : Ow}

theorem TcpTopInvPlus.with_marks {l : List (CallsEv Msg)} {h : List LayerEv}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (same : SameButMarks ((owedLaw laws).view owed) ((owedLaw laws).view s.owed)) :
    TcpTopInvPlus mem laws config key cookieKey deviceMtu { s with owed } l h := by
  obtain ⟨cs, reads, rows, notBefore, due⟩ := H.witness
  exact { H with
    clock_inv := H.clock_inv.with_marks same
    host_queue := H.host_queue.with_marks same
    witness := ⟨cs, reads, ⟨{ rows.1 with }, rows.2⟩, { notBefore with }, { due with }⟩ }

end TcpLayerTopRowsInvPlus
