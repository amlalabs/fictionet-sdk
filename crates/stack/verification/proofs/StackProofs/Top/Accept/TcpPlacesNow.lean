import StackProofs.Acceptance.Refused
import StackProofs.Top.Accept.TcpReadable
import TcpLayer.Top.Calls.NameOver

/-! # The places for TCP sockets, along the log

`tcpPlacesNow` counts the places of the start, and up to the last one that memory was put in (`tcpPlacesNow_le`). The
memory of a place stays while none is put in it (`placeMemory_quiet`), and else is what was put there last
(`placeMemory_given`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (TcpSettleEv)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {s : Settings} {r more : Records} {row : U32} {memory : RowPlaces}

theorem tcpPlacesNow_le {most : Nat} : tcpPlacesNow s r ≤ most ↔
    s.tcpPlaces ≤ most ∧ ∀ e ∈ r.tcpLog, ∀ slot memory, TcpSettleEv.fitted slot e = some memory → slot < most := by
  unfold tcpPlacesNow
  generalize s.tcpPlaces = start
  induction r.tcpLog generalizing start with
  | nil => simp
  | cons e rest ih =>
    rcases e with _ | _ | ⟨_, _ | _⟩ | ⟨_, _, _, _ | _⟩ | _ | _ <;>
      simp [ih, TcpSettleEv.fitted, and_assoc]

/-- A place that memory was put in is one of them. -/
theorem fitted_inside {e : TcpSettleEv} (member : e ∈ r.tcpLog) {slot : Nat} (fitted : e.fitted slot = some memory) :
    slot < tcpPlacesNow s r := (tcpPlacesNow_le.mp le_rfl).2 e member slot memory fitted

theorem tcpPlacesNow_mono : tcpPlacesNow s r ≤ tcpPlacesNow s (r.and more) :=
  have ⟨start, fits⟩ := tcpPlacesNow_le.mp le_rfl
  tcpPlacesNow_le.mpr ⟨start, fun e member => fits e (List.mem_append_left _ member)⟩

theorem placeMemory_quiet (quiet : ∀ e ∈ more.tcpLog, e.fitted row.val = none) :
    placeMemory s (r.and more) row = placeMemory s r row :=
  TcpLayerTopJoin.placesAfter_append_quiet (nm := row.val * 2 ^ 64) (by simpa [nameRow] using quiet)

theorem placeMemory_given {M Bf Rn Rw Ow : Type} {mem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow}
    {laws : TcpLayerTopInv.TcpStorageLaws mem} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {mtu : U32}
    {host : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow} {events}
    (rel : TcpTop.TcpRel mem laws s.tcp key cookieKey mtu host (r.and more).tcpLog events)
    (gives : ∃ e ∈ more.tcpLog, e.fitted row.val = some memory)
    (same : ∀ e ∈ more.tcpLog, ∀ other, e.fitted row.val = some other → other = memory) :
    placeMemory s (r.and more) row = memory := by
  have named : tcpNameId ⟨UScalar.cast .Usize row, 0#u64⟩ = row.val * 2 ^ 64 := by simp [tcpNameId]
  refine TcpLayerTopJoin.placesAfter_given (nm := row.val * 2 ^ 64)
    (fun there => (TcpTop.named_number rel (named.symm ▸ there)).1 rfl) ?_ ?_ <;> simpa [nameRow]

end StackAccept
