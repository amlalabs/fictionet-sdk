import StackProofs.Acceptance.Refused
import StackProofs.Lemmas.OwnedSocketSetNew
import StackProofs.Top.Glue.PollTcpRowGiven

/-! # Why `add_tcp` answers no where a row takes its memory at an open -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.StorageSliceVec (memoryPlaces)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {m : PublicModel p} {ss added : p.Sockets}

/-- No row is free. -/
def NoneFree (table : p.TcpTable) : Prop := ∀ at_, sockets.tcp.TcpSockets.free p.tcp table at_ ≠ ok true

/-- The storage refused a place or its memory, no handle can name one place more, or a buffer is too long. -/
inductive TcpAddDenied (before after : p.TcpTable) (buffers : sockets.layout.TcpBuffers) : Prop
  | place (none_ : NoneFree before) (no : TcpStorageDenies before after .place)
  | unnamed (none_ : NoneFree before) {rows : Usize}
      (counted : sockets.tcp.TcpSockets.rows p.tcp before = ok rows) (many : U32.max < rows.val)
  | memory {places : sockets.layout.TcpPlaces} (asked : sockets.layout.TcpPlaces.at_open buffers = ok places)
      (no : TcpStorageDenies before after (.buffers places))
  | misfit (long : TcpMisfit buffers)

private theorem unfit_denied {before after : p.TcpTable} {buffers : sockets.layout.TcpBuffers}
    {places : sockets.layout.TcpPlaces} {rows : p.C}
    (asked : sockets.layout.TcpPlaces.at_open buffers = ok places)
    (unfit : p.tcp.row_memory rows places = ok (none, after.host.rows) ∨
      ¬ TcpLayerTopJoin.LengthsFit (some (memoryPlaces places)))
    (denied : p.tcp.row_memory rows places = ok (none, after.host.rows) →
      TcpStorageDenies before after (.buffers places)) : TcpAddDenied before after buffers := by
  refine unfit.elim (fun refused => .memory asked (denied refused)) fun long => .misfit ?_
  obtain ⟨_, _, again, -⟩ := StackEffect.tcpPlaces_at_open buffers
  cases Library.ok_inj (asked.symm.trans again)
  by_contra short
  rw [TcpMisfit, not_or, Nat.not_lt, Nat.not_lt] at short
  exact long (TcpLayerTopJoin.lengthsFit_some.mpr short)

/-- `add_tcp` answers no for one of these reasons. -/
theorem add_tcp_denied (live : TcpTableLive p m ss.tcp) (numbered : TcpRowsNumbered p.tcp ss.tcp)
    (gives : p.tcp.AT_OPEN = ok true) {buffers : sockets.layout.TcpBuffers} {e : sockets.Full}
    (add : sockets.SocketSet.add_tcp p.tcp p.udp ss buffers = ok (.Err e, added)) : TcpAddDenied ss.tcp added.tcp buffers := by
  have laws := p.storage.tcpLayer
  have memory := p.storage.tcpMemory
  have sized := numbered.seated.sized
  obtain ⟨larger, looked⟩ := StackEffect.add_tcp_refused laws memory p.storage.tcpEntries sized add
  obtain ⟨rows, _, counted, read, length, -⟩ := id sized
  have counted := (StackEffect.tcpSockets_rows_eq ss.tcp).trans counted
  generalize is : none = found at looked
  generalize added.tcp = last at looked ⊢
  cases looked with
  | kept keeps => cases Library.ok_inj (keeps.symm.trans gives)
  | full _ _ looked grew =>
    obtain ⟨_, again, used⟩ := StackEffect.tcpSockets_first_free_spec counted read
    cases Library.ok_inj (looked.symm.trans again)
    have none_ : NoneFree ss.tcp := fun at_ free => by
      obtain ⟨_, again, whether⟩ := StackEffect.tcpSockets_free_iff (at_ := at_) read
      obtain ⟨_, held, -⟩ := whether.mp (Library.ok_inj (again.symm.trans free))
      rw [slice_getElem?_eq_val] at held
      have inside := (List.getElem?_eq_some_iff.mp held).1
      cases Library.ok_inj (free.symm.trans (used at_ (length ▸ inside)))
    rcases StackEffect.tcpSockets_grow_ran grew with refused | ⟨-, -, _, again, narrow⟩
    · exact .place none_ (.place gives refused)
    · cases Library.ok_inj (counted.symm.trans again)
      obtain ⟨_, named, fits⟩ := StackEffect.row_u32_answers rows
      cases Library.ok_inj (narrow.symm.trans named)
      exact .unnamed none_ counted (Nat.lt_of_not_le (mt fits.mpr nofun))
  | free _ _ looked asked fitted =>
    subst is
    exact unfit_denied asked (fitted.unfit live numbered (StackEffect.free_of_first_free sized looked))
      (.buffers gives (.inl rfl))
  | made _ many _ grew asked fitted =>
    subst is
    have grown := StackEffect.tcpSockets_grown laws.rows memory gives grew
    have ran := (StackEffect.tcpSockets_grow_ran grew).resolve_right fun no => nomatch no.1
    exact unfit_denied asked (fitted.unfit (live.grown grown)
      (numbered.grown laws p.storage.tcpEntries grown) (StackEffect.free_of_grown sized grown many))
      (.buffers gives (.inr ⟨_, ran⟩))

end StackAccept
