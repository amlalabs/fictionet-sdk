import StackProofs.Acceptance.Refused
import StackProofs.Effect.AddTcp
import StackProofs.Lemmas.TcpPlacesOf

/-! # A socket that takes its memory at an open has buffers that are not too long -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect StackEffect.StorageSliceVec StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {ss after : p.Sockets} {buffers : sockets.layout.TcpBuffers} {h : sockets.TcpHandle}

theorem add_tcp_fits (gives : p.tcp.AT_OPEN = ok true) (sized : TcpTableSized p.tcp ss.tcp)
    (add : sockets.SocketSet.add_tcp p.tcp p.udp ss buffers = ok (.Ok h, after)) : ¬ TcpMisfit buffers := by
  obtain ⟨_, _, looked, -⟩ := add_tcp_taken p.storage.tcpLayer p.storage.tcpMemory p.storage.tcpEntries sized add
  obtain ⟨_, -, given, -⟩ := looked.took p.storage.tcpLayer p.storage.tcpMemory sized
  generalize is : some (UScalar.cast .Usize h.row) = found at given
  cases given with
  | kept keeps => cases Library.ok_inj (keeps.symm.trans gives)
  | full => cases is
  | @fitted _ places _ _ _ _ asked fit =>
    cases fit with
    | refused => cases is
    | @fits memory _ did _ came refit =>
      cases did with
      | false => cases is
      | true =>
        obtain ⟨_, _, brought, -, has, -⟩ := p.storage.tcpMemory.rowMemory _ places
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (brought.symm.trans came)
        have fit := TcpLayerTopJoin.lengthsFit_some.mp (TcpLayerTopJoin.settleWith_fits
          (memoryOf := fun _ => some memory) (sizes := some (memoryPlaces places)) ⟨_, rfl, has _ rfl⟩ refit)
        obtain ⟨_, _, again, -⟩ := tcpPlaces_at_open buffers
        cases Library.ok_inj (asked.symm.trans again)
        rw [TcpMisfit, not_or, Nat.not_lt, Nat.not_lt]
        exact fit

end StackAccept
