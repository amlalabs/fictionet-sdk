import FictionetLayerTcp.Groups.Tcp_ends_in_use
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq

/-! # The two sockets of an active OPEN are in use

`Tcp::ends_in_use` finds another connection between them, or a SYN,ACK with a cookie that waits in the host's queue. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopHandshakeSpecs

set_option autoImplicit false

namespace TcpLayerTier1

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {at_ count : Usize}
  {ends : conn.Ends}

theorem ends_in_use_spec (laws : TcpStorageLaws mem)
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (capOk : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (startLt : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (lenLe : s.owed_len.val ≤ ((owedLaw laws).view s.owed).length) (at_ : Usize) (ends : conn.Ends) :
    ∃ b, Tcp.ends_in_use mem s at_ ends = ok b ∧
      (b = true ↔ (∃ j r, j ≠ at_ ∧ SlotSome mem s j r ∧ HasFourTuple r.state ∧ r.ends = ends) ∨
        CookieFor ((owedLaw laws).view s.owed).val ends s.owed_start.val s.owed_len.val) := by
  obtain ⟨other, run, is⟩ := connect_conflicts_spec laws.rows s count counted at_ ends
  obtain ⟨waits, run', is'⟩ := cookie_waits_spec laws s ends capOk startLt lenLe
  unfold Tcp.ends_in_use
  rw [run, bind_ok, ← is, ← is']
  cases other with
  | true => exact ⟨true, rfl, by simp⟩
  | false => exact ⟨waits, run', by simp⟩

/-- Between free sockets there is no other connection. -/
theorem no_conflict_of_free (free : Tcp.ends_in_use mem s at_ ends = ok false) :
    Tcp.connect_conflicts mem s at_ ends = ok false := by
  obtain ⟨other, run, rest⟩ := Library.bind_ok_inv free
  cases other with
  | true => cases Library.ok_inj rest
  | false => exact run

end TcpLayerTier1
