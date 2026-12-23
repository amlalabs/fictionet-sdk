import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Queue.WriteOwed

/-! # The host relation reads no `cookie_sent_at`

`cookie_sent_at` is when this host last wrote a cookie `<SYN,ACK>`; only
`cookie_of` reads it, to drop a confirmation that comes too late. No clause
of any group of `TcpTopRel` reads it, so each group holds of a host exactly
when it holds of the host with another time there. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopInv

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
  {receiveBytes : Usize} {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {h : List LayerEv}

theorem ClockInv.with_cookie_sent_at (inv : ClockInv mem laws receiveBytes key cookieKey deviceMtu s l) (c : Option U64) :
    ClockInv mem laws receiveBytes key cookieKey deviceMtu { s with cookie_sent_at := c } l := by
  cases inv; constructor <;> assumption

theorem HostQueueInv.with_cookie_sent_at (inv : HostQueueInv mem laws s l) (c : Option U64) :
    HostQueueInv mem laws { s with cookie_sent_at := c } l := by
  cases inv; constructor <;> assumption

theorem RowsBody.with_cookie_sent_at (inv : RowsBody mem laws config key cookieKey deviceMtu s cs l) (c : Option U64) :
    RowsBody mem laws config key cookieKey deviceMtu { s with cookie_sent_at := c } cs l := by
  cases inv; constructor <;> assumption

theorem RowsInv.with_cookie_sent_at (inv : RowsInv mem laws config key cookieKey deviceMtu s cs l) (c : Option U64) :
    RowsInv mem laws config key cookieKey deviceMtu { s with cookie_sent_at := c } cs l :=
  { toRowsBody := inv.toRowsBody.with_cookie_sent_at c
    names_given := inv.names_given
    gen_given := inv.gen_given
    handOffs_complete := inv.handOffs_complete
    handoff_recipient := inv.handoff_recipient
    handoff_isn_floor := inv.handoff_isn_floor
    paws_used := inv.paws_used
    sends_covered := inv.sends_covered
    first_values := inv.first_values }

theorem NotBeforeInv.with_cookie_sent_at (inv : NotBeforeInv deviceMtu mem laws s cs l) (c : Option U64) :
    NotBeforeInv deviceMtu mem laws { s with cookie_sent_at := c } cs l := by
  cases inv; constructor <;> assumption

theorem DueInv.with_cookie_sent_at (inv : DueInv deviceMtu mem laws s cs l) (c : Option U64) :
    DueInv deviceMtu mem laws { s with cookie_sent_at := c } cs l := by
  cases inv; constructor <;> assumption

/-- `TcpTopRel` moves to the host with another `cookie_sent_at`. -/
theorem TcpTopRel.with_cookie_sent_at (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (c : Option U64) :
    TcpTopRel mem laws config key cookieKey deviceMtu { s with cookie_sent_at := c } l h :=
  { rel with
    clock_inv := rel.clock_inv.with_cookie_sent_at c
    host_queue := rel.host_queue.with_cookie_sent_at c
    witness := by
      obtain ⟨cs, reads, rows, notBefore, due⟩ := rel.witness
      exact ⟨cs, reads, rows.with_cookie_sent_at c, notBefore.with_cookie_sent_at c,
        due.with_cookie_sent_at c⟩ }

/-- The relation of the host `take_owed` left, with nothing prepared, holds
of the host `write_reset` left (`owedWritten`): writing a cookie `<SYN,ACK>`
changes only `cookie_sent_at`. -/
theorem TcpTopRel.owed_written {o : Owed} {sT : Tcp M Bf Rn Rw Ow}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu { sT with prepared := .Nothing } l h) :
    TcpTopRel mem laws config key cookieKey deviceMtu { owedWritten o sT with prepared := .Nothing } l h := by
  unfold owedWritten
  split
  · exact rel.with_cookie_sent_at (some sT.clock)
  · exact rel

end TcpLayerTopInv
