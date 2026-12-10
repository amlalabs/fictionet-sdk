import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Queue.WriteOwed

/-! # The host relation reads no cookie time

`cookie_sent` and `cookie_sent_at` say whether and when this host last wrote a
cookie `<SYN,ACK>`; only `cookie_of` reads them, to drop a confirmation that
comes too late. No clause of any group of `TcpTopRel` reads them, so each
group holds of a host exactly when it holds of the host with others there. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey}
  {receiveBytes : Usize} {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {h : List LayerEv}

theorem ClockInv.with_cookie_sent_at (inv : ClockInv mem laws receiveBytes key cookieKey s l) (sent : CookieSent) (t : U64) :
    ClockInv mem laws receiveBytes key cookieKey { s with cookie_sent := sent, cookie_sent_at := t } l := by
  cases inv; constructor <;> assumption

theorem HostQueueInv.with_cookie_sent_at (inv : HostQueueInv mem laws s l) (sent : CookieSent) (t : U64) :
    HostQueueInv mem laws { s with cookie_sent := sent, cookie_sent_at := t } l := by
  cases inv; constructor <;> assumption

theorem RowsBody.with_cookie_sent_at (inv : RowsBody mem laws config key cookieKey s cs l) (sent : CookieSent) (t : U64) :
    RowsBody mem laws config key cookieKey { s with cookie_sent := sent, cookie_sent_at := t } cs l := by
  cases inv; constructor <;> assumption

theorem RowsInv.with_cookie_sent_at (inv : RowsInv mem laws config key cookieKey s cs l) (sent : CookieSent) (t : U64) :
    RowsInv mem laws config key cookieKey { s with cookie_sent := sent, cookie_sent_at := t } cs l :=
  { toRowsBody := inv.toRowsBody.with_cookie_sent_at sent t
    gen_mono := inv.gen_mono
    handOffs_complete := inv.handOffs_complete
    handoff_recipient := inv.handoff_recipient
    handoff_isn_floor := inv.handoff_isn_floor }

theorem NotBeforeInv.with_cookie_sent_at (inv : NotBeforeInv mem laws s cs l) (sent : CookieSent) (t : U64) :
    NotBeforeInv mem laws { s with cookie_sent := sent, cookie_sent_at := t } cs l := by
  cases inv; constructor <;> assumption

theorem DueInv.with_cookie_sent_at (inv : DueInv mem laws s cs l) (sent : CookieSent) (t : U64) :
    DueInv mem laws { s with cookie_sent := sent, cookie_sent_at := t } cs l := by
  cases inv; constructor <;> assumption

/-- `TcpTopRel` moves to the host with another cookie time. -/
theorem TcpTopRel.with_cookie_sent_at (rel : TcpTopRel mem laws config key cookieKey s l h) (sent : CookieSent) (t : U64) :
    TcpTopRel mem laws config key cookieKey { s with cookie_sent := sent, cookie_sent_at := t } l h :=
  { rel with
    clock_inv := rel.clock_inv.with_cookie_sent_at sent t
    host_queue := rel.host_queue.with_cookie_sent_at sent t
    witness := by
      obtain ⟨cs, reads, rows, notBefore, due⟩ := rel.witness
      exact ⟨cs, reads, rows.with_cookie_sent_at sent t, notBefore.with_cookie_sent_at sent t,
        due.with_cookie_sent_at sent t⟩ }

/-- The relation of the host `take_owed` left, with nothing prepared, holds
of the host `write_reset` left (`owedWritten`): writing a cookie `<SYN,ACK>`
changes only the cookie time. -/
theorem TcpTopRel.owed_written {o : Owed} {sT : Tcp M Bf Rn Rw Ow}
    (rel : TcpTopRel mem laws config key cookieKey { sT with prepared := .Nothing } l h) :
    TcpTopRel mem laws config key cookieKey { owedWritten o sT with prepared := .Nothing } l h := by
  unfold owedWritten
  split
  · exact rel.with_cookie_sent_at .Sent sT.clock
  · exact rel

end TcpLayerTopInv
