import TcpLayer.Effect.Conn.MatchesName
import FictionetLayerTcp.Groups.Tcp_host_set
import Library
import TcpLayer.Effect.Conn.TakesTsOffset

/-! # `Tcp::host_set`, the one place proofs read it

`Tcp.host_set_eq` states the call as the translation writes it. It is the
only proof that unfolds `fictionet_layer_tcp.Tcp.host_set`. `host_set_taken`
states a SET the row takes. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::host_set` as the translation writes it. -/
theorem Tcp.host_set_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _}
    {Clause0_Owed : Type _}
    (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)
    (now : Std.U64) («name» : fictionet_interface_streams.tcp.TcpName)
    (setting : fictionet_interface_streams.tcp.TcpSetting) :
    fictionet_layer_tcp.Tcp.host_set memoryMemoryInst self now «name» setting =
      ((do
      let (o, row_mut_back) ←
        memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
          self.rows «name».row
      match o with
      | none =>
        let t := row_mut_back none
        ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
          fictionet_interface_streams.tcp.TcpError.ConnectionDoesNotExist,
          { self with rows := t })
      | some row =>
        let b ←
          match row.incarnation.state with
          | conn.State.Closed => ok true
          | conn.State.Listen => ok false
          | conn.State.SynSent => ok false
          | conn.State.SynReceived => ok false
          | conn.State.Established => ok false
          | conn.State.FinWait1 => ok false
          | conn.State.FinWait2 => ok false
          | conn.State.CloseWait => ok false
          | conn.State.Closing => ok false
          | conn.State.LastAck => ok false
          | conn.State.TimeWait => ok false
        let named ←
          conn.Conn.matches_name
            memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
            memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
            memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
            memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst row
            «name».generation
        if b || (¬ named)
        then
          let t := row_mut_back o
          ok (fictionet_interface_streams.tcp.TcpHostAnswer.Refused
            fictionet_interface_streams.tcp.TcpError.ConnectionDoesNotExist,
            { self with rows := t })
        else
          let i ← if now > row.now
                    then ok now
                    else ok row.now
          let row1 ←
            conn.Conn.apply_setting
              memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
              memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
              memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
              memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
              { row with now := i } setting
          let b1 ←
            conn.Conn.takes_ts_offset
              memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
              memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
              memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
              memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst row1 setting
          if b1
          then
            let i1 ← ts_offset self.key row1.incarnation.ends
            let t :=
              row_mut_back (some
                {
                  row1
                    with
                    incarnation :=
                      {
                        row1.incarnation
                          with
                          send_cold :=
                            { row1.incarnation.send_cold with ts_offset := i1 }
                      }
                })
            ok (fictionet_interface_streams.tcp.TcpHostAnswer.Taken,
              { self with rows := t })
          else
            let t := row_mut_back (some row1)
            ok (fictionet_interface_streams.tcp.TcpHostAnswer.Taken,
              { self with rows := t })
      ) : Result (fictionet_interface_streams.tcp.TcpHostAnswer × (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed))) := rfl

end TcpEffect

namespace TcpLayerHostSet

section conn
variable {B E : Type}

/-- The row `host_set` writes back after `apply_setting`: its timestamp offset
seated when the setting takes one. -/
def setStamp (key : Std.Array U8 32#usize) (row : conn.Conn B E)
    (setting : fictionet_interface_streams.tcp.TcpSetting) : Result (conn.Conn B E) :=
  if takesOffset row setting then do
    let off ← ts_offset key row.incarnation.ends
    ok { row with incarnation.send_cold := { row.incarnation.send_cold with ts_offset := off } }
  else ok row

/-- A setting that takes no offset leaves the row as `apply_setting` left it. -/
theorem setStamp_of_not_takes (key : Std.Array U8 32#usize) {row : conn.Conn B E}
    {setting : fictionet_interface_streams.tcp.TcpSetting}
    (h : takesOffset row setting = false) : setStamp key row setting = ok row := by
  unfold setStamp; rw [h]; rfl

/-- The row's clock after `host_set` steps it to `now`. -/
def stepNow (row : conn.Conn B E) (now : U64) : U64 :=
  if now > row.now then now else row.now

end conn

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- A SET for a closed row or an expired name leaves the row unchanged. -/
theorem host_set_refused (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (nm : fictionet_interface_streams.tcp.TcpName)
    (setting : fictionet_interface_streams.tcp.TcpSetting)
    {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows nm.row =
      ok (some row, back))
    (stale : ¬ TcpEffect.ownsName row nm.generation ∨ row.incarnation.state = .Closed) :
    Tcp.host_set mem s now nm setting =
      ok (.Refused .ConnectionDoesNotExist, { s with rows := back (some row) }) := by
  rw [TcpEffect.Tcp.host_set_eq, slot, bind_ok]
  simp only [uncurry_apply_pair]
  cases state : row.incarnation.state with
  | Closed => simp [conn.Conn.matches_name_eq]
  | Listen | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing
  | LastAck | TimeWait =>
    have badName := stale.resolve_right (by simp [state])
    have guard := TcpEffect.matchesName_iff row nm.generation
    have notCurrent := Bool.eq_false_of_not_eq_true (fun okName => badName (guard.mp okName))
    simp [conn.Conn.matches_name_eq, notCurrent]

/-- A SET the row takes: the live row of the caller's generation, the setting
applied at the row's stepped clock, the offset seated by `setStamp`. -/
theorem host_set_taken (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (nm : fictionet_interface_streams.tcp.TcpName)
    (setting : fictionet_interface_streams.tcp.TcpSetting)
    {row row1 row2 : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows nm.row =
      ok (some row, back))
    (live : row.incarnation.state ≠ .Closed) (generation : row.generation = nm.generation)
    (owned : row.orphaned = false)
    (apply : conn.Conn.apply_setting mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := stepNow row now } setting = ok row1)
    (stamp : setStamp s.key row1 setting = ok row2) :
    Tcp.host_set mem s now nm setting = ok (.Taken, { s with rows := back (some row2) }) := by
  rw [TcpEffect.Tcp.host_set_eq]
  rw [slot, bind_ok]
  simp only [uncurry_apply_pair]
  have clock : (if now > row.now then ok now else ok row.now) = (ok (stepNow row now) : Result U64) := by
    unfold stepNow; split <;> rfl
  have current : conn.Conn.matches_name mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row nm.generation = ok true := by
    simp [conn.Conn.matches_name_eq, generation, owned]
  cases state : row.incarnation.state with
  | Closed => exact absurd state live
  | Listen | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing
  | LastAck | TimeWait =>
    simp only [bind_ok, current, Bool.false_or, not_true_eq_false, decide_false, Bool.false_eq_true,
      ↓reduceIte, clock, apply, takes_ts_offset_eq]
    unfold setStamp at stamp
    cases takes : takesOffset row1 setting
    · simp only [takes, Bool.false_eq_true, ↓reduceIte] at stamp ⊢
      obtain rfl := Result.ok_injective stamp
      rfl
    · simp only [takes, ↓reduceIte] at stamp ⊢
      obtain ⟨off, offset, seated⟩ := Library.bind_ok_inv stamp
      obtain rfl := Result.ok_injective seated
      rw [offset, bind_ok]

end TcpLayerHostSet
