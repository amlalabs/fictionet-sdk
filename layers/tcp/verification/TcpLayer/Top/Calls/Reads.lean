import StorageLaws
import FictionetLayerTcp.Groups.stream_Tcp_read_recv_at
import FictionetLayerTcp.Groups.stream_Tcp_read_refusal
import TcpLayer.Effect.Ring.Front
import TcpLayer.Effect.Stream.CopyPrefix
import TcpLayer.Effect.Stream.Named
import TcpLayer.Effect.Stream.ReadEmptyAt
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TcpErrorOf
import TcpLayer.Lemmas.Data.Ring.RingFrontSpec

/-! # What a read of a row answers

`Tcp::read_refusal` of a name and `Tcp::read_recv_at` of a place, in every case. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open fictionet_interface_streams.tcp (TcpError TcpName)
open TcpLayerStepClock (effNow stepped_eq step_clock_eq)
open TcpLayerTopInv (RingWf)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}

/-- An error of a call, as the application is told it. -/
def toldAs : user.CallError → TcpError
  | .ConnectionDoesNotExist => .ConnectionDoesNotExist
  | .ConnectionClosing => .ConnectionClosing
  | .ConnectionAlreadyExists => .ConnectionAlreadyExists
  | .RemoteSocketUnspecified => .RemoteSocketUnspecified
  | .InvalidRemote => .InvalidRemote
  | .InsufficientResources => .InsufficientResources
  | .ConnectionReset => .ConnectionReset
  | .ConnectionRefused => .ConnectionRefused
  | .ConnectionTimedOut => .ConnectionTimedOut
  | .PortInUse => .PortInUse

/-- The end a read tells once every octet was read; `none` while more may come. -/
def readEnd (row : conn.Conn Bf Rn) : Option TcpError :=
  (TcpEffect.receiveEnd row).map toldAs

/-- Before the connection is open a read waits (RFC 9293 3.10.3). -/
theorem readEnd_before_open {row : conn.Conn Bf Rn}
    (before : row.incarnation.state = .Listen ∨ row.incarnation.state = .SynSent ∨ row.incarnation.state = .SynReceived)
    (more : row.incarnation.recv.fin = false) : readEnd row = none := by
  unfold readEnd TcpEffect.receiveEnd
  rcases before with at_ | at_ | at_ <;> simp [more, at_]

/-- After the peer's FIN, the read end is connection closing. -/
theorem readEnd_of_fin {row : conn.Conn Bf Rn} (fin : row.incarnation.recv.fin = true) :
    readEnd row = some .ConnectionClosing := by
  simp [readEnd, TcpEffect.receiveEnd, toldAs, fin]

private theorem empty_eq {iR : core.convert.AsRef Bf (Slice U8)} {iM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (row : conn.Conn Bf Rn) : stream.read_empty_at iR iM eR eM row = ok (readEnd row) := by
  rw [TcpEffect.read_empty_at_eq]
  unfold readEnd
  cases TcpEffect.receiveEnd row with
  | none => rfl
  | some e => cases e <;> simp [TcpEffect.tcp_error_of_eq, toldAs]

/-- A name no row answers to, or whose row was given up, is refused; else a read waits, or tells the end. -/
theorem read_refusal_eq {who : TcpName} {found : Option (conn.Conn Bf Rn)}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows who.row = ok found) :
    stream.Tcp.read_refusal mem s who = ok (match found with
      | none => some .ConnectionDoesNotExist
      | some row =>
        if row.generation = who.generation ∧ row.orphaned = false then
          if row.recv_buffer.len > 0#usize then none else readEnd row
        else some .ConnectionDoesNotExist) := by
  unfold stream.Tcp.read_refusal
  cases found with
  | none =>
    rw [(TcpEffect.named_effect _ _ _ _).mpr (.missing read), Std.bind_ok]
  | some row =>
    by_cases owns : row.generation = who.generation ∧ row.orphaned = false
    · rw [(TcpEffect.named_effect _ _ _ _).mpr (.live read owns), Std.bind_ok]
      dsimp only
      rw [ite_eq_left owns, empty_eq]
      split <;> rfl
    · rw [(TcpEffect.named_effect _ _ _ _).mpr (.stale read owns), Std.bind_ok]
      dsimp only
      rw [ite_eq_right owns]

/-- With no octet ready, a read by a row's own name waits or tells the end. -/
theorem read_refusal_nothing {who : TcpName} {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows who.row = ok (some row))
    (named : row.generation = who.generation) (held : row.orphaned = false) (nothing : row.recv_buffer.len = 0#usize) :
    stream.Tcp.read_refusal mem s who = ok (readEnd row) := by
  rw [read_refusal_eq read]
  simp [named, held, nothing]

section ReadRecvAt

variable {now : U64} {slot : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}

private theorem is_empty_eq (octets : Slice U8) :
    core.slice.Slice.is_empty octets = ok (decide (octets.length = 0)) := rfl

/-- No row there, or one its application gave up. -/
theorem read_recv_at_absent {found : Option (conn.Conn Bf Rn)}
    (place : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows slot = ok (found, back))
    (gone : ∀ row, found = some row → row.orphaned = true) (out : Slice U8) :
    stream.Tcp.read_recv_at mem s now slot out =
      ok (.Err .ConnectionDoesNotExist, { s with rows := back found }, out) := by
  unfold stream.Tcp.read_recv_at
  rw [place, Std.bind_ok, Std.uncurry_apply_pair]
  cases found with
  | none => rfl
  | some row =>
    dsimp only
    rw [ite_eq_left (gone row rfl)]

/-- Octets are ready and the caller has no room. -/
theorem read_recv_at_no_room
    (place : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows slot = ok (some row, back))
    (held : row.orphaned = false) (unread : 0 < row.recv_buffer.len.val) {out : Slice U8} (none_ : out.length = 0) :
    stream.Tcp.read_recv_at mem s now slot out =
      ok (.Ok (0#usize, false), { s with rows := back (some row) }, out) := by
  have some_ : row.recv_buffer.len > 0#usize := unread
  unfold stream.Tcp.read_recv_at
  rw [place, Std.bind_ok, Std.uncurry_apply_pair]
  dsimp only
  rw [held, is_empty_eq, Std.bind_ok]
  simp [some_, none_]

/-- No octet is ready: zero while more may come, else the end. -/
theorem read_recv_at_nothing
    (place : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows slot = ok (some row, back))
    (held : row.orphaned = false) (nothing : row.recv_buffer.len = 0#usize) (out : Slice U8) :
    stream.Tcp.read_recv_at mem s now slot out =
      ok ((readEnd row).elim (.Ok (0#usize, false)) .Err, { s with rows := back (some row) }, out) := by
  unfold stream.Tcp.read_recv_at
  rw [place, Std.bind_ok, Std.uncurry_apply_pair]
  dsimp only
  rw [held, is_empty_eq, Std.bind_ok]
  simp only [nothing, empty_eq, Std.bind_ok]
  cases readEnd row <;> simp

/-- The first run holds an octet if any is unread, and both hold them all. -/
theorem ready_runs {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (law : PoolProofs.Lawful bR bM) (wf : RingWf law row.recv_buffer) (unread : 0 < row.recv_buffer.len.val) :
    ∃ first second, stream.ready_of bR bM eR eM row = ok (first, second) ∧
      first.length + second.length = row.recv_buffer.len.val ∧ 0 < first.length := by
  have cap : 0 < (law.view row.recv_buffer.storage).length := by have := wf.2.1; omega
  obtain ⟨first, second, front, octets⟩ := TcpLayerTopDataRing.ring_front_spec law row.recv_buffer wf
  have total := congrArg List.length octets
  rw [List.length_append, TcpLayerTopDataRing.ringBytes, TcpLayerTopDataRing.ringSlice_length _ _ _ cap] at total
  refine ⟨first, second, front, total, ?_⟩
  change 0 < first.val.length
  cases (TcpEffect.front_effect _ _ _ _ _).mp front with
  | empty _ none_ =>
    have : row.recv_buffer.len.val = 0 := by rw [none_]; rfl
    omega
  | whole _ _ _ _ _ =>
    have : TcpEffect.emptyRun.val.length = 0 := rfl
    omega
  | split view _ _ _ toEnd _ _ =>
    obtain rfl := Library.ok_inj ((law.as_ref row.recv_buffer.storage).symm.trans view)
    have start := wf.2.2.1 cap
    obtain ⟨tail, cut, _, size⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
        ({ start := row.recv_buffer.start } : core.ops.range.RangeFrom Usize) (law.view row.recv_buffer.storage)
        (Nat.le_of_lt start))
    rw [Library.ok_inj ((show _ = ok _ from toEnd).symm.trans cut)]
    have : tail.val.length = (law.view row.recv_buffer.storage).length - row.recv_buffer.start.val := size
    omega

/-- Octets are ready and there is room: the next ones, as many as fit, go to the front of `out` and are consumed
at `now`. -/
theorem read_recv_at_ready
    (law : PoolProofs.Lawful mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (place : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows slot = ok (some row, back))
    (held : row.orphaned = false) (wf : RingWf law row.recv_buffer) (unread : 0 < row.recv_buffer.len.val)
    {out : Slice U8} (room : 0 < out.length) :
    ∃ first second count written,
      stream.ready_of mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row = ok (first, second) ∧
      count.val = min out.length row.recv_buffer.len.val ∧
      written.val = (first.val ++ second.val).take count.val ++ out.val.drop count.val ∧
      stream.Tcp.read_recv_at mem s now slot out = (do
        let row1 ← user.Conn.consume_nonempty mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row count
        ok (.Ok (count, row1.owes), { s with clock := effNow s now, rows := back (some row1) }, written)) := by
  obtain ⟨first, second, ready, total, firstSome⟩ := ready_runs (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
    (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst) law wf unread
  obtain ⟨taken, out1, copy1, takenVal, out1Val⟩ := TcpEffect.copy_prefix_spec out first
  have firstLen : first.val.length = first.length := rfl
  have secondLen : second.val.length = second.length := rfl
  have outLen : out.val.length = out.length := rfl
  have out1Len : out1.length = out.length := by
    change out1.val.length = _
    rw [out1Val, List.length_append, List.length_take, List.length_drop]
    omega
  have i : (Slice.len first).val = first.length := Slice.len_val first
  have i1 : (Slice.len out1).val = out.length := (Slice.len_val out1).trans out1Len
  have some_ : row.recv_buffer.len > 0#usize := unread
  have open_ : (decide (row.recv_buffer.len > 0#usize) && decide (¬ decide (out.length = 0) = true)) = true := by
    simp [some_, Nat.ne_of_gt room]
  refine ⟨first, second, ?_⟩
  unfold stream.Tcp.read_recv_at
  rw [place, Std.bind_ok, Std.uncurry_apply_pair]
  dsimp only
  rw [held, is_empty_eq, Std.bind_ok, ite_eq_right (by decide), ite_eq_left open_, ready, Std.bind_ok,
    Std.uncurry_apply_pair, copy1, Std.bind_ok, Std.uncurry_apply_pair, is_empty_eq, Std.bind_ok]
  by_cases more : taken.val < out.length ∧ second.length ≠ 0
  · have whole : taken.val = first.length := by omega
    obtain ⟨window, back1, put, windowVal, windowLen, write⟩ :=
      SliceWindows.rest_window out1 taken (by omega)
    obtain ⟨b, part, copy2, bVal, partVal⟩ := TcpEffect.copy_prefix_spec window second
    have bound : out.length ≤ Usize.max := out.property
    obtain ⟨count, sum, countVal⟩ := Library.ok_of_spec (Usize.add_spec (x := taken) (y := b) (by omega))
    have windowSize : window.val.length = window.length := rfl
    have partLen : part.length = window.length := by
      change part.val.length = _
      rw [partVal, List.length_append, List.length_take, List.length_drop]
      omega
    refine ⟨count, back1 part, rfl, by omega, ?_, ?_⟩
    · have joined := SliceWindows.runs_joined (first := first.val) (second := second.val) (out := out.val)
        (b := b.val)
      rw [write part partLen, partVal, windowVal, out1Val, countVal, whole, ← firstLen, List.take_length]
      exact joined
    · rw [ite_eq_left (by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨UScalar.eq_of_val_eq (by omega), show taken.val < (Slice.len out1).val by omega⟩, more.2⟩),
        put, Std.bind_ok, Std.uncurry_apply_pair, copy2, Std.bind_ok, Std.uncurry_apply_pair, sum, Std.bind_ok,
        Std.bind_ok, Std.uncurry_apply_pair]
      simp only [step_clock_eq, stepped_eq, Std.bind_ok, Std.uncurry_apply_pair, effNow]
  · refine ⟨taken, out1, rfl, by omega, by rw [out1Val, List.take_append_of_le_length (by omega)], ?_⟩
    rw [ite_eq_right (by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact fun yes => more ⟨by have : taken.val < (Slice.len out1).val := yes.1.2; omega, yes.2⟩),
      Std.bind_ok, Std.uncurry_apply_pair]
    simp only [step_clock_eq, stepped_eq, Std.bind_ok, Std.uncurry_apply_pair, effNow]

end ReadRecvAt

end TcpTop
