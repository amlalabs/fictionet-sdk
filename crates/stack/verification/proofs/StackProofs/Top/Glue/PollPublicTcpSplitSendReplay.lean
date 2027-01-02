import StackProofs.Top.Glue.PollPublicTcpLifecycleHostRows
import StackProofs.Top.Glue.PollPublicTcpSplitSendRows
import StackProofs.Top.Glue.PollTcpSendInPlaceRefusalsCore

/-! # `send_written` as one SEND of the joined layers

The joined layers know a SEND with its octets: write them, then count them. Here the
octets are in the buffer already, so the SEND is made with the ones that lie there.
Writing them again changes nothing, and the same count follows. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines Machines.Storage
open TcpLayerTopInv (TcpStorageLaws RingWf bufLaw)
open TcpProtoSpec.HostCalls (writtenOver inPlaceCall)

set_option autoImplicit false

namespace StackGlue.Poll

variable {M B G C O : Type} {mem : memory.Memory M B G C O}
local notation "RowsOps" => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Two runs written over with the start of what they hold, then anything past them, are
as they were. -/
theorem writtenOver_own {first second : Slice U8} {past : List U8} {count : Nat} :
    (∀ octets : Slice U8, octets.val = ((first.val ++ second.val) ++ past).take count →
      writtenOver first octets.val = first ∧ writtenOver second (octets.val.drop first.length) = second) := by
  intro octets same
  have own : ∀ (r : Slice U8) (w : List U8), (∀ i, i < w.length → i < r.val.length → w[i]? = r.val[i]?) →
      writtenOver r w = r := by
    intro r w agree
    apply Slice.ext
    apply List.ext_getElem?
    intro i
    rw [TcpLayerTopDataRing.writtenOver_getElem?]
    split
    · rename_i inside; exact agree i inside.1 inside.2
    · rfl
  constructor <;> refine own _ _ fun i written run => ?_
  · have bound : i < count := by
      rw [same, List.length_take] at written
      omega
    rw [same, List.getElem?_take_of_lt bound, List.append_assoc, List.getElem?_append_left run]
  · have shift : first.length = first.val.length := rfl
    have bound : first.val.length + i < count := by
      rw [same, List.length_drop, List.length_take] at written
      omega
    rw [List.getElem?_drop, same, shift, List.getElem?_take_of_lt bound, List.append_assoc,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left run]

/-- Where the count fits, no zero is counted. -/
theorem tcpWrittenOctets_val {B : Type} {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (law : PoolProofs.Lawful bR bM) (r : ring.Ring B) {count : Usize}
    (fits : count.val ≤ (law.view r.storage).length - r.len.val) :
    (tcpWrittenOctets law r count).val = tcpTail law r count.val := by
  refine (Slice.from_val _ _).trans ?_
  by_cases cap : 0 < (law.view r.storage).length
  · rw [List.take_append_of_le_length (by rw [tcpTail_length _ _ _ cap]; exact fits), tcpTail_take _ _ fits]
  · have none : count.val = 0 := by omega
    rw [none, List.take_zero]
    exact (TcpLayerTopDataRing.ringSlice_zero _ _).symm

/-- The SEND a `send_written` made, replayed with the octets that lie in the buffer, on
any host whose rows read the same. When the buffer has room for the count, they are
exactly the ones past the octets held. -/
theorem tcp_send_written_replay (laws : TcpStorageLaws mem)
    (buffers : TcpTop.BufferAsRefInjective mem.coreconvertAsRefSelf_BufferSliceU8Inst)
    {host next : Tcp M B G C O} {other : C} {now : U64}
    {connection : fictionet_interface_streams.tcp.TcpName} {count : Usize} {conn : conn.Conn B G}
    {said : fictionet_interface_streams.tcp.TcpHostAnswer}
    (agree : RowsAgree RowsOps host.rows other)
    (wf : ∀ row, (RowsOps).row host.rows connection.row = ok (some row) → row.orphaned = false →
      RingWf (bufLaw laws) row.send_buffer)
    (read : (RowsOps).row host.rows connection.row = ok (some conn))
    (ran : Tcp.host_call mem host now (.SendWritten connection count false) = ok (said, next)) :
    let octets := tcpWrittenOctets (bufLaw laws) conn.send_buffer count
    ∃ out, octets.length = count.val ∧
      (count.val ≤ ((bufLaw laws).view conn.send_buffer.storage).length - conn.send_buffer.len.val →
        octets.val = tcpTail (bufLaw laws) conn.send_buffer count.val) ∧
      inPlaceCall mem { host with rows := other } now (.SendWritten connection count false, octets) =
        ok ((said, []), { next with rows := out }) ∧
      RowsAgree RowsOps next.rows out ∧ next.too_big = host.too_big := by
  set free := ((bufLaw laws).view conn.send_buffer.storage).length - conn.send_buffer.len.val with freeEq
  let content : List U8 := (tcpTail (bufLaw laws) conn.send_buffer free ++ List.replicate count.val 0#u8).take count.val
  have size : content.length = count.val := by simp [content]
  intro octets
  have octetsVal : octets.val = content := Slice.from_val _ _
  have length : octets.length = count.val := by show octets.val.length = _; rw [octetsVal, size]
  have len : Slice.len octets = count := UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact length)
  have wf' : ∀ row, (RowsOps).row other connection.row = ok (some row) → row.orphaned = false →
      RingWf (bufLaw laws) row.send_buffer :=
    fun row at_ => wf row ((agree.row _).trans at_)
  obtain ⟨room, back, lent, _⟩ :=
    TcpLayerTopDataSendRoom.send_room_write_spec mem laws { host with rows := other } connection octets (fun row at_ owns => wf' row at_ owns.2)
  obtain ⟨fields, same⟩ := stream_send_room_unchanged_rows_agree laws buffers wf' lent
  have over : TcpLayerTopDataSendRoom.roomWritten back room octets = back room := by
    unfold TcpLayerTopDataSendRoom.roomWritten
    cases room with
    | none => rfl
    | some pair =>
      obtain ⟨first, second⟩ := pair
      cases (TcpEffect.send_room_effect _ _ _ _ _).mp lent with
      | @live row _ _ _ owned free' =>
        obtain ⟨_, _, owned', _, _, put⟩ :=
          TcpLayerTopDataSendRoom.named_mut_spec mem laws { host with rows := other } connection
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (owned.symm.trans owned')
        have at_ := (put row rfl).1
        obtain rfl := Option.some.inj (Library.ok_inj (((agree.row _).symm.trans read).symm.trans at_))
        obtain ⟨_, _, whole⟩ := freeRuns_lent (bufLaw laws) (wf _ read (TcpEffect.named_mut_live owned).2.2) free'
        obtain ⟨one, two⟩ := writtenOver_own (first := first) (second := second)
          (past := List.replicate count.val 0#u8) (count := count.val) octets
          (octetsVal.trans (congrArg (fun l : List U8 => (l ++ List.replicate count.val 0#u8).take count.val) whole.symm))
        simp only [one, two]
  have reached : RowsAgree RowsOps host.rows (back room).rows := agree.trans same.symm
  obtain ⟨out, called, agreeOut, quiet⟩ := tcp_host_call_rows laws.rows reached ran
  refine ⟨out, length, tcpWrittenOctets_val _ _, ?_, agreeOut, quiet⟩
  · have host' : ({ host with rows := (back room).rows } : Tcp M B G C O) = back room := fields.symm
    unfold inPlaceCall
    dsimp only
    rw [lent, Std.bind_ok]
    simp only [uncurry_apply_pair]
    change Std.bind (Tcp.host_call mem (TcpLayerTopDataSendRoom.roomWritten back room octets) now _) _ = _
    rw [over, len, ← host', called]
    simp only [Std.bind_ok, uncurry_apply_pair]

end StackGlue.Poll
