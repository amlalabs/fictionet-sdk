import CoreProofs.Lemmas.RowsAgree
import FictionetLayerTcp.Groups.Tcp_memory_mut
import FictionetLayerTcp.Groups.stream_Tcp_read_recv_at
import FictionetLayerTcp.Groups.stream_Tcp_readable
import FictionetLayerTcp.Groups.stream_Tcp_send_room
import FictionetLayerTcp.Groups.stream_Tcp_status
import FictionetLayerTcp.Groups.stream_Tcp_write_send_at
import TcpLayer.Effect.Stream.CloseAt
import TcpLayer.Lemmas.Close.Spec.AbortAtSpec
import TcpLayer.Top.Join.OpensWithin
import TcpLayer.Top.Join.SettleRel

/-! # A run of calls on a TCP host

`CallsRan` is a list of the calls a program makes on the host at one time, with what TCP answered. Each step is a run of
a function that code outside TCP calls. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Storage (RowsAgree)
open TcpLayerTopInv TcpLayerTopJoin TcpProtoSpec TcpProtoSpec.HostCalls
open fictionet_interface_streams.tcp (TcpName TcpStatus TcpError)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

local notation "Ran" => List (TcpSettleCall × TcpSettleAnswer)

/-- The calls made at `now`, in order, with their answers, from the host before them to the host after. An OPEN, a RELEASE
or a settlement asks for one of the rows `opens`. -/
inductive CallsRan (mem : memory.Memory M Bf Rn Rw Ow) (deviceMtu : U32) (opens : Usize → Prop) (now : U64) :
    Tcp M Bf Rn Rw Ow → Ran → Tcp M Bf Rn Rw Ow → Prop where
  | nil (host : Tcp M Bf Rn Rw Ow) : CallsRan mem deviceMtu opens now host [] host
  /-- A host call, a settlement with the memory `memoryOf` or a pull of a report. -/
  | call {host next last : Tcp M Bf Rn Rw Ow} {memoryOf} {question : TcpSettleCall} {answer : TcpSettleAnswer} {more : Ran}
      (admitted : (tcpHostApiWithSettleOn mem memoryOf deviceMtu).admits host question) (within : OpensWithin opens question)
      (ran : (tcpHostApiWithSettleOn mem memoryOf deviceMtu).call host now question = ok (answer, next))
      (rest : CallsRan mem deviceMtu opens now next more last) :
      CallsRan mem deviceMtu opens now host ((question, answer) :: more) last
  /-- `write_send_at` took octets for the connection of `nm`: a SEND of those it took. -/
  | sent {host next last : Tcp M Bf Rn Rw Ow} {nm : TcpName} {told : TcpStatus} {data taken : Slice U8} {more : Ran}
      (named : stream.Tcp.status mem host nm = ok (some told))
      (ran : stream.Tcp.write_send_at mem host now nm.row data = ok (.Ok (Slice.len taken), next))
      (some_ : taken.val ≠ []) (first : taken.val <+: data.val)
      (rest : CallsRan mem deviceMtu opens now next more last) :
      CallsRan mem deviceMtu opens now host
        ((.inl (.SendWritten nm (Slice.len taken) false, taken), .inl (.Taken, [])) :: more) last
  /-- `read_recv_at` gave octets of those that `readable` shows for `nm`: a RECEIVE of as many. -/
  | received {host next last : Tcp M Bf Rn Rw Ow} {nm : TcpName} {out filled first second data : Slice U8} {count : Usize}
      {owes : Bool} {more : Ran} (ready : stream.Tcp.readable mem host nm = ok (first, second)) (here : first.val ≠ [])
      (ran : stream.Tcp.read_recv_at mem host now nm.row out = ok (.Ok (count, owes), next, filled)) (some_ : count ≠ 0#usize)
      (rest : CallsRan mem deviceMtu opens now next more last) :
      CallsRan mem deviceMtu opens now host
        ((.inl (.ReceiveRead nm count, data), .inl (.Received count, first.val ++ second.val)) :: more) last
  /-- `write_send_at` took no octet. -/
  | unsent {host next last : Tcp M Bf Rn Rw Ow} {at_ : Usize} {said : core.result.Result Usize TcpError}
      {data : Slice U8} {more : Ran} (ran : stream.Tcp.write_send_at mem host now at_ data = ok (said, next))
      (none_ : ∀ count, said = .Ok count → count = 0#usize)
      (rest : CallsRan mem deviceMtu opens now next more last) : CallsRan mem deviceMtu opens now host more last
  /-- `read_recv_at` gave no octet. -/
  | unread {host next last : Tcp M Bf Rn Rw Ow} {at_ : Usize} {said : core.result.Result (Usize × Bool) TcpError}
      {out filled : Slice U8} {more : Ran} (ran : stream.Tcp.read_recv_at mem host now at_ out = ok (said, next, filled))
      (none_ : ∀ count owes, said = .Ok (count, owes) → count = 0#usize)
      (rest : CallsRan mem deviceMtu opens now next more last) : CallsRan mem deviceMtu opens now host more last
  /-- `close_at`: a CLOSE of the connection that STATUS tells of there, or of any name when it tells of none: no other name
  there has a STATUS. -/
  | closed {host next last : Tcp M Bf Rn Rw Ow} {nm : TcpName} {said : Option (core.result.Result Unit TcpError)}
      {data : Slice U8} {more : Ran} (ran : stream.Tcp.close_at mem host now nm.row = ok (said, next))
      (named : ∀ generation, generation ≠ nm.generation → stream.Tcp.status mem host ⟨nm.row, generation⟩ = ok none)
      (rest : CallsRan mem deviceMtu opens now next more last) :
      CallsRan mem deviceMtu opens now host ((.inl (.Close nm, data), .inl (TcpEffect.closeSaid said, [])) :: more) last
  /-- `abort_at`, in the same way: an ABORT. -/
  | aborted {host next last : Tcp M Bf Rn Rw Ow} {nm : TcpName} {said : Option Bool} {data : Slice U8} {more : Ran}
      (ran : stream.Tcp.abort_at mem host now nm.row = ok (said, next))
      (named : ∀ generation, generation ≠ nm.generation → stream.Tcp.status mem host ⟨nm.row, generation⟩ = ok none)
      (rest : CallsRan mem deviceMtu opens now next more last) :
      CallsRan mem deviceMtu opens now host ((.inl (.Abort nm, data), .inl (TcpEffect.abortSaid said, [])) :: more) last
  /-- `send_room` lent the free room of the connection of `nm`, and the program left the octets `written` in it. SEND
  takes none of them before a call says how many. -/
  | room {host last : Tcp M Bf Rn Rw Ow} {nm : TcpName} {free written : Option (Slice U8 × Slice U8)}
      {back : Option (Slice U8 × Slice U8) → Tcp M Bf Rn Rw Ow} {more : Ran}
      (ran : stream.Tcp.send_room mem host nm = ok (free, back))
      (sizes : written.map (fun (a, b) => (a.length, b.length)) = free.map fun (a, b) => (a.length, b.length))
      (rest : CallsRan mem deviceMtu opens now (back written) more last) : CallsRan mem deviceMtu opens now host more last
  /-- The storage had the table of rows through `memory_mut`, to lend memory of its own, and gave back one that reads the
  same. -/
  | lent {host last : Tcp M Bf Rn Rw Ow} {rows after : Rw} {back : Rw → Tcp M Bf Rn Rw Ow} {more : Ran}
      (ran : Tcp.memory_mut mem host = ok (rows, back))
      (agree : RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst after rows)
      (rest : CallsRan mem deviceMtu opens now (back after) more last) : CallsRan mem deviceMtu opens now host more last

/-- What the calls add to the record of TCP. -/
def callEvents (calls : Ran) : List LayerEvSettle :=
  calls.flatMap fun (question, answer) => [.above (.call question), .up (.answer answer)]

variable {deviceMtu : U32} {opens : Usize → Prop} {now : U64} {host middle last : Tcp M Bf Rn Rw Ow} {one two : Ran}

theorem callEvents_append : callEvents (one ++ two) = callEvents one ++ callEvents two := List.flatMap_append

theorem CallsRan.trans (first : CallsRan mem deviceMtu opens now host one middle)
    (then_ : CallsRan mem deviceMtu opens now middle two last) : CallsRan mem deviceMtu opens now host (one ++ two) last := by
  induction first with
  | nil _ => exact then_
  | call admitted within ran _ ih => exact .call admitted within ran (ih then_)
  | sent named ran some_ first _ ih => exact .sent named ran some_ first (ih then_)
  | received ready here ran some_ _ ih => exact .received ready here ran some_ (ih then_)
  | unsent ran none_ _ ih => exact .unsent ran none_ (ih then_)
  | unread ran none_ _ ih => exact .unread ran none_ (ih then_)
  | closed ran named _ ih => exact .closed ran named (ih then_)
  | aborted ran named _ ih => exact .aborted ran named (ih then_)
  | room ran sizes _ ih => exact .room ran sizes (ih then_)
  | lent ran agree _ ih => exact .lent ran agree (ih then_)

end TcpTop
