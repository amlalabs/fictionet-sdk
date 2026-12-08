import Library
import FictionetLayerTcp.Groups.Tcp_listen_syn_would_owe_reset
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Row.StateRead

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The ordinary receive path supplies a zero device MTU override. -/
theorem listen_syn_would_owe_reset_with_zero_mtu {M B E R O : Type}
    (mem : memory.Memory M B E R O) (host : Tcp M B E R O) (slot : Usize)
    (seg : arrive.Seg) (mss : Option U16) (net : fictionet_proto_tcp.segment.Network) :
    Tcp.listen_syn_would_owe_reset_with_mtu mem host slot seg mss net 0#u32 =
      Tcp.listen_syn_would_owe_reset mem host slot seg mss := by
  unfold Tcp.listen_syn_would_owe_reset_with_mtu
  cases Tcp.listen_syn_would_owe_reset mem host slot seg mss with
  | ok refused => cases refused <;> simp [bind_ok, lift]
  | fail _ => rfl
  | div => rfl

/-- Read the listener's timestamp offer and accept the handoff only when
the listener can take the SYN. The refusal leaves both rows untouched. -/
theorem time_wait_handoff_eq {M B E R O : Type}
    (mem : memory.Memory M B E R O) (host : Tcp M B E R O) (slot : Usize)
    (net : fictionet_proto_tcp.segment.Network) (source destination : U16)
    (seg : arrive.Seg) (mss : Option U16) (mtu : U32) :
    Tcp.time_wait_handoff mem host slot net source destination seg mss mtu =
      (if (seg.flags &&& arrive.SYN) != 0#u8 then do
        let rows := mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
        let old ← rows.row host.rows slot
        match old with
        | none => ok (core.result.Result.Ok (false, none))
        | some previous =>
          match previous.incarnation.state with
          | .TimeWait =>
            let selected ← Tcp.find_for_with true mem host net source destination
            match selected with
            | none => ok (core.result.Result.Ok (previous.settings.offer_timestamps, none))
            | some listener =>
              let row ← rows.row host.rows listener
              match row with
              | none => ok (core.result.Result.Ok (previous.settings.offer_timestamps, none))
              | some next =>
                let offers := next.settings.offer_timestamps
                let fresh ← arrive.Conn.may_hand_off_time_wait
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                  previous seg offers
                if fresh then
                  let refuse ← Tcp.listen_syn_would_owe_reset_with_mtu mem host listener seg mss net mtu
                  if refuse then ok (core.result.Result.Err ()) else ok (core.result.Result.Ok (offers, some listener))
                else ok (core.result.Result.Ok (offers, none))
          | _ => ok (core.result.Result.Ok (previous.settings.offer_timestamps, none))
      else ok (core.result.Result.Ok (false, none))) := by
  unfold Tcp.time_wait_handoff
  rw [TcpLayerHas.has_eq, bind_ok]
  split
  · apply congrArg (fun next => Std.bind _ next)
    funext old
    cases old with
    | none => rfl
    | some previous =>
      cases state : previous.incarnation.state <;> simp only [state, bind_ok] <;> try rfl
      have same : { previous with incarnation.state := .TimeWait } = previous := by rw [← state]
      simp only [uncurry_apply_pair, ↓reduceIte, same]
      apply congrArg (fun next => Std.bind _ next)
      funext selected
      cases selected <;> rfl
  · rfl

/-- An ordinary row contributes its timestamp offer only to SYN arrivals. -/
def rowSynOffer {B E : Type} (row : conn.Conn B E) (seg : arrive.Seg) : Bool :=
  if (seg.flags &&& arrive.SYN) != 0#u8 then row.settings.offer_timestamps else false

/-- Outside TIME-WAIT the selected slot has no handoff, and its offer is read on SYN. -/
theorem time_wait_handoff_non_tw_eq {M B E R O : Type}
    (mem : memory.Memory M B E R O) (host : Tcp M B E R O) (slot : Usize)
    (net : fictionet_proto_tcp.segment.Network) (source destination : U16)
    (seg : arrive.Seg) (mss : Option U16) (mtu : U32) (row : conn.Conn B E)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows slot = ok (some row))
    (notTimeWait : row.incarnation.state ≠ .TimeWait) :
    Tcp.time_wait_handoff mem host slot net source destination seg mss mtu =
      ok (core.result.Result.Ok (rowSynOffer row seg, none)) := by
  rw [time_wait_handoff_eq]
  by_cases syn : ((seg.flags &&& arrive.SYN) != 0#u8) = true
  · cases state : row.incarnation.state
    case TimeWait => exact (notTimeWait state).elim
    all_goals simp only [rowSynOffer, syn, ↓reduceIte, read, bind_ok, state]
  · simp only [rowSynOffer, syn, Bool.false_eq_true, ↓reduceIte]

/-- After the fresh SYN selects a listener, its send-room check decides
whether the donor may hand off. -/
theorem time_wait_handoff_listener_check {M B E R O : Type}
    (mem : memory.Memory M B E R O) {host : Tcp M B E R O} {donor listener : Usize}
    {net : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {previous next : conn.Conn B E} {blocked : Bool}
    (syn : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (donorRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows donor = ok (some previous))
    (donorState : previous.incarnation.state = .TimeWait)
    (findListener : Tcp.find_for_with true mem host net decoded.fields.source_port
      decoded.fields.destination_port = ok (some listener))
    (listenerRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows listener = ok (some next))
    (fresh : arrive.Conn.may_hand_off_time_wait mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst previous seg next.settings.offer_timestamps = ok true)
    (sendRoom : Tcp.listen_syn_would_owe_reset_with_mtu mem host listener seg decoded.options.mss net 0#u32 =
      ok blocked) :
    Tcp.time_wait_handoff mem host donor net decoded.fields.source_port decoded.fields.destination_port
      seg decoded.options.mss 0#u32 =
      (if blocked then ok (.Err ()) else ok (.Ok (next.settings.offer_timestamps, some listener))) := by
  rw [time_wait_handoff_eq]
  simp only [syn, ↓reduceIte, donorRead, bind_ok, donorState, findListener, listenerRead, fresh, sendRoom]

/-- A successful handoff reads the actual listener, its Timestamp offer,
the donor's freshness decision, and the accepting send-room check. -/
theorem time_wait_handoff_selected {M B E R O : Type}
    (mem : memory.Memory M B E R O) {host : Tcp M B E R O} {donor listener : Usize}
    {net : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {previous : conn.Conn B E} {offers : Bool}
    (donorRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows donor = ok (some previous))
    (donorState : previous.incarnation.state = .TimeWait)
    (accepted : Tcp.time_wait_handoff mem host donor net decoded.fields.source_port
      decoded.fields.destination_port seg decoded.options.mss 0#u32 = ok (.Ok (offers, some listener))) :
    ∃ next,
      Tcp.find_for_with true mem host net decoded.fields.source_port
        decoded.fields.destination_port = ok (some listener) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows listener = ok (some next) ∧
      next.settings.offer_timestamps = offers ∧
      arrive.Conn.may_hand_off_time_wait mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst previous seg offers = ok true ∧
      Tcp.listen_syn_would_owe_reset_with_mtu mem host listener seg decoded.options.mss net 0#u32 = ok false := by
  rw [time_wait_handoff_eq] at accepted
  split at accepted
  · simp only [donorRead, bind_ok, donorState] at accepted
    obtain ⟨selected, lookup, branch⟩ := Library.bind_ok_inv accepted
    cases selected with
    | none => simp at branch
    | some selected =>
      obtain ⟨slot, read, branch⟩ := Library.bind_ok_inv branch
      cases slot with
      | none => simp at branch
      | some next =>
        obtain ⟨isFresh, fresh, branch⟩ := Library.bind_ok_inv branch
        cases isFresh with
        | false => simp at branch
        | true =>
          simp only [↓reduceIte] at branch
          obtain ⟨blocked, room, branch⟩ := Library.bind_ok_inv branch
          cases blocked with
          | true => simp at branch
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at branch
            have chosen := core.result.Result.Ok.inj (Result.ok_injective branch)
            obtain ⟨offer, same⟩ := Prod.mk.inj chosen
            obtain rfl := Option.some.inj same
            exact ⟨next, lookup, read, offer, offer ▸ fresh, room⟩
  · simp at accepted

end TcpEffect

namespace TcpLayerTakeGeneral

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- Recording the inherited `send.max` floor on the new `SYN-RECEIVED` row
when handing off from TIME-WAIT (`refresh_cold_mask`). -/
inductive FinishHandoff (prevMax : Option U64) (row1 : conn.Conn Bf Rn) :
    conn.Conn Bf Rn → Prop
  | none (isNone : prevMax = none) :
      FinishHandoff prevMax row1 row1
  | other (pm : U64) (isSome : prevMax = some pm)
      (notSynRecv : row1.incarnation.state ≠ .SynReceived) :
      FinishHandoff prevMax row1 row1
  | synRecv (pm : U64) {row2 : conn.Conn Bf Rn} (isSome : prevMax = some pm)
      (synRecv : row1.incarnation.state = .SynReceived)
      (refresh : conn.Conn.refresh_cold_mask mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row1 with reopen := { from_tw := true, prev_max := pm } } = ok row2) :
      FinishHandoff prevMax row1 row2

private def recordHandoff (row1 : conn.Conn Bf Rn) (pm : U64) :
    Result (conn.Conn Bf Rn) := do
  let (s1, b5) ← match row1.incarnation.state with
    | .Closed => ok (conn.State.Closed, false)
    | .Listen => ok (conn.State.Listen, false)
    | .SynSent => ok (conn.State.SynSent, false)
    | .SynReceived => ok (conn.State.SynReceived, true)
    | .Established => ok (conn.State.Established, false)
    | .FinWait1 => ok (conn.State.FinWait1, false)
    | .FinWait2 => ok (conn.State.FinWait2, false)
    | .CloseWait => ok (conn.State.CloseWait, false)
    | .Closing => ok (conn.State.Closing, false)
    | .LastAck => ok (conn.State.LastAck, false)
    | .TimeWait => ok (conn.State.TimeWait, false)
  if b5 then
    conn.Conn.refresh_cold_mask mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      ({ row1 with
          incarnation := { row1.incarnation with state := s1 },
          reopen := { from_tw := true, prev_max := pm } } : conn.Conn Bf Rn)
  else ok ({ row1 with incarnation := { row1.incarnation with state := s1 } } : conn.Conn Bf Rn)

private theorem recordHandoff_eq (row : conn.Conn Bf Rn) (previousMax : U64) :
    recordHandoff mem row previousMax =
      if TcpLayerStateRead.synReceived row.incarnation.state then
        conn.Conn.refresh_cold_mask mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst
          { row with reopen := { from_tw := true, prev_max := previousMax } }
      else ok row := by
  unfold recordHandoff
  refine (congrArg (fun read => Std.bind read _) (TcpLayerStateRead.state_read row)).trans ?_
  simp only [bind_ok, uncurry_apply_pair]

/-- Only a row that accepted the SYN records the inherited sequence floor. -/
theorem handoff_step_synRecv (row : conn.Conn Bf Rn)
    (state : row.incarnation.state = .SynReceived) (previousMax : U64) :
    recordHandoff mem row previousMax =
      conn.Conn.refresh_cold_mask mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with reopen := { from_tw := true, prev_max := previousMax } } := by
  simp [recordHandoff_eq, TcpLayerStateRead.synReceived, state]

theorem handoff_step_other (row : conn.Conn Bf Rn)
    (state : row.incarnation.state ≠ .SynReceived) (previousMax : U64) :
    recordHandoff mem row previousMax = ok row := by
  have other : TcpLayerStateRead.synReceived row.incarnation.state = false :=
    Bool.eq_false_iff.mpr fun syn => state (TcpLayerStateRead.synReceived_of syn)
  simp [recordHandoff_eq, other]

theorem finish_handoff_of_run {α : Type} (prevMax : Option U64) (row1 : conn.Conn Bf Rn)
    (k : conn.Conn Bf Rn → Result α) (y : α)
    (h : Std.bind (match prevMax with
         | none => ok row1
         | some pm => recordHandoff mem row1 pm) k = ok y) :
    ∃ row2, FinishHandoff mem prevMax row1 row2 ∧ k row2 = ok y := by
  cases prevMax with
  | none =>
    dsimp only at h
    rw [bind_ok] at h
    exact ⟨row1, .none rfl, h⟩
  | some pm =>
    dsimp only at h
    by_cases hst1 : row1.incarnation.state = .SynReceived
    · have step := handoff_step_synRecv mem row1 hst1 pm
      simp only [step] at h
      obtain ⟨row2, refresh, rest⟩ := Library.bind_ok_inv h
      exact ⟨row2, .synRecv pm rfl hst1 refresh, rest⟩
    · have step := handoff_step_other mem row1 hst1 pm
      simp only [step, bind_ok] at h
      exact ⟨row1, .other pm rfl hst1, h⟩

end TcpLayerTakeGeneral
