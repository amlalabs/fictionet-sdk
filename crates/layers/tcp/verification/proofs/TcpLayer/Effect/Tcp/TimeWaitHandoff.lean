import Library
import TcpLayer.Effect.Tcp.ListenSynWouldOweReset
import TcpLayer.Effect.Arrive.Has

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The ordinary receive path supplies a zero device MTU override. -/
theorem listen_syn_would_owe_reset_with_zero_mtu {M B E R O : Type}
    (mem : memory.Memory M B E R O) (host : Tcp M B E R O) (slot : Usize)
    (seg : arrive.Seg) (mss : Option U16) (net : fictionet_proto_tcp.segment.Network)
    {refused : Bool} (decision : TcpEffect.synResetWithoutDevice mem host slot seg mss = ok refused) :
    Tcp.syn_would_owe_reset mem host slot seg mss net 0#u32 = ok refused := by
  rw [syn_would_owe_reset_at_zero, decision]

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
        | none => ok (false, none)
        | some previous =>
          match previous.incarnation.state with
          | .TimeWait =>
            let selected ← Tcp.find_for_with true mem host net source destination
            match selected with
            | none => ok (previous.settings.offer_timestamps, none)
            | some listener =>
              let row ← rows.row host.rows listener
              match row with
              | none => ok (previous.settings.offer_timestamps, none)
              | some next =>
                let offers := next.settings.offer_timestamps
                let fresh ← arrive.Conn.may_hand_off_time_wait
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                  previous seg offers
                if fresh then
                  let refuse ← Tcp.syn_would_owe_reset mem host listener seg mss net mtu
                  if refuse then ok (offers, none) else ok (offers, some listener)
                else ok (offers, none)
          | _ => ok (previous.settings.offer_timestamps, none)
      else ok (false, none)) := by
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
      ok (rowSynOffer row seg, none) := by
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
    {seg : arrive.Seg} {mtu : U32} {previous next : conn.Conn B E} {blocked : Bool}
    (syn : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (donorRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows donor = ok (some previous))
    (donorState : previous.incarnation.state = .TimeWait)
    (findListener : Tcp.find_for_with true mem host net decoded.fields.source_port
      decoded.fields.destination_port = ok (some listener))
    (listenerRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows listener = ok (some next))
    (fresh : arrive.Conn.may_hand_off_time_wait mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst previous seg next.settings.offer_timestamps = ok true)
    (sendRoom : Tcp.syn_would_owe_reset mem host listener seg decoded.options.mss net mtu =
      ok blocked) :
    Tcp.time_wait_handoff mem host donor net decoded.fields.source_port decoded.fields.destination_port
      seg decoded.options.mss mtu =
      (if blocked then ok (next.settings.offer_timestamps, none)
        else ok (next.settings.offer_timestamps, some listener)) := by
  rw [time_wait_handoff_eq]
  simp only [syn, ↓reduceIte, donorRead, bind_ok, donorState, findListener, listenerRead, fresh, sendRoom]

/-- A successful handoff reads the actual listener, its Timestamp offer,
the donor's freshness decision, and the accepting send-room check. -/
theorem time_wait_handoff_selected {M B E R O : Type}
    (mem : memory.Memory M B E R O) {host : Tcp M B E R O} {donor listener : Usize}
    {net : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {mtu : U32} {previous : conn.Conn B E} {offers : Bool}
    (donorRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows donor = ok (some previous))
    (donorState : previous.incarnation.state = .TimeWait)
    (accepted : Tcp.time_wait_handoff mem host donor net decoded.fields.source_port
      decoded.fields.destination_port seg decoded.options.mss mtu = ok (offers, some listener)) :
    ∃ next,
      Tcp.find_for_with true mem host net decoded.fields.source_port
        decoded.fields.destination_port = ok (some listener) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows listener = ok (some next) ∧
      next.settings.offer_timestamps = offers ∧
      arrive.Conn.may_hand_off_time_wait mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst previous seg offers = ok true ∧
      Tcp.syn_would_owe_reset mem host listener seg decoded.options.mss net mtu = ok false := by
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
            have chosen := Result.ok_injective branch
            obtain ⟨offer, same⟩ := Prod.mk.inj chosen
            obtain rfl := Option.some.inj same
            exact ⟨next, lookup, read, offer, offer ▸ fresh, room⟩
  · simp at accepted

end TcpEffect
