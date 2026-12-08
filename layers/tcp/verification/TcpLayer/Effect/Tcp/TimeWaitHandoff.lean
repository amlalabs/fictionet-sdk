import Library
import FictionetLayerTcp.Groups.Tcp_listen_syn_would_owe_reset
import TcpLayer.Effect.Arrive.Has

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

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
        | none => ok (.Ok (false, none))
        | some previous =>
          match previous.incarnation.state with
          | .TimeWait =>
            let selected ← Tcp.find_for_with true mem host net source destination
            match selected with
            | none => ok (.Ok (previous.settings.offer_timestamps, none))
            | some listener =>
              let row ← rows.row host.rows listener
              match row with
              | none => ok (.Ok (previous.settings.offer_timestamps, none))
              | some next =>
                let offers := next.settings.offer_timestamps
                let fresh ← arrive.Conn.may_hand_off_time_wait
                  mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
                  previous seg offers
                if fresh then
                  let refuse ← Tcp.listen_syn_would_owe_reset_with_mtu mem host listener seg mss net mtu
                  if refuse then ok (.Err ()) else ok (.Ok (offers, some listener))
                else ok (.Ok (offers, none))
          | _ => ok (.Ok (previous.settings.offer_timestamps, none))
      else ok (.Ok (false, none))) := by
  unfold Tcp.time_wait_handoff
  rw [TcpLayerHas.has_eq, bind_ok]
  split
  · apply congrArg (fun next => Std.bind _ next)
    funext old
    cases old with
    | none => rfl
    | some previous =>
      cases state : previous.incarnation.state <;> simp only [state, bind_ok, Bool.false_eq_true, ↓reduceIte]
      have same : { previous with incarnation.state := .TimeWait } = previous := by rw [← state]
      rw [same]
  · rfl

end TcpEffect
