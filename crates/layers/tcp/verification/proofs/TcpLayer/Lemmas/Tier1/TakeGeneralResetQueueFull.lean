import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Cookie.NoKeyTactic
import TcpLayer.Lemmas.Cookie.ConfirmQuietOf

/-! # A full reply ring leaves a selected row's offer untaken

Moved out of `SynSentSynWouldOweResetSpec` (which the row invariant imports)
so that its `noKey` premise can read the relation (`cookie_none`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
set_option autoImplicit false

namespace TcpLayerTier1

variable {M Bf Rn Rw Ow : Type}

/-- With a full reply ring, a reset owed by either guard leaves this offer
untaken after the selected row's timer step. -/
theorem take_general_reset_queue_full {mtu : U32}
    (mem : memory.Memory M Bf Rn Rw Ow) (tcp start stepped : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns)
    (traffic : U8) (now effective : U64) (slot : Usize)
    (d : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (ring : Slice Owed)
    (clock : Tcp.step_clock mem tcp now = ok (effective, start))
    (decode : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d))
    (segment : arrive.seg_of d (Slice.len bytes) = ok sg)
    (admitted : syn_ignored sg.flags sy net = ok false)
    (find : Tcp.find_for mem start net d.fields.source_port d.fields.destination_port = ok (some slot))
    (tick : Tcp.tick_row_for_take mem start slot effective = ok (false, stepped))
    (offers : Bool) (listener : Option Usize)
    (handoff : Tcp.time_wait_handoff mem stepped slot net d.fields.source_port
      d.fields.destination_port sg d.options.mss mtu = ok (offers, listener))
    (readRing : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref stepped.owed = ok ring)
    (full : stepped.owed_len = Slice.len ring)
    (legacy : Bool) (readLegacy : Tcp.row_would_owe_reset mem stepped (TcpLayerTakeGeneral.handoffSlot listener slot) sg = ok legacy)
    (cold : legacy = false → Tcp.syn_would_owe_reset mem stepped
      (TcpLayerTakeGeneral.handoffSlot listener slot) sg d.options.mss net mtu = ok true)
    {row : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row stepped.rows slot = ok (some row))
    (quiet : TcpLayerCookieQuiet.ConfirmQuiet tcp row sg := by confirm_quiet) :
    TcpEffect.takeGeneral mem tcp net bytes sy traffic now mtu = ok (.Untaken, stepped) := by
  refine TcpLayerTakeGeneral.of_run mem (.kept clock decode segment admitted
    (.row find tick (TcpLayerCookieQuiet.open_cookie_listener_quiet mem read
      (quiet.after_tick mem clock tick)) ?_))
  cases legacy with
  | true => exact .refused handoff readRing full readLegacy
  | false => exact .refusedSyn handoff readRing full readLegacy (cold rfl)


#print axioms take_general_reset_queue_full

end TcpLayerTier1
