import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Predicted
import TcpLayer.Lemmas.Data.General.Predicted.Fall
import TcpLayer.Lemmas.Data.General.Predicted.General
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.ArriveOpenGeneral
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGo

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralPredictedStep

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopDataGeneralPredictedFall TcpLayerTopDataGeneralPredicted
  TcpLayerTopDataGeneralPredictedGeneral

section

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! # `arrive_open` on an open row is the general path (`TcpLayerTopDataGeneralPredictedStep`)

`Conn::arrive_open_with` (crates/layers/tcp/src/arrive.rs) hands a segment with no
SACK blocks to take and no CE mark to honor to `Conn::arrive_open`, which
either takes one of its two header-predicted branches or falls through to
`arrive_open_general`, that is `arrive_open_general_with` with no SACK blocks
and no CE mark.

* `arrive_open_general_of_env`: on an open row (`OpenEnv`) whose SYN is
  acknowledged when ESTABLISHED (SND.UNA ≠ ISS, `syn_acked_of_rows` from
  `RowsInv.syn_una_iss_sync`) and a segment of at most 65535 octets of text (`SegRel.text_le`), whatever `arrive_open`
  answers, `arrive_open_general_with` with no SACK blocks and no CE mark
  answers the same reply and the same row. The header-predicted branches
  (`PredData`, `PredAck`) by `arrive_open_predicted_data_eq_general` and
  `arrive_open_predicted_ack_eq_general`; every other segment by
  `arrive_open_fall`. Every fact about the general path's run, whatever
  its ACK check answers, is then a fact about `arrive_open`'s run.
* `route_plain`: the `hroute` premise of
  `TcpLayerTopDataGeneralGoHost.take_general_go_row` (no SACK blocks, no CE
  mark) for every segment `arrive_open_with` hands to `arrive_open`.
* `arrive_open_predicted_go`: on the header-predicted branches the reply is
  `None` and the general path's ACK check answers `Go`.
* `open_go_step`: the row-level half of the general path (`GoStep`) for a row
  that `arrive_open` ran on, given the ACK check answered `Go`.
* `open_go_step_predicted`: the same for the header-predicted branches, which
  need no separate ACK-check fact.
-/

/-- On an open row, `arrive_open` answers what `arrive_open_general_with` with no
SACK blocks and no CE mark answers. -/
theorem arrive_open_general_of_env
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    (c x : conn.Conn B E) (r : arrive.Reply) (seg : arrive.Seg) (bytes : Slice U8)
    (henv : OpenEnv deviceMtu lwB lwE c a p rs)
    (hsyn : c.state = .Established → c.send.una ≠ c.send.iss) (htxt : seg.text.val ≤ 65535)
    (h : arrive.Conn.arrive_open iR iM eR eM c seg bytes = ok (r, x)) :
    arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes
      (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 false = ok (r, x) := by
  rw [← TcpEffect.arrive_open_general_eq]
  by_cases hD : ∃ w rm, PredData iR iM eR eM c seg w rm
  · obtain ⟨w, rm, hd⟩ := hD
    obtain ⟨hr, -, hg⟩ := arrive_open_predicted_data_eq_general iR iM eR eM c x r seg bytes w rm
      henv.next_lo henv.next_lim henv.wnd_le henv.iss_lo
      (Nat.lt_of_le_of_ne henv.iss_le_una fun same => hsyn hd.head.state (UScalar.eq_of_val_eq same.symm)) henv.una_le_max
      henv.max_lim henv.send_shift hd.head.state hd.head.flags hd.head.seq hd.head.early
      hd.head.fin hd.head.idle hd.head.keep_alive hd.head.snd_wnd hd.head.seg_wnd hd.head.stamps hd.head.paws
      hd.text hd.ack hd.window hd.text_le_window hd.room hd.text_le_room htxt h
    rw [hr]; exact hg
  · by_cases hA : ∃ ack, PredAck iR iM eR eM c seg ack
    · obtain ⟨ack, ha⟩ := hA
      obtain ⟨hr, -, hg⟩ := arrive_open_predicted_ack_eq_general iR iM eR eM c x r seg bytes ack
        henv.next_lo henv.next_lim henv.wnd_le henv.iss_lo henv.iss_le_una henv.una_le_max
        henv.max_lim henv.send_shift ha.head.state (hsyn ha.head.state) ha.head.flags
        ha.head.seq ha.head.early
        ha.head.fin ha.head.idle ha.head.keep_alive ha.head.snd_wnd ha.head.seg_wnd ha.head.stamps ha.head.paws
        ha.no_text ha.lift ha.advances ha.within h
      rw [hr]; exact hg
    · exact arrive_open_fall iR iM eR eM c x r seg bytes (fun w rm hd => hD ⟨w, rm, hd⟩)
        (fun ack ha => hA ⟨ack, ha⟩) h

end

variable {M Bf Rn Rw Ow : Type}

/-- An ESTABLISHED row of the host has its SYN acknowledged: SND.UNA ≠ ISS
(`RowsInv.syn_una_iss_sync`). -/
theorem syn_acked_of_rows {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c : conn.Conn Bf Rn}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c) :
    c.state = .Established → c.send.una ≠ c.send.iss := by
  intro hst e
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have h := (hRows.syn_una_iss_sync at_ c hslot hft).2 e
  rw [hst] at h
  rcases h with h | h | h | h <;> cases h

end TcpLayerTopDataGeneralPredictedStep

#print axioms TcpLayerTopDataGeneralPredictedStep.arrive_open_general_of_env
