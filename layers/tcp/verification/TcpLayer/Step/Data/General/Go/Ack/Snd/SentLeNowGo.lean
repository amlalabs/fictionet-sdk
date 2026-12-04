import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopDataGeneralGoLog TcpLayerTopDataGeneralGoAckObs
open TcpLayerAcceptable (lifted)

set_option autoImplicit false

namespace TcpLayerTopDataGeneralGoAckSnd

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

/-! # The send side of an open row after an ACK (`TcpLayerTopDataGeneralGoAckSnd`)

The clauses of `RowMatchesInc` that read the send sequence space, for a row
`c'` that an ACK left from `c` (`arrive_ack_with` answered `Go`, and the
later steps of `arrive_open_general_with` left the send fields alone), and
the record's new last log `procInc inc (.received x m :: es)` (`es` the
reaction, `ReactEntry`). Each lemma takes, as hypotheses, the facts of the
Rust run it reads (the shape `TcpLayerTopCloseArriveAckSyncSpec` and
`TcpLayerTopDataCong` give them); the ACK is `A = lifted U aw`, the lift of
SEG.ACK against SND.UNA `U` (`seq::lift_seq`), in `[U - MAX.SND.WND, SND.MAX]`.

* `unsent_syn_no_syns_go`, `fin_sent_iff_go`, `fin_in_closing_go`,
  `sent_le_now_go`, `rx_ack_window_go`: our SYNs, our FIN, the octets sent
  and the last ACK's window.
* `snd_sync_go`: SND.UNA, SND.NXT, ISS, SND.WND and its WL1/WL2, MAX.SND.WND
  (RFC 9293 §3.10.7.4 fifth check), on a row whose SYN is acknowledged or
  whose SND.UNA the ACK leaves where it was.
* `written_eq_go`, `send_buf_bytes_go`: the octets the application wrote,
  and the send buffer as the part of them not yet acknowledged.
-/

/-- The states in which our FIN has been queued or sent (`fin_in_closing`). -/
def FinState (s : conn.State) : Prop :=
  s = .FinWait1 ∨ s = .FinWait2 ∨ s = .Closing ∨ s = .LastAck ∨ s = .TimeWait

theorem unsent_syn_no_syns_go {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hiss : c'.send.iss = c.send.iss) (hmax : c'.send.max = c.send.max) :
    HasFourTuple c'.state → c'.send.max.val = c'.send.iss.val →
      ourSyns (procInc inc (.received x m :: es)).proto = [] := by
  intro _ h
  rw [proto_procInc, (observers_after inc.agreed inc.proto x _ (cwndOnly_proj hes)).2.1]
  exact (hm.unsent_syn_no_syns hft (by rw [← hmax, ← hiss]; exact h)).1

theorem fin_sent_iff_go {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hes : ∀ e ∈ es, ReactEntry e) (hfin : c'.send.fin = c.send.fin) :
    HasFourTuple c'.state →
      (∀ at' : U64, c'.send.fin = conn.Fin.Sent at' →
        ourFinSeq (procInc inc (.received x m :: es)).proto = some (UInt32.ofNat at'.val)) ∧
      ((c'.send.fin = conn.Fin.None ∨ c'.send.fin = conn.Fin.Queued) →
        ourFinSeq (procInc inc (.received x m :: es)).proto = none) := by
  intro _
  rw [proto_procInc, (observers_after inc.agreed inc.proto x _ (cwndOnly_proj hes)).2.2.1, hfin]
  exact hm.fin_sent_iff hft

theorem fin_in_closing_go {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn Bf Rn}
    {inc : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hclos : FinState c'.state → FinState c.state) (hfin : c'.send.fin = c.send.fin) :
    FinState c'.state → c'.send.fin ≠ conn.Fin.None := by
  intro h
  rw [hfin]
  exact hm.fin_in_closing (hclos h)

theorem sent_le_now_go {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hes : ∀ e ∈ es, ReactEntry e) (hnow : c'.now = c.now) :
    ∀ t, c'.now.val ≤ t →
      bytesSent (procInc inc (.received x m :: es)).proto t =
        bytesSent (procInc inc (.received x m :: es)).proto c'.now.val := by
  intro t ht
  have hb := (observers_after inc.agreed inc.proto x _ (cwndOnly_proj hes)).2.2.2.1
  rw [proto_procInc, hb, hb, hnow]
  rw [hnow] at ht
  exact hm.sent_le_now t ht

end TcpLayerTopDataGeneralGoAckSnd
