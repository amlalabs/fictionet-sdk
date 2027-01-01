import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Accept.ListenSynAcceptResult
import TcpLayer.Lemmas.Handshake.Listen.Numbered
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynStamps
import TcpLayer.Lemmas.RowsInvPlus.Arrive.LastRecordsAcceptSyn
import TcpLayer.Lemmas.RowsInvPlus.Prepare.SeatStep
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Effect.Conn.ChallengeLimitDefault
import TcpLayer.Lemmas.Cookie.Tag

/-! # The records step of a listener that takes a SYN

`listenSynAccept_numbered`: the listener at `at_` takes the SYN (`ListenSynAcceptAt`), and then the number of its
SYN,ACK is chosen (`seat_syn_iss_step`). It does not ask which lookup chose the listener.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeArriveListenSyn
open TcpLayerTopRowsInvPlus

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArrive

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

/-- The accept, and then the number of its SYN,ACK: the arrival's whole step. -/
theorem listenSynAccept_numbered {s s2 s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl} {at_ : Usize} {row taken seated : conn.Conn Bf Rn}
    {decoded : fictionet_proto_tcp.segment.Decoded}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (selected : SlotSome mem s at_ row) (listens : row.state = .Listen)
    (accepted : ListenSynAcceptAt mem laws config key cookieKey deviceMtu s cs l h now b at_ row decoded s2)
    (numbered : TcpLayerSynNumbered.Numbered mem s2 s' at_ taken seated) :
    ListenSynAcceptResult mem laws config key cookieKey deviceMtu s cs l h now b s' := by
  obtain ⟨es, cs2, rel, atTime, onTime, ⟨reads, rows2, notBefore, due⟩, facts⟩ := accepted
  obtain ⟨old, _, _, _, _, _, _, _, _, _, run, count, other, installed, _, newCs, otherCs, restCs, clean, protoOld,
    logNew, creates, inTime, protoNew, _, usable⟩ := facts
  obtain rfl : taken = _ := by
    obtain ⟨_, _, _, read⟩ := numbered.slot
    exact Option.some.inj (TcpLayerScoreboard.ok_inj (read.symm.trans installed))
  obtain ⟨_, sameId, records⟩ := lastRecords_installed rows selected listens numbered.slot newCs run usable clean
    protoOld logNew creates inTime protoNew rows2
  obtain ⟨rel', _, reads', rows', notBefore', due', kept⟩ := (TcpLayerTopRowsInvPlusPrepare.seat_syn_iss_step rel reads
    rows2 notBefore due numbered.slot (by
      change LastRecords _ _ _ (cs2 (slotRecordId at_ old))
      rw [sameId, newCs]
      exact records)
    numbered.owes numbered.unsent numbered.atClock numbered.run).2 s' numbered.update numbered.reports numbered.advice
  exact ⟨es, rel', atTime, onTime, _, reads', rows', notBefore', due', fun old =>
    kept (recordsInv_accept_syn old rows count other selected listens installed newCs otherCs restCs run usable clean
      protoOld logNew creates inTime protoNew rows2)⟩

end TcpLayerTopRowsInvPlusArrive
