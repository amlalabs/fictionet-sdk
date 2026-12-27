import TcpLayer.Lemmas.OpenGo.Facts
import TcpLayer.Lemmas.Row.Recovery.Ack.AdvEnterSyncs
import TcpLayer.Lemmas.Row.Recovery.Ack.SameAckSackEntryLog

/-! # No loss is logged by an arrival that leaves the row outside fast recovery -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopDataGeneralGo (ProcOut)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopInv
open TcpLayerTopOpenGoFacts
open TcpLayerTopRowRecovery TcpLayerTopRowRecoveryAck

set_option autoImplicit false

namespace TcpLayerTopOpenGoRowRecords

theorem go_no_loss {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
    {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {t : Nat}
    {at_ : Usize} {c c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc inc' : Inc Msg} {x : Rx}
    {m : RecvMore} {rest : List (CallsEv Msg)} {urg : Option Nat} {es : List (Entry Msg)}
    (hout : ProcOut mem laws config key cookieKey deviceMtu s' cs l t at_ c c' init inc x m rest inc'
      urg)
    (hlog : entries inc'.log = entries inc.log ++ .received x m :: es)
    (hes : ∀ e ∈ es, ReactEntry e) (slow : c'.congestion.recovery ≠ .Fast) :
    ∀ e ∈ es, ∀ t y, e ≠ .lossDetected t y := by
  rintro _ member t y rfl
  obtain ⟨_, _, matched⟩ := go_matched hout
  obtain ⟨_, records⟩ := go_cong_records hout
  have none := noEp_of_cong matched (go_four hout) records fun _ => slow
  have some := lossEpisode_isSome_of_lossDetected inc'.agreed (entries inc.log ++ [.received x m]) es
    (fun e member => reaction_of_react (hes e member)) ⟨t, y, member⟩
  rw [← List.append_cons, ← hlog, none] at some
  cases some

end TcpLayerTopOpenGoRowRecords
