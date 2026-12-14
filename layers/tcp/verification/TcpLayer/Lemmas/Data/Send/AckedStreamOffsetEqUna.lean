import TcpLayer.Lemmas.Data.Send.AckedStreamOffsetFinAcked

/-! # The acknowledged stream offset of a record: SND.UNA - ISS - 1

`ackedStreamOffset_eq_una`: the log's acknowledged stream offset is SND.UNA - ISS - 1 (0 while
SND.UNA = ISS), our FIN unsent, in flight or acknowledged. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataSend

/-- **The acknowledged stream offset is SND.UNA - ISS - 1**, or 0 while SND.UNA = ISS
(`ackedStreamOffset_eq_of_noFin`,
`ackedStreamOffset_eq_of_finSent`,
`ackedStreamOffset_zero_of_synAcked_false`). With our FIN acknowledged
the queue is empty, SND.MAX = SND.UNA, and the log has sent ISS + 1 + octets + FIN with all of
it acknowledged (`HasIss`), so the offset counts the octets and the FIN. -/
theorem ackedStreamOffset_eq_una {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {net : Network}
    {offer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened offer handedOff cookie)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hiss_max : row.send.iss.val < row.send.max.val)
    (hiss_una : row.send.iss.val ≤ row.send.una.val)
    (huna_max : row.send.una.val ≤ row.send.max.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hsmb : row.send.max.val ≤ textStart row + row.send_buffer.len.val +
      (match row.send.fin with | .Sent at' => if row.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hfinpos : ∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
      (row.send.una.val ≤ at'.val → at'.val = textStart row + row.send_buffer.len.val) ∧
      (at'.val < row.send.una.val → row.send_buffer.len.val = 0))
    (hfin_lt : ∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
      row.send.una.val ≤ at'.val → at'.val < row.send.max.val) :
    ackedStreamOffset inc.agreed inc.proto = row.send.una.val - (row.send.iss.val + 1) := by
  have hss := hm.snd_sync hft hiss_max
  dsimp only at hss
  by_cases hiu : row.send.iss.val < row.send.una.val
  · have hts : textStart row = row.send.una.val := by unfold textStart; omega
    cases hf : row.send.fin with
    | None =>
      have h := ackedStreamOffset_eq_of_noFin lwB lwE htr hm.butKarn hft (Or.inl hf)
        hiss_una huna_max hdiff (by rw [hf] at hsmb; simpa using hsmb)
      rwa [hts] at h
    | Queued =>
      have h := ackedStreamOffset_eq_of_noFin lwB lwE htr hm.butKarn hft (Or.inr hf)
        hiss_una huna_max hdiff (by rw [hf] at hsmb; simpa using hsmb)
      rwa [hts] at h
    | Sent at' =>
      by_cases hua : row.send.una.val ≤ at'.val
      · have hat := (hfinpos at' hf).1 hua
        have hlt := hfin_lt at' hf hua
        rw [hf] at hsmb
        simp only [hua, ↓reduceIte] at hsmb
        exact ackedStreamOffset_eq_of_finSent lwB lwE htr hm
          hft hf hiu hua hat (by omega) hdiff
      · -- our FIN is acknowledged
        rw [hf] at hsmb
        simp only [hua, ↓reduceIte, Nat.add_zero] at hsmb
        exact ackedStreamOffset_eq_of_finAcked lwB lwE htr hm hft hf
          (by omega) hiu ((hfinpos at' hf).2 (by omega)) hsmb huna_max
  · have hsa0 : (sndState inc.agreed inc.proto).synAcked = false := by
      rw [hss.2.2.2.1]
      exact decide_eq_false hiu
    have h0 := ackedStreamOffset_zero_of_synAcked_false (entries inc.log)
      htr.1 htr.events_ok hsa0
    change ackedStreamOffset inc.agreed inc.proto = 0 at h0
    rw [h0]
    omega

end TcpLayerTopDataSend
