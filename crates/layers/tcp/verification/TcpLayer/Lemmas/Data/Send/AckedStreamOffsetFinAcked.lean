import TcpLayer.Lemmas.Data.Send.SendDataIwKept

/-! # The acknowledged stream offset once our FIN is acknowledged

The sibling of `TcpLayerTopDataSend.ackedStreamOffset_eq_of_noFin` and
`ackedStreamOffset_eq_of_finSent` for a row whose FIN is acknowledged: the
send buffer is empty, SND.UNA = SND.MAX = the FIN's position + 1, and the
log's acknowledged stream offset counts every octet after the SYN, the FIN
included: SND.UNA - ISS - 1. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataSend

/-- **The acknowledged stream offset of a record whose row's FIN is acknowledged**:
SND.UNA - ISS - 1. -/
theorem ackedStreamOffset_eq_of_finAcked {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {last : Inc Msg} {net : Network}
    {offer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig
      last.agreed (entries last.log) last.start.isReopened offer handedOff cookie)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row last)
    (hft : HasFourTuple row.state) {at' : U64} (hfin : row.send.fin = .Sent at')
    (hacked : at'.val < row.send.una.val)
    (hiss_lt : row.send.iss.val < row.send.una.val)
    (hempty : row.send_buffer.len.val = 0)
    (hmax_le : row.send.max.val ≤ textStart row + row.send_buffer.len.val)
    (huna_le : row.send.una.val ≤ row.send.max.val) :
    ackedStreamOffset last.agreed last.proto = row.send.una.val - (row.send.iss.val + 1) := by
  have hofin : ourFinSeq last.proto = some (UInt32.ofNat at'.val) := (hm.fin_sent_iff hft).1 at' hfin
  have hts : textStart row = row.send.una.val := by unfold textStart; omega
  have hwr := hm.written_eq hft
  rw [Nat.max_eq_left (by omega : textStart row ≤ row.send.max.val)] at hwr
  have hsb : (sendStream (entries last.log)).length =
      textStart row - (row.send.iss.val + 1) - 1 + row.send_buffer.len.val := by
    have h0 := (hm.send_buf_bytes hft).1
    rw [hfin] at h0
    simpa only [hacked, ↓reduceIte] using h0
  have hwr_eq : written (entries last.log) = (sendStream (entries last.log)).length := rfl
  have hlp : proj (entries last.log) = last.proto := rfl
  obtain ⟨hs_iss, hs_una, hs_nxt, hs_acked, -⟩ := hm.snd_sync hft (by omega)
  rcases seqState_ackedStreamOffset (entries last.log) htr.1 htr.events_ok with
    ⟨hiss0, -, -, -⟩ | ⟨s, U, hsi, hi, hU⟩
  · rw [hlp] at hiss0
    rw [hiss0] at hs_iss
    cases hs_iss
  · rw [hlp] at hi hU
    have hnxt_eq : (sndState last.agreed last.proto).nxt =
        s + UInt32.ofNat (1 + sentNew last.agreed (entries last.log) + 1) := by
      have := hi.nxt; rw [hofin] at this; simpa using this
    have huLe : U ≤ 1 + sentNew last.agreed (entries last.log) + 1 := by
      have := hi.uLe; rw [hofin] at this; simpa using this
    have hspan := hi.span
    have hdiff_sub : ((sndState last.agreed last.proto).nxt -
        (sndState last.agreed last.proto).una).toNat =
        1 + sentNew last.agreed (entries last.log) + 1 - U := by
      rw [hnxt_eq, hi.una]
      exact TcpProtoSpec.SendStream.sub_pos_le s huLe (by omega)
    have hdiff_row : ((sndState last.agreed last.proto).nxt -
        (sndState last.agreed last.proto).una).toNat = row.send.max.val - row.send.una.val := by
      rw [hs_nxt, hs_una, UInt32.toNat_sub, TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32]
      have h1 : row.send.max.val % 4294967296 =
          (row.send.una.val + (row.send.max.val - row.send.una.val)) % 4294967296 := by
        congr 1; omega
      omega
    -- SND.UNA = ISS + U in sequence space, so with SND.UNA = ISS + 1 the count U is 1.
    have hUmod : (row.send.iss.val + U) % 4294967296 = row.send.una.val % 4294967296 := by
      rw [hlp, hs_iss] at hsi
      obtain rfl := (Option.some.inj hsi)
      have h1 := hi.una
      rw [hs_una] at h1
      have h2 := congrArg UInt32.toNat h1
      rw [UInt32.toNat_add, TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32,
        TcpLayerArrive.ofNat32] at h2
      omega
    have hU_val : U = row.send.una.val - row.send.iss.val := by omega
    have hsyn : (sndState last.agreed last.proto).synAcked = true := by
      rw [hs_acked]; exact decide_eq_true (by omega)
    rw [hsyn] at hU
    simp only [↓reduceIte] at hU
    omega

end TcpLayerTopDataSend
