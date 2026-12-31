import TcpLayer.Lemmas.HandshakeStays.HardIcmp
import TcpLayer.Lemmas.Late.HalfOpenStays

/-! # The invariant's reading of a record is one of a record that the code wrote -/

open Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open Aeneas Aeneas.Std fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerLate

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {cookies : Option Cookie.Tag} {nm : Nat}

theorem CodeRead.of_host (logged : OnlyLogged (toHostLog l)) (opened : OpenedLog (toHostLog l))
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs cookies)
    (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (named : nm ∈ names (toHostLog l)) :
    CodeRead (ownConfig (tcpNamedConfigOf config.receive_bytes deviceMtu) nm) key 0 (subLog nm (toHostLog l)) (cs nm)
      (hostStaleOffer (toHostLog l) cs nm) (hostHandedOff (toHostLog l) cs nm) where
  reads := reads.1 _ named
  stays := TcpLayerReceiveGives.stays_of_logged reads logged _
  cleanReopen := rows.reopen_no_syn_data _ named
  cleanListen := rows.listen_start_clean _ named
  openFirst := opened.first _
  passiveFirst := Uniq.passiveFirst_of_hostRules reads.2 _
  noPassiveIcmp := Uniq.activeNoPassiveIcmp_of_hostReads reads named (opened.first _)
  timer := opened.timer _
  text := opened.text _
  quoted z inside q t last unsent := by
    obtain ⟨⟨e, flight⟩, -⟩ := TcpLayerHandshakeStays.quoted_of_hardIcmp reads named inside last (rows.listen_start_clean _ named)
    simp [IcmpError.seqInFlight, SendStream.iss_none_of_ourSyns_nil q unsent] at flight

end TcpLayerLate
