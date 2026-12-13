import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Cookie.Tag

/-! # The ISS of a row that holds a TIME-WAIT hand-off's sequence floor

`arrive_process_step_rel` asks, of the row before a processed arrival, that a
row holding an inherited sequence floor (`reopen.from_tw`) has issued its ISS
(`handoffIssued`). It is not a clause of the row invariant: the recipient of a
hand-off holds the floor from the hand-off on and chooses its ISS when its
<SYN,ACK> is pulled (native `seat_syn_iss`), so between the two the floor is
held with no ISS issued. A processed arrival is not in that gap, for one of
two reasons proved here from the row invariant:

* `iss_issued_of_sent`: the row has sent its SYN (`ISS < SND.MAX`);
* `iss_issued_of_synReceived_ack`: a SYN-RECEIVED row took an ACK past
  SND.UNA within SND.MAX, so its SYN was sent;
* `handoffIssued_of_state`: only a SYN-RECEIVED row holds the floor
  (`RowsInv.reopen_saved_sync`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralProcHost

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- A row past its first SYN (`ISS < SND.MAX`) has issued the ISS of its record. -/
theorem iss_issued_of_sent
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (sent : row.send.iss.val < row.send.max.val) :
    (sndState inc.agreed inc.proto).iss ≠ none := by
  have issued := (hm.snd_sync hft sent).1
  rw [issued]
  exact Option.some_ne_none _

/-- A SYN-RECEIVED row that takes an ACK past SND.UNA and within SND.MAX has
issued its ISS: SND.UNA is the ISS there (`RowsInv.syn_una_iss_sync`), so the
SYN the ACK covers was sent. -/
theorem iss_issued_of_synReceived_ack
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg} {nm : Nat} {ack : U64}
    (hslot : SlotSome mem s i row) (hsr : row.state = .SynReceived)
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (past : row.send.una.val < ack.val) (within : ack.val ≤ row.send.max.val) :
    (sndState inc.agreed inc.proto).iss ≠ none := by
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have una : row.send.una = row.send.iss := (hRows.syn_una_iss_sync i row hslot hft).1 (Or.inr hsr)
  refine iss_issued_of_sent hm hft ?_
  rw [← una]
  omega

/-- The `handoffIssued` premise of `arrive_process_step_rel` from the row's state:
a row out of SYN-RECEIVED holds no inherited floor (`RowsInv.reopen_saved_sync`). -/
theorem handoffIssued_of_state
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    {i : Usize} {row : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    (hslot : SlotSome mem s i row) (hft : HasFourTuple row.state)
    (hcs : cs (slotRecordId i row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc)
    (issued : row.state ≠ .SynReceived ∨
      (row.reopen.from_tw = true → (sndState inc.agreed inc.proto).iss ≠ none)) :
    row.reopen.from_tw = true → (sndState inc.agreed inc.proto).iss ≠ none := by
  intro inherited
  have active : ActiveRowInc deviceMtu mem laws s cs l i row inc :=
    ⟨hslot, fun closed => by rw [closed] at hft; exact hft, by rw [hcs]; simp, hm⟩
  rcases issued with notSynReceived | earlier
  · exact (notSynReceived (hRows.reopen_saved_sync i row inc active inherited).1).elim
  · exact earlier inherited

end TcpLayerTopDataGeneralProcHost
