import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.Base
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin

/-!
# The seated row's receive premises

`SeatedReceive laws c` collects the receive-side premises of
`synRecv_go_procRowOk` (those of `open_tail_shape`, the peer's FIN, SND.UNA
= ISS and no FIN of ours sent), word for word with `c` for the old row;
`seated_receive` proves them for the row a cookie confirmation seats (RFC
4987 §3.6). RCV.NXT is past one cycle (IRS is lifted), the window edge is
at RCV.NXT (the <SYN,ACK> offered window 0), nothing is held early, no FIN
was taken or kept, ISS = SND.UNA at SEG.ACK-1, and no FIN was queued.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.HostCalls (TcpHostConfig)
open TcpLayerTopInv
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieSeatedPremises

variable {M Bf Rn Rw Ow : Type}

/-- The receive premises of `synRecv_go_procRowOk` for the old row `c`. -/
structure SeatedReceive {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (c : conn.Conn Bf Rn) : Prop where
  hlo : 4294967296 ≤ c.recv.next.val
  hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824
  hruns : RunsInv (runsLaw laws) c.early c.recv.next.val
    (min c.recv.edge.val
      (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)))
  hroom : c.recv.edge.val - c.recv.next.val ≤
    ((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val
  hnot : ¬ inBoard (boardOf ((runsLaw laws).view c.early.rows) c.early.len) c.recv.next.val
  hrfin : c.recv.fin = false
  hnoKept : ¬ TcpLayerArrive.KeptFin c
  hui : c.send.una = c.send.iss
  hfin0 : c.send.fin = .None ∨ c.send.fin = .Queued

variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {host : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (TcpProtoSpec.HostForm.Inc Msg)} {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)}
  {at_ : Usize} {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends}
  {peerMss : U16} {peerIsn : U32} {accepted : conn.Conn Bf Rn} {ackOwed : Bool} {seatedRow : conn.Conn Bf Rn}
  {sent : U64}

/-- The seated row meets the receive premises. -/
theorem seated_receive
    (run : Run mem laws config key cookieKey deviceMtu host cs l at_ row eff sg ends peerMss peerIsn accepted ackOwed
      seatedRow sent) :
    SeatedReceive laws (TcpEffect.cookieSynAckSent seatedRow sent eff) := by
  obtain ⟨start, _, _, heq⟩ := run.closed
  rw [heq]
  have acc := run.acceptedFacts
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  obtain ⟨_, _, _, _, _, _, _, _, _, _, a11, a12, _⟩ := acc.facts.liveBounds
  exact
    { hlo := by
        show 4294967296 ≤ accepted.recv.next.val
        omega
      hwnd := by
        show accepted.recv.next.val - accepted.recv.next.val ≤ 1073741824
        omega
      hruns := TcpLayerTopHandshakeArriveListenSyn.runsInv_zero (runsLaw laws) _ _ _ acc.earlyLen
      hroom := by
        show accepted.recv.next.val - accepted.recv.next.val ≤ _
        rw [Nat.sub_self]; exact Nat.zero_le _
      hnot := by
        show ¬ inBoard (boardOf ((runsLaw laws).view accepted.early.rows) accepted.early.len)
          accepted.recv.next.val
        rw [acc.earlyLen]
        simp [inBoard, boardOf]
      hrfin := acc.rfin
      hnoKept := by
        intro kept
        unfold TcpLayerArrive.KeptFin at kept
        obtain ⟨h1, h2⟩ := kept
        have same : (seatRow accepted ackOwed start sent eff).incarnation.recv.edge.val =
            (seatRow accepted ackOwed start sent eff).incarnation.recv.next.val := rfl
        omega
      hui := rfl
      hfin0 := Or.inl acc.fin }

#print axioms seated_receive

end TcpLayerCookieSeatedPremises
