import TcpLayer.Lemmas.Handshake.Cookie.Seated.Env.Base
import TcpLayer.Lemmas.Handshake.Conn.Ops.StartSendingCount

/-!
# The seated row's slot well-formedness

`seated_slotWf`: the row a cookie confirmation seats (RFC 4987 §3.6,
`open_cookie_listener`) meets `RowSlotWf` for a record whose last log
`inc'` it matches. As for the ordinary LISTEN <SYN> receipt
(`accepted_syn_row_frame`), the accepted row's facts give the buffers, run
tables, settings bounds and the cleared flight table; the four-tuple bounds
are `Accepted.seatConnected` (ISS = SND.UNA = SEG.ACK-1 lifted, SND.NXT =
SND.MAX = ISS + 1, window edge at RCV.NXT); the generation is the
listener's, positive by its slot well-formedness.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieSeatedPremises

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {host : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {at_ : Usize} {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends}
  {peerMss : U16} {peerIsn : U32} {accepted : conn.Conn Bf Rn} {ackOwed : Bool} {seatedRow : conn.Conn Bf Rn}
  {sent : U64}

/-- The seated row's slot well-formedness with any `matched` that holds, its
generation (the listener's) positive. -/
theorem seated_slotWfWith
    (run : Run mem laws config key cookieKey deviceMtu host cs l at_ row eff sg ends peerMss peerIsn accepted ackOwed
      seatedRow sent)
    {matched : Prop}
    (hm : (TcpEffect.cookieSynAckSent seatedRow sent eff).generation.val > 0 → matched) :
    RowSlotWfWith laws (config.places (slotRecordId at_ row)) matched (TcpEffect.cookieSynAckSent seatedRow sent eff) ∧
      (TcpEffect.cookieSynAckSent seatedRow sent eff).generation.val > 0 := by
  obtain ⟨start, hstart, hsent, heq⟩ := run.closed
  rw [heq] at hm ⊢
  have acc := run.acceptedFacts
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hwf := run.rows.slot_wf at_ row run.slot
  obtain ⟨_, _, _, _, genPos⟩ := hwf.listener run.listening
  have st : (seatRow accepted ackOwed start sent eff).state = .SynReceived := acc.facts.state
  have hset : (seatRow accepted ackOwed start sent eff).settings = row.settings := acc.settings
  have gen : (seatRow accepted ackOwed start sent eff).generation = row.generation :=
    acc.facts.generation
  have genPos' : (seatRow accepted ackOwed start sent eff).generation.val > 0 := by
    rw [gen]; exact genPos
  refine ⟨⟨acc.facts.recvRing.sized, acc.facts.sendRing.sized, acc.facts.receiveCapacity, acc.facts.sendCapacity,
    acc.facts.stored,
    TcpLayerTopHandshakeArriveListenSyn.runsInv_zero (runsLaw laws) _ _ _ acc.sackedLen,
    TcpLayerTopHandshakeArriveListenSyn.runsInv_zero (runsLaw laws) _ _ _ acc.earlyLen,
    acc.facts.ackDelay, acc.facts.challengeBound, acc.facts.keepAliveBound,
    acc.facts.userTimeoutBound, ?_, ?_, acc.facts.idlePolicy, ?_, ?_, ?_, ?_, ?_, ?_,
    fun put => nomatch acc.firstHandoff.symm.trans put⟩, genPos'⟩
  · rw [hset]; exact hwf.keep_alive_intvl_ms_ok
  · rw [hset]; exact hwf.keep_alive_probes_ok
  · intro h; rw [st] at h; cases h
  · intro h; rw [st] at h; cases h
  · intro _
    exact acc.seatConnected (by omega) (by omega) hsent (hm genPos')
  · exact (FlightSlotWf.of_cleared (runsLaw laws) _ _ _ _ _).of_eq acc.flight
  · have counted := TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_none_counted run.accept
    exact fun _ => counted
  · exact .of_four (by rw [st]; trivial)

/-- The seated row has the memory of the listener's row. -/
theorem seated_places
    (run : Run mem laws config key cookieKey deviceMtu host cs l at_ row eff sg ends peerMss peerIsn accepted ackOwed
      seatedRow sent) :
    TcpLayerTopStart.placesOf laws (TcpEffect.cookieSynAckSent seatedRow sent eff) = TcpLayerTopStart.placesOf laws row := by
  have state : (TcpEffect.cookieSynAckSent seatedRow sent eff).state = .SynReceived := by
    obtain ⟨_, _, _, shape⟩ := run.closed
    rw [shape]
    exact run.acceptedFacts.facts.state
  exact ((seated_slotWfWith run (matched := True) fun _ => trivial).1.stored.held (LetGo.not_of_state state)).trans
    ((run.rows.slot_wf at_ row run.slot).stored.held (LetGo.not_of_state run.listening)).symm

/-- The seated row's slot well-formedness, for a record whose last log `inc'`
it matches against the call log `l'`. -/
theorem seated_slotWf
    (run : Run mem laws config key cookieKey deviceMtu host cs l at_ row eff sg ends peerMss peerIsn accepted ackOwed
      seatedRow sent)
    {l' : List (CallsEv Msg)} {nm : Nat} {inc' : Inc Msg}
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l' nm
      (TcpEffect.cookieSynAckSent seatedRow sent eff) inc') :
    RowSlotWf deviceMtu laws (config.places (slotRecordId at_ row)) (some inc') l' nm (TcpEffect.cookieSynAckSent seatedRow sent eff) :=
  (seated_slotWfWith run fun gen => ⟨inc', rfl, hm, gen⟩).1

#print axioms seated_slotWfWith
#print axioms seated_slotWf

end TcpLayerCookieSeatedPremises
