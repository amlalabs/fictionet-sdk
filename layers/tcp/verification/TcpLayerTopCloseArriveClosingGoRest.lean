import TcpLayerTopCloseArriveClosingGoMatch
import TcpLayerTopCloseArriveClosingGoTimers
import TcpLayerTopCloseArriveClosingGoRow
import TcpLayerTopCloseArriveFinAckRfc

/-! # The rest of the processed CLOSING or LAST-ACK row (`TcpLayerTopCloseArriveClosingGoRest`)

RFC 9293 section 3.10.7.4, fifth check, CLOSING STATE: "In addition to the
processing for the ESTABLISHED state, if the ACK acknowledges our FIN, then
enter the TIME-WAIT state; otherwise, ignore the segment"; LAST-ACK STATE:
"The only thing that can arrive in this state is an acknowledgment of our
FIN." Eighth check, CLOSING and LAST-ACK: "Remain in the ... state."

The facts about the old row `c` that the processed row's proofs
(`TcpLayerTopCloseArriveClosingGoMatch`) take, and fields of `RowMatchesInc`
for the processed row `c'` against the new last log
`procInc inc (.received x m :: es)`:

* `close_fin_flight`: on a CLOSING or LAST-ACK row our sent FIN is not yet
  acknowledged and SND.MAX is just past it (`hfin_flight` of
  `close_go_state_fields`), from `RowsInv` and the endpoint trace of the
  record's last log (`TcpLayerTopCloseArriveFinAckRfc.fin_unacked_position`).
* `close_hcover`: a segment that needs an acknowledgment none of our later
  segments gives has its ACK owed on the old row (`hcover` of
  `close_go_ack_armed`), from the old row's ACK deadline clause and the row
  fact `hfinAck`: once the peer's FIN is taken, a running delayed-ACK timer
  has its ACK owed (taking the FIN owes an ACK at once, and every write that
  clears the ACK owed also stops the timer).
* `close_go_ack_armed_owed`: `close_go_ack_armed` with `hcover` so discharged.
* `close_go_crossing_offers`: `crossing_offers` of `c'`: a received segment
  without SYN keeps our and the peer's SYNs and the crossing, keeps the
  acknowledgment of our SYN, and only settles the crossing options.
* `close_go_settings_reads`: `settings_reads` of `c'`: the settings are the
  old row's, and neither the arrival nor its reaction is a SET call.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog
open TcpLayerTopDataGeneralGoAckObs (ReactEntry cwndOnly_proj proto_procInc CwndOnly)
open TcpLayerTopFrame (Fld)
open TcpLayerTopCloseArriveClosingGoMatch (CloseGoKeep AckArmed)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingGoRest

/-! ## Our FIN in flight -/

/-- **Our FIN on a CLOSING or LAST-ACK row is in flight**: SND.UNA is at or
below it and SND.MAX is just past it (RFC 9293 section 3.10.7.4: in these
states our FIN went out and its acknowledgment ends them). -/
theorem close_fin_flight {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hst : c.state = .Closing ∨ c.state = .LastAck) :
    ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val := by
  intro at' hsent
  have four : HasFourTuple c.state := by rcases hst with h | h <;> rw [h] <;> trivial
  obtain ⟨_, hiss_le_una, huna_le_nxt, hnxt_le_max, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, hfin_wf, _, _, _, _, _, _⟩ :=
    (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 four
  obtain ⟨_, -, -, het0⟩ :=
    (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc (by rw [hcs_nm]; simp)
  have hmax_buf := hRows.send_max_le_buf at_ c hslot four
  obtain ⟨h1, h2, -⟩ :=
    TcpLayerTopCloseArriveFinAckRfc.fin_unacked_position hmatch0 hst at' hsent het0
      hiss_le_una (Nat.le_trans huna_le_nxt hnxt_le_max) hfin_wf hmax_buf
  exact ⟨h1, h2.symm⟩

#print axioms close_fin_flight

/-! ## The ACK owed across CLOSING -> TIME-WAIT -/

section Cover

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **A segment owed an acknowledgment has its ACK owed on the old row**, given
that a running delayed-ACK timer has its ACK owed (`hfinAck`). The old row's
ACK deadline clause covers the segment by the ACK owed, or by the delayed-ACK
timer. -/
theorem close_hcover {c : conn.Conn B E} {a : Agreed} {p : List Event}
    {l : List (CallsEv Msg)} {nm clock : Nat}
    (hold : AckArmed c a p l nm clock)
    (hfinAck : c.timers.ack ≠ seq.FAR → c.ack_owed = true) :
    ∀ idx rx, p[idx]? = some (.received rx) →
      TcpProtoSpec.needsAck a (p.take idx) rx = true →
      (∀ k tx, idx < k → p[k]? = some (.sent tx) →
        TcpProtoSpec.acksRx a (p.take idx) rx tx = false) →
      c.ack_owed = true := by
  intro idx rx hrx hneed hnone
  obtain ⟨-, -, -, h⟩ := hold idx rx hrx hneed hnone
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact h
  · exact h
  · exact hfinAck h

#print axioms close_hcover

/-- **`ack_deadline_armed` of the processed CLOSING or LAST-ACK row for the
arrival alone**, `close_go_ack_armed` with its `hcover` from `close_hcover`. -/
theorem close_go_ack_armed_owed (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l0 l' : List (CallsEv Msg)} {nm nm0 : Nat} {clock clock' : Nat}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hnotw : arv.segment.header.flags.fin = false ∨ c2.state ≠ .TimeWait)
    (hsub : ∀ e ∈ l0, e ∈ l') (hclk : clock ≤ clock')
    (hold : AckArmed c inc.agreed inc.proto l0 nm0 clock)
    (hfinAck : c.timers.ack ≠ seq.FAR → c.ack_owed = true) :
    AckArmed c' inc.agreed (inc.proto ++ [.received x]) l' nm0 clock' :=
  TcpLayerTopCloseArriveClosingGoMatch.close_go_ack_armed lwB lwE env hm hst hrfin hseg hrst hsyn
    hack hverd hgo hrun hnotw hsub hclk hold (fun _ => close_hcover hold hfinAck)

#print axioms close_go_ack_armed_owed

end Cover

/-! ## `crossing_offers` and `settings_reads` -/

section Fields

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

private theorem quiet_cwnd (t : Nat) : TcpProtoSpec.Progress.Quiet (.cwndReduced t) := ⟨rfl, rfl⟩

/-- `cwndReduced` events leave the peer's SYNs as they were. -/
theorem peerSyns_cwnd (p ws : List Event) (hws : CwndOnly ws) :
    peerSyns (p ++ ws) = peerSyns p :=
  TcpLayerTopDataGeneralGoAdvRow.cwnd_list peerSyns
    (fun q t => TcpProtoSpec.Progress.peerSyns_quiet (quiet_cwnd t) q) p ws hws

/-- `cwndReduced` events leave the crossing options' settlement as it was. -/
theorem crossingOptionsSettled_cwnd (p ws : List Event) (hws : CwndOnly ws) :
    crossingOptionsSettled (p ++ ws) = crossingOptionsSettled p :=
  TcpLayerTopDataGeneralGoAdvRow.cwnd_list crossingOptionsSettled
    (fun q t => by
      unfold crossingOptionsSettled
      rw [TcpProtoSpec.Progress.crossingAckSeen_quiet (quiet_cwnd t) q,
        TcpProtoSpec.Progress.ourSyns_quiet (quiet_cwnd t) q,
        TcpProtoSpec.Progress.peerSyns_quiet (quiet_cwnd t) q]) p ws hws

/-- A received segment without SYN settles the crossing options at most. -/
theorem crossingOptionsSettled_mono_rx (a : Agreed) (p : List Event) (x : Rx)
    (hno_syn : x.seg.header.flags.syn = false)
    (h : crossingOptionsSettled p = true) :
    crossingOptionsSettled (p ++ [.received x]) = true := by
  obtain ⟨-, hpss, -, hos, -, -⟩ :=
    TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx a p x hno_syn
  unfold crossingOptionsSettled at h ⊢
  rw [hos, hpss]
  simp only [Bool.or_eq_true] at h ⊢
  exact h.imp (TcpLayerTopDataProcSnd.crossingAckSeen_mono_snoc_rx p x) id

/-- **`crossing_offers` of the processed CLOSING or LAST-ACK row.** -/
theorem close_go_crossing_offers (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn B E} {sg : arrive.Seg}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (k : CloseGoKeep c c' sg) (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .Closing ∨ c.state = .LastAck)
    (hno_syn : x.seg.header.flags.syn = false) (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.crossing_offers.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have hft : HasFourTuple c.state := by rcases hst with h | h <;> rw [h] <;> trivial
  have hws := cwndOnly_proj hes
  have hag : (procInc inc (Entry.received x m :: es)).agreed = inc.agreed := rfl
  obtain ⟨hps, hpss, hcs, hos, -, -⟩ :=
    TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hno_syn
  dsimp only [Fld.holds]
  rw [hag, proto_procInc]
  intro _ hest hcross hset
  have hest0 : established inc.agreed inc.proto = false := by
    cases h0 : established inc.agreed inc.proto with
    | false => rfl
    | true =>
      exfalso
      unfold established at h0 hest
      rw [TcpLayerTopDataGeneralGoAdvRow.peerSyn_cwnd _ _ hws,
        TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hws, hps] at hest
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h0
      rw [h1, TcpLayerTopCloseArriveClosingGoMatch.synAcked_snoc_rx _ _ _ h2] at hest
      cases hest
  have hcross0 : crossingSyns inc.proto = true := by
    rw [TcpLayerTopDataGeneralGoAdvRow.crossingSyns_cwnd _ _ hws, hcs] at hcross
    exact hcross
  have hset0 : crossingOptionsSettled inc.proto = false := by
    rw [crossingOptionsSettled_cwnd _ _ hws] at hset
    cases h0 : crossingOptionsSettled inc.proto with
    | false => rfl
    | true => rw [crossingOptionsSettled_mono_rx inc.agreed _ x hno_syn h0] at hset; cases hset
  rw [TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _ hws, hos, peerSyns_cwnd _ _ hws, hpss,
    k.agreed]
  exact hm.crossing_offers hft hest0 hcross0 hset0

#print axioms close_go_crossing_offers

/-- **`settings_reads` of the processed CLOSING or LAST-ACK row.** -/
theorem close_go_settings_reads (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn B E} {sg : arrive.Seg}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (k : CloseGoKeep c c' sg) (hm : RowMatchesInc lwB lwE l nm c inc)
    (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.settings_reads.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  dsimp only [Fld.holds]
  rw [procInc_entries]
  refine settingsReads_of_append (fun e he => ?_) k.settings hm.settings_reads
  rcases List.mem_cons.mp he with rfl | he
  · rfl
  · rcases hes e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

#print axioms close_go_settings_reads

end Fields

end TcpLayerTopCloseArriveClosingGoRest
