import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Recovery
import TcpLayer.Lemmas.Cubic.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Match
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timers
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Row
import TcpLayer.Lemmas.Close.Arrive.Fin.AckRfc
import TcpLayer.Lemmas.Row.Reads
import TcpLayer.Lemmas.Row.PeerFinSynAcked
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.SndShift
import TcpLayer.Lemmas.Data.General.Go.Ack.Bounds
import TcpLayer.Lemmas.Stream.Closed.Rx
import TcpLayer.Lemmas.Sack.Newest.Fin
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

* `close_fin_flight` (now `TcpLayerTopDataGeneralGoTakesText.close_fin_flight`): on a CLOSING, LAST-ACK or FIN-WAIT-1 row our sent FIN is not yet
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
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog
open TcpLayerTopDataGeneralGoAckObs (ReactEntry cwndOnly_proj proto_procInc CwndOnly)
open TcpLayerTopFrame (Fld Part Obs RowBounds)
open TcpLayerTopCloseArriveClosingGoMatch (CloseGoKeep AckArmed)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingGoRest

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

/-- **A CLOSING or LAST-ACK row with a running delayed-ACK timer owes the ACK**,
read off the row reads (`TcpLayerTopRowReads.RowReads.fin_ack_owed`): the
peer's FIN is taken in these states. This is `hfinAck` of `close_hcover`. -/
theorem close_finAck_of_reads {c : conn.Conn B E} {inc : Inc Msg}
    (hreads : TcpLayerTopRowReads.RowReads c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true) :
    c.timers.ack ≠ seq.FAR → c.ack_owed = true :=
  hreads.fin_ack_owed (by rcases hst with h | h | h <;> rw [h] <;> trivial)
    (by rcases hst with h | h | h <;> rw [h] <;> exact nofun) hrfin

#print axioms close_finAck_of_reads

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
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hsub : ∀ e ∈ l0, e ∈ l') (hclk : clock ≤ clock')
    (hold : AckArmed c inc.agreed inc.proto l0 nm0 clock)
    (hfinAck : c.timers.ack ≠ seq.FAR → c.ack_owed = true) :
    AckArmed c' inc.agreed (inc.proto ++ [.received x]) l' nm0 clock' :=
  TcpLayerTopCloseArriveClosingGoMatch.close_go_ack_armed lwB lwE env hm hst hrfin hseg hrst hsyn
    hack hverd hgo hrun hsub hclk hold (fun _ => close_hcover hold hfinAck)

#print axioms close_go_ack_armed_owed

end Cover

/-! ## `crossing_offers` -/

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

/-- `probe_at_sync` after an arrival and its `cwndReduced` reactions, for a row whose recorded
probe the arrival kept (`arrive_ack_with_go_probe_at`) and whose SND.UNA did not fall: SND.UNA
moved past the probe (`probeAt_advance`), or it stayed and so did the specification's SND.UNA
(`hsame`), which keeps the latch over the arrival and the reactions (`probeAt_same`). -/
theorem probeAt_after_rx {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {a : Agreed}
    {p ws : List Event} {x : Rx}
    (h : ProbeAtSync row a p) (hft : HasFourTuple row.state) (hntw : row.state ≠ .TimeWait)
    (hpa : row'.retrans.probe_at = row.retrans.probe_at)
    (huna : row.send.una.val ≤ row'.send.una.val) (hmax : row.send.max.val ≤ row'.send.max.val)
    (hst : row'.state ≠ .Listen)
    (hpre : row'.state = .SynSent ∨ row'.state = .SynReceived →
      row.state = .SynSent ∨ row.state = .SynReceived)
    (hws : CwndOnly ws)
    (hsame : row'.send.una = row.send.una →
      (sndState a (p ++ [.received x])).una = (sndState a p).una) :
    ProbeAtSync row' a (p ++ [.received x] ++ ws) := by
  by_cases hadv : row.send.una.val < row'.send.una.val
  · exact TcpLayerTopFrame.probeAt_advance h hft hntw hpa hadv hst hpre
  · have he : row'.send.una = row.send.una := UScalar.eq_of_val_eq (by omega)
    refine TcpLayerTopFrame.probeAt_same h hft hntw hpa he hmax hst hpre (fun hl => ?_)
    rw [TcpLayerTopDataGeneralGoAdvRow.cwnd_list (probeLatched a)
      (fun q t => probeLatched_snoc_of a q _ (fun _ h0 => by cases h0) (fun _ h0 => by cases h0)
        (fun _ _ h0 => by cases h0)) _ ws hws]
    exact probeLatched_snoc_received a p x hl (hsame he)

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
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hno_syn : x.seg.header.flags.syn = false) (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.crossing_offers.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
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

end Fields

section FinRows

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopCloseArriveClosingGoMatch in
/-- **`send_max_le_buf` and the FIN-position row of `slot_wf` for the processed
CLOSING or LAST-ACK row.** The ACK moves SND.UNA to SEG.ACK when it is new and
`advance_una_inner` drops the acknowledged octets from the send buffer; our
FIN, if sent, is the last octet (`hfin_flight`, `close_fin_flight`), so it is
still just past the buffer while SND.UNA has not passed it, and the buffer is
empty once SND.UNA has (RFC 9293 section 3.10.7.4: "If SND.UNA < SEG.ACK =<
SND.NXT, then, set SND.UNA <- SEG.ACK. Any segments on the retransmission queue
that are thereby entirely acknowledged are removed."). -/
theorem close_go_fin_rows (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at')
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true)
    (hverd : rxVerd c s = .accept ∨
      (rxVerd c s = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((s.header.seq = rxRcvNxt c ∧
            (s.header.flags.ack = true ∨ s.header.flags.urg = true)) ∨
         (s.header.seq = rxRcvNxt c + 1 ∧ s.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hsmb : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hfinpos : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send_buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send_buffer.len.val = 0))
    (hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val) :
    (c'.send.max.val ≤ textStart c' + c'.send_buffer.len.val +
      (match c'.send.fin with | .Sent at' => if c'.send.una.val ≤ at'.val then 1 else 0 | _ => 0) ∧
    (∀ at' : U64, c'.send.fin = conn.Fin.Sent at' →
      (c'.send.una.val ≤ at'.val → at'.val = textStart c' + c'.send_buffer.len.val) ∧
      (at'.val < c'.send.una.val → c'.send_buffer.len.val = 0))) ∧
    sendEnd c' ≤ sendEnd c ∧ c'.incarnation.isn = c.incarnation.isn := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  have k := close_go_keep_any lwB lwE env hst hrfin hcwfin hseg hrst hsyn hack hverd hgo hrun
  have hsend : c'.send = c2.send := by rw [hshape]
  have hbuf : c'.send_buffer = c2.send_buffer := by rw [hshape]
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2, -, -, -, -, hwinp, -, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h2una, -⟩ := hin2 hrange
  obtain ⟨-, -, hadvbuf, hnoadv⟩ := hwinp hrange
  have huna' : c'.send.una.val = if c.send.una.val < ack.val then ack.val else c.send.una.val := by
    rw [hsend, h2una]; split <;> rfl
  have hlen' : c'.send_buffer.len.val =
      if c.send.una.val < ack.val then
        c.send_buffer.len.val -
          min (min ack.val (TcpLayerTopDataGeneralGoAckBuf.finAt c) - textStart c)
            c.send_buffer.len.val
      else c.send_buffer.len.val := by
    rw [hbuf]
    by_cases hadv : c.send.una.val < ack.val
    · have h := (hadvbuf hadv).1
      simp only [hadv, ↓reduceIte]
      cases hf : c.send.fin <;>
        simp only [TcpLayerTopDataGeneralGoAckBuf.finAt, textStart, hf] at h ⊢ <;> omega
    · simp only [hadv, ↓reduceIte]
      rw [hnoadv hadv]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h2isn, -⟩ :=
    hin2 hrange
  refine ⟨?_, TcpLayerTopDataGeneralGoAckBounds.sendEnd_ack_le env.iss_le_una env.max_lim hsmb hfinpos
    hrange.2 k.iss k.fin huna' hlen', by rw [show c'.incarnation.isn = c2.incarnation.isn by rw [hshape]]; exact h2isn⟩
  have hiss' : c'.send.iss.val = c.send.iss.val := congrArg UScalar.val k.iss
  have hmax' : c'.send.max.val = c.send.max.val := congrArg UScalar.val k.max
  have hmax_far : c.send.max.val < seq.FAR.val :=
    Nat.lt_of_lt_of_le env.max_lim (by unfold seq.LIMIT seq.FAR; decide)
  have hilu := env.iss_le_una
  have hulm := env.una_le_max
  have hamax := hrange.2
  unfold textStart at hsmb hfinpos hlen' ⊢
  rw [k.fin, huna', hlen', hiss', hmax']
  unfold TcpLayerTopDataGeneralGoAckBuf.finAt
  cases hf : c.send.fin with
  | Sent at' =>
    rw [hf] at hsmb
    obtain ⟨hp1, -⟩ := hfinpos at' hf
    obtain ⟨hl, hm1⟩ := hfin_flight at' hf
    have hp1' := hp1 hl
    dsimp only at hsmb ⊢
    refine ⟨by split_ifs <;> omega, fun b hb => ?_⟩
    cases hb
    constructor <;> intro <;> split_ifs at * <;> omega
  | None =>
    rw [hf] at hsmb
    dsimp only at hsmb ⊢
    refine ⟨?_, fun b hb => by cases hb⟩
    have hAF : ack.val ≤ seq.FAR.val := by omega
    rw [Nat.min_eq_left hAF]
    clear * - hsmb hulm hilu hamax
    by_cases h1 : c.send.una.val < ack.val <;> simp only [h1, ↓reduceIte] <;> omega
  | Queued =>
    rw [hf] at hsmb
    dsimp only at hsmb ⊢
    refine ⟨?_, fun b hb => by cases hb⟩
    have hAF : ack.val ≤ seq.FAR.val := by omega
    rw [Nat.min_eq_left hAF]
    clear * - hsmb hulm hilu hamax
    by_cases h1 : c.send.una.val < ack.val <;> simp only [h1, ↓reduceIte] <;> omega

#print axioms close_go_fin_rows


open TcpLayerTopCloseArriveClosingGoMatch in
/-- **`ack_timer_unacked` of the processed CLOSING or LAST-ACK row**: the row
keeps its receiving side, the ACK stage and the receive tail keep the
delayed-ACK timer while the row stays in CLOSING or LAST-ACK, and entering
TIME-WAIT, or re-entering it on a FIN, stops it. Any segment the ACK check takes. -/
theorem close_go_ack_timer_unacked (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c')) :
    Fld.ack_timer_unacked.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have k := close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hnss : c.state ≠ .SynSent := by rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, htm, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  obtain ⟨-, hstate, -⟩ :=
    TcpLayerTopCloseArriveClosingGoFields.close_go_send_any lwB lwE env hst hrfin hseg hrst hsyn
      hack hverd hgo hrun
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a_fa⟩ := hin2 hrange
  obtain ⟨step3, c3, r, hrun3, -, -, -, r_owed, -, -, -, r_ack, -, -, -, -, -, -, -, hfa⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _ lwB lwE c sg sack
      sack_len ack hlift hrange env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hrun3
  obtain ⟨-, hc3⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
  subst c3
  have c2_ack : c'.state ≠ .TimeWait → c2.timers.ack = c.timers.ack := by
    obtain ⟨hF, -, hC⟩ := hfa
    cases hf : (match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
        | _ => false)
    · obtain ⟨-, e⟩ := hF hf
      rw [e]; exact fun _ => r_ack
    · rcases hst with h | h | h
      · exfalso
        cases hcf : c.send.fin with
        | Sent at' =>
          exact TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_not_sent hm h hrfin at' hcf
        | _ => rw [hcf] at hf; cases hf
      · obtain ⟨-, tm, e, -⟩ := hC hf h
        refine fun hne => absurd ?_ hne
        rw [hstate, e]
      · obtain ⟨hdrop, -⟩ := (a_fa.2 hf).2.2.1 h
        cases hdrop
  have c2_tw : c'.state = .TimeWait → c2.timers.ack = seq.FAR := by
    intro htw
    cases hf : (match c.send.fin with
        | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
        | _ => false)
    · obtain ⟨-, hs, -⟩ := a_fa.1 hf
      have h0 := k.to_tw htw
      rw [hstate, hs, h0] at htw
      cases htw
    · obtain ⟨-, -, -, -, -, -, -, -, -, hfar, -⟩ := (a_fa.2 hf).2.1 (k.to_tw htw)
      exact hfar
  dsimp only [Fld.holds]
  intro _ _ hne
  rw [k.recv]
  by_cases htw : c'.state = .TimeWait
  · -- in TIME-WAIT the delayed-ACK timer is off, kept or stopped by a FIN's re-entry
    have hfar : c'.timers.ack = seq.FAR := by
      rcases htm with ⟨-, h, -⟩ | ⟨-, -, h, -⟩
      · exact h.trans (c2_tw htw)
      · exact h
    exact absurd hfar hne
  · have hta : c'.timers.ack = c2.timers.ack := by
      rcases htm with ⟨-, h, -⟩ | ⟨htw2, -⟩
      · exact h
      · exact absurd (hstate.trans htw2) htw
    rw [hta, c2_ack htw] at hne
    exact hm.ack_timer_unacked hft hnss hne

#print axioms close_go_ack_timer_unacked

end FinRows

/-! ## `sent_before` of the processed row -/

section SentBefore

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- Where our FIN sits for `TcpLayerTopDataGeneralGoAckBuf.finAt`: no FIN sent (at
`FAR`, with SND.MAX within the send buffer), sent at the buffer's end, or sent and
acknowledged with the buffer empty. -/
theorem close_finAt_cases {B E : Type} {c : conn.Conn B E}
    (hsmb : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hfinpos : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send_buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send_buffer.len.val = 0)) :
    (TcpLayerTopDataGeneralGoAckBuf.finAt c = seq.FAR.val ∧
        c.send.max.val ≤ textStart c + c.send_buffer.len.val) ∨
      TcpLayerTopDataGeneralGoAckBuf.finAt c = textStart c + c.send_buffer.len.val ∨
      c.send_buffer.len.val = 0 := by
  unfold TcpLayerTopDataGeneralGoAckBuf.finAt
  revert hsmb hfinpos
  cases c.send.fin with
  | Sent at' =>
    intro _ hfinpos
    obtain ⟨hp, he⟩ := hfinpos at' rfl
    by_cases hw : c.send.una.val ≤ at'.val
    · exact Or.inr (Or.inl (hp hw))
    · exact Or.inr (Or.inr (he (by omega)))
  | None => intro hsmb _; exact Or.inl ⟨rfl, by simpa using hsmb⟩
  | Queued => intro hsmb _; exact Or.inl ⟨rfl, by simpa using hsmb⟩

#print axioms close_finAt_cases

/-- **The end of the send buffer after the ACK stage**: SND.UNA moves up to
`ack` (at most SND.MAX) and the text below it leaves the buffer's front, so
the buffer's end stays where it was while text is left. -/
theorem close_buf_end {B E : Type} {c c' : conn.Conn B E} {ack : U64}
    (huna' : c'.send.una.val = if c.send.una.val < ack.val then ack.val else c.send.una.val)
    (hlen' : c'.send_buffer.len.val =
      if c.send.una.val < ack.val then
        c.send_buffer.len.val -
          min (min ack.val (TcpLayerTopDataGeneralGoAckBuf.finAt c) - textStart c)
            c.send_buffer.len.val
      else c.send_buffer.len.val)
    (hiss : c'.send.iss.val = c.send.iss.val)
    (hiu : c.send.iss.val ≤ c.send.una.val) (hack : ack.val ≤ c.send.max.val)
    (hmax_far : c.send.max.val < seq.FAR.val)
    (hsmb : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hfinpos : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send_buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send_buffer.len.val = 0)) :
    textStart c' + c'.send_buffer.len.val ≤ textStart c + c.send_buffer.len.val ∨
      c'.send_buffer.len.val = 0 := by
  have hF := close_finAt_cases hsmb hfinpos
  generalize TcpLayerTopDataGeneralGoAckBuf.finAt c = F at hF hlen'
  have h0 : textStart c = max c.send.una.val (c.send.iss.val + 1) := rfl
  have h1 : textStart c' = max c'.send.una.val (c'.send.iss.val + 1) := rfl
  rw [h1, huna', hlen', hiss]
  rw [h0] at hF ⊢
  by_cases hadv : c.send.una.val < ack.val
  · simp only [hadv, ↓reduceIte]
    omega
  · simp only [hadv, ↓reduceIte]
    omega

#print axioms close_buf_end

/-- The send side of the processed CLOSING or LAST-ACK row after the ACK stage
(`TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec`):
the lifted SEG.ACK `ack` is at most SND.MAX; ISS and SND.MAX are kept; SND.UNA
moves up to `ack` when it advances, and the text below it leaves the front of
the send buffer. -/
theorem close_go_send_after (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c a p rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c')) :
    ∃ ack : U64, ack.val ≤ c.send.max.val ∧ c'.send.iss = c.send.iss ∧
      c'.send.max = c.send.max ∧
      c'.send.una.val = (if c.send.una.val < ack.val then ack.val else c.send.una.val) ∧
      c'.send_buffer.len.val =
        (if c.send.una.val < ack.val then
          c.send_buffer.len.val -
            min (min ack.val (TcpLayerTopDataGeneralGoAckBuf.finAt c) - textStart c)
              c.send_buffer.len.val
        else c.send_buffer.len.val) ∧ seq.lift_seq c.send.una sg.ack = ok ack := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  have hsend : c'.send = c2.send := by rw [hshape]
  have hbuf : c'.send_buffer = c2.send_buffer := by rw [hshape]
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', lifted, hout, hin2, -, -, -, -, hwinp, -, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  obtain ⟨-, -, -, -, -, -, -, -, -, h2iss, h2una, h2max, -⟩ := hin2 hrange
  obtain ⟨-, -, hadvbuf, hnoadv⟩ := hwinp hrange
  refine ⟨ack, hrange.2, by rw [hsend]; exact h2iss, by rw [hsend]; exact h2max,
    by rw [hsend, h2una]; split <;> rfl, ?_, lifted⟩
  rw [hbuf]
  by_cases hadv : c.send.una.val < ack.val
  · have h := (hadvbuf hadv).1
    simp only [hadv, ↓reduceIte]
    cases hf : c.send.fin <;>
      simp only [TcpLayerTopDataGeneralGoAckBuf.finAt, textStart, hf] at h ⊢ <;> omega
  · simp only [hadv, ↓reduceIte]
    rw [hnoadv hadv]

#print axioms close_go_send_after

open TcpLayerTopCloseArriveClosingGoMatch in
/-- **`sent_before` of the processed CLOSING or LAST-ACK row**: the octets of
the send buffer at or past SND.UNA were sent exactly when they lie below
SND.MAX. The ACK stage moves SND.UNA up to SEG.ACK, at most SND.MAX, and drops
the acknowledged text from the front of the send buffer (RFC 9293 section
3.10.7.4, fifth check: "If SND.UNA < SEG.ACK =< SND.NXT, then set SND.UNA <-
SEG.ACK"), keeping its end, ISS and SND.MAX; a received segment drops only
acknowledged history from the set of octets sent
(`TcpLayerTopDataProcSnd.sentBefore_snoc_process_open_new_range`), and the
reaction adds only `cwndReduced` events. A position half the sequence space
past the old SND.UNA was never sent
(`TcpLayerTopDataProcSnd.sentBefore_false_beyond_half`). `hsnd` is the
processed row's `snd_sync`, for the log's SND.UNA after the arrival; `htr`
the endpoint trace of the record's last log, for its send stream. -/
theorem close_go_sent_before (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {rb : Usize} {key : Std.Array U8 32#usize} {net : Network}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf rb) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened)
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hes : ∀ e ∈ es, ReactEntry e)
    (hiss_max : c.send.iss.val < c.send.max.val)
    (hsmb : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hfinpos : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send_buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send_buffer.len.val = 0))
    (hsnd : Fld.snd_sync.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es))) :
    Fld.sent_before.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  obtain ⟨ack, hak, hiss', hmax', huna', hlen', _⟩ := close_go_send_after lwB lwE env hst hrfin hseg
    hrst hsyn hack hverd hgo hrun
  have hmax_far : c.send.max.val < seq.FAR.val :=
    Nat.lt_of_lt_of_le env.max_lim (by unfold seq.LIMIT seq.FAR; decide)
  have hi1 := congrArg UScalar.val hiss'
  have hm1 := congrArg UScalar.val hmax'
  have hfl := env.flight_le
  have hiu := env.iss_le_una
  have hum := env.una_le_max
  -- The new text start and the buffer's end: the end is kept while text is left.
  have hend := close_buf_end huna' hlen' hi1 hiu hak hmax_far hsmb hfinpos
  have hstart : textStart c ≤ textStart c' := by
    unfold textStart; rw [huna', hi1]; split <;> omega
  have hua : c.send.una.val ≤ c'.send.una.val ∧ c'.send.una.val ≤ c.send.max.val := by
    have := hak
    rw [huna']; split <;> omega
  -- The send stream of the old log.
  have hissS := (hm.snd_sync hft hiss_max).1
  rcases TcpLayerTopDataSend.seqState_ackedStreamOffset (entries inc.log)
      htr.1 htr.events_ok with
    ⟨missing, -, -⟩ | ⟨s0, U, -, stream, -⟩
  · change (sndState inc.agreed inc.proto).iss = none at missing
    rw [missing] at hissS
    cases hissS
  dsimp only [Fld.holds]
  intro hft' y hlo hhi
  have hiss_max' : c'.send.iss.val < c'.send.max.val := by rw [hiss', hmax']; exact hiss_max
  obtain ⟨-, sUna, -⟩ := hsnd hft' hiss_max'
  rw [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes] at sUna
  have hp1 : (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] := by
    rw [proto_procInc inc x m []]; exact List.append_nil _
  have hafter : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val := by
    rw [← hp1]; exact sUna
  have hws0 := cwndOnly_proj hes
  have hcw : sentBefore inc.agreed (inc.proto ++ [.received x] ++ proj es) (UInt32.ofNat y) =
      sentBefore inc.agreed (inc.proto ++ [.received x]) (UInt32.ofNat y) :=
    TcpLayerTopDataGeneralGoAdvRow.cwnd_list (fun p => sentBefore inc.agreed p (UInt32.ofNat y))
      (fun p t => (TcpLayerTopDataProcBurstObs.cwndReduced_proto_obs inc.agreed p t).sent_before (UInt32.ofNat y)) _ _ hws0
  have hts' : c'.send.una.val ≤ textStart c' := by unfold textStart; omega
  have hhi2 := Nat.lt_of_lt_of_le hhi (Nat.min_le_right _ _)
  have hhi1 := Nat.lt_of_lt_of_le hhi (Nat.min_le_left _ _)
  rw [show (procInc inc (Entry.received x m :: es)).agreed = inc.agreed from rfl, proto_procInc,
    hcw, TcpLayerTopDataProcSnd.sentBefore_snoc_process_open_new_range inc.agreed inc.proto x
      _ s0 _ U stream c.send.una.val c'.send.una.val env.snd_una hafter hua.1 (by omega) y
      (by omega) hhi2, hmax']
  by_cases old : y < c.send.una.val + 2147483648
  · have hend' : y < textStart c + c.send_buffer.len.val := by
      rcases hend with h | h
      · omega
      · omega
    exact hm.sent_before hft y (by omega) (Nat.lt_min.mpr ⟨hend', old⟩)
  · rw [TcpLayerTopDataProcSnd.sentBefore_false_beyond_half (p := inc.proto) (y := y) stream env.snd_una
      (by omega) (by omega), decide_eq_false (by omega)]

#print axioms close_go_sent_before

end SentBefore

/-! ## The match of the processed row -/

section Assemble

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopCloseArriveClosingGoMatch in
/-- A receive records at most one congestion state while it keeps a CUBIC
epoch. A record of a nondecreasing window preserves the preceding bound. -/
theorem cubic_bounds_close_reaction (a : Agreed) (base es : List (Entry Msg))
    (old new : CongestionVars) (before : congestionNow base = some old)
    (after : congestionNow (base ++ es) = some new) (window : old.cwnd ≤ new.cwnd)
    (reactions : ∀ e ∈ es, ReactEntry e)
    (single : (es.filter Entry.isCongestion).length ≤ 1) :
    cubicCaBounds a (base ++ es) = cubicCaBounds a base := by
  have noRestart {e : Entry Msg} (react : ReactEntry e) :
      ∀ t c, e ≠ .idleRestart t c := by
    rcases react with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
      exact fun _ _ => nofun
  have quiet {e : Entry Msg} (react : ReactEntry e) :
      (∀ x m, e ≠ .received x m) ∧ (∀ t, e ≠ .timerExpired t) := by
    rcases react with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
      exact ⟨fun _ _ => nofun, fun _ => nofun⟩
  have keepLog (prior tail : List (Entry Msg))
      (kind : ∀ e ∈ tail, ReactEntry e) (absent : tail.filter Entry.isCongestion = []) :
      congestionNow (prior ++ tail) = congestionNow prior ∧
        cubicCaBounds a (prior ++ tail) = cubicCaBounds a prior := by
    have noRecord (e : Entry Msg) (member : e ∈ tail) : ∀ t c, e ≠ .congestion t c := by
      intro t c equal
      subst e
      have found : (Entry.congestion t c : Entry Msg) ∈ tail.filter Entry.isCongestion :=
        List.mem_filter.mpr ⟨member, rfl⟩
      rw [absent] at found
      cases found
    exact ⟨TcpLayerTopDataGeneralGoAdvCong.congestionNow_append_noCong prior tail noRecord
      (fun e member => noRestart (kind e member)),
      TcpLayerTopCubicSync.cubicCaBounds_append_quiet a prior tail (fun e member =>
        ⟨(quiet (kind e member)).1, noRecord e member, (quiet (kind e member)).2⟩)⟩
  induction es generalizing base with
  | nil => rw [List.append_nil]
  | cons e es ih =>
    have tailKind : ∀ e ∈ es, ReactEntry e :=
      fun entry member => reactions entry (List.mem_cons_of_mem _ member)
    have kind := reactions e List.mem_cons_self
    rw [show base ++ e :: es = (base ++ [e]) ++ es by simp] at after ⊢
    by_cases record : e.isCongestion = true
    · obtain ⟨t, cv, rfl⟩ : ∃ t cv, e = .congestion t cv := by
        cases e <;> simp [Entry.isCongestion] at record
        exact ⟨_, _, rfl⟩
      have noFurther : es.filter Entry.isCongestion = [] := by
        simp only [List.filter_cons, Entry.isCongestion, ↓reduceIte, List.length_cons] at single
        exact List.length_eq_zero_iff.mp (by omega)
      obtain ⟨congestionRead, bounds⟩ := keepLog (base ++ [.congestion t cv]) es tailKind noFurther
      rw [congestionRead, TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion] at after
      obtain rfl := Option.some.inj after
      rw [bounds]
      exact TcpLayerTopCubicSync.cubicCaBounds_snoc_congestion_ge _ _ _ _ _ before window
    · have noRecord : ∀ t c, e ≠ .congestion t c := fun t c eq => record (by rw [eq]; rfl)
      have previous : congestionNow (base ++ [e]) = some old := by
        rw [TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _ noRecord (noRestart kind)]
        exact before
      have limit : (es.filter Entry.isCongestion).length ≤ 1 := by
        simpa only [List.filter_cons, record, Bool.false_eq_true, ↓reduceIte] using single
      rw [ih (base ++ [e]) previous after tailKind limit]
      exact TcpLayerTopInv.cubicCaBounds_snoc_quiet _ _ e (quiet kind).1 noRecord (quiet kind).2

private theorem close_go_received_sender (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (matched : RowMatchesInc lwB lwE l nm c inc)
    (state : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (fin : c.recv.fin = true) (issued : c.send.iss.val < c.send.una.val)
    (shift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (seg : SegRel sg arv.segment)
    (rst : arv.segment.header.flags.rst = false) (syn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true)
    (verdict : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (arrival : x.arrival = arv) (process : x.d.action = .process)
    (go : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (reactions : ∀ e ∈ es, ReactEntry e)
    (four' : HasFourTuple c'.state) (newIssMax : c'.send.iss.val < c'.send.max.val)
    (keepIss : c'.send.iss = c.send.iss) (unaGe : c.send.una.val ≤ c'.send.una.val) :
    (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat c'.send.una.val ∧
    established inc.agreed (inc.proto ++ [.received x]) = true := by
  have newIssued : c'.send.iss.val < c'.send.una.val := by
    rw [keepIss]
    exact issued.trans_le unaGe
  have snd := TcpLayerTopCloseArriveClosingGoFields.close_go_snd_sync
    (l' := l') (nm' := nm') (m := m) lwB lwE env matched state fin (Or.inl issued) shift
      seg rst syn ackFlag verdict arrival process go run reactions four' newIssMax
  have sameSnd := TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es reactions
  have unaRx : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat c'.send.una.val := by
    have read := snd.2.1
    rw [sameSnd, TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m [],
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil] at read
    exact read
  have synAcked : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
    have read := snd.2.2.2.1
    rw [sameSnd, TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m [],
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, decide_eq_true newIssued] at read
    exact read
  have synRx : x.seg.header.flags.syn = false := by
    change x.arrival.segment.header.flags.syn = false
    rw [arrival]
    exact syn
  have establishedRx : established inc.agreed (inc.proto ++ [.received x]) = true := by
    obtain ⟨peer, _⟩ := TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x synRx
    unfold established
    rw [peer, env.peer_syn, synAcked]
    rfl
  exact ⟨unaRx, establishedRx⟩

/-- CUBIC synchronization after a close-side ACK that follows our SYN's
acknowledgment. With an active epoch the ACK records at most one window. -/
theorem close_go_cubic_sync (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (matched : RowMatchesInc lwB lwE l nm c inc)
    (state : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (fin : c.recv.fin = true)
    (issued : c.send.iss.val < c.send.una.val ∨
      (c'.state ≠ .TimeWait → c'.cc.cubic.epoch_active = false))
    (shift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (seg : SegRel sg arv.segment)
    (rst : arv.segment.header.flags.rst = false) (syn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true)
    (verdict : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (arrival : x.arrival = arv) (process : x.d.action = .process)
    (go : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (reactions : ∀ e ∈ es, ReactEntry e)
    (single : c'.cc.cubic.epoch_active = true → (es.filter Entry.isCongestion).length ≤ 1)
    (saved : c.congestion.recovery = .Fast → c.send_cold.loss_flight.val ≤ 1073741821)
    (recorded : Fld.cong_sync.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es))) :
    Fld.cubic_sync.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  intro four' live' active
  obtain issued : c.send.iss.val < c.send.una.val := by
    rcases issued with h | inactive
    · exact h
    · rw [inactive live'] at active
      cases active
  have four : HasFourTuple c.state := by rcases state with h | h | h <;> rw [h] <;> trivial
  have live : c.state ≠ .TimeWait := by rcases state with h | h | h <;> rw [h] <;> exact nofun
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases state with h | h | h <;> rw [h] <;> exact nofun
  have stateOpen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck :=
    Or.inr (Or.inr (Or.inr state))
  have oldIssMax := issued.trans_le env.una_le_max
  have keep := TcpLayerTopCloseArriveClosingGoMatch.close_go_keep_any lwB lwE env state fin
    (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match matched fin)
    seg rst syn ackFlag verdict go run
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, shape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env state fin
      seg rst syn ackFlag verdict go run
  have cc : c'.cc = c2.cc := by rw [shape]
  have congestionEq : c'.congestion = c2.congestion := by rw [shape]
  have c2Active : c2.cc.cubic.epoch_active = true := by rwa [cc] at active
  have algorithm := congrArg (·.algorithm) keep.settings
  have oldEstablished : established inc.agreed inc.proto = true := by
    unfold established
    rw [env.peer_syn, (matched.snd_sync four oldIssMax).2.2.2.1, decide_eq_true issued]
    rfl
  have newIssMax : c'.send.iss.val < c'.send.max.val := by rw [keep.iss, keep.max]; exact oldIssMax
  obtain ⟨unaRx, establishedRx⟩ := close_go_received_sender
    (l' := l') (nm' := nm') (m := m) lwB lwE env matched state fin issued shift seg rst syn ackFlag verdict
    arrival process go run reactions four' newIssMax keep.iss keep.una_ge
  let inc' := procInc inc (Entry.received x m :: es)
  have log : entries inc'.log = (entries inc.log ++ [Entry.received x m]) ++ es := by
    dsimp only [inc']
    rw [procInc_entries]
    simp
  have established' : established inc'.agreed inc'.proto = true := by
    change established inc.agreed (proj (entries inc'.log)) = true
    rw [log]
    apply TcpLayerTopDataGeneralGoAdvRtt.established_append_react _ _ _ reactions
    rw [TcpProtoSpec.SendStream.proj_append]
    exact establishedRx
  obtain ⟨⟨prior, priorRecord, priorCwnd, priorThreshold, priorMss⟩, _, _, _, _, fastIff, _⟩ :=
    matched.cong_sync four oldEstablished
  obtain ⟨⟨final, finalRecord, finalCwnd, _, _⟩, _⟩ := recorded four' established'
  have baseRecord : congestionNow (entries inc.log ++ [Entry.received x m]) = some prior := by
    rw [TcpLayerTopDataProcSnd.congestionNow_snoc_rx]
    exact priorRecord
  have tail (cw : c.congestion.cwnd.val ≤ c'.congestion.cwnd.val) :
      (cubicCaBounds inc.agreed (entries inc.log ++ [Entry.received x m])).2 ≤
        (cubicCaBounds inc.agreed (entries inc'.log)).2 := by
    have noDrop : prior.cwnd ≤ final.cwnd := by rwa [priorCwnd, finalCwnd]
    rw [log] at finalRecord ⊢
    rw [cubic_bounds_close_reaction _ _ _ _ _ baseRecord finalRecord noDrop reactions (single active)]
  have old (epoch : c.cc.cubic.epoch_active = true) :
      c.settings.algorithm = .Cubic ∧ c.congestion.recovery ≠ .Fast :=
    ⟨(matched.cubic_sync four live epoch).2.1, (matched.cubic_sync four live epoch).2.2.1⟩
  have keepEpoch (epoch : c2.cc.cubic = c.cc.cubic)
      (window : c2.congestion.cwnd = c.congestion.cwnd) (notFast : c2.congestion.recovery ≠ .Fast) :
      rowCubicSync c' inc' := by
    have cc' := (congrArg (·.cubic) cc).trans epoch
    have cw' := (congrArg (·.cwnd) congestionEq).trans window
    apply TcpLayerTopCubicSync.rowCubicSync_keep matched.cubic_sync cc' (fun _ => four) (fun _ => live)
    intro _ _
    refine ⟨established', algorithm, by rwa [congestionEq], keep.iss, keep.una_ge,
      by rw [cw'], ?_⟩
    exact (TcpLayerTopCubicSync.cubicCaBounds_snoc_received_mono _ _ x m).trans (tail (by rw [cw']))
  obtain ⟨ack, within, _, _, una, _, lifted⟩ := close_go_send_after lwB lwE env state fin
    seg rst syn ackFlag verdict go run
  by_cases advances : c.send.una.val < ack.val
  · rw [ite_eq_left advances] at una
    have sum (fast : c.congestion.recovery = .Fast) :
        ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := by
      have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
      have maximum := env.max_lim
      rw [limit] at maximum
      have bounded := saved fast
      omega
    obtain ⟨nonFast, quiet, kept | ⟨count, cubic, bounded, ack', rtt, now, app, call⟩⟩ :=
      TcpLayerTopDataGeneralGoAdvCongCc.adv_active_epoch lwE env.sacked
        (env.una_le_max.trans_lt env.max_lim) env.cong notSynReceived live env.next_lim env.send_shift
        issued go lifted advances within env.cold old sum c2Active
    · exact keepEpoch kept.1 kept.2 quiet four' live' active
    · have noLoss := fun h => nonFast (fastIff.mpr h)
      have noRecovery : inRecovery inc.agreed (entries inc.log) = false := by
        cases h : inRecovery inc.agreed (entries inc.log)
        · rfl
        · exact (noLoss (Or.inl h)).elim
      have noEpisode : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
        cases h : (lossEpisode inc.agreed (entries inc.log)).1
        · rfl
        · exact (noLoss (Or.inr (by rw [h]; rfl))).elim
      have enabled := matched.settings_sync.2.1
      rw [cubic] at enabled
      have acknowledged : ((sndState inc.agreed (inc.proto ++ [.received x])).una -
          (sndState inc.agreed inc.proto).una).toNat = ack.val - c.send.una.val := by
        rw [unaRx, env.snd_una, una]
        exact TcpLayerTopDataProcPos.ofNat32_sub_toNat advances.le (by have := env.flight_le; omega)
      have newAck : acksNew inc.agreed inc.proto x = true := by
        unfold acksNew
        rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
        simp only [TcpProtoSpec.Before.lt32, acknowledged, Bool.and_eq_true, decide_eq_true_eq]
        have := env.flight_le
        constructor <;> omega
      have native : congestion.cubic_new_ack c.congestion c.cc.cubic count ack' rtt now app =
          ok (c'.congestion, c'.cc.cubic) := by rw [congestionEq, cc]; exact call
      have grows := TcpLayerCubic.cubic_new_ack_active_window_mono _ _ _ _ _ _ _ _ _
        native nonFast active
      have countLog : count.val ≤ ((sndState inc.agreed (inc.proto ++ [.received x])).una -
          (sndState inc.agreed inc.proto).una).toNat := acknowledged.symm ▸ bounded
      have afterIss : c.send.iss.val + 1 < c'.send.una.val := by rw [una]; omega
      have sync := TcpLayerTopCubicSync.rowCubicSync_ca_ack (inc' := inc') (es := [])
        (m := m) matched.cubic_sync four live nonFast priorRecord priorCwnd priorThreshold priorMss
        enabled cubic newAck noRecovery noEpisode (by simp) native countLog rfl (tail grows)
        established' algorithm keep.iss afterIss
      exact sync four' live' active
  · obtain ⟨epoch, window, recovery⟩ :=
      TcpLayerTopDataGeneralGoSameAckCong.same_or_older_ack_epoch env matched stateOpen issued
        go lifted (Nat.le_of_not_gt advances) c2Active
    rw [epoch] at c2Active
    exact keepEpoch epoch window (by rw [recovery]; exact (old c2Active).2) four' live' active

/-- The fields of `RowMatchesInc` of the processed CLOSING or LAST-ACK row that
`close_go_rowMatchesInc` takes as named inputs, each named by its `Fld`. -/
structure CloseGoOpenFields (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (l : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn B E) (inc : Inc Msg) : Prop where
  no_pending_obl : Fld.no_pending_obl.holds lwB lwE l nm row inc
  ts_sync : Fld.ts_sync.holds lwB lwE l nm row inc
  cong_sync : Fld.cong_sync.holds lwB lwE l nm row inc
  ecn_sync : Fld.ecn_sync.holds lwB lwE l nm row inc
  owed_sync : Fld.owed_sync.holds lwB lwE l nm row inc
  urgent_sync : Fld.urgent_sync.holds lwB lwE l nm row inc
  alive_sync : Fld.alive_sync.holds lwB lwE l nm row inc
  syn_probe_unanswered : Fld.syn_probe_unanswered.holds lwB lwE l nm row inc
  retrans_sync : Fld.retrans_sync.holds lwB lwE l nm row inc
  rto_sync : Fld.rto_sync.holds lwB lwE l nm row inc
  retrans_timer_ge_lastSend : Fld.retrans_timer_ge_lastSend.holds lwB lwE l nm row inc
  last_send_rto : Fld.last_send_rto.holds lwB lwE l nm row inc
  karn_sync : Fld.karn_sync.holds lwB lwE l nm row inc

/-- The row parts a CLOSING or LAST-ACK ACK arrival may change (`close_go_rowMatchesInc`):
every part but those `CloseGoKeep` keeps. -/
def closeGoChanged : List TcpLayerTopFrame.Part :=
  [.state, .bound, .reopenFromTw, .offerTs, .ecnEnabled, .ecnState, .sendUna, .sendNext, .sendWindow, .sendWl, .sendMaxWindow, .sendBuffer, .recvColdTs, .sendColdTs, .sendColdLoss, .sendColdUrgent, .rxAckWindow, .tsRecent, .lastAckSent, .ackOwed, .retransState, .congestion, .cubic, .timersAck, .timersRetransmit, .probesUnanswered, .lastHeard, .keepAliveFrom, .keepAliveOwed, .probeAnswered, .outstandingSince, .rtt, .karn, .crossing, .resend]

/-- The groups of log observers a CLOSING or LAST-ACK ACK arrival keeps: the record
names and the bytes sent (an arrival and its reactions send nothing). -/
def closeGoKept : List TcpLayerTopFrame.Obs := [.names, .bytesSent, .settingsRead]

open TcpLayerTopCloseArriveClosingGoMatch in
/-- **`RowMatchesInc` of the processed CLOSING or LAST-ACK row** against the
record's new last log, for any segment the ACK check takes (acceptable, or outside the
window with the zero-window allowance; `hacc`: the log's verdict is the row's), with or without
a FIN. The fields come from
`TcpLayerTopCloseArriveClosingGoMatch` (`close_go_log_fields`,
`close_go_recv_fields`, `close_go_state_fields`, `close_go_send_fields`,
`close_go_ack_allowance`, `snd_sync` by `close_go_snd_sync` when ISS <
SND.UNA or SND.UNA = ISS stays, and `close_go_snd_sync_syn` when the ACK of our SYN
advances SND.UNA), this module (`crossing_offers` and
`sent_before` by `close_go_sent_before` from the endpoint trace `htr`) and the
named inputs: the Snd.Wind.Shift in force (`hshift`), the old row's facts
`close_go_state_fields` and
`close_go_send_fields` take (`hiss_max`, `hsmb`, `hfinpos`, `hfin_flight`:
`close_fin_flight`), no keep-alive owed in TIME-WAIT (`hkao`), and the fields
of `CloseGoOpenFields`. -/
theorem close_go_rowMatchesInc (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {rb : Usize} {key : Std.Array U8 32#usize} {net : Network}
    {l r : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf rb) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened)
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hsyn_una : c.send.una = c.send.iss →
      c.state = .SynSent ∨ c.state = .SynReceived ∨ c.state = .FinWait1 ∨ c.state = .Closing)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hxa : x.arrival = arv) (hact : x.d.action = .process)
    (hacc : x.d.verdict = rxVerd c arv.segment)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hes : ∀ e ∈ es, ReactEntry e)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val) (hq : x.d.queued = rs.queued)
    (hle : c.recv.next.val ≤ c.recv.edge.val)
    (hiss_max : c.send.iss.val < c.send.max.val)
    (hsmb : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hfinpos : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send_buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send_buffer.len.val = 0))
    (hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val)
    (hkao : c'.state = .TimeWait → c'.keep_alive_owed = .No)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (named : CloseGoOpenFields lwB lwE (l ++ r) nm c' (procInc inc (Entry.received x m :: es)))
    (cubic : Fld.cubic_sync.holds lwB lwE (l ++ r) nm c' (procInc inc (Entry.received x m :: es)))
    (hscRx : TcpLayerTopStreamClosed.RxClosed inc.agreed (entries inc.log)
      (Entry.received x m :: es) 0 (Entry.received x m))
    (hscEs : ∀ j e, es[j]? = some e → TcpLayerTopStreamClosed.QuietEntry e ∨
      TcpLayerTopStreamClosed.CongClosed inc.agreed (entries inc.log) (Entry.received x m :: es)
        (j + 1) e) :
    RowMatchesInc lwB lwE (l ++ r) nm c' (procInc inc (Entry.received x m :: es)) := by
  have k := close_go_keep_any lwB lwE env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hm hrfin) hseg hrst hsyn hack hverd hgo hrun
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hxseg : x.seg = arv.segment := by show x.arrival.segment = _; rw [hxa]
  have hno_syn : x.seg.header.flags.syn = false := by rw [hxseg]; exact hsyn
  have lf := close_go_log_fields (r := r) (m := m) lwB lwE env hm hst hrfin hsyn_una hseg hrst hsyn hack
    hverd hxa hact hacc hgo hrun hes
    (TcpLayerTopDataGeneralEnvTraceSyn.ourSyns_ne_nil_of_synchronized htr.2.2.2.2.1 hm.not_ended env.phase)
  obtain ⟨rf1, rf2, rf3, rf4, rf5⟩ := close_go_recv_fields (l' := l ++ r) (nm' := nm) (m := m)
    lwB lwE env hm hst hrfin hseg hrst hsyn hack hverd hgo hrun hes hnxt hq hle
  have hsnd : Fld.snd_sync.holds lwB lwE (l ++ r) nm c'
      (procInc inc (Entry.received x m :: es)) := by
    by_cases hsa : c.send.iss.val < c.send.una.val
    · exact TcpLayerTopCloseArriveClosingGoFields.close_go_snd_sync lwB lwE env hm hst hrfin
        (Or.inl hsa) hshift hseg hrst hsyn hack hverd hxa hact hgo hrun hes
    · have hui : c.send.una = c.send.iss :=
        UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
      by_cases hadv : c.send.una.val < c'.send.una.val
      · exact go_snd_sync_syn lwB lwE env hm hft hui hiss_max hshift hseg hsyn hack hxa hact hgo
          (TcpLayerTopCloseArriveClosingGoFields.close_go_send_any lwB lwE env hst hrfin hseg
            hrst hsyn hack hverd hgo hrun).1
          hes hadv
      · exact TcpLayerTopCloseArriveClosingGoFields.close_go_snd_sync lwB lwE env hm hst hrfin
          (Or.inr (UScalar.eq_of_val_eq (by have := k.una_ge; omega)))
          hshift hseg hrst hsyn hack hverd hxa hact hgo hrun hes
  obtain ⟨sf1, sf2, sf3⟩ := close_go_state_fields (l' := l ++ r) (nm' := nm) (m := m) lwB lwE
    env hm hst hrfin hseg hrst hsyn hack hverd hxa hgo hrun hes hq hsnd hiss_max
    hfin_flight hkao
  obtain ⟨wf1, wf2⟩ := close_go_send_fields (l' := l ++ r) (nm' := nm) (x := x) (m := m) lwB lwE
    env hm hst hrfin hseg hrst hsyn hack hverd hgo hrun hes hiss_max hsmb hfinpos
  have aa := close_go_ack_allowance (l' := l ++ r) (nm' := nm) (m := m) lwB lwE env hm hst hrfin
    hseg hrst hsyn hack hverd hact hgo hrun hes
  have co := close_go_crossing_offers (l' := l ++ r) (nm' := nm) (m := m) lwB lwE k hm hst
    hno_syn hes
  have sb := close_go_sent_before lwB lwE htr env hm hst hrfin hseg hrst hsyn hack hverd hgo hrun
    hes hiss_max hsmb hfinpos hsnd
  have hb : HasFourTuple c.state → TcpLayerTopFrame.RowBounds c :=
    fun _ => ⟨env.iss_le_una, env.una_le_max, env.flight_le⟩
  have hws := cwndOnly_proj hes
  have hproto : (procInc inc (Entry.received x m :: es)).proto =
      inc.proto ++ [.received x] ++ proj es := proto_procInc inc x m es
  obtain ⟨-, -, -, o_bytes, -⟩ :=
    TcpLayerTopDataGeneralGoAckObs.observers_after inc.agreed inc.proto x (proj es) hws
  have e_cu : c'.recv_cold.urgent_signaled = c.recv_cold.urgent_signaled ∧
      c'.recv_cold.consumed = c.recv_cold.consumed := by rw [k.recv_cold]; exact ⟨rfl, rfl⟩
  have e_cf : c'.recv_cold.early_fin = c.recv_cold.early_fin := by rw [k.recv_cold]
  have e_cl : c'.recv_cold.early_last = c.recv_cold.early_last := by rw [k.recv_cold]
  have hProbeAt : c'.retrans.probe_at = c.retrans.probe_at := by
    obtain ⟨-, -, -, -, -, t_retrans, -⟩ :=
      TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin hseg hrst hsyn
        hack hverd hgo hrun
    rw [t_retrans]
    exact TcpLayerArrive.arrive_ack_with_go_probe_at _ _ _ _ c c2 sg sack sack_len hgo
  have hrow : ∀ p, p ∉ closeGoChanged → p.Same c c' := by
    intro p hp
    cases p
    all_goals first
      | exact (hp (by decide)).elim
      | simp only [TcpLayerTopFrame.Part.Same, hProbeAt, k.ends, k.now, k.opened, k.agreed, k.iss, k.max,
          k.fin, k.recv, k.recv_buffer, k.early, e_cu, e_cf, e_cl, k.nagle, k.settings,
          k.user_timeout_ms, k.keep_alive_ms, k.tos, k.hop_limit, k.repair, k.idle,
          Nat.le_refl, and_self]
  have hlog : ∀ o ∈ closeGoKept, o.Kept nm l inc (l ++ r)
      ((Entry.received x m :: es).map Ev.entry) := by
    intro o ho
    simp only [closeGoKept, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · intro n hn
      rw [toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append]
      exact Or.inl hn
    · intro t
      change bytesSent (procInc inc (Entry.received x m :: es)).proto t = bytesSent inc.proto t
      rw [hproto]; exact o_bytes t
    · dsimp only [TcpLayerTopFrame.Obs.Kept, TcpLayerTopFrame.keptOf]
      rw [TcpLayerTopFrame.appendOwn_entries, entries_map_entry]
      apply settingsReads_append_noSettings
      intro e member
      rcases List.mem_cons.mp member with rfl | reaction
      · rfl
      · rcases hes e reaction with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
          rfl
  refine TcpLayerTopFrame.rowMatchesInc_frame hm hb closeGoChanged hrow closeGoKept hlog ?_
  frame_rest
  case early_last_newest =>
    -- the peer's FIN is consumed: the arrival names no newest octet
    refine TcpLayerTopSackNewest.earlyLastNewest_of_none fun y hy _ => ?_
    have hnss : c.state ≠ .SynSent := by rcases hst with h | h | h <;> rw [h] <;> exact nofun
    obtain ⟨rs1, hrs1, -, hrfd, -⟩ := hm.rcv_sync hft hnss
    rw [env.rcv] at hrs1
    obtain rfl := Option.some.inj hrs1
    have hfinAt := TcpLayerTopCloseArriveTwSpec.receiveState_fin_of_finDone htr.events_ok env.rcv
      (hrfd.trans hrfin)
    have hy' : newestOctet inc.agreed (inc.proto ++ [.received x] ++ proj es) y = true := by
      rw [← hproto]; exact hy
    rw [TcpLayerTopSackNewest.newestOctet_append_nonrx _ _ _
        (fun e he => by obtain ⟨t, rfl⟩ := hws e he; rfl),
      TcpLayerTopSackNewest.newestOctet_snoc_received_finDone _ _ x env.rcv hfinAt env.peer_syn
        (by rw [hnxt, env.rcv_next]; rfl)] at hy'
    cases hy'
  case probe_at_sync =>
    have hft' : HasFourTuple c'.state := by
      rcases k.state with h | h | h | h <;> rw [h] <;> trivial
    have hntw : c.state ≠ .TimeWait := by rcases hst with h | h | h <;> rw [h] <;> exact nofun
    show ProbeAtSync c' inc.agreed (procInc inc (Entry.received x m :: es)).proto
    rw [hproto]
    refine probeAt_after_rx hm.probe_at_sync hft hntw hProbeAt k.una_ge (by rw [k.max]) ?_ ?_ hws ?_
    · rcases k.state with h | h | h | h <;> rw [h] <;> exact nofun
    · intro hs
      rcases k.state with h | h | h | h <;> rw [h] at hs <;> rcases hs with hs | hs <;> cases hs
    · intro he
      have hs1 := (hsnd hft' (by rw [k.iss, k.max]; exact hiss_max)).2.1
      change (sndState inc.agreed (procInc inc (Entry.received x m :: es)).proto).una = _ at hs1
      rw [hproto, (TcpLayerTopDataGeneralGoAckObs.observers_after inc.agreed inc.proto x (proj es)
        hws).1, ← TcpLayerTopDataUserHelpers.sndState_snoc, he] at hs1
      rw [hs1, env.snd_una]
  case not_ended => exact lf.not_ended
  case not_awaiting_rst => exact lf.not_awaiting_rst
  case not_pending_abort => exact lf.not_pending_abort
  case no_abort_call => exact lf.no_abort_call
  case no_owed_rst => exact lf.no_owed_rst
  case no_pending_obl => exact named.no_pending_obl
  case pair_eq => exact lf.pair_eq
  case phase_eq => exact lf.phase_eq
  case listening_eq => exact lf.listening_eq
  case listen_sync => exact lf.listen_sync
  case syn_sent_syns => exact lf.syn_sent_syns
  case syn_recv_passive => exact lf.syn_recv_passive
  case syn_recv_reopened => exact lf.syn_recv_reopened
  case syn_recv_not_resumed => exact lf.syn_recv_not_resumed
  case syn_recv_listen_carried => exact lf.syn_recv_listen_carried
  case agreed_scaling_sync => exact lf.agreed_scaling_sync
  case agreed_sack_sync => exact lf.agreed_sack_sync
  case repair_sack_sync => exact lf.repair_sack_sync
  case live_sync => exact lf.live_sync
  case state_sync => exact sf1
  case fin_called_iff => exact lf.fin_called_iff
  case fin_in_closing => exact lf.fin_in_closing
  case fin_sent_iff => exact lf.fin_sent_iff
  case snd_sync => exact hsnd
  case unsent_syn_no_syns => exact lf.unsent_syn_no_syns
  case rcv_sync => exact rf1
  case rx_ack_window_sync => exact lf.rx_ack_window_sync
  case rx_urgent_sync => exact lf.rx_urgent_sync
  case agreed_sync => exact lf.agreed_sync
  case our_syns_ws => exact lf.our_syns_ws
  case ts_sync => exact named.ts_sync
  case settings_sync => exact lf.settings_sync
  case cong_sync => exact named.cong_sync
  case cubic_sync => exact cubic
  case ecn_sync => exact named.ecn_sync
  case owed_sync => exact named.owed_sync
  case receive_mss_ok => exact lf.receive_mss_ok
  case path_room => exact lf.path_room
  case syn_unacked_no_text => exact lf.syn_unacked_no_text
  case early_fin_below_edge => exact lf.early_fin_below_edge
  case syn_unacked_fin_sent => exact lf.syn_unacked_fin_sent
  case syn_unacked_syn_acks => exact lf.syn_unacked_syn_acks
  case syn_ack_ts_stamps => exact lf.syn_ack_ts_stamps
  case syn_sent_edge => exact lf.syn_sent_edge
  case syn_ack_ts_offer => exact lf.syn_ack_ts_offer
  case unacked_rx_le =>
    -- after the peer's FIN the receive tail keeps RCV.NXT and the right edge; the reaction
    -- events are no arrivals
    have hnss' : c'.state ≠ .SynSent := by
      rcases k.state with h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
    have hwnd := env.wnd_le
    have hnx : c'.recv.next = c.recv.next := by rw [k.recv]
    have hed : c'.recv.edge = c.recv.edge := by rw [k.recv]
    show UnackedRxLe c'.state c'.recv.next.val c'.recv.edge.val inc.agreed
      (procInc inc (Entry.received x m :: es)).proto
    refine unackedRxLe_arrival hm.unacked_rx_le (fun _ => hft) (fun h => absurd h hnss')
      (fun _ => ⟨rfl, Nat.le_of_eq (by rw [hnx]), Nat.le_of_eq (by rw [hed])⟩) x (proj es) hproto
      (fun r h => by obtain ⟨t, ht⟩ := hws _ h; cases ht) (fun h => absurd h hnss') ?_
      (fun _ => by
        rw [hnx, hed]
        have h31 : (2 : Nat) ^ 31 = 2147483648 := rfl
        omega)
    intro hft' _
    obtain ⟨rs', h1, h2, -⟩ := rf1 hft' hnss'
    rw [hproto] at h1
    exact ⟨rs', h1, h2⟩
  case syn_ack_peer_sync => exact lf.syn_ack_peer_sync
  case ecn_setup_syn_ack => exact lf.ecn_setup_syn_ack
  case urgent_sync => exact named.urgent_sync
  case alive_sync => exact named.alive_sync
  case ack_allowance_sync => exact aa
  case ack_owed_read => exact TcpLayerTopDataGeneralGoAckObs.ackOwedRead_procInc inc x m es hes
  case ack_timer_unacked =>
    exact close_go_ack_timer_unacked (l' := l ++ r) (nm' := nm) (x := x) (m := m) (es := es) lwB lwE
      env hm hst hrfin hseg hrst hsyn hack hverd hgo hrun
  case syn_probe_unanswered => exact named.syn_probe_unanswered
  case tw_una_max => exact sf2
  case tw_retransmit_clear => exact sf3
  case retrans_sync => exact named.retrans_sync
  case rto_sync => exact named.rto_sync
  case retrans_timer_ge_lastSend => exact named.retrans_timer_ge_lastSend
  case last_send_rto => exact named.last_send_rto
  case karn_sync => exact named.karn_sync
  case sent_before => exact sb
  case written_eq => exact wf1
  case send_buf_bytes => exact wf2
  case recv_buf_bytes => exact rf2
  case recv_early_bytes => exact rf3
  case early_above_next => exact rf4
  case kept_fin_backed => exact rf5
  case rx_urgent_floor => exact lf.rx_urgent_floor
  case crossing_offers => exact co
  case syn_recv_crossing_offer =>
    exact Fld.off_holds .syn_recv_crossing_offer
      (by rcases k.state with h | h | h | h <;> rw [h] <;> rfl)
  case stream_closed =>
    show StreamClosed (network inc.pair) inc.agreed
      (entries (procInc inc (Entry.received x m :: es)).log)
    rw [TcpLayerTopDataGeneralGoLog.procInc_entries]
    have hntw : c.state ≠ .TimeWait := by
      rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
    exact hm.stream_closed.rx_append (TcpLayerTopStreamClosedRx.twLive_false_of_row hm hft hntw)
      hscRx hscEs

#print axioms close_go_rowMatchesInc

end Assemble


/-! ## `ProcRowOk` of the processed row -/

section ProcRow

open TcpLayerTopDataGeneralProcRow (ProcRowOk)

/-- **The rows of `slot_wf` the ACK stage keeps** for the processed CLOSING or
LAST-ACK row: the send buffer and its capacity, the SACK table's capacity, the
delayed-ACK delay, the challenge count, SND.UNA =< SND.NXT =< SND.MAX, the
largest peer window, the RTT estimator, the cached checksum and segment
length, the congestion variables and the SACK scoreboard, from the ACK stage
(`TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec`)
and the receive tail (`TcpLayerTopCloseArriveClosingGoTail.close_tail_keep`). -/
theorem close_go_slot_rows {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs : ReceiveState}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {seg : Segment}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg seg)
    (hrst : seg.header.flags.rst = false) (hsyn : seg.header.flags.syn = false)
    (hack : seg.header.flags.ack = true)
    (hverd : rxVerd c seg = .accept ∨
      (rxVerd c seg = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((seg.header.seq = rxRcvNxt c ∧
            (seg.header.flags.ack = true ∨ seg.header.flags.urg = true)) ∨
         (seg.header.seq = rxRcvNxt c + 1 ∧ seg.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c')) :
    RingWf (bufLaw laws) c'.send_buffer ∧
    config.send_bytes.val ≤ ((bufLaw laws).view c'.send_buffer.storage).length ∧
    config.runs.val ≤ ((runsLaw laws).view c'.sacked.rows).length ∧
    c'.ack_delay_ms.val ≤ 200 ∧
    c'.challenge.count.val ≤ c'.settings.challenge_limit.val ∧
    c'.send.una.val ≤ c'.send.next.val ∧
    c'.send.next.val ≤ c'.send.max.val ∧
    c'.send.max_window.val ≤ 1073725440 ∧
    (RttProofs.config c'.rtt_config).Valid ∧
    (RttProofs.tcp c'.rtt).Bounded ∧
    TxChecksumAndMtuOk c' ∧
    CongestionWf c'.congestion c'.cc.cubic ∧
    TcpLayerSackInv.SackBoardInv (runsLaw laws) c' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have w_sc := (hRows.slot_wf at_ c hslot).send_storage
  have w_kc := (hRows.slot_wf at_ c hslot).sacked_rows
  have w_ad := (hRows.slot_wf at_ c hslot).ack_delay_le
  have w_ch := (hRows.slot_wf at_ c hslot).challenge_le
  have w_four := (hRows.slot_wf at_ c hslot).connected
  obtain ⟨-, -, o_un, o_nm, -, -, -, -, -, -, -, -, -, -, -, -, o_rv, -, -, -, -, -, -, -, o_tx,
    -, -, -, -, -, -, -, -⟩ := w_four hft
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  obtain ⟨-, -, a_cong, a_rb, a_rcfg, a_ring, a_slen, a_sack, a_klen, -, a_una, a_max, a_next, a_mw, -, -,
    a_ends, -, a_sum, a_len, -, -, -, -, -, a_ad, -, -, -, -, -, -, -, -, -, -, -, -, -, a_ch, -,
    -, -, a_settings, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hin2 hrange
  have e_sb : c'.send_buffer = c2.send_buffer := by rw [hshape]
  have e_sk : c'.sacked = c2.sacked := by rw [hshape]
  have e_ad : c'.ack_delay_ms = c2.ack_delay_ms := by rw [hshape]
  have e_ch : c'.challenge = c2.challenge := by rw [hshape]
  have e_set : c'.settings = c2.settings := by rw [hshape]
  have e_send : c'.send = c2.send := by rw [hshape]
  have e_rcfg : c'.rtt_config = c2.rtt_config := by rw [hshape]
  have e_rtt : c'.rtt = c2.rtt := by rw [hshape]
  have e_cong : c'.congestion = c2.congestion := by rw [hshape]
  have e_cc : c'.cc = c2.cc := by rw [hshape]
  have e_ends : c'.ends = c2.ends := by rw [hshape]
  have e_sum : c'.tx_base_sum = c2.tx_base_sum := by rw [hshape]
  have e_len : c'.tx_max_len = c2.tx_max_len := by rw [hshape]
  have hw_lt : sg.window.val < 65536 := by have := sg.window.hBounds; simpa using this
  have hp : 2 ^ c.agreed.send_shift.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) env.send_shift
  have hprod : sg.window.val * 2 ^ c.agreed.send_shift.val ≤ 1073725440 :=
    calc sg.window.val * 2 ^ c.agreed.send_shift.val ≤ 65535 * 2 ^ 14 :=
          Nat.mul_le_mul (by omega) hp
      _ = 1073725440 := by norm_num
  refine ⟨by rw [e_sb]; exact a_ring, by rw [e_sb, a_slen]; exact w_sc,
    by rw [e_sk, a_klen]; exact w_kc, by rw [e_ad, a_ad]; exact w_ad,
    by rw [e_ch, e_set, a_ch, a_settings]; exact w_ch, ?_, ?_,
    by rw [e_send, a_mw]; exact max_le env.max_window_le hprod,
    by rw [e_rcfg, a_rcfg]; exact o_rv, by rw [e_rtt]; exact a_rb,
    by unfold TxChecksumAndMtuOk; rw [e_ends, e_sum, e_len, a_ends, a_sum, a_len]; exact o_tx,
    by rw [e_cong, e_cc]; exact a_cong,
    by show TcpLayerSackInv.RunsInv (runsLaw laws) c'.sacked (c'.send.una.val + 1) c'.send.max.val
       rw [e_sk, e_send]; exact a_sack⟩
  · rw [e_send, a_una, a_next]
    by_cases h1 : c.send.una.val < ack.val
    · simp only [h1, ↓reduceIte]
      by_cases h2 : c.send.next < ack
      · simp only [h2, ↓reduceIte]; exact le_refl _
      · simp only [h2, ↓reduceIte]
        have h3 : ¬ c.send.next.val < ack.val := h2
        omega
    · simp only [h1, ↓reduceIte]; exact o_un
  · rw [e_send, a_next, a_max]
    by_cases h1 : c.send.una.val < ack.val
    · simp only [h1, ↓reduceIte]
      by_cases h2 : c.send.next < ack
      · simp only [h2, ↓reduceIte]; exact hrange.2
      · simp only [h2, ↓reduceIte]; exact o_nm
    · simp only [h1, ↓reduceIte]; exact o_nm

#print axioms close_go_slot_rows

/-- **The send window row of `slot_wf` for the processed CLOSING or LAST-ACK
row**: the ACK stage takes SND.WND from the segment (at most 65535 scaled by at
most 14), keeps it, or shrinks it by the octets the ACK covers (RFC 9293
section 3.10.7.4, fifth check: "If SND.UNA =< SEG.ACK =< SND.NXT, the send
window should be updated"). -/
theorem close_go_window {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs : ReceiveState}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {seg : Segment}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg seg)
    (hrst : seg.header.flags.rst = false) (hsyn : seg.header.flags.syn = false)
    (hack : seg.header.flags.ack = true)
    (hverd : rxVerd c seg = .accept ∨
      (rxVerd c seg = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((seg.header.seq = rxRcvNxt c ∧
            (seg.header.flags.ack = true ∨ seg.header.flags.urg = true)) ∨
         (seg.header.seq = rxRcvNxt c + 1 ∧ seg.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c')) :
    c'.send.window.val ≤ 1073741824 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have o_wn := ((hRows.slot_wf at_ c hslot).connected hft).send_window_limit
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, -, -, -, -, -, hwinp, -, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  obtain ⟨hw1, hw2, -, -⟩ := hwinp hrange
  have hsend : c'.send = c2.send := by rw [hshape]
  rw [hsend]
  have hw_lt : sg.window.val < 65536 := by have := sg.window.hBounds; simpa using this
  have hp : 2 ^ c.agreed.send_shift.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) env.send_shift
  have hprod : sg.window.val * 2 ^ c.agreed.send_shift.val ≤ 1073741824 :=
    calc sg.window.val * 2 ^ c.agreed.send_shift.val ≤ 65535 * 2 ^ 14 :=
          Nat.mul_le_mul (by omega) hp
      _ ≤ 1073741824 := by norm_num
  by_cases hle : c.send.una.val ≤ ack.val
  · obtain ⟨pos, -, hT, hF⟩ := hw1 hle
    by_cases hs : c.send.una = c.send.iss ∧ c.send.una.val < ack.val
    · rw [(hT (Or.inl hs)).1]; exact hprod
    · cases hcb : (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
          (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
           TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) with
      | true => rw [(hT (Or.inr hcb)).1]; exact hprod
      | false =>
        rw [(hF hs hcb).1]
        split_ifs <;> omega
  · rw [(hw2 (by omega)).1]; exact o_wn

#print axioms close_go_window


/-- `snd_shift_now` on a CLOSING or LAST-ACK row: the log is synchronized, so
it has our SYN and the peer's. -/
theorem close_shift {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn}
    {inc : Inc Msg}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hlast : (cs nm).getLast? = some inc)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hoff : TcpLayerTopRowReads.ShiftOff c) :
    sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val := by
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hnss : c.state ≠ .SynSent := by
    rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hph : phase inc.agreed inc.proto = .synchronized := by
    rw [hm.phase_eq]; rcases hst with h | h | h <;> simp only [rowPhase, h]
  obtain ⟨net0, -, -, het0⟩ :=
    (hR.1 nm hm.in_names).2.2.2.2.2.2.2.2 inc (List.mem_of_getLast? hlast)
  have hvu : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net0 0
      inc.agreed inc.proto := het0.2.2.2.2.1
  exact TcpLayerTopSndShift.snd_shift_now hR hlast hm hft hnss
    (TcpLayerTopDataGeneralEnvTraceSyn.ourSyns_ne_nil_of_synchronized hvu hm.not_ended hph)
    (TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ hph) hoff

#print axioms close_shift


/-- **The old CLOSE-WAIT, CLOSING or LAST-ACK row with data outstanding** is ready,
has its retransmission timer running or the clock past the RTO (`DueInv.unacked_rto_armed`):
the log's earliest outstanding octet is SND.UNA (`snd_sync`, SND.MAX past ISS by
`iss_lt_max_of_slot`, the flight below 2^32). The `hold` premise of
`TcpLayerTopCloseArriveClosingGoTiming.closeWait_go_rto_armed`. -/
theorem close_go_old_rto {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) :
    c.send.una.val < c.send.max.val →
      RowReadyOrDeferred c ∨ c.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c s.clock := by
  intro hlt
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hncl : c.state ≠ .Closed := by rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hst6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases hst with h | h | h <;> simp [h]
  have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [hcs_nm]; simp
  have hiss_max := TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot hst6 hlast
    hmatch0
  obtain ⟨n_iss, n_una, n_nxt, -⟩ := hmatch0.snd_sync hft hiss_max
  have hne : (UInt32.ofNat c.send.una.val != UInt32.ofNat c.send.max.val) = true :=
    TcpLayerTopDataGeneralGoAdvRow.ofNat32_bne hlt (by have := env.flight_le; omega)
  have heo : TcpProtoSpec.earliestOutstanding inc.agreed inc.proto =
      some (UInt32.ofNat c.send.una.val) := by
    show (if (sndState inc.agreed inc.proto).iss.isSome &&
        (sndState inc.agreed inc.proto).una != (sndState inc.agreed inc.proto).nxt
      then some (sndState inc.agreed inc.proto).una else none) = _
    rw [n_iss, n_una, n_nxt, hne]
    rfl
  exact (hDue.unacked_rto_armed at_ c inc _ ⟨hslot, hncl, hlast, hmatch0⟩ heo).2

#print axioms close_go_old_rto

open TcpLayerTopCloseArriveClosingGoMatch in
/-- **`ProcRowOk` of the processed CLOSE-WAIT, CLOSING or LAST-ACK row** (a segment the
receive test accepts or one outside the window with the zero-window allowance, with or
without a FIN, the ACK moving the row to TIME-WAIT or not) against the record's new
last log `procInc inc (.received x m :: es)` and the call log `l ++ r`, whose
events after `l` name only this record (`hr_names`). From
`close_go_row_clauses`, `close_go_timer_clauses` (with
`closing_time_wait_exact` for the 2 MSL timer against the new log),
`close_go_ack_armed_owed` and `ack_armed_react` for the ACK deadlines,
`close_go_slot_rows`, `close_go_window`, `close_go_fin_rows` and
`close_go_rowMatchesInc`, with the old row's facts read off `RowsInv` and the
endpoint trace (`close_fin_flight`,
`TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot`, `snd_shift_of_slot`).
No keep-alive is owed on the row (`heard` clears it with the idle state on;
with it off it is off, `idle_deadlines_exact`); data outstanding has the row
ready to send (`owes`, as in CLOSING and LAST-ACK our FIN is queued or sent).
In CLOSE-WAIT our FIN is not queued (`closeWait_fin_of_match`), so the clauses
that read `owes` take `closeWait_go_ready` (an earlier ready row stays ready,
unsent text and a segment outside the window raise `owes`), `DueInv`'s
`owed_conn_replies` for an acceptable segment (it owes no new reply,
`ended_and_owed_snoc_process_open`), and `hcw_rto` for the retransmission
timer;
with no endpoint obligation pending (`no_pending_obl`) no report need be
pulled. The timer clauses derive the RTO range after the ACK of our SYN.
The old row's reads (`hreads`) give its running delayed-ACK timer an ACK owed
(`close_finAck_of_reads`). Snd.Wind.Shift in force while SND.UNA = ISS is the
row's by the settled crossing options (`close_shift_of_settled`), and
`sent_before` comes from the record's endpoint trace. Named inputs: the fields
of `CloseGoOpenFields`. -/
theorem close_go_procRowOk {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l r : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hxa : x.arrival = arv) (hact : x.d.action = .process)
    (hacc : x.d.verdict = rxVerd c arv.segment)
    (hxt : x.t = c.now.val)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val) (hq : x.d.queued = rs.queued)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hes : ∀ e ∈ es, ReactEntry e)
    (hclk : s.clock.val ≤ s'.clock.val)
    (hr_names : ∀ n ∈ names (toHostLog r), n = slotRecordId at_ c)
    -- the retransmission timer of a CLOSE-WAIT row with data outstanding
    -- (`TcpLayerTopCloseArriveClosingGoTiming.closeWait_go_rto_armed` with `close_go_old_rto`)
    (hcw_rto : c.state = .CloseWait → c'.send.una.val < c'.send.max.val →
      RowReadyOrDeferred c' ∨ c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' s'.clock)
    -- the retransmission timer of the processed row with data outstanding (RFC 6298 5.1;
    -- `TcpLayerTopCloseArriveClosingGoTiming.closeWait_go_retransmit_armed`)
    (hretx : c'.send.una.val < c'.send.max.val →
      c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' s'.clock ∨
        c'.state = .Listen)
    -- named inputs
    (hreads : TcpLayerTopRowReads.RowReads c inc)
    (named : CloseGoOpenFields (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)))
    (hecn_hold_clock : EcnHoldClock c' s'.clock)
    (cubic : Fld.cubic_sync.holds (bufLaw laws) (runsLaw laws) (l ++ r) (slotRecordId at_ c) c'
      (procInc inc (Entry.received x m :: es)))
    (hscRx : TcpLayerTopStreamClosed.RxClosed inc.agreed (entries inc.log)
      (Entry.received x m :: es) 0 (Entry.received x m))
    (hscEs : ∀ j e, es[j]? = some e → TcpLayerTopStreamClosed.QuietEntry e ∨
      TcpLayerTopStreamClosed.CongClosed inc.agreed (entries inc.log) (Entry.received x m :: es)
        (j + 1) e) :
    ProcRowOk mem laws config key s' (l ++ r) at_ c' (procInc inc (Entry.received x m :: es)) := by
  have k := close_go_keep_any (bufLaw laws) (runsLaw laws) env hst hrfin (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hmatch0 hrfin) hseg hrst hsyn hack hverd
    hgo hrun
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have hncl : c.state ≠ .Closed := by rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hst6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases hst with h | h | h <;> simp [h]
  have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [hcs_nm]; simp
  have hrid : slotRecordId at_ c' = slotRecordId at_ c := by
    unfold slotRecordId; rw [k.generation]
  -- the old row's facts
  have w_rr := (hRows.slot_wf at_ c hslot).recv_ring
  have w_rc := (hRows.slot_wf at_ c hslot).recv_storage
  have w_ec := (hRows.slot_wf at_ c hslot).early_rows
  have w_er := (hRows.slot_wf at_ c hslot).early_runs
  have w_four := (hRows.slot_wf at_ c hslot).connected
  obtain ⟨o_ci, o_iu, -, -, o_ml, o_fl, -, -, o_ss, o_rs, o_cirs, o_in, hle, o_ew, o_es, o_el,
    -, -, -, -, -, -, -, -, -, -, hfinpos, o_er2, -, -, -, -, o_gen⟩ := w_four hft
  have hsmb := hRows.send_max_le_buf at_ c hslot hft
  have hiss_max := TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot hst6 hlast
    hmatch0
  have hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val := by
    by_cases hsa : c.send.iss.val < c.send.una.val
    · exact TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR hst6 hlast hmatch0 hsa
        env.una_le_max
    · exact close_shift hR hlast hmatch0 hst hreads.shift_off
  have hxseg : x.seg = arv.segment := by show x.arrival.segment = _; rw [hxa]
  obtain ⟨t_rto, t_persist, t_pw, t_tw, t_two, t_ut, t_idle, t_ide, t_wake, t_ftw, t_kam, t_utm,
    t_iff, t_rlo, t_rhi, t_kaf, t_us, t_os, t_lh, t_ps⟩ :=
    TcpLayerTopCloseArriveClosingGoTimers.close_go_timer_clauses hRows hNB hslot hcs_nm hmatch0 env
      hst hrfin hseg hrst hsyn hack hverd hgo hrun hclk
  -- no keep-alive owed: `heard` clears it with the idle state on, and it is off with it off
  have hkao0 : c'.keep_alive_owed = .No := by
    obtain ⟨-, -, -, a_now, -, -, a_os, -, a_send, -, a_idle, a_kam, a_utm, -, a_on, -⟩ :=
      TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) env hst
        hrfin hseg hrst hsyn hack hverd hgo hrun
    cases hid : c2.idle with
    | Off => exact (t_ide.2.2.1 (by rw [a_idle, hid])).2.2
    | On =>
      refine (a_on hid (by rw [← a_kam]; exact t_kam) (by rw [← a_utm]; exact t_utm) ?_ ?_ ?_).1
      · intro hb
        rw [← a_kam, ← a_utm] at hb
        have h0 := t_iff.mpr hb
        rw [a_idle, hid] at h0
        cases h0
      · rw [← a_send]
        have := k.una_ge
        have hi := congrArg UScalar.val k.iss
        have := env.iss_le_una
        omega
      · rw [← a_os, ← a_now]; exact t_os
  have hkao : c'.state = .TimeWait → c'.keep_alive_owed = .No := fun _ => hkao0
  have hfin_flight : ∀ at' : U64, c.send.fin = .Sent at' →
      c.send.una.val ≤ at'.val ∧ at'.val + 1 = c.send.max.val := by
    rcases hst with h | h | h
    · intro at' hs
      exact absurd hs
        (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_not_sent hmatch0 h hrfin at')
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight hR hRows hslot hcs_nm hmatch0 (Or.inl h)
    · exact TcpLayerTopDataGeneralGoTakesText.close_fin_flight hR hRows hslot hcs_nm hmatch0 (Or.inr (Or.inl h))
  obtain ⟨⟨f_smb, f_fp⟩, f_end, f_isn⟩ := close_go_fin_rows (bufLaw laws) (runsLaw laws) env hst hrfin
    (TcpLayerTopCloseArriveClosingGoTailAny.closeWait_fin_of_match hmatch0 hrfin) hseg hrst
    hsyn hack hverd hgo hrun hsmb hfinpos hfin_flight
  obtain ⟨_, _, _, htr⟩ := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc
    (List.mem_of_getLast? hlast)
  have hM := close_go_rowMatchesInc (r := r) (m := m) (bufLaw laws) (runsLaw laws) htr env hmatch0 hst
    hrfin ((hRows.syn_una_iss_sync at_ c hslot hft).2) hseg hrst hsyn hack hverd hxa hact hacc hgo hrun hes hnxt hq
    hle hiss_max hsmb hfinpos hfin_flight hkao hshift named cubic hscRx hscEs
  have hft' : HasFourTuple c'.state := by rcases k.state with h | h | h | h <;> rw [h] <;> trivial
  have hncl' : c'.state ≠ .Closed := by
    rcases k.state with h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hnl' : c'.state ≠ .Listen := by
    rcases k.state with h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  obtain ⟨-, r_owes', r_cms, r_lnr, r_lncr, r_efn, r_rse, r_rlw, r_sui, r_tso, r_rss, r_psc, r_rmf,
    r_ocr', r_aos, r_zwp', r_fqp, r_fqr, r_up', r_prt⟩ :=
    TcpLayerTopCloseArriveClosingGoRow.close_go_row_clauses
      (inc' := procInc inc (Entry.received x m :: es)) (s' := s') hRows hNB hslot hmatch0 env hst
      hrfin hseg hrst hsyn hack hverd hgo hrun
  obtain ⟨g_sr, g_sc, g_kc, g_ad, g_ch, g_un, g_nm, g_mw, g_rv, g_rb, g_tx, g_cw, g_sb⟩ :=
    close_go_slot_rows hRows hslot env hst hrfin hseg hrst hsyn hack hverd hgo hrun
  -- the ACK deadlines
  have hactive : ActiveRowInc mem laws s cs l at_ c inc := ⟨hslot, hncl, hlast, hmatch0⟩
  have hold : AckArmed c inc.agreed inc.proto l (slotRecordId at_ c) s.clock.val :=
    fun idx rx h1 h2 h3 => hDue.ack_deadline_armed at_ c inc idx rx hactive h1 h2 h3
  have harm := close_go_ack_armed_owed (x := x) (l' := l) (clock' := s'.clock.val)
    (bufLaw laws) (runsLaw laws) env hmatch0 hst hrfin hseg hrst hsyn hack hverd hgo hrun
    (fun _ h => h) hclk hold (close_finAck_of_reads hreads hst hrfin)
  have hp0 : (procInc inc [.received x m]).proto = inc.proto ++ [.received x] := by
    rw [proto_procInc]; simp [proj]
  have hreact := TcpLayerTopDataGeneralGoAdvRow.ack_armed_react (row := c')
    (clock := s'.clock.val) (l0 := l) (l' := l ++ r) (nm := slotRecordId at_ c) (inc := inc)
    (x := x) (m := m) hes (fun e he => List.mem_append_left _ he) (by rw [hp0]; exact harm)
  -- TIME-WAIT
  have hws := cwndOnly_proj hes
  -- CLOSE-WAIT: `owes` is not forced (our FIN is not queued)
  have hcw_ready : c.state = .CloseWait →
      (RowReadyOrDeferred c → RowReadyOrDeferred c') ∧
      (c'.send.next.val - c'.send.una.val < c'.send_buffer.len.val → c'.owes = true) ∧
      (rxInWin c arv.segment = false → c'.owes = true) := fun hcw => by
    obtain ⟨-, -, hr, hu, hout, -⟩ :=
      TcpLayerTopCloseArriveClosingGoRow.closeWait_go_ready (bufLaw laws) (runsLaw laws) env hcw
        hrfin hseg hrst hsyn hack hverd hgo hrun
    exact ⟨hr, hu, hout⟩
  have h_rto : c'.send.una.val < c'.send.max.val →
      RowReadyOrDeferred c' ∨ c'.timers.retransmit ≠ seq.FAR ∨ RtoProgressClock c' s'.clock := by
    intro hlt
    by_cases hcw : c.state = .CloseWait
    · exact hcw_rto hcw hlt
    · exact Or.inl (Or.inl (r_owes' hcw))
  have h_ocr : TcpProtoSpec.owedReplies (procInc inc (Entry.received x m :: es)).agreed
      (procInc inc (Entry.received x m :: es)).proto ≠ [] → RowReadyOrDeferred c' := by
    by_cases hcw : c.state = .CloseWait
    · intro hne
      obtain ⟨hr, -, hout⟩ := hcw_ready hcw
      have hph : phase inc.agreed inc.proto = .synchronized := by
        rw [hmatch0.phase_eq]; unfold rowPhase; rw [hcw]
      rcases hverd with hv | ⟨hv, -⟩
      · apply hr
        apply hDue.owed_conn_replies at_ c inc hactive
        have hagrI : (procInc inc (Entry.received x m :: es)).agreed = inc.agreed := rfl
        obtain ⟨-, -, -, howed⟩ :=
          TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open inc.agreed inc.proto x
            hact (hacc.trans hv) hph hmatch0.not_ended
        rwa [hagrI, proto_procInc, TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ hws,
          howed] at hne
      · exact Or.inl (hout (rxInWin_of_outside hv))
    · exact r_ocr' hcw
  refine
    { gen_mono := fun g hg => ?_
      cold_mask_sound := r_cms
      live_no_reset := r_lnr
      live_no_close_report := r_lncr
      est_fin_none := r_efn
      est_recv_fin := fun h => by rcases k.state with h0 | h0 | h0 | h0 <;> rw [h0] at h <;> cases h
      rx_shift_eq := r_rse
      retrans_limits_wf := r_rlw
      syn_una_iss_sync := fun four => ?_
      ts_offset_sync := r_tso
      receive_shift_sync := r_rss
      pre_sync_clean := r_psc
      send_max_le_buf := fun _ => f_smb
      slot_wf := ⟨by rw [k.recv_buffer]; exact w_rr, g_sr,
        by rw [k.recv_buffer]; exact w_rc, g_sc, by rw [k.early]; exact w_ec,
        g_kc, g_sb, by rw [k.early, k.recv, k.recv_buffer]; exact w_er,
        g_ad, g_ch, t_kam, t_utm, t_iff, fun h => absurd h hncl',
        fun h => absurd h hnl', fun _ => ⟨by rw [k.iss]; exact o_ci,
          by have := k.una_ge; have hi := congrArg UScalar.val k.iss; omega,
          g_un, g_nm, by rw [k.max]; exact o_ml,
          ⟨by
            have := k.una_ge; have hx := congrArg UScalar.val k.max
            have hfr : finRoom c'.send.fin = finRoom c.send.fin := by rw [k.fin]
            have := o_fl.1
            omega, by
            have := o_fl.2
            rw [isnRoom_congr f_isn]
            omega⟩,
          close_go_window hRows hslot env hst hrfin hseg hrst hsyn hack hverd hgo hrun,
          g_mw, by rw [k.agreed]; exact o_ss,
          by rw [k.agreed]; exact o_rs, by rw [k.recv]; exact o_cirs, by rw [k.recv]; exact o_in,
          by rw [k.recv]; exact hle, by rw [k.recv]; exact o_ew, by rw [k.recv, k.agreed]; exact o_es,
          by rw [k.recv]; exact o_el, g_rv, g_rb, t_rlo, t_rhi, t_kaf,
          t_us, t_os, t_lh, g_tx, g_cw, f_fp,
          by rw [k.recv, k.recv_buffer]; exact o_er2, t_ps, by rw [hrid]; exact hM,
          by rw [k.generation]; exact o_gen⟩⟩
      rto_floor := t_rto
      persist_floor := t_persist
      persist_at_una := t_pw
      time_wait_exact := fun htw => ?_
      time_wait_only := t_two
      user_timeout_valid := t_ut
      idle_positive_and_eligible := t_idle
      idle_deadlines_exact := ⟨t_ide.1, t_ide.2.1, t_ide.2.2.1, t_ide.2.2.2, KaOwedDue.of_no hkao0⟩
      rtt_min_floor := r_rmf
      timers_wake_eq := t_wake
      owed_conn_replies := h_ocr
      active_open_syn_due := fun state next => Or.inl (r_aos state next)
      ack_deadline_armed := by rw [hrid]; exact hreact
      unacked_rto_armed := fun t0 ht0 => ?_
      unacked_retransmit_armed := hretx
      zwp_armed := fun b peer buffered => by
        by_cases hcw : c.state = .CloseWait
        · obtain ⟨-, hu, -⟩ := hcw_ready hcw
          exact ⟨fun same => Or.inl (Or.inl (hu (by rw [same]; omega))),
            fun hlt => h_rto (Nat.lt_of_lt_of_le hlt g_nm)⟩
        · obtain ⟨persist, retransmit⟩ := r_zwp' hcw b peer buffered
          exact ⟨fun same => (persist same).imp id
              (fun armed => armed.imp id (fun near => Or.inr (Or.inl near))),
            fun hlt => (retransmit hlt).imp id (fun h => h.imp id Or.inl)⟩
      fin_queued_progress := r_fqp
      fin_queued_ready := fun q u e _ => r_fqr q u e
      unsent_progress := fun four nss buffered same => by
        by_cases hcw : c.state = .CloseWait
        · obtain ⟨-, hu, -⟩ := hcw_ready hcw
          refine Or.inl (Or.inl (hu ?_))
          have e : c'.send.una.val = c'.send.max.val := by rw [same]
          have := g_nm
          omega
        · exact r_up' hcw four nss buffered same
      pending_reset_tracked := r_prt
      pending_report_pullable := fun h => absurd named.no_pending_obl h
      from_tw_clear := t_ftw
      ecn_hold_clock := hecn_hold_clock
      fresh_isn := by rcases k.state with h0 | h0 | h0 | h0 <;> exact FreshIsnClock.of_state_eq h0 ⟨nofun, nofun⟩ }
  · rw [k.generation]
    rw [toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append] at hg
    rcases hg with hg | hg
    · exact hRows.gen_mono at_ c g hslot hg
    · have same := congrArg fictionet_interface_streams.tcp.TcpName.generation
        (tcpNameId_inj (hr_names _ hg))
      change g = c.generation at same
      subst same
      exact le_refl _
  · by_cases htw : c'.state = .TimeWait
    · refine ⟨fun h => (by rw [htw] at h; rcases h with h | h <;> cases h), fun hui => ?_⟩
      exfalso
      have hum := (hM.tw_una_max htw)
      have hm1 := congrArg UScalar.val k.max
      have hi1 := congrArg UScalar.val k.iss
      have hu1 := congrArg UScalar.val hui
      have hu2 := congrArg UScalar.val hum
      omega
    · exact r_sui htw four
  · obtain ⟨htw0, hfar0⟩ := t_tw htw
    have hpost : timeWait inc.agreed (inc.proto ++ [.received x] ++ proj es) = true := by
      have h0 := (hM.state_sync hft').1
      rw [proto_procInc, htw] at h0
      exact h0
    rw [← hxt] at htw0 hfar0
    have e := TcpLayerTopCloseArriveClosingGoTimers.closing_time_wait_exact inc.agreed inc.proto
      (proj es) x c' env.time_wait hws hpost htw0 hfar0
    rw [proto_procInc]
    exact e
  · suffices hlt : c'.send.una.val < c'.send.max.val from ⟨hlt, h_rto hlt⟩
    have hiss' : c'.send.iss.val < c'.send.max.val := by rw [k.iss, k.max]; exact hiss_max
    obtain ⟨-, s_una, s_nxt, -⟩ := hM.snd_sync hft' hiss'
    have hne : (sndState (procInc inc (Entry.received x m :: es)).agreed
        (procInc inc (Entry.received x m :: es)).proto).una ≠
        (sndState (procInc inc (Entry.received x m :: es)).agreed
          (procInc inc (Entry.received x m :: es)).proto).nxt := by
      intro he
      simp [TcpProtoSpec.earliestOutstanding, he] at ht0
    rw [s_una, s_nxt] at hne
    have hle' := k.una_le
    by_contra hlt
    apply hne
    have heq : c'.send.una.val = c'.send.max.val := by omega
    rw [heq]

#print axioms close_go_procRowOk

end ProcRow

end TcpLayerTopCloseArriveClosingGoRest
